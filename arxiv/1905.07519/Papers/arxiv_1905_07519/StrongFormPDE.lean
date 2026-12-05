module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Noii, Fadi Aldakheel, Thomas Wick,
   Peter Wriggers, "An Adaptive Global-Local Approach for Phase-Field Modeling of Anisotropic
   Brittle Fracture", arXiv:1905.07519, https://arxiv.org/abs/1905.07519, DOI:
   https://doi.org/10.1016/j.cma.2019.112744. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainTrace
public import Papers.arxiv_1905_07519.Constitutive
public import Papers.arxiv_1905_07519.EulerLagrange
public import Papers.arxiv_1905_07519.Variational

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Strong-Form Euler–Lagrange PDE System and `H¹` Integration-by-Parts Equivalences

Formalization of the strong-form mechanical and anisotropic phase-field PDE system together with
Gauss–Green and `H¹` integration-by-parts equivalences on smooth bounded domains `Ω ⊆ ℝ^{dim}`
(`dim ≥ 2`), corresponding to Section 2.4–2.5 (`\label{form_4}`, `\label{eq30}`, `\label{eq29_H5}`,
`\label{form_3_final}`) of `arXiv:1905.07519`:

1. **Mechanical strong form & weak-to-strong equivalence (Section 2.4, Formulation 2.4)**:
   row-wise stress divergence `divSigma`, Gauss–Green weak-to-strong mechanical identity, forward
   direction `-div(σ) = 0` & `σ · n = τ̄` ⇒ `ℰ_u = 0`, and converse extraction of interior
   equilibrium and Neumann traction equality on open traction subsets of `∂Ω \ Γ_D`.
2. **Anisotropic phase-field strong operator & `H¹` IBP (Section 2.4–2.5, Formulation 2.4,
   `\label{eq30}`, `\label{eq29_H5}`)**: anisotropic divergence `divAnisoGrad`, functional
   derivative `deltaGammaL`, strong phase-field residuals `strongPhaseResidual` and
   `strongPhaseHistoryResidual`, conormal Neumann flux `conormalPhaseFlux` (with outward unit
   normal `n = -∇ρ`), exact `H¹` integration by parts for both `eulerLagrangePhase` and
   `phaseFieldResidualPos`, and bidirectional weak ↔ strong equivalence
   (`phaseFieldResidualPos_eq_zero_of_strongForm` and
   `strongForm_of_phaseFieldResidualPos_eq_zero`).

## Main declarations

- **Mechanical strong form & equivalence**: `Papers.arxiv_1905_07519.stressRow`,
  `Papers.arxiv_1905_07519.divSigma`, `Papers.arxiv_1905_07519.gaussGreen_stress_symGrad`,
  `Papers.arxiv_1905_07519.eulerLagrangeMech_eq_zero_of_strongForm`,
  `Papers.arxiv_1905_07519.divSigma_eq_zero_of_weakMech`,
  `Papers.arxiv_1905_07519.traction_eq_of_weakMech`.
- **Anisotropic phase-field strong operator & `H¹` IBP**:
  `Papers.arxiv_1905_07519.divAnisoGrad`,
  `Papers.arxiv_1905_07519.divAnisoGrad_eq_laplacian_add`,
  `Papers.arxiv_1905_07519.deltaGammaL`, `Papers.arxiv_1905_07519.deltaGammaL_eq_laplacian`,
  `Papers.arxiv_1905_07519.strongPhaseResidual`,
  `Papers.arxiv_1905_07519.strongPhaseHistoryResidual`,
  `Papers.arxiv_1905_07519.conormalPhaseFlux`,
  `Papers.arxiv_1905_07519.eulerLagrangePhase_eq_strongForm_ibp`,
  `Papers.arxiv_1905_07519.phaseFieldResidualPos_eq_strongForm_ibp`,
  `Papers.arxiv_1905_07519.phaseFieldResidualPos_eq_zero_of_strongForm`,
  `Papers.arxiv_1905_07519.strongForm_of_phaseFieldResidualPos_eq_zero`.

## Source correspondence

Formalizes Section 2.4–2.5 of `arXiv:1905.07519` (`sec2.tex`):
- Formulation `\label{form_4}`: strong mechanical equilibrium and homogeneous conormal Neumann
  boundary condition `\label{eq30}` (`(I + α M) ∇d · n = 0`).
- Section 2.5 (`\label{eq29_H5}`, `\label{form_3_final}`): `δ_d γ_l` identity and weak ↔ strong
  equivalence for the anisotropic phase-field PDE.

## Formalization notes

None in the forward/converse strong-form equivalences formalized here; see
`Papers.arxiv_1905_07519.CrackDriving`, `Papers.arxiv_1905_07519.PhaseFieldErrata`, and
`Papers/arxiv-1905.07519/README.md` (`## Formalization Notes`) for the Section 2.3–2.5 variational
inequality, Rice complementarity, `-δ_d w` sign, and obstacle-inactive conormal Neumann flux notes.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_1905_07519

/-! ### 1. Mechanical Stress Divergence and Gauss–Green Weak-to-Strong Equivalence -/

section MechanicalStrongForm

variable {dim : ℕ}

/-- The `i`-th row vector field `x ↦ (σ(x)_{i, 0}, ..., σ(x)_{i, d-1})` of a stress tensor field
`σ : ℝ^dim → Matrix (Fin dim) (Fin dim) ℝ`. -/
def stressRow (σ : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ)
    (i : Fin dim) (x : EuclideanSpace ℝ (Fin dim)) : EuclideanSpace ℝ (Fin dim) :=
  WithLp.toLp 2 (fun j ↦ σ x i j)

@[simp]
theorem stressRow_apply (σ : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ)
    (i j : Fin dim) (x : EuclideanSpace ℝ (Fin dim)) :
    (stressRow σ i x).ofLp j = σ x i j := by rfl

/-- Row-wise divergence `div(σ)(x)_i = div(σ_{i,·})(x)` of a matrix stress field `σ`. -/
def divSigma (σ : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ)
    (x : EuclideanSpace ℝ (Fin dim)) : EuclideanSpace ℝ (Fin dim) :=
  WithLp.toLp 2 (fun i ↦ TauCeti.PDE.divVec (stressRow σ i) x)

theorem divSigma_def (σ : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ)
    (x : EuclideanSpace ℝ (Fin dim)) :
    divSigma σ x = WithLp.toLp 2 (fun i ↦ TauCeti.PDE.divVec (stressRow σ i) x) := by rfl

@[simp]
theorem divSigma_apply (σ : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ)
    (x : EuclideanSpace ℝ (Fin dim)) (i : Fin dim) :
    (divSigma σ x).ofLp i = TauCeti.PDE.divVec (stressRow σ i) x := by rfl

private lemma stressRow_eq_sum (σ : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ)
    (i : Fin dim) (x : EuclideanSpace ℝ (Fin dim)) :
    stressRow σ i x = ∑ j : Fin dim, σ x i j • EuclideanSpace.single j (1 : ℝ) := by
  apply WithLp.ofLp_injective 2
  ext k
  simp [stressRow_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.ofLp_single,
    Pi.single_apply]

private lemma contDiff_stressRow {σ : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hσ : ∀ i j, ContDiff ℝ 1 (fun x ↦ σ x i j)) (i : Fin dim) :
    ContDiff ℝ 1 (stressRow σ i) := by
  have heq : stressRow σ i = fun x ↦ ∑ j : Fin dim, σ x i j • EuclideanSpace.single j (1 : ℝ) :=
    funext (stressRow_eq_sum σ i)
  rw [heq]
  exact ContDiff.sum fun j _ ↦ (hσ i j).smul contDiff_const

private lemma contDiff_divSigma_coord
    {σ : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hσ : ∀ i j, ContDiff ℝ 1 (fun x ↦ σ x i j)) : Continuous (divSigma σ) := by
  have hcoord : ∀ i : Fin dim, Continuous (fun x ↦ TauCeti.PDE.divVec (stressRow σ i) x) :=
    fun i ↦ TauCeti.PDE.continuous_divVec (contDiff_stressRow hσ i)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dim ↦ ℝ)).symm.continuous.comp
    (continuous_pi hcoord)

private lemma continuous_toEuclideanLin_comp
    {σ : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hσ : ∀ i j, Continuous (fun x ↦ σ x i j))
    {v : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} (hv : Continuous v) :
    Continuous fun x ↦ (σ x).toEuclideanLin (v x) := by
  have heq : (fun x ↦ (σ x).toEuclideanLin (v x)) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dim ↦ ℝ)).symm ∘
        fun x i ↦ ∑ j : Fin dim, σ x i j * (v x).ofLp j := by
    funext x
    apply WithLp.ofLp_injective 2
    ext i
    simp [Matrix.toLpLin_apply, mulVec, dotProduct]
  rw [heq]
  have hc : Continuous fun x i ↦ ∑ j : Fin dim, σ x i j * (v x).ofLp j :=
    continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
      (hσ i j).mul ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ).continuous.comp hv)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dim ↦ ℝ)).symm.continuous.comp hc

private lemma continuous_deformationMatrix_entry
    {v : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)}
    (hv : ContDiff ℝ 1 v) (k j : Fin dim) :
    Continuous (fun x ↦ Matrix.deformationMatrix v x k j) := by
  have hdm : (fun x ↦ Matrix.deformationMatrix v x k j) = fun x ↦
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ)
        (fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))) := by
    ext x
    have hm := congrArg (fun w : EuclideanSpace ℝ (Fin dim) ↦ w.ofLp k)
      (Matrix.deformationMatrix_mulVec v x (EuclideanSpace.single j (1 : ℝ)))
    simpa [Matrix.toLpLin_apply, mulVec, dotProduct, PiLp.ofLp_single] using hm
  rw [hdm]
  exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ).continuous.comp
    ((hv.continuous_fderiv (by simp)).clm_apply continuous_const)

private lemma stressRow_inner_grad_coord
    {σ : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    {v : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} {x : EuclideanSpace ℝ (Fin dim)}
    (hσSymm : (σ x).IsSymm) (hv : DifferentiableAt ℝ v x) :
    (∑ i : Fin dim, ⟪gradient (fun y ↦ v y i) x, stressRow σ i x⟫_ℝ) =
      (σ x * symGrad v x).trace := by
  have hcomp : ∀ i j : Fin dim,
      fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single j (1 : ℝ)) =
        Matrix.deformationMatrix v x i j := fun i j ↦ by
    have hp : HasFDerivAt (fun y ↦ v y i) ((EuclideanSpace.proj i).comp (fderiv ℝ v x)) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ).hasFDerivAt.comp x
        hv.hasFDerivAt
    rw [hp.fderiv, ContinuousLinearMap.comp_apply]
    have hm := congrArg (fun w : EuclideanSpace ℝ (Fin dim) ↦ w.ofLp i)
      (Matrix.deformationMatrix_mulVec v x (EuclideanSpace.single j (1 : ℝ)))
    simpa [Matrix.toLpLin_apply, mulVec, dotProduct, PiLp.ofLp_single] using hm.symm
  have hlhs : (∑ i : Fin dim, ⟪gradient (fun y ↦ v y i) x, stressRow σ i x⟫_ℝ) =
      ∑ i : Fin dim, ∑ j : Fin dim, σ x i j * Matrix.deformationMatrix v x i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ).differentiableAt.comp x hv
    have hfd : ⟪gradient (fun y ↦ v y i) x, stressRow σ i x⟫_ℝ =
        fderiv ℝ (fun y ↦ v y i) x (stressRow σ i x) := by
      rw [← InnerProductSpace.toDual_apply_apply,
        ← (hasGradientAt_iff_hasFDerivAt.mp hvi.hasGradientAt).fderiv]
    rw [hfd, stressRow_eq_sum σ i x, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, hcomp i j]
  have hrhs : (σ x * symGrad v x).trace =
      ∑ i : Fin dim, ∑ j : Fin dim, σ x i j * Matrix.deformationMatrix v x i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, symGrad_def,
      Matrix.infinitesimalStrain_apply]
    have hsplit : (∑ i : Fin dim, ∑ j : Fin dim,
        σ x i j * ((1 / 2 : ℝ) * (Matrix.deformationMatrix v x j i +
          Matrix.deformationMatrix v x i j))) =
        (1 / 2 : ℝ) * (∑ i : Fin dim, ∑ j : Fin dim,
          σ x i j * Matrix.deformationMatrix v x j i) +
        (1 / 2 : ℝ) * (∑ i : Fin dim, ∑ j : Fin dim,
          σ x i j * Matrix.deformationMatrix v x i j) := by
      simp_rw [mul_add, mul_left_comm (σ x _ _) (1 / 2 : ℝ), Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hswap : (∑ i : Fin dim, ∑ j : Fin dim, σ x i j * Matrix.deformationMatrix v x j i) =
        ∑ i : Fin dim, ∑ j : Fin dim, σ x i j * Matrix.deformationMatrix v x i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hσSymm.apply i j]
    rw [hsplit, hswap]
    ring
  exact hlhs.trans hrhs.symm

/-- **Gauss–Green theorem for symmetric matrix stress fields**: on any smooth bounded domain
`Ω ⊆ ℝ^{dim}` (`dim ≥ 2`) with global defining function `ρ` (so outward unit normal is `-∇ρ`),
any `C¹` symmetric stress tensor field `σ` and `C¹` displacement `du` satisfy
`∫_Ω (σ : ε(du)) = ∫_Ω ⟨-div(σ), du⟩ + ∫_{∂Ω} ⟨σ · (-∇ρ), du⟩ dσ`. -/
theorem gaussGreen_stress_symGrad (hdim : 2 ≤ dim) {Ω : Set (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {σ : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hσ : ∀ i j, ContDiff ℝ 1 (fun x ↦ σ x i j))
    (hσSymm : ∀ x, (σ x).IsSymm)
    {du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} (hdu : ContDiff ℝ 1 du) :
    ∫ x in Ω, (σ x * symGrad du x).trace =
      (∫ x in Ω, ⟪-divSigma σ x, du x⟫_ℝ) +
        ∫ x, ⟪(σ x).toEuclideanLin (-gradient ρ x), du x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  let F : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim) :=
    fun x ↦ ∑ i : Fin dim, du x i • stressRow σ i x
  have hF : ContDiff ℝ 1 F := ContDiff.sum fun i _ ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ).contDiff.comp hdu).smul
      (contDiff_stressRow hσ i)
  have hgg := TauCeti.PDE.gaussGreen_smoothDomain hdim hΩ hρ_cd hρ_pos hρ_zero hρ_norm hF
  have hdiv : ∀ x, TauCeti.PDE.divVec F x =
      (σ x * symGrad du x).trace + ⟪divSigma σ x, du x⟫_ℝ := fun x ↦ by
    have hdiff_t : ∀ i ∈ (Finset.univ : Finset (Fin dim)),
        DifferentiableAt ℝ (fun y ↦ du y i • stressRow σ i y) x := fun i _ ↦
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ).differentiableAt.comp x
        (hdu.differentiable (by simp) x)).smul
        ((contDiff_stressRow hσ i).differentiable (by simp) x)
    rw [TauCeti.PDE.divVec_sum Finset.univ hdiff_t]
    have hterm : ∀ i : Fin dim,
        TauCeti.PDE.divVec (fun y ↦ du y i • stressRow σ i y) x =
          ⟪gradient (fun y ↦ du y i) x, stressRow σ i x⟫_ℝ +
            du x i * TauCeti.PDE.divVec (stressRow σ i) x := fun i ↦
      TauCeti.PDE.divVec_smul_fun
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ).differentiableAt.comp x
          (hdu.differentiable (by simp) x))
        ((contDiff_stressRow hσ i).differentiable (by simp) x)
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [stressRow_inner_grad_coord (hσSymm x) (hdu.differentiable (by simp) x)]
    congr 1
  have hsurf : (∫ x, ⟪F x, gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      -(∫ x, ⟪(σ x).toEuclideanLin (-gradient ρ x), du x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [sum_inner, map_neg, inner_neg_left, neg_neg]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      PiLp.smul_apply, smul_eq_mul, stressRow_apply, Matrix.toLpLin_apply, mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hσCont : Continuous (fun x ↦ (σ x * symGrad du x).trace) := by
    have he : ∀ i j : Fin dim, Continuous (fun x ↦ (σ x * symGrad du x) i j) := fun i j ↦ by
      simp_rw [Matrix.mul_apply, symGrad_def, Matrix.infinitesimalStrain_apply]
      exact continuous_finsetSum _ fun k _ ↦
        (hσ i k).continuous.mul (continuous_const.mul
          ((continuous_deformationMatrix_entry hdu k j).add
            (continuous_deformationMatrix_entry hdu j k)))
    rw [show (fun x ↦ (σ x * symGrad du x).trace) = fun x ↦ ∑ i : Fin dim, (σ x * symGrad du x) i i
      from funext fun x ↦ rfl]
    exact continuous_finsetSum _ fun i _ ↦ he i i
  have hint1 : IntegrableOn (fun x ↦ (σ x * symGrad du x).trace) Ω :=
    (hσCont.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hint2 : IntegrableOn (fun x ↦ ⟪divSigma σ x, du x⟫_ℝ) Ω :=
    (((contDiff_divSigma_coord hσ).inner hdu.continuous).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  simp_rw [hdiv] at hgg
  rw [integral_add hint1 hint2, hsurf, neg_neg] at hgg
  have hneg : (∫ x in Ω, ⟪-divSigma σ x, du x⟫_ℝ) = -(∫ x in Ω, ⟪divSigma σ x, du x⟫_ℝ) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ inner_neg_left ..
  linarith

/-- **Forward mechanical strong-to-weak implication (Formulation 2.4 ⇒ Formulation 2.3)**:
if `σ(x) = sigmaTotal(ε(u(x)), d(x); M)` has `C¹` entries on a smooth bounded domain `Ω`, satisfies
`-div(σ) = 0` in `Ω`, and `σ · (-∇ρ) = τ̄` on `Γ_N` while `du = 0` on `frontier Ω \ Γ_N`, then
`ℰ_u(u, d; du) = 0`. -/
theorem eulerLagrangeMech_eq_zero_of_strongForm (hdim : 2 ≤ dim)
    (lam mu chi xi kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {ρ : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x) (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {ΓN : Set (EuclideanSpace ℝ (Fin dim))} (hΓN : MeasurableSet ΓN)
    {tau u du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)}
    (d : TauCeti.W1p volume Ω 2) (dCont : EuclideanSpace ℝ (Fin dim) → ℝ)
    (hdEq : TauCeti.W1p.value d =ᵐ[volume.restrict Ω] dCont)
    (hσ : ∀ i j, ContDiff ℝ 1 fun x ↦
      sigmaTotal lam mu chi xi kappa (dCont x) (isHermitian_symGrad u x) M i j)
    (hdiv0 : ∀ x ∈ (Ω : Set _), -divSigma (fun y ↦
      sigmaTotal lam mu chi xi kappa (dCont y) (isHermitian_symGrad u y) M) x = 0)
    (htr : ∀ x ∈ frontier (Ω : Set _) ∩ ΓN,
      (sigmaTotal lam mu chi xi kappa (dCont x) (isHermitian_symGrad u x) M).toEuclideanLin
        (-gradient ρ x) = tau x)
    (hduDir : ∀ x ∈ frontier (Ω : Set _) \ ΓN, du x = 0)
    (hdu : ContDiff ℝ 1 du) (hM : M.IsSymm)
    (hPos : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaIsoPos lam mu (isHermitian_symGrad u x) * symGrad du x).trace) Ω volume)
    (hNeg : IntegrableOn (fun x ↦
      (sigmaIsoNeg lam mu (isHermitian_symGrad u x) * symGrad du x).trace) Ω volume)
    (hAniso : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaAniso chi xi (symGrad u x) M * symGrad du x).trace) Ω volume) :
    eulerLagrangeMech lam mu chi xi kappa M Ω ((TauCeti.PDE.surfaceMeasure Ω).restrict ΓN)
      tau u du d = 0 := by
  let σ : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ :=
    fun x ↦ sigmaTotal lam mu chi xi kappa (dCont x) (isHermitian_symGrad u x) M
  rw [eulerLagrangeMech_eq_sigmaTotal lam mu chi xi kappa M Ω _ tau u du d hPos hNeg hAniso]
  have hcongr : (∫ x in Ω, (sigmaTotal lam mu chi xi kappa (TauCeti.W1p.value d x)
      (isHermitian_symGrad u x) M * symGrad du x).trace ∂volume) =
      ∫ x in (Ω : Set _), (σ x * symGrad du x).trace := by
    refine integral_congr_ae ?_
    filter_upwards [hdEq] with x hx
    rw [hx]
  rw [hcongr, gaussGreen_stress_symGrad hdim hΩ hρ_cd hρ_pos hρ_zero hρ_norm hσ
    (fun x ↦ isSymm_sigmaTotal lam mu chi xi kappa (dCont x) (isHermitian_symGrad u x) hM) hdu]
  have hvol0 : (∫ x in (Ω : Set _), ⟪-divSigma σ x, du x⟫_ℝ) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hdiv0 x hx, inner_zero_left]
  have hsurfEq : (∫ x, ⟪(σ x).toEuclideanLin (-gradient ρ x), du x⟫_ℝ
      ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      ∫ x, ⟪tau x, du x⟫_ℝ ∂((TauCeti.PDE.surfaceMeasure Ω).restrict ΓN) := by
    have hfin : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure (Ω : Set _)) :=
      TauCeti.PDE.isFiniteMeasure_surfaceMeasure hdim hΩ
    have hfrCpt : IsCompact (frontier (Ω : Set _)) :=
      hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have hgradρ : Continuous (gradient ρ) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hρ_cd.continuous_fderiv (by simp))
    have hLcont : Continuous fun x ↦ ⟪(σ x).toEuclideanLin (-gradient ρ x), du x⟫_ℝ :=
      (continuous_toEuclideanLin_comp (fun i j ↦ (hσ i j).continuous) hgradρ.neg).inner
        hdu.continuous
    have hLint : Integrable (fun x ↦ ⟪(σ x).toEuclideanLin (-gradient ρ x), du x⟫_ℝ)
        (TauCeti.PDE.surfaceMeasure Ω) := by
      obtain ⟨C, hC⟩ := hfrCpt.exists_bound_of_continuousOn hLcont.continuousOn
      refine Integrable.of_bound hLcont.aestronglyMeasurable C ?_
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier
        (Ω : Set (EuclideanSpace ℝ (Fin dim)))] with x hx
      exact hC x hx
    rw [← integral_indicator hΓN]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier
      (Ω : Set (EuclideanSpace ℝ (Fin dim)))] with x hxfr
    by_cases hxG : x ∈ ΓN
    · rw [Set.indicator_of_mem hxG, htr x ⟨hxfr, hxG⟩]
    · rw [Set.indicator_of_notMem hxG, hduDir x ⟨hxfr, hxG⟩, inner_zero_right]
  rw [hvol0, zero_add, hsurfEq, sub_self]

/-- **Converse mechanical weak-to-strong interior equilibrium (Formulation 2.3 ⇒ Formulation 2.4)**:
if `σ` has `C¹` entries and is symmetric on `Ω`, and `∫_Ω (σ : ε(du)) = 0` for all smooth
compactly supported variations `du` inside `Ω`, then `-div(σ) = 0` everywhere on `Ω`. -/
theorem divSigma_eq_zero_of_weakMech (hdim : 2 ≤ dim)
    {Ω : Set (EuclideanSpace ℝ (Fin dim))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {σ : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hσ : ∀ i j, ContDiff ℝ 1 (fun x ↦ σ x i j))
    (hσSymm : ∀ x, (σ x).IsSymm)
    (hweak : ∀ du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim),
      ContDiff ℝ ∞ du → HasCompactSupport du → tsupport du ⊆ Ω →
        ∫ x in Ω, (σ x * symGrad du x).trace = 0) :
    ∀ x ∈ Ω, -divSigma σ x = 0 := by
  have hae : ∀ i : Fin dim, ∀ᵐ x ∂volume, x ∈ Ω → -(divSigma σ x).ofLp i = 0 := by
    intro i
    refine hΩ.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun g hg hgc hgs ↦ ?_
    · exact (((((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ).continuous.comp
        (contDiff_divSigma_coord hσ)).neg).continuousOn.integrableOn_compact
        (μ := volume) hΩ.isCompact_closure).mono_set subset_closure).locallyIntegrableOn
    · let ei : EuclideanSpace ℝ (Fin dim) := EuclideanSpace.single i 1
      let du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim) := fun x ↦ g x • ei
      have hdu_cd : ContDiff ℝ ∞ du := hg.smul contDiff_const
      have hdu_cs : HasCompactSupport du := hgc.smul_right
      have hdu_supp : tsupport du ⊆ Ω := (tsupport_smul_subset_left _ _).trans hgs
      have hgg := gaussGreen_stress_symGrad hdim hΩ hρ_cd hρ_pos hρ_zero hρ_norm hσ hσSymm
        (hdu_cd.of_le (by simp))
      have hsurf0 : (∫ x, ⟪(σ x).toEuclideanLin (-gradient ρ x), du x⟫_ℝ
          ∂(TauCeti.PDE.surfaceMeasure Ω)) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxfr
        have hxnot : x ∉ tsupport du := fun h ↦ hxfr.2 (hΩ.isOpen.interior_eq.symm ▸ hdu_supp h)
        change ⟪(σ x).toEuclideanLin (-gradient ρ x), du x⟫_ℝ = 0
        rw [image_eq_zero_of_notMem_tsupport hxnot, inner_zero_right]
      have hwk := hweak du hdu_cd hdu_cs hdu_supp
      rw [hwk, hsurf0, add_zero] at hgg
      have hpt : ∀ x, g x • (-(divSigma σ x).ofLp i) = ⟪-divSigma σ x, du x⟫_ℝ := fun x ↦ by
        simp only [du, inner_neg_left, real_inner_smul_right, smul_eq_mul, ei,
          EuclideanSpace.inner_single_right, one_mul, conj_trivial]
        ring
      have hzero_out : ∀ x ∉ Ω, g x • (-(divSigma σ x).ofLp i) = 0 := fun x hx ↦ by
        have hxnot : x ∉ tsupport g := fun h ↦ hx (hgs h)
        rw [image_eq_zero_of_notMem_tsupport hxnot, zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
      calc ∫ x in Ω, g x • (-(divSigma σ x).ofLp i)
          = ∫ x in Ω, ⟪-divSigma σ x, du x⟫_ℝ :=
              setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ hpt x
        _ = 0 := hgg.symm
  intro x hx
  have hall : ∀ i : Fin dim, -(divSigma σ x).ofLp i = 0 := fun i ↦ by
    have hcont : Continuous (fun y ↦ -(divSigma σ y).ofLp i) :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ).continuous.comp
        (contDiff_divSigma_coord hσ)).neg
    have hmem : {y ∈ Ω | -(divSigma σ y).ofLp i ≠ 0} = ∅ := by
      by_contra hne
      obtain ⟨y, hyΩ, hyne⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hopen : IsOpen (Ω ∩ {y | -(divSigma σ y).ofLp i ≠ 0}) :=
        hΩ.isOpen.inter (isOpen_ne.preimage hcont)
      have hpos : 0 < volume (Ω ∩ {y | -(divSigma σ y).ofLp i ≠ 0}) :=
        hopen.measure_pos volume ⟨y, hyΩ, hyne⟩
      have h0 : volume (Ω ∩ {y | -(divSigma σ y).ofLp i ≠ 0}) = 0 :=
        measure_mono_null (fun _ h ↦ not_imp.mpr h) (ae_iff.mp (hae i))
      exact hpos.ne' h0
    have hsub : x ∉ {y ∈ Ω | -(divSigma σ y).ofLp i ≠ 0} := by rw [hmem]; exact Set.notMem_empty x
    by_contra hne
    exact hsub ⟨hx, hne⟩
  apply WithLp.ofLp_injective 2
  ext i
  exact hall i

/-- **Converse mechanical weak-to-strong Neumann traction boundary condition**: if `-div(σ) = 0` on
`Ω` and `∫_Ω (σ : ε(du)) - ∫_{∂Ω} ⟨τ̄, du⟩ dσ = 0` for all smooth `du` vanishing outside a
subset `U ⊆ Γ_N` open in `ℝ^{dim}` (disjoint from `Γ_D`), then `σ · (-∇ρ) = τ̄` everywhere on
`frontier Ω ∩ U`. -/
theorem traction_eq_of_weakMech (hdim : 2 ≤ dim)
    {Ω : Set (EuclideanSpace ℝ (Fin dim))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {σ : EuclideanSpace ℝ (Fin dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (hσ : ∀ i j, ContDiff ℝ 1 (fun x ↦ σ x i j))
    (hσSymm : ∀ x, (σ x).IsSymm) (hdiv0 : ∀ x ∈ Ω, -divSigma σ x = 0)
    {U : Set (EuclideanSpace ℝ (Fin dim))} (hU : IsOpen U)
    {tau : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)} (htau : ContinuousOn tau U)
    (hweak : ∀ du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim),
      ContDiff ℝ ∞ du → HasCompactSupport du → tsupport du ⊆ U →
        ∫ x in Ω, (σ x * symGrad du x).trace =
          ∫ x, ⟪tau x, du x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) :
    ∀ x ∈ frontier Ω ∩ U, (σ x).toEuclideanLin (-gradient ρ x) = tau x := by
  intro x₀ ⟨hx₀fr, hx₀U⟩
  by_contra hne
  have hDiff : (σ x₀).toEuclideanLin (-gradient ρ x₀) - tau x₀ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨i, hi⟩ : ∃ i : Fin dim,
      ((σ x₀).toEuclideanLin (-gradient ρ x₀) - tau x₀).ofLp i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hDiff (WithLp.ofLp_injective 2 (funext hall))
  let g : EuclideanSpace ℝ (Fin dim) → ℝ :=
    fun x ↦ ((σ x).toEuclideanLin (-gradient ρ x) - tau x).ofLp i
  have hg_cont : ContinuousOn g U := by
    have hgradρ : Continuous (gradient ρ) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hρ_cd.continuous_fderiv (by simp))
    have hlin := continuous_toEuclideanLin_comp (fun a b ↦ (hσ a b).continuous) hgradρ.neg
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ).continuous.comp_continuousOn
      (hlin.continuousOn.sub htau)
  set s : ℝ := if 0 < g x₀ then 1 else -1
  have hsg_pos : 0 < s * g x₀ := by
    by_cases h : 0 < g x₀
    · simp [s, h]
    · have hlt : g x₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hi
      simp [s, h, hlt]
  set c : ℝ := (s * g x₀) / 2
  have hc_pos : 0 < c := half_pos hsg_pos
  have hnhds : ∃ r > 0, Metric.ball x₀ r ⊆ U ∧ ∀ x ∈ Metric.ball x₀ r, c < s * g x := by
    obtain ⟨rU, hrU, hrU_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
    have hg_at : ContinuousAt (fun x ↦ s * g x) x₀ :=
      (continuousOn_const.mul hg_cont).continuousAt (hU.mem_nhds hx₀U)
    have hev : ∀ᶠ x in 𝓝 x₀, dist (s * g x) (s * g x₀) < c :=
      (Metric.tendsto_nhds.mp hg_at.tendsto) c hc_pos
    obtain ⟨rc, hrc, hrc_lt⟩ := Metric.nhds_basis_ball.mem_iff.mp hev
    refine ⟨min rU rc, lt_min hrU hrc,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hrU_sub, fun x hx ↦ ?_⟩
    have hlt := hrc_lt (Metric.ball_subset_ball (min_le_right _ _) hx)
    change dist (s * g x) (s * g x₀) < c at hlt
    rw [Real.dist_eq] at hlt
    dsimp only [c] at hlt ⊢
    linarith [(abs_sub_lt_iff.mp hlt).2]
  obtain ⟨r, hr, hrU, hrc⟩ := hnhds
  let bump : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
  let ei : EuclideanSpace ℝ (Fin dim) := EuclideanSpace.single i 1
  let du : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim) := fun x ↦ (s * bump x) • ei
  have hdu_cd : ContDiff ℝ ∞ du := (contDiff_const.mul bump.contDiff).smul contDiff_const
  have hdu_cs : HasCompactSupport du := bump.hasCompactSupport.mul_left.smul_right
  have hdu_supp : tsupport du ⊆ U := by
    refine (tsupport_smul_subset_left _ _).trans
      ((tsupport_mul_subset_right (g := (bump : EuclideanSpace ℝ (Fin dim) → ℝ))).trans ?_)
    rw [bump.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change 3 * r / 4 < r; linarith)).trans hrU
  have hgg := gaussGreen_stress_symGrad hdim hΩ hρ_cd hρ_pos hρ_zero hρ_norm hσ hσSymm
    (hdu_cd.of_le (by simp))
  have hvol0 : (∫ x in Ω, ⟪-divSigma σ x, du x⟫_ℝ) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hdiv0 x hx, inner_zero_left]
  have hwk := hweak du hdu_cd hdu_cs hdu_supp
  rw [hvol0, zero_add] at hgg
  have hfin : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
    TauCeti.PDE.isFiniteMeasure_surfaceMeasure hdim hΩ
  have hfrCpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hrew : (fun x ↦ ⟪(σ x).toEuclideanLin (-gradient ρ x), du x⟫_ℝ - ⟪tau x, du x⟫_ℝ) =
      fun x ↦ bump x * (s * g x) := by
    ext x
    rw [← inner_sub_left]
    simp only [du, real_inner_smul_right, ei, EuclideanSpace.inner_single_right, one_mul,
      conj_trivial]
    dsimp [g]
    ring
  have hL : Integrable (fun x ↦ ⟪(σ x).toEuclideanLin (-gradient ρ x), du x⟫_ℝ)
      (TauCeti.PDE.surfaceMeasure Ω) := by
    have hgradρ : Continuous (gradient ρ) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hρ_cd.continuous_fderiv (by simp))
    have hlin := continuous_toEuclideanLin_comp (fun a b ↦ (hσ a b).continuous) hgradρ.neg
    have hcontL : Continuous fun x ↦ ⟪(σ x).toEuclideanLin (-gradient ρ x), du x⟫_ℝ :=
      hlin.inner hdu_cd.continuous
    obtain ⟨C, hC⟩ := hfrCpt.exists_bound_of_continuousOn hcontL.continuousOn
    refine Integrable.of_bound hcontL.aestronglyMeasurable C ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    exact hC x hx
  have hR : Integrable (fun x ↦ ⟪tau x, du x⟫_ℝ) (TauCeti.PDE.surfaceMeasure Ω) := by
    have hc : Continuous fun x ↦ ⟪tau x, du x⟫_ℝ := by
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      by_cases hx : x ∈ Metric.ball x₀ r
      · exact (htau.inner hdu_cd.continuous.continuousOn).continuousAt
          (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) hrU)
      · have hnot : ∀ᶠ y in 𝓝 x, y ∉ tsupport du := by
          have h0 : x ∉ Metric.closedBall x₀ (3 * r / 4) := fun hm ↦
            hx (Metric.closedBall_subset_ball (by linarith) hm)
          have ho : IsOpen (Metric.closedBall x₀ (3 * r / 4))ᶜ :=
            Metric.isClosed_closedBall.isOpen_compl
          filter_upwards [ho.mem_nhds h0] with y hy hyt
          apply hy
          have hy1 : y ∈ tsupport (fun z ↦ s * bump z) := tsupport_smul_subset_left _ _ hyt
          have hy2 : y ∈ tsupport (bump : EuclideanSpace ℝ (Fin dim) → ℝ) :=
            tsupport_mul_subset_right hy1
          rwa [bump.tsupport_eq] at hy2
        exact continuousAt_const.congr (hnot.mono fun y hy ↦ by
          have hdu0 : du y = 0 := image_eq_zero_of_notMem_tsupport hy
          dsimp only; rw [hdu0, inner_zero_right])
    obtain ⟨C, hC⟩ := hfrCpt.exists_bound_of_continuousOn hc.continuousOn
    refine Integrable.of_bound hc.aestronglyMeasurable C ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    exact hC x hx
  have hsurf_sub : ∫ x, bump x * (s * g x) ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
    rw [← hrew, integral_sub hL hR, ← hgg, hwk, sub_self]
  have hint_pos : Integrable (fun x ↦ bump x * (s * g x)) (TauCeti.PDE.surfaceMeasure Ω) :=
    hrew ▸ (hL.sub hR)
  have hnonneg : ∀ x, 0 ≤ bump x * (s * g x) := fun x ↦ by
    by_cases hx : x ∈ Metric.ball x₀ r
    · exact mul_nonneg bump.nonneg (hc_pos.trans (hrc x hx)).le
    · have h0 : bump x = 0 := bump.zero_of_le_dist (by
        have hle : r ≤ dist x x₀ := by rwa [Metric.mem_ball, not_lt] at hx
        change 3 * r / 4 ≤ dist x x₀
        linarith)
      simp [h0]
  have hlower : ∫ x in Metric.ball x₀ (r / 2), c ∂(TauCeti.PDE.surfaceMeasure Ω) ≤
      ∫ x, bump x * (s * g x) ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    calc ∫ x in Metric.ball x₀ (r / 2), c ∂(TauCeti.PDE.surfaceMeasure Ω)
        ≤ ∫ x in Metric.ball x₀ (r / 2), bump x * (s * g x) ∂(TauCeti.PDE.surfaceMeasure Ω) := by
          refine setIntegral_mono_on (integrableOn_const (measure_lt_top _ _).ne)
            hint_pos.integrableOn Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
          rw [bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]
          exact (hrc x (Metric.ball_subset_ball (half_le_self hr.le) hx)).le
      _ ≤ ∫ x, bump x * (s * g x) ∂(TauCeti.PDE.surfaceMeasure Ω) :=
          setIntegral_le_integral hint_pos (Eventually.of_forall hnonneg)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, hsurf_sub] at hlower
  have hpos_m : 0 < (TauCeti.PDE.surfaceMeasure Ω (Metric.ball x₀ (r / 2))).toReal :=
    ENNReal.toReal_pos (TauCeti.PDE.surfaceMeasure_ball_pos hdim hΩ hx₀fr (half_pos hr)).ne'
      (measure_lt_top _ _).ne
  nlinarith

end MechanicalStrongForm

/-! ### 2. Anisotropic Phase-Field Strong Operator, `H¹` IBP, and KKT Complementarity -/

section AnisotropicPhaseStrongForm

variable {dim : ℕ}

/-- Anisotropic divergence operator `div((I + α M) ∇d)(x)` appearing in the strong-form
anisotropic phase-field PDE (`\label{form_4}`, `\label{eq29_H5}`). -/
def divAnisoGrad (alpha : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim)) : ℝ :=
  TauCeti.PDE.divVec
    (fun y ↦ ((1 : Matrix (Fin dim) (Fin dim) ℝ) + alpha • M).toEuclideanLin (gradient dFun y))
    x

theorem divAnisoGrad_def (alpha : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim)) :
    divAnisoGrad alpha M dFun x = TauCeti.PDE.divVec (fun y ↦
      ((1 : Matrix (Fin dim) (Fin dim) ℝ) + alpha • M).toEuclideanLin (gradient dFun y)) x := by
  rfl

private lemma toEuclideanLin_one_add_smul (alpha : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (v : EuclideanSpace ℝ (Fin dim)) :
    ((1 : Matrix (Fin dim) (Fin dim) ℝ) + alpha • M).toEuclideanLin v =
      v + alpha • M.toEuclideanLin v := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toLpLin_apply, mulVec, dotProduct, Finset.mul_sum]

private lemma contDiff_gradient_of_contDiff2 {dFun : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hd : ContDiff ℝ 2 dFun) : ContDiff ℝ 1 (gradient dFun) := by
  have heq : gradient dFun =
      fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dim))).symm
        (fderiv ℝ dFun y) := rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dim))).symm.contDiff.comp
    (hd.fderiv_right (m := 1) (by norm_num))

/-- Decomposition `div((I + α M) ∇d) = Δd + α div(M ∇d)` for `C²` scalar fields `d`. -/
theorem divAnisoGrad_eq_laplacian_add (alpha : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    {dFun : EuclideanSpace ℝ (Fin dim) → ℝ} {x : EuclideanSpace ℝ (Fin dim)}
    (hd : ContDiffAt ℝ 2 dFun x) :
    divAnisoGrad alpha M dFun x = Laplacian.laplacian dFun x +
      alpha * TauCeti.PDE.divVec (fun y ↦ M.toEuclideanLin (gradient dFun y)) x := by
  have hgrad_at : DifferentiableAt ℝ (gradient dFun) x := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ dFun) x :=
      (hd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    exact (InnerProductSpace.toDual ℝ _).symm.differentiableAt.comp x hfd
  let LM : EuclideanSpace ℝ (Fin dim) →L[ℝ] EuclideanSpace ℝ (Fin dim) :=
    M.toEuclideanLin.toContinuousLinearMap
  have hMgrad_at : DifferentiableAt ℝ (fun y ↦ M.toEuclideanLin (gradient dFun y)) x :=
    LM.differentiableAt.comp x hgrad_at
  have hsplit : (fun y ↦ ((1 : Matrix (Fin dim) (Fin dim) ℝ) + alpha • M).toEuclideanLin
      (gradient dFun y)) =
      fun y ↦ gradient dFun y + (alpha • fun y ↦ M.toEuclideanLin (gradient dFun y)) y :=
    funext fun y ↦ toEuclideanLin_one_add_smul alpha M (gradient dFun y)
  rw [divAnisoGrad_def, hsplit,
    TauCeti.PDE.divVec_add hgrad_at (hMgrad_at.const_smul alpha),
    TauCeti.PDE.divVec_gradient_eq_laplacian hd]
  change Laplacian.laplacian dFun x +
      TauCeti.PDE.divVec (fun y ↦ alpha • M.toEuclideanLin (gradient dFun y)) x = _
  rw [TauCeti.PDE.divVec_smul_fun (differentiableAt_const alpha) hMgrad_at]
  simp [gradient]

private lemma continuous_divAnisoGrad (alpha : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    {dFun : EuclideanSpace ℝ (Fin dim) → ℝ} (hd : ContDiff ℝ 2 dFun) :
    Continuous (divAnisoGrad alpha M dFun) := by
  let L : EuclideanSpace ℝ (Fin dim) →L[ℝ] EuclideanSpace ℝ (Fin dim) :=
    ((1 : Matrix (Fin dim) (Fin dim) ℝ) + alpha • M).toEuclideanLin.toContinuousLinearMap
  exact TauCeti.PDE.continuous_divVec (L.contDiff.comp (contDiff_gradient_of_contDiff2 hd))

/-- Functional derivative `δ_d γ_l(d, ∇d; M) = (1 / l) ((d - 1) - l² div((I + α M) ∇d))`
of the anisotropic crack surface density (`\label{eq29_H5}`). -/
def deltaGammaL (l alpha : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim)) : ℝ :=
  (1 / l) * ((dFun x - 1) - l ^ 2 * divAnisoGrad alpha M dFun x)

theorem deltaGammaL_def (l alpha : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim)) :
    deltaGammaL l alpha M dFun x =
      (1 / l) * ((dFun x - 1) - l ^ 2 * divAnisoGrad alpha M dFun x) := by rfl

theorem deltaGammaL_eq_laplacian (l alpha : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) {dFun : EuclideanSpace ℝ (Fin dim) → ℝ}
    {x : EuclideanSpace ℝ (Fin dim)} (hd : ContDiffAt ℝ 2 dFun x) :
    deltaGammaL l alpha M dFun x = (1 / l) * ((dFun x - 1) -
      l ^ 2 * Laplacian.laplacian dFun x -
      alpha * l ^ 2 * TauCeti.PDE.divVec (fun y ↦ M.toEuclideanLin (gradient dFun y)) x) := by
  rw [deltaGammaL_def, divAnisoGrad_eq_laplacian_add alpha M hd]
  ring

/-- Strong-form Euler–Lagrange phase-field residual
`δ_d w = 2 (1 - κ) d_+ (Ψ^{iso,+} + Ψ^{aniso}) + G_c δ_d γ_l` (Formulation 2.4).
Nonnegativity of `-δ_d w` corresponds to `strongPhaseResidual ≤ 0`. -/
def strongPhaseResidual (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim)) : ℝ :=
  2 * (1 - kappa) * macaulayPos (dFun x) *
    (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) +
    Gc * deltaGammaL l alpha M dFun x

theorem strongPhaseResidual_def (lam mu chi xi kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim)) :
    strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x =
      2 * (1 - kappa) * macaulayPos (dFun x) *
        (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) +
        Gc * deltaGammaL l alpha M dFun x := by rfl

/-- Strong-form history-driven phase-field residual
`2 (1 - κ) H d_+ + (d - 1) - l² div((I + α M) ∇d)` corresponding to `phaseFieldResidualPos`. -/
def strongPhaseHistoryResidual (l alpha kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (H dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim)) : ℝ :=
  2 * (1 - kappa) * H x * macaulayPos (dFun x) + (dFun x - 1) -
    l ^ 2 * divAnisoGrad alpha M dFun x

theorem strongPhaseHistoryResidual_def (l alpha kappa : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (H dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim)) :
    strongPhaseHistoryResidual l alpha kappa M H dFun x =
      2 * (1 - kappa) * H x * macaulayPos (dFun x) + (dFun x - 1) -
        l ^ 2 * divAnisoGrad alpha M dFun x := by rfl

theorem strongPhaseHistoryResidual_eq_deltaGammaL (l alpha kappa : ℝ) (hl : l ≠ 0)
    (M : Matrix (Fin dim) (Fin dim) ℝ) (H dFun : EuclideanSpace ℝ (Fin dim) → ℝ)
    (x : EuclideanSpace ℝ (Fin dim)) :
    strongPhaseHistoryResidual l alpha kappa M H dFun x =
      2 * (1 - kappa) * H x * macaulayPos (dFun x) + l * deltaGammaL l alpha M dFun x := by
  rw [strongPhaseHistoryResidual_def, deltaGammaL_def]
  field_simp [hl]
  ring

/-- Homogeneous conormal Neumann boundary flux `⟨(I + α M) ∇d, -∇ρ⟩ = (I + α M) ∇d · n`
on `∂Ω`, where `n = -∇ρ` is the outward unit normal (`\label{eq30}`). -/
def conormalPhaseFlux (alpha : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ρ dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim)) : ℝ :=
  ⟪((1 : Matrix (Fin dim) (Fin dim) ℝ) + alpha • M).toEuclideanLin (gradient dFun x),
    -gradient ρ x⟫_ℝ

theorem conormalPhaseFlux_def (alpha : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    (ρ dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (x : EuclideanSpace ℝ (Fin dim)) :
    conormalPhaseFlux alpha M ρ dFun x =
      ⟪((1 : Matrix (Fin dim) (Fin dim) ℝ) + alpha • M).toEuclideanLin (gradient dFun x),
        -gradient ρ x⟫_ℝ := by rfl

private lemma continuous_conormalPhaseFlux (alpha : ℝ) (M : Matrix (Fin dim) (Fin dim) ℝ)
    {ρ dFun : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hdFun : ContDiff ℝ 2 dFun) :
    Continuous (conormalPhaseFlux alpha M ρ dFun) := by
  let L : EuclideanSpace ℝ (Fin dim) →L[ℝ] EuclideanSpace ℝ (Fin dim) :=
    ((1 : Matrix (Fin dim) (Fin dim) ℝ) + alpha • M).toEuclideanLin.toContinuousLinearMap
  have hgradρ : Continuous (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hρ_cd.continuous_fderiv (by simp))
  exact (L.continuous.comp (contDiff_gradient_of_contDiff2 hdFun).continuous).inner hgradρ.neg

private lemma w1p_of_contDiff {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {f : EuclideanSpace ℝ (Fin dim) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ v : TauCeti.W1p volume Ω 2,
      TauCeti.W1p.value v =ᵐ[volume.restrict (Ω : Set _)] f ∧
      TauCeti.W1p.gradient v =ᵐ[volume.restrict (Ω : Set _)] gradient f :=
  TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ hf.contDiffOn
    hΩ.isCompact_closure subset_closure (Set.subset_univ _)

private lemma w1p_gradient_ae_eq_of_contDiff {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {d : TauCeti.W1p volume Ω 2} {dFun : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hdFun : ContDiff ℝ 1 dFun)
    (hdVal : TauCeti.W1p.value d =ᵐ[volume.restrict (Ω : Set _)] dFun) :
    TauCeti.W1p.gradient d =ᵐ[volume.restrict (Ω : Set _)] gradient dFun := by
  obtain ⟨v, hvVal, hvGrad⟩ := w1p_of_contDiff hΩ hdFun
  have hdv : d = v := TauCeti.W1p.ext_value (Lp.ext (hdVal.trans hvVal.symm))
  rwa [hdv]

private lemma inner_symm_matrix {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.IsSymm)
    (a b : EuclideanSpace ℝ (Fin dim)) :
    ⟪a, M.toEuclideanLin b⟫_ℝ = ⟪M.toEuclideanLin a, b⟫_ℝ := by
  have h1 : ⟪a, M.toEuclideanLin b⟫_ℝ =
      ∑ i : Fin dim, ∑ j : Fin dim, M i j * a.ofLp i * b.ofLp j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ⟪M.toEuclideanLin a, b⟫_ℝ =
      ∑ i : Fin dim, ∑ j : Fin dim, M i j * a.ofLp i * b.ofLp j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, mulVec]
    have h2a : (∑ i : Fin dim, b.ofLp i * ∑ j : Fin dim, M i j * a.ofLp j) =
        ∑ i : Fin dim, ∑ j : Fin dim, M i j * a.ofLp j * b.ofLp i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2a, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hM.apply j i]
  exact h1.trans h2.symm

private lemma w1p_aniso_grad_ibp (hdim : 2 ≤ dim) (alpha : ℝ)
    {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.IsSymm)
    {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {ρ : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    (d : TauCeti.W1p volume Ω 2) (dFun : EuclideanSpace ℝ (Fin dim) → ℝ)
    (hdFun : ContDiff ℝ 2 dFun)
    (hdVal : TauCeti.W1p.value d =ᵐ[volume.restrict (Ω : Set _)] dFun)
    (vd : TauCeti.W1p volume Ω 2) :
    ∫ x in (Ω : Set _), (⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ +
      alpha * ⟪TauCeti.W1p.gradient d x, M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ) =
      -(∫ x in (Ω : Set _), divAnisoGrad alpha M dFun x * TauCeti.W1p.value vd x) +
        ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vd x *
          conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin dim))) < ⊤) :=
    ⟨hΩ.isBounded.measure_lt_top⟩
  let c1 : TauCeti.W1p volume Ω 2 := TauCeti.W1p.const (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim) := fun y ↦
    ((1 : Matrix (Fin dim) (Fin dim) ℝ) + alpha • M).toEuclideanLin (gradient dFun y)
  let L : EuclideanSpace ℝ (Fin dim) →L[ℝ] EuclideanSpace ℝ (Fin dim) :=
    ((1 : Matrix (Fin dim) (Fin dim) ℝ) + alpha • M).toEuclideanLin.toContinuousLinearMap
  have hw : ContDiff ℝ 1 w := L.contDiff.comp (contDiff_gradient_of_contDiff2 hdFun)
  have hdGrad := w1p_gradient_ae_eq_of_contDiff hΩ (hdFun.of_le (by simp)) hdVal
  have hlhs : (∫ x in (Ω : Set _), (⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ +
      alpha * ⟪TauCeti.W1p.gradient d x, M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ)) =
      ∫ x in (Ω : Set _), ⟪TauCeti.W1p.gradient vd x, w x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hdGrad] with x hx
    rw [hx, real_inner_comm]
    dsimp only [w]
    rw [toEuclideanLin_one_add_smul, inner_add_right, real_inner_smul_right,
      inner_symm_matrix hM, real_inner_comm (M.toEuclideanLin (gradient dFun x))]
  have hibp := TauCeti.PDE.ibp_w1p_mul_contDiff hdim hΩ hρ_cd hρ_pos hρ_zero hρ_norm hw c1 vd
  have hc1_val : TauCeti.W1p.value c1 =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin dim)))]
      fun _ ↦ (1 : ℝ) := by
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin dim)))) (1 : ℝ)
  have hc1_grad : TauCeti.W1p.gradient c1 =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin dim)))]
      0 := by
    rw [TauCeti.W1p.gradient_const]
    exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin dim)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin dim))))
  have hc1_tr : TauCeti.PDE.smoothDomainTrace hdim hΩ c1 =ᵐ[TauCeti.PDE.surfaceMeasure Ω]
      fun _ ↦ (1 : ℝ) :=
    TauCeti.PDE.smoothDomainTrace_ae_eq_of_continuousOn hdim hΩ continuousOn_const hc1_val
  have hw_mem : MemLp w 2 (volume.restrict (Ω : Set _)) :=
    hw.continuous.continuousOn.memLp_restrict_of_subset_isCompact hΩ.isCompact_closure
      Ω.isOpen.measurableSet subset_closure 2
  have hdiv_mem : MemLp (TauCeti.PDE.divVec w) 2 (volume.restrict (Ω : Set _)) :=
    (TauCeti.PDE.continuous_divVec hw).continuousOn.memLp_restrict_of_subset_isCompact
      hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
  have hi1 : IntegrableOn (fun x ↦ ⟪TauCeti.W1p.gradient vd x, w x⟫_ℝ) Ω volume :=
    (Lp.memLp (TauCeti.W1p.gradient vd)).integrable_inner hw_mem
  have hi2 : IntegrableOn (fun x ↦ divAnisoGrad alpha M dFun x * TauCeti.W1p.value vd x)
      (Ω : Set (EuclideanSpace ℝ (Fin dim))) volume := by
    refine ((Lp.memLp (TauCeti.W1p.value vd)).integrable_mul hdiv_mem).congr ?_
    filter_upwards with x
    rw [divAnisoGrad_def]
    dsimp only [w]
    simp only [Pi.mul_apply]
    ring
  have hibpL : (∫ x in (Ω : Set _),
      (TauCeti.W1p.value c1 x * ⟪TauCeti.W1p.gradient vd x, w x⟫_ℝ +
        TauCeti.W1p.value vd x * ⟪TauCeti.W1p.gradient c1 x, w x⟫_ℝ +
        TauCeti.W1p.value c1 x * TauCeti.W1p.value vd x * TauCeti.PDE.divVec w x)) =
      (∫ x in (Ω : Set _), ⟪TauCeti.W1p.gradient vd x, w x⟫_ℝ) +
        ∫ x in (Ω : Set _), divAnisoGrad alpha M dFun x * TauCeti.W1p.value vd x := by
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [hc1_val, hc1_grad] with x hv hg
    simp only [hv, hg, Pi.zero_apply, inner_zero_left, mul_zero, one_mul, add_zero]
    rw [divAnisoGrad_def]
    dsimp only [w]
    ring
  have hibpR : -(∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ c1 x *
      TauCeti.PDE.smoothDomainTrace hdim hΩ vd x *
      ⟪w x, gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vd x *
        conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hc1_tr] with x htr
    rw [htr, one_mul, conormalPhaseFlux_def]
    dsimp only [w]
    rw [inner_neg_right, mul_neg]
  rw [hibpL, hibpR] at hibp
  rw [hlhs]
  linarith

/-- **Strong-form `H¹` integration by parts for `eulerLagrangePhase` (Formulation 2.3 → 2.4)**:
for a `C²` phase field `dFun` representing `d ∈ H¹(Ω)` and symmetric `M`,
`ℰ_d(u, d; vd) = ∫_Ω strongPhaseResidual * vd + G_c l ∫_{∂Ω} (Tr vd) * conormalPhaseFlux dσ`. -/
theorem eulerLagrangePhase_eq_strongForm_ibp (hdim : 2 ≤ dim)
    (lam mu chi xi kappa alpha l Gc : ℝ) {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.IsSymm)
    (hl : l ≠ 0) {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {ρ : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (d : TauCeti.W1p volume Ω 2) (dFun : EuclideanSpace ℝ (Fin dim) → ℝ)
    (hdFun : ContDiff ℝ 2 dFun)
    (hdVal : TauCeti.W1p.value d =ᵐ[volume.restrict (Ω : Set _)] dFun)
    (vd : TauCeti.W1p volume Ω 2)
    (hDriveInt : IntegrableOn (fun x ↦ macaulayPos (dFun x) *
      (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) *
      TauCeti.W1p.value vd x) Ω volume) :
    eulerLagrangePhase lam mu chi xi kappa alpha l Gc M Ω u d vd =
      (∫ x in (Ω : Set _),
        strongPhaseResidual lam mu chi xi kappa alpha l Gc M u dFun x *
          TauCeti.W1p.value vd x ∂volume) +
      (Gc * l) * ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vd x *
        conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin dim))) < ⊤) :=
    ⟨hΩ.isBounded.measure_lt_top⟩
  rw [eulerLagrangePhase_def]
  have hd1Mem : MemLp (fun x ↦ dFun x - 1) 2 (volume.restrict (Ω : Set _)) :=
    (hdFun.continuous.sub continuous_const).continuousOn.memLp_restrict_of_subset_isCompact
      hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
  have hdivMem : MemLp (divAnisoGrad alpha M dFun) 2 (volume.restrict (Ω : Set _)) :=
    (continuous_divAnisoGrad alpha M hdFun).continuousOn.memLp_restrict_of_subset_isCompact
      hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
  have hlinInt : IntegrableOn (fun x ↦ (1 / l) * (dFun x - 1) * TauCeti.W1p.value vd x)
      Ω volume := by
    refine ((hd1Mem.integrable_mul (Lp.memLp (TauCeti.W1p.value vd))).const_mul (1 / l)).congr ?_
    filter_upwards with x
    simp only [Pi.mul_apply]
    ring
  have hdGrad := w1p_gradient_ae_eq_of_contDiff hΩ (hdFun.of_le (by simp)) hdVal
  let L : EuclideanSpace ℝ (Fin dim) →L[ℝ] EuclideanSpace ℝ (Fin dim) :=
    M.toEuclideanLin.toContinuousLinearMap
  have hgMem : MemLp (fun x ↦ gradient dFun x) 2 (volume.restrict (Ω : Set _)) :=
    (contDiff_gradient_of_contDiff2
      hdFun).continuous.continuousOn.memLp_restrict_of_subset_isCompact
      hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
  have hLMgMem : MemLp (fun x ↦ L (TauCeti.W1p.gradient vd x)) 2 (volume.restrict (Ω : Set _)) :=
    L.comp_memLp (TauCeti.W1p.gradient vd)
  have hgradInt : IntegrableOn (fun x ↦ l * ⟪TauCeti.W1p.gradient d x,
      TauCeti.W1p.gradient vd x⟫_ℝ + alpha * l *
      ⟪TauCeti.W1p.gradient d x, M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ) Ω volume := by
    have hi1 := ((Lp.memLp (TauCeti.W1p.gradient d)).integrable_inner
      (Lp.memLp (TauCeti.W1p.gradient vd))).const_mul l
    have hi2 := ((Lp.memLp (TauCeti.W1p.gradient d)).integrable_inner hLMgMem).const_mul
      (alpha * l)
    exact hi1.add hi2
  have hterm1 : 2 * (1 - kappa) * ∫ x in (Ω : Set _),
      macaulayPos (TauCeti.W1p.value d x) *
        (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M) *
        TauCeti.W1p.value vd x =
      ∫ x in (Ω : Set _), (2 * (1 - kappa) * macaulayPos (dFun x) *
        (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M)) *
        TauCeti.W1p.value vd x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hdVal] with x hx
    rw [hx]
    ring
  have hterm2 : Gc * ∫ x in (Ω : Set _),
      ((1 / l) * (TauCeti.W1p.value d x - 1) * TauCeti.W1p.value vd x +
        l * ⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ +
        alpha * l * ⟪TauCeti.W1p.gradient d x,
          M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ) =
      (∫ x in (Ω : Set _), (Gc * deltaGammaL l alpha M dFun x) * TauCeti.W1p.value vd x) +
        (Gc * l) * ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vd x *
          conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    have hcongr : (∫ x in (Ω : Set _),
        ((1 / l) * (TauCeti.W1p.value d x - 1) * TauCeti.W1p.value vd x +
          l * ⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ +
          alpha * l * ⟪TauCeti.W1p.gradient d x,
            M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ)) =
        ∫ x in (Ω : Set _), ((1 / l) * (dFun x - 1) * TauCeti.W1p.value vd x +
          (l * ⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ +
          alpha * l * ⟪TauCeti.W1p.gradient d x,
            M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ)) := by
      refine integral_congr_ae ?_
      filter_upwards [hdVal] with x hx
      rw [hx]
      ring
    rw [hcongr, integral_add hlinInt hgradInt]
    have hgrad_scale : (∫ x in (Ω : Set _),
        (l * ⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ +
          alpha * l * ⟪TauCeti.W1p.gradient d x,
            M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ)) =
        l * ∫ x in (Ω : Set _), (⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ +
          alpha * ⟪TauCeti.W1p.gradient d x, M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with x
      ring
    rw [hgrad_scale, w1p_aniso_grad_ibp hdim alpha hM hΩ hρ_cd hρ_pos hρ_zero hρ_norm d dFun
      hdFun hdVal vd]
    have hdivInt : IntegrableOn (fun x ↦ divAnisoGrad alpha M dFun x * TauCeti.W1p.value vd x)
        Ω volume := hdivMem.integrable_mul (Lp.memLp (TauCeti.W1p.value vd))
    have hcomb : (∫ x in (Ω : Set _), (1 / l) * (dFun x - 1) * TauCeti.W1p.value vd x) +
        l * -(∫ x in (Ω : Set _), divAnisoGrad alpha M dFun x * TauCeti.W1p.value vd x) =
        ∫ x in (Ω : Set _), deltaGammaL l alpha M dFun x * TauCeti.W1p.value vd x := by
      have hdiv_neg : l * -(∫ x in (Ω : Set _), divAnisoGrad alpha M dFun x *
          TauCeti.W1p.value vd x) =
          ∫ x in (Ω : Set _), (-l) * (divAnisoGrad alpha M dFun x * TauCeti.W1p.value vd x) := by
        rw [mul_neg, ← neg_mul, ← integral_const_mul (-l)]
      rw [hdiv_neg, ← integral_add hlinInt (hdivInt.const_mul (-l))]
      refine integral_congr_ae ?_
      filter_upwards with x
      rw [deltaGammaL_def]
      field_simp [hl]
      ring
    have hrearr : Gc * ((∫ x in (Ω : Set _), (1 / l) * (dFun x - 1) * TauCeti.W1p.value vd x) +
        l * (-(∫ x in (Ω : Set _), divAnisoGrad alpha M dFun x * TauCeti.W1p.value vd x) +
          ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vd x *
            conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω))) =
        Gc * ((∫ x in (Ω : Set _), (1 / l) * (dFun x - 1) * TauCeti.W1p.value vd x) +
          l * -(∫ x in (Ω : Set _), divAnisoGrad alpha M dFun x * TauCeti.W1p.value vd x)) +
        (Gc * l) * ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vd x *
          conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) := by ring
    rw [hrearr, hcomb, ← integral_const_mul Gc]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards with x
    ring
  have hIntA : IntegrableOn (fun x ↦ (2 * (1 - kappa) * macaulayPos (dFun x) *
      (psiIsoPos lam mu (isHermitian_symGrad u x) + psiAniso chi xi (symGrad u x) M)) *
      TauCeti.W1p.value vd x) Ω volume := by
    refine (hDriveInt.const_mul (2 * (1 - kappa))).congr ?_
    filter_upwards with x
    ring
  have hIntB : IntegrableOn (fun x ↦ (Gc * deltaGammaL l alpha M dFun x) *
      TauCeti.W1p.value vd x) Ω volume := by
    have hdeltaInt : IntegrableOn (fun x ↦ deltaGammaL l alpha M dFun x * TauCeti.W1p.value vd x)
        Ω volume := by
      have hsub := ((hd1Mem.integrable_mul (Lp.memLp (TauCeti.W1p.value vd))).sub
        ((hdivMem.integrable_mul (Lp.memLp (TauCeti.W1p.value vd))).const_mul (l ^ 2))).const_mul
        (1 / l)
      refine hsub.congr ?_
      filter_upwards with x
      rw [deltaGammaL_def]
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    refine (hdeltaInt.const_mul Gc).congr ?_
    filter_upwards with x
    ring
  rw [hterm1, hterm2, ← add_assoc, ← integral_add hIntA hIntB]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [strongPhaseResidual_def]
  ring

/-- **Strong-form `H¹` integration by parts for `phaseFieldResidualPos`**:
for a `C²` phase field `dFun` representing `d ∈ H¹(Ω)`, symmetric `M`, and `H ∈ L²(Ω)`,
`phaseFieldResidualPos ... d vd = ∫_Ω strongPhaseHistoryResidual * vd` plus
`l² ∫_{∂Ω} (Tr vd) * conormalPhaseFlux dσ`. -/
theorem phaseFieldResidualPos_eq_strongForm_ibp (hdim : 2 ≤ dim)
    (l alpha kappa : ℝ) {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.IsSymm)
    {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {ρ : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {H : EuclideanSpace ℝ (Fin dim) → ℝ} (hH : MemLp H 2 (volume.restrict (Ω : Set _)))
    (d : TauCeti.W1p volume Ω 2) (dFun : EuclideanSpace ℝ (Fin dim) → ℝ)
    (hdFun : ContDiff ℝ 2 dFun)
    (hdVal : TauCeti.W1p.value d =ᵐ[volume.restrict (Ω : Set _)] dFun)
    (vd : TauCeti.W1p volume Ω 2) :
    phaseFieldResidualPos l alpha kappa M H d vd =
      (∫ x in (Ω : Set _),
        strongPhaseHistoryResidual l alpha kappa M H dFun x *
          TauCeti.W1p.value vd x ∂volume) +
      l ^ 2 * ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vd x *
        conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin dim))) < ⊤) :=
    ⟨hΩ.isBounded.measure_lt_top⟩
  rw [phaseFieldResidualPos_def]
  have hd1Mem : MemLp (fun x ↦ dFun x - 1) 2 (volume.restrict (Ω : Set _)) :=
    (hdFun.continuous.sub continuous_const).continuousOn.memLp_restrict_of_subset_isCompact
      hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
  have hdivMem : MemLp (divAnisoGrad alpha M dFun) 2 (volume.restrict (Ω : Set _)) :=
    (continuous_divAnisoGrad alpha M hdFun).continuousOn.memLp_restrict_of_subset_isCompact
      hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
  have hmCont : Continuous fun x ↦ macaulayPos (dFun x) := by
    rw [show (fun x ↦ macaulayPos (dFun x)) = fun x ↦ max (dFun x) 0 from
      funext fun x ↦ macaulayPos_eq_max (dFun x)]
    exact hdFun.continuous.sup continuous_const
  obtain ⟨Cm, hCm⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    ((continuous_const (y := 2 * (1 - kappa))).mul hmCont).continuousOn
  have hH_mul : IntegrableOn (fun x ↦ H x * TauCeti.W1p.value vd x)
      (Ω : Set (EuclideanSpace ℝ (Fin dim))) volume :=
    hH.integrable_mul (Lp.memLp (TauCeti.W1p.value vd))
  have hHm_int : IntegrableOn (fun x ↦ (2 * (1 - kappa) * macaulayPos (dFun x)) *
      (H x * TauCeti.W1p.value vd x)) (Ω : Set (EuclideanSpace ℝ (Fin dim))) volume := by
    refine hH_mul.bdd_mul (c := Cm)
      ((continuous_const (y := 2 * (1 - kappa))).mul hmCont).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hCm x (subset_closure hx)
  have hIntA : IntegrableOn (fun x ↦ (2 * (1 - kappa) * H x * macaulayPos (dFun x) +
      (dFun x - 1)) * TauCeti.W1p.value vd x) Ω volume := by
    refine (hHm_int.add (hd1Mem.integrable_mul (Lp.memLp (TauCeti.W1p.value vd)))).congr ?_
    filter_upwards with x
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  let L : EuclideanSpace ℝ (Fin dim) →L[ℝ] EuclideanSpace ℝ (Fin dim) :=
    M.toEuclideanLin.toContinuousLinearMap
  have hLMgMem : MemLp (fun x ↦ L (TauCeti.W1p.gradient vd x)) 2 (volume.restrict (Ω : Set _)) :=
    L.comp_memLp (TauCeti.W1p.gradient vd)
  have hIntB : IntegrableOn (fun x ↦ l ^ 2 * (⟪TauCeti.W1p.gradient d x,
      TauCeti.W1p.gradient vd x⟫_ℝ + alpha * ⟪TauCeti.W1p.gradient d x,
      M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ)) Ω volume := by
    have hi1 : IntegrableOn (fun x ↦ ⟪TauCeti.W1p.gradient d x,
        TauCeti.W1p.gradient vd x⟫_ℝ) Ω volume :=
      (Lp.memLp (TauCeti.W1p.gradient d)).integrable_inner (Lp.memLp (TauCeti.W1p.gradient vd))
    have hi2 : IntegrableOn (fun x ↦ alpha * ⟪TauCeti.W1p.gradient d x,
        M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ) Ω volume :=
      ((Lp.memLp (TauCeti.W1p.gradient d)).integrable_inner hLMgMem).const_mul alpha
    exact (hi1.add hi2).const_mul (l ^ 2)
  have hcongr : (∫ x in (Ω : Set _),
      ((2 * (1 - kappa) * H x * macaulayPos (TauCeti.W1p.value d x) +
        (TauCeti.W1p.value d x - 1)) * TauCeti.W1p.value vd x +
        l ^ 2 * (⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ +
          alpha * ⟪TauCeti.W1p.gradient d x,
            M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ))) =
      ∫ x in (Ω : Set _), ((2 * (1 - kappa) * H x * macaulayPos (dFun x) +
        (dFun x - 1)) * TauCeti.W1p.value vd x +
        l ^ 2 * (⟪TauCeti.W1p.gradient d x, TauCeti.W1p.gradient vd x⟫_ℝ +
          alpha * ⟪TauCeti.W1p.gradient d x,
            M.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ)) := by
    refine integral_congr_ae ?_
    filter_upwards [hdVal] with x hx
    rw [hx]
  rw [hcongr, integral_add hIntA hIntB, integral_const_mul (l ^ 2),
    w1p_aniso_grad_ibp hdim alpha hM hΩ hρ_cd hρ_pos hρ_zero hρ_norm d dFun hdFun hdVal vd]
  have hdivInt : IntegrableOn (fun x ↦ l ^ 2 * divAnisoGrad alpha M dFun x *
      TauCeti.W1p.value vd x) Ω volume := by
    refine ((hdivMem.integrable_mul (Lp.memLp (TauCeti.W1p.value vd))).const_mul (l ^ 2)).congr ?_
    filter_upwards with x
    simp only [Pi.mul_apply]
    ring
  have hdiv_scale : l ^ 2 * ∫ x in (Ω : Set _), divAnisoGrad alpha M dFun x *
      TauCeti.W1p.value vd x =
      ∫ x in (Ω : Set _), l ^ 2 * divAnisoGrad alpha M dFun x * TauCeti.W1p.value vd x := by
    rw [← integral_const_mul (l ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hrearr : (∫ x in (Ω : Set _), (2 * (1 - kappa) * H x * macaulayPos (dFun x) +
      (dFun x - 1)) * TauCeti.W1p.value vd x) + l ^ 2 *
      (-(∫ x in (Ω : Set _), divAnisoGrad alpha M dFun x * TauCeti.W1p.value vd x) +
        ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vd x *
          conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      ((∫ x in (Ω : Set _), (2 * (1 - kappa) * H x * macaulayPos (dFun x) +
        (dFun x - 1)) * TauCeti.W1p.value vd x) -
        ∫ x in (Ω : Set _), l ^ 2 * divAnisoGrad alpha M dFun x * TauCeti.W1p.value vd x) +
      l ^ 2 * ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vd x *
        conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    rw [mul_add, mul_neg, hdiv_scale]
    ring
  rw [hrearr, ← integral_sub hIntA hdivInt]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [strongPhaseHistoryResidual_def]
  ring

/-- **Forward weak-to-strong equivalence for the anisotropic phase-field PDE**:
a `C²` strong solution satisfying `strongPhaseHistoryResidual = 0` on `Ω` and the conormal
Neumann condition `conormalPhaseFlux = 0` on `∂Ω` solves `phaseFieldResidualPos ... d vd = 0`
for every `vd ∈ H¹(Ω)`. -/
theorem phaseFieldResidualPos_eq_zero_of_strongForm (hdim : 2 ≤ dim)
    (l alpha kappa : ℝ) {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.IsSymm)
    {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {ρ : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {H : EuclideanSpace ℝ (Fin dim) → ℝ} (hH : MemLp H 2 (volume.restrict (Ω : Set _)))
    (d : TauCeti.W1p volume Ω 2) (dFun : EuclideanSpace ℝ (Fin dim) → ℝ)
    (hdFun : ContDiff ℝ 2 dFun)
    (hdVal : TauCeti.W1p.value d =ᵐ[volume.restrict (Ω : Set _)] dFun)
    (hpde : ∀ x ∈ (Ω : Set _), strongPhaseHistoryResidual l alpha kappa M H dFun x = 0)
    (hbc : ∀ x ∈ frontier (Ω : Set _), conormalPhaseFlux alpha M ρ dFun x = 0)
    (vd : TauCeti.W1p volume Ω 2) :
    phaseFieldResidualPos l alpha kappa M H d vd = 0 := by
  rw [phaseFieldResidualPos_eq_strongForm_ibp hdim l alpha kappa hM hΩ hρ_cd hρ_pos hρ_zero
    hρ_norm hH d dFun hdFun hdVal vd]
  have hvol : ∫ x in (Ω : Set _),
      strongPhaseHistoryResidual l alpha kappa M H dFun x * TauCeti.W1p.value vd x = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [hpde x hx, zero_mul]
  have hsurf : ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vd x *
      conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier
      (Ω : Set (EuclideanSpace ℝ (Fin dim)))] with x hx
    change TauCeti.PDE.smoothDomainTrace hdim hΩ vd x * conormalPhaseFlux alpha M ρ dFun x = 0
    rw [hbc x hx, mul_zero]
  rw [hvol, hsurf, mul_zero, add_zero]

private lemma nonpos_on_open_of_integral_bump_nonpos {U Ω : Set (EuclideanSpace ℝ (Fin dim))}
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) {R : EuclideanSpace ℝ (Fin dim) → ℝ} (hRc : ContinuousOn R U)
    (hInt : ∀ x₀ ∈ U, ∃ r₀ > 0, ∀ (r : ℝ) (hr : 0 < r), r ≤ r₀ →
      let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
      ∫ x in Ω, R x * (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume ≤ 0) :
    ∀ x₀ ∈ U, R x₀ ≤ 0 := by
  intro x₀ hx₀
  by_contra hlt
  have hpos : 0 < R x₀ := lt_of_not_ge hlt
  set c : ℝ := R x₀ / 2
  have hc_pos : 0 < c := half_pos hpos
  obtain ⟨r₀, hr₀, hInt₀⟩ := hInt x₀ hx₀
  obtain ⟨rU, hrU, hrU_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hR_at : ContinuousAt R x₀ := hRc.continuousAt (hU.mem_nhds hx₀)
  obtain ⟨rc, hrc, hrc_lt⟩ := Metric.nhds_basis_ball.mem_iff.mp
    ((Metric.tendsto_nhds.mp hR_at.tendsto) c hc_pos)
  set r : ℝ := min r₀ (min rU rc)
  have hr : 0 < r := lt_min hr₀ (lt_min hrU hrc)
  have hr_r0 : r ≤ r₀ := min_le_left _ _
  have hr_ball : Metric.ball x₀ r ⊆ U :=
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hrU_sub
  have hRc_ball : ∀ x ∈ Metric.ball x₀ r, c < R x := fun x hx ↦ by
    have hlt' := hrc_lt (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _)) hx)
    change dist (R x) (R x₀) < c at hlt'
    rw [Real.dist_eq] at hlt'
    dsimp only [c] at hlt' ⊢
    linarith [(abs_sub_lt_iff.mp hlt').2]
  let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
  have hnonpos : ∫ x in Ω, R x * (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume ≤ 0 :=
    hInt₀ r hr hr_r0
  have htsupp : tsupport (b : EuclideanSpace ℝ (Fin dim) → ℝ) ⊆ Metric.ball x₀ r := by
    rw [b.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change 3 * r / 4 < r; linarith)
  have hcont_prod : Continuous fun x ↦ R x * b x := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ Metric.ball x₀ r
    · exact (hRc.continuousAt (hU.mem_nhds (hr_ball hx))).mul b.continuous.continuousAt
    · have h0 : x ∉ Metric.closedBall x₀ (3 * r / 4) :=
        fun h ↦ hx (Metric.closedBall_subset_ball (by linarith) h)
      have hev : ∀ᶠ y in 𝓝 x, y ∉ tsupport (b : EuclideanSpace ℝ (Fin dim) → ℝ) := by
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds h0] with y hy hyt
        exact hy (b.tsupport_eq ▸ hyt)
      exact (continuousAt_const (y := (0 : ℝ))).congr (hev.mono fun y hy ↦ by
        have hb0 : b y = 0 := image_eq_zero_of_notMem_tsupport hy
        dsimp only
        rw [hb0, mul_zero])
  have hcs_prod : HasCompactSupport fun x ↦ R x * b x := b.hasCompactSupport.mul_left
  have hint_prod : IntegrableOn (fun x ↦ R x * b x) Ω volume :=
    (hcont_prod.integrable_of_hasCompactSupport hcs_prod).integrableOn
  have hnonneg : ∀ x, 0 ≤ R x * b x := fun x ↦ by
    by_cases hx : x ∈ Metric.ball x₀ r
    · exact mul_nonneg (hc_pos.trans (hRc_ball x hx)).le b.nonneg
    · have hnot : x ∉ tsupport (b : EuclideanSpace ℝ (Fin dim) → ℝ) :=
        fun h ↦ hx (htsupp h)
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  have hball_sub : Metric.ball x₀ (r / 2) ⊆ Ω :=
    (Metric.ball_subset_ball (half_le_self hr.le)).trans (hr_ball.trans hUΩ)
  have hlower : ∫ x in Metric.ball x₀ (r / 2), c ∂volume ≤ ∫ x in Ω, R x * b x ∂volume := by
    calc ∫ x in Metric.ball x₀ (r / 2), c ∂volume
        ≤ ∫ x in Metric.ball x₀ (r / 2), R x * b x ∂volume := by
          refine setIntegral_mono_on
            (integrableOn_const measure_ball_lt_top.ne)
            (hint_prod.mono_set hball_sub) Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
          rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), mul_one]
          exact (hRc_ball x (Metric.ball_subset_ball (half_le_self hr.le) hx)).le
      _ ≤ ∫ x in Ω, R x * b x ∂volume :=
          setIntegral_mono_set hint_prod (ae_of_all _ hnonneg) hball_sub.eventuallySubset
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hlower
  have hvol_pos : 0 < (volume (Metric.ball x₀ (r / 2))).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (half_pos hr)).ne'
      measure_ball_lt_top.ne
  nlinarith

private lemma boundary_nonpos_of_integral_bump_nonpos (hdim : 2 ≤ dim)
    {Ω : Set (EuclideanSpace ℝ (Fin dim))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {g : EuclideanSpace ℝ (Fin dim) → ℝ} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin dim)} (hx₀ : x₀ ∈ frontier Ω)
    (hInt : ∃ r₀ > 0, ∀ (r : ℝ) (hr : 0 < r), r ≤ r₀ →
      let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
      ∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x * g x ∂(TauCeti.PDE.surfaceMeasure Ω) ≤ 0) :
    g x₀ ≤ 0 := by
  by_contra hlt
  have hpos : 0 < g x₀ := lt_of_not_ge hlt
  set c : ℝ := g x₀ / 2
  have hc_pos : 0 < c := half_pos hpos
  obtain ⟨r₀, hr₀, hInt₀⟩ := hInt
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hg) x₀
    (by change c < g x₀; simp only [c]; linarith)
  set r : ℝ := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
  have hnonpos : ∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x * g x ∂(TauCeti.PDE.surfaceMeasure Ω) ≤
      0 := hInt₀ r hr (min_le_left _ _)
  have hfin : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
    TauCeti.PDE.isFiniteMeasure_surfaceMeasure hdim hΩ
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcont : Continuous fun x ↦ b x * g x := b.continuous.mul hg
  obtain ⟨M, hM⟩ := hfr_cpt.exists_bound_of_continuousOn hcont.continuousOn
  have hint : Integrable (fun x ↦ b x * g x) (TauCeti.PDE.surfaceMeasure Ω) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable M ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    exact hM x hx
  have hnonneg : ∀ x, 0 ≤ b x * g x := fun x ↦ by
    by_cases hx : x ∈ Metric.ball x₀ r
    · exact mul_nonneg b.nonneg
        (hc_pos.trans (hr₁_sub (Metric.ball_subset_ball (min_le_right _ _) hx))).le
    · have hnot : x ∉ tsupport (b : EuclideanSpace ℝ (Fin dim) → ℝ) := by
        rw [b.tsupport_eq]
        intro hm
        change x ∈ Metric.closedBall x₀ (3 * r / 4) at hm
        exact hx (Metric.closedBall_subset_ball (by linarith) hm)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  have hlower : ∫ x in Metric.ball x₀ (r / 2), c ∂(TauCeti.PDE.surfaceMeasure Ω) ≤
      ∫ x, b x * g x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    calc ∫ x in Metric.ball x₀ (r / 2), c ∂(TauCeti.PDE.surfaceMeasure Ω)
        ≤ ∫ x in Metric.ball x₀ (r / 2), b x * g x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
          refine setIntegral_mono_on (integrableOn_const (measure_lt_top _ _).ne)
            hint.integrableOn Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
          rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]
          exact (hr₁_sub (Metric.ball_subset_ball
            ((half_le_self hr.le).trans (min_le_right _ _)) hx)).le
      _ ≤ ∫ x, b x * g x ∂(TauCeti.PDE.surfaceMeasure Ω) :=
          setIntegral_le_integral hint (Eventually.of_forall hnonneg)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hlower
  have hpos_m : 0 < (TauCeti.PDE.surfaceMeasure Ω (Metric.ball x₀ (r / 2))).toReal :=
    ENNReal.toReal_pos (TauCeti.PDE.surfaceMeasure_ball_pos hdim hΩ hx₀ (half_pos hr)).ne'
      (measure_lt_top _ _).ne
  nlinarith

/-- **Converse weak-to-strong equivalence for the anisotropic phase-field PDE**:
if `dFun ∈ C²` represents `d ∈ H¹(Ω)` satisfying `phaseFieldResidualPos l alpha kappa M H d vd = 0`
for all `vd ∈ H¹(Ω)` with `l ≠ 0`, symmetric `M`, and `H` continuous on `closure Ω`, then `dFun`
solves both the interior strong PDE `strongPhaseHistoryResidual = 0` everywhere on `Ω` and the
homogeneous conormal Neumann condition `conormalPhaseFlux = 0` everywhere on `frontier Ω`. -/
theorem strongForm_of_phaseFieldResidualPos_eq_zero (hdim : 2 ≤ dim)
    (l alpha kappa : ℝ) (hl : l ≠ 0) {M : Matrix (Fin dim) (Fin dim) ℝ} (hM : M.IsSymm)
    {Ω : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin dim))))
    {ρ : EuclideanSpace ℝ (Fin dim) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {H : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hHc : ContinuousOn H (closure (Ω : Set (EuclideanSpace ℝ (Fin dim)))))
    (d : TauCeti.W1p volume Ω 2) (dFun : EuclideanSpace ℝ (Fin dim) → ℝ)
    (hdFun : ContDiff ℝ 2 dFun)
    (hdVal : TauCeti.W1p.value d =ᵐ[volume.restrict (Ω : Set _)] dFun)
    (hSol : ∀ vd : TauCeti.W1p volume Ω 2, phaseFieldResidualPos l alpha kappa M H d vd = 0) :
    (∀ x ∈ (Ω : Set _), strongPhaseHistoryResidual l alpha kappa M H dFun x = 0) ∧
      (∀ x ∈ frontier (Ω : Set _), conormalPhaseFlux alpha M ρ dFun x = 0) := by
  have hHmem : MemLp H 2 (volume.restrict (Ω : Set _)) :=
    hHc.memLp_restrict_of_subset_isCompact hΩ.isCompact_closure Ω.isOpen.measurableSet
      subset_closure 2
  have hR_cont : ContinuousOn (strongPhaseHistoryResidual l alpha kappa M H dFun)
      (Ω : Set (EuclideanSpace ℝ (Fin dim))) := by
    have hmCont : Continuous fun x ↦ macaulayPos (dFun x) := by
      rw [show (fun x ↦ macaulayPos (dFun x)) = fun x ↦ max (dFun x) 0 from
        funext fun x ↦ macaulayPos_eq_max (dFun x)]
      exact hdFun.continuous.sup continuous_const
    have h1 : ContinuousOn (fun x ↦ 2 * (1 - kappa) * H x * macaulayPos (dFun x))
        (Ω : Set (EuclideanSpace ℝ (Fin dim))) := by
      have hc : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin dim) ↦ 2 * (1 - kappa))
          (Ω : Set (EuclideanSpace ℝ (Fin dim))) := continuousOn_const
      exact ((hc.mul (hHc.mono subset_closure)).mul hmCont.continuousOn)
    have h2 : ContinuousOn (fun x ↦ dFun x - 1) (Ω : Set (EuclideanSpace ℝ (Fin dim))) :=
      (hdFun.continuous.sub continuous_const).continuousOn
    have h3 : ContinuousOn (fun x ↦ l ^ 2 * divAnisoGrad alpha M dFun x)
        (Ω : Set (EuclideanSpace ℝ (Fin dim))) :=
      ((continuous_const (y := l ^ 2)).mul (continuous_divAnisoGrad alpha M hdFun)).continuousOn
    exact ((h1.add h2).sub h3).congr fun x _ ↦ by
      dsimp only [Pi.sub_apply, Pi.add_apply]
      rw [strongPhaseHistoryResidual_def]
  have hint_eq : ∀ x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))), ∃ r₀ > 0,
      ∀ (r : ℝ) (hr : 0 < r), r ≤ r₀ →
        let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
          strongPhaseHistoryResidual l alpha kappa M H dFun x *
            (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume = 0 := by
    intro x₀ hx₀
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
    refine ⟨r₀, hr₀, fun r hr hrr₀ ↦ ?_⟩
    let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
    obtain ⟨vb, hvb_val, _⟩ := w1p_of_contDiff hΩ (b.contDiff (n := 1))
    have hibp := phaseFieldResidualPos_eq_strongForm_ibp hdim l alpha kappa hM hΩ hρ_cd hρ_pos
      hρ_zero hρ_norm hHmem d dFun hdFun hdVal vb
    rw [hSol vb] at hibp
    have htr : TauCeti.PDE.smoothDomainTrace hdim hΩ vb =ᵐ[TauCeti.PDE.surfaceMeasure Ω]
        (b : EuclideanSpace ℝ (Fin dim) → ℝ) :=
      TauCeti.PDE.smoothDomainTrace_ae_eq_of_continuousOn hdim hΩ b.continuous.continuousOn hvb_val
    have hsurf0 : ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vb x *
        conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [htr, TauCeti.PDE.ae_surfaceMeasure_frontier
        (Ω : Set (EuclideanSpace ℝ (Fin dim)))] with x htx hxfr
      have hnot : x ∉ tsupport (b : EuclideanSpace ℝ (Fin dim) → ℝ) := fun h ↦ by
        rw [b.tsupport_eq] at h
        change x ∈ Metric.closedBall x₀ (3 * r / 4) at h
        exact hxfr.2 (Ω.isOpen.interior_eq.symm ▸ hr₀_sub
          (Metric.ball_subset_ball hrr₀ (Metric.closedBall_subset_ball (by linarith) h)))
      change TauCeti.PDE.smoothDomainTrace hdim hΩ vb x * conormalPhaseFlux alpha M ρ dFun x = 0
      rw [htx, image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    rw [hsurf0, mul_zero, add_zero] at hibp
    have hvol : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
        strongPhaseHistoryResidual l alpha kappa M H dFun x * TauCeti.W1p.value vb x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
          strongPhaseHistoryResidual l alpha kappa M H dFun x *
            (b : EuclideanSpace ℝ (Fin dim) → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [hvb_val] with x hx
      rw [hx]
    linarith
  have hpde : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))),
      strongPhaseHistoryResidual l alpha kappa M H dFun x = 0 := by
    have hle : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))),
        strongPhaseHistoryResidual l alpha kappa M H dFun x ≤ 0 :=
      nonpos_on_open_of_integral_bump_nonpos Ω.isOpen Subset.rfl hR_cont fun x₀ hx₀ ↦ by
        obtain ⟨r₀, hr₀, h⟩ := hint_eq x₀ hx₀
        exact ⟨r₀, hr₀, fun r hr hr0 ↦ (h r hr hr0).le⟩
    have hge : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin dim))),
        -strongPhaseHistoryResidual l alpha kappa M H dFun x ≤ 0 :=
      nonpos_on_open_of_integral_bump_nonpos Ω.isOpen Subset.rfl hR_cont.neg fun x₀ hx₀ ↦ by
        obtain ⟨r₀, hr₀, h⟩ := hint_eq x₀ hx₀
        refine ⟨r₀, hr₀, fun r hr hr0 ↦ ?_⟩
        let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
        have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
            strongPhaseHistoryResidual l alpha kappa M H dFun x *
              (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume = 0 := h r hr hr0
        change ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
            (-strongPhaseHistoryResidual l alpha kappa M H dFun x) *
              (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume ≤ 0
        have heq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
            (-strongPhaseHistoryResidual l alpha kappa M H dFun x) *
              (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume) =
            -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
              strongPhaseHistoryResidual l alpha kappa M H dFun x *
                (b : EuclideanSpace ℝ (Fin dim) → ℝ) x ∂volume) := by
          rw [← integral_neg]
          exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ by ring
        rw [heq, h1, neg_zero]
    exact fun x hx ↦ le_antisymm (hle x hx) (neg_nonpos.mp (hge x hx))
  refine ⟨hpde, fun x₀ hx₀ ↦ ?_⟩
  have hflux_int : ∃ r₀ > 0, ∀ (r : ℝ) (hr : 0 < r), r ≤ r₀ →
      let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
      ∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x *
        conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
    refine ⟨1, one_pos, fun r hr _ ↦ ?_⟩
    let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
    obtain ⟨vb, hvb_val, _⟩ := w1p_of_contDiff hΩ (b.contDiff (n := 1))
    have hibp := phaseFieldResidualPos_eq_strongForm_ibp hdim l alpha kappa hM hΩ hρ_cd hρ_pos
      hρ_zero hρ_norm hHmem d dFun hdFun hdVal vb
    rw [hSol vb] at hibp
    have hvol0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin dim))),
        strongPhaseHistoryResidual l alpha kappa M H dFun x * TauCeti.W1p.value vb x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [hpde x hx, zero_mul]
    rw [hvol0, zero_add] at hibp
    have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
    have hsurf0 : ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vb x *
        conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 :=
      (mul_eq_zero.mp hibp.symm).resolve_left hl2
    have htr := TauCeti.PDE.smoothDomainTrace_ae_eq_of_continuousOn hdim hΩ
      b.continuous.continuousOn hvb_val
    have hcongr : ∫ x, TauCeti.PDE.smoothDomainTrace hdim hΩ vb x *
        conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) =
        ∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x *
          conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
      refine integral_congr_ae ?_
      filter_upwards [htr] with x hx
      rw [hx]
    linarith
  have hflux_cont := continuous_conormalPhaseFlux alpha M hρ_cd hdFun
  have hle : conormalPhaseFlux alpha M ρ dFun x₀ ≤ 0 :=
    boundary_nonpos_of_integral_bump_nonpos hdim hΩ hflux_cont hx₀ (by
      obtain ⟨r₀, hr₀, h⟩ := hflux_int
      exact ⟨r₀, hr₀, fun r hr hr0 ↦ (h r hr hr0).le⟩)
  have hge : -conormalPhaseFlux alpha M ρ dFun x₀ ≤ 0 :=
    boundary_nonpos_of_integral_bump_nonpos hdim hΩ hflux_cont.neg hx₀ (by
      obtain ⟨r₀, hr₀, h⟩ := hflux_int
      refine ⟨r₀, hr₀, fun r hr hr0 ↦ ?_⟩
      let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
      have h1 : ∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x *
          conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := h r hr hr0
      change ∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x *
          (-conormalPhaseFlux alpha M ρ dFun) x ∂(TauCeti.PDE.surfaceMeasure Ω) ≤ 0
      have heq : (∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x *
          (-conormalPhaseFlux alpha M ρ dFun) x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
          -(∫ x, (b : EuclideanSpace ℝ (Fin dim) → ℝ) x *
            conormalPhaseFlux alpha M ρ dFun x ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
        rw [← integral_neg]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [Pi.neg_apply]; ring)
      rw [heq, h1, neg_zero])
  exact le_antisymm hle (neg_nonpos.mp hge)

end AnisotropicPhaseStrongForm

end Papers.arxiv_1905_07519


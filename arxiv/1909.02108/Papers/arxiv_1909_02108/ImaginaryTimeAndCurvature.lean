module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Stokes, Josh Izaac, Nathan Killoran,
   Giuseppe Carleo, "Quantum Natural Gradient", arXiv:1909.02108,
   https://arxiv.org/abs/1909.02108, DOI: https://doi.org/10.22331/q-2020-05-25-269. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_1909_02108.Optimization

import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.Divergence
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Geometry.Lie.Exponential.OneParameter

/-!
# Projected Imaginary-Time Evolution and Classical Curvature Bounds

This module formalizes Appendices A.2 and A.3 (and Section 2.3) of James Stokes, Josh Izaac,
Nathan Killoran, and Giuseppe Carleo, *Quantum Natural Gradient* (`arXiv:1909.02108`):

## Main definitions

* `Papers.arxiv_1909_02108.iteState`: the unnormalized imaginary-time-evolved state
  `ψ̄_θ(δτ) = exp(-δτ H) ψ_θ` (Appendix A.2).
* `Papers.arxiv_1909_02108.logisticSimplex`: a non-degenerate classical 2-outcome logistic
  probability family witnessing Appendix A.3.

## Main results

* `Papers.arxiv_1909_02108.norm_sub_pureState_proj_sq`,
  `Papers.arxiv_1909_02108.projected_ite_argmin_iff_argmax`: equivalence of projected
  imaginary-time residual minimization and squared-overlap maximization (Appendix A.2, Eq. (38)).
* `Papers.arxiv_1909_02108.ite_overlap_sq_taylor_expansion`: second-order multivariable Taylor
  expansion of `|⟨e^{-δτ H} ψ_θ, ψ_{θ+δθ}⟩|²` (Appendix A.2, Eq. (41)).
* `Papers.arxiv_1909_02108.projected_ite_ode_limit`: equivalence of the `δτ → 0` projected
  imaginary-time evolution optimality condition with the QNG ODE `g(θ) θ̇ = -∇ℒ(θ)`
  (Section 2.2; Appendix A.2, Eqs. (42)–(45)).
* `Papers.arxiv_1909_02108.score_expectation_eq_zero`,
  `Papers.arxiv_1909_02108.fisherInfoMatrix_eq_neg_expected_hessian_log`,
  `Papers.arxiv_1909_02108.relativeEntropy_eq_nllLoss_sub_shannonEntropy`,
  `Papers.arxiv_1909_02108.l1_sq_le_two_mul_relativeEntropy`,
  `Papers.arxiv_1909_02108.abs_hessian_nllLoss_sub_fisherInfo_le_sqrt_loss_deficit`:
  classical Fisher–Hessian identity and Hölder–Pinsker curvature approximation bound
  (Section 2.3; Appendix A.3, Eqs. (46)–(55)), reusing `Cslib.Probability.PMF`.
-/

public section

namespace Papers.arxiv_1909_02108

open scoped RealInnerProductSpace InnerProductSpace Matrix Topology
open Filter Asymptotics

/-! ### Appendix A.2 (Eqs. (38)–(45)): Projected Imaginary-Time Evolution -/

section ImaginaryTimeEvolution

variable {P ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι]

/-- The unnormalized imaginary-time-evolved state `ψ̄_θ(δτ) = exp(-δτ H) ψ_θ`
(Appendix A.2, line 347). -/
noncomputable def iteState (H : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (τ : ℝ) :
    EuclideanSpace ℂ ι :=
  Matrix.toEuclideanLin (NormedSpace.exp ((-τ) • H)) ψ₀

/-- Application of the pure-state rank-1 projector `|φ⟩⟨φ|` equals `⟨φ, v⟩ • φ`. -/
theorem toEuclideanLin_pureState_apply (φ v : EuclideanSpace ℂ ι) :
    (Matrix.toEuclideanLin (Cslib.Quantum.pureState φ)) v = ⟪φ, v⟫_ℂ • φ := by
  ext i
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Cslib.Quantum.pureState_apply, PiLp.smul_apply, smul_eq_mul, Pi.star_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Appendix A.2, Eq. (38) identity: for any unit vector `φ` (`‖φ‖ = 1`) and arbitrary vector
`ψbar`, `‖ψbar - P_φ ψbar‖² = ‖ψbar‖² - |⟨ψbar, φ⟩|²`. -/
theorem norm_sub_pureState_proj_sq {φ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1)
    (ψbar : EuclideanSpace ℂ ι) :
    ‖ψbar - (Matrix.toEuclideanLin (Cslib.Quantum.pureState φ)) ψbar‖ ^ 2 =
      ‖ψbar‖ ^ 2 - ‖⟪ψbar, φ⟫_ℂ‖ ^ 2 := by
  rw [toEuclideanLin_pureState_apply, norm_sub_sq (𝕜 := ℂ), norm_smul, hφ, mul_one,
    inner_smul_right]
  have hmul : ⟪φ, ψbar⟫_ℂ * ⟪ψbar, φ⟫_ℂ = ((‖⟪ψbar, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm φ ψbar, Complex.conj_mul', Complex.ofReal_pow]
  have hnorm_symm : ‖⟪φ, ψbar⟫_ℂ‖ = ‖⟪ψbar, φ⟫_ℂ‖ := by
    rw [← inner_conj_symm, RCLike.norm_conj]
  rw [hmul, RCLike.re_to_complex, Complex.ofReal_re, hnorm_symm]
  ring

/-- Appendix A.2, Eq. (38): minimizing the projection residual `‖ψ̄ - P_{ψ_{θ+δθ}} ψ̄‖²` over
`δθ` is equivalent to maximizing the squared overlap `|⟨ψ̄, ψ_{θ+δθ}⟩|²`. -/
theorem projected_ite_argmin_iff_argmax {P' : Type*}
    {ψ : EuclideanSpace ℝ P' → EuclideanSpace ℂ ι}
    (hnorm : ∀ φ, ‖ψ φ‖ = 1) (ψbar : EuclideanSpace ℂ ι) (θ δθ : EuclideanSpace ℝ P') :
    (∀ u : EuclideanSpace ℝ P',
      ‖ψbar - (Matrix.toEuclideanLin (Cslib.Quantum.pureState (ψ (θ + δθ)))) ψbar‖ ^ 2 ≤
        ‖ψbar - (Matrix.toEuclideanLin (Cslib.Quantum.pureState (ψ (θ + u)))) ψbar‖ ^ 2) ↔
      (∀ u : EuclideanSpace ℝ P',
        ‖⟪ψbar, ψ (θ + u)⟫_ℂ‖ ^ 2 ≤ ‖⟪ψbar, ψ (θ + δθ)⟫_ℂ‖ ^ 2) := by
  constructor <;> intro h u
  · have hu := h u
    rw [norm_sub_pureState_proj_sq (hnorm _), norm_sub_pureState_proj_sq (hnorm _)] at hu
    linarith
  · have hu := h u
    rw [norm_sub_pureState_proj_sq (hnorm _), norm_sub_pureState_proj_sq (hnorm _)]
    linarith

/-- `Matrix.toEuclideanCLM` commutes with `NormedSpace.exp` via `HasSum.map` without requiring
any local matrix-norm instance. -/
theorem toEuclideanCLM_exp (A : Matrix ι ι ℂ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) := by
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  have he_symm_cont : Continuous (e.symm : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →
      Matrix ι ι ℂ) :=
    e.symm.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hsum_clm : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (e A) ^ k)
      (NormedSpace.exp (e A)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (e A)
  have hsum_mat : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • A ^ k)
      (e.symm (NormedSpace.exp (e A))) := by
    have hm := hsum_clm.map e.symm.toAlgEquiv.toAddMonoidHom he_symm_cont
    refine hm.congr_fun fun k ↦ ?_
    change ((k.factorial : ℂ)⁻¹) • A ^ k = e.symm (((k.factorial : ℂ)⁻¹) • (e A) ^ k)
    rw [map_smul, map_pow, e.symm_apply_apply]
  have hexp_eq : NormedSpace.exp A = e.symm (NormedSpace.exp (e A)) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact hsum_mat.tsum_eq
  rw [hexp_eq]
  exact e.apply_symm_apply _

/-- Representation of `iteState` via `Matrix.toEuclideanCLM` so normed-algebra exponential
calculus applies directly. -/
private theorem iteState_eq_clm (H : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (τ : ℝ) :
    iteState H ψ₀ τ =
      (NormedSpace.exp (τ • (-(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H)))) ψ₀ := by
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  have hsmul : (-τ) • H = ((-τ : ℝ) : ℂ) • H := by
    rw [← Complex.coe_algebraMap, algebraMap_smul]
  have hsmul2 : τ • (-(e H)) = ((-τ : ℝ) : ℂ) • e H := by
    rw [smul_neg, ← neg_smul, ← Complex.coe_algebraMap, algebraMap_smul]
  rw [iteState, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  change (e (NormedSpace.exp ((-τ) • H))) ψ₀ = _
  rw [toEuclideanCLM_exp, hsmul, map_smul, hsmul2]

/-- At `τ = 0`, `iteState H ψ₀ 0 = ψ₀`. -/
theorem iteState_zero (H : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) :
    iteState H ψ₀ 0 = ψ₀ := by
  rw [iteState_eq_clm, zero_smul, NormedSpace.exp_zero]
  rfl

/-- `iteState H ψ₀` is `C²` (in fact analytic) in `τ : ℝ`. -/
theorem contDiff_iteState (H : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) :
    ContDiff ℝ 2 (iteState H ψ₀) := by
  have hexp : ContDiff ℝ 2 (fun τ : ℝ ↦
      NormedSpace.exp (τ • (-(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H)))) :=
    (TauCeti.contDiff_exp_smul (-(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H))).of_le (by simp)
  let hev : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →L[ℝ] EuclideanSpace ℂ ι :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) ψ₀).restrictScalars ℝ
  have hcomp : ContDiff ℝ 2 (fun τ : ℝ ↦
      (NormedSpace.exp (τ • (-(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H)))) ψ₀) :=
    hev.contDiff.comp hexp
  have hfun : (fun τ : ℝ ↦
      (NormedSpace.exp (τ • (-(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H)))) ψ₀) =
      iteState H ψ₀ := funext fun τ ↦ (iteState_eq_clm H ψ₀ τ).symm
  rwa [hfun] at hcomp

/-- Exact derivative of imaginary-time evolution: `(d/dτ) (e^{-τ H} ψ₀) = -H (e^{-τ H} ψ₀)`. -/
theorem hasDerivAt_iteState (H : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (τ : ℝ) :
    HasDerivAt (iteState H ψ₀) (-(Matrix.toEuclideanLin H (iteState H ψ₀ τ))) τ := by
  let A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H
  have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-A)))
      ((-A) * NormedSpace.exp (τ • (-A))) τ :=
    hasDerivAt_exp_smul_const' (-A) τ
  let hev : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →L[ℝ] EuclideanSpace ℂ ι :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) ψ₀).restrictScalars ℝ
  have h2 : HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • (-A))) ψ₀)
      (((-A) * NormedSpace.exp (τ • (-A))) ψ₀) τ :=
    hev.hasFDerivAt.comp_hasDerivAt τ h1
  have hfun : (fun u : ℝ ↦ (NormedSpace.exp (u • (-A))) ψ₀) = iteState H ψ₀ :=
    funext fun u ↦ (iteState_eq_clm H ψ₀ u).symm
  rw [hfun] at h2
  have hval : (((-A) * NormedSpace.exp (τ • (-A))) ψ₀) =
      -(Matrix.toEuclideanLin H (iteState H ψ₀ τ)) := by
    rw [iteState_eq_clm]
    change -(A ((NormedSpace.exp (τ • (-A))) ψ₀)) = _
    congr 1
  rw [hval] at h2
  exact h2

/-- Derivative of `iteState` at `τ = 0`: `(d/dτ)|_{τ=0} (e^{-τ H} ψ₀) = -H ψ₀`. -/
theorem hasDerivAt_iteState_zero (H : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) :
    HasDerivAt (iteState H ψ₀) (-(Matrix.toEuclideanLin H ψ₀)) 0 := by
  simpa only [iteState_zero] using hasDerivAt_iteState H ψ₀ 0

private theorem norm_inner_sq_eq_re_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x y : H) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 = (⟪x, y⟫_ℂ * ⟪y, x⟫_ℂ).re := by
  have h : ⟪x, y⟫_ℂ * ⟪y, x⟫_ℂ = ((‖⟪x, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm y x, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h, Complex.ofReal_re]

private theorem hasFDerivAt_const_add {P' : Type*} [Finite P'] (θ u : EuclideanSpace ℝ P') :
    HasFDerivAt (fun w : EuclideanSpace ℝ P' ↦ θ + w)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ P')) u := by
  have : Fintype P' := Fintype.ofFinite P'
  have h := (hasFDerivAt_const θ u).fun_add (hasFDerivAt_id (𝕜 := ℝ) u)
  rwa [zero_add] at h

/-- Mixed derivative helper shared by Appendix A.2 Eq. (41) and Eqs. (42)–(45):
for the `i`-th `u`-partial derivative `G_i(u, τ) = ∂_{u_i} |⟨e^{-τ H} ψ_θ, ψ_{θ+u}⟩|²`,
at `(0, 0)` its `u`-directional derivative is `-2 (g v)_i` and its `τ`-derivative is
`-2 ∂_i ℒ(θ)`. -/
private theorem ite_overlap_sq_grad_fderiv
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℝ P → EuclideanSpace ℂ ι} {θ : EuclideanSpace ℝ P}
    (hnorm : ∀ᶠ φ in 𝓝 θ, ‖ψ φ‖ = 1) (hC2 : ContDiffAt ℝ 2 ψ θ) (i : P) :
    DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ P × ℝ ↦
        coordDeriv (fun u ↦ ‖⟪iteState H (ψ θ) p.2, ψ (θ + u)⟫_ℂ‖ ^ 2) i p.1) (0, 0) ∧
    (∀ v : EuclideanSpace ℝ P,
      fderiv ℝ
        (fun p : EuclideanSpace ℝ P × ℝ ↦
          coordDeriv (fun u ↦ ‖⟪iteState H (ψ θ) p.2, ψ (θ + u)⟫_ℂ‖ ^ 2) i p.1)
        (0, 0) (v, 0) =
        -2 * (Matrix.toEuclideanLin (fubiniStudyMetric ψ θ) v).ofLp i) ∧
    fderiv ℝ
      (fun p : EuclideanSpace ℝ P × ℝ ↦
        coordDeriv (fun u ↦ ‖⟪iteState H (ψ θ) p.2, ψ (θ + u)⟫_ℂ‖ ^ 2) i p.1)
      (0, 0) (0, 1) = -2 * coordDeriv (energyLoss H ψ) i θ := by
  let Gi : EuclideanSpace ℝ P × ℝ → ℝ :=
    fun p ↦ coordDeriv (fun u ↦ ‖⟪iteState H (ψ θ) p.2, ψ (θ + u)⟫_ℂ‖ ^ 2) i p.1
  change DifferentiableAt ℝ Gi (0, 0) ∧
    (∀ v, fderiv ℝ Gi (0, 0) (v, 0) =
      -2 * (Matrix.toEuclideanLin (fubiniStudyMetric ψ θ) v).ofLp i) ∧
    fderiv ℝ Gi (0, 0) (0, 1) = -2 * coordDeriv (energyLoss H ψ) i θ
  have hθ_norm : ‖ψ θ‖ = 1 := hnorm.self_of_nhds
  have hψ1 : ⟪ψ θ, ψ θ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hθ_norm]; simp
  have hdiff_ψ : DifferentiableAt ℝ ψ θ := hC2.differentiableAt (by norm_num)
  let Gexpr : EuclideanSpace ℝ P × ℝ → ℝ := fun p ↦
    (⟪iteState H (ψ θ) p.2, coordDeriv ψ i (θ + p.1)⟫_ℂ *
        ⟪ψ (θ + p.1), iteState H (ψ θ) p.2⟫_ℂ +
      ⟪iteState H (ψ θ) p.2, ψ (θ + p.1)⟫_ℂ *
        ⟪coordDeriv ψ i (θ + p.1), iteState H (ψ θ) p.2⟫_ℂ).re
  have hshift_eq : ∀ u : EuclideanSpace ℝ P,
      DifferentiableAt ℝ ψ (θ + u) →
      coordDeriv (fun w ↦ ψ (θ + w)) i u = coordDeriv ψ i (θ + u) := fun u hu ↦ by
    have hcomp : HasFDerivAt (fun w ↦ ψ (θ + w)) (fderiv ℝ ψ (θ + u)) u := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        hu.hasFDerivAt.comp u (hasFDerivAt_const_add θ u)
    rw [coordDeriv_eq_fderiv, hcomp.fderiv, coordDeriv_eq_fderiv]
  have hev_eq : Gi =ᶠ[𝓝 (0, 0)] Gexpr := by
    have hev_C2 : ∀ᶠ φ in 𝓝 θ, ContDiffAt ℝ 2 ψ φ := hC2.eventually (by simp)
    have hcont_add : ContinuousAt (fun p : EuclideanSpace ℝ P × ℝ ↦ θ + p.1) (0, 0) :=
      continuousAt_const.add continuous_fst.continuousAt
    have hev_p : ∀ᶠ p : EuclideanSpace ℝ P × ℝ in 𝓝 (0, 0), ContDiffAt ℝ 2 ψ (θ + p.1) := by
      have h0 : (fun p : EuclideanSpace ℝ P × ℝ ↦ θ + p.1) (0, 0) = θ := add_zero θ
      exact hcont_add.eventually (by rw [h0]; exact hev_C2)
    filter_upwards [hev_p] with p hpC2
    have hpd : DifferentiableAt ℝ ψ (θ + p.1) := hpC2.differentiableAt (by norm_num)
    have hsh : DifferentiableAt ℝ (fun w ↦ ψ (θ + w)) p.1 :=
      (hpd.hasFDerivAt.comp p.1 (hasFDerivAt_const_add θ p.1)).differentiableAt
    have h1 : DifferentiableAt ℝ (fun w ↦ ⟪iteState H (ψ θ) p.2, ψ (θ + w)⟫_ℂ) p.1 :=
      (hasFDerivAt_complexInner (hasFDerivAt_const _ p.1) hsh.hasFDerivAt).differentiableAt
    have h2 : DifferentiableAt ℝ (fun w ↦ ⟪ψ (θ + w), iteState H (ψ θ) p.2⟫_ℂ) p.1 :=
      (hasFDerivAt_complexInner hsh.hasFDerivAt (hasFDerivAt_const _ p.1)).differentiableAt
    have hprod : HasFDerivAt
        (fun w ↦ (⟪iteState H (ψ θ) p.2, ψ (θ + w)⟫_ℂ *
          ⟪ψ (θ + w), iteState H (ψ θ) p.2⟫_ℂ).re)
        (Complex.reCLM.comp
          (⟪iteState H (ψ θ) p.2, ψ (θ + p.1)⟫_ℂ •
              fderiv ℝ (fun w ↦ ⟪ψ (θ + w), iteState H (ψ θ) p.2⟫_ℂ) p.1 +
            ⟪ψ (θ + p.1), iteState H (ψ θ) p.2⟫_ℂ •
              fderiv ℝ (fun w ↦ ⟪iteState H (ψ θ) p.2, ψ (θ + w)⟫_ℂ) p.1)) p.1 :=
      Complex.reCLM.hasFDerivAt.comp p.1 (h1.hasFDerivAt.fun_mul h2.hasFDerivAt)
    have hΦ_eq : (fun w ↦ ‖⟪iteState H (ψ θ) p.2, ψ (θ + w)⟫_ℂ‖ ^ 2) =
        fun w ↦ (⟪iteState H (ψ θ) p.2, ψ (θ + w)⟫_ℂ *
          ⟪ψ (θ + w), iteState H (ψ θ) p.2⟫_ℂ).re := by
      ext w; exact norm_inner_sq_eq_re_mul _ _
    have h1i : fderiv ℝ (fun w ↦ ⟪iteState H (ψ θ) p.2, ψ (θ + w)⟫_ℂ) p.1
        (EuclideanSpace.single i (1 : ℝ)) = ⟪iteState H (ψ θ) p.2, coordDeriv ψ i (θ + p.1)⟫_ℂ := by
      have h := fderiv_complexInner_apply (differentiableAt_const (iteState H (ψ θ) p.2)) hsh
        (EuclideanSpace.single i (1 : ℝ))
      simpa only [fderiv_const_apply, zero_apply, inner_zero_left, zero_add,
        ← coordDeriv_eq_fderiv, hshift_eq p.1 hpd] using h
    have h2i : fderiv ℝ (fun w ↦ ⟪ψ (θ + w), iteState H (ψ θ) p.2⟫_ℂ) p.1
        (EuclideanSpace.single i (1 : ℝ)) = ⟪coordDeriv ψ i (θ + p.1), iteState H (ψ θ) p.2⟫_ℂ := by
      have h := fderiv_complexInner_apply hsh (differentiableAt_const (iteState H (ψ θ) p.2))
        (EuclideanSpace.single i (1 : ℝ))
      simpa only [fderiv_const_apply, zero_apply, inner_zero_right, add_zero,
        ← coordDeriv_eq_fderiv, hshift_eq p.1 hpd] using h
    dsimp only [Gi]
    rw [hΦ_eq, coordDeriv_eq_fderiv, hprod.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul,
      Complex.reCLM_apply, Gexpr]
    rw [h1i, h2i]
    congr 1
    ring
  have hd_ite : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ P × ℝ ↦ iteState H (ψ θ) p.2) (0, 0) :=
    DifferentiableAt.comp (f := Prod.snd) (g := iteState H (ψ θ)) (0, 0)
      ((contDiff_iteState H (ψ θ)).differentiable (by norm_num) 0) differentiableAt_snd
  have hd_add : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ P × ℝ ↦ θ + p.1) (0, 0) :=
    (differentiableAt_const θ).fun_add
      (differentiable_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ P) (F := ℝ)).differentiableAt
  have hd_ψ : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ P × ℝ ↦ ψ (θ + p.1)) (0, 0) := by
    have h0 : θ + (0 : EuclideanSpace ℝ P × ℝ).1 = θ := add_zero θ
    exact (h0.symm ▸ hdiff_ψ).comp (0, 0) hd_add
  have hd_dψ : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ P × ℝ ↦ coordDeriv ψ i (θ + p.1)) (0, 0) := by
    have h0 : θ + (0 : EuclideanSpace ℝ P × ℝ).1 = θ := add_zero θ
    exact (h0.symm ▸ differentiableAt_coordDeriv hC2 i).comp (0, 0) hd_add
  have hd_Gexpr : DifferentiableAt ℝ Gexpr (0, 0) := by
    have hA : DifferentiableAt ℝ
        (fun p ↦ ⟪iteState H (ψ θ) p.2, coordDeriv ψ i (θ + p.1)⟫_ℂ) (0, 0) :=
      (hasFDerivAt_complexInner hd_ite.hasFDerivAt hd_dψ.hasFDerivAt).differentiableAt
    have hB : DifferentiableAt ℝ
        (fun p ↦ ⟪ψ (θ + p.1), iteState H (ψ θ) p.2⟫_ℂ) (0, 0) :=
      (hasFDerivAt_complexInner hd_ψ.hasFDerivAt hd_ite.hasFDerivAt).differentiableAt
    have hC : DifferentiableAt ℝ
        (fun p ↦ ⟪iteState H (ψ θ) p.2, ψ (θ + p.1)⟫_ℂ) (0, 0) :=
      (hasFDerivAt_complexInner hd_ite.hasFDerivAt hd_ψ.hasFDerivAt).differentiableAt
    have hD : DifferentiableAt ℝ
        (fun p ↦ ⟪coordDeriv ψ i (θ + p.1), iteState H (ψ θ) p.2⟫_ℂ) (0, 0) :=
      (hasFDerivAt_complexInner hd_dψ.hasFDerivAt hd_ite.hasFDerivAt).differentiableAt
    exact Complex.reCLM.differentiableAt.comp (0, 0) ((hA.mul hB).add (hC.mul hD))
  have hd_Gi : DifferentiableAt ℝ Gi (0, 0) := hd_Gexpr.congr_of_eventuallyEq hev_eq
  refine ⟨hd_Gi, ?_, ?_⟩
  · have hcoord : ∀ j : P, fderiv ℝ Gi (0, 0) (EuclideanSpace.single j (1 : ℝ), 0) =
        -2 * fubiniStudyMetric ψ θ i j := fun j ↦ by
      rw [hev_eq.fderiv_eq]
      let inl : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ P × ℝ :=
        ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ P) ℝ
      have hcomp := hd_Gexpr.hasFDerivAt.comp (0 : EuclideanSpace ℝ P) inl.hasFDerivAt
      have hval : fderiv ℝ Gexpr (0, 0) (EuclideanSpace.single j (1 : ℝ), 0) =
          fderiv ℝ (fun u ↦ Gexpr (u, 0)) 0 (EuclideanSpace.single j (1 : ℝ)) := by
        change fderiv ℝ Gexpr (inl 0) (inl (EuclideanSpace.single j (1 : ℝ))) = _
        have hf := congrArg (fun L : EuclideanSpace ℝ P →L[ℝ] ℝ ↦
            L (EuclideanSpace.single j (1 : ℝ))) hcomp.fderiv
        simpa [Function.comp_def, inl] using hf.symm
      rw [hval]
      have hG0 : (fun u ↦ Gexpr (u, 0)) =
          fun u ↦ (⟪ψ θ, coordDeriv ψ i (θ + u)⟫_ℂ * ⟪ψ (θ + u), ψ θ⟫_ℂ +
            ⟪ψ θ, ψ (θ + u)⟫_ℂ * ⟪coordDeriv ψ i (θ + u), ψ θ⟫_ℂ).re := by
        ext u; simp [Gexpr, iteState_zero]
      rw [hG0]
      have hd_sh : DifferentiableAt ℝ (fun u ↦ ψ (θ + u)) 0 := by
        have h0 : θ + (0 : EuclideanSpace ℝ P) = θ := add_zero θ
        exact ((h0.symm ▸ hdiff_ψ).hasFDerivAt.comp 0 (hasFDerivAt_const_add θ 0)).differentiableAt
      have hd_dsh : DifferentiableAt ℝ (fun u ↦ coordDeriv ψ i (θ + u)) 0 := by
        have h0 : θ + (0 : EuclideanSpace ℝ P) = θ := add_zero θ
        exact ((h0.symm ▸ differentiableAt_coordDeriv hC2 i).hasFDerivAt.comp 0
          (hasFDerivAt_const_add θ 0)).differentiableAt
      have hA : DifferentiableAt ℝ (fun u ↦ ⟪ψ θ, coordDeriv ψ i (θ + u)⟫_ℂ) 0 :=
        (hasFDerivAt_complexInner (hasFDerivAt_const _ 0) hd_dsh.hasFDerivAt).differentiableAt
      have hB : DifferentiableAt ℝ (fun u ↦ ⟪ψ (θ + u), ψ θ⟫_ℂ) 0 :=
        (hasFDerivAt_complexInner hd_sh.hasFDerivAt (hasFDerivAt_const _ 0)).differentiableAt
      have hC : DifferentiableAt ℝ (fun u ↦ ⟪ψ θ, ψ (θ + u)⟫_ℂ) 0 :=
        (hasFDerivAt_complexInner (hasFDerivAt_const _ 0) hd_sh.hasFDerivAt).differentiableAt
      have hD : DifferentiableAt ℝ (fun u ↦ ⟪coordDeriv ψ i (θ + u), ψ θ⟫_ℂ) 0 :=
        (hasFDerivAt_complexInner hd_dsh.hasFDerivAt (hasFDerivAt_const _ 0)).differentiableAt
      have htot : HasFDerivAt
          (fun u ↦ (⟪ψ θ, coordDeriv ψ i (θ + u)⟫_ℂ * ⟪ψ (θ + u), ψ θ⟫_ℂ +
            ⟪ψ θ, ψ (θ + u)⟫_ℂ * ⟪coordDeriv ψ i (θ + u), ψ θ⟫_ℂ).re)
          (Complex.reCLM.comp
            ((⟪ψ θ, coordDeriv ψ i (θ + 0)⟫_ℂ • fderiv ℝ (fun u ↦ ⟪ψ (θ + u), ψ θ⟫_ℂ) 0 +
              ⟪ψ (θ + 0), ψ θ⟫_ℂ • fderiv ℝ (fun u ↦ ⟪ψ θ, coordDeriv ψ i (θ + u)⟫_ℂ) 0) +
            (⟪ψ θ, ψ (θ + 0)⟫_ℂ • fderiv ℝ (fun u ↦ ⟪coordDeriv ψ i (θ + u), ψ θ⟫_ℂ) 0 +
              ⟪coordDeriv ψ i (θ + 0), ψ θ⟫_ℂ • fderiv ℝ (fun u ↦ ⟪ψ θ, ψ (θ + u)⟫_ℂ) 0))) 0 :=
        Complex.reCLM.hasFDerivAt.comp 0
          ((hA.hasFDerivAt.fun_mul hB.hasFDerivAt).fun_add
            (hC.hasFDerivAt.fun_mul hD.hasFDerivAt))
      rw [htot.fderiv]
      have hsh_j : fderiv ℝ (fun u ↦ ψ (θ + u)) 0 (EuclideanSpace.single j (1 : ℝ)) =
          coordDeriv ψ j θ := by
        have hF : HasFDerivAt ψ (fderiv ℝ ψ θ) (θ + (0 : EuclideanSpace ℝ P)) := by
          rw [add_zero]; exact hdiff_ψ.hasFDerivAt
        have hc : HasFDerivAt (fun w ↦ ψ (θ + w)) (fderiv ℝ ψ θ) 0 := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
            hF.comp 0 (hasFDerivAt_const_add θ 0)
        rw [hc.fderiv, coordDeriv_eq_fderiv]
      have hdsh_j : fderiv ℝ (fun u ↦ coordDeriv ψ i (θ + u)) 0
          (EuclideanSpace.single j (1 : ℝ)) = coordDeriv₂ ψ j i θ := by
        have hF : HasFDerivAt (coordDeriv ψ i) (fderiv ℝ (coordDeriv ψ i) θ)
            (θ + (0 : EuclideanSpace ℝ P)) := by
          rw [add_zero]; exact (differentiableAt_coordDeriv hC2 i).hasFDerivAt
        have hc : HasFDerivAt (fun w ↦ coordDeriv ψ i (θ + w))
            (fderiv ℝ (coordDeriv ψ i) θ) 0 := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
            hF.comp 0 (hasFDerivAt_const_add θ 0)
        rw [hc.fderiv, ← coordDeriv_eq_fderiv, ← coordDeriv₂_eq_coordDeriv]
      have hAj := fderiv_complexInner_apply (differentiableAt_const (ψ θ)) hd_dsh
        (EuclideanSpace.single j (1 : ℝ))
      have hBj := fderiv_complexInner_apply hd_sh (differentiableAt_const (ψ θ))
        (EuclideanSpace.single j (1 : ℝ))
      have hCj := fderiv_complexInner_apply (differentiableAt_const (ψ θ)) hd_sh
        (EuclideanSpace.single j (1 : ℝ))
      have hDj := fderiv_complexInner_apply hd_dsh (differentiableAt_const (ψ θ))
        (EuclideanSpace.single j (1 : ℝ))
      simp only [fderiv_const_apply, zero_apply, inner_zero_left, inner_zero_right, zero_add,
        add_zero, hsh_j, hdsh_j] at hAj hBj hCj hDj
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul,
        Complex.reCLM_apply, hAj, hBj, hCj, hDj, add_zero, hψ1, one_mul]
      have h2nd := second_order_norm_identity hnorm hC2 j i
      have hre2nd := congrArg Complex.re h2nd
      simp only [Complex.add_re, Complex.zero_re] at hre2nd
      have hc1 : (⟪coordDeriv₂ ψ j i θ, ψ θ⟫_ℂ).re = (⟪ψ θ, coordDeriv₂ ψ j i θ⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      have hc2 : (⟪coordDeriv ψ j θ, coordDeriv ψ i θ⟫_ℂ).re =
          (⟪coordDeriv ψ i θ, coordDeriv ψ j θ⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      have hc3 : (⟪ψ θ, coordDeriv ψ i θ⟫_ℂ * ⟪coordDeriv ψ j θ, ψ θ⟫_ℂ).re =
          (⟪coordDeriv ψ i θ, ψ θ⟫_ℂ * ⟪ψ θ, coordDeriv ψ j θ⟫_ℂ).re := by
        have hbar : starRingEnd ℂ (⟪coordDeriv ψ i θ, ψ θ⟫_ℂ * ⟪ψ θ, coordDeriv ψ j θ⟫_ℂ) =
            ⟪ψ θ, coordDeriv ψ i θ⟫_ℂ * ⟪coordDeriv ψ j θ, ψ θ⟫_ℂ := by
          rw [map_mul, inner_conj_symm, inner_conj_symm]
        rw [← hbar, Complex.conj_re]
      have hc4 : (⟪coordDeriv ψ i θ, ψ θ⟫_ℂ * ⟪ψ θ, coordDeriv ψ j θ⟫_ℂ).re =
          (⟪ψ θ, coordDeriv ψ j θ⟫_ℂ * ⟪coordDeriv ψ i θ, ψ θ⟫_ℂ).re := by
        rw [mul_comm]
      rw [fubiniStudyMetric_apply, qgt_apply, Complex.sub_re]
      simp only [Complex.add_re]
      linarith
    intro v
    have hv_sum : (v, (0 : ℝ)) =
        ∑ j : P, v.ofLp j • (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)) := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        ext k
        simp [Pi.single_apply]
      · rw [Prod.snd_sum]
        simp
    rw [hv_sum, map_sum]
    simp_rw [map_smul, smul_eq_mul, hcoord]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · rw [hev_eq.fderiv_eq]
    let inr : ℝ →L[ℝ] EuclideanSpace ℝ P × ℝ :=
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ P) ℝ
    have hcomp := hd_Gexpr.hasFDerivAt.comp (0 : ℝ) inr.hasFDerivAt
    have hval : fderiv ℝ Gexpr (0, 0) (0, 1) = deriv (fun τ : ℝ ↦ Gexpr (0, τ)) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ Gexpr (0, τ)) (fderiv ℝ Gexpr (0, 0) (0, 1)) 0 := by
        simpa [Function.comp_def, inr] using hcomp.hasDerivAt
      exact h1.deriv.symm
    rw [hval]
    have hGτ : (fun τ : ℝ ↦ Gexpr (0, τ)) = fun τ ↦
        (⟪iteState H (ψ θ) τ, coordDeriv ψ i θ⟫_ℂ * ⟪ψ θ, iteState H (ψ θ) τ⟫_ℂ +
          ⟪iteState H (ψ θ) τ, ψ θ⟫_ℂ * ⟪coordDeriv ψ i θ, iteState H (ψ θ) τ⟫_ℂ).re := by
      ext τ; simp [Gexpr]
    rw [hGτ]
    have hd0 := hasDerivAt_iteState_zero H (ψ θ)
    have h1 : HasDerivAt (fun τ : ℝ ↦ ⟪iteState H (ψ θ) τ, coordDeriv ψ i θ⟫_ℂ)
        ⟪-(Matrix.toEuclideanLin H (ψ θ)), coordDeriv ψ i θ⟫_ℂ 0 := by
      have hf := hasFDerivAt_complexInner hd0.hasFDerivAt (hasFDerivAt_const (coordDeriv ψ i θ) 0)
      simpa [hasDerivAt_iff_hasFDerivAt, ContinuousLinearMap.smulRight_apply] using
        hf.hasDerivAt
    have h2 : HasDerivAt (fun τ : ℝ ↦ ⟪ψ θ, iteState H (ψ θ) τ⟫_ℂ)
        ⟪ψ θ, -(Matrix.toEuclideanLin H (ψ θ))⟫_ℂ 0 := by
      have hf := hasFDerivAt_complexInner (hasFDerivAt_const (ψ θ) 0) hd0.hasFDerivAt
      simpa [hasDerivAt_iff_hasFDerivAt, ContinuousLinearMap.smulRight_apply] using
        hf.hasDerivAt
    have h3 : HasDerivAt (fun τ : ℝ ↦ ⟪iteState H (ψ θ) τ, ψ θ⟫_ℂ)
        ⟪-(Matrix.toEuclideanLin H (ψ θ)), ψ θ⟫_ℂ 0 := by
      have hf := hasFDerivAt_complexInner hd0.hasFDerivAt (hasFDerivAt_const (ψ θ) 0)
      simpa [hasDerivAt_iff_hasFDerivAt, ContinuousLinearMap.smulRight_apply] using
        hf.hasDerivAt
    have h4 : HasDerivAt (fun τ : ℝ ↦ ⟪coordDeriv ψ i θ, iteState H (ψ θ) τ⟫_ℂ)
        ⟪coordDeriv ψ i θ, -(Matrix.toEuclideanLin H (ψ θ))⟫_ℂ 0 := by
      have hf := hasFDerivAt_complexInner (hasFDerivAt_const (coordDeriv ψ i θ) 0) hd0.hasFDerivAt
      simpa [hasDerivAt_iff_hasFDerivAt, ContinuousLinearMap.smulRight_apply] using
        hf.hasDerivAt
    have htot : HasDerivAt (fun τ : ℝ ↦
        (⟪iteState H (ψ θ) τ, coordDeriv ψ i θ⟫_ℂ * ⟪ψ θ, iteState H (ψ θ) τ⟫_ℂ +
          ⟪iteState H (ψ θ) τ, ψ θ⟫_ℂ * ⟪coordDeriv ψ i θ, iteState H (ψ θ) τ⟫_ℂ).re)
        ((⟪-(Matrix.toEuclideanLin H (ψ θ)), coordDeriv ψ i θ⟫_ℂ * ⟪ψ θ, iteState H (ψ θ) 0⟫_ℂ +
            ⟪iteState H (ψ θ) 0, coordDeriv ψ i θ⟫_ℂ * ⟪ψ θ, -(Matrix.toEuclideanLin H (ψ θ))⟫_ℂ) +
          (⟪-(Matrix.toEuclideanLin H (ψ θ)), ψ θ⟫_ℂ * ⟪coordDeriv ψ i θ, iteState H (ψ θ) 0⟫_ℂ +
            ⟪iteState H (ψ θ) 0, ψ θ⟫_ℂ *
              ⟪coordDeriv ψ i θ, -(Matrix.toEuclideanLin H (ψ θ))⟫_ℂ)).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ((h1.mul h2).add (h3.mul h4))
    rw [htot.deriv, iteState_zero, hψ1]
    simp only [inner_neg_left, inner_neg_right, mul_one, one_mul, mul_neg, neg_mul]
    have hre_orth : (⟪ψ θ, coordDeriv ψ i θ⟫_ℂ).re = 0 := by
      rw [coordDeriv_eq_fderiv]; exact re_inner_fderiv_eq_zero hnorm hdiff_ψ _
    have him_H : (⟪ψ θ, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ).im = 0 :=
      inner_hermitian_im_eq_zero hH (ψ θ)
    have hH_symm : ⟪(Matrix.toEuclideanLin H) (ψ θ), ψ θ⟫_ℂ =
        ⟪ψ θ, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ := by
      rw [← inner_conj_symm ((Matrix.toEuclideanLin H) (ψ θ)) (ψ θ)]
      apply Complex.ext
      · exact Complex.conj_re _
      · rw [Complex.conj_im, him_H, neg_zero]
    have hcross : (⟪(Matrix.toEuclideanLin H) (ψ θ), coordDeriv ψ i θ⟫_ℂ).re =
        (⟪coordDeriv ψ i θ, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    have hzero1 : (⟪ψ θ, coordDeriv ψ i θ⟫_ℂ *
        ⟪ψ θ, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ).re = 0 := by
      simp [Complex.mul_re, hre_orth, him_H]
    have hzero2 : (⟪ψ θ, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ *
        ⟪coordDeriv ψ i θ, ψ θ⟫_ℂ).re = 0 := by
      have hre_orth' : (⟪coordDeriv ψ i θ, ψ θ⟫_ℂ).re = 0 := by
        rw [← inner_conj_symm, Complex.conj_re]; exact hre_orth
      simp [Complex.mul_re, hre_orth', him_H]
    rw [coordDeriv_energyLoss_eq_re hH hdiff_ψ i, hH_symm]
    simp only [Complex.add_re, Complex.neg_re, hzero1, hzero2, hcross]
    ring

/-- Appendix A.2, Eq. (41): second-order joint multivariable Taylor expansion of the squared
imaginary-time overlap `|⟨e^{-δτ H} ψ_θ, ψ_{θ+δθ}⟩|²` around `(δθ, δτ) = (0, 0)`:
`|⟨ψ̄_θ, ψ_{θ+δθ}⟩|² = |⟨ψ̄_θ, ψ_θ⟩|² - 2 Dℒ(θ)(δθ) δτ - ⟨δθ, g(θ) δθ⟩ + o(‖(δθ, δτ)‖²)`. -/
theorem ite_overlap_sq_taylor_expansion
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℝ P → EuclideanSpace ℂ ι} {θ : EuclideanSpace ℝ P}
    (hnorm : ∀ᶠ φ in 𝓝 θ, ‖ψ φ‖ = 1) (hC2 : ContDiffAt ℝ 2 ψ θ) :
    (fun p : EuclideanSpace ℝ P × ℝ ↦
      ‖⟪iteState H (ψ θ) p.2, ψ (θ + p.1)⟫_ℂ‖ ^ 2 -
        ‖⟪iteState H (ψ θ) p.2, ψ θ⟫_ℂ‖ ^ 2 -
        (-2 * fderiv ℝ (energyLoss H ψ) θ p.1 * p.2 -
          ∑ i : P, ∑ j : P, fubiniStudyMetric ψ θ i j * p.1.ofLp i * p.1.ofLp j))
      =o[𝓝 (0 : EuclideanSpace ℝ P × ℝ)] (fun p ↦ ‖p‖ ^ 2) := by
  let Φ : EuclideanSpace ℝ P × ℝ → ℝ :=
    fun p ↦ ‖⟪iteState H (ψ θ) p.2, ψ (θ + p.1)⟫_ℂ‖ ^ 2
  let Φ₀ : EuclideanSpace ℝ P × ℝ → ℝ :=
    fun p ↦ ‖⟪iteState H (ψ θ) p.2, ψ θ⟫_ℂ‖ ^ 2
  let D : EuclideanSpace ℝ P × ℝ → ℝ := fun p ↦ Φ p - Φ₀ p
  have hΦ_C2 : ContDiffAt ℝ 2 Φ (0, 0) := by
    have hite : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ P × ℝ ↦ iteState H (ψ θ) p.2) (0, 0) :=
      (contDiff_iteState H (ψ θ)).contDiffAt.comp (0, 0) contDiff_snd.contDiffAt
    have hψ : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ P × ℝ ↦ ψ (θ + p.1)) (0, 0) := by
      have h0 : θ + (0 : EuclideanSpace ℝ P × ℝ).1 = θ := add_zero θ
      exact (h0.symm ▸ hC2).comp (0, 0) (contDiffAt_const.add contDiff_fst.contDiffAt)
    have hinn1 := contDiffAt_complexInner hite hψ
    have hinn2 := contDiffAt_complexInner hψ hite
    have hprod := Complex.reCLM.contDiff.contDiffAt.comp (0, 0) (hinn1.mul hinn2)
    refine hprod.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
    exact norm_inner_sq_eq_re_mul _ _
  have hΦ₀_C2 : ContDiffAt ℝ 2 Φ₀ (0, 0) := by
    have hite : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ P × ℝ ↦ iteState H (ψ θ) p.2) (0, 0) :=
      (contDiff_iteState H (ψ θ)).contDiffAt.comp (0, 0) contDiff_snd.contDiffAt
    have hinn1 := contDiffAt_complexInner hite (contDiffAt_const (c := ψ θ))
    have hinn2 := contDiffAt_complexInner (contDiffAt_const (c := ψ θ)) hite
    have hprod := Complex.reCLM.contDiff.contDiffAt.comp (0, 0) (hinn1.mul hinn2)
    refine hprod.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
    exact norm_inner_sq_eq_re_mul _ _
  have hD_C2 : ContDiffAt ℝ 2 D (0, 0) := hΦ_C2.sub hΦ₀_C2
  have hD0 : D (0, 0) = 0 := by simp [D, Φ, Φ₀]
  have hD_u0 : ∀ τ : ℝ, D (0, τ) = 0 := fun τ ↦ by simp [D, Φ, Φ₀]
  have hD_fderiv0 : fderiv ℝ D (0, 0) = 0 := by
    have hdiff_D : DifferentiableAt ℝ D (0, 0) := hD_C2.differentiableAt (by norm_num)
    have hDτ : fderiv ℝ D (0, 0) (0, 1) = 0 := by
      let inr : ℝ →L[ℝ] EuclideanSpace ℝ P × ℝ :=
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ P) ℝ
      have hc := hdiff_D.hasFDerivAt.comp (0 : ℝ) inr.hasFDerivAt
      have hf := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hc.fderiv
      have h0 : (fun τ : ℝ ↦ D (inr τ)) = fun _ ↦ (0 : ℝ) := by ext τ; exact hD_u0 τ
      change fderiv ℝ D (0, 0) (inr 1) = 0
      rw [← ContinuousLinearMap.comp_apply, ← hf]
      change fderiv ℝ (fun τ : ℝ ↦ D (inr τ)) 0 1 = 0
      rw [h0, fderiv_const_apply, zero_apply]
    have hDu : ∀ v : EuclideanSpace ℝ P, fderiv ℝ D (0, 0) (v, 0) = 0 := fun v ↦ by
      let inl : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ P × ℝ :=
        ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ P) ℝ
      have hc := hdiff_D.hasFDerivAt.comp (0 : EuclideanSpace ℝ P) inl.hasFDerivAt
      have hf := congrArg (fun L : EuclideanSpace ℝ P →L[ℝ] ℝ ↦ L v) hc.fderiv
      change fderiv ℝ D (0, 0) (inl v) = 0
      rw [← ContinuousLinearMap.comp_apply, ← hf]
      change fderiv ℝ (fun u ↦ D (inl u)) 0 v = 0
      have hD0_fn : (fun u ↦ D (inl u)) =
          fun u ↦ (⟪ψ θ, ψ (θ + u)⟫_ℂ * ⟪ψ (θ + u), ψ θ⟫_ℂ).re - 1 := by
        ext u
        simp only [D, Φ, Φ₀, inl, ContinuousLinearMap.inl_apply, iteState_zero]
        rw [norm_inner_sq_eq_re_mul, inner_self_eq_norm_sq_to_K, hnorm.self_of_nhds]
        simp
      rw [hD0_fn]
      have hsh : DifferentiableAt ℝ (fun u ↦ ψ (θ + u)) 0 := by
        have h0 : θ + (0 : EuclideanSpace ℝ P) = θ := add_zero θ
        exact ((h0.symm ▸ hC2.differentiableAt (by norm_num)).hasFDerivAt.comp 0
          (hasFDerivAt_const_add θ 0)).differentiableAt
      have h1 : DifferentiableAt ℝ (fun u ↦ ⟪ψ θ, ψ (θ + u)⟫_ℂ) 0 :=
        (hasFDerivAt_complexInner (hasFDerivAt_const _ 0) hsh.hasFDerivAt).differentiableAt
      have h2 : DifferentiableAt ℝ (fun u ↦ ⟪ψ (θ + u), ψ θ⟫_ℂ) 0 :=
        (hasFDerivAt_complexInner hsh.hasFDerivAt (hasFDerivAt_const _ 0)).differentiableAt
      have hprod : HasFDerivAt
          (fun u ↦ (⟪ψ θ, ψ (θ + u)⟫_ℂ * ⟪ψ (θ + u), ψ θ⟫_ℂ).re - 1)
          (Complex.reCLM.comp
            (⟪ψ θ, ψ (θ + 0)⟫_ℂ • fderiv ℝ (fun u ↦ ⟪ψ (θ + u), ψ θ⟫_ℂ) 0 +
              ⟪ψ (θ + 0), ψ θ⟫_ℂ • fderiv ℝ (fun u ↦ ⟪ψ θ, ψ (θ + u)⟫_ℂ) 0) - 0) 0 :=
        (Complex.reCLM.hasFDerivAt.comp 0
          (h1.hasFDerivAt.fun_mul h2.hasFDerivAt)).fun_sub (hasFDerivAt_const (1 : ℝ) 0)
      rw [hprod.fderiv]
      have h1v := fderiv_complexInner_apply (differentiableAt_const (ψ θ)) hsh v
      have h2v := fderiv_complexInner_apply hsh (differentiableAt_const (ψ θ)) v
      have hshv : fderiv ℝ (fun u ↦ ψ (θ + u)) 0 v = fderiv ℝ ψ θ v := by
        have hF : HasFDerivAt ψ (fderiv ℝ ψ θ) (θ + (0 : EuclideanSpace ℝ P)) := by
          rw [add_zero]; exact (hC2.differentiableAt (by norm_num)).hasFDerivAt
        have hcp : HasFDerivAt (fun w ↦ ψ (θ + w)) (fderiv ℝ ψ θ) 0 := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
            hF.comp 0 (hasFDerivAt_const_add θ 0)
        rw [hcp.fderiv]
      simp only [fderiv_const_apply, zero_apply, inner_zero_left, inner_zero_right, zero_add,
        add_zero, hshv] at h1v h2v
      have hψ1 : ⟪ψ θ, ψ θ⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hnorm.self_of_nhds]; simp
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul,
        Complex.reCLM_apply, h1v, h2v, add_zero, hψ1, one_mul, sub_zero, Complex.add_re]
      rw [← inner_conj_symm (fderiv ℝ ψ θ v) (ψ θ), Complex.conj_re]
      have hre := re_inner_fderiv_eq_zero hnorm (hC2.differentiableAt (by norm_num)) v
      linarith
    apply ContinuousLinearMap.ext
    intro p
    have hp : p = (p.1, 0) + p.2 • (0, 1) := by apply Prod.ext <;> simp
    rw [hp, map_add, map_smul, hDu p.1, hDτ, smul_zero, add_zero, zero_apply]
  have hD_hess_ττ : fderiv ℝ (fderiv ℝ D) (0, 0) (0, 1) (0, 1) = 0 := by
    let inr : ℝ →L[ℝ] EuclideanSpace ℝ P × ℝ :=
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ P) ℝ
    have hD1 : DifferentiableAt ℝ (fderiv ℝ D) (0, 0) :=
      (hD_C2.hasFDerivAt_fderiv (by norm_num)).differentiableAt
    have hcomp_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), fderiv ℝ D (0, τ) (0, 1) = 0 := by
      have hev_C2 : ∀ᶠ p in 𝓝 (0, 0), ContDiffAt ℝ 2 D p := hD_C2.eventually (by simp)
      have hev_τ : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 D (inr τ) :=
        inr.continuous.continuousAt.eventually (by simpa [inr] using hev_C2)
      filter_upwards [hev_τ] with τ hτ
      have hdiff := hτ.differentiableAt (by norm_num)
      have hc := hdiff.hasFDerivAt.comp τ inr.hasFDerivAt
      have hf := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hc.fderiv
      change fderiv ℝ D (inr τ) (inr 1) = 0
      rw [← ContinuousLinearMap.comp_apply, ← hf]
      change fderiv ℝ (fun s : ℝ ↦ D (inr s)) τ 1 = 0
      have h0 : (fun s : ℝ ↦ D (inr s)) = fun _ ↦ (0 : ℝ) := by ext s; exact hD_u0 s
      rw [h0, fderiv_const_apply, zero_apply]
    have hfn : HasFDerivAt (fun τ : ℝ ↦ fderiv ℝ D (inr τ) (inr 1))
        (((ContinuousLinearMap.apply ℝ ℝ (inr 1)).comp
          (fderiv ℝ (fderiv ℝ D) (0, 0))).comp inr) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ (inr 1)).hasFDerivAt.comp (0, 0) hD1.hasFDerivAt).comp 0
        inr.hasFDerivAt
    have heq : (fun τ : ℝ ↦ fderiv ℝ D (inr τ) (inr 1)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := hcomp_ev
    have hf0 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hfn.fderiv.symm.trans heq.fderiv_eq)
    simpa [inr, ContinuousLinearMap.comp_apply, fderiv_const_apply] using hf0
  have hD_hess_i : ∀ i : P, ∀ w : EuclideanSpace ℝ P × ℝ,
      fderiv ℝ (fderiv ℝ D) (0, 0) w (EuclideanSpace.single i (1 : ℝ), 0) =
        fderiv ℝ (fun p : EuclideanSpace ℝ P × ℝ ↦
          coordDeriv (fun u ↦ ‖⟪iteState H (ψ θ) p.2, ψ (θ + u)⟫_ℂ‖ ^ 2) i p.1) (0, 0) w := by
    intro i w
    have hD1 : DifferentiableAt ℝ (fderiv ℝ D) (0, 0) :=
      (hD_C2.hasFDerivAt_fderiv (by norm_num)).differentiableAt
    let ei : EuclideanSpace ℝ P × ℝ := (EuclideanSpace.single i (1 : ℝ), 0)
    have hev_eq : (fun p ↦ fderiv ℝ D p ei) =ᶠ[𝓝 (0, 0)]
        fun p ↦ coordDeriv (fun u ↦ ‖⟪iteState H (ψ θ) p.2, ψ (θ + u)⟫_ℂ‖ ^ 2) i p.1 := by
      have hev_C2 : ∀ᶠ p in 𝓝 (0, 0), ContDiffAt ℝ 2 D p := hD_C2.eventually (by simp)
      filter_upwards [hev_C2] with p hp
      have hdiff := hp.differentiableAt (by norm_num)
      let inl : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ P × ℝ :=
        ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ P) ℝ
      have htr : HasFDerivAt (fun u : EuclideanSpace ℝ P ↦ (u, p.2)) inl p.1 :=
        (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
      have hc := hdiff.hasFDerivAt.comp p.1 htr
      have hf := congrArg (fun L : EuclideanSpace ℝ P →L[ℝ] ℝ ↦
          L (EuclideanSpace.single i (1 : ℝ))) hc.fderiv
      have h0 : fderiv ℝ D p ei = fderiv ℝ (fun u ↦ D (u, p.2)) p.1
          (EuclideanSpace.single i (1 : ℝ)) := by
        change fderiv ℝ D p (inl (EuclideanSpace.single i (1 : ℝ))) = _
        rw [← ContinuousLinearMap.comp_apply, ← hf]
        rfl
      rw [h0, coordDeriv_eq_fderiv]
      have hsub : (fun u ↦ D (u, p.2)) = fun u ↦ Φ (u, p.2) - Φ₀ (0, p.2) := by
        ext u; simp [D, Φ₀]
      rw [hsub]
      have hΦp : DifferentiableAt ℝ (fun u ↦ Φ (u, p.2)) p.1 := by
        have hcomp := (hdiff.comp p.1 htr.differentiableAt).fun_add
          (differentiableAt_const (Φ₀ (0, p.2)))
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
        simp [D, Φ₀]
      rw [(hΦp.hasFDerivAt.fun_sub (hasFDerivAt_const (Φ₀ (0, p.2)) p.1)).fderiv, sub_zero]
    have hfn : HasFDerivAt (fun p ↦ fderiv ℝ D p ei)
        ((ContinuousLinearMap.apply ℝ ℝ ei).comp (fderiv ℝ (fderiv ℝ D) (0, 0))) (0, 0) :=
      (ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp (0, 0) hD1.hasFDerivAt
    have hf := congrArg (fun L : (EuclideanSpace ℝ P × ℝ) →L[ℝ] ℝ ↦ L w)
      (hfn.fderiv.symm.trans hev_eq.fderiv_eq)
    simpa [ContinuousLinearMap.comp_apply, ei] using hf
  have hsymm : ∀ a b : EuclideanSpace ℝ P × ℝ,
      fderiv ℝ (fderiv ℝ D) (0, 0) a b = fderiv ℝ (fderiv ℝ D) (0, 0) b a := fun a b ↦ by
    have h := TauCeti.fderiv_fderiv_apply_comm hD_C2
      (by rw [minSmoothness_of_isRCLikeNormedField]) b a
    have ha := congrArg (fun L : (EuclideanSpace ℝ P × ℝ) →L[ℝ] ℝ ↦ L b)
      (hD_C2.hasFDerivAt_fderiv_apply le_rfl a).fderiv
    have hb := congrArg (fun L : (EuclideanSpace ℝ P × ℝ) →L[ℝ] ℝ ↦ L a)
      (hD_C2.hasFDerivAt_fderiv_apply le_rfl b).fderiv
    simp only [ContinuousLinearMap.flip_apply] at ha hb
    rw [← ha, ← hb]
    exact h
  have hquad_eval : ∀ p : EuclideanSpace ℝ P × ℝ,
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ D) (0, 0) p p =
        -2 * fderiv ℝ (energyLoss H ψ) θ p.1 * p.2 -
          ∑ i : P, ∑ j : P, fubiniStudyMetric ψ θ i j * p.1.ofLp i * p.1.ofLp j := fun p ↦ by
    have hp : p = (p.1, 0) + p.2 • (0, 1) := by apply Prod.ext <;> simp
    have hsplit : fderiv ℝ (fderiv ℝ D) (0, 0) p p =
        fderiv ℝ (fderiv ℝ D) (0, 0) (p.1, 0) (p.1, 0) +
          2 * p.2 * fderiv ℝ (fderiv ℝ D) (0, 0) (0, 1) (p.1, 0) := by
      conv_lhs => rw [hp]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hD_hess_ττ, mul_zero,
        add_zero]
      rw [hsymm (p.1, 0) (0, 1)]
      ring
    have hp1 : (p.1, (0 : ℝ)) =
        ∑ i : P, p.1.ofLp i • (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        ext k
        simp [Pi.single_apply]
      · rw [Prod.snd_sum]
        simp
    have huu : fderiv ℝ (fderiv ℝ D) (0, 0) (p.1, 0) (p.1, 0) =
        -2 * ∑ i : P, ∑ j : P, fubiniStudyMetric ψ θ i j * p.1.ofLp i * p.1.ofLp j := by
      conv_lhs => arg 2; rw [hp1]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      have hterm : ∀ i : P,
          fderiv ℝ (fderiv ℝ D) (0, 0) (p.1, 0) (EuclideanSpace.single i (1 : ℝ), 0) =
            -2 * (Matrix.toEuclideanLin (fubiniStudyMetric ψ θ) p.1).ofLp i := fun i ↦ by
        rw [hD_hess_i i (p.1, 0)]
        exact (ite_overlap_sq_grad_fderiv hH hnorm hC2 i).2.1 p.1
      trans ∑ i : P, p.1.ofLp i * (-2 * (Matrix.toEuclideanLin (fubiniStudyMetric ψ θ) p.1).ofLp i)
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have huτ : fderiv ℝ (fderiv ℝ D) (0, 0) (0, 1) (p.1, 0) =
        -2 * fderiv ℝ (energyLoss H ψ) θ p.1 := by
      conv_lhs => rw [hp1]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      have hterm : ∀ i : P,
          fderiv ℝ (fderiv ℝ D) (0, 0) (0, 1) (EuclideanSpace.single i (1 : ℝ), 0) =
            -2 * coordDeriv (energyLoss H ψ) i θ := fun i ↦ by
        rw [hD_hess_i i (0, 1)]
        exact (ite_overlap_sq_grad_fderiv hH hnorm hC2 i).2.2
      simp_rw [hterm]
      rw [fderiv_apply_eq_sum_coordDeriv (energyLoss H ψ) θ p.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [smul_eq_mul]
      ring
    rw [hsplit, huu, huτ]
    ring
  have htay := isLittleO_taylor_two hD_C2
  refine htay.congr' (Eventually.of_forall fun p ↦ ?_) EventuallyEq.rfl
  change D ((0 : EuclideanSpace ℝ P × ℝ) + p) -
    (D (0, 0) + fderiv ℝ D (0, 0) p + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ D) (0, 0) p p) = _
  rw [zero_add, hD0, hD_fderiv0, zero_apply, zero_add, zero_add, hquad_eval p]

/-- Appendix A.2, Eqs. (42)–(45): Continuous-time limit of projected imaginary-time evolution.
If a differentiable parameter curve `δθ(δτ)` with `δθ(0) = 0` and velocity `δθ'(0) = v`
satisfies the first-order optimality condition `∇_{δθ} |⟨e^{-δτ H} ψ_θ, ψ_{θ+δθ}⟩|² = 0`
for all sufficiently small `δτ`, then `v` satisfies the QNG differential equation
`g(θ) v = -∇ℒ(θ)` (Eq. (45)). -/
theorem projected_ite_ode_limit
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℝ P → EuclideanSpace ℂ ι} {θ : EuclideanSpace ℝ P}
    (hnorm : ∀ᶠ φ in 𝓝 θ, ‖ψ φ‖ = 1) (hC2 : ContDiffAt ℝ 2 ψ θ)
    {δθ : ℝ → EuclideanSpace ℝ P} {v : EuclideanSpace ℝ P}
    (hδθ0 : δθ 0 = 0) (hδθ_deriv : HasDerivAt δθ v 0)
    (hopt : ∀ᶠ τ in 𝓝 (0 : ℝ),
      fderiv ℝ (fun u ↦ ‖⟪iteState H (ψ θ) τ, ψ (θ + u)⟫_ℂ‖ ^ 2) (δθ τ) = 0) :
    (Matrix.toEuclideanLin (fubiniStudyMetric ψ θ)) v = -gradient (energyLoss H ψ) θ := by
  have hdiffL : DifferentiableAt ℝ (energyLoss H ψ) θ :=
    (hasFDerivAt_energyLoss hH (hC2.differentiableAt (by norm_num))).differentiableAt
  ext i
  rw [PiLp.neg_apply, gradient_ofLp_eq_coordDeriv hdiffL i]
  let Gi : EuclideanSpace ℝ P × ℝ → ℝ :=
    fun p ↦ coordDeriv (fun u ↦ ‖⟪iteState H (ψ θ) p.2, ψ (θ + u)⟫_ℂ‖ ^ 2) i p.1
  have ⟨hGi_diff, hGi_u, hGi_τ⟩ := ite_overlap_sq_grad_fderiv hH hnorm hC2 i
  have hcurve : HasDerivAt (fun τ : ℝ ↦ (δθ τ, τ)) (v, (1 : ℝ)) 0 :=
    hδθ_deriv.prodMk (hasDerivAt_id 0)
  have hGi_at : HasFDerivAt Gi (fderiv ℝ Gi (0, 0)) ((fun τ : ℝ ↦ (δθ τ, τ)) 0) := by
    dsimp only
    rw [hδθ0]
    exact hGi_diff.hasFDerivAt
  have hcomp : HasDerivAt (fun τ : ℝ ↦ Gi (δθ τ, τ)) (fderiv ℝ Gi (0, 0) (v, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ ↦ (δθ τ, τ)) 0 hGi_at hcurve
  have hev0 : (fun τ : ℝ ↦ Gi (δθ τ, τ)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopt] with τ hτ
    simp only [Gi, coordDeriv_eq_fderiv, hτ, zero_apply]
  have hderiv0 : fderiv ℝ Gi (0, 0) (v, 1) = 0 := by
    have h1 := hcomp.deriv
    have h2 : deriv (fun τ : ℝ ↦ Gi (δθ τ, τ)) 0 = 0 := by
      rw [hev0.deriv_eq, deriv_const]
    linarith
  have hsplit : (v, (1 : ℝ)) = (v, 0) + (0, 1) := by apply Prod.ext <;> simp
  rw [hsplit, map_add, hGi_u v, hGi_τ] at hderiv0
  linarith

end ImaginaryTimeEvolution

/-! ### Section 2.3 & Appendix A.3 (Eqs. (46)–(55)): Classical Curvature & Pinsker Bound -/

section ClassicalCurvature

variable {P ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι]

/-- Appendix A.3, Eq. (46): the expected score vanishes,
`∑_x p_θ(x) ∂_i log p_θ(x) = 0`. -/
theorem score_expectation_eq_zero {P' : Type*} [Finite P'] [DecidableEq P']
    {p : EuclideanSpace ℝ P' → ι → ℝ} {θ : EuclideanSpace ℝ P'}
    (hp_pos : ∀ x, 0 < p θ x)
    (hp_sum : ∀ᶠ φ in 𝓝 θ, ∑ x : ι, p φ x = 1)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun φ ↦ p φ x) θ) (i : P') :
    ∑ x : ι, p θ x * coordDeriv (fun φ ↦ Real.log (p φ x)) i θ = 0 := by
  have hterm : ∀ x : ι, p θ x * coordDeriv (fun φ ↦ Real.log (p φ x)) i θ =
      coordDeriv (fun φ ↦ p φ x) i θ := fun x ↦ by
    rw [coordDeriv_log_eq_div (hp_pos x) (hp_diff x) i, mul_div_cancel₀ _ (hp_pos x).ne']
  simp_rw [hterm]
  rw [← coordDeriv_sum Finset.univ i (fun x _ ↦ hp_diff x)]
  have heq : (fun φ ↦ ∑ x : ι, p φ x) =ᶠ[𝓝 θ] fun _ ↦ (1 : ℝ) := hp_sum
  rw [coordDeriv_eq_fderiv, heq.fderiv_eq]
  simp

/-- Appendix A.3, Eq. (47): differentiating the score identity once more gives
`∑_x p_θ(x) (∂_i log p_θ(x) ∂_j log p_θ(x) + ∂_i ∂_j log p_θ(x)) = 0`. -/
theorem score_mul_add_hessian_log_expectation_eq_zero
    {p : EuclideanSpace ℝ P → ι → ℝ} {θ : EuclideanSpace ℝ P}
    (hp_pos : ∀ x, 0 < p θ x)
    (hp_sum : ∀ᶠ φ in 𝓝 θ, ∑ x : ι, p φ x = 1)
    (hp_C2 : ∀ x, ContDiffAt ℝ 2 (fun φ ↦ p φ x) θ) (i j : P) :
    ∑ x : ι, p θ x *
      (coordDeriv (fun φ ↦ Real.log (p φ x)) i θ *
        coordDeriv (fun φ ↦ Real.log (p φ x)) j θ +
        coordDeriv₂ (fun φ ↦ Real.log (p φ x)) i j θ) = 0 := by
  have hlog_C2 : ∀ x : ι, ContDiffAt ℝ 2 (fun φ ↦ Real.log (p φ x)) θ := fun x ↦
    (hp_C2 x).log (hp_pos x).ne'
  have hterm_diff : ∀ x : ι,
      DifferentiableAt ℝ (fun φ ↦ p φ x * coordDeriv (fun y ↦ Real.log (p y x)) j φ) θ :=
    fun x ↦ ((hp_C2 x).differentiableAt (by norm_num)).mul
      (differentiableAt_coordDeriv (hlog_C2 x) j)
  have hprod_deriv : ∀ x : ι,
      coordDeriv (fun φ ↦ p φ x * coordDeriv (fun y ↦ Real.log (p y x)) j φ) i θ =
        p θ x * (coordDeriv (fun φ ↦ Real.log (p φ x)) i θ *
          coordDeriv (fun φ ↦ Real.log (p φ x)) j θ +
          coordDeriv₂ (fun φ ↦ Real.log (p φ x)) i j θ) := fun x ↦ by
    have h1 := ((hp_C2 x).differentiableAt (by norm_num)).hasFDerivAt
    have h2 := (differentiableAt_coordDeriv (hlog_C2 x) j).hasFDerivAt
    have hm := h1.fun_mul h2
    rw [coordDeriv_eq_fderiv, hm.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← coordDeriv_eq_fderiv,
      ← coordDeriv₂_eq_coordDeriv]
    rw [coordDeriv_log_eq_div (hp_pos x) ((hp_C2 x).differentiableAt (by norm_num)) i]
    have hp_ne : p θ x ≠ 0 := (hp_pos x).ne'
    field_simp [hp_ne]
    ring
  have hev_zero :
      (fun φ ↦ ∑ x : ι, p φ x * coordDeriv (fun y ↦ Real.log (p y x)) j φ) =ᶠ[𝓝 θ]
        fun _ ↦ (0 : ℝ) := by
    have hev_pos : ∀ᶠ φ in 𝓝 θ, ∀ x : ι, 0 < p φ x :=
      eventually_all.mpr fun x ↦
        ((hp_C2 x).continuousAt).eventually (isOpen_Ioi.mem_nhds (hp_pos x))
    have hev_C2 : ∀ᶠ φ in 𝓝 θ, ∀ x : ι, ContDiffAt ℝ 2 (fun y ↦ p y x) φ :=
      eventually_all.mpr fun x ↦ (hp_C2 x).eventually (by simp)
    have hev_sum : ∀ᶠ φ in 𝓝 θ, ∀ᶠ y in 𝓝 φ, ∑ x : ι, p y x = 1 :=
      eventually_eventually_nhds.mpr hp_sum
    filter_upwards [hev_pos, hev_C2, hev_sum] with φ hφ_pos hφ_C2 hφ_sum
    exact score_expectation_eq_zero hφ_pos hφ_sum
      (fun x ↦ (hφ_C2 x).differentiableAt (by norm_num)) j
  have hsum_deriv :
      ∑ x : ι, coordDeriv (fun φ ↦ p φ x * coordDeriv (fun y ↦ Real.log (p y x)) j φ) i θ = 0 := by
    rw [← coordDeriv_sum Finset.univ i (fun x _ ↦ hterm_diff x), coordDeriv_eq_fderiv,
      hev_zero.fderiv_eq]
    simp
  simp_rw [← hprod_deriv]
  exact hsum_deriv

/-- Appendix A.3, Eq. (48): the classical Fisher Information Matrix equals minus the expected
log-likelihood Hessian: `I_{ij}(θ) = -∑_x p_θ(x) ∂_i ∂_j log p_θ(x)`. -/
theorem fisherInfoMatrix_eq_neg_expected_hessian_log
    {p : EuclideanSpace ℝ P → ι → ℝ} {θ : EuclideanSpace ℝ P}
    (hp_pos : ∀ x, 0 < p θ x)
    (hp_sum : ∀ᶠ φ in 𝓝 θ, ∑ x : ι, p φ x = 1)
    (hp_C2 : ∀ x, ContDiffAt ℝ 2 (fun φ ↦ p φ x) θ) (i j : P) :
    fisherInfoMatrix p θ i j =
      -∑ x : ι, p θ x * coordDeriv₂ (fun φ ↦ Real.log (p φ x)) i j θ := by
  have h0 := score_mul_add_hessian_log_expectation_eq_zero hp_pos hp_sum hp_C2 i j
  rw [fisherInfoMatrix_apply]
  have hsplit : ∑ x : ι, p θ x *
      (coordDeriv (fun φ ↦ Real.log (p φ x)) i θ *
        coordDeriv (fun φ ↦ Real.log (p φ x)) j θ +
        coordDeriv₂ (fun φ ↦ Real.log (p φ x)) i j θ) =
      (∑ x : ι, p θ x * coordDeriv (fun φ ↦ Real.log (p φ x)) i θ *
        coordDeriv (fun φ ↦ Real.log (p φ x)) j θ) +
      ∑ x : ι, p θ x * coordDeriv₂ (fun φ ↦ Real.log (p φ x)) i j θ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  linarith

/-- Appendix A.3, Eqs. (49)–(50): `D(p ‖ q_θ) = ℒ(θ) - S(p)`, where
`ℒ(θ) = -∑_x p(x) log q_θ(x)` is the population negative-log-likelihood and
`S(p) = -∑_x p(x) log p(x)` is Shannon entropy. -/
theorem relativeEntropy_eq_nllLoss_sub_shannonEntropy {P' : Type*}
    (p : ProbabilitySimplex ι) (q : EuclideanSpace ℝ P' → ProbabilitySimplex ι)
    (θ : EuclideanSpace ℝ P') (hp_pos : ∀ x, 0 < p.val x) (hq_pos : ∀ x, 0 < (q θ).val x) :
    relativeEntropy p (q θ) = nllLoss p (fun φ ↦ (q φ).val) θ - shannonEntropy p := by
  rw [relativeEntropy_eq, nllLoss_eq, shannonEntropy_eq]
  rw [sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.log_div (hp_pos x).ne' (hq_pos x).ne']
  ring

/-- Bridge from `relativeEntropy` on `ProbabilitySimplex ι` to Mathlib's `InformationTheory.klDiv`
via `Cslib.Probability.PMF.toReal_klDiv_toMeasure`. -/
theorem relativeEntropy_eq_toReal_klDiv [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p q : ProbabilitySimplex ι) (hq_pos : ∀ x, 0 < q.val x) :
    relativeEntropy p q =
      (InformationTheory.klDiv p.toPMF.toMeasure q.toPMF.toMeasure).toReal := by
  have hsupp : p.toPMF.support ⊆ q.toPMF.support := fun x _ ↦
    q.mem_support_toPMF_of_pos (hq_pos x)
  rw [Cslib.Probability.PMF.toReal_klDiv_toMeasure hsupp, relativeEntropy_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [ProbabilitySimplex.toReal_toPMF_apply]

/-- Nonnegativity of relative entropy (Gibbs' inequality) and the loss deficit
`ℒ(θ) - S(p) ≥ 0` (Appendix A.3, line 423), reusing
`Cslib.Probability.PMF.sum_mul_log_div_nonneg`. -/
theorem relativeEntropy_nonneg (p q : ProbabilitySimplex ι) (hq_pos : ∀ x, 0 < q.val x) :
    0 ≤ relativeEntropy p q := by
  have hsupp : p.toPMF.support ⊆ q.toPMF.support := fun x _ ↦
    q.mem_support_toPMF_of_pos (hq_pos x)
  have h := Cslib.Probability.PMF.sum_mul_log_div_nonneg hsupp
  rw [relativeEntropy_eq]
  refine h.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
  simp only [ProbabilitySimplex.toReal_toPMF_apply]

/-- Pinsker's inequality on `ProbabilitySimplex ι` (Appendix A.3, line 419):
`(1/2) ‖p - q‖₁² ≤ D(p ‖ q)`, proven directly via
`Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div` and `Cslib.Probability.PMF.dist_eq`. -/
theorem l1_sq_le_two_mul_relativeEntropy (p q : ProbabilitySimplex ι)
    (hq_pos : ∀ x, 0 < q.val x) :
    (1 / 2 : ℝ) * (∑ x : ι, |p.val x - q.val x|) ^ 2 ≤ relativeEntropy p q := by
  have hsupp : p.toPMF.support ⊆ q.toPMF.support := fun x _ ↦
    q.mem_support_toPMF_of_pos (hq_pos x)
  have hp := Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div hsupp
  rw [Cslib.Probability.PMF.dist_eq] at hp
  have hsum_eq : ∑ a : ι, (p.toPMF a).toReal * Real.log ((p.toPMF a).toReal / (q.toPMF a).toReal) =
      relativeEntropy p q := by
    rw [relativeEntropy_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [ProbabilitySimplex.toReal_toPMF_apply]
  have hl1_eq : ∑ a : ι, |(p.toPMF a).toReal - (q.toPMF a).toReal| =
      ∑ x : ι, |p.val x - q.val x| := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [ProbabilitySimplex.toReal_toPMF_apply]
  rw [hsum_eq, hl1_eq] at hp
  linarith

/-- Appendix A.3, Eq. (51): Hessian of the population negative-log-likelihood loss
`∂_i ∂_j ℒ(θ) = -∑_x p(x) ∂_i ∂_j log p_θ(x)`. -/
theorem coordDeriv₂_nllLoss (p : ProbabilitySimplex ι)
    {q : EuclideanSpace ℝ P → ι → ℝ} {θ : EuclideanSpace ℝ P}
    (hq_pos : ∀ x, 0 < q θ x)
    (hq_C2 : ∀ x, ContDiffAt ℝ 2 (fun φ ↦ q φ x) θ) (i j : P) :
    coordDeriv₂ (nllLoss p q) i j θ =
      -∑ x : ι, p.val x * coordDeriv₂ (fun φ ↦ Real.log (q φ x)) i j θ := by
  have hlog_C2 : ∀ x : ι, ContDiffAt ℝ 2 (fun φ ↦ Real.log (q φ x)) θ := fun x ↦
    (hq_C2 x).log (hq_pos x).ne'
  have hev_log_C2 : ∀ᶠ φ in 𝓝 θ, ∀ x : ι, ContDiffAt ℝ 2 (fun y ↦ Real.log (q y x)) φ :=
    eventually_all.mpr fun x ↦ (hlog_C2 x).eventually (by simp)
  have hev_dj : coordDeriv (nllLoss p q) j =ᶠ[𝓝 θ]
      fun φ ↦ -(∑ x : ι, p.val x * coordDeriv (fun y ↦ Real.log (q y x)) j φ) := by
    filter_upwards [hev_log_C2] with φ hφ
    have hfn : nllLoss p q = fun y ↦ -(∑ x : ι, p.val x * Real.log (q y x)) := by
      ext y; exact nllLoss_eq p q y
    have hdiff_t' : ∀ x ∈ (Finset.univ : Finset ι),
        DifferentiableAt ℝ (fun y ↦ p.val x * Real.log (q y x)) φ := fun x _ ↦
      (differentiableAt_const (p.val x)).fun_mul ((hφ x).differentiableAt (by norm_num))
    have hdiff_s : DifferentiableAt ℝ (fun y ↦ ∑ x : ι, p.val x * Real.log (q y x)) φ :=
      DifferentiableAt.fun_sum hdiff_t'
    rw [hfn, coordDeriv_eq_fderiv, hdiff_s.hasFDerivAt.fun_neg.fderiv, neg_apply,
      ← coordDeriv_eq_fderiv]
    congr 1
    rw [coordDeriv_sum Finset.univ j hdiff_t']
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsc := coordDeriv_const_smul (p.val x) j ((hφ x).differentiableAt (by norm_num))
    simpa only [smul_eq_mul] using hsc
  rw [coordDeriv₂_eq_coordDeriv, coordDeriv_eq_fderiv, hev_dj.fderiv_eq, ← coordDeriv_eq_fderiv]
  have hdiff_t : ∀ x : ι,
      DifferentiableAt ℝ (fun φ ↦ p.val x * coordDeriv (fun y ↦ Real.log (q y x)) j φ) θ :=
    fun x ↦ (differentiableAt_const (p.val x)).mul (differentiableAt_coordDeriv (hlog_C2 x) j)
  have hdiff_sum : DifferentiableAt ℝ
      (fun φ ↦ ∑ x : ι, p.val x * coordDeriv (fun y ↦ Real.log (q y x)) j φ) θ :=
    DifferentiableAt.fun_sum fun x _ ↦ hdiff_t x
  rw [coordDeriv_eq_fderiv, hdiff_sum.hasFDerivAt.fun_neg.fderiv, neg_apply,
    ← coordDeriv_eq_fderiv, coordDeriv_sum Finset.univ i (fun x _ ↦ hdiff_t x)]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsc := coordDeriv_const_smul (p.val x) i (differentiableAt_coordDeriv (hlog_C2 x) j)
  simpa only [smul_eq_mul, coordDeriv₂_eq_coordDeriv] using hsc

/-- Appendix A.3, Eqs. (52)–(54): Hölder `ℓ₁–ℓ∞` bound between the population NLL Hessian and
the classical Fisher Information Matrix. -/
theorem abs_hessian_nllLoss_sub_fisherInfo_le_l1_mul_sup [Nonempty ι]
    (p : ProbabilitySimplex ι)
    {q : EuclideanSpace ℝ P → ProbabilitySimplex ι} {θ : EuclideanSpace ℝ P}
    (hq_pos : ∀ x, 0 < (q θ).val x)
    (hq_C2 : ∀ x, ContDiffAt ℝ 2 (fun φ ↦ (q φ).val x) θ) (i j : P) :
    |coordDeriv₂ (nllLoss p (fun φ ↦ (q φ).val)) i j θ -
        fisherInfoMatrix (fun φ ↦ (q φ).val) θ i j| ≤
      (∑ x : ι, |p.val x - (q θ).val x|) *
        (Finset.univ.sup' Finset.univ_nonempty
          fun x ↦ |coordDeriv₂ (fun φ ↦ Real.log ((q φ).val x)) i j θ|) := by
  let f : ι → ℝ := fun x ↦ -coordDeriv₂ (fun φ ↦ Real.log ((q φ).val x)) i j θ
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun x ↦ |coordDeriv₂ (fun φ ↦ Real.log ((q φ).val x)) i j θ|
  rw [coordDeriv₂_nllLoss p hq_pos hq_C2 i j,
    fisherInfoMatrix_eq_neg_expected_hessian_log hq_pos
      (Eventually.of_forall fun φ ↦ (q φ).sum_eq_one) hq_C2 i j]
  have hdiff : (-∑ x : ι, p.val x * coordDeriv₂ (fun φ ↦ Real.log ((q φ).val x)) i j θ) -
      (-∑ x : ι, (q θ).val x * coordDeriv₂ (fun φ ↦ Real.log ((q φ).val x)) i j θ) =
      ∑ x : ι, (p.val x - (q θ).val x) * f x := by
    rw [sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [f]
    ring
  rw [hdiff]
  calc
    |∑ x : ι, (p.val x - (q θ).val x) * f x|
        ≤ ∑ x : ι, |(p.val x - (q θ).val x) * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : ι, |p.val x - (q θ).val x| * |f x| := by
          refine Finset.sum_congr rfl fun x _ ↦ abs_mul _ _
    _ ≤ ∑ x : ι, |p.val x - (q θ).val x| * M := by
          refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hfx : |f x| = |coordDeriv₂ (fun φ ↦ Real.log ((q φ).val x)) i j θ| := abs_neg _
          rw [hfx]
          exact Finset.le_sup' (fun y : ι ↦ |coordDeriv₂ (fun φ ↦ Real.log ((q φ).val y)) i j θ|)
            (Finset.mem_univ x)
    _ = (∑ x : ι, |p.val x - (q θ).val x|) * M := (Finset.sum_mul _ _ _).symm

/-- Appendix A.3, Eq. (55): Combined Hölder–Pinsker curvature bound controlling the discrepancy
between the population negative-log-likelihood Hessian and the Fisher Information Matrix by
the loss deficit `ℒ(θ) - S(p) ≥ 0`:
`|∂_i ∂_j ℒ(θ) - I_{ij}(θ)| ≤ (max_x |∂_i ∂_j log p_θ(x)|) √(2 (ℒ(θ) - S(p)))`. -/
theorem abs_hessian_nllLoss_sub_fisherInfo_le_sqrt_loss_deficit [Nonempty ι]
    (p : ProbabilitySimplex ι) (hp_pos : ∀ x, 0 < p.val x)
    {q : EuclideanSpace ℝ P → ProbabilitySimplex ι} {θ : EuclideanSpace ℝ P}
    (hq_pos : ∀ x, 0 < (q θ).val x)
    (hq_C2 : ∀ x, ContDiffAt ℝ 2 (fun φ ↦ (q φ).val x) θ) (i j : P) :
    |coordDeriv₂ (nllLoss p (fun φ ↦ (q φ).val)) i j θ -
        fisherInfoMatrix (fun φ ↦ (q φ).val) θ i j| ≤
      (Finset.univ.sup' Finset.univ_nonempty
        fun x ↦ |coordDeriv₂ (fun φ ↦ Real.log ((q φ).val x)) i j θ|) *
        Real.sqrt (2 * (nllLoss p (fun φ ↦ (q φ).val) θ - shannonEntropy p)) := by
  have hholder := abs_hessian_nllLoss_sub_fisherInfo_le_l1_mul_sup p hq_pos hq_C2 i j
  have hpinsker := l1_sq_le_two_mul_relativeEntropy p (q θ) hq_pos
  rw [relativeEntropy_eq_nllLoss_sub_shannonEntropy p q θ hp_pos hq_pos] at hpinsker
  have hl1_nonneg : 0 ≤ ∑ x : ι, |p.val x - (q θ).val x| :=
    Finset.sum_nonneg fun x _ ↦ abs_nonneg _
  have hl1_le : ∑ x : ι, |p.val x - (q θ).val x| ≤
      Real.sqrt (2 * (nllLoss p (fun φ ↦ (q φ).val) θ - shannonEntropy p)) := by
    rw [← Real.sqrt_sq hl1_nonneg]
    exact Real.sqrt_le_sqrt (by linarith)
  have hM_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun x ↦ |coordDeriv₂ (fun φ ↦ Real.log ((q φ).val x)) i j θ|) := by
    obtain ⟨x₀⟩ := ‹Nonempty ι›
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun x : ι ↦ |coordDeriv₂ (fun φ ↦ Real.log ((q φ).val x)) i j θ|)
        (Finset.mem_univ x₀))
  calc
    |coordDeriv₂ (nllLoss p (fun φ ↦ (q φ).val)) i j θ -
        fisherInfoMatrix (fun φ ↦ (q φ).val) θ i j|
        ≤ (∑ x : ι, |p.val x - (q θ).val x|) *
            (Finset.univ.sup' Finset.univ_nonempty
              fun x ↦ |coordDeriv₂ (fun φ ↦ Real.log ((q φ).val x)) i j θ|) := hholder
    _ = (Finset.univ.sup' Finset.univ_nonempty
          fun x ↦ |coordDeriv₂ (fun φ ↦ Real.log ((q φ).val x)) i j θ|) *
          (∑ x : ι, |p.val x - (q θ).val x|) := mul_comm _ _
    _ ≤ (Finset.univ.sup' Finset.univ_nonempty
          fun x ↦ |coordDeriv₂ (fun φ ↦ Real.log ((q φ).val x)) i j θ|) *
          Real.sqrt (2 * (nllLoss p (fun φ ↦ (q φ).val) θ - shannonEntropy p)) :=
          mul_le_mul_of_nonneg_left hl1_le hM_nonneg

end ClassicalCurvature

/-! ### Concrete Non-Vacuity Witness for Classical Information Geometry (Appendix A.3) -/

section ClassicalWitness

/-- Smooth, strictly positive 2-outcome logistic family on `ProbabilitySimplex Bool`:
`p_θ(true) = (1 + exp(-θ₀))⁻¹`, `p_θ(false) = (1 + exp(θ₀))⁻¹`. -/
noncomputable def logisticSimplex (θ : EuclideanSpace ℝ (Fin 1)) : ProbabilitySimplex Bool where
  val b := if b then (1 + Real.exp (-θ.ofLp 0))⁻¹ else (1 + Real.exp (θ.ofLp 0))⁻¹
  nonneg b := by
    cases b <;> dsimp only <;> positivity
  sum_eq_one := by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    have h1 : 0 < 1 + Real.exp (-(θ.ofLp 0)) := by positivity
    have h2 : 0 < 1 + Real.exp (θ.ofLp 0) := by positivity
    have hprod : Real.exp (-(θ.ofLp 0)) * Real.exp (θ.ofLp 0) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [h1.ne', h2.ne']
    linarith

/-- Non-vacuity witness for Appendix A.3 and Section 2.1: the logistic family is strictly
positive, `C²` everywhere, and has strictly positive Fisher information `I_{00}(0) = 1/4 > 0`. -/
theorem logisticSimplex_witness :
    (∀ θ b, 0 < (logisticSimplex θ).val b) ∧
    (∀ θ b, ContDiffAt ℝ 2 (fun φ ↦ (logisticSimplex φ).val b) θ) ∧
    fisherInfoMatrix (fun φ ↦ (logisticSimplex φ).val) 0 0 0 = 1 / 4 := by
  have hpos : ∀ θ b, 0 < (logisticSimplex θ).val b := fun θ b ↦ by
    cases b <;> dsimp only [logisticSimplex] <;> positivity
  have hC2 : ∀ θ b, ContDiffAt ℝ 2 (fun φ ↦ (logisticSimplex φ).val b) θ := fun θ b ↦ by
    have hproj : ContDiffAt ℝ 2 (fun φ : EuclideanSpace ℝ (Fin 1) ↦ φ.ofLp 0) θ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt
    cases b
    · dsimp only [logisticSimplex, Bool.false_eq_true, ↓reduceIte]
      have hden : ContDiffAt ℝ 2 (fun φ : EuclideanSpace ℝ (Fin 1) ↦ 1 + Real.exp (φ.ofLp 0)) θ :=
        contDiffAt_const.add (Real.contDiff_exp.contDiffAt.comp θ hproj)
      exact hden.inv (by positivity)
    · dsimp only [logisticSimplex, ↓reduceIte]
      have hden : ContDiffAt ℝ 2 (fun φ : EuclideanSpace ℝ (Fin 1) ↦
          1 + Real.exp (-φ.ofLp 0)) θ :=
        contDiffAt_const.add (Real.contDiff_exp.contDiffAt.comp θ hproj.neg)
      exact hden.inv (by positivity)
  refine ⟨hpos, hC2, ?_⟩
  rw [fisherInfoMatrix_apply, Fintype.sum_bool]
  have hlin : HasDerivAt (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    simpa only [id_eq, one_smul] using h
  have hd_true : coordDeriv (fun φ ↦ (logisticSimplex φ).val true) 0 0 = 1 / 4 := by
    have hcurve : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹) (1 / 4) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-1) 0 := by
        have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
          have h := (Real.hasDerivAt_exp (-0 : ℝ)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
          have hval : Real.exp (-0 : ℝ) * -1 = -1 := by
            rw [neg_zero, Real.exp_zero, one_mul]
          simpa only [Function.comp_def, hval] using h
        simpa only [zero_add] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add he
      have h2 := h1.inv (by norm_num : (1 + Real.exp (-0 : ℝ)) ≠ 0)
      convert h2 using 1
      norm_num
    have hF0 : HasFDerivAt (fun φ ↦ (logisticSimplex φ).val true)
        (fderiv ℝ (fun φ ↦ (logisticSimplex φ).val true) 0)
        ((0 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      rw [zero_smul]
      exact ((hC2 0 true).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := hF0.comp_hasDerivAt 0 hlin
    have hfn : ((fun φ ↦ (logisticSimplex φ).val true) ∘
        fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
        fun t ↦ (1 + Real.exp (-t))⁻¹ := by
      ext t; simp [logisticSimplex]
    rw [hfn] at hcomp
    rw [coordDeriv_eq_fderiv]
    exact hcomp.unique hcurve
  have hd_false : coordDeriv (fun φ ↦ (logisticSimplex φ).val false) 0 0 = -1 / 4 := by
    have hcurve : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp t)⁻¹) (-1 / 4) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) 1 0 := by
        have hadd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (Real.hasDerivAt_exp (0 : ℝ))
        convert hadd using 1
        simp
      have h2 := h1.inv (by norm_num : (1 + Real.exp (0 : ℝ)) ≠ 0)
      convert h2 using 1
      norm_num
    have hF0 : HasFDerivAt (fun φ ↦ (logisticSimplex φ).val false)
        (fderiv ℝ (fun φ ↦ (logisticSimplex φ).val false) 0)
        ((0 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      rw [zero_smul]
      exact ((hC2 0 false).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := hF0.comp_hasDerivAt 0 hlin
    have hfn : ((fun φ ↦ (logisticSimplex φ).val false) ∘
        fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
        fun t ↦ (1 + Real.exp t)⁻¹ := by
      ext t; simp [logisticSimplex]
    rw [hfn] at hcomp
    rw [coordDeriv_eq_fderiv]
    exact hcomp.unique hcurve
  rw [coordDeriv_log_eq_div (hpos 0 true) ((hC2 0 true).differentiableAt (by norm_num)) 0,
    coordDeriv_log_eq_div (hpos 0 false) ((hC2 0 false).differentiableAt (by norm_num)) 0,
    hd_true, hd_false]
  simp only [logisticSimplex, ↓reduceIte, Bool.false_eq_true, PiLp.zero_apply, neg_zero,
    Real.exp_zero]
  norm_num

end ClassicalWitness

end Papers.arxiv_1909_02108

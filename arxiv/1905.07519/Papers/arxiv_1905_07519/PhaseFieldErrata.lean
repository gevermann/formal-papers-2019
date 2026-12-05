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
public import Papers.arxiv_1905_07519.CrackDriving
public import Papers.arxiv_1905_07519.EulerLagrange
public import Papers.arxiv_1905_07519.StrongFormPDE
public import Papers.arxiv_1905_07519.Variational

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Section 2 Phase-Field Errata Counterexamples and Simultaneous Smooth-Ball Witness

Concrete smooth-ball counterexamples for three errata in Section 2.3–2.5 of `arXiv:1905.07519`
(`sec2.tex`) together with a simultaneous nontrivial smooth-ball solution witness:

1. **Benchmark parameters and smooth unit disk (`Metric.ball 0 1 ⊂ ℝ²`)**:
   `benchLam`, `benchMu`, `benchChi`, `benchXi`, `benchKappa`, `benchAlpha`, `benchL`, `benchGc`,
   `benchM`, `unitBall2D`, and its smooth global defining function `ballDefiningFn`.
2. **Section 2.3–2.5 errata counterexamples (`sec2.tex:398, 433, 535–538`)**:
   - `erratum_unconstrained_phase_test_fails`: Formulation 2.3 (`\label{form_3}`, line 398)
     quantifies `∀ δd ∈ W ∩ L^∞`; disproved on `unitBall2D` at the constrained minimizer
     `u = 0, d = d_old = 1/2`.
   - `erratum_rice_omits_aniso_contradiction`: Formulation 2.4 (`\label{form_4}`, line 433) omits
     `+ Ψ^{aniso}` from the Rice complementarity equation (`riceComplementarityIsoOnly`);
     disproved under pure isotropic compression (`Ψ^{iso,+} = 0`) with nonzero fiber energy
     `Ψ^{aniso} > 0`.
   - `erratum_negDeltaW_nonpos_fails`: Eq. (`\label{29_H1}`, lines 535–538) writes `-δ_d w ≤ 0`
     instead of `-δ_d w ≥ 0`; disproved at `u = 0, d = 1/2, H = 1 / (2 (1 - κ))`.
3. **Simultaneous strong/weak witness (`exists_smoothBall_strongForm_witness`)**:
   Constructs a nontrivial `(u, d)` on `unitBall2D` with `0 < D̃` and `0 < d < 1` simultaneously
   solving `eulerLagrangeMech = 0`, `phaseFieldResidualPos = 0`, `strongPhaseResidual = 0`,
   `strongPhaseHistoryResidual = 0`, and `conormalPhaseFlux = 0`.

## Main declarations

- `Papers.arxiv_1905_07519.unitBall2D`,
  `Papers.arxiv_1905_07519.isSmoothBoundedDomain_unitBall2D`,
  `Papers.arxiv_1905_07519.ballDefiningFn`.
- `Papers.arxiv_1905_07519.riceComplementarityIsoOnly`,
  `Papers.arxiv_1905_07519.erratum_unconstrained_phase_test_fails`,
  `Papers.arxiv_1905_07519.erratum_rice_omits_aniso_contradiction`,
  `Papers.arxiv_1905_07519.erratum_negDeltaW_nonpos_fails`,
  `Papers.arxiv_1905_07519.exists_smoothBall_strongForm_witness`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_1905_07519

/-! ### 1. Benchmark Constitutive Parameters and Smooth Unit Disk -/

section BenchmarkDomain

/-- Transversely isotropic benchmark Lamé parameter `λ = 121.15`. -/
def benchLam : ℝ := 121.15

/-- Transversely isotropic benchmark Lamé parameter `μ = 80.77`. -/
def benchMu : ℝ := 80.77

/-- Benchmark quadratic fiber penalty parameter `χ = 50`. -/
def benchChi : ℝ := 50

/-- Benchmark quartic fiber shear parameter `Ξ = 0`. -/
def benchXi : ℝ := 0

/-- Benchmark residual stiffness parameter `κ = 10⁻¹⁰`. -/
def benchKappa : ℝ := 1 / (10 : ℝ) ^ 10

/-- Benchmark anisotropic crack-topology penalty parameter `α = 50`. -/
def benchAlpha : ℝ := 50

/-- Benchmark phase-field regularization length scale `l = 1/20`. -/
def benchL : ℝ := 1 / 20

/-- Benchmark Griffith critical energy release rate `G_c = 27 / 10000`. -/
def benchGc : ℝ := 27 / 10000

/-- Benchmark horizontal structural tensor `M = e₁ ⊗ e₁` in `ℝ²`. -/
def benchM : Matrix (Fin 2) (Fin 2) ℝ := structuralTensor ![1, 0]

theorem benchLam_def : benchLam = 121.15 := by rfl
theorem benchMu_def : benchMu = 80.77 := by rfl
theorem benchChi_def : benchChi = 50 := by rfl
theorem benchXi_def : benchXi = 0 := by rfl
theorem benchKappa_def : benchKappa = 1 / (10 : ℝ) ^ 10 := by rfl
theorem benchAlpha_def : benchAlpha = 50 := by rfl
theorem benchL_def : benchL = 1 / 20 := by rfl
theorem benchGc_def : benchGc = 27 / 10000 := by rfl
theorem benchM_def : benchM = structuralTensor ![1, 0] := by rfl

theorem isSymm_benchM : benchM.IsSymm := by
  rw [benchM_def]
  exact (isHermitian_structuralTensor _).isSymm

/-- The incomplete Rice complementarity LHS printed in Formulation 2.4 (`sec2.tex:433`,
`\label{form_4}`), which omits the anisotropic tensile/fiber contribution `+ Ψ^{aniso}`:
`-(2 (1 - κ) d_+ Ψ^{iso,+} + G_c δ_d γ_l) ḋ`. -/
def riceComplementarityIsoOnly {dim : ℕ} (lam mu kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (dDot : ℝ)
    (x : EuclideanSpace ℝ (Fin dim)) : ℝ :=
  -(2 * (1 - kappa) * macaulayPos (dFun x) *
      psiIsoPos lam mu (isHermitian_symGrad u x) +
      Gc * deltaGammaL l alpha M dFun x) * dDot

theorem riceComplementarityIsoOnly_def {dim : ℕ} (lam mu kappa alpha l Gc : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    (u : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (dFun : EuclideanSpace ℝ (Fin dim) → ℝ) (dDot : ℝ)
    (x : EuclideanSpace ℝ (Fin dim)) :
    riceComplementarityIsoOnly lam mu kappa alpha l Gc M u dFun dDot x =
      -(2 * (1 - kappa) * macaulayPos (dFun x) *
          psiIsoPos lam mu (isHermitian_symGrad u x) +
          Gc * deltaGammaL l alpha M dFun x) * dDot := by rfl

/-- The open unit disk `Metric.ball 0 1 ⊂ EuclideanSpace ℝ (Fin 2)` as a smooth bounded domain. -/
def unitBall2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

theorem unitBall2D_coe :
    (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 := by rfl

theorem isSmoothBoundedDomain_unitBall2D :
    TauCeti.PDE.IsSmoothBoundedDomain (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  TauCeti.PDE.isSmoothBoundedDomain_ball 0 zero_lt_one

/-- Smooth global defining function `ρ(x) = (1 - ‖x‖²) / 2` for `unitBall2D` (outward unit normal
`n = -∇ρ = x` on `frontier unitBall2D`). -/
def ballDefiningFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - ‖x‖ ^ 2) / 2

theorem ballDefiningFn_def (x : EuclideanSpace ℝ (Fin 2)) :
    ballDefiningFn x = (1 - ‖x‖ ^ 2) / 2 := by rfl

theorem contDiff_ballDefiningFn : ContDiff ℝ ∞ ballDefiningFn := by
  have hfn : ballDefiningFn = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 - ⟪x, x⟫_ℝ) / 2 := by
    ext x; rw [ballDefiningFn_def, real_inner_self_eq_norm_sq]
  rw [hfn]
  exact (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)).div_const 2

theorem ballDefiningFn_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) : 0 < ballDefiningFn x := by
  have hlt : ‖x‖ < 1 := by simpa [unitBall2D_coe, Metric.mem_ball, dist_zero_right] using hx
  have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  rw [ballDefiningFn_def]
  linarith

private lemma norm_eq_one_of_mem_frontier_unitBall2D {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) : ‖x‖ = 1 := by
  have hcl : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.closure_ball_subset_closedBall hx.1
  have hno : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simpa [unitBall2D_coe, Metric.isOpen_ball.interior_eq] using hx.2
  have hle : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hcl
  have hge : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hno
  exact le_antisymm hle hge

theorem ballDefiningFn_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) : ballDefiningFn x = 0 := by
  rw [ballDefiningFn_def, norm_eq_one_of_mem_frontier_unitBall2D hx]
  ring

theorem gradient_ballDefiningFn (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ballDefiningFn x = -x := by
  have hfn : ballDefiningFn =
      (1 / 2 : ℝ) • ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) - fun y ↦ ⟪y, y⟫_ℝ) := by
    ext y
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ballDefiningFn_def,
      real_inner_self_eq_norm_sq]
    ring
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y, y⟫_ℝ)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
    have hd0 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    refine hd0.congr_fderiv ?_
    ext y
    simp [smul_eq_mul, real_inner_comm]
    ring
  have hfd : HasFDerivAt ballDefiningFn
      (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x)) x := by
    rw [hfn]
    refine (((hasFDerivAt_const (1 : ℝ) x).sub hd).const_smul (1 / 2 : ℝ)).congr_fderiv ?_
    ext y
    simp
  rw [gradient, hfd.fderiv, map_neg, LinearIsometryEquiv.symm_apply_apply]

theorem norm_gradient_ballDefiningFn_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) :
    ‖gradient ballDefiningFn x‖ = 1 := by
  rw [gradient_ballDefiningFn, norm_neg, norm_eq_one_of_mem_frontier_unitBall2D hx]

end BenchmarkDomain

/-! ### 2. Private Evaluation Helpers for Constant and Linear Fields on `ℝ²` -/

section Helpers

private lemma continuous_symGrad_pi2
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : ContDiff ℝ 1 u) :
    Continuous (symGrad u) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hdm : ∀ a b : Fin 2, Continuous (fun x ↦ Matrix.deformationMatrix u x a b) := fun a b ↦ by
    have heq : (fun x ↦ Matrix.deformationMatrix u x a b) = fun x ↦
        (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (fderiv ℝ u x (EuclideanSpace.single b (1 : ℝ))) := by
      ext x
      have hm := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp a)
        (Matrix.deformationMatrix_mulVec u x (EuclideanSpace.single b (1 : ℝ)))
      simpa [Matrix.toLpLin_apply, mulVec, dotProduct, PiLp.ofLp_single] using hm
    rw [heq]
    exact (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  simp_rw [symGrad_def, Matrix.infinitesimalStrain_apply]
  exact continuous_const.mul ((hdm i j).add (hdm j i))

private lemma gradient_const_eucl (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) x = 0 := by
  rw [gradient, (hasFDerivAt_const c x).fderiv, map_zero]

private lemma divAnisoGrad_const (alpha : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    divAnisoGrad alpha M (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) x = 0 := by
  have heq : (fun y ↦ ((1 : Matrix (Fin 2) (Fin 2) ℝ) + alpha • M).toEuclideanLin
      (gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) y)) = fun _ ↦ 0 :=
    funext fun y ↦ by rw [gradient_const_eucl c y, map_zero]
  rw [divAnisoGrad_def, heq, TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const 0)]
  simp only [PiLp.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(hasFDerivAt_const (0 : ℝ) x).fderiv]
  rfl

private lemma symGrad_zero (x : EuclideanSpace ℝ (Fin 2)) :
    symGrad (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) x = 0 := by
  ext i j
  rw [symGrad_def, Matrix.infinitesimalStrain_apply]
  have hdm : ∀ a b : Fin 2, Matrix.deformationMatrix
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) x a b = 0 :=
    fun a b ↦ by
      have hm := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp a)
        (Matrix.deformationMatrix_mulVec
          (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) x
          (EuclideanSpace.single b (1 : ℝ)))
      rw [(hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) x).fderiv] at hm
      simpa [Matrix.toLpLin_apply, mulVec, dotProduct, PiLp.ofLp_single] using hm
  rw [hdm j i, hdm i j]
  norm_num

private lemma psiIsoPos_zero (lam mu : ℝ) :
    psiIsoPos lam mu (isHermitian_zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian) = 0 := by
  have hm0 : macaulayPos (0 : ℝ) = 0 := by simp [macaulayPos_eq_max]
  rw [psiIsoPos_def, inv1Pos_def, inv1_def, Matrix.trace_zero, hm0]
  have hsp : strainPos (isHermitian_zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian) = 0 := by
    rw [strainPos_def, Matrix.IsHermitian.posSemidefPart_zero]
  rw [inv2Pos_def, hsp, inv2_def, Matrix.zero_mul, Matrix.trace_zero]
  ring

private lemma psiIsoNeg_zero (lam mu : ℝ) :
    psiIsoNeg lam mu (isHermitian_zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian) = 0 := by
  have h := psiIsoPos_add_psiIsoNeg lam mu
    (isHermitian_zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian)
  rw [psiIsoPos_zero, psiIso_zero] at h
  linarith

private lemma psiIsoPos_symGrad_zero (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    psiIsoPos lam mu (isHermitian_symGrad
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) x) = 0 := by
  have h0 := symGrad_zero x
  have hc : (isHermitian_symGrad
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        (0 : EuclideanSpace ℝ (Fin 2))) x).posSemidefPart = 0 := by
    have hz := Matrix.IsHermitian.posSemidefPart_zero (𝕜 := ℝ) (n := Fin 2)
    rw [Matrix.IsHermitian.posSemidefPart_eq_cfc] at hz ⊢
    simpa only [h0] using hz
  rw [psiIsoPos_def, inv1Pos_def, inv1_def, inv2Pos_def, strainPos_def, hc, h0, Matrix.trace_zero,
    show macaulayPos (0 : ℝ) = 0 by simp [macaulayPos_eq_max],
    inv2_def, Matrix.zero_mul, Matrix.trace_zero]
  ring

private lemma psiIsoNeg_symGrad_zero (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    psiIsoNeg lam mu (isHermitian_symGrad
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) x) = 0 := by
  have h := psiIsoPos_add_psiIsoNeg lam mu (isHermitian_symGrad
    (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) x)
  have hz : psiIso lam mu (symGrad
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) x) = 0 := by
    rw [symGrad_zero, psiIso_zero]
  rw [psiIsoPos_symGrad_zero, hz] at h
  linarith

private lemma wBulk_symGrad_zero (lam mu chi xi kappa dv : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    wBulk lam mu chi xi kappa dv (isHermitian_symGrad
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) x) M = 0 := by
  rw [wBulk_def, psiIsoPos_symGrad_zero, psiIsoNeg_symGrad_zero, symGrad_zero, psiAniso_zero]
  ring

private lemma symGrad_neg_id (x : EuclideanSpace ℝ (Fin 2)) :
    symGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) x = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hu : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) =
      fun y ↦ ((-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y + 0) := by
    ext y i; simp
  have hdm : Matrix.deformationMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) x =
      -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hu]; exact Matrix.deformationMatrix_affine _ 0 x
  rw [symGrad_def, hdm]
  ext i j
  rw [Matrix.infinitesimalStrain_apply]
  simp only [Matrix.neg_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma psiIsoPos_neg_id (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    psiIsoPos lam mu (isHermitian_symGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) x) = 0 := by
  have hsym := symGrad_neg_id x
  have htr : (symGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) x).trace = -2 := by
    rw [hsym]; norm_num [Matrix.trace]
  have hinv1p : inv1Pos (symGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) x) = 0 := by
    rw [inv1Pos_def, inv1_def, htr, macaulayPos_eq_max]; norm_num
  have hdiag : symGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) x = Matrix.diagonal ![-1, -1] := by
    rw [hsym]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hH : (Matrix.diagonal ![-1, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
    rw [isHermitian_iff_isSymm]; exact Matrix.isSymm_diagonal _
  have heq : (isHermitian_symGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) x).posSemidefPart =
      hH.posSemidefPart := by
    simp only [Matrix.IsHermitian.posSemidefPart_eq_cfc, hdiag]
  have hsp : strainPos (isHermitian_symGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) x) = 0 := by
    rw [strainPos_def, heq, hH.posSemidefPart_diagonal ![-1, -1]]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [psiIsoPos_def, hinv1p, inv2Pos_def, hsp, inv2_def, Matrix.zero_mul, Matrix.trace_zero]
  ring

private lemma psiAniso_neg_id_benchM (x : EuclideanSpace ℝ (Fin 2)) :
    psiAniso benchChi benchXi
      (symGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) x) benchM = 25 := by
  rw [psiAniso_def, symGrad_neg_id x, inv4_def, inv5_def, benchM_def, structuralTensor_def,
    benchChi_def, benchXi_def]
  norm_num [Matrix.trace, Matrix.mul_apply, Matrix.one_apply]

private lemma symGrad_e11 (x : EuclideanSpace ℝ (Fin 2)) :
    symGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y) x =
      Matrix.diagonal ![1, 0] := by
  let E0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hu : (fun y : EuclideanSpace ℝ (Fin 2) ↦ E0.toEuclideanLin y) =
      fun y ↦ E0.toEuclideanLin y + 0 := funext fun y ↦ (add_zero _).symm
  have hdm : Matrix.deformationMatrix
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ E0.toEuclideanLin y) x = E0 := by
    rw [hu]; exact Matrix.deformationMatrix_affine E0 0 x
  rw [symGrad_def, hdm]
  ext i j
  rw [Matrix.infinitesimalStrain_apply]
  fin_cases i <;> fin_cases j <;> norm_num [E0]

private lemma strainPos_e11 (x : EuclideanSpace ℝ (Fin 2)) :
    strainPos (isHermitian_symGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y) x) =
      Matrix.diagonal ![1, 0] := by
  have hdiag := symGrad_e11 x
  have hH : (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
    rw [isHermitian_iff_isSymm]; exact Matrix.isSymm_diagonal _
  have heq : (isHermitian_symGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y) x).posSemidefPart =
      hH.posSemidefPart := by
    simp only [Matrix.IsHermitian.posSemidefPart_eq_cfc, hdiag]
  rw [strainPos_def, heq, hH.posSemidefPart_diagonal ![1, 0]]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

private lemma symGrad_e11_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    symGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y) x =
    symGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y) 0 := by
  rw [symGrad_e11 x, symGrad_e11 0]

private lemma crackDrivingForce_e11_const (x : EuclideanSpace ℝ (Fin 2)) :
    crackDrivingForce benchLam benchMu benchChi benchXi benchL benchGc benchM
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y) x =
      benchL * ((benchLam / 2 + benchMu) + benchChi / 2) / benchGc := by
  rw [crackDrivingForce_def, psiIsoPos_def, inv1Pos_def, inv1_def, inv2Pos_def,
    strainPos_e11 x, symGrad_e11 x, inv2_def, psiAniso_def, inv4_def, inv5_def,
    benchM_def, structuralTensor_def, benchXi_def]
  norm_num [Matrix.trace, Matrix.mul_apply, macaulayPos_eq_max]
  ring

end Helpers

/-! ### 3. Section 2.3–2.5 Errata Counterexamples and Simultaneous Smooth-Ball Witness -/

section ErrataAndWitness

private lemma integrable_gammaTotal_w1p_unitBall2D
    (hBall : Fact (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) < ⊤))
    (vd : TauCeti.W1p volume unitBall2D 2) :
    IntegrableOn (fun x ↦ gammaTotal benchAlpha benchL (TauCeti.W1p.value vd x)
      (TauCeti.W1p.gradient vd x).ofLp benchM) (unitBall2D : Set _) volume := by
  have h1 : MemLp (fun x ↦ 1 - TauCeti.W1p.value vd x) 2
      (volume.restrict (unitBall2D : Set _)) :=
    (memLp_const (1 : ℝ)).sub (Lp.memLp (TauCeti.W1p.value vd))
  have hi1 : Integrable (fun x ↦ (1 / (2 * benchL)) * (1 - TauCeti.W1p.value vd x) ^ 2)
      (volume.restrict (unitBall2D : Set _)) := by
    refine (h1.integrable_mul h1).const_mul (1 / (2 * benchL)) |>.congr ?_
    filter_upwards with x; simp only [Pi.mul_apply]; ring
  have hg2 := (Lp.memLp (TauCeti.W1p.gradient vd)).norm.integrable_sq
  have hi2 : Integrable (fun x ↦ (benchL / 2) * dotProduct (TauCeti.W1p.gradient vd x).ofLp
      (TauCeti.W1p.gradient vd x).ofLp) (volume.restrict (unitBall2D : Set _)) := by
    refine (hg2.const_mul (benchL / 2)).congr ?_
    filter_upwards with x
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  let LM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    benchM.toEuclideanLin.toContinuousLinearMap
  have hi3 : Integrable (fun x ↦ benchAlpha * (benchL / 2) * dotProduct
      (TauCeti.W1p.gradient vd x).ofLp (benchM.mulVec (TauCeti.W1p.gradient vd x).ofLp))
      (volume.restrict (unitBall2D : Set _)) := by
    refine (((Lp.memLp (TauCeti.W1p.gradient vd)).integrable_inner
      (LM.comp_memLp (TauCeti.W1p.gradient vd))).const_mul (benchAlpha * (benchL / 2))).congr ?_
    filter_upwards with x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [star_trivial, LM, Matrix.toLpLin_apply, dotProduct_comm]
  refine ((hi1.add hi2).add hi3).congr ?_
  filter_upwards with x
  simp only [Pi.add_apply]
  rw [gammaTotal_def, gammaIso_def, gammaAniso_def]

private lemma unitBall2D_const_half_isMin
    (hBall : Fact (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) < ⊤))
    (vd : TauCeti.W1p volume unitBall2D 2)
    (hvd : vd ∈ admissiblePhaseFieldSet (TauCeti.W1p.const (1 / 2))) :
    coupledEnergy benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc
      benchM unitBall2D 0 0 (fun _ ↦ 0) (TauCeti.W1p.const (1 / 2)) ≤
    coupledEnergy benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc
      benchM unitBall2D 0 0 (fun _ ↦ 0) vd := by
  let d : TauCeti.W1p volume unitBall2D 2 := TauCeti.W1p.const (1 / 2)
  have hd_val : TauCeti.W1p.value d =ᵐ[volume.restrict (unitBall2D : Set _)]
      fun _ ↦ (1 / 2 : ℝ) := by
    dsimp only [d]; rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
  have hd_grad : TauCeti.W1p.gradient d =ᵐ[volume.restrict (unitBall2D : Set _)] 0 := by
    dsimp only [d]; rw [TauCeti.W1p.gradient_const]
    exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 _
  obtain ⟨hvd0, hvdOld⟩ := (mem_admissiblePhaseFieldSet_iff d vd).mp hvd
  rw [coupledEnergy_def, coupledEnergy_def]
  simp_rw [wBulk_symGrad_zero, integral_zero, integral_zero_measure, zero_add, sub_zero]
  have hGc_pos : 0 ≤ benchGc := by rw [benchGc_def]; norm_num
  refine mul_le_mul_of_nonneg_left ?_ hGc_pos
  have hInt_d : IntegrableOn (fun x ↦ gammaTotal benchAlpha benchL (TauCeti.W1p.value d x)
      (TauCeti.W1p.gradient d x).ofLp benchM) (unitBall2D : Set _) volume := by
    have hcon : (fun x ↦ gammaTotal benchAlpha benchL (TauCeti.W1p.value d x)
        (TauCeti.W1p.gradient d x).ofLp benchM) =ᵐ[volume.restrict (unitBall2D : Set _)]
        fun _ ↦ gammaTotal benchAlpha benchL (1 / 2) 0 benchM := by
      filter_upwards [hd_val, hd_grad] with x hv hg
      rw [hv, hg]; rfl
    have hlt : volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := by
      rw [unitBall2D_coe]; exact measure_ball_lt_top
    exact (integrableOn_const hlt.ne).congr_fun_ae hcon.symm
  refine integral_mono_ae hInt_d (integrable_gammaTotal_w1p_unitBall2D hBall vd) ?_
  filter_upwards [hd_val, hd_grad, hvd0, hvdOld] with x hdv hdg hv0 hvold
  have hvle : TauCeti.W1p.value vd x ≤ 1 / 2 := hdv ▸ hvold
  rw [hdv, hdg, gammaTotal_def, gammaTotal_def, gammaIso_def, gammaIso_def, gammaAniso_def,
    gammaAniso_def]
  simp only [Pi.zero_apply, WithLp.ofLp_zero, dotProduct_zero, mulVec_zero, mul_zero, add_zero]
  have hsq1 : (1 - (1 / 2 : ℝ)) ^ 2 ≤ (1 - TauCeti.W1p.value vd x) ^ 2 := by nlinarith
  have hdot : 0 ≤ dotProduct (TauCeti.W1p.gradient vd x).ofLp
      (TauCeti.W1p.gradient vd x).ofLp :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hani : 0 ≤ dotProduct (TauCeti.W1p.gradient vd x).ofLp
      (benchM.mulVec (TauCeti.W1p.gradient vd x).ofLp) := by
    rw [benchM_def, dotProduct_structuralTensor_mulVec]
    exact sq_nonneg _
  have hc1 : (0 : ℝ) ≤ 1 / (2 * benchL) := by rw [benchL_def]; norm_num
  have hc2 : (0 : ℝ) ≤ benchL / 2 := by rw [benchL_def]; norm_num
  have hc3 : (0 : ℝ) ≤ benchAlpha * (benchL / 2) := by
    rw [benchAlpha_def, benchL_def]; norm_num
  nlinarith

private lemma unitBall2D_const_half_eulerLagrangePhase
    (hBall : Fact (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) < ⊤))
    (w : TauCeti.W1p volume unitBall2D 2) :
    eulerLagrangePhase benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc
      benchM unitBall2D (fun _ ↦ 0) (TauCeti.W1p.const (1 / 2)) w =
      benchGc * ((1 / benchL) * (-(1 / 2 : ℝ))) *
        ∫ x in (unitBall2D : Set _), TauCeti.W1p.value w x ∂volume := by
  have hd_val : TauCeti.W1p.value (TauCeti.W1p.const (1 / 2) : TauCeti.W1p volume unitBall2D 2) =ᵐ[
      volume.restrict (unitBall2D : Set _)] fun _ ↦ (1 / 2 : ℝ) := by
    rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
  have hd_grad : TauCeti.W1p.gradient
      (TauCeti.W1p.const (1 / 2) : TauCeti.W1p volume unitBall2D 2) =ᵐ[
      volume.restrict (unitBall2D : Set _)] 0 := by
    rw [TauCeti.W1p.gradient_const]
    exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 _
  rw [eulerLagrangePhase_def]
  have hz : ∀ x, macaulayPos (TauCeti.W1p.value
      (TauCeti.W1p.const (1 / 2) : TauCeti.W1p volume unitBall2D 2) x) *
      (psiIsoPos benchLam benchMu (isHermitian_symGrad (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) x) +
        psiAniso benchChi benchXi (symGrad (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) x) benchM) *
      TauCeti.W1p.value w x = 0 := fun x ↦ by
    rw [psiIsoPos_symGrad_zero, symGrad_zero, psiAniso_zero, add_zero, mul_zero, zero_mul]
  simp_rw [hz, integral_zero, mul_zero, zero_add]
  have hcongr : (∫ x in (unitBall2D : Set _),
      ((1 / benchL) * (TauCeti.W1p.value
          (TauCeti.W1p.const (1 / 2) : TauCeti.W1p volume unitBall2D 2) x - 1) *
          TauCeti.W1p.value w x +
        benchL * ⟪TauCeti.W1p.gradient
          (TauCeti.W1p.const (1 / 2) : TauCeti.W1p volume unitBall2D 2) x,
          TauCeti.W1p.gradient w x⟫_ℝ +
        benchAlpha * benchL * ⟪TauCeti.W1p.gradient
          (TauCeti.W1p.const (1 / 2) : TauCeti.W1p volume unitBall2D 2) x,
          benchM.toEuclideanLin (TauCeti.W1p.gradient w x)⟫_ℝ) ∂volume) =
      ∫ x in (unitBall2D : Set _), ((1 / benchL) * (-(1 / 2 : ℝ))) * TauCeti.W1p.value w x
        ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hd_val, hd_grad] with x hdv hdg
    rw [hdv, hdg]
    simp only [Pi.zero_apply, inner_zero_left, mul_zero, add_zero]
    ring
  rw [hcongr, integral_const_mul]
  ring

/-- **Erratum 1 counterexample (`sec2.tex:398`, `\label{form_3}`)**:
Formulation 2.3 states the phase-field variational inequality `ℰ_d(u, d; δd - d) ≥ 0` over the
unconstrained space `∀ δd ∈ W ∩ L^∞` instead of the irreversibility cone `W_in`.
On `unitBall2D` (`Metric.ball 0 1 ⊂ ℝ²`) with benchmark parameters, `u = 0`, and
`d = d_old = 1/2`, `d` is the exact global minimizer of `ℰ` over `W_in` and satisfies the
repaired `W_in` inequality, yet the bounded unconstrained test `δd ≡ 3/2 ∈ W ∩ L^∞` gives
`ℰ_d(u, d; δd - d) < 0`. -/
theorem erratum_unconstrained_phase_test_fails :
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    have : Fact (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) < ⊤) :=
      ⟨by rw [unitBall2D_coe]; exact measure_ball_lt_top⟩
    let dOld : TauCeti.W1p volume unitBall2D 2 := TauCeti.W1p.const (1 / 2)
    let d : TauCeti.W1p volume unitBall2D 2 := dOld
    let δd : TauCeti.W1p volume unitBall2D 2 := TauCeti.W1p.const (3 / 2)
    d ∈ admissiblePhaseFieldSet dOld ∧
    (∀ vd ∈ admissiblePhaseFieldSet dOld,
      coupledEnergy benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc
        benchM unitBall2D 0 0 u d ≤
      coupledEnergy benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc
        benchM unitBall2D 0 0 u vd) ∧
    (∀ vd ∈ admissiblePhaseFieldSet dOld,
      0 ≤ eulerLagrangePhase benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL
        benchGc benchM unitBall2D u d (vd - d)) ∧
    (∀ᵐ x ∂(volume.restrict (unitBall2D : Set _)), |TauCeti.W1p.value δd x| ≤ (3 / 2 : ℝ)) ∧
    eulerLagrangePhase benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc
      benchM unitBall2D u d (δd - d) < 0 := by
  intro u hBall dOld d δd
  have hd_val : TauCeti.W1p.value d =ᵐ[volume.restrict (unitBall2D : Set _)]
      fun _ ↦ (1 / 2 : ℝ) := by
    dsimp only [d, dOld]; rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
  have hd_mem : d ∈ admissiblePhaseFieldSet dOld := by
    rw [mem_admissiblePhaseFieldSet_iff]
    refine ⟨?_, ae_of_all _ fun _ ↦ le_rfl⟩
    filter_upwards [hd_val] with x hx; rw [hx]; norm_num
  have hmin : ∀ vd ∈ admissiblePhaseFieldSet dOld,
      coupledEnergy benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc
        benchM unitBall2D 0 0 u d ≤
      coupledEnergy benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc
        benchM unitBall2D 0 0 u vd :=
    fun vd hvd ↦ unitBall2D_const_half_isMin hBall vd hvd
  have hrepaired : ∀ vd ∈ admissiblePhaseFieldSet dOld,
      0 ≤ eulerLagrangePhase benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL
        benchGc benchM unitBall2D u d (vd - d) := by
    intro vd hvd
    obtain ⟨_, hvdOld⟩ := (mem_admissiblePhaseFieldSet_iff dOld vd).mp hvd
    dsimp only [u, d, dOld]
    rw [unitBall2D_const_half_eulerLagrangePhase hBall (vd - dOld)]
    have hcoeff : benchGc * ((1 / benchL) * (-(1 / 2 : ℝ))) ≤ 0 := by
      rw [benchGc_def, benchL_def]; norm_num
    have hint_le : ∫ x in (unitBall2D : Set _), TauCeti.W1p.value (vd - dOld) x ∂volume ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [hd_val, TauCeti.W1p.value_sub_ae vd dOld, hvdOld] with x hdv hsub hvold
      rw [hsub, Pi.sub_apply]
      dsimp only [Pi.zero_apply]
      have h12 : TauCeti.W1p.value dOld x = 1 / 2 := hdv
      rw [h12] at hvold ⊢
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos hcoeff hint_le
  have hδd_bdd : ∀ᵐ x ∂(volume.restrict (unitBall2D : Set _)),
      |TauCeti.W1p.value δd x| ≤ (3 / 2 : ℝ) := by
    have hval : TauCeti.W1p.value δd =ᵐ[volume.restrict (unitBall2D : Set _)]
        fun _ ↦ (3 / 2 : ℝ) := by
      dsimp only [δd]; rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
    filter_upwards [hval] with x hx
    rw [hx]; norm_num
  have hfail : eulerLagrangePhase benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL
      benchGc benchM unitBall2D u d (δd - d) < 0 := by
    dsimp only [u, d, dOld]
    rw [unitBall2D_const_half_eulerLagrangePhase hBall (δd - TauCeti.W1p.const (1 / 2))]
    have hval1 : TauCeti.W1p.value (δd - TauCeti.W1p.const (1 / 2)) =ᵐ[
        volume.restrict (unitBall2D : Set _)] fun _ ↦ (1 : ℝ) := by
      have hvalδ : TauCeti.W1p.value δd =ᵐ[volume.restrict (unitBall2D : Set _)]
          fun _ ↦ (3 / 2 : ℝ) := by
        dsimp only [δd]; rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
      filter_upwards [TauCeti.W1p.value_sub_ae δd (TauCeti.W1p.const (1 / 2)), hvalδ, hd_val] with
        x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, show TauCeti.W1p.value (TauCeti.W1p.const (1 / 2)) x = 1 / 2 from
        h3]
      norm_num
    rw [integral_congr_ae hval1, setIntegral_const, smul_eq_mul, Measure.real_def, mul_one]
    have hvol : 0 < (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
      rw [unitBall2D_coe]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
        measure_ball_lt_top.ne
    have hcoeff : benchGc * ((1 / benchL) * (-(1 / 2 : ℝ))) < 0 := by
      rw [benchGc_def, benchL_def]; norm_num
    exact mul_neg_of_neg_of_pos hcoeff hvol
  exact ⟨hd_mem, hmin, hrepaired, hδd_bdd, hfail⟩

/-- **Erratum 2 counterexample (`sec2.tex:433`, `\label{form_4}`)**:
Formulation 2.4's Rice complementarity equation omits `+ Ψ^{aniso}`. Under pure isotropic
compression `u(x) = -x` (`ε(u) = -I`, so `Ψ^{iso,+} = 0`) with nonzero fiber strain energy
`Ψ^{aniso} = χ / 2 = 25 > 0`, taking the constant equilibrium `d ≡ c ∈ (0, 1)` with `ḋ = -1 < 0`
satisfies the full strong PDE `strongPhaseResidual = 0` (`-δ_d w = 0`), KKT complementarity, and
conormal Neumann flux `0`, yet violates `riceComplementarityIsoOnly = 0`. -/
theorem erratum_rice_omits_aniso_contradiction :
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -x
    let c : ℝ := (benchGc / benchL) / (benchGc / benchL + 2 * (1 - benchKappa) * 25)
    let dFun : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ c
    let dDot : ℝ := -1
    0 < c ∧ c < 1 ∧
    dDot ≤ 0 ∧
    (∀ x ∈ (unitBall2D : Set _),
      strongPhaseResidual benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc
        benchM u dFun x = 0) ∧
    (∀ x ∈ (unitBall2D : Set _),
      negDeltaW benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc benchM u
        dFun x = 0) ∧
    (∀ x ∈ frontier (unitBall2D : Set _),
      conormalPhaseFlux benchAlpha benchM ballDefiningFn dFun x = 0) ∧
    (∀ x ∈ (unitBall2D : Set _),
      riceComplementarityIsoOnly benchLam benchMu benchKappa benchAlpha benchL benchGc benchM u
        dFun dDot x ≠ 0) := by
  intro u c dFun dDot
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [benchGc_def, benchL_def, benchKappa_def]; norm_num
  have hc_lt : c < 1 := by
    dsimp only [c]; rw [benchGc_def, benchL_def, benchKappa_def]; norm_num
  have hdelta : ∀ x, deltaGammaL benchL benchAlpha benchM dFun x = (1 / benchL) * (c - 1) :=
    fun x ↦ by rw [deltaGammaL_def, divAnisoGrad_const]; dsimp only [dFun]; ring
  have hmpos : macaulayPos c = c := by rw [macaulayPos_eq_max]; exact max_eq_left hc_pos.le
  have hres : ∀ x ∈ (unitBall2D : Set _),
      strongPhaseResidual benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc
        benchM u dFun x = 0 := fun x _ ↦ by
    rw [strongPhaseResidual_def, psiIsoPos_neg_id, psiAniso_neg_id_benchM, zero_add, hdelta]
    change 2 * (1 - benchKappa) * macaulayPos c * 25 + benchGc * ((1 / benchL) * (c - 1)) = 0
    rw [hmpos]
    dsimp only [c]
    rw [benchGc_def, benchL_def, benchKappa_def]
    norm_num
  refine ⟨hc_pos, hc_lt, by norm_num [dDot], hres, fun x hx ↦ by
    rw [negDeltaW_def, hres x hx, neg_zero], fun x _ ↦ by
    rw [conormalPhaseFlux_def, gradient_const_eucl, map_zero, inner_zero_left], fun x _ ↦ ?_⟩
  rw [riceComplementarityIsoOnly_def, psiIsoPos_neg_id, hdelta]
  dsimp only [dFun, dDot, c]
  rw [benchGc_def, benchL_def, benchKappa_def]
  norm_num

/-- **Erratum 3 counterexample (`sec2.tex:535–538`, `\label{29_H1}`)**:
Eq. (`\label{29_H1}`) writes `-δ_d w ≤ 0`, reversing Formulation 2.4 and Eq. (`\label{eq31}`)
(`-δ_d w ≥ 0`). At the valid unloaded obstacle state `u = 0`, `d ≡ 1/2`, `H ≡ 1 / (2 (1 - κ))`
(`D̃ = 0 ≤ H`), `d` satisfies the history PDE and Neumann condition, yet `0 < -δ_d w` everywhere
on `unitBall2D`. -/
theorem erratum_negDeltaW_nonpos_fails :
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let dFun : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 2
    let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / (2 * (1 - benchKappa))
    (∀ x, crackDrivingForce benchLam benchMu benchChi benchXi benchL benchGc benchM u x ≤ H x) ∧
    (∀ x ∈ (unitBall2D : Set _),
      strongPhaseHistoryResidual benchL benchAlpha benchKappa benchM H dFun x = 0) ∧
    (∀ x ∈ frontier (unitBall2D : Set _),
      conormalPhaseFlux benchAlpha benchM ballDefiningFn dFun x = 0) ∧
    (∀ x ∈ (unitBall2D : Set _),
      0 < negDeltaW benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc benchM u
        dFun x) := by
  intro u dFun H
  have hdrive0 : ∀ x, crackDrivingForce benchLam benchMu benchChi benchXi benchL benchGc benchM
      u x = 0 := fun x ↦ by
    rw [crackDrivingForce_def, psiIsoPos_symGrad_zero, symGrad_zero, psiAniso_zero]; ring
  refine ⟨fun x ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [hdrive0]; dsimp only [H]; rw [benchKappa_def]; norm_num
  · rw [strongPhaseHistoryResidual_def, divAnisoGrad_const]
    change 2 * (1 - benchKappa) * (1 / (2 * (1 - benchKappa))) * macaulayPos (1 / 2) +
      (1 / 2 - 1) - benchL ^ 2 * 0 = 0
    rw [show macaulayPos (1 / 2) = 1 / 2 by rw [macaulayPos_eq_max]; norm_num]
    rw [benchKappa_def, benchL_def]; norm_num
  · rw [conormalPhaseFlux_def, gradient_const_eucl, map_zero, inner_zero_left]
  · rw [negDeltaW_eq_expanded, deltaGammaL_def, divAnisoGrad_const, psiIsoPos_symGrad_zero,
      symGrad_zero, psiAniso_zero]
    dsimp only [dFun]
    rw [benchGc_def, benchL_def]
    norm_num

/-- **Simultaneous nontrivial smooth-ball weak/strong witness**: on `unitBall2D` with benchmark
transversely isotropic parameters and axial extension `u(x) = (x₀, 0)`, constructs an exact
simultaneous solution `(u, d)` with `0 < D̃` and `0 < d < 1` solving both the mechanical weak form
and the anisotropic phase-field weak and strong PDEs with homogeneous conormal Neumann flux. -/
theorem exists_smoothBall_strongForm_witness :
    let E0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ E0.toEuclideanLin x
    let D0 : ℝ := crackDrivingForce benchLam benchMu benchChi benchXi benchL benchGc benchM u 0
    let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ D0
    let c : ℝ := 1 / (1 + 2 * (1 - benchKappa) * D0)
    let dFun : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ c
    have : Fact (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) < ⊤) :=
      ⟨by rw [unitBall2D_coe]; exact measure_ball_lt_top⟩
    let d : TauCeti.W1p volume unitBall2D 2 := TauCeti.W1p.const c
    let tau : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      (sigmaTotal benchLam benchMu benchChi benchXi benchKappa c
        (isHermitian_symGrad u 0) benchM).toEuclideanLin (-gradient ballDefiningFn x)
    0 < D0 ∧ 0 < c ∧ c < 1 ∧
    (∀ x ∈ (unitBall2D : Set _),
      strongPhaseResidual benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc
        benchM u dFun x = 0 ∧
      strongPhaseHistoryResidual benchL benchAlpha benchKappa benchM H dFun x = 0) ∧
    (∀ x ∈ frontier (unitBall2D : Set _),
      conormalPhaseFlux benchAlpha benchM ballDefiningFn dFun x = 0) ∧
    (∀ vd : TauCeti.W1p volume unitBall2D 2,
      phaseFieldResidualPos benchL benchAlpha benchKappa benchM H d vd = 0) ∧
    (∀ du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ 1 du →
      eulerLagrangeMech benchLam benchMu benchChi benchXi benchKappa benchM unitBall2D
        (TauCeti.PDE.surfaceMeasure (unitBall2D : Set _)) tau u du d = 0) := by
  intro E0 u D0 H c dFun hBall d tau
  have hD0_val : D0 = benchL * ((benchLam / 2 + benchMu) + benchChi / 2) / benchGc :=
    crackDrivingForce_e11_const 0
  have hD0_pos : 0 < D0 := by
    rw [hD0_val, benchL_def, benchLam_def, benchMu_def, benchChi_def, benchGc_def]; norm_num
  have hc_pos : 0 < c := by
    dsimp only [c]
    have hk : 0 < 1 - benchKappa := by rw [benchKappa_def]; norm_num
    positivity
  have hc_lt : c < 1 := by
    dsimp only [c]
    have hk : 0 < 1 - benchKappa := by rw [benchKappa_def]; norm_num
    have hden : 1 < 1 + 2 * (1 - benchKappa) * D0 := by nlinarith
    exact (div_lt_one (by linarith)).mpr hden
  have hmpos : macaulayPos c = c := by rw [macaulayPos_eq_max]; exact max_eq_left hc_pos.le
  have hDconst : ∀ x, crackDrivingForce benchLam benchMu benchChi benchXi benchL benchGc benchM
      u x = D0 := fun x ↦ by
    rw [crackDrivingForce_e11_const x, hD0_val]
  have hpde2 : ∀ x ∈ (unitBall2D : Set _),
      strongPhaseHistoryResidual benchL benchAlpha benchKappa benchM H dFun x = 0 := fun x _ ↦ by
    rw [strongPhaseHistoryResidual_def, divAnisoGrad_const]
    change 2 * (1 - benchKappa) * D0 * macaulayPos c + (c - 1) - benchL ^ 2 * 0 = 0
    rw [hmpos, mul_zero, sub_zero]
    dsimp only [c]
    have hden : 1 + 2 * (1 - benchKappa) * D0 ≠ 0 := by
      have hk : 0 < 1 - benchKappa := by rw [benchKappa_def]; norm_num
      positivity
    field_simp [hden]
    ring
  have hpde1 : ∀ x ∈ (unitBall2D : Set _),
      strongPhaseResidual benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc
        benchM u dFun x = 0 := fun x hx ↦ by
    have hl_ne : benchL ≠ 0 := by rw [benchL_def]; norm_num
    have hGc_ne : benchGc ≠ 0 := by rw [benchGc_def]; norm_num
    have hneg := negDeltaW_eq_zero_of_historyPDE_eq (lam := benchLam) (mu := benchMu)
      (chi := benchChi) (xi := benchXi) hl_ne hGc_ne benchM u H dFun x (hpde2 x hx)
      (by dsimp only [H]; rw [hDconst x])
    rw [negDeltaW_def] at hneg
    linarith
  have hbc : ∀ x ∈ frontier (unitBall2D : Set _),
      conormalPhaseFlux benchAlpha benchM ballDefiningFn dFun x = 0 := fun x _ ↦ by
    rw [conormalPhaseFlux_def, gradient_const_eucl, map_zero, inner_zero_left]
  have hd_val : TauCeti.W1p.value d =ᵐ[volume.restrict (unitBall2D : Set _)] dFun := by
    dsimp only [d, dFun]; rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
  have hdFun_cd : ContDiff ℝ 2 dFun := contDiff_const
  have hH_mem : MemLp H 2 (volume.restrict (unitBall2D : Set _)) := memLp_const D0
  have hweakP : ∀ vd : TauCeti.W1p volume unitBall2D 2,
      phaseFieldResidualPos benchL benchAlpha benchKappa benchM H d vd = 0 := fun vd ↦
    phaseFieldResidualPos_eq_zero_of_strongForm (by decide) benchL benchAlpha benchKappa
      isSymm_benchM isSmoothBoundedDomain_unitBall2D contDiff_ballDefiningFn
      (fun _ hx ↦ ballDefiningFn_pos hx) (fun _ hx ↦ ballDefiningFn_zero hx)
      (fun _ hx ↦ norm_gradient_ballDefiningFn_frontier hx)
      hH_mem d dFun hdFun_cd hd_val hpde2 hbc vd
  have hweakM : ∀ du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ 1 du →
      eulerLagrangeMech benchLam benchMu benchChi benchXi benchKappa benchM unitBall2D
        (TauCeti.PDE.surfaceMeasure (unitBall2D : Set _)) tau u du d = 0 := by
    intro du hdu
    have hσConst : ∀ x, sigmaTotal benchLam benchMu benchChi benchXi benchKappa c
        (isHermitian_symGrad u x) benchM =
        sigmaTotal benchLam benchMu benchChi benchXi benchKappa c
          (isHermitian_symGrad u 0) benchM := fun x ↦ by
      have hsym_eq := symGrad_e11_eq_zero x
      have hcfc : strainPos (isHermitian_symGrad u x) = strainPos (isHermitian_symGrad u 0) := by
        rw [strainPos_e11 x, strainPos_e11 0]
      have hcfcn : strainNeg (isHermitian_symGrad u x) = strainNeg (isHermitian_symGrad u 0) := by
        have h1 : strainPos (isHermitian_symGrad u 0) + strainNeg (isHermitian_symGrad u x) =
            symGrad u 0 := by
          rw [← hcfc, strainPos_add_strainNeg, hsym_eq]
        exact add_left_cancel (h1.trans (strainPos_add_strainNeg (isHermitian_symGrad u 0)).symm)
      rw [sigmaTotal_def, sigmaTotal_def, sigmaIsoPos_def, sigmaIsoPos_def,
        sigmaIsoNeg_def, sigmaIsoNeg_def, sigmaAniso_def, sigmaAniso_def,
        inv1Pos_def, inv1Pos_def, inv1Neg_def, inv1Neg_def, inv1_def, inv1_def,
        inv4_def, inv4_def, hcfc, hcfcn, hsym_eq]
    have hσ_cd : ∀ i j, ContDiff ℝ 1 fun x ↦
        sigmaTotal benchLam benchMu benchChi benchXi benchKappa c
          (isHermitian_symGrad u x) benchM i j := fun i j ↦ by
      simp_rw [hσConst]; exact contDiff_const
    have hdiv0_m : ∀ x ∈ (unitBall2D : Set _), -divSigma (fun y ↦
        sigmaTotal benchLam benchMu benchChi benchXi benchKappa c
          (isHermitian_symGrad u y) benchM) x = 0 := fun x _ ↦ by
      apply WithLp.ofLp_injective 2
      ext i
      rw [PiLp.neg_apply, PiLp.zero_apply, divSigma_apply]
      have hrow_const : stressRow (fun y ↦
          sigmaTotal benchLam benchMu benchChi benchXi benchKappa c
            (isHermitian_symGrad u y) benchM) i =
          fun _ ↦ stressRow (fun _ ↦
            sigmaTotal benchLam benchMu benchChi benchXi benchKappa c
              (isHermitian_symGrad u 0) benchM) i 0 := by
        ext y j; simp [stressRow_apply, hσConst y]
      rw [hrow_const, TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const _)]
      refine neg_eq_zero.mpr (Finset.sum_eq_zero fun j _ ↦ ?_)
      rw [(hasFDerivAt_const _ x).fderiv]
      rfl
    have hContM : ∀ (f : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ x, f x = f 0) →
        IntegrableOn (fun x ↦ (f x * symGrad du x).trace) (unitBall2D : Set _) volume := by
      intro f hf
      have hc : Continuous fun x ↦ (f x * symGrad du x).trace := by
        have hs := continuous_symGrad_pi2 hdu
        simp_rw [hf, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
          continuous_const.mul ((continuous_apply i).comp ((continuous_apply k).comp hs))
      exact (hc.continuousOn.integrableOn_compact
        isSmoothBoundedDomain_unitBall2D.isCompact_closure).mono_set subset_closure
    have hPosInt : IntegrableOn (fun x ↦ degradation benchKappa (TauCeti.W1p.value d x) *
        (sigmaIsoPos benchLam benchMu (isHermitian_symGrad u x) * symGrad du x).trace)
        (unitBall2D : Set _) volume := by
      let C : Matrix (Fin 2) (Fin 2) ℝ := sigmaIsoPos benchLam benchMu (isHermitian_symGrad u 0)
      have h0 : IntegrableOn (fun x ↦ (degradation benchKappa c • C * symGrad du x).trace)
          (unitBall2D : Set _) volume := hContM _ fun _ ↦ rfl
      refine h0.congr ?_
      filter_upwards [hd_val] with x hx
      have hsym_eq := symGrad_e11_eq_zero x
      have hcfc : strainPos (isHermitian_symGrad u x) = strainPos (isHermitian_symGrad u 0) := by
        rw [strainPos_e11 x, strainPos_e11 0]
      have hsig : sigmaIsoPos benchLam benchMu (isHermitian_symGrad u x) = C := by
        dsimp only [C]
        rw [sigmaIsoPos_def, sigmaIsoPos_def, inv1Pos_def, inv1Pos_def, inv1_def, inv1_def,
          hcfc, hsym_eq]
      rw [hx, hsig, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    have hNegInt : IntegrableOn (fun x ↦
        (sigmaIsoNeg benchLam benchMu (isHermitian_symGrad u x) * symGrad du x).trace)
        (unitBall2D : Set _) volume := by
      let C : Matrix (Fin 2) (Fin 2) ℝ := sigmaIsoNeg benchLam benchMu (isHermitian_symGrad u 0)
      have h0 : IntegrableOn (fun x ↦ (C * symGrad du x).trace) (unitBall2D : Set _) volume :=
        hContM _ fun _ ↦ rfl
      refine h0.congr ?_
      filter_upwards with x
      have hsym_eq := symGrad_e11_eq_zero x
      have hcfc : strainPos (isHermitian_symGrad u x) = strainPos (isHermitian_symGrad u 0) := by
        rw [strainPos_e11 x, strainPos_e11 0]
      have hcfcn : strainNeg (isHermitian_symGrad u x) = strainNeg (isHermitian_symGrad u 0) := by
        have h1 : strainPos (isHermitian_symGrad u 0) + strainNeg (isHermitian_symGrad u x) =
            symGrad u 0 := by
          rw [← hcfc, strainPos_add_strainNeg, hsym_eq]
        exact add_left_cancel (h1.trans (strainPos_add_strainNeg (isHermitian_symGrad u 0)).symm)
      have hsig : sigmaIsoNeg benchLam benchMu (isHermitian_symGrad u x) = C := by
        dsimp only [C]
        rw [sigmaIsoNeg_def, sigmaIsoNeg_def, inv1Neg_def, inv1Neg_def, inv1_def, inv1_def,
          hcfcn, hsym_eq]
      rw [hsig]
    have hAniInt : IntegrableOn (fun x ↦ degradation benchKappa (TauCeti.W1p.value d x) *
        (sigmaAniso benchChi benchXi (symGrad u x) benchM * symGrad du x).trace)
        (unitBall2D : Set _) volume := by
      let C : Matrix (Fin 2) (Fin 2) ℝ :=
        sigmaAniso benchChi benchXi (symGrad u 0) benchM
      have h0 : IntegrableOn (fun x ↦ (degradation benchKappa c • C * symGrad du x).trace)
          (unitBall2D : Set _) volume := hContM _ fun _ ↦ rfl
      refine h0.congr ?_
      filter_upwards [hd_val] with x hx
      have hsig : sigmaAniso benchChi benchXi (symGrad u x) benchM = C := by
        dsimp only [C]
        rw [sigmaAniso_def, sigmaAniso_def, inv4_def, inv4_def, symGrad_e11_eq_zero x]
      rw [hx, hsig, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    rw [← Measure.restrict_univ
      (μ := TauCeti.PDE.surfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))]
    exact eulerLagrangeMech_eq_zero_of_strongForm (by decide) benchLam benchMu benchChi benchXi
      benchKappa benchM isSmoothBoundedDomain_unitBall2D contDiff_ballDefiningFn
      (fun _ hx ↦ ballDefiningFn_pos hx) (fun _ hx ↦ ballDefiningFn_zero hx)
      (fun _ hx ↦ norm_gradient_ballDefiningFn_frontier hx)
      MeasurableSet.univ d dFun hd_val hσ_cd hdiv0_m
      (fun x _ ↦ by dsimp only [tau]; rw [hσConst x])
      (fun _ hx ↦ absurd (Set.mem_univ _) hx.2) hdu isSymm_benchM
      hPosInt hNegInt hAniInt
  exact ⟨hD0_pos, hc_pos, hc_lt, fun x hx ↦ ⟨hpde1 x hx, hpde2 x hx⟩, hbc, hweakP, hweakM⟩

end ErrataAndWitness

end Papers.arxiv_1905_07519

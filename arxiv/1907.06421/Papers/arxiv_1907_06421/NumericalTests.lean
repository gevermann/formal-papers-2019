module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: James Shaw and Georges Kesserwani,
"Stochastic Galerkin finite volume shallow flow model: well-balanced treatment over uncertain
topography", arXiv:1907.06421v1 (staged preprint dated 2019-07-15),
https://arxiv.org/abs/1907.06421. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Card
public import Papers.arxiv_1907_06421.StochasticGalerkin

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Numerical Tests, Centred-Difference Counterexample, and Quadrature Limits

Formal verification of all three numerical tests and diagnostics from Shaw and Kesserwani
(`arXiv:1907.06421`): Test 1 lake-at-rest preservation vs centred-difference failure, Gaussian
tail negativity and `P = 3` positivity vs `P ≥ 5` crash, Test 2 critical steady state with
`50%`/`50%` regime split and storage/parallel complexity, and Test 3 irregular-bed steady
stationarity with joint intended-domain non-vacuity.

## Main declarations

* `Papers.arxiv_1907_06421.test1CellCenter`,
  `Papers.arxiv_1907_06421.abs_gaussHermiteNode_four_lt_three`,
  `Papers.arxiv_1907_06421.sech_sq_lt_of_gt_thirty`,
  `Papers.arxiv_1907_06421.pcEval_test1BedPcCoeff_four_lt`,
  `Papers.arxiv_1907_06421.test1_sgQuadStep_roeFlux_preserve`,
  `Papers.arxiv_1907_06421.test1_sgQuadStep_posRestConsistent_preserve`,
  `Papers.arxiv_1907_06421.centredInterfaceFlux`, `Papers.arxiv_1907_06421.centredFluxProj`,
  `Papers.arxiv_1907_06421.centredFluxQuadProj`,
  `Papers.arxiv_1907_06421.centredSourceProj`, `Papers.arxiv_1907_06421.centredStep`,
  `Papers.arxiv_1907_06421.centredQuadStep`,
  `Papers.arxiv_1907_06421.test1_centred_failure_of_wellBalancing`,
  `Papers.arxiv_1907_06421.gaussianReal_pcEval_initLakeDepth_neg_pos`,
  `Papers.arxiv_1907_06421.exists_gaussHermiteNode_neg_initLakeDepth`,
  `Papers.arxiv_1907_06421.humpBed_crest_neg_depth_of_five_le`,
  `Papers.arxiv_1907_06421.test1Bed_crest_neg_depth_of_five_le`,
  `Papers.arxiv_1907_06421.meanDepthL2Diff`,
  `Papers.arxiv_1907_06421.gaussianReal_subcritical_eq_half`,
  `Papers.arxiv_1907_06421.gaussianReal_supercritical_choked_eq_half`,
  `Papers.arxiv_1907_06421.test2_downstream_subcritical`,
  `Papers.arxiv_1907_06421.test2_criticalHumpAmplitude_bounds`,
  `Papers.arxiv_1907_06421.test2_subcritical_r_three_tenths`,
  `Papers.arxiv_1907_06421.test2_choked_amplitudes`,
  `Papers.arxiv_1907_06421.sgModalCoeffCount`, `Papers.arxiv_1907_06421.sgRiemannTaskIndex`,
  `Papers.arxiv_1907_06421.sgTripleSym`, `Papers.arxiv_1907_06421.pcTripleSym`,
  `Papers.arxiv_1907_06421.tsengBedPcCoeff`,
  `Papers.arxiv_1907_06421.test3_downstream_subcritical`,
  `Papers.arxiv_1907_06421.test3_sgQuadStep_steady`,
  `Papers.arxiv_1907_06421.intendedDomain_nonvacuity`.

## Source correspondence

* `experiments.tex` (9–22, 81–83), `lakeAtRest.tex` (1–65, `\eqref{eqn:flux-centred}`,
  `\eqref{eqn:source-centred}`), `criticalSteadyState.tex` (1–175, `\eqref{eqn:convergence}`),
  `tsengSteadyState.tex` (1–39).
-/

@[expose] public section

namespace Papers.arxiv_1907_06421

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

/-! ### 1. Test 1 Mesh, Quadrature Positivity, and Well-Balanced Preservation -/

/-- Cell-centre coordinate $x_i = -50 + i - \frac{1}{2}$ on the `100`-element Test 1/2 mesh. -/
noncomputable def test1CellCenter (i : ℤ) : ℝ := -50 + (i : ℝ) - 1 / 2
/-- Definitional characterization of `test1CellCenter`. -/
theorem test1CellCenter_def (i : ℤ) : test1CellCenter i = -50 + (i : ℝ) - 1 / 2 := rfl
@[simp] theorem test1CellCenter_13 : test1CellCenter 13 = -37.5 := by
  rw [test1CellCenter_def]; norm_num
@[simp] theorem test1CellCenter_52 : test1CellCenter 52 = 1.5 := by
  rw [test1CellCenter_def]; norm_num
private lemma test1CellCenter_eval (i : ℤ) : test1CellCenter i = -50 + (i : ℝ) - 1 / 2 := rfl
@[simp] theorem rectBump_test1CellCenter_80 : rectBump (3 / 5) (test1CellCenter 80) = 0 := by
  rw [test1CellCenter_eval]; exact rectBump_of_not_mem (3 / 5) (by norm_num)
@[simp] theorem rectBump_test1CellCenter_81 : rectBump (3 / 5) (test1CellCenter 81) = 3 / 5 := by
  rw [test1CellCenter_eval]; exact rectBump_of_mem (3 / 5) (by norm_num)
@[simp] theorem rectBump_test1CellCenter_90 : rectBump (3 / 5) (test1CellCenter 90) = 3 / 5 := by
  rw [test1CellCenter_eval]; exact rectBump_of_mem (3 / 5) (by norm_num)
@[simp] theorem rectBump_test1CellCenter_91 : rectBump (3 / 5) (test1CellCenter 91) = 0 := by
  rw [test1CellCenter_eval]; exact rectBump_of_not_mem (3 / 5) (by norm_num)

/-- Explicit evaluation of $\Phi_4(\xi) = \xi^4 - 6\xi^2 + 3$. -/
theorem eval_pcBasis_four (ξ : ℝ) : (pcBasis 4).eval ξ = ξ ^ 4 - 6 * ξ ^ 2 + 3 := by
  have h2 := eval_pcBasis_two ξ; have h3 := eval_pcBasis_three ξ
  have h4 : Polynomial.hermite 4 = Polynomial.X * Polynomial.hermite 3 - 3 • Polynomial.hermite 2 :=
    Polynomial.hermite_add_two 2
  rw [eval_pcBasis] at h2 h3 ⊢
  rw [h4, map_sub, map_mul, Polynomial.aeval_X, h3, map_nsmul, h2, nsmul_eq_mul]; ring

/-- Every `4`-point Gauss–Hermite quadrature node satisfies $|\xi_k| < 3$. -/
theorem abs_gaussHermiteNode_four_lt_three (k : Fin 4) : |gaussHermiteNode 4 k| < 3 := by
  have hroot : (pcBasis 4).eval (gaussHermiteNode 4 k) = 0 := by
    rw [pcBasis_def, gaussHermiteNode_def]; exact Polynomial.eval_probabilistsHermiteZero 4 k
  rw [eval_pcBasis_four] at hroot
  by_contra hge; push Not at hge
  have hsq : 9 ≤ gaussHermiteNode 4 k ^ 2 := by
    rw [← sq_abs (gaussHermiteNode 4 k)]; nlinarith [abs_nonneg (gaussHermiteNode 4 k)]
  have hpos : 0 < (gaussHermiteNode 4 k ^ 2 - 3) ^ 2 - 6 := by nlinarith
  linarith

private lemma sech_sq_lt_of_gt_twenty_eight {x : ℝ} (hx : 28 < x) :
    sech (Real.pi * x / 10) ^ 2 < 1 / 1600 := by
  have hu : 8 < Real.pi * x / 10 := by have := Real.pi_gt_three; nlinarith
  have hexp_ge : 1 + (Real.pi * x / 10) + (Real.pi * x / 10) ^ 2 / 2 +
      (Real.pi * x / 10) ^ 3 / 6 ≤ Real.exp (Real.pi * x / 10) := by
    simpa [sum_range_succ, Nat.factorial] using
      Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ Real.pi * x / 10) 4
  have hpoly : 120 < 1 + (Real.pi * x / 10) + (Real.pi * x / 10) ^ 2 / 2 +
      (Real.pi * x / 10) ^ 3 / 6 := by nlinarith
  have hcosh : 60 < Real.cosh (Real.pi * x / 10) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(Real.pi * x / 10))]
  have hsech : sech (Real.pi * x / 10) < 1 / 60 := by
    rw [sech_def, inv_lt_comm₀ (Real.cosh_pos _) (by norm_num)]; linarith
  exact (pow_lt_pow_left₀ hsech (sech_pos _).le (by decide : 2 ≠ 0)).trans (by norm_num)

/-- Rapid hyperbolic decay inside $(30, 40]$: $\mathrm{sech}^2(\pi x / 10) < 1 / 1600$ for
$x > 30$. -/
theorem sech_sq_lt_of_gt_thirty {x : ℝ} (hx : 30 < x) : sech (Real.pi * x / 10) ^ 2 < 1 / 1600 :=
  sech_sq_lt_of_gt_twenty_eight (by linarith)

private lemma humpBed_four_lt (x : ℝ) (k : Fin 4) :
    humpBed 10 x (gaussianAmplitude (3 / 5) (3 / 10) (gaussHermiteNode 4 k)) < 3 / 2 := by
  have hlt3 := (abs_lt.mp (abs_gaussHermiteNode_four_lt_three k)).2
  have hamp : gaussianAmplitude (3 / 5) (3 / 10) (gaussHermiteNode 4 k) < 3 / 2 := by
    rw [gaussianAmplitude_def]; linarith
  have hsech_pos : 0 < sech (Real.pi * x / 10) ^ 2 := sq_pos_of_pos (sech_pos _)
  have hsech_le : sech (Real.pi * x / 10) ^ 2 ≤ 1 := by
    nlinarith [(sech_pos (Real.pi * x / 10)).le, sech_le_one (Real.pi * x / 10)]
  rw [humpBed_def]
  rcases le_or_gt (gaussianAmplitude (3 / 5) (3 / 10) (gaussHermiteNode 4 k)) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg hsech_pos.le).trans_lt (by norm_num)
  · exact (mul_le_of_le_one_right hpos.le hsech_le).trans_lt hamp

/-- Every `4`-point Gauss–Hermite elevation of the smooth hump bed lies below `3 / 2`. -/
theorem pcEval_humpBedPcCoeff_four_lt (x : ℝ) (k : Fin 4) :
    pcEval 3 (humpBedPcCoeff 10 (3 / 5) (3 / 10) x) (gaussHermiteNode 4 k) < 3 / 2 := by
  rw [pcEval_humpBedPcCoeff (by decide : 1 ≤ 3) (by norm_num : (0 : ℝ) ≤ 3 / 10)]
  exact humpBed_four_lt x k

/-- Every `4`-point Gauss–Hermite elevation of the composite Test 1 bed lies below `3 / 2`. -/
theorem pcEval_test1BedPcCoeff_four_lt (x : ℝ) (k : Fin 4) :
    pcEval 3 (test1BedPcCoeff 10 (3 / 5) (3 / 10) x) (gaussHermiteNode 4 k) < 3 / 2 := by
  rw [pcEval_test1BedPcCoeff (by decide : 1 ≤ 3) (by norm_num : (0 : ℝ) ≤ 3 / 10), test1Bed_def]
  by_cases hx : 30 < x ∧ x ≤ 40
  · rw [rectBump_of_mem (3 / 5) hx, humpBed_def]
    have hlt3 := (abs_lt.mp (abs_gaussHermiteNode_four_lt_three k)).2
    have hamp : gaussianAmplitude (3 / 5) (3 / 10) (gaussHermiteNode 4 k) < 3 / 2 := by
      rw [gaussianAmplitude_def]; linarith
    have hsech_pos : 0 < sech (Real.pi * x / 10) ^ 2 := sq_pos_of_pos (sech_pos _)
    rcases le_or_gt (gaussianAmplitude (3 / 5) (3 / 10) (gaussHermiteNode 4 k)) 0 with hneg | hpos
    · linarith [mul_nonpos_of_nonpos_of_nonneg hneg hsech_pos.le]
    · linarith [mul_lt_mul hamp (sech_sq_lt_of_gt_thirty hx.1).le hsech_pos (by norm_num)]
  · rw [rectBump_of_not_mem (3 / 5) hx, add_zero]; exact humpBed_four_lt x k

/-- Strict positivity of `4`-point Gauss–Hermite interface depths on the composite Test 1 bed. -/
theorem interfaceBed_test1BedPcCoeff_four_lt (xL xR : ℝ) (k : Fin 4) :
    interfaceBed (pcEval 3 (test1BedPcCoeff 10 (3 / 5) (3 / 10) xL) (gaussHermiteNode 4 k))
      (pcEval 3 (test1BedPcCoeff 10 (3 / 5) (3 / 10) xR) (gaussHermiteNode 4 k)) < 3 / 2 := by
  rw [interfaceBed_def]
  linarith [pcEval_test1BedPcCoeff_four_lt xL k, pcEval_test1BedPcCoeff_four_lt xR k]

/-- Strict positivity of `4`-point Gauss–Hermite interface depths on the smooth hump bed. -/
theorem interfaceBed_humpBedPcCoeff_four_lt (xL xR : ℝ) (k : Fin 4) :
    interfaceBed (pcEval 3 (humpBedPcCoeff 10 (3 / 5) (3 / 10) xL) (gaussHermiteNode 4 k))
      (pcEval 3 (humpBedPcCoeff 10 (3 / 5) (3 / 10) xR) (gaussHermiteNode 4 k)) < 3 / 2 := by
  rw [interfaceBed_def]
  linarith [pcEval_humpBedPcCoeff_four_lt xL k, pcEval_humpBedPcCoeff_four_lt xR k]

/-- Positivity of initial lake-at-rest depth at every `4`-point Gauss–Hermite node on Test 1. -/
theorem pos_initLakeDepth_test1Bed_four (x : ℝ) (k : Fin 4) :
    0 < pcEval 3 (initLakeDepthPcCoeff (3 / 2) (test1BedPcCoeff 10 (3 / 5) (3 / 10) x))
      (gaussHermiteNode 4 k) := by
  rw [pcEval_initLakeDepthPcCoeff]; exact sub_pos.mpr (pcEval_test1BedPcCoeff_four_lt x k)

/-- Positivity of initial lake-at-rest depth at every `4`-point Gauss–Hermite node on hump bed. -/
theorem pos_initLakeDepth_humpBed_four (x : ℝ) (k : Fin 4) :
    0 < pcEval 3 (initLakeDepthPcCoeff (3 / 2) (humpBedPcCoeff 10 (3 / 5) (3 / 10) x))
      (gaussHermiteNode 4 k) := by
  rw [pcEval_initLakeDepthPcCoeff]; exact sub_pos.mpr (pcEval_humpBedPcCoeff_four_lt x k)

private lemma pcEval_freeSurface_of_eq_lake {P : ℕ} {U : ℕ → FlowVec} {z : ℕ → ℝ} {η₀ : ℝ}
    (hU : ∀ m ≤ P, U m = pcLakeState η₀ z m) (ξ : ℝ) : pcEval P (pcFreeSurface U z) ξ = η₀ := by
  have hsum : ∑ p ∈ range (P + 1), pcFreeSurface U z p * (pcBasis p).eval ξ =
      ∑ p ∈ range (P + 1), detSurfacePcCoeff η₀ p * (pcBasis p).eval ξ :=
    sum_congr rfl fun p hp ↦ by
      rw [pcFreeSurface_eq_add, hU p (Nat.lt_succ_iff.mp (mem_range.mp hp)), pcLakeState_h,
        initLakeDepthPcCoeff_def, sub_add_cancel]
  rw [pcEval_def, hsum, ← pcEval_def, pcEval_detSurfacePcCoeff]

private lemma test1_preserve_summary {Un U₀ : ℤ → ℕ → FlowVec} {z : ℤ → ℕ → ℝ} (i : ℤ) {l : ℕ}
    (hl : l ≤ 3) (hU₀ : ∀ j m, U₀ j m = pcLakeState (3 / 2) (z j) m)
    (hpres : ∀ j : ℤ, ∀ m ≤ 3, Un j m = U₀ j m) :
    Un i l = U₀ i l ∧ (Un i l).q = 0 ∧
      (∀ ξ : ℝ, pcEval 3 (pcFreeSurface (Un i) (z i)) ξ = 3 / 2) :=
  ⟨hpres i l hl, by rw [hpres i l hl, hU₀]; simp, fun ξ ↦
    pcEval_freeSurface_of_eq_lake (fun m hm ↦ (hpres i m hm).trans (hU₀ i m)) ξ⟩

/-- Concrete Test 1 well-balanced preservation for `sgQuadStep (roeFlux g)` across `n : ℕ`. -/
theorem test1_sgQuadStep_roeFlux_preserve (g : ℝ) (n : ℕ) (i : ℤ) {l : ℕ} (hl : l ≤ 3) :
    let z := fun j ↦ test1BedPcCoeff 10 (3 / 5) (3 / 10) (test1CellCenter j)
    let U₀ := fun j ↦ pcLakeState (3 / 2) (z j)
    let Un := (fun V ↦ sgQuadStep (roeFlux g) g (3 / 20) 1 3 4 V z)^[n] U₀
    Un i l = U₀ i l ∧ (Un i l).q = 0 ∧
      (∀ ξ : ℝ, pcEval 3 (pcFreeSurface (Un i) (z i)) ξ = 3 / 2) :=
  test1_preserve_summary i hl (fun _ _ ↦ rfl) fun j _ hm ↦
    sgQuadStep_roeFlux_test1Bed_iterate_lakeAtRest g (3 / 20) 1 (3 / 2) 10 (3 / 5) (3 / 10)
      test1CellCenter 3 n j hm

/-- Concrete Test 1 preservation for `sgQuadStep (roeFlux g)` at `n = 670` timesteps. -/
theorem test1_sgQuadStep_roeFlux_preserve_670 (g : ℝ) (i : ℤ) {l : ℕ} (hl : l ≤ 3) :
    let z := fun j ↦ test1BedPcCoeff 10 (3 / 5) (3 / 10) (test1CellCenter j)
    let U₀ := fun j ↦ pcLakeState (3 / 2) (z j)
    let U670 := (fun V ↦ sgQuadStep (roeFlux g) g (3 / 20) 1 3 4 V z)^[670] U₀
    U670 i l = U₀ i l ∧ (U670 i l).q = 0 ∧
      (∀ ξ : ℝ, pcEval 3 (pcFreeSurface (U670 i) (z i)) ξ = 3 / 2) :=
  test1_sgQuadStep_roeFlux_preserve g 670 i hl

/-- Concrete Test 1 well-balanced preservation for any `IsPosRestConsistentFlux g Ftilde`. -/
theorem test1_sgQuadStep_posRestConsistent_preserve {g : ℝ}
    {Ftilde : FlowVec → FlowVec → FlowVec} (hF : IsPosRestConsistentFlux g Ftilde)
    (n : ℕ) (i : ℤ) {l : ℕ} (hl : l ≤ 3) :
    let z := fun j ↦ test1BedPcCoeff 10 (3 / 5) (3 / 10) (test1CellCenter j)
    let U₀ := fun j ↦ pcLakeState (3 / 2) (z j)
    let Un := (fun V ↦ sgQuadStep Ftilde g (3 / 20) 1 3 4 V z)^[n] U₀
    Un i l = U₀ i l ∧ (Un i l).q = 0 ∧
      (∀ ξ : ℝ, pcEval 3 (pcFreeSurface (Un i) (z i)) ξ = 3 / 2) :=
  test1_preserve_summary i hl (fun _ _ ↦ rfl) fun j _ hm ↦
    sgQuadStep_gaussianBed_iterate_lakeAtRest_of_pos hF
      (fun m' _ hp2 _ ↦ test1BedPcCoeff_of_two_le hp2 10 (3 / 5) (3 / 10) (test1CellCenter m'))
      (fun m' k ↦ interfaceBed_test1BedPcCoeff_four_lt
        (test1CellCenter m') (test1CellCenter (m' + 1)) k)
      (fun _ _ _ ↦ rfl) n j hm

/-! ### 2. Centred-Difference Model and Failure of Well-Balancing -/

/-- Unmodified interface numerical flux `\eqref{eqn:flux-centred}` without SGM reconstruction. -/
noncomputable def centredInterfaceFlux (Ftilde : FlowVec → FlowVec → FlowVec) (P : ℕ)
    (UL UR : ℕ → FlowVec) (ξ : ℝ) : FlowVec := Ftilde (pcFlowEval P UL ξ) (pcFlowEval P UR ξ)
/-- Definitional characterization of `centredInterfaceFlux`. -/
theorem centredInterfaceFlux_def (Ftilde : FlowVec → FlowVec → FlowVec) (P : ℕ)
    (UL UR : ℕ → FlowVec) (ξ : ℝ) :
    centredInterfaceFlux Ftilde P UL UR ξ = Ftilde (pcFlowEval P UL ξ) (pcFlowEval P UR ξ) := rfl

/-- Exact ensemble-average projection of `centredInterfaceFlux` onto $\Phi_l$. -/
noncomputable def centredFluxProj (Ftilde : FlowVec → FlowVec → FlowVec) (P : ℕ)
    (UL UR : ℕ → FlowVec) (l : ℕ) : FlowVec :=
  ⟨ensembleAvg (fun ξ ↦ (centredInterfaceFlux Ftilde P UL UR ξ).h * (pcBasis l).eval ξ),
    ensembleAvg (fun ξ ↦ (centredInterfaceFlux Ftilde P UL UR ξ).q * (pcBasis l).eval ξ)⟩
/-- Definitional characterization of `centredFluxProj`. -/
theorem centredFluxProj_def (Ftilde : FlowVec → FlowVec → FlowVec) (P : ℕ)
    (UL UR : ℕ → FlowVec) (l : ℕ) : centredFluxProj Ftilde P UL UR l =
      ⟨ensembleAvg (fun ξ ↦ (centredInterfaceFlux Ftilde P UL UR ξ).h * (pcBasis l).eval ξ),
        ensembleAvg (fun ξ ↦ (centredInterfaceFlux Ftilde P UL UR ξ).q * (pcBasis l).eval ξ)⟩ :=
  rfl
@[simp] theorem centredFluxProj_h (Ftilde : FlowVec → FlowVec → FlowVec) (P : ℕ)
    (UL UR : ℕ → FlowVec) (l : ℕ) : (centredFluxProj Ftilde P UL UR l).h =
      ensembleAvg (fun ξ ↦ (centredInterfaceFlux Ftilde P UL UR ξ).h * (pcBasis l).eval ξ) := rfl
@[simp] theorem centredFluxProj_q (Ftilde : FlowVec → FlowVec → FlowVec) (P : ℕ)
    (UL UR : ℕ → FlowVec) (l : ℕ) : (centredFluxProj Ftilde P UL UR l).q =
      ensembleAvg (fun ξ ↦ (centredInterfaceFlux Ftilde P UL UR ξ).q * (pcBasis l).eval ξ) := rfl

/-- `N`-point Gauss–Hermite quadrature projection of `centredInterfaceFlux` onto $\Phi_l$. -/
noncomputable def centredFluxQuadProj (Ftilde : FlowVec → FlowVec → FlowVec) (P N : ℕ)
    (UL UR : ℕ → FlowVec) (l : ℕ) : FlowVec :=
  ⟨gaussHermiteQuad N (fun ξ ↦ (centredInterfaceFlux Ftilde P UL UR ξ).h * (pcBasis l).eval ξ),
    gaussHermiteQuad N (fun ξ ↦ (centredInterfaceFlux Ftilde P UL UR ξ).q * (pcBasis l).eval ξ)⟩
/-- Definitional characterization of `centredFluxQuadProj`. -/
theorem centredFluxQuadProj_def (Ftilde : FlowVec → FlowVec → FlowVec) (P N : ℕ)
    (UL UR : ℕ → FlowVec) (l : ℕ) : centredFluxQuadProj Ftilde P N UL UR l =
      ⟨gaussHermiteQuad N (fun ξ ↦ (centredInterfaceFlux Ftilde P UL UR ξ).h * (pcBasis l).eval ξ),
        gaussHermiteQuad N
          (fun ξ ↦ (centredInterfaceFlux Ftilde P UL UR ξ).q * (pcBasis l).eval ξ)⟩ := rfl
@[simp] theorem centredFluxQuadProj_h (Ftilde : FlowVec → FlowVec → FlowVec) (P N : ℕ)
    (UL UR : ℕ → FlowVec) (l : ℕ) : (centredFluxQuadProj Ftilde P N UL UR l).h =
      gaussHermiteQuad N
        (fun ξ ↦ (centredInterfaceFlux Ftilde P UL UR ξ).h * (pcBasis l).eval ξ) := rfl
@[simp] theorem centredFluxQuadProj_q (Ftilde : FlowVec → FlowVec → FlowVec) (P N : ℕ)
    (UL UR : ℕ → FlowVec) (l : ℕ) : (centredFluxQuadProj Ftilde P N UL UR l).q =
      gaussHermiteQuad N
        (fun ξ ↦ (centredInterfaceFlux Ftilde P UL UR ξ).q * (pcBasis l).eval ξ) := rfl

/-- Centred-difference Galerkin source projection `\eqref{eqn:source-centred}`. -/
noncomputable def centredSourceProj (g dx : ℝ) (P : ℕ) (U_i : ℕ → FlowVec)
    (z_im1 z_ip1 : ℕ → ℝ) (l : ℕ) : FlowVec :=
  ⟨0, -g * ∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1),
    (U_i p).h * ((z_ip1 s - z_im1 s) / (2 * dx)) * pcTriple p s l⟩
/-- Definitional characterization of `centredSourceProj`. -/
theorem centredSourceProj_def (g dx : ℝ) (P : ℕ) (U_i : ℕ → FlowVec)
    (z_im1 z_ip1 : ℕ → ℝ) (l : ℕ) : centredSourceProj g dx P U_i z_im1 z_ip1 l =
      ⟨0, -g * ∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1),
        (U_i p).h * ((z_ip1 s - z_im1 s) / (2 * dx)) * pcTriple p s l⟩ := rfl
@[simp] theorem centredSourceProj_h (g dx : ℝ) (P : ℕ) (U_i : ℕ → FlowVec)
    (z_im1 z_ip1 : ℕ → ℝ) (l : ℕ) : (centredSourceProj g dx P U_i z_im1 z_ip1 l).h = 0 := rfl
@[simp] theorem centredSourceProj_q (g dx : ℝ) (P : ℕ) (U_i : ℕ → FlowVec)
    (z_im1 z_ip1 : ℕ → ℝ) (l : ℕ) : (centredSourceProj g dx P U_i z_im1 z_ip1 l).q =
      -g * ∑ p ∈ range (P + 1), ∑ s ∈ range (P + 1),
        (U_i p).h * ((z_ip1 s - z_im1 s) / (2 * dx)) * pcTriple p s l := rfl

/-- Exact centred-difference stochastic Galerkin evolution step. -/
noncomputable def centredStep (Ftilde : FlowVec → FlowVec → FlowVec) (g dt dx : ℝ) (P : ℕ)
    (U : ℤ → ℕ → FlowVec) (z : ℤ → ℕ → ℝ) (i : ℤ) (l : ℕ) : FlowVec :=
  U i l - (dt / pcNormSq l) • ((dx⁻¹) • (centredFluxProj Ftilde P (U i) (U (i + 1)) l -
    centredFluxProj Ftilde P (U (i - 1)) (U i) l) -
      centredSourceProj g dx P (U i) (z (i - 1)) (z (i + 1)) l)
/-- Definitional characterization of `centredStep`. -/
theorem centredStep_def (Ftilde : FlowVec → FlowVec → FlowVec) (g dt dx : ℝ) (P : ℕ)
    (U : ℤ → ℕ → FlowVec) (z : ℤ → ℕ → ℝ) (i : ℤ) (l : ℕ) :
    centredStep Ftilde g dt dx P U z i l = U i l - (dt / pcNormSq l) •
      ((dx⁻¹) • (centredFluxProj Ftilde P (U i) (U (i + 1)) l -
        centredFluxProj Ftilde P (U (i - 1)) (U i) l) -
        centredSourceProj g dx P (U i) (z (i - 1)) (z (i + 1)) l) := rfl
@[simp] theorem centredStep_h (Ftilde : FlowVec → FlowVec → FlowVec) (g dt dx : ℝ) (P : ℕ)
    (U : ℤ → ℕ → FlowVec) (z : ℤ → ℕ → ℝ) (i : ℤ) (l : ℕ) :
    (centredStep Ftilde g dt dx P U z i l).h = (U i l).h - (dt / pcNormSq l) *
      (dx⁻¹ * ((centredFluxProj Ftilde P (U i) (U (i + 1)) l).h -
        (centredFluxProj Ftilde P (U (i - 1)) (U i) l).h)) := by simp [centredStep_def]
@[simp] theorem centredStep_q (Ftilde : FlowVec → FlowVec → FlowVec) (g dt dx : ℝ) (P : ℕ)
    (U : ℤ → ℕ → FlowVec) (z : ℤ → ℕ → ℝ) (i : ℤ) (l : ℕ) :
    (centredStep Ftilde g dt dx P U z i l).q = (U i l).q - (dt / pcNormSq l) *
      (dx⁻¹ * ((centredFluxProj Ftilde P (U i) (U (i + 1)) l).q -
        (centredFluxProj Ftilde P (U (i - 1)) (U i) l).q) -
        (centredSourceProj g dx P (U i) (z (i - 1)) (z (i + 1)) l).q) := by
  simp [centredStep_def]

/-- Quadrature-based centred-difference stochastic Galerkin evolution step. -/
noncomputable def centredQuadStep (Ftilde : FlowVec → FlowVec → FlowVec) (g dt dx : ℝ) (P N : ℕ)
    (U : ℤ → ℕ → FlowVec) (z : ℤ → ℕ → ℝ) (i : ℤ) (l : ℕ) : FlowVec :=
  U i l - (dt / pcNormSq l) • ((dx⁻¹) • (centredFluxQuadProj Ftilde P N (U i) (U (i + 1)) l -
    centredFluxQuadProj Ftilde P N (U (i - 1)) (U i) l) -
      centredSourceProj g dx P (U i) (z (i - 1)) (z (i + 1)) l)
/-- Definitional characterization of `centredQuadStep`. -/
theorem centredQuadStep_def (Ftilde : FlowVec → FlowVec → FlowVec) (g dt dx : ℝ) (P N : ℕ)
    (U : ℤ → ℕ → FlowVec) (z : ℤ → ℕ → ℝ) (i : ℤ) (l : ℕ) :
    centredQuadStep Ftilde g dt dx P N U z i l = U i l - (dt / pcNormSq l) •
      ((dx⁻¹) • (centredFluxQuadProj Ftilde P N (U i) (U (i + 1)) l -
        centredFluxQuadProj Ftilde P N (U (i - 1)) (U i) l) -
        centredSourceProj g dx P (U i) (z (i - 1)) (z (i + 1)) l) := rfl
@[simp] theorem centredQuadStep_h (Ftilde : FlowVec → FlowVec → FlowVec) (g dt dx : ℝ) (P N : ℕ)
    (U : ℤ → ℕ → FlowVec) (z : ℤ → ℕ → ℝ) (i : ℤ) (l : ℕ) :
    (centredQuadStep Ftilde g dt dx P N U z i l).h = (U i l).h - (dt / pcNormSq l) *
      (dx⁻¹ * ((centredFluxQuadProj Ftilde P N (U i) (U (i + 1)) l).h -
        (centredFluxQuadProj Ftilde P N (U (i - 1)) (U i) l).h)) := by
  simp [centredQuadStep_def]
@[simp] theorem centredQuadStep_q (Ftilde : FlowVec → FlowVec → FlowVec) (g dt dx : ℝ) (P N : ℕ)
    (U : ℤ → ℕ → FlowVec) (z : ℤ → ℕ → ℝ) (i : ℤ) (l : ℕ) :
    (centredQuadStep Ftilde g dt dx P N U z i l).q = (U i l).q - (dt / pcNormSq l) *
      (dx⁻¹ * ((centredFluxQuadProj Ftilde P N (U i) (U (i + 1)) l).q -
        (centredFluxQuadProj Ftilde P N (U (i - 1)) (U i) l).q) -
        (centredSourceProj g dx P (U i) (z (i - 1)) (z (i + 1)) l).q) := by
  simp [centredQuadStep_def]

private lemma roeFlux_zero_discharge_q (g hL hR : ℝ) :
    (roeFlux g ⟨hL, 0⟩ ⟨hR, 0⟩).q = g * (hL ^ 2 + hR ^ 2) / 4 := by
  have hv0 : roeVelocity ⟨hL, 0⟩ ⟨hR, 0⟩ = 0 := by simp [roeVelocity_def]
  rcases eq_or_ne (Real.sqrt (g * ((hL + hR) / 2))) 0 with hc | hc
  · simp only [roeFlux_def, hv0, roeSoundSpeed_def, hc, abs_zero, zero_mul, zero_smul, add_zero,
      sub_zero, physicalFlux_q, FlowVec.sub_q, FlowVec.smul_q, FlowVec.add_q, FlowVec.zero_q,
      zero_pow (by decide : 2 ≠ 0), zero_div]; ring
  · simp only [roeFlux_def, hv0, roeSoundSpeed_def, zero_sub, zero_add, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _), physicalFlux_q, FlowVec.sub_q, FlowVec.smul_q,
      FlowVec.add_q, zero_pow (by decide : 2 ≠ 0), zero_div, zero_add]; field_simp [hc]; ring

private lemma sech_sq_test1_tail (j : ℤ) (hj : j = 79 ∨ j = 80 ∨ j = 81) :
    sech (Real.pi * test1CellCenter j / 10) ^ 2 < 1 / 1000 := by
  refine (sech_sq_lt_of_gt_twenty_eight ?_).trans (by norm_num)
  rcases hj with rfl | rfl | rfl <;> rw [test1CellCenter_eval] <;> norm_num

private lemma centred_roe_momentum_residual_pos {g : ℝ} (hg : 0 < g) :
    let z₁ := fun j ↦ test1BedPcCoeff 10 (3 / 5) (3 / 10) (test1CellCenter j)
    let U₀ := fun j ↦ pcLakeState (3 / 2) (z₁ j)
    0 < ((centredFluxProj (roeFlux g) 3 (U₀ 80) (U₀ 81) 0).q -
        (centredFluxProj (roeFlux g) 3 (U₀ 79) (U₀ 80) 0).q) -
      (centredSourceProj g 1 3 (U₀ 80) (z₁ 79) (z₁ 81) 0).q ∧
    (centredFluxQuadProj (roeFlux g) 3 4 (U₀ 80) (U₀ 81) 0).q -
        (centredFluxQuadProj (roeFlux g) 3 4 (U₀ 79) (U₀ 80) 0).q =
      (centredFluxProj (roeFlux g) 3 (U₀ 80) (U₀ 81) 0).q -
        (centredFluxProj (roeFlux g) 3 (U₀ 79) (U₀ 80) 0).q := by
  intro z₁ U₀
  let hc (j : ℤ) (p : ℕ) : ℝ := (U₀ j p).h
  have hflux_eq (j : ℤ) : (centredFluxProj (roeFlux g) 3 (U₀ j) (U₀ (j + 1)) 0).q =
      (g / 4) * (ensembleAvg (fun ξ ↦ pcEval 3 (hc j) ξ ^ 2) +
        ensembleAvg (fun ξ ↦ pcEval 3 (hc (j + 1)) ξ ^ 2)) ∧
      (centredFluxQuadProj (roeFlux g) 3 4 (U₀ j) (U₀ (j + 1)) 0).q =
        (centredFluxProj (roeFlux g) 3 (U₀ j) (U₀ (j + 1)) 0).q := by
    have hfun : ∀ ξ, (centredInterfaceFlux (roeFlux g) 3 (U₀ j) (U₀ (j + 1)) ξ).q *
          (pcBasis 0).eval ξ =
        (g / 4) * (pcEval 3 (hc j) ξ ^ 2 + pcEval 3 (hc (j + 1)) ξ ^ 2) := fun ξ ↦ by
      rw [centredInterfaceFlux_def, pcFlowEval_pcLakeState, pcFlowEval_pcLakeState, lakeState_def,
        lakeState_def, roeFlux_zero_discharge_q, eval_pcBasis_zero, mul_one]
      have hev (m : ℤ) : 3 / 2 - pcEval 3 (z₁ m) ξ = pcEval 3 (hc m) ξ := by
        rw [← pcEval_initLakeDepthPcCoeff 3 (3 / 2) (z₁ m) ξ]
        exact congrArg (fun f ↦ pcEval 3 f ξ) (funext fun p ↦ (pcLakeState_h (3 / 2) (z₁ m) p).symm)
      rw [hev j, hev (j + 1)]; ring
    have hnat (m : ℤ) : (pcPoly 3 (hc m) ^ 2).degree ≤ (6 : ℕ) :=
      Polynomial.degree_le_natDegree.trans <| Nat.cast_le.mpr <|
        Polynomial.natDegree_pow_le.trans
          (by simpa using Nat.mul_le_mul_left 2 (natDegree_pcPoly_le 3 (hc m)))
    have hQdeg : (Polynomial.C (g / 4) * (pcPoly 3 (hc j) ^ 2 +
        pcPoly 3 (hc (j + 1)) ^ 2)).degree < (2 * 4 : ℕ) := (Polynomial.degree_mul_le _ _).trans_lt
      ((add_le_add Polynomial.degree_C_le ((Polynomial.degree_add_le _ _).trans
        (max_le (hnat j) (hnat (j + 1))))).trans_lt (by norm_num))
    have hQeval : ∀ ξ, (Polynomial.C (g / 4) * (pcPoly 3 (hc j) ^ 2 +
        pcPoly 3 (hc (j + 1)) ^ 2)).eval ξ =
        (centredInterfaceFlux (roeFlux g) 3 (U₀ j) (U₀ (j + 1)) ξ).q * (pcBasis 0).eval ξ :=
      fun ξ ↦ by simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_pow, eval_pcPoly, hfun]
    refine ⟨?_, by rw [centredFluxQuadProj_q, centredFluxProj_q, ← funext hQeval,
        gaussHermiteQuad_exact hQdeg]⟩
    rw [centredFluxProj_q, funext hfun, ensembleAvg_const_mul, ensembleAvg_add]
    · exact (integrable_eval_gaussianReal (pcPoly 3 (hc j) ^ 2)).congr
        (Filter.Eventually.of_forall fun ξ ↦ by simp)
    · exact (integrable_eval_gaussianReal (pcPoly 3 (hc (j + 1)) ^ 2)).congr
        (Filter.Eventually.of_forall fun ξ ↦ by simp)
  have hsq_eval (j : ℤ) : ensembleAvg (fun ξ ↦ pcEval 3 (hc j) ξ ^ 2) =
      hc j 0 ^ 2 + hc j 1 ^ 2 := by
    have h := ensembleAvg_pcEval_mul_pcEval_mul_pcBasis 3 (hc j) (hc j) 0
    simp only [eval_pcBasis_zero, mul_one, ← sq, pcTriple_zero_right] at h
    rw [h, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
    have h2 : hc j 2 = 0 := by simp [hc, U₀, z₁]
    have h3 : hc j 3 = 0 := by simp [hc, U₀, z₁]
    simp [h2, h3, sq, pcNormSq_eq_factorial]
  have hsrc : (centredSourceProj g 1 3 (U₀ 80) (z₁ 79) (z₁ 81) 0).q =
      -(g / 2) * (hc 80 0 * (z₁ 81 0 - z₁ 79 0) + hc 80 1 * (z₁ 81 1 - z₁ 79 1)) := by
    rw [centredSourceProj_q]
    have hz2 : ∀ j, z₁ j 2 = 0 := fun j ↦ test1BedPcCoeff_of_two_le (by decide) _ _ _ _
    have hz3 : ∀ j, z₁ j 3 = 0 := fun j ↦ test1BedPcCoeff_of_two_le (by decide) _ _ _ _
    rw [show ∑ p ∈ range 4, ∑ s ∈ range 4,
          (U₀ 80 p).h * ((z₁ 81 s - z₁ 79 s) / (2 * 1)) * pcTriple p s 0 =
        (hc 80 0 * (z₁ 81 0 - z₁ 79 0) + hc 80 1 * (z₁ 81 1 - z₁ 79 1)) / 2 by
      simp [sum_range_succ, pcTriple_zero_right, pcNormSq_eq_factorial, hc, hz2, hz3]; ring]; ring
  have hq80 := hflux_eq 80; have hq79 := hflux_eq 79
  rw [show (80 : ℤ) + 1 = 81 by norm_num] at hq80; rw [show (79 : ℤ) + 1 = 80 by norm_num] at hq79
  rw [hq80.2, hq79.2, hq80.1, hq79.1, hsq_eval 81, hsq_eval 80, hsq_eval 79, hsrc]
  have h79_0 : z₁ 79 0 = (3 / 5) * sech (Real.pi * test1CellCenter 79 / 10) ^ 2 := by
    simp only [z₁, test1BedPcCoeff_zero, humpBed_def]
    rw [rectBump_of_not_mem (3 / 5) (by rw [test1CellCenter_eval]; norm_num), add_zero]
  have h80_0 : z₁ 80 0 = (3 / 5) * sech (Real.pi * test1CellCenter 80 / 10) ^ 2 := by
    simp [z₁, humpBed_def]
  have h81_0 : z₁ 81 0 = (3 / 5) * sech (Real.pi * test1CellCenter 81 / 10) ^ 2 + 3 / 5 := by
    simp [z₁, humpBed_def]
  have h_1 (j : ℤ) : z₁ j 1 = (3 / 10) * sech (Real.pi * test1CellCenter j / 10) ^ 2 := by
    simp [z₁, bedStdDev_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10)]
  have hnum_pos : 0 < ((hc 81 0 ^ 2 + hc 81 1 ^ 2) - (hc 79 0 ^ 2 + hc 79 1 ^ 2)) / 4 +
      (hc 80 0 * (z₁ 81 0 - z₁ 79 0) + hc 80 1 * (z₁ 81 1 - z₁ 79 1)) / 2 := by
    simp only [hc, U₀, pcLakeState_h, initLakeDepthPcCoeff_zero,
      initLakeDepthPcCoeff_of_pos Nat.one_pos, h79_0, h80_0, h81_0, h_1]
    nlinarith [sech_sq_test1_tail 79 (Or.inl rfl),
      sech_sq_test1_tail 80 (Or.inr (Or.inl rfl)), sech_sq_test1_tail 81 (Or.inr (Or.inr rfl)),
      sq_nonneg (sech (Real.pi * test1CellCenter 79 / 10)),
      sq_nonneg (sech (Real.pi * test1CellCenter 80 / 10)),
      sq_nonneg (sech (Real.pi * test1CellCenter 81 / 10))]
  rw [show (g / 4 * ((hc 80 0 ^ 2 + hc 80 1 ^ 2) + (hc 81 0 ^ 2 + hc 81 1 ^ 2)) -
      g / 4 * ((hc 79 0 ^ 2 + hc 79 1 ^ 2) + (hc 80 0 ^ 2 + hc 80 1 ^ 2))) -
      -(g / 2) * (hc 80 0 * (z₁ 81 0 - z₁ 79 0) + hc 80 1 * (z₁ 81 1 - z₁ 79 1)) =
      g * (((hc 81 0 ^ 2 + hc 81 1 ^ 2) - (hc 79 0 ^ 2 + hc 79 1 ^ 2)) / 4 +
        (hc 80 0 * (z₁ 81 0 - z₁ 79 0) + hc 80 1 * (z₁ 81 1 - z₁ 79 1)) / 2) by ring]
  exact ⟨mul_pos hg hnum_pos, rfl⟩

private lemma centred_roe_mass_flux_lt {g : ℝ} (hg : 0 < g) (k : Fin 4) :
    let z₁ := fun j ↦ test1BedPcCoeff 10 (3 / 5) (3 / 10) (test1CellCenter j)
    let U₀ := fun j ↦ pcLakeState (3 / 2) (z₁ j)
    (centredInterfaceFlux (roeFlux g) 3 (U₀ 79) (U₀ 80) (gaussHermiteNode 4 k)).h <
      (centredInterfaceFlux (roeFlux g) 3 (U₀ 80) (U₀ 81) (gaussHermiteNode 4 k)).h := by
  intro z₁ U₀
  set ξ := gaussHermiteNode 4 k
  set h79 := pcEval 3 (initLakeDepthPcCoeff (3 / 2) (z₁ 79)) ξ
  set h80 := pcEval 3 (initLakeDepthPcCoeff (3 / 2) (z₁ 80)) ξ
  set h81 := pcEval 3 (initLakeDepthPcCoeff (3 / 2) (z₁ 81)) ξ
  have hev (j : ℤ) : pcFlowEval 3 (U₀ j) ξ =
      ⟨pcEval 3 (initLakeDepthPcCoeff (3 / 2) (z₁ j)) ξ, 0⟩ := by
    rw [pcFlowEval_pcLakeState, lakeState_def, pcEval_initLakeDepthPcCoeff]
  rw [centredInterfaceFlux_def, centredInterfaceFlux_def, hev 79, hev 80, hev 81,
    roeFlux_zero_discharge hg (pos_initLakeDepth_test1Bed_four (test1CellCenter 79) k)
      (pos_initLakeDepth_test1Bed_four (test1CellCenter 80) k),
    roeFlux_zero_discharge hg (pos_initLakeDepth_test1Bed_four (test1CellCenter 80) k)
      (pos_initLakeDepth_test1Bed_four (test1CellCenter 81) k)]
  dsimp only
  have hξ := abs_lt.mp (abs_gaussHermiteNode_four_lt_three k)
  have hbnd (j : ℤ) (hj : j = 79 ∨ j = 80 ∨ j = 81) :
      |gaussianAmplitude (3 / 5) (3 / 10) ξ * sech (Real.pi * test1CellCenter j / 10) ^ 2| <
        1 / 500 := by
    have ha : |gaussianAmplitude (3 / 5) (3 / 10) ξ| < 3 / 2 := by
      rw [gaussianAmplitude_def, abs_lt]; constructor <;> linarith
    have hs := sech_sq_test1_tail j hj
    rw [abs_mul, abs_of_nonneg (sq_nonneg (sech (Real.pi * test1CellCenter j / 10)))]
    nlinarith [abs_nonneg (gaussianAmplitude (3 / 5) (3 / 10) ξ),
      sq_nonneg (sech (Real.pi * test1CellCenter j / 10))]
  have hnonrect (j : ℤ) (hj : j = 79 ∨ j = 80) :
      |pcEval 3 (initLakeDepthPcCoeff (3 / 2) (z₁ j)) ξ - 3 / 2| < 1 / 500 := by
    rw [pcEval_initLakeDepthPcCoeff, pcEval_test1BedPcCoeff (by decide : 1 ≤ 3) (by norm_num),
      test1Bed_def, rectBump_of_not_mem (3 / 5) (by
        rcases hj with rfl | rfl <;> rw [test1CellCenter_eval] <;> norm_num),
      humpBed_def, add_zero]
    simpa [sub_eq_add_neg, abs_neg] using hbnd j (by rcases hj with rfl | rfl <;> simp)
  have h79_i := abs_lt.mp (hnonrect 79 (Or.inl rfl))
  have h80_i := abs_lt.mp (hnonrect 80 (Or.inr rfl))
  have h81_i := abs_lt.mp <| show |h81 - 9 / 10| < 1 / 500 from by
    rw [show h81 = pcEval 3 (initLakeDepthPcCoeff (3 / 2) (z₁ 81)) ξ from rfl,
      pcEval_initLakeDepthPcCoeff, pcEval_test1BedPcCoeff (by decide : 1 ≤ 3) (by norm_num),
      test1Bed_def, rectBump_test1CellCenter_81, humpBed_def,
      show 3 / 2 - (gaussianAmplitude (3 / 5) (3 / 10) ξ *
        sech (Real.pi * test1CellCenter 81 / 10) ^ 2 + 3 / 5) - 9 / 10 =
        -(gaussianAmplitude (3 / 5) (3 / 10) ξ * sech (Real.pi * test1CellCenter 81 / 10) ^ 2) by
        ring, abs_neg]
    exact hbnd 81 (Or.inr (Or.inr rfl))
  have hdiffL : |h80 - h79| < 1 / 250 := by rw [abs_lt]; constructor <;> linarith
  have hdiffR : (1 / 2 : ℝ) < h80 - h81 := by linarith
  have hcL_lt : Real.sqrt (g * ((h79 + h80) / 2)) < 2 * Real.sqrt (g / 2) := by
    rw [show 2 * Real.sqrt (g / 2) = Real.sqrt (4 * (g / 2)) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (mul_nonneg hg.le (div_nonneg (add_nonneg
      (pos_initLakeDepth_test1Bed_four (test1CellCenter 79) k).le
      (pos_initLakeDepth_test1Bed_four (test1CellCenter 80) k).le) (by norm_num))) (by nlinarith)
  have hcR_gt : Real.sqrt (g / 2) < Real.sqrt (g * ((h80 + h81) / 2)) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hL_ub : -(1 / 2) * Real.sqrt (g * ((h79 + h80) / 2)) * (h80 - h79) <
      (1 / 250) * Real.sqrt (g / 2) := by
    have habs : |-(1 / 2) * Real.sqrt (g * ((h79 + h80) / 2)) * (h80 - h79)| <
        (1 / 2) * (2 * Real.sqrt (g / 2)) * (1 / 250) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_lt_mul' (mul_le_mul_of_nonneg_left hcL_lt.le (by norm_num)) hdiffL
        (abs_nonneg _) (by positivity)
    linarith [(abs_lt.mp habs).2]
  have hR_lb : (1 / 4) * Real.sqrt (g / 2) <
      -(1 / 2) * Real.sqrt (g * ((h80 + h81) / 2)) * (h81 - h80) := by
    rw [show -(1 / 2) * Real.sqrt (g * ((h80 + h81) / 2)) * (h81 - h80) =
        (1 / 2) * Real.sqrt (g * ((h80 + h81) / 2)) * (h80 - h81) by ring]
    linarith [mul_lt_mul (mul_lt_mul_of_pos_left hcR_gt (by norm_num : (0 : ℝ) < 1 / 2))
      hdiffR.le (by norm_num : (0 : ℝ) < 1 / 2) (by positivity)]
  have hg2 : 0 < Real.sqrt (g / 2) := Real.sqrt_pos.mpr (by positivity)
  linarith

/-- **Failure of well-balancing for the centred-difference Roe scheme** (`lakeAtRest.tex`, lines
21–59): a single step from the Test 1 lake-at-rest state at `i = 80` creates spurious discharge
(`centredStep` and `centredQuadStep`) and free-surface perturbations (`centredQuadStep`). -/
theorem test1_centred_failure_of_wellBalancing {g dt : ℝ} (hg : 0 < g) (hdt : 0 < dt) :
    let z₁ := fun j ↦ test1BedPcCoeff 10 (3 / 5) (3 / 10) (test1CellCenter j)
    let U₀ := fun j ↦ pcLakeState (3 / 2) (z₁ j)
    (centredStep (roeFlux g) g dt 1 3 U₀ z₁ 80 0).q ≠ 0 ∧
      (centredQuadStep (roeFlux g) g dt 1 3 4 U₀ z₁ 80 0).q ≠ 0 ∧
      (centredQuadStep (roeFlux g) g dt 1 3 4 U₀ z₁ 80 0).h ≠ (U₀ 80 0).h := by
  intro z₁ U₀
  obtain ⟨hres_pos, hquad_eq⟩ := centred_roe_momentum_residual_pos hg
  have hq0 : (U₀ 80 0).q = 0 := by simp [U₀]
  have hstep80 : (80 : ℤ) + 1 = 81 ∧ (80 : ℤ) - 1 = 79 := by norm_num
  have hq_exact : (centredStep (roeFlux g) g dt 1 3 U₀ z₁ 80 0).q < 0 := by
    rw [centredStep_q, hstep80.1, hstep80.2, pcNormSq_zero, div_one, inv_one, one_mul, hq0,
      zero_sub]; nlinarith
  have hq_quad : (centredQuadStep (roeFlux g) g dt 1 3 4 U₀ z₁ 80 0).q < 0 := by
    rw [centredQuadStep_q, hstep80.1, hstep80.2, pcNormSq_zero, div_one, inv_one, one_mul, hq0,
      zero_sub]; nlinarith
  have hflux_h_lt : (centredFluxQuadProj (roeFlux g) 3 4 (U₀ 79) (U₀ 80) 0).h <
      (centredFluxQuadProj (roeFlux g) 3 4 (U₀ 80) (U₀ 81) 0).h := by
    simp only [centredFluxQuadProj_h, gaussHermiteQuad_def, eval_pcBasis_zero, mul_one]
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨0, Finset.mem_univ _, ?_⟩
    · have hw := mul_pos (gaussHermiteWeight_pos 4 k) (gaussianWeight_pos (gaussHermiteNode 4 k))
      nlinarith [(centred_roe_mass_flux_lt hg k).le]
    · have hw := mul_pos (gaussHermiteWeight_pos 4 0) (gaussianWeight_pos (gaussHermiteNode 4 0))
      nlinarith [centred_roe_mass_flux_lt hg 0]
  have hh_lt : (centredQuadStep (roeFlux g) g dt 1 3 4 U₀ z₁ 80 0).h < (U₀ 80 0).h := by
    rw [centredQuadStep_h, hstep80.1, hstep80.2, pcNormSq_zero, div_one, inv_one, one_mul]
    nlinarith
  exact ⟨hq_exact.ne, hq_quad.ne, hh_lt.ne⟩

/-! ### 3. Gaussian Tail Negativity and Basis-Order Positivity Limitation -/

private lemma pcEval_initLakeDepth_of_affine {P : ℕ} (hP : 1 ≤ P) {zCoeff : ℕ → ℝ}
    (hz : ∀ p, 2 ≤ p → p ≤ P → zCoeff p = 0) (η₀ ξ : ℝ) :
    pcEval P (initLakeDepthPcCoeff η₀ zCoeff) ξ = η₀ - (zCoeff 0 + zCoeff 1 * ξ) := by
  rw [pcEval_initLakeDepthPcCoeff, pcEval_def]
  have hsplit : range (P + 1) = insert 0 (insert 1 (Icc 2 P)) := by
    ext p; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsplit, sum_insert (by simp), sum_insert (by simp), eval_pcBasis_zero, eval_pcBasis_one,
    mul_one, sum_eq_zero (fun p hp ↦ by rw [mem_Icc] at hp; rw [hz p hp.1 hp.2, zero_mul]),
    add_zero]

/-- Positive Gaussian tail probability of negative water depth (`lakeAtRest.tex`, lines 60–61)
for any affine chaos bed (`zCoeff p = 0` for `2 ≤ p ≤ P`) with `0 < zCoeff 1` and `1 ≤ P`. -/
theorem gaussianReal_pcEval_initLakeDepth_neg_pos {P : ℕ} (hP : 1 ≤ P) (η₀ : ℝ)
    {zCoeff : ℕ → ℝ} (hz1 : 0 < zCoeff 1) (hz_aff : ∀ p, 2 ≤ p → p ≤ P → zCoeff p = 0) :
    0 < (ProbabilityTheory.gaussianReal 0 1)
      {ξ : ℝ | pcEval P (initLakeDepthPcCoeff η₀ zCoeff) ξ < 0} := by
  have hev : {ξ : ℝ | pcEval P (initLakeDepthPcCoeff η₀ zCoeff) ξ < 0} =
      Set.Ioi ((η₀ - zCoeff 0) / zCoeff 1) := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, pcEval_initLakeDepth_of_affine hP hz_aff]
    rw [div_lt_iff₀ hz1]; constructor <;> intro h <;> linarith
  have hpre : Real.toEReal ⁻¹' Set.Ioo (((η₀ - zCoeff 0) / zCoeff 1 : ℝ) : EReal) ⊤ =
      Set.Ioi ((η₀ - zCoeff 0) / zCoeff 1) := by ext ξ; simp
  rw [hev, ← hpre]
  exact TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero (EReal.coe_lt_top _)

/-- Positive Gaussian tail probability of negative depth on the composite Test 1 bed. -/
theorem gaussianReal_test1Bed_initLakeDepth_neg_pos {P : ℕ} (hP : 1 ≤ P) (η₀ x : ℝ) :
    0 < (ProbabilityTheory.gaussianReal 0 1) {ξ : ℝ |
      pcEval P (initLakeDepthPcCoeff η₀ (test1BedPcCoeff 10 (3 / 5) (3 / 10) x)) ξ < 0} :=
  gaussianReal_pcEval_initLakeDepth_neg_pos hP η₀
    (by rw [test1BedPcCoeff_one]; exact bedStdDev_pos (by norm_num) 10 x)
    (fun p hp _ ↦ test1BedPcCoeff_of_two_le hp _ _ _ _)

/-- Positive Gaussian tail probability of negative depth on the smooth Test 1/2 hump bed. -/
theorem gaussianReal_humpBed_initLakeDepth_neg_pos {P : ℕ} (hP : 1 ≤ P) (η₀ x : ℝ) :
    0 < (ProbabilityTheory.gaussianReal 0 1) {ξ : ℝ |
      pcEval P (initLakeDepthPcCoeff η₀ (humpBedPcCoeff 10 (3 / 5) (3 / 10) x)) ξ < 0} :=
  gaussianReal_pcEval_initLakeDepth_neg_pos hP η₀
    (by rw [humpBedPcCoeff_one]; exact bedStdDev_pos (by norm_num) 10 x)
    (fun p hp _ ↦ humpBedPcCoeff_of_two_le hp _ _ _ _)

/-- General Gauss–Hermite basis-order / parameter crash theorem (`lakeAtRest.tex`, lines 62–65). -/
theorem exists_gaussHermiteNode_neg_initLakeDepth {P : ℕ} (hP : 1 ≤ P) (η₀ : ℝ)
    {zCoeff : ℕ → ℝ} (hz1 : 0 < zCoeff 1) (hz_aff : ∀ p, 2 ≤ p → p ≤ P → zCoeff p = 0)
    (hlt : (η₀ - zCoeff 0) / zCoeff 1 < Real.sqrt P) :
    ∃ k : Fin (P + 1),
      pcEval P (initLakeDepthPcCoeff η₀ zCoeff) (gaussHermiteNode (P + 1) k) < 0 := by
  refine ⟨⟨P, Nat.lt_succ_self P⟩, ?_⟩
  have hroot_ge : Real.sqrt P ≤ gaussHermiteNode (P + 1) ⟨P, Nat.lt_succ_self P⟩ := by
    simpa [gaussHermiteNode_def, Polynomial.probabilistsHermiteLargestZero_def] using
      sqrt_sub_one_le_probabilistsHermiteLargestZero (Nat.succ_pos P)
  have hgt : _ := lt_of_lt_of_le hlt hroot_ge
  rw [pcEval_initLakeDepth_of_affine hP hz_aff, div_lt_iff₀ hz1] at *; linarith

/-- Squared-threshold crash corollary (`((η₀ - z₀) / z₁)^2 < P`). -/
theorem exists_gaussHermiteNode_neg_initLakeDepth_of_sq_lt {P : ℕ} (hP : 1 ≤ P) (η₀ : ℝ)
    {zCoeff : ℕ → ℝ} (hz1 : 0 < zCoeff 1) (hz_aff : ∀ p, 2 ≤ p → p ≤ P → zCoeff p = 0)
    (hnonneg : 0 ≤ η₀ - zCoeff 0) (hsq : ((η₀ - zCoeff 0) / zCoeff 1) ^ 2 < P) :
    ∃ k : Fin (P + 1),
      pcEval P (initLakeDepthPcCoeff η₀ zCoeff) (gaussHermiteNode (P + 1) k) < 0 :=
  exists_gaussHermiteNode_neg_initLakeDepth hP η₀ hz1 hz_aff
    ((Real.lt_sqrt (div_nonneg hnonneg hz1.le)).mpr hsq)

private lemma eval_pcBasis_six (ξ : ℝ) :
    (pcBasis 6).eval ξ = ξ ^ 6 - 15 * ξ ^ 4 + 45 * ξ ^ 2 - 15 := by
  have h3 := eval_pcBasis_three ξ; have h4 := eval_pcBasis_four ξ
  rw [eval_pcBasis] at h3 h4 ⊢
  have h5 : Polynomial.aeval ξ (Polynomial.hermite 5) = ξ ^ 5 - 10 * ξ ^ 3 + 15 * ξ := by
    rw [Polynomial.hermite_add_two 3, map_sub, map_mul, Polynomial.aeval_X, h4, map_nsmul, h3,
      nsmul_eq_mul]; ring
  rw [Polynomial.hermite_add_two 4, map_sub, map_mul, Polynomial.aeval_X, h5, map_nsmul, h4,
    nsmul_eq_mul]; ring

/-- Strict lower bound `3 < ξ_max^(6)` on the largest root of $\Phi_6$. -/
theorem three_lt_probabilistsHermiteLargestZero_six :
    3 < Polynomial.probabilistsHermiteLargestZero 6 (Nat.succ_pos 5) := by
  have hev3 : (TauCeti.hermiteℝ 6).eval 3 = -96 := by rw [← pcBasis_def, eval_pcBasis_six]; norm_num
  have hev4 : (TauCeti.hermiteℝ 6).eval 4 = 961 := by rw [← pcBasis_def, eval_pcBasis_six]; norm_num
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4)
    (TauCeti.hermiteℝ 6).continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
  dsimp only at hr0
  have hne3 : r ≠ 3 := fun h ↦ by rw [h, hev3] at hr0; norm_num at hr0
  obtain ⟨k, hk⟩ := (Polynomial.mem_roots_hermiteℝ_iff_exists_probabilistsHermiteZero 6).mp <|
    (Polynomial.mem_roots (Polynomial.hermiteℝ_ne_zero 6)).mpr hr0
  exact (lt_of_le_of_ne hrIcc.1 hne3.symm).trans_le
    (hk ▸ Polynomial.probabilistsHermiteZero_le_largest (Nat.succ_pos 5) k)

/-- For every $P \ge 5$, the largest `(P + 1)`-point Gauss–Hermite node exceeds `3`. -/
theorem three_lt_probabilistsHermiteLargestZero_succ {P : ℕ} (hP : 5 ≤ P) :
    3 < Polynomial.probabilistsHermiteLargestZero (P + 1) (Nat.succ_pos P) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hP; clear hP
  induction m with
  | zero => simpa using three_lt_probabilistsHermiteLargestZero_six
  | succ k ih =>
    exact ih.trans (Polynomial.probabilistsHermiteLargestZero_lt_succ (Nat.succ_pos (k + 5)))

/-- **Sharp crest crash at $P \ge 5$** on the smooth hump bed (`lakeAtRest.tex`, lines 62–65). -/
theorem humpBed_crest_neg_depth_of_five_le {P : ℕ} (hP : 5 ≤ P) :
    ∃ k : Fin (P + 1),
      pcEval P (initLakeDepthPcCoeff (3 / 2) (humpBedPcCoeff 10 (3 / 5) (3 / 10) 0))
        (gaussHermiteNode (P + 1) k) < 0 := by
  refine ⟨⟨P, Nat.lt_succ_self P⟩, ?_⟩
  have hgt3 : 3 < gaussHermiteNode (P + 1) ⟨P, Nat.lt_succ_self P⟩ := by
    simpa [gaussHermiteNode_def, Polynomial.probabilistsHermiteLargestZero_def] using
      three_lt_probabilistsHermiteLargestZero_succ hP
  rw [pcEval_initLakeDepth_of_affine (by omega : 1 ≤ P)
    (fun p hp _ ↦ humpBedPcCoeff_of_two_le hp 10 (3 / 5) (3 / 10) 0),
    humpBedPcCoeff_zero, humpBedPcCoeff_one, humpBed_zero_x, bedStdDev_zero_x,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10)]; linarith

/-- **Sharp crest crash at $P \ge 5$** on the composite Test 1 bed at $x = 0$. -/
theorem test1Bed_crest_neg_depth_of_five_le {P : ℕ} (hP : 5 ≤ P) :
    ∃ k : Fin (P + 1),
      pcEval P (initLakeDepthPcCoeff (3 / 2) (test1BedPcCoeff 10 (3 / 5) (3 / 10) 0))
        (gaussHermiteNode (P + 1) k) < 0 := by
  have heq : test1BedPcCoeff 10 (3 / 5) (3 / 10) 0 = humpBedPcCoeff 10 (3 / 5) (3 / 10) 0 := by
    ext p; rcases p with _ | _ | p
    · rw [test1BedPcCoeff_zero, humpBedPcCoeff_zero, rectBump_of_not_mem (3 / 5) (by norm_num),
        add_zero]
    · rw [test1BedPcCoeff_one, humpBedPcCoeff_one]
    · rw [test1BedPcCoeff_of_two_le (by omega), humpBedPcCoeff_of_two_le (by omega)]
  rw [heq]; exact humpBed_crest_neg_depth_of_five_le hP

/-! ### 4. Test 2 Critical Steady State, Convergence Metric, Regime Split, and Complexity -/

/-- Mean-depth $L^2$ convergence difference `\eqref{eqn:convergence}` across cells $1, \dots, M$. -/
noncomputable def meanDepthL2Diff (M : ℕ) (U_curr U_prev : ℤ → ℕ → FlowVec) : ℝ :=
  Real.sqrt (∑ i ∈ Icc (1 : ℤ) M, ((U_curr i 0).h - (U_prev i 0).h) ^ 2)
/-- Definitional characterization of `meanDepthL2Diff`. -/
theorem meanDepthL2Diff_def (M : ℕ) (U_curr U_prev : ℤ → ℕ → FlowVec) :
    meanDepthL2Diff M U_curr U_prev =
      Real.sqrt (∑ i ∈ Icc (1 : ℤ) M, ((U_curr i 0).h - (U_prev i 0).h) ^ 2) := rfl
/-- Nonnegativity of `meanDepthL2Diff`. -/
theorem meanDepthL2Diff_nonneg (M : ℕ) (U_curr U_prev : ℤ → ℕ → FlowVec) :
    0 ≤ meanDepthL2Diff M U_curr U_prev := Real.sqrt_nonneg _
@[simp] theorem meanDepthL2Diff_self (M : ℕ) (U : ℤ → ℕ → FlowVec) :
    meanDepthL2Diff M U U = 0 := by simp [meanDepthL2Diff_def]
/-- Symmetry of `meanDepthL2Diff`. -/
theorem meanDepthL2Diff_comm (M : ℕ) (U_curr U_prev : ℤ → ℕ → FlowVec) :
    meanDepthL2Diff M U_curr U_prev = meanDepthL2Diff M U_prev U_curr := by
  rw [meanDepthL2Diff_def, meanDepthL2Diff_def]; congr 1; exact sum_congr rfl fun _ _ ↦ by ring
/-- Characterization of zero mean-depth `L²` convergence difference. -/
theorem meanDepthL2Diff_eq_zero_iff (M : ℕ) (U_curr U_prev : ℤ → ℕ → FlowVec) :
    meanDepthL2Diff M U_curr U_prev = 0 ↔
      ∀ i ∈ Icc (1 : ℤ) M, (U_curr i 0).h = (U_prev i 0).h := by
  rw [meanDepthL2Diff_def, Real.sqrt_eq_zero (sum_nonneg fun _ _ ↦ sq_nonneg _),
    sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h i hi ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i hi)), fun h i hi ↦ ?_⟩
  rw [h i hi, sub_self, zero_pow (by decide)]

private lemma gaussianReal_Ioi_zero :
    (ProbabilityTheory.gaussianReal 0 1) (Set.Ioi 0) = ENNReal.ofReal (1 / 2) := by
  have hreal : (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi 0) = 1 / 2 := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 0]; simp
  rw [← MeasureTheory.ofReal_measureReal (μ := ProbabilityTheory.gaussianReal 0 1), hreal]

private lemma gaussianReal_Iio_zero :
    (ProbabilityTheory.gaussianReal 0 1) (Set.Iio 0) = ENNReal.ofReal (1 / 2) := by
  have hmap : (ProbabilityTheory.gaussianReal 0 1).map (fun ξ : ℝ ↦ -ξ) =
      ProbabilityTheory.gaussianReal 0 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  have hpre : (ProbabilityTheory.gaussianReal 0 1) (Set.Iio 0) =
      (ProbabilityTheory.gaussianReal 0 1) (Set.Ioi 0) := by
    conv_lhs => rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_Iio]
    congr 1; ext ξ; simp
  rw [hpre, gaussianReal_Ioi_zero]

/-- Exact `50%` subcritical regime probability at `rMean = criticalHumpAmplitude g q h_d`. -/
theorem gaussianReal_subcritical_eq_half {g q h_d rMean σr : ℝ} (hg : 0 < g) (hq : q ≠ 0)
    (hσ : 0 < σr) (hr : rMean = criticalHumpAmplitude g q h_d) :
    (ProbabilityTheory.gaussianReal 0 1)
        {ξ : ℝ | gaussianAmplitude rMean σr ξ < criticalHumpAmplitude g q h_d} =
      ENNReal.ofReal (1 / 2) ∧
    (∀ ξ : ℝ, gaussianAmplitude rMean σr ξ < criticalHumpAmplitude g q h_d →
      ∃! h : ℝ, criticalDepth g q < h ∧
        specificEnergy g h q + gaussianAmplitude rMean σr ξ = specificEnergy g h_d q) := by
  have hev : {ξ : ℝ | gaussianAmplitude rMean σr ξ < criticalHumpAmplitude g q h_d} =
      Set.Iio 0 := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_Iio, gaussianAmplitude_def, hr]
    constructor <;> intro h <;> nlinarith
  exact ⟨hev ▸ gaussianReal_Iio_zero, fun _ hlt ↦ existsUnique_subcritical_depth_of_lt hg hq hlt⟩

/-- Exact `50%` transcritical / choked regime probability at `rMean = criticalHumpAmplitude`. -/
theorem gaussianReal_supercritical_choked_eq_half {g q h_d rMean σr : ℝ} (hg : 0 < g) (hq : q ≠ 0)
    (hσ : 0 < σr) (hr : rMean = criticalHumpAmplitude g q h_d) :
    (ProbabilityTheory.gaussianReal 0 1)
        {ξ : ℝ | criticalHumpAmplitude g q h_d < gaussianAmplitude rMean σr ξ} =
      ENNReal.ofReal (1 / 2) ∧
    (∀ ξ : ℝ, criticalHumpAmplitude g q h_d < gaussianAmplitude rMean σr ξ →
      ¬ ∃ h : ℝ, 0 < h ∧
        specificEnergy g h q + gaussianAmplitude rMean σr ξ = specificEnergy g h_d q) := by
  have hev : {ξ : ℝ | criticalHumpAmplitude g q h_d < gaussianAmplitude rMean σr ξ} =
      Set.Ioi 0 := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, gaussianAmplitude_def, hr]
    constructor <;> intro h <;> nlinarith
  exact ⟨hev ▸ gaussianReal_Ioi_zero,
    fun _ hgt ↦ not_exists_pos_depth_of_gt_criticalHumpAmplitude hg hq hgt⟩

private lemma test2_criticalDepth_ub : criticalDepth (981 / 100) (33 / 20) < 17 / 26 := by
  rw [criticalDepth_def]
  calc ((33 / 20 : ℝ) ^ 2 / (981 / 100)) ^ ((1 : ℝ) / 3)
      < ((17 / 26 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
    _ = 17 / 26 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- Concrete Test 2 downstream subcritical verification (`g = 9.81`, `q = 1.65`, `h_d = 1.5`). -/
theorem test2_downstream_subcritical :
    froudeNumber (981 / 100) ⟨3 / 2, 33 / 20⟩ < 1 ∧
      criticalDepth (981 / 100) (33 / 20) < 3 / 2 :=
  let hhd := lt_trans test2_criticalDepth_ub (by norm_num)
  ⟨(froudeNumber_lt_one_iff (by norm_num) (by norm_num) (by norm_num)).mpr hhd, hhd⟩

/-- Rational enclosure `29 / 50 < criticalHumpAmplitude (981 / 100) (33 / 20) (3 / 2) < 3 / 5`. -/
theorem test2_criticalHumpAmplitude_bounds :
    29 / 50 < criticalHumpAmplitude (981 / 100) (33 / 20) (3 / 2) ∧
      criticalHumpAmplitude (981 / 100) (33 / 20) (3 / 2) < 3 / 5 := by
  have hc_lb : (13 / 20 : ℝ) < criticalDepth (981 / 100) (33 / 20) := by
    rw [criticalDepth_def]
    calc (13 / 20 : ℝ) = ((13 / 20 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ < ((33 / 20 : ℝ) ^ 2 / (981 / 100)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hc_ub := test2_criticalDepth_ub
  rw [criticalHumpAmplitude_def, specificEnergy_def]; constructor <;> linarith

/-- Subcritical deterministic Test 2 verification at $r = 0.3\,\mathrm{m}$. -/
theorem test2_subcritical_r_three_tenths :
    ∃! h : ℝ, criticalDepth (981 / 100) (33 / 20) < h ∧
      specificEnergy (981 / 100) h (33 / 20) + 3 / 10 =
        specificEnergy (981 / 100) (3 / 2) (33 / 20) :=
  existsUnique_subcritical_depth_of_lt (by norm_num) (by norm_num)
    (lt_trans (by norm_num) test2_criticalHumpAmplitude_bounds.1)

/-- Choked deterministic Test 2 verification at amplitudes `0.6`, `0.9`, and `1.2` (`q = 1.65`). -/
theorem test2_choked_amplitudes :
    (¬ ∃ h : ℝ, 0 < h ∧ specificEnergy (981 / 100) h (33 / 20) + 3 / 5 =
        specificEnergy (981 / 100) (3 / 2) (33 / 20)) ∧
      (¬ ∃ h : ℝ, 0 < h ∧ specificEnergy (981 / 100) h (33 / 20) + 9 / 10 =
        specificEnergy (981 / 100) (3 / 2) (33 / 20)) ∧
      (¬ ∃ h : ℝ, 0 < h ∧ specificEnergy (981 / 100) h (33 / 20) + 6 / 5 =
        specificEnergy (981 / 100) (3 / 2) (33 / 20)) := by
  have hneg {r : ℝ} (hr : criticalHumpAmplitude (981 / 100) (33 / 20) (3 / 2) < r) :=
    not_exists_pos_depth_of_gt_criticalHumpAmplitude (by norm_num) (by norm_num) hr
  have hlt := test2_criticalHumpAmplitude_bounds.2
  exact ⟨hneg hlt, hneg (lt_trans hlt (by norm_num)), hneg (lt_trans hlt (by norm_num))⟩

/-- Modal coefficient count per flow variable per cell (`criticalSteadyState.tex`, line 142). -/
def sgModalCoeffCount (P : ℕ) : ℕ := P + 1
/-- Definitional characterization of `sgModalCoeffCount`. -/
theorem sgModalCoeffCount_def (P : ℕ) : sgModalCoeffCount P = P + 1 := rfl
/-- At `P = 3`, each variable stores `4` modal coefficients per cell. -/
theorem sgModalCoeffCount_three : sgModalCoeffCount 3 = 4 := rfl

/-- Index set of parallel Riemann solver tasks per interface. -/
abbrev sgRiemannTaskIndex (P : ℕ) : Type := Fin (P + 1) × Fin (P + 1)
/-- Cardinality of `sgRiemannTaskIndex P` equals `(P + 1)^2` Riemann tasks per interface. -/
theorem card_sgRiemannTaskIndex (P : ℕ) : Fintype.card (sgRiemannTaskIndex P) = (P + 1) ^ 2 := by
  simp [sq]
/-- At `P = 3`, all `16` Riemann tasks per interface fit on `16` processors. -/
theorem card_sgRiemannTaskIndex_three : Fintype.card (sgRiemannTaskIndex 3) = 16 := by
  rw [card_sgRiemannTaskIndex]; norm_num

/-- Unordered `3`-element multiset index space `Sym (Fin (P + 1)) 3` for $\langle \Phi_p \Phi_s
\Phi_l \rangle$. -/
abbrev sgTripleSym (P : ℕ) : Type := Sym (Fin (P + 1)) 3
/-- Evaluation of the triple-product tensor `pcTriple` on unordered symmetric triples. -/
noncomputable def pcTripleSym (P : ℕ) (t : sgTripleSym P) : ℝ :=
  ensembleAvg (fun ξ ↦ ((t : Multiset (Fin (P + 1))).map fun p ↦ (pcBasis p.val).eval ξ).prod)
/-- Compatibility of `pcTripleSym` with ordered `pcTriple p s l`. -/
theorem pcTripleSym_cons (P : ℕ) (p s l : Fin (P + 1)) :
    pcTripleSym P (p ::ₛ s ::ₛ l ::ₛ Sym.nil) = pcTriple p.val s.val l.val := by
  rw [pcTripleSym, pcTriple_def]; congr 1; ext ξ
  simp [Sym.toMultiset, Sym.cons, Sym.nil, mul_assoc]
/-- Exact unordered symmetric triple-tensor storage count `Nat.choose (P + 3) 3`. -/
theorem card_sgTripleSym (P : ℕ) : Fintype.card (sgTripleSym P) = Nat.choose (P + 3) 3 := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]; congr 1
/-- At `P = 3`, symmetric storage needs `20` entries versus `64` ordered entries. -/
theorem card_sgTripleSym_three :
    Fintype.card (sgTripleSym 3) = 20 ∧ Fintype.card (Fin 4 × Fin 4 × Fin 4) = 64 := by
  rw [card_sgTripleSym]; decide

/-! ### 5. Test 3 Irregular Bed with Uniform Uncertainty and Joint Non-Vacuity -/

/-- Test 3 chaos bed coefficients over mean topography `zMean` with uniform standard deviation
`σz` (`tsengSteadyState.tex`, lines 6–9). -/
def tsengBedPcCoeff (zMean : ℤ → ℝ) (σz : ℝ) (i : ℤ) (p : ℕ) : ℝ :=
  if p = 0 then zMean i else if p = 1 then σz else 0
/-- Definitional characterization of `tsengBedPcCoeff`. -/
theorem tsengBedPcCoeff_def (zMean : ℤ → ℝ) (σz : ℝ) (i : ℤ) (p : ℕ) :
    tsengBedPcCoeff zMean σz i p = if p = 0 then zMean i else if p = 1 then σz else 0 := rfl
@[simp] theorem tsengBedPcCoeff_zero (zMean : ℤ → ℝ) (σz : ℝ) (i : ℤ) :
    tsengBedPcCoeff zMean σz i 0 = zMean i := rfl
@[simp] theorem tsengBedPcCoeff_one (zMean : ℤ → ℝ) (σz : ℝ) (i : ℤ) :
    tsengBedPcCoeff zMean σz i 1 = σz := rfl
@[simp] theorem tsengBedPcCoeff_of_two_le {p : ℕ} (hp : 2 ≤ p)
    (zMean : ℤ → ℝ) (σz : ℝ) (i : ℤ) : tsengBedPcCoeff zMean σz i p = 0 := by
  rw [tsengBedPcCoeff_def, ite_eq_right (by omega), ite_eq_right (by omega)]
/-- First moment of `tsengBedPcCoeff` recovers `zMean i`. -/
theorem pcMoment_one_tsengBedPcCoeff (P : ℕ) (zMean : ℤ → ℝ) (σz : ℝ) (i : ℤ) :
    pcMoment 1 (pcEval P (tsengBedPcCoeff zMean σz i)) = zMean i := by simp
/-- Second central moment (variance) of `tsengBedPcCoeff` equals `σz^2` for $P \ge 1$. -/
theorem pcMoment_two_tsengBedPcCoeff {P : ℕ} (hP : 1 ≤ P) (zMean : ℤ → ℝ) (σz : ℝ) (i : ℤ) :
    pcMoment 2 (pcEval P (tsengBedPcCoeff zMean σz i)) = σz ^ 2 := by
  rw [pcMoment_two_pcEval]
  have hsplit : Icc 1 P = insert 1 (Icc 2 P) := by ext p; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp), pcNormSq_eq_factorial 1, Nat.factorial_one, Nat.cast_one,
    mul_one, tsengBedPcCoeff_one, sum_eq_zero (fun p hp ↦ by
      rw [mem_Icc] at hp; rw [tsengBedPcCoeff_of_two_le hp.1, sq, zero_mul, zero_mul]), add_zero]

/-- Concrete Test 3 subcritical verification (`g = 9.81`, `h_d = 15`, `q_0 = 0.75`). -/
theorem test3_downstream_subcritical : froudeNumber (981 / 100) ⟨15, 3 / 4⟩ < 1 := by
  rw [froudeNumber_lt_one_iff (by norm_num) (by norm_num) (by norm_num), criticalDepth_def]
  calc ((3 / 4 : ℝ) ^ 2 / (981 / 100)) ^ ((1 : ℝ) / 3)
      < ((15 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
    _ = 15 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- Specialization of `sgQuadStep_steady_of_detSteady_uniformBedUncertainty` to Test 3 (`M = 200`,
`dx = 15 / 2`, `dt = 1 / 2`, `σz = 1 / 2`, `P = 3`, `N = 4`). -/
theorem test3_sgQuadStep_steady (Ftilde : FlowVec → FlowVec → FlowVec) (g : ℝ)
    {U0 : ℤ → FlowVec} {zMean : ℤ → ℝ}
    (hSteady : ∀ j : ℤ, detStep Ftilde g (1 / 2) (15 / 2) U0 zMean j = U0 j)
    {U : ℤ → ℕ → FlowVec} (hU0 : ∀ j : ℤ, U j 0 = U0 j)
    (hU_pos : ∀ j : ℤ, ∀ p, 1 ≤ p → p ≤ 3 → U j p = 0) (n : ℕ) (i : ℤ) :
    let z := tsengBedPcCoeff zMean (1 / 2)
    let Un := (fun V ↦ sgQuadStep Ftilde g (1 / 2) (15 / 2) 3 4 V z)^[n] U
    (∀ l ≤ 3, Un i l = U i l) ∧ meanDepthL2Diff 200 Un U = 0 ∧
      pcMoment 2 (pcEval 3 (fun p ↦ (Un i p).h)) = 0 ∧
      pcMoment 2 (pcEval 3 (fun p ↦ (Un i p).q)) = 0 ∧
      pcMoment 2 (pcEval 3 (pcFreeSurface (Un i) (z i))) = 1 / 4 := by
  intro z Un
  have hmain : ∀ m : ℤ, (∀ l ≤ 3, Un m l = U m l) ∧
      pcMoment 2 (pcEval 3 (fun p ↦ (Un m p).h)) = 0 ∧
      pcMoment 2 (pcEval 3 (fun p ↦ (Un m p).q)) = 0 ∧
      pcMoment 2 (pcEval 3 (pcFreeSurface (Un m) (z m))) = pcMoment 2 (pcEval 3 (z m)) :=
    fun m ↦ sgQuadStep_steady_of_detSteady_uniformBedUncertainty Ftilde g (1 / 2) (15 / 2)
      (by decide : 3 < 2 * 4) hSteady (fun j ↦ tsengBedPcCoeff_zero zMean (1 / 2) j)
      (fun j p hp1 hp3 ↦ by rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl <;> simp)
      hU0 hU_pos n m
  have hi := hmain i
  exact ⟨hi.1, (meanDepthL2Diff_eq_zero_iff 200 Un U).mpr fun j _ ↦
      congrArg FlowVec.h ((hmain j).1 0 (by decide)),
    hi.2.1, hi.2.2.1, hi.2.2.2.trans <| by
      rw [pcMoment_two_tsengBedPcCoeff (by decide : 1 ≤ 3)]; norm_num⟩

/-- **Joint Intended-Domain Non-Vacuity**: simultaneously exhibits concrete non-degenerate witnesses
with `roeFlux (981 / 100)` across Tests 1, 2, and 3. -/
theorem intendedDomain_nonvacuity :
    let g : ℝ := 981 / 100
    let z₁ : ℤ → ℕ → ℝ := fun j ↦ test1BedPcCoeff 10 (3 / 5) (3 / 10) (test1CellCenter j)
    let U₁ : ℤ → ℕ → FlowVec := fun j ↦ pcLakeState (3 / 2) (z₁ j)
    IsPosRestConsistentFlux g (roeFlux g) ∧
    (∀ j : ℤ, ∀ k : Fin 4,
      interfaceBed (pcEval 3 (z₁ j) (gaussHermiteNode 4 k))
        (pcEval 3 (z₁ (j + 1)) (gaussHermiteNode 4 k)) < 3 / 2) ∧
    (∀ i : ℤ, ∀ l ≤ 3,
      ((fun V ↦ sgQuadStep (roeFlux g) g (3 / 20) 1 3 4 V z₁)^[670] U₁) i l = U₁ i l) ∧
    ((centredStep (roeFlux g) g (3 / 20) 1 3 U₁ z₁ 80 0).q ≠ 0 ∧
      (centredQuadStep (roeFlux g) g (3 / 20) 1 3 4 U₁ z₁ 80 0).q ≠ 0 ∧
      (centredQuadStep (roeFlux g) g (3 / 20) 1 3 4 U₁ z₁ 80 0).h ≠ (U₁ 80 0).h) ∧
    (HasPDF (pcEval 3 (z₁ 50)) (ProbabilityTheory.gaussianReal 0 1) MeasureTheory.volume ∧
      0 < pcMoment 2 (pcEval 3 (z₁ 50))) ∧
    (∃ k : Fin 6,
      pcEval 5 (initLakeDepthPcCoeff (3 / 2) (humpBedPcCoeff 10 (3 / 5) (3 / 10) 0))
        (gaussHermiteNode 6 k) < 0) ∧
    (froudeNumber g ⟨3 / 2, 33 / 20⟩ < 1 ∧
      29 / 50 < criticalHumpAmplitude g (33 / 20) (3 / 2) ∧
      criticalHumpAmplitude g (33 / 20) (3 / 2) < 3 / 5 ∧
      (∃! h : ℝ, criticalDepth g (33 / 20) < h ∧
        specificEnergy g h (33 / 20) + 3 / 10 = specificEnergy g (3 / 2) (33 / 20)) ∧
      (¬ ∃ h : ℝ, 0 < h ∧
        specificEnergy g h (33 / 20) + 3 / 5 = specificEnergy g (3 / 2) (33 / 20)) ∧
      (ProbabilityTheory.gaussianReal 0 1)
        {ξ : ℝ | gaussianAmplitude (criticalHumpAmplitude g (33 / 20) (3 / 2)) (3 / 10) ξ <
          criticalHumpAmplitude g (33 / 20) (3 / 2)} = ENNReal.ofReal (1 / 2) ∧
      (ProbabilityTheory.gaussianReal 0 1)
        {ξ : ℝ | criticalHumpAmplitude g (33 / 20) (3 / 2) <
          gaussianAmplitude (criticalHumpAmplitude g (33 / 20) (3 / 2)) (3 / 10) ξ} =
          ENNReal.ofReal (1 / 2)) ∧
    (froudeNumber g ⟨15, 3 / 4⟩ < 1 ∧
      ∃ zMean : ℤ → ℝ, ∃ U0 : ℤ → FlowVec, zMean 0 ≠ zMean 1 ∧
        (∀ j : ℤ, 0 < (U0 j).h) ∧
        (∀ j : ℤ, detStep (roeFlux g) g (1 / 2) (15 / 2) U0 zMean j = U0 j) ∧
        (∀ n : ℕ, ∀ i : ℤ,
          let z₃ := tsengBedPcCoeff zMean (1 / 2)
          let U₃ : ℤ → ℕ → FlowVec := fun j p ↦ if p = 0 then U0 j else 0
          let Un := (fun V ↦ sgQuadStep (roeFlux g) g (1 / 2) (15 / 2) 3 4 V z₃)^[n] U₃
          meanDepthL2Diff 200 Un U₃ = 0 ∧
            pcMoment 2 (pcEval 3 (fun p ↦ (Un i p).h)) = 0 ∧
            pcMoment 2 (pcEval 3 (fun p ↦ (Un i p).q)) = 0 ∧
            pcMoment 2 (pcEval 3 (pcFreeSurface (Un i) (z₃ i))) = 1 / 4)) := by
  intro g z₁ U₁
  have hg : 0 < g := by norm_num [g]
  let zMean : ℤ → ℝ := fun j ↦ if Even j then 1 else 0
  let U0 : ℤ → FlowVec := fun j ↦ lakeState 15 (zMean j)
  have hSteady : ∀ j : ℤ, detStep (roeFlux g) g (1 / 2) (15 / 2) U0 zMean j = U0 j := fun j ↦
    detStep_roeFlux_lakeAtRest (by norm_num) rfl rfl rfl
  refine ⟨(isRestConsistentFlux_roeFlux g).isPosRestConsistentFlux,
    fun j k ↦ interfaceBed_test1BedPcCoeff_four_lt (test1CellCenter j) (test1CellCenter (j + 1)) k,
    fun i _ hl ↦ (test1_sgQuadStep_roeFlux_preserve_670 g i hl).1,
    test1_centred_failure_of_wellBalancing hg (by norm_num : (0 : ℝ) < 3 / 20),
    ⟨hasPDF_test1BedPcCoeff (by decide : 1 ≤ 3) (by norm_num : (3 / 10 : ℝ) ≠ 0) 10 (3 / 5)
        (test1CellCenter 50),
      by rw [pcMoment_two_test1BedPcCoeff (by decide : 1 ≤ 3)]
         exact sq_pos_of_pos (bedStdDev_pos (by norm_num : (3 / 10 : ℝ) ≠ 0) 10
           (test1CellCenter 50))⟩,
    humpBed_crest_neg_depth_of_five_le le_rfl,
    ⟨test2_downstream_subcritical.1, test2_criticalHumpAmplitude_bounds.1,
      test2_criticalHumpAmplitude_bounds.2, test2_subcritical_r_three_tenths,
      test2_choked_amplitudes.1,
      (gaussianReal_subcritical_eq_half hg (by norm_num : (33 / 20 : ℝ) ≠ 0)
        (by norm_num : (0 : ℝ) < 3 / 10) rfl).1,
      (gaussianReal_supercritical_choked_eq_half hg (by norm_num : (33 / 20 : ℝ) ≠ 0)
        (by norm_num : (0 : ℝ) < 3 / 10) rfl).1⟩,
    test3_downstream_subcritical, zMean, U0, by simp [zMean],
    fun j ↦ by dsimp only [U0, zMean]; split_ifs <;> simp, hSteady, fun n i ↦ ?_⟩
  have ht3 := test3_sgQuadStep_steady (roeFlux g) g hSteady
    (U := fun j p ↦ if p = 0 then U0 j else 0) (fun _ ↦ rfl)
    (fun j p hp1 _ ↦ ite_eq_right (by omega)) n i
  exact ⟨ht3.2.1, ht3.2.2.1, ht3.2.2.2.1, ht3.2.2.2.2⟩

end Papers.arxiv_1907_06421

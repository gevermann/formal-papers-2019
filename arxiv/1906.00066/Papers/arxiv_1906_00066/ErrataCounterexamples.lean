module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Wei, Karthikeyan Natesan Ramamurthy,
   Flavio du Pin Calmon, "Optimized Score Transformation for Consistent Fair Classification",
   Journal of Machine Learning Research 22 (2021) 1-78 / arXiv:1906.00066 (v3),
   https://arxiv.org/abs/1906.00066. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_00066.UniformULLN
public import Papers.arxiv_1906_00066.PrimalOptimalityAux

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples for Source Statement Discrepancies in `20-1143.tex` (`arXiv:1906.00066v3`)

This module constructs explicit, `sorry`-free counterexamples on canonical carriers satisfying every
standing assumption of Wei, Ramamurthy, and Calmon (JMLR 22 (2021) 1-78 / `arXiv:1906.00066v3`,
`20-1143.tex`) for the two genuine mathematical discrepancies in the staged v3 source:

1. **Empirical dual sublevel set $\ell_1$ bound (Lemma 9 / `lem:Lambda0`,
   `20-1143.tex:739-746, 1741-1761`)**: when plug-in group probabilities $\hat{p}_A$ do not match
   empirical sample frequencies, `\{\lambda : \hat{J}(\lambda) \le \hat{J}(0)\} \subset \Lambda_0`
   fails both at `n = 1`, boundary `r = 1`, `lam = (10, 0)` (`EmpiricalSublevelCounterexample`) and
   at `n = 2`, strictly interior `r = 241 / 256 ∈ (0, 1)`, `lam = (15, 0)`
   (`EmpiricalSublevelInteriorN2Counterexample`). (Repaired in `Consistency.lean` and
   `Theorem6DualConsistency.lean` by minimizing over the explicit $\ell_1$ ball `Lambda0` or
   using empirical frequencies in `JHat`.)
2. **Lemma 23 lower-bound constant (`lem:primalConsistency4`, `20-1143.tex:2134-2140`)**: the
   printed lower bound `-0.6140` on `r * log((1 - √(1 - r)) / (1 - √(1 - rHat)))` (and its
   symmetric companion) is slightly too tight near `r = 1 - (70236 / 100000)^2`, `rHat = 1`
   (`Lemma23LowerBoundCounterexample`), where the true infimum is approximately `-0.614042...`.
   (Repaired in `PrimalOptimalityAux.lean` with `-6141 / 10000`, with Lemma 24 margin absorbing
   this adjustment.)

## Main declarations

- `Papers.arxiv_1906_00066.empSublevelRVec`, `Papers.arxiv_1906_00066.empSublevelPHatA`,
  `Papers.arxiv_1906_00066.empSublevelFMat`, `Papers.arxiv_1906_00066.empSublevelLam`,
  `Papers.arxiv_1906_00066.empSublevel_assumptions`, `Papers.arxiv_1906_00066.empSublevel_mem`,
  `Papers.arxiv_1906_00066.empSublevel_l1_norm_gt`: `n = 1` empirical sublevel counterexample.
- `Papers.arxiv_1906_00066.empSublevelN2RVec`, `Papers.arxiv_1906_00066.empSublevelN2PHatA`,
  `Papers.arxiv_1906_00066.empSublevelN2FMat`, `Papers.arxiv_1906_00066.empSublevelN2Lam`,
  `Papers.arxiv_1906_00066.empSublevelN2_assumptions`,
  `Papers.arxiv_1906_00066.empSublevelN2_mem`,
  `Papers.arxiv_1906_00066.empSublevelN2_l1_norm_gt`: `n = 2`, strictly interior `r ∈ (0, 1)`
  empirical sublevel counterexample to Lemma 9 (`lem:Lambda0`).
- `Papers.arxiv_1906_00066.lemma23RefuteR`, `Papers.arxiv_1906_00066.lemma23RefuteRHat`,
  `Papers.arxiv_1906_00066.lemma23_printed_lb_refuted`,
  `Papers.arxiv_1906_00066.lemma23_symm_printed_lb_refuted`: refutation of the printed `-0.6140`
  lower bound in Lemma 23 (`lem:primalConsistency4`, `20-1143.tex:2134-2140`).
-/

public section

namespace Papers.arxiv_1906_00066

open Real Set

section EmpiricalSublevelCounterexample

/-- Single-sample original score vector `(1)` on `Fin 1`. -/
def empSublevelRVec : Fin 1 → ℝ :=
  fun _ ↦ 1

/-- Definitional expansion of `empSublevelRVec`. -/
lemma empSublevelRVec_def (i : Fin 1) : empSublevelRVec i = 1 := by
  unfold empSublevelRVec; rfl

/-- Balanced plug-in group probabilities `(1 / 2, 1 / 2)` on `Fin 2`. -/
noncomputable def empSublevelPHatA : Fin 2 → ℝ :=
  fun _ ↦ 1 / 2

/-- Definitional expansion of `empSublevelPHatA`. -/
lemma empSublevelPHatA_def (a : Fin 2) : empSublevelPHatA a = 1 / 2 := by
  unfold empSublevelPHatA; rfl

/-- Known-`A` empirical MSP feature matrix for a 1-sample dataset with `A₀ = 0` and
`pHatA = (1 / 2, 1 / 2)`. -/
noncomputable def empSublevelFMat : Fin 1 → Fin 2 → ℝ :=
  fun _ a ↦ mspEmpiricalFeatureKnownA empSublevelPHatA (0 : Fin 2) a

/-- Definitional expansion of `empSublevelFMat`. -/
lemma empSublevelFMat_def (i : Fin 1) (a : Fin 2) :
    empSublevelFMat i a = mspEmpiricalFeatureKnownA empSublevelPHatA (0 : Fin 2) a := by
  unfold empSublevelFMat; rfl

/-- Dual variable `lam = (10, 0)` violating the `log 2 / ε` bound on the empirical sublevel set. -/
def empSublevelLam : Fin 2 → ℝ :=
  fun a ↦ if a = 0 then 10 else 0

/-- Definitional expansion of `empSublevelLam`. -/
lemma empSublevelLam_def (a : Fin 2) :
    empSublevelLam a = if a = 0 then 10 else 0 := by
  unfold empSublevelLam; rfl

/-- Verification of standing assumptions for the `n = 1` empirical sublevel counterexample
(Assumption 7 `ass:epsilon`, Assumption 3 `ass:pAY` with `δ = 1 / 2`, genuine probability
distribution `pHatA`, and scores in `[0, 1]`). -/
theorem empSublevel_assumptions :
    (∀ i : Fin 1, empSublevelRVec i ∈ Icc 0 1) ∧
      (∑ a : Fin 2, empSublevelPHatA a = 1) ∧
      (∀ a : Fin 2, (1 / 2 : ℝ) ≤ empSublevelPHatA a) ∧
      (0 : ℝ) < 1 / 10 := by
  refine ⟨fun i ↦ ?_, ?_, fun a ↦ ?_, by norm_num⟩
  · simp [empSublevelRVec_def]
  · rw [Fin.sum_univ_two]; simp [empSublevelPHatA_def]; norm_num
  · simp [empSublevelPHatA_def]

/-- `empSublevelLam` lies in the empirical sublevel set `Λ̂₀ = {lam | JHat lam ≤ JHat 0}`. -/
theorem empSublevel_mem :
    empiricalDualObj empSublevelRVec empSublevelFMat (1 / 10) empSublevelLam ≤
      empiricalDualObj empSublevelRVec empSublevelFMat (1 / 10) 0 := by
  rw [empiricalDualObj_eq_sum, empiricalDualObj_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one]
  have hdot : ∑ j : Fin 2, empSublevelLam j * empSublevelFMat 0 j = 10 := by
    simp_rw [empSublevelFMat_def]
    rw [sum_mul_mspEmpiricalFeatureKnownA _ (fun a ↦ by simp [empSublevelPHatA_def]),
      Fin.sum_univ_two]
    simp [empSublevelLam_def, empSublevelPHatA_def]
    norm_num
  have hdot0 : ∑ j : Fin 2, (0 : Fin 2 → ℝ) j * empSublevelFMat 0 j = 0 := by
    simp
  have hsurr : dualSurrogate 10 (empSublevelRVec 0) = -Real.log 10 - 1 := by
    rw [empSublevelRVec_def, dualSurrogate_def, rStar_one_right, binaryCrossEntropy_def]
    simp [show (1 : ℝ) < 10 by norm_num, one_div]
  have hsurr0 : dualSurrogate 0 (empSublevelRVec 0) = 0 := by
    rw [empSublevelRVec_def, dualSurrogate_zero_left]
    simp
  have hnorm : ∑ j : Fin 2, |empSublevelLam j| = 10 := by
    rw [Fin.sum_univ_two]
    simp [empSublevelLam_def]
  have hnorm0 : ∑ j : Fin 2, |(0 : Fin 2 → ℝ) j| = 0 := by simp
  rw [hdot, hdot0, hsurr, hsurr0, hnorm, hnorm0]
  have hlog : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  norm_num
  linarith

/-- Yet `‖empSublevelLam‖₁ = 10 > log 2 / ε`, refuting the extension of Lemma 9 (`lem:Lambda0`,
`20-1143.tex:739-746, 1741-1761`) to the empirical dual with plug-in `pHat`. -/
theorem empSublevel_l1_norm_gt :
    Real.log 2 / (1 / 10) < ∑ a : Fin 2, |empSublevelLam a| := by
  have hnorm : ∑ a : Fin 2, |empSublevelLam a| = 10 := by
    rw [Fin.sum_univ_two]
    simp [empSublevelLam_def]
  rw [hnorm]
  have hlog2 := Real.log_two_lt_d9
  linarith

end EmpiricalSublevelCounterexample

section EmpiricalSublevelInteriorN2Counterexample

/-- Strictly interior `n = 2` original score vector `(241 / 256, 241 / 256)` on `Fin 2`. -/
noncomputable def empSublevelN2RVec : Fin 2 → ℝ :=
  fun _ ↦ 241 / 256

/-- Definitional expansion of `empSublevelN2RVec`. -/
lemma empSublevelN2RVec_def (i : Fin 2) : empSublevelN2RVec i = 241 / 256 := by
  unfold empSublevelN2RVec; rfl

/-- Balanced plug-in group probabilities `(1 / 2, 1 / 2)` on `Fin 2`. -/
noncomputable def empSublevelN2PHatA : Fin 2 → ℝ :=
  fun _ ↦ 1 / 2

/-- Definitional expansion of `empSublevelN2PHatA`. -/
lemma empSublevelN2PHatA_def (a : Fin 2) : empSublevelN2PHatA a = 1 / 2 := by
  unfold empSublevelN2PHatA; rfl

/-- Known-`A` empirical MSP feature matrix for `n = 2` samples with `A_i = 0` and
`pHatA = (1 / 2, 1 / 2)`. -/
noncomputable def empSublevelN2FMat : Fin 2 → Fin 2 → ℝ :=
  fun _ a ↦ mspEmpiricalFeatureKnownA empSublevelN2PHatA (0 : Fin 2) a

/-- Definitional expansion of `empSublevelN2FMat`. -/
lemma empSublevelN2FMat_def (i : Fin 2) (a : Fin 2) :
    empSublevelN2FMat i a = mspEmpiricalFeatureKnownA empSublevelN2PHatA (0 : Fin 2) a := by
  unfold empSublevelN2FMat; rfl

/-- Dual variable `lam = (15, 0)` violating the `log 2 / ε` bound at `n = 2`, `r ∈ (0, 1)`. -/
def empSublevelN2Lam : Fin 2 → ℝ :=
  fun a ↦ if a = 0 then 15 else 0

/-- Definitional expansion of `empSublevelN2Lam`. -/
lemma empSublevelN2Lam_def (a : Fin 2) :
    empSublevelN2Lam a = if a = 0 then 15 else 0 := by
  unfold empSublevelN2Lam; rfl

/-- Verification of standing assumptions for the `n = 2`, strictly interior `r = 241/256 ∈ (0, 1)`
empirical sublevel counterexample. -/
theorem empSublevelN2_assumptions :
    (∀ i : Fin 2, empSublevelN2RVec i ∈ Ioo (0 : ℝ) 1) ∧
      (∑ a : Fin 2, empSublevelN2PHatA a = 1) ∧
      (∀ a : Fin 2, (1 / 2 : ℝ) ≤ empSublevelN2PHatA a) ∧
      (0 : ℝ) < 1 / 10 := by
  refine ⟨fun i ↦ ?_, ?_, fun a ↦ ?_, by norm_num⟩
  · rw [empSublevelN2RVec_def]; exact ⟨by norm_num, by norm_num⟩
  · rw [Fin.sum_univ_two]; simp [empSublevelN2PHatA_def]; norm_num
  · simp [empSublevelN2PHatA_def]

/-- `empSublevelN2Lam = (15, 0)` lies in the empirical sublevel set
`Λ̂₀ = {lam | JHat lam ≤ JHat 0}` even for `n = 2` and strictly interior score
`241 / 256 ∈ (0, 1)`. -/
theorem empSublevelN2_mem :
    empiricalDualObj empSublevelN2RVec empSublevelN2FMat (1 / 10) empSublevelN2Lam ≤
      empiricalDualObj empSublevelN2RVec empSublevelN2FMat (1 / 10) 0 := by
  have hdot : ∀ i : Fin 2, ∑ a : Fin 2, empSublevelN2Lam a * empSublevelN2FMat i a = 15 := by
    intro i
    simp_rw [empSublevelN2FMat_def]
    rw [sum_mul_mspEmpiricalFeatureKnownA _ (fun a ↦ by simp [empSublevelN2PHatA_def]),
      Fin.sum_univ_two]
    simp [empSublevelN2Lam_def, empSublevelN2PHatA_def]
    norm_num
  have hrstar : rStar 15 (241 / 256 : ℝ) = 1 / 16 := by
    rw [rStar_of_ne_zero (by norm_num)]
    have hsq : Real.sqrt ((1 + (15 : ℝ)) ^ 2 - 4 * (241 / 256) * 15) = 113 / 8 := by
      rw [show (1 + (15 : ℝ)) ^ 2 - 4 * (241 / 256) * 15 = (113 / 8 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hsq]
    norm_num
  have hds_le : dualSurrogate 15 (241 / 256 : ℝ) ≤ -(241 / 64 : ℝ) * Real.log 2 - 15 / 16 := by
    rw [dualSurrogate_def, binaryCrossEntropy_def, hrstar]
    have hlog16 : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
      rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      ring
    have hlog15 : Real.log (1 - 1 / 16 : ℝ) ≤ 0 :=
      Real.log_nonpos (by norm_num) (by norm_num)
    rw [hlog16]
    nlinarith
  have hJlam : empiricalDualObj empSublevelN2RVec empSublevelN2FMat (1 / 10) empSublevelN2Lam ≤
      -(241 / 64 : ℝ) * Real.log 2 + 9 / 16 := by
    rw [empiricalDualObj_eq_sum]
    simp_rw [hdot]
    simp only [Fin.sum_univ_two, empSublevelN2RVec_def, empSublevelN2Lam_def]
    norm_num
    linarith
  have hJ0 : -Real.log 2 ≤
      empiricalDualObj empSublevelN2RVec empSublevelN2FMat (1 / 10) 0 := by
    rw [empiricalDualObj_eq_sum]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, dualSurrogate_zero_left,
      abs_zero, mul_zero, add_zero, Fin.sum_univ_two, empSublevelN2RVec_def]
    have hbe : Real.binEntropy (241 / 256 : ℝ) ≤ Real.log 2 := Real.binEntropy_le_log_two
    linarith
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

/-- Yet `‖empSublevelN2Lam‖₁ = 15 > log 2 / ε`, confirming that the empirical sublevel failure of
Lemma 9 (`lem:Lambda0`, `20-1143.tex:739-746`) is neither an `n = 1` nor a boundary artifact. -/
theorem empSublevelN2_l1_norm_gt :
    Real.log 2 / (1 / 10) < ∑ a : Fin 2, |empSublevelN2Lam a| := by
  have hnorm : ∑ a : Fin 2, |empSublevelN2Lam a| = 15 := by
    rw [Fin.sum_univ_two]
    simp [empSublevelN2Lam_def]
  rw [hnorm]
  have hlog2 := Real.log_two_lt_d9
  linarith

end EmpiricalSublevelInteriorN2Counterexample

section Lemma23LowerBoundCounterexample

/-- Witness score `r₀ = 1 - (70236 / 100000)^2 ∈ (0, 1)` refuting the printed `-0.6140` lower
bound in Lemma 23 (`lem:primalConsistency4`, `20-1143.tex:2134-2140`). -/
noncomputable def lemma23RefuteR : ℝ :=
  1 - (70236 / 100000 : ℝ) ^ 2

/-- Witness estimated score `rHat₀ = 1 ∈ [0, 1]` paired with `lemma23RefuteR`. -/
def lemma23RefuteRHat : ℝ :=
  1

/-- Both `lemma23RefuteR` and `lemma23RefuteRHat` lie in `[0, 1]` (`lemma23RefuteR ∈ (0, 1)`). -/
theorem lemma23Refute_mem_Icc :
    lemma23RefuteR ∈ Ioo (0 : ℝ) 1 ∧ lemma23RefuteRHat ∈ Icc (0 : ℝ) 1 := by
  refine ⟨⟨?_, ?_⟩, by norm_num [lemma23RefuteRHat]⟩ <;> norm_num [lemma23RefuteR]

/-- Direct refutation of the printed `-0.6140` lower bound in the first inequality of Lemma 23
(`lem:primalConsistency4`, `20-1143.tex:2137`): at `r = 1 - (70236 / 100000)^2` and `rHat = 1`,
the true value is strictly less than `-0.6140` (while `lem_primalConsistency4_left` holds with
`-6141 / 10000`). -/
theorem lemma23_printed_lb_refuted :
    lemma23RefuteR *
        Real.log ((1 - Real.sqrt (1 - lemma23RefuteR)) /
          (1 - Real.sqrt (1 - lemma23RefuteRHat))) < -(0.6140 : ℝ) := by
  let t₀ : ℝ := 70236 / 100000
  have ht0_nn : 0 ≤ t₀ := by norm_num [t₀]
  have ht0_lt1 : t₀ < 1 := by norm_num [t₀]
  have hsqrt_r : Real.sqrt (1 - lemma23RefuteR) = t₀ := by
    rw [show 1 - lemma23RefuteR = t₀ ^ 2 by unfold lemma23RefuteR; dsimp only [t₀]; ring]
    exact Real.sqrt_sq ht0_nn
  have hsqrt_rhat : Real.sqrt (1 - lemma23RefuteRHat) = 0 := by
    simp [lemma23RefuteRHat]
  have hr_pos : 0 < lemma23RefuteR := by norm_num [lemma23RefuteR]
  have h1t_pos : 0 < 1 - t₀ := sub_pos.mpr ht0_lt1
  have hlog_eq : Real.log (1 - t₀) = -Real.log (1 / (1 - t₀)) := by
    rw [one_div, Real.log_inv, neg_neg]
  have hlb := log_inv_one_sub_t0_bounds.1
  change (1211869 / 1000000 : ℝ) ≤ Real.log (1 / (1 - t₀)) at hlb
  rw [hsqrt_r, hsqrt_rhat, sub_zero, div_one, hlog_eq]
  have hprod : (0.6140 : ℝ) < lemma23RefuteR * (1211869 / 1000000 : ℝ) := by
    norm_num [lemma23RefuteR]
  nlinarith

/-- Symmetric refutation of the printed `-0.6140` lower bound in the second inequality of Lemma 23
(`lem:primalConsistency4`, `20-1143.tex:2138`) at `r = 1 - lemma23RefuteR` and `rHat = 0`. -/
theorem lemma23_symm_printed_lb_refuted :
    (1 - (1 - lemma23RefuteR)) *
        Real.log ((1 - Real.sqrt (1 - lemma23RefuteR)) /
          (1 - Real.sqrt (0 : ℝ))) < -(0.6140 : ℝ) := by
  simpa [lemma23RefuteRHat] using lemma23_printed_lb_refuted

end Lemma23LowerBoundCounterexample

end Papers.arxiv_1906_00066

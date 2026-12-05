module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahed Shahmoradi, Taewoo Lee, "Quantile
   Inverse Optimization: Improving Stability in Inverse Linear Programming", arXiv:1908.02376
   (v2), https://arxiv.org/abs/1908.02376, DOI: https://doi.org/10.1287/opre.2021.2143. Original
   paper copyright (c) 2019-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02376.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Quantile Inverse Optimization: Worked Examples and Numerical Checks

Formalizes all worked examples and numerical checks from Shahmoradi & Lee (*Quantile Inverse
Optimization*, `arXiv:1908.02376v2`, `DOI:10.1287/opre.2021.2143`):

- **Examples 1–2 (`L312–319`)**: `IO_prev` optimality & uniqueness on `[0, 2.5]^2` (`a^1` value
  `1.4` vs `1.6, 8.6, 8.4`; shifted to `a^2` value `1.4` vs `1.6`; outlier `![2.2, 0.3]` gives
  `a^2` value `1.9` vs `3.6`).
- **Example 3 (`L321–323`)**: `![2.5, 0] ∈ freeIneqOptSet` for `a^2` lies `≥ 2` in `ℓ_∞` from
  the 4 inliers (`forStabAt ⊤ ... 0 = forStab ⊤ ... = 2.3`).
- **Section 3.1.1 & Appendix A.1 (`L643`, `L1364`)**: `QIO` feasibility of `a^1, a^2` at
  `θ = 0.5, τ = 0.3`, and `(10)` optimality `τ^* = 0.2` at `a^1` (row minima `0.2, 0.3, 2, 2`).
- **Examples 4–5 (`L868–872`, `L1551–1555`)**: `Dbar`, `Dtilde`, LP-relaxation optimality,
  `{0..3} × {0, 1}` all-one submatrix, `Clique` optimality, `![-0.5, -0.5] ∈ qioCostSet 1 ⊤`,
  refutation at `p = ⊤` (`‖![-0.5, -0.5]‖_∞ = 0.5 ≠ 1`), and scaled `![-1, -1] ∈ qioCostSet ⊤ ⊤`.

## Main declarations

`exBoxA`, `exBoxb`, `exBoxA_isRegularForwardLP`, `ex1_ioPrev_optimal_a1`,
`ex1_ioPrevOptCostSet_eq`, `ex1_shifted_ioPrev_optimal_a2`, `ex1_shifted_ioPrevOptCostSet_eq`,
`ex2_ioPrev_optimal_a2`, `ex2_ioPrevOptCostSet_eq`, `ex3_forward_opt_point_and_distances`,
`sec3_L643_qio_feasible_a1_a2`, `appxA_L1364_qioMinTau_optimal_a1`,
`appxA_L1364_qioMinTau_row_values`, `ex4_isDbarMatrix`, `ex4_allOneSubmatrix_and_biclique`,
`ex4_literal_inf_norm_counterexample`, `ex4_qio_feasible_l1_repaired`,
`ex4_qio_feasible_linf_repaired`, `ex5_isDtildeMatrix`, `ex5_alphaLP_optimal`.

## Source correspondence

- `main.tex` (`arXiv:1908.02376v2`):
  Examples 1–3 (`L312–323`), Section 3.1.1 check (`L643`), Example 4 (`L868–872`),
  Appendix A.1 check (`L1364`), and Example 5 (`L1551–1555`).

## Formalization notes

In Example 4 (`main.tex:870`), the text writes `0.5 a^1 + 0.5 a^1 = [-0.5, -0.5]'`
(index typo for `a^2` on the second term) and asserts `QIO` feasibility under `‖·‖_p = ‖·‖_∞`,
whereas `‖[-0.5, -0.5]'‖_∞ = 0.5 ≠ 1`. See `ex4_literal_inf_norm_counterexample` together with
the `ℓ_1` (`ex4_qio_feasible_l1_repaired`) and scaled `ℓ_∞` (`ex4_qio_feasible_linf_repaired`)
repairs.
-/

public section

namespace Papers.arxiv_1908_02376

open scoped Matrix
open LinearProgramming

/-! ### Forward box `[0, 2.5]^2` and example datasets -/

section ExampleData

/-- Constraint matrix `A ∈ ℝ^{4 × 2}` defining `[0, 2.5]^2` in Examples 1–5. -/
def exBoxA : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![ ![0, -1], ![-1, 0], ![0, 1], ![1, 0] ]
lemma exBoxA_def : exBoxA = Matrix.of ![ ![0, -1], ![-1, 0], ![0, 1], ![1, 0] ] := by rfl

/-- Right-hand side `b = [-2.5, -2.5, 0, 0]'` defining `[0, 2.5]^2` in Examples 1–5. -/
def exBoxb : Fin 4 → ℝ := ![-2.5, -2.5, 0, 0]
lemma exBoxb_def : exBoxb = ![-2.5, -2.5, 0, 0] := by rfl

/-- First row vector `a^1 = ![0, -1]` of `exBoxA`. -/
def exA1 : Fin 2 → ℝ := ![0, -1]
lemma exA1_def : exA1 = ![0, -1] := by rfl

/-- Second row vector `a^2 = ![-1, 0]` of `exBoxA`. -/
def exA2 : Fin 2 → ℝ := ![-1, 0]
lemma exA2_def : exA2 = ![-1, 0] := by rfl

/-- Third row vector `a^3 = ![0, 1]` of `exBoxA`. -/
def exA3 : Fin 2 → ℝ := ![0, 1]
lemma exA3_def : exA3 = ![0, 1] := by rfl

/-- Fourth row vector `a^4 = ![1, 0]` of `exBoxA`. -/
def exA4 : Fin 2 → ℝ := ![1, 0]
lemma exA4_def : exA4 = ![1, 0] := by rfl

/-- Initial 4-point dataset in Example 1 (`Example:Inv_Instability_shift`). -/
def ex1Xhat : Fin 4 → Fin 2 → ℝ := ![ ![2, 2.3], ![2.2, 2.3], ![2.2, 2], ![2, 2] ]
lemma ex1Xhat_def : ex1Xhat = ![ ![2, 2.3], ![2.2, 2.3], ![2.2, 2], ![2, 2] ] := by rfl

/-- Shifted 4-point dataset in Example 1 (`Example:Inv_Instability_shift`). -/
def ex1ShiftXhat : Fin 4 → Fin 2 → ℝ := ![ ![2, 2.3], ![2.3, 2.2], ![2.3, 1.9], ![2, 2] ]
lemma ex1ShiftXhat_def :
    ex1ShiftXhat = ![ ![2, 2.3], ![2.3, 2.2], ![2.3, 1.9], ![2, 2] ] := by rfl

/-- 5-point dataset with outlier `![2.2, 0.3]` in Examples 2–5. -/
def ex2Xhat : Fin 5 → Fin 2 → ℝ := ![ ![2, 2.3], ![2.2, 2.3], ![2.2, 2], ![2, 2], ![2.2, 0.3] ]
lemma ex2Xhat_def :
    ex2Xhat = ![ ![2, 2.3], ![2.2, 2.3], ![2.2, 2], ![2, 2], ![2.2, 0.3] ] := by rfl

private lemma exBoxA_mulVec (x : Fin 2 → ℝ) (i : Fin 4) :
    (exBoxA *ᵥ x) i = match i with | 0 => -x 1 | 1 => -x 0 | 2 => x 1 | 3 => x 0 := by
  fin_cases i <;> simp [exBoxA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma exBoxA_feasible_iff {x : Fin 2 → ℝ} :
    IsFreeIneqPrimalFeasible exBoxA exBoxb x ↔ 0 ≤ x 0 ∧ x 0 ≤ 2.5 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2.5 := by
  rw [isFreeIneqPrimalFeasible_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h0u, h1, h1u⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    norm_num [exBoxA_mulVec, exBoxb] at h0 h1 h2 h3; exact ⟨h3, by linarith, h2, by linarith⟩
  · fin_cases i <;> norm_num [exBoxA_mulVec, exBoxb] <;> linarith

/-- The `[0, 2.5]^2` forward LP `(exBoxA, exBoxb)` satisfies `IsRegularForwardLP ⊤`. -/
theorem exBoxA_isRegularForwardLP : IsRegularForwardLP ⊤ exBoxA exBoxb := by
  rw [isRegularForwardLP_iff]
  refine ⟨?_, ?_, isNonredundantConstraints_iff.mpr fun i ↦ ?_,
    isNormalizedRows_iff.mpr fun i ↦ ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ))]
    refine ⟨2.5, fun x hx ↦ ?_⟩
    obtain ⟨hx0, hx0u, hx1, hx1u⟩ := exBoxA_feasible_iff.mp hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j; fin_cases j <;> simp [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith
  · refine ⟨fun _ ↦ 1, mem_interior.mpr ⟨Metric.ball (fun _ ↦ 1) 0.5, fun x hx ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hx
    have h0 := abs_lt.mp (by simpa [Real.dist_eq] using hx 0)
    have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hx 1)
    exact exBoxA_feasible_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · let ws : Fin 4 → Fin 2 → ℝ := ![ ![1, 3], ![3, 1], ![1, -1], ![-1, 1] ]
    refine ⟨ws i, fun j hj ↦ ?_, by fin_cases i <;> norm_num [ws, exBoxA_mulVec, exBoxb]⟩
    fin_cases i <;> fin_cases j <;>
      first | exact False.elim (hj rfl) | norm_num [ws, exBoxA_mulVec, exBoxb]
  · rw [PiLp.norm_eq_ciSup]; let idx : Fin 4 → Fin 2 := ![1, 0, 1, 0]
    exact le_antisymm (ciSup_le fun j ↦ by fin_cases i <;> fin_cases j <;> norm_num [exBoxA])
      (le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) (idx i)
        (by fin_cases i <;> norm_num [idx, exBoxA]))

/-- Every constraint row of `exBoxA` has unit `ℓ_1` norm. -/
theorem exBoxA_isNormalizedRows_one : IsNormalizedRows 1 exBoxA :=
  isNormalizedRows_iff.mpr fun i ↦ by
    rw [PiLp.norm_eq_sum (by norm_num)]; fin_cases i <;> norm_num [exBoxA, Fin.sum_univ_two]

end ExampleData

/-! ### Complementary-slackness and `ℓ_∞` norm helpers on `[0, 2.5]^2` -/

section Helpers

private lemma norm_fin2_eq (v : Fin 2 → ℝ) : ‖v‖ = max |v 0| |v 1| := by
  rw [← PiLp.norm_toLp v, PiLp.norm_eq_ciSup]
  refine le_antisymm (ciSup_le fun j ↦ by fin_cases j <;> simp [Real.norm_eq_abs]) ?_
  rcases le_total |v 0| |v 1| with h | h <;>
    [exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) 1
      (by simp [Real.norm_eq_abs, max_eq_right h]);
     exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) 0
      (by simp [Real.norm_eq_abs, max_eq_left h])]

private lemma norm_toLp_top_fin2 (v : Fin 2 → ℝ) : ‖WithLp.toLp ⊤ v‖ = max |v 0| |v 1| := by
  rw [PiLp.norm_toLp, norm_fin2_eq]

private lemma exBoxA_dual_feasible_iff {c : Fin 2 → ℝ} {y : Fin 4 → ℝ} :
    IsFreeIneqDualFeasible exBoxA c y ↔ (-y 1 + y 3 = c 0 ∧ -y 0 + y 2 = c 1) ∧ ∀ i, 0 ≤ y i := by
  rw [isFreeIneqDualFeasible_iff]; refine and_congr_left fun _ ↦ ?_
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four, exBoxA]
  norm_num

private lemma norm_toLp_top_fin2_eq_one_cases {c : Fin 2 → ℝ}
    (h : ‖WithLp.toLp ⊤ c‖ = 1) : c 1 = -1 ∨ c 1 = 1 ∨ c 0 = -1 ∨ c 0 = 1 := by
  rw [norm_toLp_top_fin2] at h
  rcases le_total |c 0| |c 1| with h01 | h01
  · rw [max_eq_right h01, abs_eq (by norm_num)] at h; rcases h with h | h <;> simp [h]
  · rw [max_eq_left h01, abs_eq (by norm_num)] at h; rcases h with h | h <;> simp [h]

private lemma norm_top_ge_of_dual_cs {c xk epsk : Fin 2 → ℝ} {y : Fin 4 → ℝ}
    (hy : IsFreeIneqDualFeasible exBoxA c y)
    (hx : IsFreeIneqPrimalFeasible exBoxA exBoxb (xk - epsk))
    (hcs : c ⬝ᵥ (xk - epsk) = exBoxb ⬝ᵥ y) :
    (c 1 < 0 → |xk 1 - 2.5| ≤ ‖epsk‖) ∧ (0 < c 1 → |xk 1| ≤ ‖epsk‖) ∧
      (c 0 < 0 → |xk 0 - 2.5| ≤ ‖epsk‖) ∧ (0 < c 0 → |xk 0| ≤ ‖epsk‖) := by
  obtain ⟨⟨hc0, hc1⟩, hy0⟩ := exBoxA_dual_feasible_iff.mp hy
  have hcs_i := (freeIneq_complementary_slackness_iff hx hy).mp hcs
  have hle (j : Fin 2) : |epsk j| ≤ ‖epsk‖ := by
    simpa [PiLp.norm_toLp, Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ epsk) j
  have go (i : Fin 4) (hpos : 0 < y i) : (exBoxA *ᵥ (xk - epsk)) i = exBoxb i := by
    have h := (mul_eq_zero.mp (hcs_i i)).resolve_right (ne_of_gt hpos); linarith
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have h := go 0 (by linarith [hy0 2]); norm_num [exBoxA_mulVec, exBoxb] at h
    simpa [show epsk 1 = xk 1 - 2.5 by linarith] using hle 1
  · have h := go 2 (by linarith [hy0 0]); norm_num [exBoxA_mulVec, exBoxb] at h
    simpa [show epsk 1 = xk 1 by linarith] using hle 1
  · have h := go 1 (by linarith [hy0 3]); norm_num [exBoxA_mulVec, exBoxb] at h
    simpa [show epsk 0 = xk 0 - 2.5 by linarith] using hle 0
  · have h := go 3 (by linarith [hy0 1]); norm_num [exBoxA_mulVec, exBoxb] at h
    simpa [show epsk 0 = xk 0 by linarith] using hle 0

private lemma ioPrev_obj_ge_facet {kIdx : Type*} [Fintype kIdx] {xhat : kIdx → Fin 2 → ℝ}
    {c : Fin 2 → ℝ} {eps : kIdx → Fin 2 → ℝ} {y : Fin 4 → ℝ}
    (hf : IsIOPrevFeasible ⊤ exBoxA exBoxb xhat c eps y) :
    (c 1 < 0 → ∑ k : kIdx, |xhat k 1 - 2.5| ≤ ioPrevObj ⊤ eps) ∧
      (0 < c 1 → ∑ k : kIdx, |xhat k 1| ≤ ioPrevObj ⊤ eps) ∧
      (c 0 < 0 → ∑ k : kIdx, |xhat k 0 - 2.5| ≤ ioPrevObj ⊤ eps) ∧
      (0 < c 0 → ∑ k : kIdx, |xhat k 0| ≤ ioPrevObj ⊤ eps) := by
  obtain ⟨hy, hpr, hcs, -⟩ := isIOPrevFeasible_iff.mp hf
  have g k := norm_top_ge_of_dual_cs hy (hpr k) (hcs k)
  simp only [ioPrevObj_def, PiLp.norm_toLp]
  exact ⟨fun hc ↦ Finset.sum_le_sum fun k _ ↦ (g k).1 hc,
    fun hc ↦ Finset.sum_le_sum fun k _ ↦ (g k).2.1 hc,
    fun hc ↦ Finset.sum_le_sum fun k _ ↦ (g k).2.2.1 hc,
    fun hc ↦ Finset.sum_le_sum fun k _ ↦ (g k).2.2.2 hc⟩

private lemma exBoxA_ioPrev_feasible_top {kIdx : Type*} {xhat eps : kIdx → Fin 2 → ℝ}
    {c : Fin 2 → ℝ} {y : Fin 4 → ℝ} (hd : -y 1 + y 3 = c 0 ∧ -y 0 + y 2 = c 1)
    (hy : ∀ i, 0 ≤ y i)
    (hpr : ∀ k, 0 ≤ xhat k 0 - eps k 0 ∧ xhat k 0 - eps k 0 ≤ 2.5 ∧
      0 ≤ xhat k 1 - eps k 1 ∧ xhat k 1 - eps k 1 ≤ 2.5)
    (hcs : ∀ k, c ⬝ᵥ (xhat k - eps k) = exBoxb ⬝ᵥ y) (hnorm : max |c 0| |c 1| = 1) :
    IsIOPrevFeasible ⊤ exBoxA exBoxb xhat c eps y :=
  isIOPrevFeasible_iff.mpr ⟨exBoxA_dual_feasible_iff.mpr ⟨hd, hy⟩,
    fun k ↦ exBoxA_feasible_iff.mpr (by simpa only [Pi.sub_apply] using hpr k), hcs,
    by rw [norm_toLp_top_fin2]; exact hnorm⟩

private lemma ioPrev_lower_bound_of_facets {kIdx : Type*} [Fintype kIdx]
    {xhat : kIdx → Fin 2 → ℝ} {c : Fin 2 → ℝ} {eps : kIdx → Fin 2 → ℝ} {y : Fin 4 → ℝ}
    {L : ℝ} (hf : IsIOPrevFeasible ⊤ exBoxA exBoxb xhat c eps y)
    (h0 : L ≤ ∑ k : kIdx, |xhat k 1 - 2.5|) (h1 : L ≤ ∑ k : kIdx, |xhat k 1|)
    (h2 : L ≤ ∑ k : kIdx, |xhat k 0 - 2.5|) (h3 : L ≤ ∑ k : kIdx, |xhat k 0|) :
    L ≤ ioPrevObj ⊤ eps := by
  have hg := ioPrev_obj_ge_facet hf
  rcases norm_toLp_top_fin2_eq_one_cases (isIOPrevFeasible_iff.mp hf).2.2.2 with h | h | h | h
  · exact h0.trans (hg.1 (by linarith))
  · exact h1.trans (hg.2.1 (by linarith))
  · exact h2.trans (hg.2.2.1 (by linarith))
  · exact h3.trans (hg.2.2.2 (by linarith))

private lemma exBoxA_ioPrevOpt_unique_row1 {kIdx : Type*} [Fintype kIdx]
    {xhat eps2 : kIdx → Fin 2 → ℝ} {L : ℝ}
    (hopt2 : IsIOPrevOptimal ⊤ ⊤ exBoxA exBoxb xhat exA2 eps2 ![0, 1, 0, 0] ∧
      ioPrevObj ⊤ eps2 = L)
    (h0 : L < ∑ k : kIdx, |xhat k 1 - 2.5|) (h1 : L < ∑ k : kIdx, |xhat k 1|)
    (h3 : L < ∑ k : kIdx, |xhat k 0|)
    (hneg : L < ∑ k : kIdx, max |xhat k 0 - 2.5| |xhat k 1 - 2.5|)
    (hpos : L < ∑ k : kIdx, max |xhat k 0 - 2.5| |xhat k 1|) :
    ioPrevOptCostSet ⊤ ⊤ exBoxA exBoxb xhat = {exA2} := by
  ext c; rw [mem_ioPrevOptCostSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨eps, y, hopt⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨eps2, ![0, 1, 0, 0], hopt2.1⟩⟩
  obtain ⟨hf, hmin⟩ := isIOPrevOptimal_iff.mp hopt
  have hle : ioPrevObj ⊤ eps ≤ L :=
    (hmin _ _ _ (isIOPrevOptimal_iff.mp hopt2.1).1).trans_eq hopt2.2
  obtain ⟨hy, hpr, hcs, hnorm⟩ := isIOPrevFeasible_iff.mp hf
  have hg := ioPrev_obj_ge_facet hf
  rcases norm_toLp_top_fin2_eq_one_cases hnorm with hc1n | hc1 | hc0n | hc0
  · linarith [hg.1 (by linarith)]
  · linarith [hg.2.1 (by linarith)]
  · by_contra hcne
    have hc1ne : c 1 ≠ 0 := fun h1 ↦ hcne (by ext j; fin_cases j <;> simp [h1, hc0n, exA2])
    simp only [ioPrevObj_def, PiLp.norm_toLp] at hle
    rcases lt_or_gt_of_ne hc1ne with hc1lt | hc1gt
    · have hs : ∑ k : kIdx, max |xhat k 0 - 2.5| |xhat k 1 - 2.5| ≤ ∑ k : kIdx, ‖eps k‖ :=
        Finset.sum_le_sum fun k _ ↦ max_le ((norm_top_ge_of_dual_cs hy (hpr k)
          (hcs k)).2.2.1 (by linarith)) ((norm_top_ge_of_dual_cs hy (hpr k) (hcs k)).1 hc1lt)
      linarith
    · have hs : ∑ k : kIdx, max |xhat k 0 - 2.5| |xhat k 1| ≤ ∑ k : kIdx, ‖eps k‖ :=
        Finset.sum_le_sum fun k _ ↦ max_le ((norm_top_ge_of_dual_cs hy (hpr k)
          (hcs k)).2.2.1 (by linarith)) ((norm_top_ge_of_dual_cs hy (hpr k) (hcs k)).2.1 hc1gt)
      linarith
  · linarith [hg.2.2.2 (by linarith)]

private lemma exBoxA_qio_feasible_top {kIdx : Type*} [Fintype kIdx]
    {xhat eps : kIdx → Fin 2 → ℝ} {τ θ : ℝ} {c : Fin 2 → ℝ} {y : Fin 4 → ℝ}
    {S : Finset kIdx} (hd : -y 1 + y 3 = c 0 ∧ -y 0 + y 2 = c 1) (hy : ∀ i, 0 ≤ y i)
    (hpr : ∀ k ∈ S, 0 ≤ xhat k 0 - eps k 0 ∧ xhat k 0 - eps k 0 ≤ 2.5 ∧
      0 ≤ xhat k 1 - eps k 1 ∧ xhat k 1 - eps k 1 ≤ 2.5)
    (hcs : ∀ k ∈ S, c ⬝ᵥ (xhat k - eps k) = exBoxb ⬝ᵥ y)
    (heps : ∀ k ∈ S, max |eps k 0| |eps k 1| ≤ τ)
    (hcard : θ * (Fintype.card kIdx : ℝ) ≤ S.card) (hnorm : max |c 0| |c 1| = 1) :
    IsQIOFeasible ⊤ ⊤ exBoxA exBoxb xhat τ θ c eps y S :=
  isQIOFeasible_iff.mpr ⟨exBoxA_dual_feasible_iff.mpr ⟨hd, hy⟩,
    fun k hk ↦ exBoxA_feasible_iff.mpr (by simpa only [Pi.sub_apply] using hpr k hk), hcs,
    fun k hk ↦ by rw [norm_toLp_top_fin2]; exact heps k hk, hcard,
    by rw [norm_toLp_top_fin2]; exact hnorm⟩

end Helpers

/-! ### Examples 1 and 2 (`Example:Inv_Instability_shift`, `Example:Inv_Instability_outlier`) -/

section ExamplesOneAndTwo

private lemma exBoxA_ioPrev_feasible_row0 {kIdx : Type*} {xhat eps : kIdx → Fin 2 → ℝ}
    (hx : ∀ k, xhat k 1 - eps k 1 = 2.5 ∧ 0 ≤ xhat k 0 - eps k 0 ∧ xhat k 0 - eps k 0 ≤ 2.5) :
    IsIOPrevFeasible ⊤ exBoxA exBoxb xhat exA1 eps ![1, 0, 0, 0] :=
  exBoxA_ioPrev_feasible_top (by norm_num [exA1]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun k ↦ ⟨(hx k).2.1, (hx k).2.2, by linarith [(hx k).1], by linarith [(hx k).1]⟩)
    (fun k ↦ by
      have h := (hx k).1
      norm_num [exA1, exBoxb, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, Pi.sub_apply]
      linarith) (by norm_num [exA1])

private lemma exBoxA_ioPrev_feasible_row1 {kIdx : Type*} {xhat eps : kIdx → Fin 2 → ℝ}
    (hx : ∀ k, xhat k 0 - eps k 0 = 2.5 ∧ 0 ≤ xhat k 1 - eps k 1 ∧ xhat k 1 - eps k 1 ≤ 2.5) :
    IsIOPrevFeasible ⊤ exBoxA exBoxb xhat exA2 eps ![0, 1, 0, 0] :=
  exBoxA_ioPrev_feasible_top (by norm_num [exA2]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun k ↦ ⟨by linarith [(hx k).1], by linarith [(hx k).1], (hx k).2.1, (hx k).2.2⟩)
    (fun k ↦ by
      have h := (hx k).1
      norm_num [exA2, exBoxb, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, Pi.sub_apply]
      linarith) (by norm_num [exA2])

private lemma exBoxA_ioPrev_optimal_row1 {kIdx : Type*} [Fintype kIdx]
    {xhat eps2 : kIdx → Fin 2 → ℝ} {L : ℝ}
    (hpr : ∀ k, xhat k 0 - eps2 k 0 = 2.5 ∧ 0 ≤ xhat k 1 - eps2 k 1 ∧
      xhat k 1 - eps2 k 1 ≤ 2.5)
    (hobj : ioPrevObj ⊤ eps2 = L)
    (h0 : L ≤ ∑ k : kIdx, |xhat k 1 - 2.5|) (h1 : L ≤ ∑ k : kIdx, |xhat k 1|)
    (h2 : L ≤ ∑ k : kIdx, |xhat k 0 - 2.5|) (h3 : L ≤ ∑ k : kIdx, |xhat k 0|) :
    IsIOPrevOptimal ⊤ ⊤ exBoxA exBoxb xhat exA2 eps2 ![0, 1, 0, 0] ∧ ioPrevObj ⊤ eps2 = L :=
  ⟨isIOPrevOptimal_iff.mpr ⟨exBoxA_ioPrev_feasible_row1 hpr,
    fun _ _ _ hf ↦ hobj.le.trans (ioPrev_lower_bound_of_facets hf h0 h1 h2 h3)⟩, hobj⟩

/-- On the initial 4-point dataset of Example 1, `a^1 = ![0, -1]` is optimal for `IO_prev`
with objective value `1.4` and perturbations `![0, -0.2], ![0, -0.2], ![0, -0.5],
![0, -0.5]`. -/
theorem ex1_ioPrev_optimal_a1 :
    let eps1 : Fin 4 → Fin 2 → ℝ := ![ ![0, -0.2], ![0, -0.2], ![0, -0.5], ![0, -0.5] ]
    IsIOPrevOptimal ⊤ ⊤ exBoxA exBoxb ex1Xhat exA1 eps1 ![1, 0, 0, 0] ∧
      ioPrevObj ⊤ eps1 = 1.4 := by
  have hobj : ioPrevObj ⊤
      (![ ![0, -0.2], ![0, -0.2], ![0, -0.5], ![0, -0.5] ] : Fin 4 → Fin 2 → ℝ) = 1.4 := by
    simp only [ioPrevObj_def, PiLp.norm_toLp, Fin.sum_univ_four, norm_fin2_eq]; norm_num
  refine ⟨isIOPrevOptimal_iff.mpr ⟨exBoxA_ioPrev_feasible_row0 fun k ↦ by
      fin_cases k <;> norm_num [ex1Xhat], fun _ _ _ hf ↦ hobj.le.trans ?_⟩, hobj⟩
  apply ioPrev_lower_bound_of_facets hf <;> norm_num [Fin.sum_univ_four, ex1Xhat]

/-- Uniqueness for Example 1 (initial dataset): `exA1 = ![0, -1]` is the unique optimal cost
vector for `IO_prev`, i.e. `ioPrevOptCostSet ⊤ ⊤ exBoxA exBoxb ex1Xhat = {exA1}`. -/
theorem ex1_ioPrevOptCostSet_eq : ioPrevOptCostSet ⊤ ⊤ exBoxA exBoxb ex1Xhat = {exA1} := by
  ext c; rw [mem_ioPrevOptCostSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨eps, y, hopt⟩ ↦ ?_, fun hEq ↦ hEq ▸
    ⟨![ ![0, -0.2], ![0, -0.2], ![0, -0.5], ![0, -0.5] ], ![1, 0, 0, 0],
      ex1_ioPrev_optimal_a1.1⟩⟩
  obtain ⟨hf, hmin⟩ := isIOPrevOptimal_iff.mp hopt
  have hle : ioPrevObj ⊤ eps ≤ 1.4 :=
    (hmin _ _ _ (isIOPrevOptimal_iff.mp ex1_ioPrev_optimal_a1.1).1).trans_eq
      ex1_ioPrev_optimal_a1.2
  obtain ⟨hy, hpr, hcs, hnorm⟩ := isIOPrevFeasible_iff.mp hf
  have hg := ioPrev_obj_ge_facet hf
  rcases norm_toLp_top_fin2_eq_one_cases hnorm with hc1n | hc1 | hc0n | hc0
  · by_contra hcne
    have hc0ne : c 0 ≠ 0 := fun h0 ↦ hcne (by ext j; fin_cases j <;> simp [h0, hc1n, exA1])
    have hlb (k : Fin 4) : |ex1Xhat k 1 - 2.5| ≤ ‖eps k‖ :=
      (norm_top_ge_of_dual_cs hy (hpr k) (hcs k)).1 (by linarith)
    simp only [ioPrevObj_def, PiLp.norm_toLp, Fin.sum_univ_four] at hle
    rcases lt_or_gt_of_ne hc0ne with hc0lt | hc0gt
    · have h0 := (norm_top_ge_of_dual_cs hy (hpr 0) (hcs 0)).2.2.1 hc0lt
      have h1 := hlb 1; have h2 := hlb 2; have h3 := hlb 3
      norm_num [ex1Xhat] at h0 h1 h2 h3; linarith
    · have h0 := (norm_top_ge_of_dual_cs hy (hpr 0) (hcs 0)).2.2.2 hc0gt
      have hnn (k : Fin 4) : 0 ≤ ‖eps k‖ := norm_nonneg _
      norm_num [ex1Xhat] at h0; linarith [hnn 1, hnn 2, hnn 3]
  · have h := hg.2.1 (by linarith); norm_num [Fin.sum_univ_four, ex1Xhat] at h; linarith
  · have h := hg.2.2.1 (by linarith); norm_num [Fin.sum_univ_four, ex1Xhat] at h; linarith
  · have h := hg.2.2.2 (by linarith); norm_num [Fin.sum_univ_four, ex1Xhat] at h; linarith

/-- On the initial 4-point dataset of Example 1, `a^2`, `a^3`, and `a^4` have minimum feasible
`IO_prev` objective values `1.6`, `8.6`, and `8.4`, respectively (all strictly above `1.4`). -/
theorem ex1_ioPrev_other_rows_min :
    ((∃ eps y, IsIOPrevFeasible ⊤ exBoxA exBoxb ex1Xhat exA2 eps y ∧ ioPrevObj ⊤ eps = 1.6) ∧
      (∀ eps y, IsIOPrevFeasible ⊤ exBoxA exBoxb ex1Xhat exA2 eps y → 1.6 ≤ ioPrevObj ⊤ eps)) ∧
    ((∃ eps y, IsIOPrevFeasible ⊤ exBoxA exBoxb ex1Xhat exA3 eps y ∧ ioPrevObj ⊤ eps = 8.6) ∧
      (∀ eps y, IsIOPrevFeasible ⊤ exBoxA exBoxb ex1Xhat exA3 eps y → 8.6 ≤ ioPrevObj ⊤ eps)) ∧
    ((∃ eps y, IsIOPrevFeasible ⊤ exBoxA exBoxb ex1Xhat exA4 eps y ∧ ioPrevObj ⊤ eps = 8.4) ∧
      (∀ eps y, IsIOPrevFeasible ⊤ exBoxA exBoxb ex1Xhat exA4 eps y →
        8.4 ≤ ioPrevObj ⊤ eps)) := by
  refine ⟨⟨⟨![ ![-0.5, 0], ![-0.3, 0], ![-0.3, 0], ![-0.5, 0] ], ![0, 1, 0, 0],
      exBoxA_ioPrev_feasible_row1 (fun k ↦ by fin_cases k <;> norm_num [ex1Xhat]),
      by simp only [ioPrevObj_def, PiLp.norm_toLp, Fin.sum_univ_four, norm_fin2_eq]; norm_num⟩,
    fun _ _ hf ↦ by
      have h := (ioPrev_obj_ge_facet hf).2.2.1 (by norm_num [exA2])
      norm_num [Fin.sum_univ_four, ex1Xhat] at h; linarith⟩,
    ⟨⟨![ ![0, 2.3], ![0, 2.3], ![0, 2], ![0, 2] ], ![0, 0, 1, 0],
      exBoxA_ioPrev_feasible_top (by norm_num [exA3]) (fun i ↦ by fin_cases i <;> norm_num)
        (fun k ↦ by fin_cases k <;> norm_num [ex1Xhat]) (fun k ↦ by fin_cases k <;> norm_num
          [exA3, ex1Xhat, exBoxb, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four])
        (by norm_num [exA3]),
      by simp only [ioPrevObj_def, PiLp.norm_toLp, Fin.sum_univ_four, norm_fin2_eq]; norm_num⟩,
    fun _ _ hf ↦ by
      have h := (ioPrev_obj_ge_facet hf).2.1 (by norm_num [exA3])
      norm_num [Fin.sum_univ_four, ex1Xhat] at h; linarith⟩,
    ⟨⟨![ ![2, 0], ![2.2, 0], ![2.2, 0], ![2, 0] ], ![0, 0, 0, 1],
      exBoxA_ioPrev_feasible_top (by norm_num [exA4]) (fun i ↦ by fin_cases i <;> norm_num)
        (fun k ↦ by fin_cases k <;> norm_num [ex1Xhat]) (fun k ↦ by fin_cases k <;> norm_num
          [exA4, ex1Xhat, exBoxb, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four])
        (by norm_num [exA4]),
      by simp only [ioPrevObj_def, PiLp.norm_toLp, Fin.sum_univ_four, norm_fin2_eq]; norm_num⟩,
    fun _ _ hf ↦ by
      have h := (ioPrev_obj_ge_facet hf).2.2.2 (by norm_num [exA4])
      norm_num [Fin.sum_univ_four, ex1Xhat] at h; linarith⟩⟩

/-- Under the small data shifts in Example 1, `a^2 = ![-1, 0]` becomes optimal for `IO_prev`
with objective value `1.4` and perturbations `![-0.5, 0], ![-0.2, 0], ![-0.2, 0],
![-0.5, 0]`. -/
theorem ex1_shifted_ioPrev_optimal_a2 :
    let eps2 : Fin 4 → Fin 2 → ℝ := ![ ![-0.5, 0], ![-0.2, 0], ![-0.2, 0], ![-0.5, 0] ]
    IsIOPrevOptimal ⊤ ⊤ exBoxA exBoxb ex1ShiftXhat exA2 eps2 ![0, 1, 0, 0] ∧
      ioPrevObj ⊤ eps2 = 1.4 := by
  apply exBoxA_ioPrev_optimal_row1 (fun k ↦ by fin_cases k <;> norm_num [ex1ShiftXhat])
    (by simp only [ioPrevObj_def, PiLp.norm_toLp, Fin.sum_univ_four, norm_fin2_eq]; norm_num)
    <;> norm_num [Fin.sum_univ_four, ex1ShiftXhat]

/-- Uniqueness for Example 1 (shifted dataset): `exA2 = ![-1, 0]` is the unique optimal cost
vector for `IO_prev`, i.e. `ioPrevOptCostSet ⊤ ⊤ exBoxA exBoxb ex1ShiftXhat = {exA2}`. -/
theorem ex1_shifted_ioPrevOptCostSet_eq :
    ioPrevOptCostSet ⊤ ⊤ exBoxA exBoxb ex1ShiftXhat = {exA2} := by
  apply exBoxA_ioPrevOpt_unique_row1 ex1_shifted_ioPrev_optimal_a2
    <;> norm_num [Fin.sum_univ_four, ex1ShiftXhat]

/-- On the shifted dataset of Example 1, `a^1 = ![0, -1]` has minimum feasible `IO_prev`
objective value `1.6` (no longer optimal). -/
theorem ex1_shifted_ioPrev_a1_min :
    (∃ eps y, IsIOPrevFeasible ⊤ exBoxA exBoxb ex1ShiftXhat exA1 eps y ∧ ioPrevObj ⊤ eps = 1.6) ∧
      (∀ eps y,
        IsIOPrevFeasible ⊤ exBoxA exBoxb ex1ShiftXhat exA1 eps y → 1.6 ≤ ioPrevObj ⊤ eps) :=
  ⟨⟨![ ![0, -0.2], ![0, -0.3], ![0, -0.6], ![0, -0.5] ], ![1, 0, 0, 0],
    exBoxA_ioPrev_feasible_row0 (fun k ↦ by fin_cases k <;> norm_num [ex1ShiftXhat]),
    by simp only [ioPrevObj_def, PiLp.norm_toLp, Fin.sum_univ_four, norm_fin2_eq]; norm_num⟩,
  fun _ _ hf ↦ by
    have h := (ioPrev_obj_ge_facet hf).1 (by norm_num [exA1])
    norm_num [Fin.sum_univ_four, ex1ShiftXhat] at h; linarith⟩

/-- In Example 2 (adding outlier `![2.2, 0.3]`), `a^2 = ![-1, 0]` is optimal for `IO_prev`
with objective value `1.9` and perturbations `![-0.5, 0], ![-0.3, 0], ![-0.3, 0], ![-0.5, 0],
![-0.3, 0]`. -/
theorem ex2_ioPrev_optimal_a2 :
    let eps2 : Fin 5 → Fin 2 → ℝ :=
      ![ ![-0.5, 0], ![-0.3, 0], ![-0.3, 0], ![-0.5, 0], ![-0.3, 0] ]
    IsIOPrevOptimal ⊤ ⊤ exBoxA exBoxb ex2Xhat exA2 eps2 ![0, 1, 0, 0] ∧
      ioPrevObj ⊤ eps2 = 1.9 := by
  apply exBoxA_ioPrev_optimal_row1 (fun k ↦ by fin_cases k <;> norm_num [ex2Xhat])
    (by simp only [ioPrevObj_def, PiLp.norm_toLp, Fin.sum_univ_five, norm_fin2_eq]; norm_num)
    <;> norm_num [Fin.sum_univ_five, ex2Xhat]

/-- Uniqueness for Example 2: `exA2 = ![-1, 0]` is the unique optimal cost vector for
`IO_prev`, i.e. `ioPrevOptCostSet ⊤ ⊤ exBoxA exBoxb ex2Xhat = {exA2}`. -/
theorem ex2_ioPrevOptCostSet_eq : ioPrevOptCostSet ⊤ ⊤ exBoxA exBoxb ex2Xhat = {exA2} := by
  apply exBoxA_ioPrevOpt_unique_row1 ex2_ioPrev_optimal_a2
    <;> norm_num [Fin.sum_univ_five, ex2Xhat]

/-- In Example 2, `a^1 = ![0, -1]` has minimum feasible `IO_prev` objective value `3.6`
(`1.4 + 2.2`) and is therefore no longer optimal. -/
theorem ex2_ioPrev_a1_min :
    (∃ eps y, IsIOPrevFeasible ⊤ exBoxA exBoxb ex2Xhat exA1 eps y ∧ ioPrevObj ⊤ eps = 3.6) ∧
      (∀ eps y, IsIOPrevFeasible ⊤ exBoxA exBoxb ex2Xhat exA1 eps y → 3.6 ≤ ioPrevObj ⊤ eps) :=
  ⟨⟨![ ![0, -0.2], ![0, -0.2], ![0, -0.5], ![0, -0.5], ![0, -2.2] ], ![1, 0, 0, 0],
    exBoxA_ioPrev_feasible_row0 (fun k ↦ by fin_cases k <;> norm_num [ex2Xhat]),
    by simp only [ioPrevObj_def, PiLp.norm_toLp, Fin.sum_univ_five, norm_fin2_eq]; norm_num⟩,
  fun _ _ hf ↦ by
    have h := (ioPrev_obj_ge_facet hf).1 (by norm_num [exA1])
    norm_num [Fin.sum_univ_five, ex2Xhat] at h; linarith⟩

end ExamplesOneAndTwo

/-! ### Example 3 (`Example:FW_Instability`), Section 3.1.1 (`L643`), and Appendix A.1 (`L1364`) -/

section ExampleThreeAndQIO

private lemma ex3_freeIneqOptSet_a2 {x : Fin 2 → ℝ} :
    x ∈ freeIneqOptSet exBoxA exBoxb exA2 ↔ x 0 = 2.5 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2.5 := by
  rw [mem_freeIneqOptSet_iff, isFreeIneqPrimalOptimal_iff, exBoxA_feasible_iff]
  refine ⟨fun ⟨⟨_, _, h1, h1u⟩, ho⟩ ↦ ?_, fun ⟨h0, h1, h1u⟩ ↦ ⟨⟨by linarith, by linarith, h1, h1u⟩,
    fun x' hx' ↦ by obtain ⟨_, _, _, _⟩ := exBoxA_feasible_iff.mp hx'; norm_num [exA2, dotProduct,
      Fin.sum_univ_two]; linarith⟩⟩
  have hle := ho ![2.5, 0] (exBoxA_feasible_iff.mpr (by norm_num))
  norm_num [exA2, dotProduct, Fin.sum_univ_two] at hle; exact ⟨by linarith, h1, h1u⟩

/-- In Example 3, `![2.5, 0] ∈ freeIneqOptSet exBoxA exBoxb exA2` lies at `ℓ_∞` distance
`≥ 2` from the 4 inliers `{0, 1, 2, 3}`, with `forStabAt ⊤ ... exA2 0 = 2.3` and
`forStab ⊤ ... exA2 = 2.3`. -/
theorem ex3_forward_opt_point_and_distances :
    ![(2.5 : ℝ), 0] ∈ freeIneqOptSet exBoxA exBoxb exA2 ∧
      (∀ k ∈ ({0, 1, 2, 3} : Finset (Fin 5)),
        2 ≤ ‖WithLp.toLp ⊤ (ex2Xhat k - ![(2.5 : ℝ), 0])‖) ∧
      (∀ k : Fin 5, forStabAt ⊤ exBoxA exBoxb ex2Xhat exA2 k =
        match k with | 0 => 2.3 | 1 => 2.3 | 2 => 2 | 3 => 2 | 4 => 2.2) ∧
      forStab ⊤ exBoxA exBoxb ex2Xhat exA2 = 2.3 := by
  have hxstar : ![(2.5 : ℝ), 0] ∈ freeIneqOptSet exBoxA exBoxb exA2 :=
    ex3_freeIneqOptSet_a2.mpr (by norm_num)
  have hbd := exBoxA_isRegularForwardLP.isBounded
  have hne : (freeIneqOptSet exBoxA exBoxb exA2).Nonempty := ⟨![2.5, 0], hxstar⟩
  have hdist : ∀ k ∈ ({0, 1, 2, 3} : Finset (Fin 5)),
      2 ≤ ‖WithLp.toLp ⊤ (ex2Xhat k - ![(2.5 : ℝ), 0])‖ := fun k hk ↦ by
    fin_cases k <;> simp at hk <;> rw [norm_toLp_top_fin2] <;> norm_num [ex2Xhat]
  have hfor : ∀ k : Fin 5, forStabAt ⊤ exBoxA exBoxb ex2Xhat exA2 k =
      match k with | 0 => 2.3 | 1 => 2.3 | 2 => 2 | 3 => 2 | 4 => 2.2 := fun k ↦ by
    refine le_antisymm ((forStabAt_le_iff hbd hne).mpr fun x hx ↦ ?_) ?_
    · obtain ⟨hx0, hx1, hx1u⟩ := ex3_freeIneqOptSet_a2.mp hx
      rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun j ↦ ?_
      fin_cases k <;> fin_cases j <;> simp [Real.norm_eq_abs, abs_le, ex2Xhat] <;>
        constructor <;> linarith
    · have hle_k (k' : Fin 5) (x : Fin 2 → ℝ) (hx : x ∈ freeIneqOptSet exBoxA exBoxb exA2)
          {r : ℝ} (h : r ≤ max |ex2Xhat k' 0 - x 0| |ex2Xhat k' 1 - x 1|) :
          r ≤ forStabAt ⊤ exBoxA exBoxb ex2Xhat exA2 k' :=
        (by simpa only [norm_toLp_top_fin2, Pi.sub_apply] using h :
          r ≤ ‖WithLp.toLp ⊤ (ex2Xhat k' - x)‖).trans (norm_sub_le_forStabAt hbd hx)
      fin_cases k
      · exact hle_k _ ![2.5, 0] hxstar (by norm_num [ex2Xhat])
      · exact hle_k _ ![2.5, 0] hxstar (by norm_num [ex2Xhat])
      · exact hle_k _ ![2.5, 0] hxstar (by norm_num [ex2Xhat])
      · exact hle_k _ ![2.5, 0] hxstar (by norm_num [ex2Xhat])
      · exact hle_k _ ![2.5, 2.5] (ex3_freeIneqOptSet_a2.mpr (by norm_num))
          (by norm_num [ex2Xhat])
  have hle23 : ∀ k x, x ∈ freeIneqOptSet exBoxA exBoxb exA2 →
      ‖WithLp.toLp ⊤ (ex2Xhat k - x)‖ ≤ (2.3 : ℝ) := fun k x hx ↦
    (norm_sub_le_forStabAt hbd hx).trans (by rw [hfor k]; fin_cases k <;> norm_num)
  have hwit : (2.3 : ℝ) ∈ {r : ℝ | ∃ k x, x ∈ freeIneqOptSet exBoxA exBoxb exA2 ∧
      r = ‖WithLp.toLp ⊤ (ex2Xhat k - x)‖} :=
    ⟨0, ![2.5, 0], hxstar, by rw [norm_toLp_top_fin2]; norm_num [ex2Xhat]⟩
  refine ⟨hxstar, hdist, hfor, ?_⟩
  rw [forStab_def]
  exact le_antisymm (csSup_le ⟨2.3, hwit⟩ fun _ ⟨k, x, hx, hEq⟩ ↦ hEq ▸ hle23 k x hx)
    (le_csSup ⟨2.3, fun _ ⟨k, x, hx, hEq⟩ ↦ hEq ▸ hle23 k x hx⟩ hwit)

private lemma ex1_qio_a1 {τ : ℝ} (hτ : 0.2 ≤ τ) :
    let eps1 : Fin 4 → Fin 2 → ℝ := ![ ![0, -0.2], ![0, -0.2], 0, 0 ]
    IsQIOFeasible ⊤ ⊤ exBoxA exBoxb ex1Xhat τ 0.5 exA1 eps1 ![1, 0, 0, 0] {0, 1} ∧
      ∀ k ∈ ({0, 1} : Finset (Fin 4)), ‖WithLp.toLp ⊤ (eps1 k)‖ = 0.2 := by
  let eps1 : Fin 4 → Fin 2 → ℝ := ![ ![0, -0.2], ![0, -0.2], 0, 0 ]
  refine ⟨exBoxA_qio_feasible_top (by norm_num [exA1]) (fun i ↦ by fin_cases i <;> norm_num)
      (fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num [ex1Xhat, eps1])
      (fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num [exA1, ex1Xhat, eps1, exBoxb,
        dotProduct, Fin.sum_univ_two, Fin.sum_univ_four])
      (fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num [eps1] <;> linarith)
      (by norm_num) (by norm_num [exA1]),
    fun k hk ↦ by fin_cases k <;> simp at hk <;> rw [norm_toLp_top_fin2] <;> norm_num [eps1]⟩

private lemma ex1_qio_a2 :
    let eps2 : Fin 4 → Fin 2 → ℝ := ![ 0, ![-0.3, 0], ![-0.3, 0], 0 ]
    IsQIOFeasible ⊤ ⊤ exBoxA exBoxb ex1Xhat 0.3 0.5 exA2 eps2 ![0, 1, 0, 0] {1, 2} ∧
      ∀ k ∈ ({1, 2} : Finset (Fin 4)), ‖WithLp.toLp ⊤ (eps2 k)‖ = 0.3 := by
  let eps2 : Fin 4 → Fin 2 → ℝ := ![ 0, ![-0.3, 0], ![-0.3, 0], 0 ]
  refine ⟨exBoxA_qio_feasible_top (by norm_num [exA2]) (fun i ↦ by fin_cases i <;> norm_num)
      (fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num [ex1Xhat, eps2])
      (fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num [exA2, ex1Xhat, eps2, exBoxb,
        dotProduct, Fin.sum_univ_two, Fin.sum_univ_four])
      (fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num [eps2]) (by norm_num)
      (by norm_num [exA2]),
    fun k hk ↦ by fin_cases k <;> simp at hk <;> rw [norm_toLp_top_fin2] <;> norm_num [eps2]⟩

/-- Section 3 check (`L643`): on the initial 4-point dataset of Example 1 with `θ = 0.5`,
`τ = 0.3`, and `p = l = ⊤`, both `a^1` (on `{0, 1}`, errors `0.2`) and `a^2` (on `{1, 2}`,
errors `0.3`) belong to `qioCostSet`. -/
theorem sec3_L643_qio_feasible_a1_a2 :
    (∃ (eps1 : Fin 4 → Fin 2 → ℝ),
      IsQIOFeasible ⊤ ⊤ exBoxA exBoxb ex1Xhat 0.3 0.5 exA1 eps1 ![1, 0, 0, 0] {0, 1} ∧
      (∀ k ∈ ({0, 1} : Finset (Fin 4)), ‖WithLp.toLp ⊤ (eps1 k)‖ = 0.2)) ∧
    (∃ (eps2 : Fin 4 → Fin 2 → ℝ),
      IsQIOFeasible ⊤ ⊤ exBoxA exBoxb ex1Xhat 0.3 0.5 exA2 eps2 ![0, 1, 0, 0] {1, 2} ∧
      (∀ k ∈ ({1, 2} : Finset (Fin 4)), ‖WithLp.toLp ⊤ (eps2 k)‖ = 0.3)) ∧
    exA1 ∈ qioCostSet ⊤ ⊤ exBoxA exBoxb ex1Xhat 0.3 0.5 ∧
    exA2 ∈ qioCostSet ⊤ ⊤ exBoxA exBoxb ex1Xhat 0.3 0.5 :=
  ⟨⟨_, ex1_qio_a1 (by norm_num)⟩, ⟨_, ex1_qio_a2⟩,
    mem_qioCostSet_iff.mpr ⟨_, _, _, (ex1_qio_a1 (by norm_num)).1⟩,
    mem_qioCostSet_iff.mpr ⟨_, _, _, ex1_qio_a2.1⟩⟩

private lemma ex1_qioMinTau_lower_bound {τ : ℝ} {c : Fin 2 → ℝ} {eps : Fin 4 → Fin 2 → ℝ}
    {y : Fin 4 → ℝ} {S : Finset (Fin 4)}
    (hf : IsQIOMinTauFeasible ⊤ ⊤ exBoxA exBoxb ex1Xhat 0.5 τ c eps y S) :
    (c 1 < 0 → 0.2 ≤ τ) ∧ (0 < c 1 → 2 ≤ τ) ∧ (c 0 < 0 → 0.3 ≤ τ) ∧ (0 < c 0 → 2 ≤ τ) := by
  obtain ⟨hy, hpr, hcs, heps, hcard, -⟩ := isQIOFeasible_iff.mp (isQIOMinTauFeasible_iff.mp hf)
  have hne : S.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hcard
    norm_num [Fintype.card_fin] at hcard
  obtain ⟨k, hk⟩ := hne
  have hge := norm_top_ge_of_dual_cs hy (hpr k hk) (hcs k hk)
  have htau : ‖eps k‖ ≤ τ := by simpa only [PiLp.norm_toLp] using heps k hk
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_⟩ <;>
    [have h1 := (hge.1 hc).trans htau; have h1 := (hge.2.1 hc).trans htau;
     have h1 := (hge.2.2.1 hc).trans htau; have h1 := (hge.2.2.2 hc).trans htau] <;>
    (fin_cases k <;> norm_num [ex1Xhat] at h1 <;> linarith)

/-- Appendix A.1 check (`L1364`): for minimum-threshold problem `(10)` on the initial 4-point
dataset of Example 1 with `θ = 0.5` and `p = l = ⊤`, `a^1 = ![0, -1]` achieves the globally
optimal threshold `τ^* = 0.2` (with `{0, 1}` errors equal to `0.2`). -/
theorem appxA_L1364_qioMinTau_optimal_a1 :
    let eps1 : Fin 4 → Fin 2 → ℝ := ![ ![0, -0.2], ![0, -0.2], 0, 0 ]
    IsQIOMinTauOptimal ⊤ ⊤ exBoxA exBoxb ex1Xhat 0.5 0.2 exA1 eps1 ![1, 0, 0, 0] {0, 1} ∧
      (∀ k ∈ ({0, 1} : Finset (Fin 4)), ‖WithLp.toLp ⊤ (eps1 k)‖ = 0.2) := by
  have h1 := ex1_qio_a1 (τ := 0.2) le_rfl
  refine ⟨isQIOMinTauOptimal_iff.mpr ⟨isQIOMinTauFeasible_iff.mpr h1.1,
      fun _ _ _ _ _ hf' ↦ ?_⟩, h1.2⟩
  have hlb := ex1_qioMinTau_lower_bound hf'
  rcases norm_toLp_top_fin2_eq_one_cases
      (isQIOFeasible_iff.mp (isQIOMinTauFeasible_iff.mp hf')).2.2.2.2.2 with h | h | h | h
  · exact hlb.1 (by linarith)
  · linarith [hlb.2.1 (by linarith)]
  · linarith [hlb.2.2.1 (by linarith)]
  · linarith [hlb.2.2.2 (by linarith)]

/-- Appendix A.1 row-wise minima (`L1364`): for `(10)` on Example 1 with `θ = 0.5`, the minimum
feasible thresholds achieved by `a^1, a^2, a^3, a^4` are `0.2, 0.3, 2, 2`, respectively. -/
theorem appxA_L1364_qioMinTau_row_values :
    ((∃ eps y S, IsQIOMinTauFeasible ⊤ ⊤ exBoxA exBoxb ex1Xhat 0.5 0.2 exA1 eps y S) ∧
      (∀ τ eps y S, IsQIOMinTauFeasible ⊤ ⊤ exBoxA exBoxb ex1Xhat 0.5 τ exA1 eps y S → 0.2 ≤ τ)) ∧
    ((∃ eps y S, IsQIOMinTauFeasible ⊤ ⊤ exBoxA exBoxb ex1Xhat 0.5 0.3 exA2 eps y S) ∧
      (∀ τ eps y S, IsQIOMinTauFeasible ⊤ ⊤ exBoxA exBoxb ex1Xhat 0.5 τ exA2 eps y S → 0.3 ≤ τ)) ∧
    ((∃ eps y S, IsQIOMinTauFeasible ⊤ ⊤ exBoxA exBoxb ex1Xhat 0.5 2 exA3 eps y S) ∧
      (∀ τ eps y S, IsQIOMinTauFeasible ⊤ ⊤ exBoxA exBoxb ex1Xhat 0.5 τ exA3 eps y S → 2 ≤ τ)) ∧
    ((∃ eps y S, IsQIOMinTauFeasible ⊤ ⊤ exBoxA exBoxb ex1Xhat 0.5 2 exA4 eps y S) ∧
      (∀ τ eps y S,
        IsQIOMinTauFeasible ⊤ ⊤ exBoxA exBoxb ex1Xhat 0.5 τ exA4 eps y S → 2 ≤ τ)) := by
  refine ⟨⟨⟨_, _, _, (isQIOMinTauOptimal_iff.mp appxA_L1364_qioMinTau_optimal_a1.1).1⟩,
      fun _ _ _ _ hf ↦ (ex1_qioMinTau_lower_bound hf).1 (by norm_num [exA1])⟩,
    ⟨⟨_, _, _, isQIOMinTauFeasible_iff.mpr ex1_qio_a2.1⟩,
      fun _ _ _ _ hf ↦ (ex1_qioMinTau_lower_bound hf).2.2.1 (by norm_num [exA2])⟩,
    ⟨⟨![0, 0, ![0, 2], ![0, 2]], ![0, 0, 1, 0], {2, 3}, isQIOMinTauFeasible_iff.mpr
      (exBoxA_qio_feasible_top (by norm_num [exA3]) (fun i ↦ by fin_cases i <;> norm_num)
        (fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num [ex1Xhat])
        (fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num [exA3, ex1Xhat, exBoxb, dotProduct,
          Fin.sum_univ_two, Fin.sum_univ_four])
        (fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num) (by norm_num)
        (by norm_num [exA3]))⟩,
      fun _ _ _ _ hf ↦ (ex1_qioMinTau_lower_bound hf).2.1 (by norm_num [exA3])⟩,
    ⟨⟨![ ![2, 0], 0, 0, ![2, 0] ], ![0, 0, 0, 1], {0, 3}, isQIOMinTauFeasible_iff.mpr
      (exBoxA_qio_feasible_top (by norm_num [exA4]) (fun i ↦ by fin_cases i <;> norm_num)
        (fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num [ex1Xhat])
        (fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num [exA4, ex1Xhat, exBoxb, dotProduct,
          Fin.sum_univ_two, Fin.sum_univ_four])
        (fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num) (by norm_num)
        (by norm_num [exA4]))⟩,
      fun _ _ _ _ hf ↦ (ex1_qioMinTau_lower_bound hf).2.2.2 (by norm_num [exA4])⟩⟩

end ExampleThreeAndQIO

/-! ### Examples 4 and 5 (`ex:InvSol_Clique`, `ex:Dtilde`) -/

section ExamplesFourAndFive

/-- Bi-adjacency matrix `Dbar ∈ {0, 1}^{5 × 4}` from `ex:InvSol_Clique` / `fig:Prop5-Matrix`. -/
def ex4Dbar : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of ![ ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![0, 1, 1, 0] ]
lemma ex4Dbar_def : ex4Dbar =
    Matrix.of ![ ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![0, 1, 1, 0] ] :=
  by rfl

/-- Perturbation vectors `epsbar^1..epsbar^5` in `ex:InvSol_Clique` and `ex:Dtilde`. -/
def ex4Epsbar : Fin 5 → Fin 2 → ℝ :=
  ![ ![-0.5, -0.2], ![-0.3, -0.2], ![-0.3, -0.5], ![-0.5, -0.5], ![-0.3, 0.3] ]
lemma ex4Epsbar_def : ex4Epsbar =
    ![ ![-0.5, -0.2], ![-0.3, -0.2], ![-0.3, -0.5], ![-0.5, -0.5], ![-0.3, 0.3] ] := by rfl

/-- Optimal LP-relaxation slack vectors `alpha^1..alpha^5` for `(15)` (`M = 3`) in `ex:Dtilde`. -/
noncomputable def ex4Alpha : Fin 5 → Fin 4 → ℝ :=
  ![ ![0, 0, 5 / 6, 5 / 6], ![0, 0, 5 / 6, 5 / 6], ![0, 0, 5 / 6, 5 / 6],
     ![0, 0, 5 / 6, 5 / 6], ![5 / 6, 0, 0, 5 / 6] ]
lemma ex4Alpha_def : ex4Alpha =
    ![ ![0, 0, 5 / 6, 5 / 6], ![0, 0, 5 / 6, 5 / 6], ![0, 0, 5 / 6, 5 / 6],
       ![0, 0, 5 / 6, 5 / 6], ![5 / 6, 0, 0, 5 / 6] ] := by rfl

private lemma ex4Epsbar_norm_le (k : Fin 5) : ‖WithLp.toLp ⊤ (ex4Epsbar k)‖ ≤ 1 := by
  rw [norm_toLp_top_fin2]; fin_cases k <;> norm_num [ex4Epsbar]

private lemma ex4_cone01 {a : ℝ} (ha : 0 ≤ a) :
    ![(-a : ℝ), -a] ∈ conicHullOfSet exBoxA ({0, 1} : Set (Fin 4)) :=
  mem_conicHullOfSet_iff.mpr ⟨![a, a, 0, 0], fun i ↦ by fin_cases i <;> simp [ha],
    fun i hi ↦ by fin_cases i <;> simp at hi ⊢,
    by ext j; fin_cases j <;> norm_num [exBoxA, Matrix.mulVec, dotProduct, Fin.sum_univ_four]⟩

/-- Big-M constant `M = 3` is valid for both `IsValidBigM1` and `IsValidBigM2 ⊤` on Example 2
with `τ = 1`. -/
theorem ex4_bigM_valid :
    IsValidBigM1 exBoxA exBoxb 3 ∧ IsValidBigM2 ⊤ exBoxA exBoxb ex2Xhat 1 3 := by
  refine ⟨isValidBigM1_iff.mpr ⟨by norm_num, fun x hx i ↦ ?_⟩,
    isValidBigM2_iff.mpr ⟨by norm_num, fun x hx k ↦ ?_⟩⟩
  · obtain ⟨_, _, _, _⟩ := exBoxA_feasible_iff.mp hx
    fin_cases i <;> norm_num [exBoxA_mulVec, exBoxb] <;> linarith
  · obtain ⟨_, _, _, _⟩ := exBoxA_feasible_iff.mp hx
    rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun j ↦ ?_
    fin_cases k <;> fin_cases j <;> simp [Real.norm_eq_abs, abs_le, ex2Xhat] <;>
      constructor <;> linarith

/-- Verification of `IsDbarMatrix` for `ex4Dbar` and `ex4Epsbar` on Example 2 with `τ = 1`,
`l = ⊤`, and `M = 3`. -/
theorem ex4_isDbarMatrix :
    (∀ k : Fin 5,
      IsReducedMipFeasible ⊤ exBoxA exBoxb (ex2Xhat k) 1 3 (ex4Dbar k) (ex4Epsbar k)) ∧
      IsDbarMatrix ⊤ exBoxA exBoxb ex2Xhat 1 3 ex4Dbar := by
  have hred : ∀ k : Fin 5,
      IsReducedMipFeasible ⊤ exBoxA exBoxb (ex2Xhat k) 1 3 (ex4Dbar k) (ex4Epsbar k) := fun k ↦
    isReducedMipFeasible_iff.mpr ⟨fun i ↦ by
        fin_cases k <;> fin_cases i <;> simp [ex4Dbar, Optimization.isBinary_iff],
      fun i ↦ by fin_cases k <;> fin_cases i <;>
        norm_num [exBoxA_mulVec, exBoxb, ex2Xhat, ex4Epsbar, ex4Dbar], ex4Epsbar_norm_le k⟩
  exact ⟨hred, isDbarMatrix_iff.mpr fun k ↦ ⟨ex4Epsbar k, hred k⟩⟩

/-- In `ex:InvSol_Clique`, `{0, 1, 2, 3} × {0, 1}` is an all-one submatrix of `ex4Dbar` and
`(![1, 1, 0, 0], ![1, 1, 1, 1, 0])` is optimal for `Clique(ex4Dbar, 0.8)` with `2` columns. -/
theorem ex4_allOneSubmatrix_and_biclique :
    IsAllOneSubmatrix ex4Dbar {0, 1, 2, 3} {0, 1} ∧
      IsBicliqueOptimal ex4Dbar 0.8 ![1, 1, 0, 0] ![1, 1, 1, 1, 0] := by
  refine ⟨isAllOneSubmatrix_iff.mpr fun k hk i hi ↦ by
      fin_cases k <;> fin_cases i <;> simp at hk hi <;> norm_num [ex4Dbar],
    isBicliqueOptimal_iff.mpr ⟨isBicliqueFeasible_iff.mpr ⟨fun i ↦ by
        fin_cases i <;> simp [Optimization.isBinary_iff],
      fun k ↦ by fin_cases k <;> simp [Optimization.isBinary_iff], fun k i h0 ↦ by
        fin_cases k <;> fin_cases i <;> first | (norm_num [ex4Dbar] at h0; done) | norm_num,
      by norm_num [Fin.sum_univ_five]⟩, fun v' u' hf' ↦ ?_⟩⟩
  obtain ⟨hv', hu', hZ', hc'⟩ := isBicliqueFeasible_iff.mp hf'
  simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_five] at hc'
  have hu01 : 1 ≤ u' 0 + u' 1 := by linarith [(hu' 2).le_one, (hu' 3).le_one, (hu' 4).le_one]
  have h23 : v' 2 ≤ 0 ∧ v' 3 ≤ 0 := by
    rcases (Optimization.isBinary_iff _).mp (hu' 0) with _ | _
    · rcases (Optimization.isBinary_iff _).mp (hu' 1) with _ | _
      · linarith
      · have h2 := hZ' 1 2 (by norm_num [ex4Dbar]); have h3 := hZ' 1 3 (by norm_num [ex4Dbar])
        exact ⟨by linarith, by linarith⟩
    · have h2 := hZ' 0 2 (by norm_num [ex4Dbar]); have h3 := hZ' 0 3 (by norm_num [ex4Dbar])
      exact ⟨by linarith, by linarith⟩
  norm_num [Fin.sum_univ_four]; linarith [(hv' 0).le_one, (hv' 1).le_one, h23.1, h23.2]

/-- In `ex:InvSol_Clique`, `![-0.5, -0.5]` belongs to `cone({a^1, a^2})` and to the
unnormalized MIP conic set `ioMipConicSet ⊤ exBoxA exBoxb ex2Xhat 1 0.8 3 3`. -/
theorem ex4_conicHull_and_ioMip :
    ![(-0.5 : ℝ), -0.5] ∈ conicHullOfSet exBoxA ({0, 1} : Set (Fin 4)) ∧
      ![(-0.5 : ℝ), -0.5] ∈ ioMipConicSet ⊤ exBoxA exBoxb ex2Xhat 1 0.8 3 3 := by
  have hcone := ex4_cone01 (a := 0.5) (by norm_num)
  let epsM : Fin 5 → Fin 2 → ℝ :=
    ![ ![-0.5, -0.2], ![-0.3, -0.2], ![-0.3, -0.5], ![-0.5, -0.5], ![-0.3, -2.2] ]
  refine ⟨hcone, mem_ioMipConicSet_iff.mpr ⟨![1, 1, 0, 0], ![1, 1, 1, 1, 0], epsM,
    isIOMipFeasible_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [Optimization.isBinary_iff],
      fun k ↦ by fin_cases k <;> simp [Optimization.isBinary_iff],
      fun i k ↦ by
        fin_cases k <;> fin_cases i <;> norm_num [exBoxA_mulVec, exBoxb, ex2Xhat, epsM],
      fun k ↦ by rw [norm_toLp_top_fin2]; fin_cases k <;> norm_num [epsM],
      by norm_num [Fin.sum_univ_five]⟩, ⟨0, rfl⟩, ?_⟩⟩
  convert hcone using 2; ext i; fin_cases i <;> simp

/-- Refutation of the literal `p = ⊤` normalization claim in `ex:InvSol_Clique`: `![-0.5, -0.5]`
has `‖![-0.5, -0.5]‖_∞ = 0.5 ≠ 1`, so `![-0.5, -0.5] ∉ qioCostSet ⊤ ⊤`. -/
theorem ex4_literal_inf_norm_counterexample :
    ‖WithLp.toLp ⊤ ![(-0.5 : ℝ), -0.5]‖ = 0.5 ∧
      ![(-0.5 : ℝ), -0.5] ∉ qioCostSet ⊤ ⊤ exBoxA exBoxb ex2Xhat 1 0.8 := by
  refine ⟨by rw [norm_toLp_top_fin2]; norm_num, fun hmem ↦ ?_⟩
  obtain ⟨_, _, _, hq⟩ := mem_qioCostSet_iff.mp hmem
  have h1 := (isQIOFeasible_iff.mp hq).2.2.2.2.2
  rw [norm_toLp_top_fin2] at h1
  norm_num at h1

/-- First repair of `ex:InvSol_Clique` (`p = 1`): `![-0.5, -0.5]` has unit `ℓ_1` norm and is
feasible for `QIO` with `p = 1, l = ⊤, τ = 1, θ = 0.8` using `ex4Epsbar`, `![0.5, 0.5, 0, 0]`,
and `{0, 1, 2, 3}`. -/
theorem ex4_qio_feasible_l1_repaired :
    IsQIOFeasible 1 ⊤ exBoxA exBoxb ex2Xhat 1 0.8 ![-0.5, -0.5] ex4Epsbar
        ![0.5, 0.5, 0, 0] {0, 1, 2, 3} ∧
      ![(-0.5 : ℝ), -0.5] ∈ qioCostSet 1 ⊤ exBoxA exBoxb ex2Xhat 1 0.8 := by
  have hq : IsQIOFeasible 1 ⊤ exBoxA exBoxb ex2Xhat 1 0.8 ![-0.5, -0.5] ex4Epsbar
      ![0.5, 0.5, 0, 0] {0, 1, 2, 3} :=
    isQIOFeasible_iff.mpr ⟨exBoxA_dual_feasible_iff.mpr
      ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩,
      fun k hk ↦ exBoxA_feasible_iff.mpr
        (by fin_cases k <;> simp at hk <;> norm_num [ex2Xhat, ex4Epsbar]),
      fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num
        [ex2Xhat, ex4Epsbar, exBoxb, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four],
      fun k _ ↦ ex4Epsbar_norm_le k, by norm_num,
      by rw [PiLp.norm_eq_sum (by norm_num)]; norm_num [Fin.sum_univ_two]⟩
  exact ⟨hq, mem_qioCostSet_iff.mpr ⟨ex4Epsbar, ![0.5, 0.5, 0, 0], {0, 1, 2, 3}, hq⟩⟩

/-- Second repair of `ex:InvSol_Clique` (`p = ⊤`): scaling `![-0.5, -0.5]` to `![-1, -1]` in
`cone({a^1, a^2})` gives unit `ℓ_∞` norm and membership in `qioCostSet ⊤ ⊤`. -/
theorem ex4_qio_feasible_linf_repaired :
    ![(-1 : ℝ), -1] ∈ conicHullOfSet exBoxA ({0, 1} : Set (Fin 4)) ∧
      IsQIOFeasible ⊤ ⊤ exBoxA exBoxb ex2Xhat 1 0.8 ![-1, -1] ex4Epsbar
        ![1, 1, 0, 0] {0, 1, 2, 3} ∧
      ![(-1 : ℝ), -1] ∈ qioCostSet ⊤ ⊤ exBoxA exBoxb ex2Xhat 1 0.8 := by
  have hq : IsQIOFeasible ⊤ ⊤ exBoxA exBoxb ex2Xhat 1 0.8 ![-1, -1] ex4Epsbar
      ![1, 1, 0, 0] {0, 1, 2, 3} :=
    exBoxA_qio_feasible_top (by norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num [ex2Xhat, ex4Epsbar])
      (fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num
        [ex2Xhat, ex4Epsbar, exBoxb, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four])
      (fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num [ex4Epsbar])
      (by norm_num) (by norm_num)
  exact ⟨ex4_cone01 (a := 1) (by norm_num), hq,
    mem_qioCostSet_iff.mpr ⟨ex4Epsbar, ![1, 1, 0, 0], {0, 1, 2, 3}, hq⟩⟩

/-- In Example 5 (`ex:Dtilde`), `(ex4Alpha k, ex4Epsbar k)` is feasible for LP relaxation `(15)`
with `M = 3` and induces the exact same bi-adjacency matrix `ex4Dbar`. -/
theorem ex5_isDtildeMatrix :
    (∀ k : Fin 5, IsAlphaLPFeasible ⊤ exBoxA exBoxb (ex2Xhat k) 1 3 (ex4Alpha k) (ex4Epsbar k) ∧
      ∀ i, ex4Dbar k i = if ex4Alpha k i = 0 then 1 else 0) ∧
      IsDtildeMatrix ⊤ exBoxA exBoxb ex2Xhat 1 3 ex4Dbar := by
  have hal : ∀ k : Fin 5,
      IsAlphaLPFeasible ⊤ exBoxA exBoxb (ex2Xhat k) 1 3 (ex4Alpha k) (ex4Epsbar k) ∧
        ∀ i, ex4Dbar k i = if ex4Alpha k i = 0 then 1 else 0 := fun k ↦
    ⟨isAlphaLPFeasible_iff.mpr ⟨fun i ↦ by fin_cases k <;> fin_cases i <;> norm_num [ex4Alpha],
      fun i ↦ by fin_cases k <;> fin_cases i <;>
        norm_num [exBoxA_mulVec, exBoxb, ex2Xhat, ex4Epsbar, ex4Alpha],
      ex4Epsbar_norm_le k⟩,
    fun i ↦ by fin_cases k <;> fin_cases i <;> norm_num [ex4Dbar, ex4Alpha]⟩
  exact ⟨hal, isDtildeMatrix_iff.mpr fun k ↦ ⟨ex4Alpha k, ex4Epsbar k, hal k⟩⟩

/-- In Example 5 (`ex:Dtilde`), `ex4Alpha k` minimizes the unit-weighted LP relaxation `(15)`
objective `1 ⬝ᵥ alpha` (achieving `5 / 3`) for every `k : Fin 5`. -/
theorem ex5_alphaLP_optimal :
    ∀ (k : Fin 5) (alpha' : Fin 4 → ℝ) (eps' : Fin 2 → ℝ),
      IsAlphaLPFeasible ⊤ exBoxA exBoxb (ex2Xhat k) 1 3 alpha' eps' →
        (fun _ ↦ (1 : ℝ)) ⬝ᵥ ex4Alpha k ≤ (fun _ ↦ (1 : ℝ)) ⬝ᵥ alpha' := by
  intro k alpha' eps' hf
  obtain ⟨-, hAb, -⟩ := isAlphaLPFeasible_iff.mp hf
  have h0 := (hAb 0).2; have h1 := (hAb 1).2; have h2 := (hAb 2).2; have h3 := (hAb 3).2
  norm_num [exBoxA_mulVec, exBoxb] at h0 h1 h2 h3
  have hsum : (5 : ℝ) / 3 ≤ alpha' 0 + alpha' 1 + alpha' 2 + alpha' 3 := by linarith
  have hobj : (fun _ ↦ (1 : ℝ)) ⬝ᵥ ex4Alpha k = 5 / 3 := by
    fin_cases k <;> norm_num [ex4Alpha, dotProduct, Fin.sum_univ_four]
  rw [hobj]; simpa [dotProduct, Fin.sum_univ_four] using hsum

end ExamplesFourAndFive

end Papers.arxiv_1908_02376

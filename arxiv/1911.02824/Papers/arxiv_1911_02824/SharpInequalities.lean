module

public import Papers.arxiv_1911_02824.BurnsideShift

import Papers.arxiv_1911_02824.DecimalBounds

/-!
# Sharp Burnside Double Inequality, Decimal Enclosures, and Best-Possible Constants

This module completes the formalization of Necdet Batir, *An alternating proof of sharp
inequalities related with Burnside's formula* (`arXiv:1911.02824v1`), establishing the sharp
two-sided Burnside factorial inequality, certified 9-decimal-digit bounds on the lower shift
constant `a_*`, boundary behavior at `n = 1`, and optimality ("best possible") of both constants
`a_*` and `a^* = 1 / 2`.

Specifically, we establish:
1. **Optimal Burnside constants**: `burnsideLowerConst` (`a_* := burnsideShift 1`) and
   `burnsideUpperConst` (`a^* := 1 / 2`), positivity and ordering `0 < a_* < a^*`, and both the
   exponential-power and logarithmic defining equations for `a_*`.
2. **Certified 9-decimal-digit enclosure**:
   `0.428844044 < burnsideLowerConst < 0.428844045` (`burnsideLowerConst_gt_d9`,
   `burnsideLowerConst_lt_d9`, `burnsideLowerConst_mem_Ioo_d9`), justifying the decimal expansion
   `a_* = 0.428844044...`.
3. **Boundary analysis at `n = 1` and the sharp Burnside double inequality**: exact equality
   `√(2 * π) * ((1 + a_*) / e) ^ (1 + a_*) = 1!` at `n = 1` (`burnside_lower_eq_factorial_one`,
   `not_burnside_strict_lower_at_one`, `not_forall_pos_burnside_strict_lower`), the repaired sharp
   double inequality with `≤` on the left and `<` on the right for all `1 ≤ n`
   (`burnside_le_factorial`, `factorial_lt_burnside`, `burnside_le_factorial_lt_burnside`) with
   equality characterized by `n = 1` (`burnside_eq_factorial_iff`), and strict inequalities `<` on
   both sides for all `2 ≤ n` (`burnside_lt_factorial`, `burnside_lt_factorial_lt_burnside`).
4. **Optimality ("best possible") of `a_*` and `a^*` and concrete specializations**: extremal
   characterizations `IsLeast (burnsideShift '' Set.Ici 1) burnsideLowerConst` and
   `IsLUB (burnsideShift '' Set.Ici 1) burnsideUpperConst`, `IsGreatest` / `IsLeast` optimality of
   `burnsideLowerConst` and `burnsideUpperConst` among all real shifts valid for `1 ≤ n`, a
   sharpness witness `burnsideShift 2 > burnsideLowerConst` valid on `2 ≤ n`, and concrete
   intended-domain evaluations at `n = 2` and `n = 10`.

## Main declarations

* `burnsideLowerConst`, `burnsideUpperConst`, `burnsideLowerConst_def`, `burnsideUpperConst_def`,
  `burnsideUpperConst_eq`, `burnsideLowerConst_pos`, `burnsideLowerConst_lt_burnsideUpperConst`,
  `burnsideLowerConst_rpow_eq`, `burnsideLowerConst_log_eq`.
* `burnsideLowerConst_gt_d9`, `burnsideLowerConst_lt_d9`, `burnsideLowerConst_mem_Ioo_d9`.
* `burnside_lower_eq_factorial_one`, `not_burnside_strict_lower_at_one`,
  `not_forall_pos_burnside_strict_lower`.
* `burnside_le_factorial`, `factorial_lt_burnside`, `burnside_le_factorial_lt_burnside`,
  `burnside_eq_factorial_iff`, `burnside_lt_factorial`, `burnside_lt_factorial_lt_burnside`.
* `isLeast_burnsideShift_Ici_one`, `isLUB_burnsideShift_Ici_one`.
* `le_burnsideLowerConst_of_forall_le`, `forall_burnside_le_factorial_iff`,
  `isGreatest_burnsideLowerConst`, `isGreatest_nonneg_burnsideLowerConst`,
  `burnsideLowerConst_lt_burnsideShift_two_and_forall_two_le`.
* `burnsideUpperConst_le_of_eventually_le`, `burnsideUpperConst_le_of_forall_le`,
  `forall_factorial_lt_burnside_iff`, `forall_factorial_le_burnside_iff`,
  `isLeast_burnsideUpperConst`, `isLeast_nonneg_burnsideUpperConst`.
* `burnside_strict_bounds_two`, `burnside_strict_bounds_ten`.

## Source correspondence

* `arXiv:1911.02824v1` (`main.tex`):
  * Abstract, Section 1, and Section 2 (constants `a_* = 0.428844044...` and `a^* = 0.5`, lines 48,
    72, 80, 123, 140): `burnsideLowerConst`, `burnsideUpperConst`, `burnsideLowerConst_rpow_eq`,
    `burnsideLowerConst_log_eq`, `burnsideLowerConst_gt_d9`, `burnsideLowerConst_lt_d9`,
    `burnsideLowerConst_mem_Ioo_d9`.
  * Section 2, Theorem 2.1 / Eq. (2.1) (lines 76–81, 140–145): `burnside_le_factorial`,
    `factorial_lt_burnside`, `burnside_le_factorial_lt_burnside`, `burnside_eq_factorial_iff`,
    `burnside_lt_factorial`, `burnside_lt_factorial_lt_burnside`.
  * Section 2, Theorem 2.1 (optimality / "best possible" of `a_*` and `a^*`, line 80):
    `isLeast_burnsideShift_Ici_one`, `isLUB_burnsideShift_Ici_one`,
    `le_burnsideLowerConst_of_forall_le`, `forall_burnside_le_factorial_iff`,
    `isGreatest_burnsideLowerConst`, `isGreatest_nonneg_burnsideLowerConst`,
    `burnsideLowerConst_lt_burnsideShift_two_and_forall_two_le`,
    `burnsideUpperConst_le_of_eventually_le`, `burnsideUpperConst_le_of_forall_le`,
    `forall_factorial_lt_burnside_iff`, `forall_factorial_le_burnside_iff`,
    `isLeast_burnsideUpperConst`, `isLeast_nonneg_burnsideUpperConst`.

## Formalization notes

One boundary-index statement discrepancy in Theorem 2.1 / Eq. (2.1) of `arXiv:1911.02824v1`
(`main.tex`, lines 46, 70, 78, 142) is recorded here (see also `README.md`,
`## Formalization Notes`):
* **Boundary equality at `n = 1` in Theorem 2.1 / Eq. (2.1)**: Because `a_* = a_1` is defined by
  the `n = 1` Burnside root equation `√(2 * π) * ((1 + a_*) / e) ^ (1 + a_*) = 1 = 1!`
  (`burnside_lower_eq_factorial_one`), the left-hand inequality in Eq. (2.1) is an equality rather
  than a strict `<` at `n = 1` (`not_burnside_strict_lower_at_one`,
  `not_forall_pos_burnside_strict_lower`). Over all positive integers `1 ≤ n`, the sharp inequality
  holds with `≤` on the left and `<` on the right (`burnside_le_factorial_lt_burnside`), with
  equality on the left if and only if `n = 1` (`burnside_eq_factorial_iff`); over `2 ≤ n`, strict
  `<` holds on both sides (`burnside_lt_factorial_lt_burnside`). Including `n = 1` is essential for
  `a_*` to be the best possible lower constant, since on `2 ≤ n` the strictly larger shift
  `burnsideShift 2` also satisfies the lower bound
  (`burnsideLowerConst_lt_burnsideShift_two_and_forall_two_le`).
-/

public section

open scoped Asymptotics Nat Real Topology
open Filter Real Set

namespace Papers.arxiv_1911_02824

/-! ### Optimal Burnside constants `a_*` and `a^*` -/

/-- The optimal lower Burnside constant `a_* = a_1 = 0.428844044...`, defined as the `n = 1`
Burnside shift `burnsideShift 1`. -/
noncomputable def burnsideLowerConst : ℝ :=
  burnsideShift 1

/-- The optimal upper Burnside constant `a^* = 1 / 2`. -/
noncomputable def burnsideUpperConst : ℝ :=
  1 / 2

/-- Definitional unfolding of `burnsideLowerConst`. -/
theorem burnsideLowerConst_def : burnsideLowerConst = burnsideShift 1 := by
  rfl

/-- Definitional unfolding of `burnsideUpperConst`. -/
theorem burnsideUpperConst_def : burnsideUpperConst = 1 / 2 := by
  rfl

@[simp, grind =]
theorem burnsideUpperConst_eq : burnsideUpperConst = 1 / 2 := by
  rfl

/-- Strict positivity `0 < burnsideLowerConst`. -/
theorem burnsideLowerConst_pos : 0 < burnsideLowerConst := by
  rw [burnsideLowerConst_def]
  exact burnsideShift_pos le_rfl

/-- Strict inequality `burnsideLowerConst < burnsideUpperConst` (`a_* < a^*`). -/
theorem burnsideLowerConst_lt_burnsideUpperConst : burnsideLowerConst < burnsideUpperConst := by
  rw [burnsideLowerConst_def, burnsideUpperConst_def]
  exact burnsideShift_lt_one_half le_rfl

/-- Defining power equation for `burnsideLowerConst`:
`√(2 * π) * ((burnsideLowerConst + 1) / exp 1) ^ (burnsideLowerConst + 1) = 1`. -/
theorem burnsideLowerConst_rpow_eq :
    √(2 * π) * ((burnsideLowerConst + 1) / exp 1) ^ (burnsideLowerConst + 1) = 1 := by
  rw [burnsideLowerConst_def]
  exact burnsideShift_one_rpow_eq

/-- Logarithmic root equation for `burnsideLowerConst`:
`burnsideLowerConst + 1 - (burnsideLowerConst + 1) * log (burnsideLowerConst + 1) - log (√(2 * π)) =
  0`. -/
theorem burnsideLowerConst_log_eq :
    burnsideLowerConst + 1 - (burnsideLowerConst + 1) * log (burnsideLowerConst + 1) -
        log (√(2 * π)) =
      0 := by
  rw [burnsideLowerConst_def]
  exact burnsideShift_one_log_eq

private lemma burnside_expr_eq_burnsideFun (n : ℕ) (x : ℝ) :
    √(2 * π) * (((n : ℝ) + x) / exp 1) ^ ((n : ℝ) + x) = burnsideFun n x := by
  rw [burnsideFun_def, add_comm]

private lemma burnsideFun_one_burnsideLowerConst :
    burnsideFun 1 burnsideLowerConst = 1 := by
  rw [burnsideFun_def, Nat.cast_one]
  exact burnsideLowerConst_rpow_eq

/-! ### Certified 9-decimal-digit enclosure `a_* = 0.428844044...` -/

/-- Certified 9-decimal-digit lower bound `0.428844044 < burnsideLowerConst`. -/
theorem burnsideLowerConst_gt_d9 : (0.428844044 : ℝ) < burnsideLowerConst := by
  by_contra! hle
  have hmono : burnsideFun 1 burnsideLowerConst ≤ burnsideFun 1 (0.428844044 : ℝ) :=
    (strictMonoOn_burnsideFun le_rfl).monotoneOn
      burnsideLowerConst_pos.le (by norm_num : (0 : ℝ) ≤ 0.428844044) hle
  rw [burnsideFun_one_burnsideLowerConst, burnsideFun_def, Nat.cast_one] at hmono
  linarith [sqrt_two_pi_mul_rpow_lt_one_d9]

/-- Certified 9-decimal-digit upper bound `burnsideLowerConst < 0.428844045`. -/
theorem burnsideLowerConst_lt_d9 : burnsideLowerConst < (0.428844045 : ℝ) := by
  by_contra! hge
  have hmono : burnsideFun 1 (0.428844045 : ℝ) ≤ burnsideFun 1 burnsideLowerConst :=
    (strictMonoOn_burnsideFun le_rfl).monotoneOn
      (by norm_num : (0 : ℝ) ≤ 0.428844045) burnsideLowerConst_pos.le hge
  rw [burnsideFun_one_burnsideLowerConst, burnsideFun_def, Nat.cast_one] at hmono
  linarith [one_lt_sqrt_two_pi_mul_rpow_d9]

/-- Certified 9-decimal-digit open-interval enclosure
`burnsideLowerConst ∈ Set.Ioo 0.428844044 0.428844045`. -/
theorem burnsideLowerConst_mem_Ioo_d9 :
    burnsideLowerConst ∈ Set.Ioo (0.428844044 : ℝ) (0.428844045 : ℝ) :=
  ⟨burnsideLowerConst_gt_d9, burnsideLowerConst_lt_d9⟩

/-! ### Boundary equality at `n = 1` -/

/-- Boundary equality at `n = 1`: the lower Burnside expression with `burnsideLowerConst` equals
`1!` rather than being strictly smaller. -/
theorem burnside_lower_eq_factorial_one :
    √(2 * π) * (((1 : ℕ) + burnsideLowerConst) / exp 1) ^ ((1 : ℕ) + burnsideLowerConst) =
      ((1 : ℕ) ! : ℝ) := by
  rw [burnside_expr_eq_burnsideFun, burnsideFun_one_burnsideLowerConst, Nat.factorial_one,
    Nat.cast_one]

/-- At `n = 1`, the strict lower Burnside inequality does not hold for `burnsideLowerConst`. -/
theorem not_burnside_strict_lower_at_one :
    ¬ √(2 * π) * (((1 : ℕ) + burnsideLowerConst) / exp 1) ^ ((1 : ℕ) + burnsideLowerConst) <
      ((1 : ℕ) ! : ℝ) := by
  rw [burnside_lower_eq_factorial_one]
  exact lt_irrefl _

/-- The strict lower Burnside inequality with `burnsideLowerConst` does not hold simultaneously for
all positive integers `1 ≤ n` because equality occurs at `n = 1`. -/
theorem not_forall_pos_burnside_strict_lower :
    ¬ ∀ n : ℕ, 1 ≤ n →
      √(2 * π) * (((n : ℝ) + burnsideLowerConst) / exp 1) ^ ((n : ℝ) + burnsideLowerConst) <
        (n ! : ℝ) := by
  intro h
  exact not_burnside_strict_lower_at_one (h 1 le_rfl)

/-! ### Main result: sharp Burnside double inequality -/

/-- Sharp lower Burnside inequality for all positive integers `1 ≤ n`:
`√(2 * π) * ((n + burnsideLowerConst) / exp 1) ^ (n + burnsideLowerConst) ≤ n!`. -/
theorem burnside_le_factorial {n : ℕ} (hn : 1 ≤ n) :
    √(2 * π) * (((n : ℝ) + burnsideLowerConst) / exp 1) ^ ((n : ℝ) + burnsideLowerConst) ≤
      (n ! : ℝ) := by
  rw [burnside_expr_eq_burnsideFun, ← burnsideFun_burnsideShift hn]
  refine (strictMonoOn_burnsideFun hn).monotoneOn
    burnsideLowerConst_pos.le (burnsideShift_nonneg n) ?_
  rw [burnsideLowerConst_def]
  exact burnsideShift_one_le hn

/-- Sharp upper Burnside inequality for every natural number `n`:
`n! < √(2 * π) * ((n + burnsideUpperConst) / exp 1) ^ (n + burnsideUpperConst)`. -/
theorem factorial_lt_burnside (n : ℕ) :
    (n ! : ℝ) <
      √(2 * π) * (((n : ℝ) + burnsideUpperConst) / exp 1) ^ ((n : ℝ) + burnsideUpperConst) := by
  rw [burnsideUpperConst_def, burnside_expr_eq_burnsideFun]
  exact factorial_lt_burnsideFun_one_half n

/-- Sharp Burnside double inequality for all positive integers `1 ≤ n`:
`√(2 * π) * ((n + burnsideLowerConst) / exp 1) ^ (n + burnsideLowerConst) ≤ n! <
  √(2 * π) * ((n + burnsideUpperConst) / exp 1) ^ (n + burnsideUpperConst)`. -/
theorem burnside_le_factorial_lt_burnside {n : ℕ} (hn : 1 ≤ n) :
    √(2 * π) * (((n : ℝ) + burnsideLowerConst) / exp 1) ^ ((n : ℝ) + burnsideLowerConst) ≤
        (n ! : ℝ) ∧
      (n ! : ℝ) <
        √(2 * π) * (((n : ℝ) + burnsideUpperConst) / exp 1) ^ ((n : ℝ) + burnsideUpperConst) :=
  ⟨burnside_le_factorial hn, factorial_lt_burnside n⟩

/-- For `1 ≤ n`, equality holds in the lower Burnside inequality
`√(2 * π) * ((n + burnsideLowerConst) / exp 1) ^ (n + burnsideLowerConst) = n!` if and only if
`n = 1`. -/
theorem burnside_eq_factorial_iff {n : ℕ} (hn : 1 ≤ n) :
    √(2 * π) * (((n : ℝ) + burnsideLowerConst) / exp 1) ^ ((n : ℝ) + burnsideLowerConst) =
        (n ! : ℝ) ↔
      n = 1 := by
  rw [burnside_expr_eq_burnsideFun, ← eq_burnsideShift_iff hn burnsideLowerConst_pos.le,
    burnsideLowerConst_def, eq_comm, burnsideShift_eq_burnsideShift_one_iff hn]

/-- Strict lower Burnside inequality for all integers `2 ≤ n`:
`√(2 * π) * ((n + burnsideLowerConst) / exp 1) ^ (n + burnsideLowerConst) < n!`. -/
theorem burnside_lt_factorial {n : ℕ} (hn : 2 ≤ n) :
    √(2 * π) * (((n : ℝ) + burnsideLowerConst) / exp 1) ^ ((n : ℝ) + burnsideLowerConst) <
      (n ! : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  rw [burnside_expr_eq_burnsideFun, ← burnsideFun_burnsideShift hn1]
  refine strictMonoOn_burnsideFun hn1 burnsideLowerConst_pos.le (burnsideShift_nonneg n) ?_
  rw [burnsideLowerConst_def]
  exact burnsideShift_one_lt hn

/-- Strict Burnside double inequality on both sides for all integers `2 ≤ n`:
`√(2 * π) * ((n + burnsideLowerConst) / exp 1) ^ (n + burnsideLowerConst) < n! <
  √(2 * π) * ((n + burnsideUpperConst) / exp 1) ^ (n + burnsideUpperConst)`. -/
theorem burnside_lt_factorial_lt_burnside {n : ℕ} (hn : 2 ≤ n) :
    √(2 * π) * (((n : ℝ) + burnsideLowerConst) / exp 1) ^ ((n : ℝ) + burnsideLowerConst) <
        (n ! : ℝ) ∧
      (n ! : ℝ) <
        √(2 * π) * (((n : ℝ) + burnsideUpperConst) / exp 1) ^ ((n : ℝ) + burnsideUpperConst) :=
  ⟨burnside_lt_factorial hn, factorial_lt_burnside n⟩

/-! ### Optimality ("best possible") of `burnsideLowerConst` and `burnsideUpperConst` -/

/-- `burnsideLowerConst` is the least element of `{burnsideShift n | 1 ≤ n}`. -/
theorem isLeast_burnsideShift_Ici_one :
    IsLeast (burnsideShift '' Set.Ici 1) burnsideLowerConst := by
  refine ⟨⟨1, Set.mem_Ici.mpr le_rfl, burnsideLowerConst_def.symm⟩, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [burnsideLowerConst_def]
  exact burnsideShift_one_le hn

/-- `burnsideUpperConst` is the least upper bound of `{burnsideShift n | 1 ≤ n}`. -/
theorem isLUB_burnsideShift_Ici_one :
    IsLUB (burnsideShift '' Set.Ici 1) burnsideUpperConst := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    rw [burnsideUpperConst_def]
    exact (burnsideShift_lt_one_half hn).le
  · intro c hc
    rw [burnsideUpperConst_def]
    refine le_of_tendsto tendsto_burnsideShift ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hc ⟨n, hn, rfl⟩

/-- Any real shift `a > -1` whose Burnside expression bounds `n!` from below for all `1 ≤ n`
satisfies `a ≤ burnsideLowerConst`. -/
theorem le_burnsideLowerConst_of_forall_le {a : ℝ} (ha : -1 < a)
    (h : ∀ n : ℕ, 1 ≤ n →
      √(2 * π) * (((n : ℝ) + a) / exp 1) ^ ((n : ℝ) + a) ≤ (n ! : ℝ)) :
    a ≤ burnsideLowerConst := by
  have h1a : 0 < (1 : ℝ) + a := by linarith [ha]
  have hprof : burnsideProfile ((1 : ℝ) + a) ≤ 1 := by
    have h1 := h 1 le_rfl
    rwa [← burnsideProfile_def, Nat.cast_one, Nat.factorial_one, Nat.cast_one] at h1
  have hlog_le : log (burnsideProfile ((1 : ℝ) + a)) ≤ 0 := by
    simpa only [log_one] using log_le_log (burnsideProfile_pos h1a) hprof
  by_contra! hgt
  have h1c_ge : (1 : ℝ) ≤ 1 + burnsideLowerConst := by linarith [burnsideLowerConst_pos]
  have h1a_ge : (1 : ℝ) ≤ 1 + a := by linarith [burnsideLowerConst_pos]
  have hprof_lt : burnsideProfile ((1 : ℝ) + burnsideLowerConst) < burnsideProfile ((1 : ℝ) + a) :=
    strictMonoOn_burnsideProfile h1c_ge h1a_ge (by linarith)
  have hprof_eq : burnsideProfile ((1 : ℝ) + burnsideLowerConst) = 1 := by
    rw [burnsideProfile_def, add_comm]
    exact burnsideLowerConst_rpow_eq
  rw [hprof_eq] at hprof_lt
  exact not_lt_of_ge hlog_le (log_pos hprof_lt)

/-- For `0 ≤ a`, the lower Burnside inequality holds for all `1 ≤ n` if and only if
`a ≤ burnsideLowerConst`. -/
theorem forall_burnside_le_factorial_iff {a : ℝ} (ha : 0 ≤ a) :
    (∀ n : ℕ, 1 ≤ n →
      √(2 * π) * (((n : ℝ) + a) / exp 1) ^ ((n : ℝ) + a) ≤ (n ! : ℝ)) ↔
      a ≤ burnsideLowerConst := by
  constructor
  · exact le_burnsideLowerConst_of_forall_le (by linarith [ha])
  · intro ha_le n hn
    refine le_trans ?_ (burnside_le_factorial hn)
    rw [burnside_expr_eq_burnsideFun, burnside_expr_eq_burnsideFun]
    exact (strictMonoOn_burnsideFun hn).monotoneOn ha burnsideLowerConst_pos.le ha_le

/-- `burnsideLowerConst` is the greatest real shift `a > -1` satisfying the lower Burnside
inequality for all positive integers `1 ≤ n`. -/
theorem isGreatest_burnsideLowerConst :
    IsGreatest
      {a : ℝ | -1 < a ∧ ∀ n : ℕ, 1 ≤ n →
        √(2 * π) * (((n : ℝ) + a) / exp 1) ^ ((n : ℝ) + a) ≤ (n ! : ℝ)}
      burnsideLowerConst := by
  refine ⟨⟨by linarith [burnsideLowerConst_pos], fun n hn ↦ burnside_le_factorial hn⟩, ?_⟩
  rintro a ⟨ha, h⟩
  exact le_burnsideLowerConst_of_forall_le ha h

/-- `burnsideLowerConst` is the greatest nonnegative real shift satisfying the lower
Burnside inequality for all positive integers `1 ≤ n`. -/
theorem isGreatest_nonneg_burnsideLowerConst :
    IsGreatest
      {a : ℝ | 0 ≤ a ∧ ∀ n : ℕ, 1 ≤ n →
        √(2 * π) * (((n : ℝ) + a) / exp 1) ^ ((n : ℝ) + a) ≤ (n ! : ℝ)}
      burnsideLowerConst := by
  refine ⟨⟨burnsideLowerConst_pos.le, fun n hn ↦ burnside_le_factorial hn⟩, ?_⟩
  rintro a ⟨ha, h⟩
  exact (forall_burnside_le_factorial_iff ha).mp h

/-- Sharpness witness for the `n = 1` index in the optimality of `burnsideLowerConst`:
`burnsideLowerConst < burnsideShift 2`, yet `burnsideShift 2` satisfies the lower Burnside
inequality for every `2 ≤ n`. -/
theorem burnsideLowerConst_lt_burnsideShift_two_and_forall_two_le :
    burnsideLowerConst < burnsideShift 2 ∧
      ∀ n : ℕ, 2 ≤ n →
        √(2 * π) * (((n : ℝ) + burnsideShift 2) / exp 1) ^ ((n : ℝ) + burnsideShift 2) ≤
          (n ! : ℝ) := by
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [burnsideLowerConst_def]
    exact burnsideShift_one_lt (by omega : 2 ≤ 2)
  · have hn1 : 1 ≤ n := by omega
    rw [burnside_expr_eq_burnsideFun, ← burnsideFun_burnsideShift hn1]
    exact (strictMonoOn_burnsideFun hn1).monotoneOn
      (burnsideShift_nonneg 2) (burnsideShift_nonneg n)
      (strictMonoOn_burnsideShift.monotoneOn (by omega : 1 ≤ 2) hn1 hn)

private lemma burnsideShift_le_of_factorial_le {n : ℕ} (hn : 1 ≤ n) {b : ℝ}
    (hnb : 1 ≤ (n : ℝ) + b)
    (h : (n ! : ℝ) ≤ √(2 * π) * (((n : ℝ) + b) / exp 1) ^ ((n : ℝ) + b)) :
    burnsideShift n ≤ b := by
  rw [← burnsideProfile_add_burnsideShift hn, ← burnsideProfile_def] at h
  have hna : 1 ≤ (n : ℝ) + burnsideShift n := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith [burnsideShift_nonneg n]
  by_contra! hlt
  exact not_lt_of_ge h (strictMonoOn_burnsideProfile hnb hna (by linarith))

/-- Asymptotic optimality of `burnsideUpperConst`: if the upper Burnside inequality with
shift `b` holds eventually as `n → ∞`, then `burnsideUpperConst ≤ b`. -/
theorem burnsideUpperConst_le_of_eventually_le {b : ℝ}
    (h : ∀ᶠ n : ℕ in Filter.atTop,
      (n ! : ℝ) ≤ √(2 * π) * (((n : ℝ) + b) / exp 1) ^ ((n : ℝ) + b)) :
    burnsideUpperConst ≤ b := by
  rw [burnsideUpperConst_def]
  refine le_of_tendsto tendsto_burnsideShift ?_
  have hnb : ∀ᶠ n : ℕ in Filter.atTop, 1 - b ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 - b)
  filter_upwards [eventually_ge_atTop 1, hnb, h] with n hn1 hnb' hn_le
  exact burnsideShift_le_of_factorial_le hn1 (by linarith) hn_le

/-- Any real shift `b > -1` whose Burnside expression bounds `n!` from above for all `1 ≤ n`
satisfies `burnsideUpperConst ≤ b`. -/
theorem burnsideUpperConst_le_of_forall_le {b : ℝ} (hb : -1 < b)
    (h : ∀ n : ℕ, 1 ≤ n →
      (n ! : ℝ) ≤ √(2 * π) * (((n : ℝ) + b) / exp 1) ^ ((n : ℝ) + b)) :
    burnsideUpperConst ≤ b := by
  rw [burnsideUpperConst_def]
  refine le_of_tendsto tendsto_burnsideShift ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  exact burnsideShift_le_of_factorial_le (by omega) (by linarith [hb]) (h n (by omega))

/-- For `b > -1`, the strict upper Burnside inequality holds for all `1 ≤ n` if and only if
`burnsideUpperConst ≤ b`. -/
theorem forall_factorial_lt_burnside_iff {b : ℝ} (hb : -1 < b) :
    (∀ n : ℕ, 1 ≤ n →
      (n ! : ℝ) < √(2 * π) * (((n : ℝ) + b) / exp 1) ^ ((n : ℝ) + b)) ↔
      burnsideUpperConst ≤ b := by
  constructor
  · intro h
    exact burnsideUpperConst_le_of_forall_le hb fun n hn ↦ (h n hn).le
  · intro hle n hn
    rw [burnside_expr_eq_burnsideFun]
    rw [burnsideUpperConst_def] at hle
    exact (factorial_lt_burnsideFun_one_half n).trans_le
      ((strictMonoOn_burnsideFun hn).monotoneOn
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 0 ≤ b) hle)

/-- For `b > -1`, the non-strict upper Burnside inequality holds for all `1 ≤ n` if and only if
`burnsideUpperConst ≤ b`. -/
theorem forall_factorial_le_burnside_iff {b : ℝ} (hb : -1 < b) :
    (∀ n : ℕ, 1 ≤ n →
      (n ! : ℝ) ≤ √(2 * π) * (((n : ℝ) + b) / exp 1) ^ ((n : ℝ) + b)) ↔
      burnsideUpperConst ≤ b := by
  constructor
  · exact burnsideUpperConst_le_of_forall_le hb
  · intro hle n hn
    exact ((forall_factorial_lt_burnside_iff hb).mpr hle n hn).le

/-- `burnsideUpperConst` is the least real shift `b > -1` satisfying the strict upper
Burnside inequality for all positive integers `1 ≤ n`. -/
theorem isLeast_burnsideUpperConst :
    IsLeast
      {b : ℝ | -1 < b ∧ ∀ n : ℕ, 1 ≤ n →
        (n ! : ℝ) < √(2 * π) * (((n : ℝ) + b) / exp 1) ^ ((n : ℝ) + b)}
      burnsideUpperConst := by
  refine ⟨⟨by rw [burnsideUpperConst_def]; norm_num, fun n _ ↦ factorial_lt_burnside n⟩, ?_⟩
  rintro b ⟨hb, h⟩
  exact (forall_factorial_lt_burnside_iff hb).mp h

/-- `burnsideUpperConst` is the least nonnegative real shift satisfying the strict upper
Burnside inequality for all positive integers `1 ≤ n`. -/
theorem isLeast_nonneg_burnsideUpperConst :
    IsLeast
      {b : ℝ | 0 ≤ b ∧ ∀ n : ℕ, 1 ≤ n →
        (n ! : ℝ) < √(2 * π) * (((n : ℝ) + b) / exp 1) ^ ((n : ℝ) + b)}
      burnsideUpperConst := by
  refine ⟨⟨by rw [burnsideUpperConst_def]; norm_num, fun n _ ↦ factorial_lt_burnside n⟩, ?_⟩
  rintro b ⟨hb, h⟩
  exact (forall_factorial_lt_burnside_iff (by linarith [hb])).mp h

/-! ### Concrete intended-domain specializations -/

/-- Concrete strict decimal Burnside enclosure at `n = 2` (`2! = 2`):
`√(2 * π) * ((2 + 0.428844044) / exp 1) ^ (2 + 0.428844044) < 2 <
  √(2 * π) * ((2 + 1 / 2) / exp 1) ^ (2 + 1 / 2)`. -/
theorem burnside_strict_bounds_two :
    √(2 * π) * ((2 + (0.428844044 : ℝ)) / exp 1) ^ (2 + (0.428844044 : ℝ)) < 2 ∧
      (2 : ℝ) < √(2 * π) * ((2 + (1 / 2 : ℝ)) / exp 1) ^ (2 + (1 / 2 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · have hlt_d9 : burnsideFun 2 (0.428844044 : ℝ) < burnsideFun 2 burnsideLowerConst :=
      strictMonoOn_burnsideFun (by omega : 1 ≤ 2)
        (by norm_num : (0 : ℝ) ≤ 0.428844044) burnsideLowerConst_pos.le burnsideLowerConst_gt_d9
    have hlt_fac := burnside_lt_factorial (by omega : 2 ≤ 2)
    rw [burnside_expr_eq_burnsideFun, show ((2 ! : ℕ) : ℝ) = 2 by norm_num] at hlt_fac
    have hlhs :
        √(2 * π) * ((2 + (0.428844044 : ℝ)) / exp 1) ^ (2 + (0.428844044 : ℝ)) =
          burnsideFun 2 (0.428844044 : ℝ) := by
      simpa using burnside_expr_eq_burnsideFun 2 (0.428844044 : ℝ)
    rw [hlhs]
    exact hlt_d9.trans hlt_fac
  · have hup := factorial_lt_burnside 2
    simpa [burnsideUpperConst_def, show ((2 ! : ℕ) : ℝ) = 2 by norm_num] using hup

/-- Concrete strict Burnside double inequality at `n = 10`:
`√(2 * π) * ((10 + burnsideLowerConst) / exp 1) ^ (10 + burnsideLowerConst) < 10! <
  √(2 * π) * ((10 + burnsideUpperConst) / exp 1) ^ (10 + burnsideUpperConst)`. -/
theorem burnside_strict_bounds_ten :
    √(2 * π) * ((10 + burnsideLowerConst) / exp 1) ^ (10 + burnsideLowerConst) < (10 ! : ℝ) ∧
      ((10 ! : ℝ)) <
        √(2 * π) * ((10 + burnsideUpperConst) / exp 1) ^ (10 + burnsideUpperConst) := by
  simpa using burnside_lt_factorial_lt_burnside (by omega : 2 ≤ 10)

end Papers.arxiv_1911_02824

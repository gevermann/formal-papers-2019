module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren Glass, Joshua Wagner, "Arithmetical
   Structures on Paths With a Doubled Edge", arXiv:1903.01398 (v1),
   https://arxiv.org/abs/1903.01398.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BallotExt
public import Papers.arxiv_1903_01398.SmoothParam
public import Papers.arxiv_1903_01398.ThreeArmCasesTwo

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth Counts and Ballot Reduction for $\mathcal{P}_{3,n}$

Formalization of the remainder of Section 5 of Darren Glass and Joshua Wagner, "Arithmetical
Structures on Paths With a Doubled Edge"
(`wagner-glass-2-20-19.tex`, `arXiv:1903.01398v1`, lines 648–781):
bridging `smoothArithCount 3 n` to `p3SmoothParamSet n`,
base evaluations, the repaired Theorem 5.3 for `n ≥ 5`, the 20 smooth entries of Table 3,
the Section 5 auxiliary functions $\eta_1, \eta_2, \eta_3, \gamma$, the exact Catalan--ballot
reduction for the total count on $\mathcal{P}_{3,n}$, the residue-class asymptotic limits, and
the asymptotic constant `469367 / 3600`.

## Main declarations

- **Smooth count bridge, base values, and Theorem 5.3**:
  `smoothArithCount_three_eq_ncard`, `smoothArithCount_three_one`,
  `smoothArithCount_three_two`, `smoothArithCount_three_three`,
  `smoothArithCount_three_four`, `smoothArithCount_three_five`,
  `four_mul_smoothArithCount_three`, `cast_smoothArithCount_three_eq`,
  `real_smoothArithCount_three_eq`, `table_P3n_smooth_values`.
- **Section 5 auxiliary functions and linear identity**: `eta1`, `eta2`, `eta3`, `etaTot`,
  `gamma3` (with `_def`, `_apply`, `_eq_sub` lemmas), and `p3_smooth_linear_eq`.
- **Ballot reduction and asymptotic limits**: `p3_total_formula_of_smooth_counts`,
  `p3_total_formula_of_smooth_counts_real`, `p3_total_formula_ge_three_of_smooth_counts`,
  `p3_total_formula_ge_three_of_smooth_counts_real`,
  `tendsto_sum_mod_four_one_ballotTriangle_div_catalan`,
  `tendsto_sum_mod_four_three_ballotTriangle_div_catalan`,
  `tendsto_sum_mod_four_zero_ballotTriangle_div_catalan`,
  `tendsto_p3_total_div_catalan_of_smooth_counts`.

## Source correspondence

- Section 5 (`wagner-glass-2-20-19.tex`, `lines 648–781`):
  - Theorem 5.3 (`lines 648–693`): `smoothArithCount_three_one`–`five`,
    `four_mul_smoothArithCount_three`, `cast_smoothArithCount_three_eq`,
    `real_smoothArithCount_three_eq`.
  - Table 3 (`lines 695–725`, smooth column): `table_P3n_smooth_values`.
  - Auxiliary functions (`lines 727–758`): `eta1`, `eta2`, `eta3`, `etaTot`, `gamma3`,
    `p3_smooth_linear_eq`.
  - Ballot reduction (`lines 760–769`): `p3_total_formula_of_smooth_counts`,
    `p3_total_formula_ge_three_of_smooth_counts`.
  - Asymptotics (`lines 771–780`): `tendsto_sum_mod_four_one_ballotTriangle_div_catalan`,
    `tendsto_sum_mod_four_three_ballotTriangle_div_catalan`,
    `tendsto_sum_mod_four_zero_ballotTriangle_div_catalan`,
    `tendsto_p3_total_div_catalan_of_smooth_counts`.

## Formalization notes

In `arXiv:1903.01398v1`, Section 5:
- Line 657 writes `|\Arith(\CP_{3,1})| = 4`, `|\Arith(\CP_{3,2})| = 17`,
  `|\Arith(\CP_{3,n})| = 48`, and `|\Arith(\CP_{3,4})| = 95`, meaning `|\SArith|` on
  `\CP_{3,1}, \CP_{3,2}, \CP_{3,3}, \CP_{3,4}`.
- Due to the omitted `t = 2` and `t = 3` boundary terms in Table 2 (documented in
  `ThreeArmCasesTwo.lean`), the Theorem 5.3 constant terms for `n ≡ 1, 3 (mod 4)`
  (`lines 651, 653`) shift from `205/4` and `209/4` to `209/4` and `213/4`, and every odd
  `n ≥ 5` entry in Table 3 (`lines 706–720`) increases by `1`:
  `(5, 166), (7, 377), (9, 680), (11, 1079), (13, 1570), (15, 2157), (17, 2836), (19, 3611)`.
- Consequently, `\eta_3(1), \eta_3(3)` shift from `-23, -2` (`lines 736, 740`) to `-24, -3`;
  `\gamma(1), \gamma(3)` shift from `3/4, 11/4` (`lines 752, 754`) to `7/4, 15/4`; the tail
  `-13 C(n, 1) - 7 C(n, 2) - C(n, 4)` (`line 765`) becomes
  `-14 C(n, 1) - 7 C(n, 2) - C(n, 3) - C(n, 4)` (`-23 C_{n-1} + 3 C_{n-2}` for `n ≥ 3`); and
  the asymptotic ratio `|\Arith(\CP_{3,n})| / C_n` (`line 780`) shifts from `78157 / 600` to
  `469367 / 3600`.
-/

public section

namespace Papers.arxiv_1903_01398

/-! ### Smooth counts for $\mathcal{P}_{3,n}$, Theorem 5.3, and Table 3 -/

section SmoothThreeArm

/-- Bridge equating `smoothArithCount 3 n` to `(p3SmoothParamSet n).ncard`. -/
theorem smoothArithCount_three_eq_ncard (n : ℕ) :
    smoothArithCount 3 n = (p3SmoothParamSet n).ncard := by
  rw [smoothArithCount_def, Nat.card_congr (sArithCP_equiv_rbar_three n),
    Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ mem_p3SmoothParamSet.symm),
    Nat.card_coe_set_eq]

/-- Theorem 5.3 (base case `n = 1`): `smoothArithCount 3 1 = 4`. -/
theorem smoothArithCount_three_one : smoothArithCount 3 1 = 4 := by
  rw [smoothArithCount_three_eq_ncard, ncard_p3SmoothParamSet_one]

/-- Theorem 5.3 (base case `n = 2`): `smoothArithCount 3 2 = 17`. -/
theorem smoothArithCount_three_two : smoothArithCount 3 2 = 17 := by
  rw [smoothArithCount_three_eq_ncard, ncard_p3SmoothParamSet_two]

/-- Theorem 5.3 (base case `n = 3`): `smoothArithCount 3 3 = 48`. -/
theorem smoothArithCount_three_three : smoothArithCount 3 3 = 48 := by
  rw [smoothArithCount_three_eq_ncard, ncard_p3SmoothParamSet_three]

/-- Theorem 5.3 (base case `n = 4`): `smoothArithCount 3 4 = 95`. -/
theorem smoothArithCount_three_four : smoothArithCount 3 4 = 95 := by
  rw [smoothArithCount_three_eq_ncard, ncard_p3SmoothParamSet_four]

/-- Repaired Theorem 5.3 / Table 3 value for `n = 5`: `smoothArithCount 3 5 = 166`. -/
theorem smoothArithCount_three_five : smoothArithCount 3 5 = 166 := by
  rw [smoothArithCount_three_eq_ncard, ncard_p3SmoothParamSet_five]

/-- Repaired Theorem 5.3 in `ℕ` for all `n ≥ 5`. -/
theorem four_mul_smoothArithCount_three {n : ℕ} (hn : 5 ≤ n) :
    4 * smoothArithCount 3 n =
      if n % 4 = 1 then 47 * n ^ 2 - 144 * n + 209
      else if n % 4 = 2 then 47 * n ^ 2 - 144 * n + 204
      else if n % 4 = 3 then 47 * n ^ 2 - 144 * n + 213
      else 47 * n ^ 2 - 144 * n + 208 := by
  rw [smoothArithCount_three_eq_ncard]
  exact four_mul_ncard_p3SmoothParamSet hn

/-- Repaired Theorem 5.3 over `ℚ` for all `n ≥ 5`. -/
theorem cast_smoothArithCount_three_eq {n : ℕ} (hn : 5 ≤ n) :
    (smoothArithCount 3 n : ℚ) =
      (47 / 4 : ℚ) * (n : ℚ) ^ 2 - 36 * (n : ℚ) +
        (if n % 4 = 1 then 209 / 4 else if n % 4 = 2 then 51
          else if n % 4 = 3 then 213 / 4 else 52) := by
  have hle : 144 * n ≤ 47 * n ^ 2 := by nlinarith
  have h4 := congrArg (Nat.cast : ℕ → ℚ) (four_mul_smoothArithCount_three hn)
  have hcast : ((47 * n ^ 2 - 144 * n : ℕ) : ℚ) = 47 * (n : ℚ) ^ 2 - 144 * (n : ℚ) := by
    rw [Nat.cast_sub hle]; push_cast; ring
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 ∨ n % 4 = 0) with hc | hc | hc | hc
  · simp only [hc, ↓reduceIte] at h4 ⊢; push_cast at h4; rw [hcast] at h4; linarith
  · simp only [hc, ↓reduceIte, show ¬ (2 : ℕ) = 1 by decide] at h4 ⊢
    push_cast at h4; rw [hcast] at h4; linarith
  · simp only [hc, ↓reduceIte, show ¬ (3 : ℕ) = 1 by decide,
      show ¬ (3 : ℕ) = 2 by decide] at h4 ⊢
    push_cast at h4; rw [hcast] at h4; linarith
  · simp only [hc, ↓reduceIte, show ¬ (0 : ℕ) = 1 by decide,
      show ¬ (0 : ℕ) = 2 by decide, show ¬ (0 : ℕ) = 3 by decide] at h4 ⊢
    push_cast at h4; rw [hcast] at h4; linarith

/-- Repaired Theorem 5.3 over `ℝ` for all `n ≥ 5`. -/
theorem real_smoothArithCount_three_eq {n : ℕ} (hn : 5 ≤ n) :
    (smoothArithCount 3 n : ℝ) =
      (47 / 4 : ℝ) * (n : ℝ) ^ 2 - 36 * (n : ℝ) +
        (if n % 4 = 1 then 209 / 4 else if n % 4 = 2 then 51
          else if n % 4 = 3 then 213 / 4 else 52) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (cast_smoothArithCount_three_eq hn)
  split_ifs at h ⊢ <;> push_cast at h ⊢ <;> linarith

private lemma smoothArithCount_three_of_four_mul {n v : ℕ} (hn : 5 ≤ n)
    (h : (if n % 4 = 1 then 47 * n ^ 2 - 144 * n + 209
      else if n % 4 = 2 then 47 * n ^ 2 - 144 * n + 204
      else if n % 4 = 3 then 47 * n ^ 2 - 144 * n + 213
      else 47 * n ^ 2 - 144 * n + 208) = 4 * v) :
    smoothArithCount 3 n = v := by
  have h4 := four_mul_smoothArithCount_three hn
  omega

/-- All 20 smooth values of Table 3 (`lines 695–725`), with repaired odd entries
for `5 ≤ n ≤ 19`. -/
theorem table_P3n_smooth_values :
    smoothArithCount 3 1 = 4 ∧ smoothArithCount 3 2 = 17 ∧
      smoothArithCount 3 3 = 48 ∧ smoothArithCount 3 4 = 95 ∧
      smoothArithCount 3 5 = 166 ∧ smoothArithCount 3 6 = 258 ∧
      smoothArithCount 3 7 = 377 ∧ smoothArithCount 3 8 = 516 ∧
      smoothArithCount 3 9 = 680 ∧ smoothArithCount 3 10 = 866 ∧
      smoothArithCount 3 11 = 1079 ∧ smoothArithCount 3 12 = 1312 ∧
      smoothArithCount 3 13 = 1570 ∧ smoothArithCount 3 14 = 1850 ∧
      smoothArithCount 3 15 = 2157 ∧ smoothArithCount 3 16 = 2484 ∧
      smoothArithCount 3 17 = 2836 ∧ smoothArithCount 3 18 = 3210 ∧
      smoothArithCount 3 19 = 3611 ∧ smoothArithCount 3 20 = 4032 := by
  refine ⟨smoothArithCount_three_one, smoothArithCount_three_two,
    smoothArithCount_three_three, smoothArithCount_three_four,
    smoothArithCount_three_five,
    smoothArithCount_three_of_four_mul (by decide) (by decide),
    smoothArithCount_three_of_four_mul (by decide) (by decide),
    smoothArithCount_three_of_four_mul (by decide) (by decide),
    smoothArithCount_three_of_four_mul (by decide) (by decide),
    smoothArithCount_three_of_four_mul (by decide) (by decide),
    smoothArithCount_three_of_four_mul (by decide) (by decide),
    smoothArithCount_three_of_four_mul (by decide) (by decide),
    smoothArithCount_three_of_four_mul (by decide) (by decide),
    smoothArithCount_three_of_four_mul (by decide) (by decide),
    smoothArithCount_three_of_four_mul (by decide) (by decide),
    smoothArithCount_three_of_four_mul (by decide) (by decide),
    smoothArithCount_three_of_four_mul (by decide) (by decide),
    smoothArithCount_three_of_four_mul (by decide) (by decide),
    smoothArithCount_three_of_four_mul (by decide) (by decide),
    smoothArithCount_three_of_four_mul (by decide) (by decide)⟩

end SmoothThreeArm

/-! ### Section 5 auxiliary functions and linear identity -/

section AuxFunctions

/-- Section 5 correction function $\eta_1(k)$ for $\mathcal{P}_{1,k}$. -/
def eta1 (k : ℕ) : ℤ := if k = 1 then -1 else if k = 2 then -1 else 0

theorem eta1_def :
    eta1 = fun k : ℕ ↦ if k = 1 then (-1 : ℤ) else if k = 2 then -1 else 0 := by rfl

@[simp]
theorem eta1_apply (k : ℕ) :
    eta1 k = if k = 1 then (-1 : ℤ) else if k = 2 then -1 else 0 := by rfl

/-- Section 5 correction function $\eta_2(k)$ for $\mathcal{P}_{2,k}$. -/
def eta2 (k : ℕ) : ℤ := if k = 1 then 6 else if k = 2 then 2 else if k = 3 then 1 else 0

theorem eta2_def :
    eta2 = fun k : ℕ ↦
      if k = 1 then (6 : ℤ) else if k = 2 then 2 else if k = 3 then 1 else 0 := by rfl

@[simp]
theorem eta2_apply (k : ℕ) :
    eta2 k = if k = 1 then (6 : ℤ) else if k = 2 then 2 else if k = 3 then 1 else 0 := by rfl

/-- Repaired Section 5 correction function $\eta_3(k)$ for $\mathcal{P}_{3,k}$. -/
def eta3 (k : ℕ) : ℤ :=
  if k = 1 then -24 else if k = 2 then -9 else if k = 3 then -3 else if k = 4 then -1 else 0

theorem eta3_def :
    eta3 = fun k : ℕ ↦
      if k = 1 then (-24 : ℤ) else if k = 2 then -9
        else if k = 3 then -3 else if k = 4 then -1 else 0 := by rfl

@[simp]
theorem eta3_apply (k : ℕ) :
    eta3 k = if k = 1 then (-24 : ℤ) else if k = 2 then -9
      else if k = 3 then -3 else if k = 4 then -1 else 0 := by rfl

/-- Combined Section 5 correction function $\eta_3(k) + 2 \eta_2(k) + 2 \eta_1(k)$. -/
def etaTot (k : ℕ) : ℤ := eta3 k + 2 * eta2 k + 2 * eta1 k

theorem etaTot_def : etaTot = fun k : ℕ ↦ eta3 k + 2 * eta2 k + 2 * eta1 k := by rfl

@[simp]
theorem etaTot_apply (k : ℕ) : etaTot k = eta3 k + 2 * eta2 k + 2 * eta1 k := by rfl

/-- Explicit piecewise formula for `etaTot k`: `-14, -7, -1, -1` on `1..4` and `0` thereafter. -/
theorem etaTot_eq (k : ℕ) :
    etaTot k =
      if k = 1 then -14 else if k = 2 then -7 else if k = 3 then -1
        else if k = 4 then -1 else 0 := by
  rcases k with _ | _ | _ | _ | _ | m <;> simp

/-- Repaired Section 5 modulo-`4` periodic function $\gamma(k)$. -/
def gamma3 (k : ℕ) : ℚ :=
  if k % 4 = 1 then 7 / 4 else if k % 4 = 2 then 0 else if k % 4 = 3 then 15 / 4 else 2

theorem gamma3_def :
    gamma3 = fun k : ℕ ↦
      if k % 4 = 1 then (7 / 4 : ℚ) else if k % 4 = 2 then 0
        else if k % 4 = 3 then 15 / 4 else 2 := by rfl

@[simp]
theorem gamma3_apply (k : ℕ) :
    gamma3 k =
      if k % 4 = 1 then (7 / 4 : ℚ) else if k % 4 = 2 then 0
        else if k % 4 = 3 then 15 / 4 else 2 := by rfl

/-- Verification that `eta1 k` equals `s1 k - 4` for `1 ≤ k`. -/
theorem eta1_eq_sub {s1 : ℕ → ℕ} (hs1_1 : s1 1 = 3) (hs1_2 : s1 2 = 3)
    (hs1_ge : ∀ {k}, 3 ≤ k → s1 k = 4) {k : ℕ} (hk : 1 ≤ k) :
    eta1 k = (s1 k : ℤ) - 4 := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
  · simp [hs1_1]
  · simp [hs1_2]
  · rw [hs1_ge hk3]; simp [show k ≠ 1 by omega, show k ≠ 2 by omega]

/-- Verification that `eta2 k` equals `s2 k - (9 * k - 11 + ⌊(k - 3) / 4⌋)` for `1 ≤ k`. -/
theorem eta2_eq_sub {s2 : ℕ → ℕ} (hs2_1 : s2 1 = 3) (hs2_2 : s2 2 = 8) (hs2_3 : s2 3 = 17)
    (hs2_ge : ∀ {k}, 4 ≤ k → s2 k = 9 * k - 11 + (k - 3) / 4) {k : ℕ} (hk : 1 ≤ k) :
    eta2 k = (s2 k : ℤ) - (9 * (k : ℤ) - 11 + ((k : ℤ) - 3) / 4) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | hk4
  · simp [hs2_1]
  · simp [hs2_2]
  · simp [hs2_3]
  · have hle : 11 ≤ 9 * k := by omega
    rw [hs2_ge hk4]
    simp only [eta2_apply, show k ≠ 1 by omega, ↓reduceIte, show k ≠ 2 by omega,
      show k ≠ 3 by omega, Nat.cast_add, Int.natCast_ediv, Nat.cast_ofNat]
    zify [hle]
    have hdiv : ((k - 3 : ℕ) : ℤ) / 4 = ((k : ℤ) - 3) / 4 := by
      congr 1; omega
    omega

/-- Verification that `eta3 k` equals `smoothArithCount 3 k` minus the Theorem 5.3 quadratic
polynomials for `1 ≤ k`. -/
theorem eta3_eq_sub {k : ℕ} (hk : 1 ≤ k) :
    (eta3 k : ℚ) = (smoothArithCount 3 k : ℚ) -
      ((47 / 4 : ℚ) * (k : ℚ) ^ 2 - 36 * (k : ℚ) +
        (if k % 4 = 1 then 209 / 4 else if k % 4 = 2 then 51
          else if k % 4 = 3 then 213 / 4 else 52)) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with
    rfl | rfl | rfl | rfl | hk5
  · norm_num [smoothArithCount_three_one]
  · norm_num [smoothArithCount_three_two]
  · norm_num [smoothArithCount_three_three]
  · norm_num [smoothArithCount_three_four]
  · rw [cast_smoothArithCount_three_eq hk5]
    simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
      show k ≠ 4 by omega]

/-- Exact linear identity for `smoothArithCount 3 k + 2 * s2 k + 2 * s1 k` across all `k ≥ 1`. -/
theorem p3_smooth_linear_eq {s1 s2 : ℕ → ℕ}
    (hs1_1 : s1 1 = 3) (hs1_2 : s1 2 = 3) (hs1_ge : ∀ {k}, 3 ≤ k → s1 k = 4)
    (hs2_1 : s2 1 = 3) (hs2_2 : s2 2 = 8) (hs2_3 : s2 3 = 17)
    (hs2_ge : ∀ {k}, 4 ≤ k → s2 k = 9 * k - 11 + (k - 3) / 4)
    {k : ℕ} (hk : 1 ≤ k) :
    (smoothArithCount 3 k : ℚ) + 2 * (s2 k : ℚ) + 2 * (s1 k : ℚ) =
      (47 / 4 : ℚ) * (k : ℚ) ^ 2 - (35 / 2 : ℚ) * (k : ℚ) + 34 +
        gamma3 k + (etaTot k : ℚ) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with
    rfl | rfl | rfl | rfl | hk5
  · norm_num [smoothArithCount_three_one, hs1_1, hs2_1]
  · norm_num [smoothArithCount_three_two, hs1_2, hs2_2]
  · norm_num [smoothArithCount_three_three, hs1_ge (by decide : 3 ≤ 3), hs2_3]
  · norm_num [smoothArithCount_three_four, hs1_ge (by decide : 3 ≤ 4),
      hs2_ge (by decide : 4 ≤ 4)]
  · have h1 := hs1_ge (show 3 ≤ k by omega)
    have h2 := hs2_ge (show 4 ≤ k by omega)
    have h3 := cast_smoothArithCount_three_eq hk5
    have heta : etaTot k = 0 := by
      rw [etaTot_eq]
      simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
        show k ≠ 4 by omega]
    have hle : 11 ≤ 9 * k := by omega
    have h2q : (s2 k : ℚ) = 9 * (k : ℚ) - 11 + (((k - 3) / 4 : ℕ) : ℚ) := by
      rw [h2]; push_cast [hle]; ring
    have hdiv_mod : 4 * ((k - 3) / 4) =
        if k % 4 = 1 then k - 5 else if k % 4 = 2 then k - 6
          else if k % 4 = 3 then k - 3 else k - 4 := by
      split_ifs <;> omega
    rw [h1, h2q, h3, heta, Int.cast_zero, add_zero, gamma3_apply]
    rcases (by omega : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 ∨ k % 4 = 0) with
      hc | hc | hc | hc
    · have h4 : 4 * (((k - 3) / 4 : ℕ) : ℚ) = (k : ℚ) - 5 := by
        have hm : 4 * ((k - 3) / 4) = k - 5 := by rw [hdiv_mod]; simp [hc]
        have := congrArg (Nat.cast : ℕ → ℚ) hm
        push_cast [show 5 ≤ k by omega] at this
        exact this
      simp only [hc, ↓reduceIte]; push_cast; linarith
    · have h4 : 4 * (((k - 3) / 4 : ℕ) : ℚ) = (k : ℚ) - 6 := by
        have hm : 4 * ((k - 3) / 4) = k - 6 := by
          rw [hdiv_mod]; simp [hc, show ¬ (2 : ℕ) = 1 by decide]
        have := congrArg (Nat.cast : ℕ → ℚ) hm
        push_cast [show 6 ≤ k by omega] at this
        exact this
      simp only [hc, ↓reduceIte, show ¬ (2 : ℕ) = 1 by decide]
      push_cast; linarith
    · have h4 : 4 * (((k - 3) / 4 : ℕ) : ℚ) = (k : ℚ) - 3 := by
        have hm : 4 * ((k - 3) / 4) = k - 3 := by
          rw [hdiv_mod]; simp [hc, show ¬ (3 : ℕ) = 1 by decide, show ¬ (3 : ℕ) = 2 by decide]
        have := congrArg (Nat.cast : ℕ → ℚ) hm
        push_cast [show 3 ≤ k by omega] at this
        exact this
      simp only [hc, ↓reduceIte, show ¬ (3 : ℕ) = 1 by decide,
        show ¬ (3 : ℕ) = 2 by decide]
      push_cast; linarith
    · have h4 : 4 * (((k - 3) / 4 : ℕ) : ℚ) = (k : ℚ) - 4 := by
        have hm : 4 * ((k - 3) / 4) = k - 4 := by
          rw [hdiv_mod]
          simp [hc, show ¬ (0 : ℕ) = 1 by decide, show ¬ (0 : ℕ) = 2 by decide,
            show ¬ (0 : ℕ) = 3 by decide]
        have := congrArg (Nat.cast : ℕ → ℚ) hm
        push_cast [show 4 ≤ k by omega] at this
        exact this
      simp only [hc, ↓reduceIte, show ¬ (0 : ℕ) = 1 by decide,
        show ¬ (0 : ℕ) = 2 by decide, show ¬ (0 : ℕ) = 3 by decide]
      push_cast; linarith

end AuxFunctions

/-! ### Ballot-triangle reduction and asymptotic limits for $\mathcal{P}_{3,n}$ -/

section BallotReduction

private lemma sum_ballotTriangle_gamma3 (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (Nat.ballotTriangle n k : ℚ) * gamma3 k =
      (7 / 4 : ℚ) * (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 1),
        (Nat.ballotTriangle n k : ℚ)) +
      (15 / 4 : ℚ) * (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 3),
        (Nat.ballotTriangle n k : ℚ)) +
      2 * (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 0),
        (Nat.ballotTriangle n k : ℚ)) := by
  have hterm : ∀ k : ℕ, (Nat.ballotTriangle n k : ℚ) * gamma3 k =
      (if k % 4 = 1 then (7 / 4 : ℚ) * (Nat.ballotTriangle n k : ℚ) else 0) +
        (if k % 4 = 3 then (15 / 4 : ℚ) * (Nat.ballotTriangle n k : ℚ) else 0) +
        (if k % 4 = 0 then 2 * (Nat.ballotTriangle n k : ℚ) else 0) := by
    intro k
    rw [gamma3_apply]
    rcases (by omega : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 ∨ k % 4 = 0) with hc | hc | hc | hc
    · simp [hc, mul_comm]
    · simp [hc]
    · simp [hc, show ¬ (3 : ℕ) = 1 by decide, mul_comm]
    · simp [hc, show ¬ (0 : ℕ) = 1 by decide, show ¬ (0 : ℕ) = 3 by decide, mul_comm]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]

private lemma sum_ballotTriangle_etaTot (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (Nat.ballotTriangle n k : ℚ) * (etaTot k : ℚ) =
      -14 * (Nat.ballotTriangle n 1 : ℚ) - 7 * (Nat.ballotTriangle n 2 : ℚ) -
        (Nat.ballotTriangle n 3 : ℚ) - (Nat.ballotTriangle n 4 : ℚ) := by
  have h1 :
      ∑ k ∈ Finset.Icc 1 n, (Nat.ballotTriangle n k : ℚ) * (etaTot k : ℚ) =
        ∑ k ∈ Finset.Icc 1 (max n 4), (Nat.ballotTriangle n k : ℚ) * (etaTot k : ℚ) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left n 4)) fun k hk hkn ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hk hkn
    rw [Nat.ballotTriangle_of_lt (hkn hk.1), Nat.cast_zero, zero_mul]
  have h2 :
      ∑ k ∈ Finset.Icc 1 4, (Nat.ballotTriangle n k : ℚ) * (etaTot k : ℚ) =
        ∑ k ∈ Finset.Icc 1 (max n 4), (Nat.ballotTriangle n k : ℚ) * (etaTot k : ℚ) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right n 4)) fun k hk hk4 ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hk hk4
    have hgt : 4 < k := hk4 hk.1
    rw [etaTot_eq]
    simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
      show k ≠ 4 by omega]
  rw [h1, ← h2]
  have hexp : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hexp]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    or_self, not_false_eq_true, etaTot_eq]
  norm_num
  ring

/-- Exact Section 5 ballot-triangle formula over `ℚ` for all `n ≥ 1`. -/
theorem p3_total_formula_of_smooth_counts {s1 s2 : ℕ → ℕ}
    (hs1_1 : s1 1 = 3) (hs1_2 : s1 2 = 3) (hs1_ge : ∀ {k}, 3 ≤ k → s1 k = 4)
    (hs2_1 : s2 1 = 3) (hs2_2 : s2 2 = 8) (hs2_3 : s2 3 = 17)
    (hs2_ge : ∀ {k}, 4 ≤ k → s2 k = 9 * k - 11 + (k - 3) / 4)
    {n : ℕ} (hn : 1 ≤ n) :
    ((∑ k ∈ Finset.Icc 1 n, Nat.ballotTriangle n k *
        (smoothArithCount 3 k + 2 * s2 k + 2 * s1 k) : ℕ) : ℚ) =
      (47 / 2 : ℚ) * (catalan (n + 2) : ℚ) -
        (305 / 4 : ℚ) * (catalan (n + 1) : ℚ) +
        (253 / 4 : ℚ) * (catalan n : ℚ) -
        14 * (Nat.ballotTriangle n 1 : ℚ) -
        7 * (Nat.ballotTriangle n 2 : ℚ) -
        (Nat.ballotTriangle n 3 : ℚ) -
        (Nat.ballotTriangle n 4 : ℚ) +
        (7 / 4 : ℚ) * (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 1),
          (Nat.ballotTriangle n k : ℚ)) +
        (15 / 4 : ℚ) * (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 3),
          (Nat.ballotTriangle n k : ℚ)) +
        2 * (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 0),
          (Nat.ballotTriangle n k : ℚ)) := by
  have hcast :
      ((∑ k ∈ Finset.Icc 1 n, Nat.ballotTriangle n k *
          (smoothArithCount 3 k + 2 * s2 k + 2 * s1 k) : ℕ) : ℚ) =
        ∑ k ∈ Finset.Icc 1 n, (Nat.ballotTriangle n k : ℚ) *
          ((smoothArithCount 3 k : ℚ) + 2 * (s2 k : ℚ) + 2 * (s1 k : ℚ)) := by
    push_cast; rfl
  rw [hcast]
  have hcongr :
      ∑ k ∈ Finset.Icc 1 n, (Nat.ballotTriangle n k : ℚ) *
          ((smoothArithCount 3 k : ℚ) + 2 * (s2 k : ℚ) + 2 * (s1 k : ℚ)) =
        ∑ k ∈ Finset.Icc 1 n, (Nat.ballotTriangle n k : ℚ) *
          ((47 / 4 : ℚ) * (k : ℚ) ^ 2 - (35 / 2 : ℚ) * (k : ℚ) + 34 +
            gamma3 k + (etaTot k : ℚ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [p3_smooth_linear_eq hs1_1 hs1_2 hs1_ge hs2_1 hs2_2 hs2_3 hs2_ge
      (Finset.mem_Icc.mp hk).1]
  rw [hcongr]
  have hsplit :
      ∑ k ∈ Finset.Icc 1 n, (Nat.ballotTriangle n k : ℚ) *
          ((47 / 4 : ℚ) * (k : ℚ) ^ 2 - (35 / 2 : ℚ) * (k : ℚ) + 34 +
            gamma3 k + (etaTot k : ℚ)) =
        (47 / 4 : ℚ) * (∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ 2 * (Nat.ballotTriangle n k : ℚ)) -
          (35 / 2 : ℚ) * (∑ k ∈ Finset.Icc 1 n, (k : ℚ) * (Nat.ballotTriangle n k : ℚ)) +
          34 * (∑ k ∈ Finset.Icc 1 n, (Nat.ballotTriangle n k : ℚ)) +
          (∑ k ∈ Finset.Icc 1 n, (Nat.ballotTriangle n k : ℚ) * gamma3 k) +
          (∑ k ∈ Finset.Icc 1 n, (Nat.ballotTriangle n k : ℚ) * (etaTot k : ℚ)) := by
    have hmul : ∀ k : ℕ, (Nat.ballotTriangle n k : ℚ) *
        ((47 / 4 : ℚ) * (k : ℚ) ^ 2 - (35 / 2 : ℚ) * (k : ℚ) + 34 +
          gamma3 k + (etaTot k : ℚ)) =
        (47 / 4 : ℚ) * ((k : ℚ) ^ 2 * (Nat.ballotTriangle n k : ℚ)) -
          (35 / 2 : ℚ) * ((k : ℚ) * (Nat.ballotTriangle n k : ℚ)) +
          34 * (Nat.ballotTriangle n k : ℚ) +
          (Nat.ballotTriangle n k : ℚ) * gamma3 k +
          (Nat.ballotTriangle n k : ℚ) * (etaTot k : ℚ) := fun k ↦ by ring
    simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h0 : ∑ k ∈ Finset.Icc 1 n, (Nat.ballotTriangle n k : ℚ) = (catalan n : ℚ) := by
    exact_mod_cast Nat.sum_Icc_one_ballotTriangle hn
  have h1 := Nat.cast_sum_Icc_mul_ballotTriangle (R := ℚ) n
  have h2 := Nat.cast_sum_Icc_sq_mul_ballotTriangle (R := ℚ) n
  rw [hsplit, h0, h1, h2, sum_ballotTriangle_gamma3, sum_ballotTriangle_etaTot]
  ring

/-- Real-valued companion to `p3_total_formula_of_smooth_counts` for all `n ≥ 1`. -/
theorem p3_total_formula_of_smooth_counts_real {s1 s2 : ℕ → ℕ}
    (hs1_1 : s1 1 = 3) (hs1_2 : s1 2 = 3) (hs1_ge : ∀ {k}, 3 ≤ k → s1 k = 4)
    (hs2_1 : s2 1 = 3) (hs2_2 : s2 2 = 8) (hs2_3 : s2 3 = 17)
    (hs2_ge : ∀ {k}, 4 ≤ k → s2 k = 9 * k - 11 + (k - 3) / 4)
    {n : ℕ} (hn : 1 ≤ n) :
    ((∑ k ∈ Finset.Icc 1 n, Nat.ballotTriangle n k *
        (smoothArithCount 3 k + 2 * s2 k + 2 * s1 k) : ℕ) : ℝ) =
      (47 / 2 : ℝ) * (catalan (n + 2) : ℝ) -
        (305 / 4 : ℝ) * (catalan (n + 1) : ℝ) +
        (253 / 4 : ℝ) * (catalan n : ℝ) -
        14 * (Nat.ballotTriangle n 1 : ℝ) -
        7 * (Nat.ballotTriangle n 2 : ℝ) -
        (Nat.ballotTriangle n 3 : ℝ) -
        (Nat.ballotTriangle n 4 : ℝ) +
        (7 / 4 : ℝ) * (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 1),
          (Nat.ballotTriangle n k : ℝ)) +
        (15 / 4 : ℝ) * (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 3),
          (Nat.ballotTriangle n k : ℝ)) +
        2 * (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 0),
          (Nat.ballotTriangle n k : ℝ)) := by
  have h := congrArg (Rat.cast : ℚ → ℝ)
    (p3_total_formula_of_smooth_counts hs1_1 hs1_2 hs1_ge hs2_1 hs2_2 hs2_3 hs2_ge hn)
  push_cast at h ⊢
  exact h

/-- Simplified Catalan-number form over `ℚ` for all `n ≥ 3`. -/
theorem p3_total_formula_ge_three_of_smooth_counts {s1 s2 : ℕ → ℕ}
    (hs1_1 : s1 1 = 3) (hs1_2 : s1 2 = 3) (hs1_ge : ∀ {k}, 3 ≤ k → s1 k = 4)
    (hs2_1 : s2 1 = 3) (hs2_2 : s2 2 = 8) (hs2_3 : s2 3 = 17)
    (hs2_ge : ∀ {k}, 4 ≤ k → s2 k = 9 * k - 11 + (k - 3) / 4)
    {n : ℕ} (hn : 3 ≤ n) :
    ((∑ k ∈ Finset.Icc 1 n, Nat.ballotTriangle n k *
        (smoothArithCount 3 k + 2 * s2 k + 2 * s1 k) : ℕ) : ℚ) =
      (47 / 2 : ℚ) * (catalan (n + 2) : ℚ) -
        (305 / 4 : ℚ) * (catalan (n + 1) : ℚ) +
        (253 / 4 : ℚ) * (catalan n : ℚ) -
        23 * (catalan (n - 1) : ℚ) +
        3 * (catalan (n - 2) : ℚ) +
        (7 / 4 : ℚ) * (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 1),
          (Nat.ballotTriangle n k : ℚ)) +
        (15 / 4 : ℚ) * (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 3),
          (Nat.ballotTriangle n k : ℚ)) +
        2 * (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 0),
          (Nat.ballotTriangle n k : ℚ)) := by
  rw [p3_total_formula_of_smooth_counts hs1_1 hs1_2 hs1_ge hs2_1 hs2_2 hs2_3 hs2_ge
      (by omega : 1 ≤ n),
    Nat.ballotTriangle_one (by omega : 1 ≤ n),
    Nat.ballotTriangle_two (by omega : 2 ≤ n),
    Nat.cast_ballotTriangle_three (R := ℚ) (by omega : 2 ≤ n),
    Nat.cast_ballotTriangle_four (R := ℚ) hn]
  ring

/-- Real-valued companion to `p3_total_formula_ge_three_of_smooth_counts` for all `n ≥ 3`. -/
theorem p3_total_formula_ge_three_of_smooth_counts_real {s1 s2 : ℕ → ℕ}
    (hs1_1 : s1 1 = 3) (hs1_2 : s1 2 = 3) (hs1_ge : ∀ {k}, 3 ≤ k → s1 k = 4)
    (hs2_1 : s2 1 = 3) (hs2_2 : s2 2 = 8) (hs2_3 : s2 3 = 17)
    (hs2_ge : ∀ {k}, 4 ≤ k → s2 k = 9 * k - 11 + (k - 3) / 4)
    {n : ℕ} (hn : 3 ≤ n) :
    ((∑ k ∈ Finset.Icc 1 n, Nat.ballotTriangle n k *
        (smoothArithCount 3 k + 2 * s2 k + 2 * s1 k) : ℕ) : ℝ) =
      (47 / 2 : ℝ) * (catalan (n + 2) : ℝ) -
        (305 / 4 : ℝ) * (catalan (n + 1) : ℝ) +
        (253 / 4 : ℝ) * (catalan n : ℝ) -
        23 * (catalan (n - 1) : ℝ) +
        3 * (catalan (n - 2) : ℝ) +
        (7 / 4 : ℝ) * (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 1),
          (Nat.ballotTriangle n k : ℝ)) +
        (15 / 4 : ℝ) * (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 3),
          (Nat.ballotTriangle n k : ℝ)) +
        2 * (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 0),
          (Nat.ballotTriangle n k : ℝ)) := by
  have h := congrArg (Rat.cast : ℚ → ℝ)
    (p3_total_formula_ge_three_of_smooth_counts hs1_1 hs1_2 hs1_ge hs2_1 hs2_2 hs2_3 hs2_ge hn)
  push_cast at h ⊢
  exact h

/-- Residue `1 mod 4` Catalan-triangle asymptotic limit (`76 / 225`, `line 774`). -/
theorem tendsto_sum_mod_four_one_ballotTriangle_div_catalan :
    Filter.Tendsto
      (fun n ↦ (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 1),
        (Nat.ballotTriangle n k : ℝ)) / (catalan n : ℝ))
      Filter.atTop (nhds (76 / 225)) := by
  have h := Nat.tendsto_sum_filter_mod_four_ballotTriangle_div_catalan (r := 1) le_rfl (by decide)
  norm_num at h
  exact h

/-- Residue `3 mod 4` Catalan-triangle asymptotic limit (`49 / 225`, `line 775`). -/
theorem tendsto_sum_mod_four_three_ballotTriangle_div_catalan :
    Filter.Tendsto
      (fun n ↦ (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 3),
        (Nat.ballotTriangle n k : ℝ)) / (catalan n : ℝ))
      Filter.atTop (nhds (49 / 225)) := by
  have h := Nat.tendsto_sum_filter_mod_four_ballotTriangle_div_catalan
    (r := 3) (by decide) (by decide)
  norm_num at h
  exact h

/-- Residue `0 mod 4` Catalan-triangle asymptotic limit (`32 / 225`, `line 776`). -/
theorem tendsto_sum_mod_four_zero_ballotTriangle_div_catalan :
    Filter.Tendsto
      (fun n ↦ (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = 0),
        (Nat.ballotTriangle n k : ℝ)) / (catalan n : ℝ))
      Filter.atTop (nhds (32 / 225)) := by
  have h := Nat.tendsto_sum_filter_mod_four_ballotTriangle_div_catalan
    (r := 4) (by decide) le_rfl
  norm_num at h
  exact h

private lemma catalan_pos' (n : ℕ) : 0 < catalan n := by
  have h : 0 < (n + 1) * catalan n := by
    rw [succ_mul_catalan_eq_centralBinom]
    exact Nat.centralBinom_pos n
  exact Nat.pos_of_mul_pos_left h

private lemma tendsto_catalan_add_two_div_catalan :
    Filter.Tendsto (fun n ↦ (catalan (n + 2) : ℝ) / (catalan n : ℝ))
      Filter.atTop (nhds 16) := by
  have h1 := Nat.tendsto_catalan_succ_div_catalan.comp (Filter.tendsto_add_atTop_nat 1)
  have hprod := h1.mul Nat.tendsto_catalan_succ_div_catalan
  have hval : (4 : ℝ) * 4 = 16 := by norm_num
  rw [hval] at hprod
  refine hprod.congr fun n ↦ ?_
  have hne : (catalan (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos' (n + 1)).ne'
  simp only [Function.comp_apply]
  exact div_mul_div_cancel₀ hne

private lemma tendsto_catalan_sub_two_div_catalan :
    Filter.Tendsto (fun n ↦ (catalan (n - 2) : ℝ) / (catalan n : ℝ))
      Filter.atTop (nhds (1 / 16)) := by
  have h1 := Nat.tendsto_catalan_sub_one_div_catalan.comp (Filter.tendsto_sub_atTop_nat 1)
  have hprod := h1.mul Nat.tendsto_catalan_sub_one_div_catalan
  have hval : (1 / 4 : ℝ) * (1 / 4) = 1 / 16 := by norm_num
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hne : (catalan (n - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos' (n - 1)).ne'
  simp only [Function.comp_apply, show n - 1 - 1 = n - 2 by omega]
  exact div_mul_div_cancel₀ hne

/-- Repaired asymptotic ratio limit (`469367 / 3600`, `line 780`) for the Section 5 ballot sum. -/
theorem tendsto_p3_total_div_catalan_of_smooth_counts {s1 s2 : ℕ → ℕ}
    (hs1_1 : s1 1 = 3) (hs1_2 : s1 2 = 3) (hs1_ge : ∀ {k}, 3 ≤ k → s1 k = 4)
    (hs2_1 : s2 1 = 3) (hs2_2 : s2 2 = 8) (hs2_3 : s2 3 = 17)
    (hs2_ge : ∀ {k}, 4 ≤ k → s2 k = 9 * k - 11 + (k - 3) / 4) :
    Filter.Tendsto
      (fun n ↦ ((∑ k ∈ Finset.Icc 1 n, Nat.ballotTriangle n k *
          (smoothArithCount 3 k + 2 * s2 k + 2 * s1 k) : ℕ) : ℝ) / (catalan n : ℝ))
      Filter.atTop (nhds (469367 / 3600)) := by
  have ht2 := tendsto_catalan_add_two_div_catalan.const_mul (47 / 2 : ℝ)
  have ht1 := Nat.tendsto_catalan_succ_div_catalan.const_mul (305 / 4 : ℝ)
  have ht0 : Filter.Tendsto (fun _ : ℕ ↦ (253 / 4 : ℝ)) Filter.atTop (nhds (253 / 4 : ℝ)) :=
    tendsto_const_nhds
  have htm1 := Nat.tendsto_catalan_sub_one_div_catalan.const_mul (23 : ℝ)
  have htm2 := tendsto_catalan_sub_two_div_catalan.const_mul (3 : ℝ)
  have hr1 := tendsto_sum_mod_four_one_ballotTriangle_div_catalan.const_mul (7 / 4 : ℝ)
  have hr3 := tendsto_sum_mod_four_three_ballotTriangle_div_catalan.const_mul (15 / 4 : ℝ)
  have hr0 := tendsto_sum_mod_four_zero_ballotTriangle_div_catalan.const_mul (2 : ℝ)
  have hcomb := ((((((ht2.sub ht1).add ht0).sub htm1).add htm2).add hr1).add hr3).add hr0
  have hlim :
      (47 / 2 : ℝ) * 16 - (305 / 4 : ℝ) * 4 + (253 / 4 : ℝ) -
        23 * (1 / 4 : ℝ) + 3 * (1 / 16 : ℝ) +
        (7 / 4 : ℝ) * (76 / 225 : ℝ) + (15 / 4 : ℝ) * (49 / 225 : ℝ) +
        2 * (32 / 225 : ℝ) = 469367 / 3600 := by
    norm_num
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  rw [p3_total_formula_ge_three_of_smooth_counts_real
    hs1_1 hs1_2 hs1_ge hs2_1 hs2_2 hs2_3 hs2_ge hn]
  simp only [add_div, sub_div, mul_div_assoc]
  have hne : (catalan n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos' n).ne'
  rw [div_self hne, mul_one]

end BallotReduction

end Papers.arxiv_1903_01398

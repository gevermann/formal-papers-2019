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
public import Papers.arxiv_1903_01398.OneArm
public import Papers.arxiv_1903_01398.ThreeArmSmooth
public import Papers.arxiv_1903_01398.TwoArm

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Total Arithmetical Structure Counts and Asymptotics for $\mathcal{P}_{3,n}$

Formalization of the total count formula, Table 3 total column, Theorem 1.5
(part 3) asymptotic ratio for $\mathcal{P}_{3,n}$, and the `m = 1, 2, 3` growth-rate instances of
Conjecture 1.4 (`SmoothArithGrowthConjecture`) from Darren Glass and Joshua Wagner, "Arithmetical
Structures on Paths With a Doubled Edge" (`wagner-glass-2-20-19.tex`,
`arXiv:1903.01398v1`, lines 189–199 and 695–781).

## Main declarations

- **Total count decomposition & exact Catalan--ballot formulas**: `arithCount_three_eq_sum`,
  `arithCount_three_formula_rat`, `arithCount_three_formula_real`,
  `arithCount_three_formula_ge_three_rat`, `arithCount_three_formula_ge_three_real`.
- **Table 3 base and 20-row values**: `arithCount_three_one`,
  `arithCount_three_two`, `arithCount_three_three`, `arithCount_three_four`,
  `table_P3n_total_values`, `table_P3n_values`.
- **Theorem 1.5 (part 3) & Conjecture 1.4 (`m = 1, 2, 3`) asymptotics**:
  `tendsto_arithCount_three_div_catalan`, `tendsto_smoothArithCount_one_div_choose`,
  `tendsto_smoothArithCount_two_div_choose`, `tendsto_smoothArithCount_three_div_choose`,
  `smoothArithGrowthConjecture_le_three`.

## Source correspondence

- Section 1 (`wagner-glass-2-20-19.tex`, `lines 189–199`):
  - Conjecture 1.4 (`lines 191–193`, verified for `m = 1, 2, 3`):
    `tendsto_smoothArithCount_one_div_choose`, `tendsto_smoothArithCount_two_div_choose`,
    `tendsto_smoothArithCount_three_div_choose`, `smoothArithGrowthConjecture_le_three`.
  - Theorem 1.5 (part 3, `line 198`): `tendsto_arithCount_three_div_catalan`.
- Section 5 (`wagner-glass-2-20-19.tex`, `lines 695–781`):
  - Table 3 (`lines 695–725`): `table_P3n_total_values`, `table_P3n_values`.
  - Exact total count formula (`lines 762–769`): `arithCount_three_eq_sum`,
    `arithCount_three_formula_rat`, `arithCount_three_formula_ge_three_rat`.
  - Asymptotic constant (`line 780`): `tendsto_arithCount_three_div_catalan`.

## Formalization notes

In `arXiv:1903.01398v1`, Section 5 & Theorem 1.5:
- Because `smoothArithCount 3 k` increases by `1` at every odd `k ≥ 5` (see `ThreeArmSmooth.lean`),
  the total count `arithCount 3 n = ∑_{k=1}^n C(n, k) (|\SArith(\CP_{3,k})| + 2|\SArith(\CP_{2,k})|
  + 2|\SArith(\CP_{1,k})|)` matches Table 3 (`lines 702–705`) for `1 ≤ n ≤ 4` (`16, 55, 200, 698`)
  and increases by `∑_{odd k ∈ [5, n]} C(n, k)` for `5 ≤ n ≤ 20` (`2434, 8534, 30147, ...`).
- In `lines 767–768`, the Catalan-number simplification `-23 C_{n-1} + 3 C_{n-2}` requires `3 ≤ n`
  (since `C(n, 4) = C_{n-1} - 2 C_{n-2}` holds for `3 ≤ n`), whereas `arithCount_three_formula_rat`
  (using `C(n, 1), ..., C(n, 4)`) holds for all `1 ≤ n`.
- In `line 198` (Theorem 1.5 part 3) and `line 780`, the asymptotic ratio
  `|\Arith(\CP_{3,n})| / C_n` equals `469367 / 3600` rather than `78157 / 600`.
- `line 657` prints `|\Arith(\CP_{3,1})| = 4`, `|\Arith(\CP_{3,2})| = 17`,
  `|\Arith(\CP_{3,n})| = 48`, and `|\Arith(\CP_{3,4})| = 95`, meaning `|\SArith|`; the true
  `|\Arith|` values are `16, 55, 200, 698`.
-/

public section

namespace Papers.arxiv_1903_01398

/-! ### Exact Catalan--ballot formulas for `arithCount 3 n` -/

section TotalFormula

/-- Corollary 2.3 expansion of `arithCount 3 n` for all `n : ℕ`:
`arithCount 3 n = ∑ k ∈ Finset.Icc 1 n, C(n, k) * (smoothArithCount 3 k + 2 * smoothArithCount 2 k
+ 2 * smoothArithCount 1 k)`. -/
theorem arithCount_three_eq_sum {n : ℕ} :
    arithCount 3 n =
      ∑ k ∈ Finset.Icc 1 n, Nat.ballotTriangle n k *
        (smoothArithCount 3 k + 2 * smoothArithCount 2 k + 2 * smoothArithCount 1 k) := by
  rw [arithCount_eq_sum_smoothArithCount]
  have h13 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [h13]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  have hc31 : Nat.ballotTriangle 3 1 = 2 := by
    rw [Nat.ballotTriangle_one (by decide)]; exact catalan_two
  have hc32 : Nat.ballotTriangle 3 2 = 2 := by
    rw [Nat.ballotTriangle_two (by decide)]; exact catalan_two
  have hc33 : Nat.ballotTriangle 3 3 = 1 := Nat.ballotTriangle_self (by decide)
  simp only [hc31, hc32, hc33]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Repaired Section 5 exact formula for `(arithCount 3 n : ℚ)` valid for all `1 ≤ n`. -/
theorem arithCount_three_formula_rat {n : ℕ} (hn : 1 ≤ n) :
    (arithCount 3 n : ℚ) =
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
  have hsum : (arithCount 3 n : ℚ) =
      ((∑ k ∈ Finset.Icc 1 n, Nat.ballotTriangle n k *
        (smoothArithCount 3 k + 2 * smoothArithCount 2 k + 2 * smoothArithCount 1 k) : ℕ) : ℚ) :=
    congrArg Nat.cast arithCount_three_eq_sum
  rw [hsum]
  exact p3_total_formula_of_smooth_counts smoothArithCount_one_one smoothArithCount_one_two
    (fun hk ↦ smoothArithCount_one_ge_three hk) smoothArithCount_two_one
    smoothArithCount_two_two smoothArithCount_two_three
    (fun hk ↦ smoothArithCount_two_ge_four hk) hn

/-- Real-valued companion to `arithCount_three_formula_rat` for all `1 ≤ n`. -/
theorem arithCount_three_formula_real {n : ℕ} (hn : 1 ≤ n) :
    (arithCount 3 n : ℝ) =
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
  have h := congrArg (Rat.cast : ℚ → ℝ) (arithCount_three_formula_rat hn)
  push_cast at h ⊢
  exact h

/-- Repaired Section 5 simplified Catalan-number formula (`lines 767–768`) over `ℚ` for `3 ≤ n`. -/
theorem arithCount_three_formula_ge_three_rat {n : ℕ} (hn : 3 ≤ n) :
    (arithCount 3 n : ℚ) =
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
  have hsum : (arithCount 3 n : ℚ) =
      ((∑ k ∈ Finset.Icc 1 n, Nat.ballotTriangle n k *
        (smoothArithCount 3 k + 2 * smoothArithCount 2 k + 2 * smoothArithCount 1 k) : ℕ) : ℚ) :=
    congrArg Nat.cast arithCount_three_eq_sum
  rw [hsum]
  exact p3_total_formula_ge_three_of_smooth_counts smoothArithCount_one_one
    smoothArithCount_one_two (fun hk ↦ smoothArithCount_one_ge_three hk)
    smoothArithCount_two_one smoothArithCount_two_two smoothArithCount_two_three
    (fun hk ↦ smoothArithCount_two_ge_four hk) hn

/-- Real-valued companion to `arithCount_three_formula_ge_three_rat` for all `3 ≤ n`. -/
theorem arithCount_three_formula_ge_three_real {n : ℕ} (hn : 3 ≤ n) :
    (arithCount 3 n : ℝ) =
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
  have h := congrArg (Rat.cast : ℚ → ℝ) (arithCount_three_formula_ge_three_rat hn)
  push_cast at h ⊢
  exact h

end TotalFormula

/-! ### Table 3 total evaluations for `1 ≤ n ≤ 20` -/

section Table3Values

private def s1Comp (k : ℕ) : ℕ := if 3 ≤ k then 4 else 3

private def s2Comp (k : ℕ) : ℕ :=
  if k = 1 then 3 else if k = 2 then 8 else if k = 3 then 17 else 9 * k - 11 + (k - 3) / 4

private def s3Comp (k : ℕ) : ℕ :=
  if k = 1 then 4 else if k = 2 then 17 else if k = 3 then 48 else if k = 4 then 95
  else (if k % 4 = 1 then 47 * k ^ 2 - 144 * k + 209
    else if k % 4 = 2 then 47 * k ^ 2 - 144 * k + 204
    else if k % 4 = 3 then 47 * k ^ 2 - 144 * k + 213
    else 47 * k ^ 2 - 144 * k + 208) / 4

private lemma smoothArithCount_one_eq_s1Comp {k : ℕ} (hk : 1 ≤ k) :
    smoothArithCount 1 k = s1Comp k := by
  rw [smoothArithCount_one hk, s1Comp]

private lemma smoothArithCount_two_eq_s2Comp {k : ℕ} (hk : 1 ≤ k) :
    smoothArithCount 2 k = s2Comp k := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | hk4
  · simp [smoothArithCount_two_one, s2Comp]
  · simp [smoothArithCount_two_two, s2Comp]
  · simp [smoothArithCount_two_three, s2Comp]
  · rw [smoothArithCount_two_ge_four hk4, s2Comp]
    simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]

private lemma smoothArithCount_three_eq_s3Comp {k : ℕ} (hk : 1 ≤ k) :
    smoothArithCount 3 k = s3Comp k := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with
    rfl | rfl | rfl | rfl | hk5
  · simp [smoothArithCount_three_one, s3Comp]
  · simp [smoothArithCount_three_two, s3Comp]
  · simp [smoothArithCount_three_three, s3Comp]
  · simp [smoothArithCount_three_four, s3Comp]
  · have h4 := four_mul_smoothArithCount_three hk5
    rw [s3Comp]
    simp only [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
      show k ≠ 4 by omega, ↓reduceIte]
    omega

private def suffixSums : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: xs =>
    let r := suffixSums xs
    (x + r.headD 0) :: r

private lemma suffixSums_length (l : List ℕ) : (suffixSums l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons _ _ => simpa [suffixSums] using ih

private lemma headD_eq_getElem_zero {d : ℕ} :
    ∀ (l : List ℕ) (hl : 0 < l.length), l.headD d = l[0]'hl
  | [], hl => by simp at hl
  | _ :: _, _ => rfl

private lemma suffixSums_getElem : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length),
    (suffixSums l)[i]'(by rw [suffixSums_length]; exact hi) = (l.drop i).sum
  | [], i, hi => by simp at hi
  | [x], 0, _ => by simp [suffixSums]
  | [x], i + 1, hi => by simp at hi
  | x :: y :: ys, 0, _ => by
    have h0 := suffixSums_getElem (y :: ys) 0 (by simp)
    have hr := headD_eq_getElem_zero (d := 0) (suffixSums (y :: ys))
      (by rw [suffixSums_length]; simp)
    simp only [suffixSums, List.getElem_cons_zero, List.drop_zero, List.sum_cons]
    rw [hr, h0]
    simp
  | x :: y :: ys, i + 1, hi => by
    have hi' : i < (y :: ys).length := by simpa using hi
    simpa [suffixSums] using suffixSums_getElem (y :: ys) i hi'

private def nextBallotRow (row : List ℕ) : List ℕ :=
  let s := suffixSums row
  s.headD 1 :: s

private def ballotRow : ℕ → List ℕ
  | 0 => []
  | n + 1 => nextBallotRow (ballotRow n)

private lemma ballotRow_length (n : ℕ) : (ballotRow n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [ballotRow, nextBallotRow, suffixSums_length, ih]

private lemma list_sum_eq_sum_range_getElem : ∀ (l : List ℕ) (f : ℕ → ℕ),
    (∀ i (hi : i < l.length), l[i] = f i) →
    l.sum = ∑ i ∈ Finset.range l.length, f i
  | [], _, _ => by simp
  | x :: xs, f, hf => by
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ',
      list_sum_eq_sum_range_getElem xs (fun i ↦ f (i + 1)) (fun i hi ↦ hf (i + 1) (by simp [hi])),
      ← hf 0 (by simp), add_comm]
    rfl

private lemma ballotRow_getElem (n k : ℕ) (hk : k < n) :
    (ballotRow n)[k]'(by rw [ballotRow_length]; exact hk) = Nat.ballotTriangle n (k + 1) := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ih =>
    rcases k with _ | k
    · rcases n with _ | m
      · simp [ballotRow, nextBallotRow, suffixSums, Nat.ballotTriangle_self]
      · have hhead := headD_eq_getElem_zero (d := 1) (suffixSums (ballotRow (m + 1)))
          (by rw [suffixSums_length, ballotRow_length]; omega)
        have hsum_eq : (ballotRow (m + 1)).sum =
            ∑ i ∈ Finset.Icc 1 (m + 1), Nat.ballotTriangle (m + 1) i := by
          rw [list_sum_eq_sum_range_getElem (ballotRow (m + 1))
            (fun i ↦ Nat.ballotTriangle (m + 1) (i + 1))
            (fun i hi ↦ ih i (by rwa [ballotRow_length] at hi)), ballotRow_length]
          have hrange : Finset.Icc 1 (m + 1) =
              (Finset.range (m + 1)).map ⟨(· + 1), add_left_injective 1⟩ := by
            ext t; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
              Function.Embedding.coeFn_mk]
            exact ⟨fun ⟨ht1, htm⟩ ↦ ⟨t - 1, by omega, by omega⟩,
              fun ⟨i, him, hti⟩ ↦ ⟨by omega, by omega⟩⟩
          rw [hrange, Finset.sum_map]
          rfl
        change (suffixSums (ballotRow (m + 1))).headD 1 = Nat.ballotTriangle (m + 1 + 1) 1
        rw [hhead, suffixSums_getElem (ballotRow (m + 1)) 0 (by rw [ballotRow_length]; omega),
          List.drop_zero, hsum_eq, Nat.sum_Icc_one_ballotTriangle (by omega),
          Nat.ballotTriangle_one (by omega), Nat.add_sub_cancel]
    · have hk' : k < n := Nat.lt_of_succ_lt_succ hk
      have hsuf := suffixSums_getElem (ballotRow n) k (by rw [ballotRow_length]; exact hk')
      have hdrop : ((ballotRow n).drop k).sum =
          ∑ j ∈ Finset.Icc (k + 1) n, Nat.ballotTriangle n j := by
        have hlen : ((ballotRow n).drop k).length = n - k := by
          rw [List.length_drop, ballotRow_length]
        rw [list_sum_eq_sum_range_getElem ((ballotRow n).drop k)
          (fun i ↦ Nat.ballotTriangle n (i + (k + 1)))
          (fun i hi ↦ by
            rw [hlen] at hi
            rw [List.getElem_drop, ih (k + i) (by omega)]
            congr 1; omega),
          hlen]
        have hbij : Finset.Icc (k + 1) n =
            (Finset.range (n - k)).map ⟨(· + (k + 1)), add_left_injective (k + 1)⟩ := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨ht1, htn⟩ ↦ ⟨t - (k + 1), by omega, by omega⟩,
            fun ⟨i, hin, hti⟩ ↦ ⟨by omega, by omega⟩⟩
        rw [hbij, Finset.sum_map]
        rfl
      simp only [ballotRow, nextBallotRow, List.getElem_cons_succ]
      rw [hsuf, hdrop, Nat.sum_Icc_ballotTriangle (by omega)]

private def p3TotalComp (n : ℕ) : ℕ :=
  ((ballotRow n).zipWith
    (fun b i ↦ b * (s3Comp (i + 1) + 2 * s2Comp (i + 1) + 2 * s1Comp (i + 1)))
    (List.range n)).sum

private lemma arithCount_three_eq_p3TotalComp {n : ℕ} :
    arithCount 3 n = p3TotalComp n := by
  rw [arithCount_three_eq_sum, p3TotalComp]
  have hzip : (ballotRow n).zipWith
      (fun b i ↦ b * (s3Comp (i + 1) + 2 * s2Comp (i + 1) + 2 * s1Comp (i + 1)))
      (List.range n) =
      (List.range n).map fun i ↦
        Nat.ballotTriangle n (i + 1) *
          (s3Comp (i + 1) + 2 * s2Comp (i + 1) + 2 * s1Comp (i + 1)) := by
    refine List.ext_getElem (by simp [ballotRow_length]) fun i hi _ ↦ ?_
    have hin : i < n := by simpa [ballotRow_length] using hi
    simp [ballotRow_getElem n i hin]
  rw [hzip, list_sum_eq_sum_range_getElem _
    (fun i ↦ Nat.ballotTriangle n (i + 1) *
      (s3Comp (i + 1) + 2 * s2Comp (i + 1) + 2 * s1Comp (i + 1)))
    (fun i hi ↦ by simp), List.length_map, List.length_range]
  have hrange : Finset.Icc 1 n = (Finset.range n).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hk1, hkn⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨i, hin, hik⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hrange, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [smoothArithCount_three_eq_s3Comp (by omega), smoothArithCount_two_eq_s2Comp (by omega),
    smoothArithCount_one_eq_s1Comp (by omega)]

/-- Table 3 (`line 702`) base value `arithCount 3 1 = 16`. -/
theorem arithCount_three_one : arithCount 3 1 = 16 := by
  rw [arithCount_three_eq_p3TotalComp]; decide

/-- Table 3 (`line 703`) base value `arithCount 3 2 = 55`. -/
theorem arithCount_three_two : arithCount 3 2 = 55 := by
  rw [arithCount_three_eq_p3TotalComp]; decide

/-- Table 3 (`line 704`) base value `arithCount 3 3 = 200`. -/
theorem arithCount_three_three : arithCount 3 3 = 200 := by
  rw [arithCount_three_eq_p3TotalComp]; decide

/-- Table 3 (`line 705`) base value `arithCount 3 4 = 698`. -/
theorem arithCount_three_four : arithCount 3 4 = 698 := by
  rw [arithCount_three_eq_p3TotalComp]; decide

/-- All 20 total values `arithCount 3 n` of Table 3 (`lines 695–725`), with
repaired entries for `5 ≤ n ≤ 20`. -/
theorem table_P3n_total_values :
    arithCount 3 1 = 16 ∧ arithCount 3 2 = 55 ∧
      arithCount 3 3 = 200 ∧ arithCount 3 4 = 698 ∧
      arithCount 3 5 = 2434 ∧ arithCount 3 6 = 8534 ∧
      arithCount 3 7 = 30147 ∧ arithCount 3 8 = 107309 ∧
      arithCount 3 9 = 384725 ∧ arithCount 3 10 = 1388476 ∧
      arithCount 3 11 = 5041290 ∧ arithCount 3 12 = 18404111 ∧
      arithCount 3 13 = 67520221 ∧ arithCount 3 14 = 248827374 ∧
      arithCount 3 15 = 920724661 ∧ arithCount 3 16 = 3419568717 ∧
      arithCount 3 17 = 12743353849 ∧ arithCount 3 18 = 47636947168 ∧
      arithCount 3 19 = 178584080096 ∧ arithCount 3 20 = 671248261512 := by
  refine ⟨arithCount_three_one, arithCount_three_two,
    arithCount_three_three, arithCount_three_four,
    by rw [arithCount_three_eq_p3TotalComp]; decide,
    by rw [arithCount_three_eq_p3TotalComp]; decide,
    by rw [arithCount_three_eq_p3TotalComp]; decide,
    by rw [arithCount_three_eq_p3TotalComp]; decide,
    by rw [arithCount_three_eq_p3TotalComp]; decide,
    by rw [arithCount_three_eq_p3TotalComp]; decide,
    by rw [arithCount_three_eq_p3TotalComp]; decide,
    by rw [arithCount_three_eq_p3TotalComp]; decide,
    by rw [arithCount_three_eq_p3TotalComp]; decide,
    by rw [arithCount_three_eq_p3TotalComp]; decide,
    by rw [arithCount_three_eq_p3TotalComp]; decide,
    by rw [arithCount_three_eq_p3TotalComp]; decide,
    by rw [arithCount_three_eq_p3TotalComp]; decide,
    by rw [arithCount_three_eq_p3TotalComp]; decide,
    by rw [arithCount_three_eq_p3TotalComp]; decide,
    by rw [arithCount_three_eq_p3TotalComp]; decide⟩

/-- Combined verification of both columns `(smoothArithCount 3 n, arithCount 3 n)` across all 20
rows (`1 ≤ n ≤ 20`) of Table 3. -/
theorem table_P3n_values :
    (smoothArithCount 3 1 = 4 ∧ arithCount 3 1 = 16) ∧
      (smoothArithCount 3 2 = 17 ∧ arithCount 3 2 = 55) ∧
      (smoothArithCount 3 3 = 48 ∧ arithCount 3 3 = 200) ∧
      (smoothArithCount 3 4 = 95 ∧ arithCount 3 4 = 698) ∧
      (smoothArithCount 3 5 = 166 ∧ arithCount 3 5 = 2434) ∧
      (smoothArithCount 3 6 = 258 ∧ arithCount 3 6 = 8534) ∧
      (smoothArithCount 3 7 = 377 ∧ arithCount 3 7 = 30147) ∧
      (smoothArithCount 3 8 = 516 ∧ arithCount 3 8 = 107309) ∧
      (smoothArithCount 3 9 = 680 ∧ arithCount 3 9 = 384725) ∧
      (smoothArithCount 3 10 = 866 ∧ arithCount 3 10 = 1388476) ∧
      (smoothArithCount 3 11 = 1079 ∧ arithCount 3 11 = 5041290) ∧
      (smoothArithCount 3 12 = 1312 ∧ arithCount 3 12 = 18404111) ∧
      (smoothArithCount 3 13 = 1570 ∧ arithCount 3 13 = 67520221) ∧
      (smoothArithCount 3 14 = 1850 ∧ arithCount 3 14 = 248827374) ∧
      (smoothArithCount 3 15 = 2157 ∧ arithCount 3 15 = 920724661) ∧
      (smoothArithCount 3 16 = 2484 ∧ arithCount 3 16 = 3419568717) ∧
      (smoothArithCount 3 17 = 2836 ∧ arithCount 3 17 = 12743353849) ∧
      (smoothArithCount 3 18 = 3210 ∧ arithCount 3 18 = 47636947168) ∧
      (smoothArithCount 3 19 = 3611 ∧ arithCount 3 19 = 178584080096) ∧
      (smoothArithCount 3 20 = 4032 ∧ arithCount 3 20 = 671248261512) := by
  have hs := table_P3n_smooth_values
  have ht := table_P3n_total_values
  rcases hs with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18,
    s19, s20⟩
  rcases ht with ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18,
    t19, t20⟩
  exact ⟨⟨s1, t1⟩, ⟨s2, t2⟩, ⟨s3, t3⟩, ⟨s4, t4⟩, ⟨s5, t5⟩, ⟨s6, t6⟩,
    ⟨s7, t7⟩, ⟨s8, t8⟩, ⟨s9, t9⟩, ⟨s10, t10⟩, ⟨s11, t11⟩, ⟨s12, t12⟩, ⟨s13, t13⟩, ⟨s14, t14⟩,
    ⟨s15, t15⟩, ⟨s16, t16⟩, ⟨s17, t17⟩, ⟨s18, t18⟩, ⟨s19, t19⟩, ⟨s20, t20⟩⟩

end Table3Values

/-! ### Theorem 1.5 (part 3) and Conjecture 1.4 (`m = 1, 2, 3`) asymptotics -/

section Asymptotics

/-- **Theorem 1.5 (part 3, repaired) and Section 5 asymptotic (`line 780`)**:
`arithCount 3 n / catalan n → 469367 / 3600` as `n → ∞`. -/
theorem tendsto_arithCount_three_div_catalan :
    Filter.Tendsto (fun n ↦ (arithCount 3 n : ℝ) / (catalan n : ℝ))
      Filter.atTop (nhds (469367 / 3600)) := by
  refine (tendsto_p3_total_div_catalan_of_smooth_counts smoothArithCount_one_one
    smoothArithCount_one_two (fun hk ↦ smoothArithCount_one_ge_three hk)
    smoothArithCount_two_one smoothArithCount_two_two smoothArithCount_two_three
    (fun hk ↦ smoothArithCount_two_ge_four hk)).congr' ?_
  filter_upwards with n
  rw [arithCount_three_eq_sum]

/-- Conjecture 1.4 (`SmoothArithGrowthConjecture`) verified unconditionally for `m = 1`:
`smoothArithCount 1 n / Nat.choose (1 + n - 1) n → 4` as `n → ∞`. -/
theorem tendsto_smoothArithCount_one_div_choose :
    Filter.Tendsto
      (fun n : ℕ ↦ (smoothArithCount 1 n : ℝ) / ((Nat.choose (1 + n - 1) n : ℕ) : ℝ))
      Filter.atTop (nhds 4) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  rw [smoothArithCount_one_ge_three hn, show 1 + n - 1 = n by omega, Nat.choose_self]
  norm_num

/-- Conjecture 1.4 (`SmoothArithGrowthConjecture`) verified unconditionally for `m = 2`:
`smoothArithCount 2 n / Nat.choose (2 + n - 1) n → 37 / 4` as `n → ∞`. -/
theorem tendsto_smoothArithCount_two_div_choose :
    Filter.Tendsto
      (fun n : ℕ ↦ (smoothArithCount 2 n : ℝ) / ((Nat.choose (2 + n - 1) n : ℕ) : ℝ))
      Filter.atTop (nhds (37 / 4)) := by
  have hden : Filter.Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlow : Filter.Tendsto (fun n : ℕ ↦ (37 / 4 : ℝ) - 87 / (4 * ((n : ℝ) + 1)))
      Filter.atTop (nhds (37 / 4)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  have hhigh : Filter.Tendsto (fun n : ℕ ↦ (37 / 4 : ℝ) - 84 / (4 * ((n : ℝ) + 1)))
      Filter.atTop (nhds (37 / 4)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hch : Nat.choose (2 + n - 1) n = n + 1 := by
      rw [show 2 + n - 1 = n + 1 by omega, Nat.choose_symm_add, Nat.choose_one_right]
    rw [hch]
    have hle1 : 11 ≤ 9 * n := by omega
    have hdiv_ge : n - 6 ≤ 4 * ((n - 3) / 4) := by omega
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : (smoothArithCount 2 n : ℝ) =
        9 * (n : ℝ) - 11 + (((n - 3) / 4 : ℕ) : ℝ) := by
      rw [smoothArithCount_two_ge_four hn, Nat.cast_add, Nat.cast_sub hle1]
      push_cast; ring
    have hdiv_ge_r : (n : ℝ) - 6 ≤ 4 * (((n - 3) / 4 : ℕ) : ℝ) := by
      have hle : ((n - 6 : ℕ) : ℝ) ≤ ((4 * ((n - 3) / 4) : ℕ) : ℝ) := by exact_mod_cast hdiv_ge
      push_cast at hle
      have hsub : (n : ℝ) - 6 ≤ ((n - 6 : ℕ) : ℝ) := by
        rcases le_or_gt 6 n with h6 | h6
        · rw [Nat.cast_sub h6]; push_cast; linarith
        · have : n - 6 = 0 := Nat.sub_eq_zero_of_le h6.le
          rw [this, Nat.cast_zero]
          have : (n : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.mp h6
          linarith
      linarith
    rw [hcast]
    push_cast
    rw [le_div_iff₀ hn1_pos]
    have hmul : (37 / 4 - 87 / (4 * ((n : ℝ) + 1))) * ((n : ℝ) + 1) =
        (37 * ((n : ℝ) + 1) - 87) / 4 := by
      field_simp
    rw [hmul]; linarith
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hch : Nat.choose (2 + n - 1) n = n + 1 := by
      rw [show 2 + n - 1 = n + 1 by omega, Nat.choose_symm_add, Nat.choose_one_right]
    rw [hch]
    have hle1 : 11 ≤ 9 * n := by omega
    have hdiv_le : 4 * ((n - 3) / 4) ≤ n - 3 := Nat.mul_div_le (n - 3) 4
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : (smoothArithCount 2 n : ℝ) =
        9 * (n : ℝ) - 11 + (((n - 3) / 4 : ℕ) : ℝ) := by
      rw [smoothArithCount_two_ge_four hn, Nat.cast_add, Nat.cast_sub hle1]
      push_cast; ring
    have hdiv_le_r : 4 * (((n - 3) / 4 : ℕ) : ℝ) ≤ (n : ℝ) - 3 := by
      have hle : ((4 * ((n - 3) / 4) : ℕ) : ℝ) ≤ ((n - 3 : ℕ) : ℝ) := by exact_mod_cast hdiv_le
      rw [Nat.cast_sub (by omega : 3 ≤ n)] at hle
      push_cast at hle; linarith
    rw [hcast]
    push_cast
    rw [div_le_iff₀ hn1_pos]
    have hmul : (37 / 4 - 84 / (4 * ((n : ℝ) + 1))) * ((n : ℝ) + 1) =
        (37 * ((n : ℝ) + 1) - 84) / 4 := by
      field_simp
    rw [hmul]; linarith

/-- Conjecture 1.4 (`SmoothArithGrowthConjecture`) verified unconditionally for `m = 3`:
`smoothArithCount 3 n / Nat.choose (3 + n - 1) n → 47 / 2` as `n → ∞`. -/
theorem tendsto_smoothArithCount_three_div_choose :
    Filter.Tendsto
      (fun n : ℕ ↦ (smoothArithCount 3 n : ℝ) / ((Nat.choose (3 + n - 1) n : ℕ) : ℝ))
      Filter.atTop (nhds (47 / 2)) := by
  have hden : Filter.Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlow : Filter.Tendsto (fun n : ℕ ↦ (47 / 2 : ℝ) - 285 / (2 * ((n : ℝ) + 1)))
      Filter.atTop (nhds (47 / 2)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  have hhigh : Filter.Tendsto (fun _ : ℕ ↦ (47 / 2 : ℝ)) Filter.atTop (nhds (47 / 2)) :=
    tendsto_const_nhds
  have hch_eq : ∀ n : ℕ, 2 * ((Nat.choose (3 + n - 1) n : ℕ) : ℝ) =
      ((n : ℝ) + 2) * ((n : ℝ) + 1) := by
    intro n
    have h1 : 3 + n - 1 = n + 2 := by omega
    rw [h1, Nat.choose_symm_add, Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega]
    have hmul : 2 * ((n + 2) * (n + 1) / 2) = (n + 2) * (n + 1) := by
      have heven : Even ((n + 2) * (n + 1)) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + 1) * (k + k + 1), by ring⟩
        · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
    have hcast := congrArg (Nat.cast : ℕ → ℝ) hmul
    push_cast at hcast; exact hcast
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 5] with n hn
    have h4 := real_smoothArithCount_three_eq hn
    have hc_ge : (204 : ℝ) ≤ (if n % 4 = 1 then 209 / 4 else if n % 4 = 2 then 51
        else if n % 4 = 3 then 213 / 4 else 52) * 4 := by
      split_ifs <;> norm_num
    have h4s : 47 * (n : ℝ) ^ 2 - 144 * (n : ℝ) + 204 ≤ 4 * (smoothArithCount 3 n : ℝ) := by
      linarith
    have h2ch := hch_eq n
    have hch_pos : (0 : ℝ) < ((Nat.choose (3 + n - 1) n : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((n : ℝ) + 2) * ((n : ℝ) + 1) := by positivity
      linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn_ge : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hpoly : 47 * (((n : ℝ) + 2) * ((n : ℝ) + 1)) - 285 * ((n : ℝ) + 2) ≤
        47 * (n : ℝ) ^ 2 - 144 * (n : ℝ) + 204 := by nlinarith
    have hmul : (47 / 2 - 285 / (2 * ((n : ℝ) + 1))) *
        ((Nat.choose (3 + n - 1) n : ℕ) : ℝ) =
        (47 * (((n : ℝ) + 2) * ((n : ℝ) + 1)) - 285 * ((n : ℝ) + 2)) / 4 := by
      have hch_val : ((Nat.choose (3 + n - 1) n : ℕ) : ℝ) =
          (((n : ℝ) + 2) * ((n : ℝ) + 1)) / 2 := by linarith
      have hcancel : (1 / (2 * ((n : ℝ) + 1))) * ((n : ℝ) + 1) = 1 / 2 := by
        rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hn1_pos.ne', mul_one, ← one_div]
      rw [hch_val]
      calc (47 / 2 - 285 / (2 * ((n : ℝ) + 1))) * (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2)
          = 47 * (((n : ℝ) + 2) * ((n : ℝ) + 1)) / 4 -
              (285 * ((n : ℝ) + 2) / 2) * ((1 / (2 * ((n : ℝ) + 1))) * ((n : ℝ) + 1)) := by ring
        _ = (47 * (((n : ℝ) + 2) * ((n : ℝ) + 1)) - 285 * ((n : ℝ) + 2)) / 4 := by
              rw [hcancel]; ring
    rw [le_div_iff₀ hch_pos, hmul]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 5] with n hn
    have h4 := real_smoothArithCount_three_eq hn
    have hc_le : (if n % 4 = 1 then 209 / 4 else if n % 4 = 2 then 51
        else if n % 4 = 3 then 213 / 4 else 52) * 4 ≤ (213 : ℝ) := by
      split_ifs <;> norm_num
    have h4s : 4 * (smoothArithCount 3 n : ℝ) ≤ 47 * (n : ℝ) ^ 2 - 144 * (n : ℝ) + 213 := by
      linarith
    have hch_pos : (0 : ℝ) < ((Nat.choose (3 + n - 1) n : ℕ) : ℝ) := by
      have := hch_eq n
      have hpos : (0 : ℝ) < ((n : ℝ) + 2) * ((n : ℝ) + 1) := by positivity
      linarith
    have hn_ge : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hpoly : 47 * (n : ℝ) ^ 2 - 144 * (n : ℝ) + 213 ≤
        47 * (((n : ℝ) + 2) * ((n : ℝ) + 1)) := by nlinarith
    rw [div_le_iff₀ hch_pos]
    have h2ch := hch_eq n
    nlinarith

/-- Verification of Conjecture 1.4 (`SmoothArithGrowthConjecture`, `wagner-glass-2-20-19.tex`,
lines 191–193) across all three computed arm lengths `m ∈ {1, 2, 3}`: for `1 ≤ m ≤ 3`,
`smoothArithCount m n / Nat.choose (m + n - 1) n` converges to a positive limit (`4`, `37 / 4`,
or `47 / 2`). -/
theorem smoothArithGrowthConjecture_le_three {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (smoothArithCount m n : ℝ) / ((Nat.choose (m + n - 1) n : ℕ) : ℝ))
        Filter.atTop (nhds c) := by
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl
  · exact ⟨4, by norm_num, tendsto_smoothArithCount_one_div_choose⟩
  · exact ⟨37 / 4, by norm_num, tendsto_smoothArithCount_two_div_choose⟩
  · exact ⟨47 / 2, by norm_num, tendsto_smoothArithCount_three_div_choose⟩

end Asymptotics

end Papers.arxiv_1903_01398

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitsuru Funakoshi, Yuto Nakashima, Shunsuke
   Inenaga, Hideo Bannai, Masayuki Takeda, "Computing longest palindromic substring after
   single-character or block-wise edits", arXiv:1901.10722, https://arxiv.org/abs/1901.10722.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_10722.Defs
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
import Mathlib.Data.List.Lex

/-!
# Combinatorial Helpers for Kärkkäinen–Sanders DC3 Suffix Array Construction

Provides pure lexicographic-comparison lemmas, the DC3 coordinate bijection (`dc3ToOrig`,
`dc3ToCompact`), triple-equivalence and boundary-uniqueness theorems, the recursive suffix-order
equivalence (`dc3_recursive_drop_lt_iff`), merge-comparison lemmas, and the $O(1)$ base case for
strings of length `≤ 3`.

## Main definitions

- `dc3N0`, `dc3N2`, `dc3N12`, `dc3ToOrig`, `dc3ToCompact`: coordinate maps for mod-1 / mod-2
  sample positions.
- `dc3TripleLt`, `dc3TripleEq`: 3-character prefix comparison using `0` as out-of-bounds sentinel.
- `dc3BaseT`: $O(1)$-time exact suffix array for arrays of length `≤ 3`.

## Main results

- `dc3_recursive_drop_lt_iff`: exact equivalence between suffix order on the reduced string `s12`
  and suffix order on `S` at sample positions.
- `dc3_merge_cmp_iff`: correctness of the $O(1)$ sample-vs-mod-0 comparison in the DC3 merge.
- `dc3BaseT_spec`: exact `IsSuffixArray` and $O(1)$ time bound for `S.size ≤ 3`.
-/

public section

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.SuffixArray

/-! ## Basic lexicographic suffix helpers on positive-alphabet arrays -/

/-- Out-of-bounds `0` sentinel reading at `i` in `S`. -/
@[expose] def dc3Char (S : Array ℕ) (i : ℕ) : ℕ := S.getD i 0

theorem dc3Char_eq_getElem {S : Array ℕ} {i : ℕ} (hi : i < S.size) :
    dc3Char S i = S[i] := by
  simp [dc3Char, Array.getD, hi]

theorem dc3Char_eq_zero {S : Array ℕ} {i : ℕ} (hi : S.size ≤ i) :
    dc3Char S i = 0 := by
  simp [dc3Char, Array.getD, show ¬ i < S.size by omega]

theorem dc3Char_pos {S : Array ℕ} (hpos : ∀ i < S.size, 1 ≤ S.getD i 0) {i : ℕ}
    (hi : i < S.size) : 1 ≤ dc3Char S i :=
  hpos i hi

theorem arrGetT_ret_eq_dc3Char (S : Array ℕ) (i : ℕ) : (arrGetT S i).ret = dc3Char S i := by
  simp only [arrGetT_ret, dc3Char]; rfl

theorem dc3Char_le_of_getD_le {S : Array ℕ} {i K : ℕ} (h : S.getD i 0 ≤ K) :
    dc3Char S i ≤ K := h

/-- One-step unfolding of `S.toList.drop i < S.toList.drop j` when all in-bounds entries are
`≥ 1`. -/
theorem drop_lt_drop_one_step {S : Array ℕ} (hpos : ∀ k < S.size, 1 ≤ S.getD k 0)
    (i j : ℕ) :
    S.toList.drop i < S.toList.drop j ↔
      dc3Char S i < dc3Char S j ∨
        (dc3Char S i = dc3Char S j ∧ i < S.size ∧ j < S.size ∧
          S.toList.drop (i + 1) < S.toList.drop (j + 1)) := by
  by_cases hi : i < S.size <;> by_cases hj : j < S.size
  · have hdi : S.toList.drop i = S[i] :: S.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp
    have hdj : S.toList.drop j = S[j] :: S.toList.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hj)]; simp
    rw [hdi, hdj, dc3Char_eq_getElem hi, dc3Char_eq_getElem hj]
    constructor
    · intro h
      have hcons : ∀ (a b : ℕ) (l1 l2 : List ℕ), a :: l1 < b :: l2 → a < b ∨ (a = b ∧ l1 < l2) := by
        intro a b l1 l2 hlt
        cases hlt with
        | rel h1 => exact Or.inl h1
        | cons h2 => exact Or.inr ⟨rfl, h2⟩
      rcases hcons _ _ _ _ h with h1 | ⟨h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h2, hi, hj, h3⟩
    · rintro (h1 | ⟨h2, _, _, h3⟩)
      · exact List.Lex.rel h1
      · rw [h2]; exact List.Lex.cons h3
  · have hdi : S.toList.drop i = S[i] :: S.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp
    have hdj : S.toList.drop j = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdi, hdj, dc3Char_eq_getElem hi, dc3Char_eq_zero (by omega)]
    have h1 : 1 ≤ S[i] := by simpa [Array.getD, hi] using hpos i hi
    constructor
    · intro h; cases h
    · intro h; rcases h with h | ⟨heq, _, _, _⟩ <;> omega
  · have hdi : S.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    have hdj : S.toList.drop j = S[j] :: S.toList.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hj)]; simp
    rw [hdi, hdj, dc3Char_eq_zero (by omega), dc3Char_eq_getElem hj]
    have h1 : 1 ≤ S[j] := by simpa [Array.getD, hj] using hpos j hj
    constructor
    · intro _; exact Or.inl (by omega)
    · intro _; exact List.Lex.nil
  · have hdi : S.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    have hdj : S.toList.drop j = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdi, hdj, dc3Char_eq_zero (by omega), dc3Char_eq_zero (by omega)]
    constructor
    · intro h; cases h
    · rintro (h | ⟨_, hi', _, _⟩)
      · omega
      · exact absurd hi' hi

/-- Two-step unfolding of `S.toList.drop i < S.toList.drop j`. -/
theorem drop_lt_drop_two_step {S : Array ℕ} (hpos : ∀ k < S.size, 1 ≤ S.getD k 0)
    (i j : ℕ) :
    S.toList.drop i < S.toList.drop j ↔
      dc3Char S i < dc3Char S j ∨
      (dc3Char S i = dc3Char S j ∧ dc3Char S (i + 1) < dc3Char S (j + 1)) ∨
      (dc3Char S i = dc3Char S j ∧ dc3Char S (i + 1) = dc3Char S (j + 1) ∧
        i + 1 < S.size ∧ j + 1 < S.size ∧
        S.toList.drop (i + 2) < S.toList.drop (j + 2)) := by
  rw [drop_lt_drop_one_step hpos i j]
  constructor
  · rintro (h0 | ⟨he0, hi, hj, h1⟩)
    · exact Or.inl h0
    · rw [drop_lt_drop_one_step hpos (i + 1) (j + 1)] at h1
      rcases h1 with h1a | ⟨he1, hi1, hj1, h2⟩
      · exact Or.inr (Or.inl ⟨he0, h1a⟩)
      · exact Or.inr (Or.inr ⟨he0, he1, hi1, hj1, h2⟩)
  · rintro (h0 | ⟨he0, h1a⟩ | ⟨he0, he1, hi1, hj1, h2⟩)
    · exact Or.inl h0
    · by_cases hi : i < S.size
      · by_cases hj : j < S.size
        · right; refine ⟨he0, hi, hj, ?_⟩
          rw [drop_lt_drop_one_step hpos (i + 1) (j + 1)]
          exact Or.inl h1a
        · have h1 := hpos i hi
          rw [dc3Char_eq_getElem hi, dc3Char_eq_zero (by omega)] at he0
          have : 1 ≤ S[i] := by simpa [Array.getD, hi] using h1
          omega
      · rw [dc3Char_eq_zero (by omega)] at he0
        have h1 : dc3Char S (i + 1) = 0 := dc3Char_eq_zero (by omega)
        have h2 : ¬ j < S.size := fun hj => by
          have := hpos j hj; rw [dc3Char_eq_getElem hj] at he0
          have : 1 ≤ S[j] := by simpa [Array.getD, hj] using this
          omega
        have h3 : dc3Char S (j + 1) = 0 := dc3Char_eq_zero (by omega)
        omega
    · right; refine ⟨he0, by omega, by omega, ?_⟩
      rw [drop_lt_drop_one_step hpos (i + 1) (j + 1)]
      exact Or.inr ⟨he1, hi1, hj1, h2⟩

/-! ## Triple comparison and 3-step unfolding -/

/-- Lexicographic strict comparison of the 3-character prefixes at `i` and `j`. -/
@[expose] def dc3TripleLt (S : Array ℕ) (i j : ℕ) : Prop :=
  dc3Char S i < dc3Char S j ∨
  (dc3Char S i = dc3Char S j ∧ dc3Char S (i + 1) < dc3Char S (j + 1)) ∨
  (dc3Char S i = dc3Char S j ∧ dc3Char S (i + 1) = dc3Char S (j + 1) ∧
    dc3Char S (i + 2) < dc3Char S (j + 2))

/-- Equality of the 3-character prefixes at `i` and `j`. -/
@[expose] def dc3TripleEq (S : Array ℕ) (i j : ℕ) : Prop :=
  dc3Char S i = dc3Char S j ∧ dc3Char S (i + 1) = dc3Char S (j + 1) ∧
    dc3Char S (i + 2) = dc3Char S (j + 2)

/-- Non-strict lexicographic comparison of 3-character prefixes. -/
@[expose] def dc3TripleLe (S : Array ℕ) (i j : ℕ) : Prop :=
  dc3TripleLt S i j ∨ dc3TripleEq S i j

theorem dc3TripleLt_irrefl (S : Array ℕ) (i : ℕ) : ¬ dc3TripleLt S i i := by
  unfold dc3TripleLt; omega

theorem dc3TripleLt_trans {S : Array ℕ} {i j k : ℕ}
    (h1 : dc3TripleLt S i j) (h2 : dc3TripleLt S j k) : dc3TripleLt S i k := by
  unfold dc3TripleLt at *; omega

theorem dc3TripleLt_trichotomy (S : Array ℕ) (i j : ℕ) :
    dc3TripleLt S i j ∨ dc3TripleEq S i j ∨ dc3TripleLt S j i := by
  unfold dc3TripleLt dc3TripleEq; omega

theorem dc3TripleEq_iff (S : Array ℕ) (a b : ℕ) :
    dc3TripleEq S a b ↔
      dc3Char S a = dc3Char S b ∧ dc3Char S (a + 1) = dc3Char S (b + 1) ∧
        dc3Char S (a + 2) = dc3Char S (b + 2) := Iff.rfl

theorem dc3TripleLe_iff_lex (S : Array ℕ) (a b : ℕ) :
    (dc3Char S a < dc3Char S b ∨
      (dc3Char S a = dc3Char S b ∧
        (dc3Char S (a + 1) < dc3Char S (b + 1) ∨
          (dc3Char S (a + 1) = dc3Char S (b + 1) ∧ dc3Char S (a + 2) ≤ dc3Char S (b + 2))))) ↔
      dc3TripleLe S a b := by
  unfold dc3TripleLe dc3TripleLt dc3TripleEq; omega

theorem dc3Triple_eq_trans {S : Array ℕ} {a b c : ℕ}
    (h1 : dc3TripleEq S a b) (h2 : dc3TripleEq S b c) : dc3TripleEq S a c := by
  unfold dc3TripleEq at *; omega

theorem dc3Triple_le_lt_trans {S : Array ℕ} {a b c : ℕ}
    (h1 : dc3TripleLe S a b) (h2 : dc3TripleLt S b c) : dc3TripleLt S a c := by
  unfold dc3TripleLe dc3TripleLt dc3TripleEq at *; omega

theorem dc3Triple_eq_of_le_of_eq {S : Array ℕ} {a b c : ℕ}
    (h1 : dc3TripleLe S a b) (h2 : dc3TripleLe S b c) (h3 : dc3TripleEq S a c) :
    dc3TripleEq S a b := by
  unfold dc3TripleLe dc3TripleLt dc3TripleEq at *; omega

theorem dc3Triple_lt_of_lt_of_eq {S : Array ℕ} {a b c : ℕ}
    (h1 : dc3TripleLt S a b) (h2 : dc3TripleEq S b c) : dc3TripleLt S a c := by
  unfold dc3TripleLt dc3TripleEq at *; omega

theorem dc3TripleEq_not_lt {S : Array ℕ} {a b : ℕ}
    (h : dc3TripleEq S a b) : ¬ dc3TripleLt S a b := by
  unfold dc3TripleEq dc3TripleLt at *; omega

theorem dc3TripleLt_not_eq {S : Array ℕ} {a b : ℕ}
    (h : dc3TripleLt S a b) : ¬ dc3TripleEq S a b := by
  unfold dc3TripleEq dc3TripleLt at *; omega

theorem dc3TripleLt_asymm {S : Array ℕ} {a b : ℕ}
    (h : dc3TripleLt S a b) : ¬ dc3TripleLt S b a := by
  unfold dc3TripleLt at *; omega

/-- Three-step unfolding of `S.toList.drop i < S.toList.drop j`. -/
theorem drop_lt_drop_three_step {S : Array ℕ} (hpos : ∀ k < S.size, 1 ≤ S.getD k 0)
    (i j : ℕ) :
    S.toList.drop i < S.toList.drop j ↔
      dc3TripleLt S i j ∨
      (dc3TripleEq S i j ∧ i + 2 < S.size ∧ j + 2 < S.size ∧
        S.toList.drop (i + 3) < S.toList.drop (j + 3)) := by
  rw [drop_lt_drop_two_step hpos i j]
  unfold dc3TripleLt dc3TripleEq
  constructor
  · rintro (h0 | ⟨he0, h1⟩ | ⟨he0, he1, hi1, hj1, h2⟩)
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr (Or.inl ⟨he0, h1⟩))
    · rw [drop_lt_drop_one_step hpos (i + 2) (j + 2)] at h2
      rcases h2 with h2a | ⟨he2, hi2, hj2, h3⟩
      · exact Or.inl (Or.inr (Or.inr ⟨he0, he1, h2a⟩))
      · exact Or.inr ⟨⟨he0, he1, he2⟩, hi2, hj2, h3⟩
  · rintro ((h0 | ⟨he0, h1⟩ | ⟨he0, he1, h2a⟩) | ⟨⟨he0, he1, he2⟩, hi2, hj2, h3⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨he0, h1⟩)
    · by_cases hi1 : i + 1 < S.size
      · by_cases hj1 : j + 1 < S.size
        · right; right; refine ⟨he0, he1, hi1, hj1, ?_⟩
          rw [drop_lt_drop_one_step hpos (i + 2) (j + 2)]
          exact Or.inl h2a
        · have h1 := hpos (i + 1) hi1
          rw [dc3Char_eq_getElem hi1, dc3Char_eq_zero (by omega)] at he1
          have : 1 ≤ S[i + 1] := by simpa [Array.getD, hi1] using h1
          omega
      · rw [dc3Char_eq_zero (by omega)] at he1
        have h1 : dc3Char S (i + 2) = 0 := dc3Char_eq_zero (by omega)
        have h2 : ¬ j + 1 < S.size := fun hj1 => by
          have := hpos (j + 1) hj1; rw [dc3Char_eq_getElem hj1] at he1
          have : 1 ≤ S[j + 1] := by simpa [Array.getD, hj1] using this
          omega
        have h3 : dc3Char S (j + 2) = 0 := dc3Char_eq_zero (by omega)
        omega
    · right; right; refine ⟨he0, he1, by omega, by omega, ?_⟩
      rw [drop_lt_drop_one_step hpos (i + 2) (j + 2)]
      exact Or.inr ⟨he2, hi2, hj2, h3⟩

/-- For `S.size ≤ 3`, full suffix comparison equals 3-character triple comparison. -/
theorem drop_lt_drop_iff_tripleLt_of_le_three {S : Array ℕ} (hsz : S.size ≤ 3)
    (hpos : ∀ k < S.size, 1 ≤ S.getD k 0) {i j : ℕ} :
    S.toList.drop i < S.toList.drop j ↔ dc3TripleLt S i j := by
  rw [drop_lt_drop_three_step hpos i j]
  constructor
  · rintro (h | ⟨_, hi2, hj2, h3⟩)
    · exact h
    · have h1 : S.toList.drop (i + 3) = [] := List.drop_eq_nil_of_le (by simp; omega)
      have h2 : S.toList.drop (j + 3) = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [h1, h2] at h3; cases h3
  · exact Or.inl

/-! ## DC3 sample coordinate maps and recursive order equivalence -/

/-- Number of mod-0 positions in `[0, N)` (equals number of mod-1 positions including dummy `N`
when `N % 3 = 1`). -/
@[expose] def dc3N0 (N : ℕ) : ℕ := (N + 2) / 3

/-- Number of mod-2 positions in `[0, N)`. -/
@[expose] def dc3N2 (N : ℕ) : ℕ := N / 3

/-- Total number of sample positions in DC3 (`dc3N0 N + dc3N2 N`). -/
@[expose] def dc3N12 (N : ℕ) : ℕ := dc3N0 N + dc3N2 N

/-- Map compact sample index `j < dc3N12 N` to text position `i ∈ [0, N]` (`i % 3 ≠ 0`). -/
@[expose] def dc3ToOrig (N j : ℕ) : ℕ :=
  if j < dc3N0 N then 3 * j + 1 else 3 * (j - dc3N0 N) + 2

/-- Map text position `i` (`i % 3 ≠ 0`) to its compact sample index in `[0, dc3N12 N)`. -/
@[expose] def dc3ToCompact (N i : ℕ) : ℕ :=
  if i % 3 = 1 then i / 3 else dc3N0 N + i / 3

theorem dc3N12_five_le_four {N : ℕ} (hN : 4 ≤ N) : 5 * dc3N12 N ≤ 4 * N := by
  unfold dc3N12 dc3N0 dc3N2; omega

theorem dc3N12_lt {N : ℕ} (hN : 4 ≤ N) : dc3N12 N < N := by
  unfold dc3N12 dc3N0 dc3N2; omega

theorem dc3ToOrig_le {N j : ℕ} (hj : j < dc3N12 N) : dc3ToOrig N j ≤ N := by
  unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *; split_ifs <;> omega

theorem dc3ToOrig_mod3_ne_zero {N j : ℕ} : dc3ToOrig N j % 3 ≠ 0 := by
  unfold dc3ToOrig; split_ifs <;> omega

theorem dc3ToCompact_toOrig {N j : ℕ} :
    dc3ToCompact N (dc3ToOrig N j) = j := by
  unfold dc3ToCompact dc3ToOrig dc3N0 at *
  split_ifs <;> omega

theorem dc3ToOrig_toCompact {N i : ℕ} (hi : i ≤ N) (hmod : i % 3 ≠ 0)
    (hdummy : i = N → N % 3 = 1) :
    dc3ToCompact N i < dc3N12 N ∧ dc3ToOrig N (dc3ToCompact N i) = i := by
  unfold dc3ToCompact dc3ToOrig dc3N12 dc3N0 dc3N2 at *
  split_ifs <;> omega

theorem dc3ToOrig_inj {N j1 j2 : ℕ}
    (heq : dc3ToOrig N j1 = dc3ToOrig N j2) : j1 = j2 := by
  have h := congrArg (dc3ToCompact N) heq
  rwa [dc3ToCompact_toOrig, dc3ToCompact_toOrig] at h

theorem dc3ToOrig_eq_len_imp {N j : ℕ} (hj : j < dc3N12 N) (h : dc3ToOrig N j = N) :
    N % 3 = 1 := by
  unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *; split_ifs at * <;> omega

theorem dc3N0_mul_three_le (N : ℕ) : 3 * dc3N0 N ≤ N + 2 := by
  unfold dc3N0; omega

theorem lt_dc3N0_iff_mul_three_lt {N t : ℕ} : t < dc3N0 N ↔ 3 * t < N := by
  unfold dc3N0; omega

/-- **Boundary uniqueness lemma**: the last mod-1 position `j = dc3N0 N - 1` has a triple that
matches no other sample position `j' < dc3N12 N`. -/
theorem dc3_boundary_unique {S : Array ℕ} (hN : 4 ≤ S.size)
    (hpos : ∀ k < S.size, 1 ≤ S.getD k 0) {j : ℕ} (hj : j < dc3N12 S.size)
    (hne : j ≠ dc3N0 S.size - 1) :
    ¬ dc3TripleEq S (dc3ToOrig S.size (dc3N0 S.size - 1)) (dc3ToOrig S.size j) := by
  intro ⟨h0, h1, h2⟩
  set N := S.size
  set b := dc3ToOrig N (dc3N0 N - 1)
  set i := dc3ToOrig N j
  have hi_ne_b : i ≠ b := fun heq => hne (dc3ToOrig_inj heq)
  have hi_le : i ≤ N := dc3ToOrig_le hj
  have hNmod : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by omega
  rcases hNmod with hm0 | hm1 | hm2
  · have hb : b = N - 2 := by dsimp only [b]; unfold dc3ToOrig dc3N0; split_ifs <;> omega
    have hi_lt : i < N := by
      dsimp only [i] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *; split_ifs at * <;> omega
    have hb2 : dc3Char S (b + 2) = 0 := dc3Char_eq_zero (by omega)
    have hb1 : 1 ≤ dc3Char S (b + 1) := dc3Char_pos hpos (by omega)
    by_cases hi1 : i = N - 1
    · have hi1z : dc3Char S (i + 1) = 0 := dc3Char_eq_zero (by omega)
      omega
    · have hi2p : 1 ≤ dc3Char S (i + 2) := dc3Char_pos hpos (by omega)
      omega
  · have hb : b = N := by dsimp only [b]; unfold dc3ToOrig dc3N0; split_ifs <;> omega
    have hi_lt : i < N := by
      dsimp only [i, b] at *
      unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *; split_ifs at * <;> omega
    have hb0 : dc3Char S b = 0 := dc3Char_eq_zero (by omega)
    have hi0 : 1 ≤ dc3Char S i := dc3Char_pos hpos hi_lt
    omega
  · have hb : b = N - 1 := by dsimp only [b]; unfold dc3ToOrig dc3N0; split_ifs <;> omega
    have hi_lt : i < N - 1 := by
      dsimp only [i, b] at *
      unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *; split_ifs at * <;> omega
    have hb1 : dc3Char S (b + 1) = 0 := dc3Char_eq_zero (by omega)
    have hi1 : 1 ≤ dc3Char S (i + 1) := dc3Char_pos hpos (by omega)
    omega

/-- **DC3 Recursive Suffix-Order Equivalence**: if `s12` (of length `dc3N12 S.size`, all entries
`≥ 1`) is order-isomorphic to 3-character triples at `dc3ToOrig S.size j`, then lexicographic
suffix order on `s12` agrees identically with lexicographic suffix order on `S` at sample
positions. -/
theorem dc3_recursive_drop_lt_iff {S s12 : Array ℕ} (hN : 4 ≤ S.size)
    (hpos : ∀ k < S.size, 1 ≤ S.getD k 0)
    (hs12_sz : s12.size = dc3N12 S.size)
    (hs12_pos : ∀ j < s12.size, 1 ≤ s12.getD j 0)
    (hiso : ∀ j1 < dc3N12 S.size, ∀ j2 < dc3N12 S.size,
      (s12.getD j1 0 < s12.getD j2 0 ↔ dc3TripleLt S (dc3ToOrig S.size j1) (dc3ToOrig S.size j2)) ∧
      (s12.getD j1 0 = s12.getD j2 0 ↔ dc3TripleEq S (dc3ToOrig S.size j1) (dc3ToOrig S.size j2))) :
    ∀ j1 < dc3N12 S.size, ∀ j2 < dc3N12 S.size,
      s12.toList.drop j1 < s12.toList.drop j2 ↔
        S.toList.drop (dc3ToOrig S.size j1) < S.toList.drop (dc3ToOrig S.size j2) := by
  set N := S.size
  set M := dc3N12 N
  have haux : ∀ d j1 j2, j1 < M → j2 < M → M - j1 + (M - j2) ≤ d →
      (s12.toList.drop j1 < s12.toList.drop j2 ↔
        S.toList.drop (dc3ToOrig N j1) < S.toList.drop (dc3ToOrig N j2)) := by
    intro d
    induction d with
    | zero => intro j1 j2 h1 h2 hle; omega
    | succ d ih =>
      intro j1 j2 h1 h2 hle
      rw [drop_lt_drop_one_step hs12_pos j1 j2, drop_lt_drop_three_step hpos]
      have hc1 : dc3Char s12 j1 = s12.getD j1 0 := rfl
      have hc2 : dc3Char s12 j2 = s12.getD j2 0 := rfl
      rw [hc1, hc2, (hiso j1 h1 j2 h2).1, (hiso j1 h1 j2 h2).2]
      by_cases hlt : dc3TripleLt S (dc3ToOrig N j1) (dc3ToOrig N j2)
      · simp [hlt]
      · by_cases heq : dc3TripleEq S (dc3ToOrig N j1) (dc3ToOrig N j2)
        · simp only [hlt, heq, false_or, true_and, hs12_sz, h1, h2]
          by_cases hjeq : j1 = j2
          · subst hjeq
            exact ⟨fun h => absurd h (lt_irrefl _), fun ⟨_, _, h⟩ => absurd h (lt_irrefl _)⟩
          · have h1_ne_b : j1 ≠ dc3N0 N - 1 := fun hb => by
              subst hb; exact dc3_boundary_unique hN hpos h2 (Ne.symm hjeq) heq
            have h2_ne_b : j2 ≠ dc3N0 N - 1 := fun hb => by
              subst hb; exact dc3_boundary_unique hN hpos h1 hjeq
                ⟨heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩
            have h1_succ_orig : j1 + 1 < M → dc3ToOrig N (j1 + 1) = dc3ToOrig N j1 + 3 := by
              intro h; dsimp only [M] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *
              split_ifs <;> omega
            have h2_succ_orig : j2 + 1 < M → dc3ToOrig N (j2 + 1) = dc3ToOrig N j2 + 3 := by
              intro h; dsimp only [M] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *
              split_ifs <;> omega
            have hnot_lt_nil : ∀ (l : List ℕ), ¬ l < [] := fun l h => by cases h
            by_cases h1end : j1 + 1 = M
            · have h2lt : j2 + 1 < M := by omega
              have hs1_nil : s12.toList.drop (j1 + 1) = [] :=
                List.drop_eq_nil_of_le (by simp [hs12_sz]; omega)
              have hs2_ne : s12.toList.drop (j2 + 1) ≠ [] := by
                intro hnil; have := congrArg List.length hnil; simp [hs12_sz] at this; omega
              have hlhs : s12.toList.drop (j1 + 1) < s12.toList.drop (j2 + 1) := by
                rw [hs1_nil]
                cases hlst : s12.toList.drop (j2 + 1) with
                | nil => exact absurd hlst hs2_ne
                | cons _ _ => exact List.Lex.nil
              have hNmod : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by omega
              rcases hNmod with hm0 | hm1 | hm2
              · exfalso
                have h1e : dc3ToOrig N j1 = N - 1 := by
                  dsimp only [M] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *; split_ifs <;> omega
                have h2lt' : dc3ToOrig N j2 + 1 < N := by
                  dsimp only [M] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *; split_ifs <;> omega
                have hz : dc3Char S (dc3ToOrig N j1 + 1) = 0 := dc3Char_eq_zero (by omega)
                have hp : 1 ≤ dc3Char S (dc3ToOrig N j2 + 1) := dc3Char_pos hpos h2lt'
                have := heq.2.1; omega
              · exfalso
                have h1e : dc3ToOrig N j1 = N - 2 := by
                  dsimp only [M] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *; split_ifs <;> omega
                have h2lt' : dc3ToOrig N j2 + 2 < N := by
                  dsimp only [M] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *; split_ifs <;> omega
                have hz : dc3Char S (dc3ToOrig N j1 + 2) = 0 := dc3Char_eq_zero (by omega)
                have hp : 1 ≤ dc3Char S (dc3ToOrig N j2 + 2) := dc3Char_pos hpos h2lt'
                have := heq.2.2; omega
              · have h1e : dc3ToOrig N j1 = N - 3 := by
                  dsimp only [M] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *; split_ifs <;> omega
                have h2lt' : dc3ToOrig N j2 + 3 < N := by
                  dsimp only [M] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *; split_ifs <;> omega
                have hS1_nil : S.toList.drop (dc3ToOrig N j1 + 3) = [] :=
                  List.drop_eq_nil_of_le (by simp; omega)
                have hS2_ne : S.toList.drop (dc3ToOrig N j2 + 3) ≠ [] := by
                  intro hnil; have := congrArg List.length hnil; simp at this; omega
                have hrhs : S.toList.drop (dc3ToOrig N j1 + 3) <
                    S.toList.drop (dc3ToOrig N j2 + 3) := by
                  rw [hS1_nil]
                  cases hlst : S.toList.drop (dc3ToOrig N j2 + 3) with
                  | nil => exact absurd hlst hS2_ne
                  | cons _ _ => exact List.Lex.nil
                exact ⟨fun _ => ⟨by omega, by omega, hrhs⟩, fun _ => hlhs⟩
            · by_cases h2end : j2 + 1 = M
              · have h1lt : j1 + 1 < M := by omega
                have hs2_nil : s12.toList.drop (j2 + 1) = [] :=
                  List.drop_eq_nil_of_le (by simp [hs12_sz]; omega)
                have hnot_lhs : ¬ s12.toList.drop (j1 + 1) < s12.toList.drop (j2 + 1) := by
                  rw [hs2_nil]; exact hnot_lt_nil _
                have hNmod : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by omega
                rcases hNmod with hm0 | hm1 | hm2
                · exfalso
                  have h2e : dc3ToOrig N j2 = N - 1 := by
                    dsimp only [M] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *
                    split_ifs <;> omega
                  have h1lt' : dc3ToOrig N j1 + 1 < N := by
                    dsimp only [M] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *
                    split_ifs <;> omega
                  have hz : dc3Char S (dc3ToOrig N j2 + 1) = 0 := dc3Char_eq_zero (by omega)
                  have hp : 1 ≤ dc3Char S (dc3ToOrig N j1 + 1) := dc3Char_pos hpos h1lt'
                  have := heq.2.1; omega
                · exfalso
                  have h2e : dc3ToOrig N j2 = N - 2 := by
                    dsimp only [M] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *
                    split_ifs <;> omega
                  have h1lt' : dc3ToOrig N j1 + 2 < N := by
                    dsimp only [M] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *
                    split_ifs <;> omega
                  have hz : dc3Char S (dc3ToOrig N j2 + 2) = 0 := dc3Char_eq_zero (by omega)
                  have hp : 1 ≤ dc3Char S (dc3ToOrig N j1 + 2) := dc3Char_pos hpos h1lt'
                  have := heq.2.2; omega
                · have h2e : dc3ToOrig N j2 = N - 3 := by
                    dsimp only [M] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *
                    split_ifs <;> omega
                  have hS2_nil : S.toList.drop (dc3ToOrig N j2 + 3) = [] :=
                    List.drop_eq_nil_of_le (by simp; omega)
                  have hnot_rhs : ¬ S.toList.drop (dc3ToOrig N j1 + 3) <
                      S.toList.drop (dc3ToOrig N j2 + 3) := by
                    rw [hS2_nil]; exact hnot_lt_nil _
                  exact ⟨fun h => absurd h hnot_lhs, fun ⟨_, _, h⟩ => absurd h hnot_rhs⟩
              · have h1lt : j1 + 1 < M := by omega
                have h2lt : j2 + 1 < M := by omega
                have h1_lt3 : dc3ToOrig N j1 + 2 < N := by
                  dsimp only [M] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *
                  split_ifs <;> omega
                have h2_lt3 : dc3ToOrig N j2 + 2 < N := by
                  dsimp only [M] at *; unfold dc3ToOrig dc3N12 dc3N0 dc3N2 at *
                  split_ifs <;> omega
                rw [ih (j1 + 1) (j2 + 1) h1lt h2lt (by omega),
                  h1_succ_orig h1lt, h2_succ_orig h2lt]
                exact ⟨fun h => ⟨h1_lt3, h2_lt3, h⟩, fun ⟨_, _, h⟩ => h⟩
        · simp [hlt, heq]
  intro j1 h1 j2 h2
  exact haux (M - j1 + (M - j2)) j1 j2 h1 h2 le_rfl

/-! ## DC3 merge comparison correctness -/

/-- Exact $O(1)$ comparison of a sample position `i` (`i < S.size`, `i % 3 ≠ 0`) against a mod-0
position `j` (`j < S.size`, `j % 3 = 0`) using the 1-based sample rank array `rank12`. -/
@[expose] def dc3MergeLt (S rank12 : Array ℕ) (i j : ℕ) : Bool :=
  if i % 3 = 1 then
    let ci := S.getD i 0
    let cj := S.getD j 0
    decide (ci < cj ∨ (ci = cj ∧ rank12.getD (i + 1) 0 < rank12.getD (j + 1) 0))
  else
    let ci := S.getD i 0
    let cj := S.getD j 0
    let ci1 := S.getD (i + 1) 0
    let cj1 := S.getD (j + 1) 0
    decide (ci < cj ∨ (ci = cj ∧ ci1 < cj1) ∨
      (ci = cj ∧ ci1 = cj1 ∧ rank12.getD (i + 2) 0 < rank12.getD (j + 2) 0))

/-- Time-charged $O(1)$ comparison implementing `dc3MergeLt` in at most `6` ticks. -/
def dc3MergeLtT (S rank12 : Array ℕ) (i j : ℕ) : TimeM ℕ Bool :=
  if i % 3 = 1 then do
    let ci ← arrGetT S i
    let cj ← arrGetT S j
    let ri ← arrGetT rank12 (i + 1)
    let rj ← arrGetT rank12 (j + 1)
    pure (decide (ci < cj ∨ (ci = cj ∧ ri < rj)))
  else do
    let ci ← arrGetT S i
    let cj ← arrGetT S j
    let ci1 ← arrGetT S (i + 1)
    let cj1 ← arrGetT S (j + 1)
    let ri ← arrGetT rank12 (i + 2)
    let rj ← arrGetT rank12 (j + 2)
    pure (decide (ci < cj ∨ (ci = cj ∧ ci1 < cj1) ∨ (ci = cj ∧ ci1 = cj1 ∧ ri < rj)))

theorem dc3MergeLtT_spec (S rank12 : Array ℕ) (i j : ℕ) :
    (dc3MergeLtT S rank12 i j).ret = dc3MergeLt S rank12 i j ∧
    (dc3MergeLtT S rank12 i j).time ≤ 6 := by
  unfold dc3MergeLtT dc3MergeLt
  by_cases hm : i % 3 = 1
  · simp [hm, arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
  · simp [hm, arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]

theorem dc3MergeLt_iff {S rank12 : Array ℕ} (hpos : ∀ k < S.size, 1 ≤ S.getD k 0)
    (hrk : ∀ p q, p ≤ S.size → q ≤ S.size → p % 3 ≠ 0 → q % 3 ≠ 0 →
      (p = S.size → S.size % 3 = 1) → (q = S.size → S.size % 3 = 1) →
      (rank12.getD p 0 < rank12.getD q 0 ↔ S.toList.drop p < S.toList.drop q))
    (hrk_oob : ∀ p, S.size ≤ p → (p = S.size → S.size % 3 ≠ 1) → rank12.getD p 0 = 0)
    (hrk_pos : ∀ p < S.size, p % 3 ≠ 0 → 1 ≤ rank12.getD p 0)
    {i j : ℕ} (hi : i < S.size) (hj : j < S.size) (himod : i % 3 ≠ 0) (hjmod : j % 3 = 0) :
    dc3MergeLt S rank12 i j = true ↔ S.toList.drop i < S.toList.drop j := by
  have hrk_gen : ∀ p q, p ≤ S.size → q ≤ S.size → p % 3 ≠ 0 → q % 3 ≠ 0 → p ≠ q →
      (rank12.getD p 0 < rank12.getD q 0 ↔ S.toList.drop p < S.toList.drop q) := by
    intro p q hp hq hpm hqm hpq
    by_cases hpN : p < S.size <;> by_cases hqN : q < S.size
    · exact hrk p q hp hq hpm hqm (fun h => by omega) (fun h => by omega)
    · have hqe : q = S.size := by omega
      subst hqe
      by_cases hm1 : S.size % 3 = 1
      · exact hrk p S.size hp le_rfl hpm hqm (fun h => by omega) (fun _ => hm1)
      · rw [hrk_oob S.size le_rfl (fun _ => hm1)]
        have hp1 := hrk_pos p hpN hpm
        have hq_nil : S.toList.drop S.size = [] := List.drop_eq_nil_of_le (by simp)
        have hnot_lt_nil : ∀ (l : List ℕ), ¬ l < [] := fun l h => by cases h
        rw [hq_nil]
        exact ⟨fun h => by omega, fun h => absurd h (hnot_lt_nil _)⟩
    · have hpe : p = S.size := by omega
      subst hpe
      by_cases hm1 : S.size % 3 = 1
      · exact hrk S.size q le_rfl hq hpm hqm (fun _ => hm1) (fun h => by omega)
      · rw [hrk_oob S.size le_rfl (fun _ => hm1)]
        have hq1 := hrk_pos q hqN hqm
        have hp_nil : S.toList.drop S.size = [] := List.drop_eq_nil_of_le (by simp)
        have hq_ne : S.toList.drop q ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        rw [hp_nil]
        exact ⟨fun _ => by cases h : S.toList.drop q with
          | nil => exact absurd h hq_ne
          | cons _ _ => exact List.Lex.nil, fun _ => by omega⟩
    · omega
  unfold dc3MergeLt
  by_cases hi1 : i % 3 = 1
  · simp only [hi1, ↓reduceIte, decide_eq_true_eq]
    rw [drop_lt_drop_one_step hpos i j]
    have hci : S.getD i 0 = dc3Char S i := rfl
    have hcj : S.getD j 0 = dc3Char S j := rfl
    rw [hci, hcj]
    have hne : i + 1 ≠ j + 1 := by omega
    have hmod1 : (i + 1) % 3 ≠ 0 := by omega
    have hmod2 : (j + 1) % 3 ≠ 0 := by omega
    rw [hrk_gen (i + 1) (j + 1) (by omega) (by omega) hmod1 hmod2 hne]
    simp [hi, hj]
  · simp only [hi1, ↓reduceIte, decide_eq_true_eq]
    rw [drop_lt_drop_two_step hpos i j]
    have hci : S.getD i 0 = dc3Char S i := rfl
    have hcj : S.getD j 0 = dc3Char S j := rfl
    have hci1 : S.getD (i + 1) 0 = dc3Char S (i + 1) := rfl
    have hcj1 : S.getD (j + 1) 0 = dc3Char S (j + 1) := rfl
    rw [hci, hcj, hci1, hcj1]
    have hne : i + 2 ≠ j + 2 := by omega
    have hmod1 : (i + 2) % 3 ≠ 0 := by omega
    have hmod2 : (j + 2) % 3 ≠ 0 := by omega
    by_cases hlt0 : dc3Char S i < dc3Char S j
    · simp [hlt0]
    · by_cases heq0 : dc3Char S i = dc3Char S j
      · by_cases hlt1 : dc3Char S (i + 1) < dc3Char S (j + 1)
        · simp [heq0, hlt1]
        · by_cases heq1 : dc3Char S (i + 1) = dc3Char S (j + 1)
          · simp only [heq0, heq1, lt_irrefl, false_or, true_and]
            have hi1_lt : i + 1 < S.size := by
              by_contra hge
              have hz : dc3Char S (i + 1) = 0 := dc3Char_eq_zero (by omega)
              have hj1_lt : j + 1 < S.size := by omega
              have hp : 1 ≤ dc3Char S (j + 1) := dc3Char_pos hpos hj1_lt
              omega
            have hj1_lt : j + 1 < S.size := by
              by_contra hge
              have hz : dc3Char S (j + 1) = 0 := dc3Char_eq_zero (by omega)
              have hp : 1 ≤ dc3Char S (i + 1) := dc3Char_pos hpos hi1_lt
              omega
            simp only [hi1_lt, hj1_lt, true_and]
            exact hrk_gen (i + 2) (j + 2) (by omega) (by omega) hmod1 hmod2 hne
          · simp [heq0, hlt1, heq1]
      · simp [hlt0, heq0]

/-! ## $O(1)$ Base Case for `S.size ≤ 3` -/

/-- Pure 3-element comparator on `[a0, a1, a2]` for `S.size = 3`. -/
private def sort3Base (a0 a1 a2 : ℕ) : Array ℕ :=
  let t0 := (a0, a1, a2)
  let t1 := (a1, a2, 0)
  let t2 := (a2, 0, 0)
  let lt : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Bool := fun x y =>
    decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.1 < y.2.1) ∨
      (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 < y.2.2))
  let tup : ℕ → ℕ × ℕ × ℕ := fun i => if i = 0 then t0 else if i = 1 then t1 else t2
  let (x, y) := if lt (tup 0) (tup 1) then (0, 1) else (1, 0)
  let (y, z) := if lt (tup y) (tup 2) then (y, 2) else (2, y)
  let (x, y) := if lt (tup x) (tup y) then (x, y) else (y, x)
  #[x, y, z]

/-- $O(1)$-time exact suffix array construction for arrays `S` of length `≤ 3`. -/
def dc3BaseT (S : Array ℕ) : TimeM ℕ (Array ℕ) := do
  match S.size with
  | 0 => pure #[]
  | 1 => pure #[0]
  | 2 =>
    let a0 ← arrGetT S 0
    let a1 ← arrGetT S 1
    pure (if a0 < a1 then #[0, 1] else #[1, 0])
  | _ =>
    let a0 ← arrGetT S 0
    let a1 ← arrGetT S 1
    let a2 ← arrGetT S 2
    pure (sort3Base a0 a1 a2)

theorem dc3BaseT_spec {S : Array ℕ} (hsz : S.size ≤ 3)
    (hpos : ∀ k < S.size, 1 ≤ S.getD k 0) :
    let sa := (dc3BaseT S).ret
    IsSuffixArray S.toList sa.toList ∧ (dc3BaseT S).time ≤ 3 := by
  have hS_len : S.toList.length = S.size := Array.length_toList
  match hN : S.size with
  | 0 =>
    unfold dc3BaseT; rw [hN]
    simp only [TimeM.ret_pure, TimeM.time_pure]
    exact ⟨⟨by simp [hS_len, hN], by simp⟩, Nat.zero_le _⟩
  | 1 =>
    unfold dc3BaseT; rw [hN]
    simp only [TimeM.ret_pure, TimeM.time_pure]
    exact ⟨⟨by simp [hS_len, hN], by simp⟩, Nat.zero_le _⟩
  | 2 =>
    unfold dc3BaseT; rw [hN]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
      arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
    refine ⟨?_, by omega⟩
    have h0_pos : 1 ≤ dc3Char S 0 := dc3Char_pos hpos (by omega)
    have h1_pos : 1 ≤ dc3Char S 1 := dc3Char_pos hpos (by omega)
    have h2_z : dc3Char S 2 = 0 := dc3Char_eq_zero (by omega)
    have h3_z : dc3Char S 3 = 0 := dc3Char_eq_zero (by omega)
    have hlt01 : S.toList.drop 0 < S.toList.drop 1 ↔ S.getD 0 0 < S.getD 1 0 := by
      rw [drop_lt_drop_iff_tripleLt_of_le_three hsz hpos]
      unfold dc3TripleLt
      change (dc3Char S 0 < dc3Char S 1 ∨
        (dc3Char S 0 = dc3Char S 1 ∧ dc3Char S 1 < dc3Char S 2) ∨
        (dc3Char S 0 = dc3Char S 1 ∧ dc3Char S 1 = dc3Char S 2 ∧ dc3Char S 2 < dc3Char S 3)) ↔
        dc3Char S 0 < dc3Char S 1
      omega
    have hlt10 : S.toList.drop 1 < S.toList.drop 0 ↔ S.getD 1 0 ≤ S.getD 0 0 := by
      rw [drop_lt_drop_iff_tripleLt_of_le_three hsz hpos]
      unfold dc3TripleLt
      change (dc3Char S 1 < dc3Char S 0 ∨
        (dc3Char S 1 = dc3Char S 0 ∧ dc3Char S 2 < dc3Char S 1) ∨
        (dc3Char S 1 = dc3Char S 0 ∧ dc3Char S 2 = dc3Char S 1 ∧ dc3Char S 3 < dc3Char S 2)) ↔
        dc3Char S 1 ≤ dc3Char S 0
      omega
    by_cases hlt : S.getD 0 0 < S.getD 1 0
    · simp only [hlt, ↓reduceIte]
      refine ⟨by simp [hS_len, hN, List.range_succ], ?_⟩
      change List.Pairwise (fun i j => S.toList.drop i < S.toList.drop j) [0, 1]
      exact List.pairwise_cons.mpr ⟨fun j hj => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj
        exact hlt01.mpr hlt, List.pairwise_singleton _ _⟩
    · simp only [hlt, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [hS_len, hN]; exact List.Perm.swap 0 1 []
      · change List.Pairwise (fun i j => S.toList.drop i < S.toList.drop j) [1, 0]
        exact List.pairwise_cons.mpr ⟨fun j hj => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj
          exact hlt10.mpr (by omega), List.pairwise_singleton _ _⟩
  | 3 =>
    unfold dc3BaseT; rw [hN]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
      arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
    refine ⟨?_, by omega⟩
    have h0_pos : 1 ≤ dc3Char S 0 := dc3Char_pos hpos (by omega)
    have h1_pos : 1 ≤ dc3Char S 1 := dc3Char_pos hpos (by omega)
    have h2_pos : 1 ≤ dc3Char S 2 := dc3Char_pos hpos (by omega)
    have h3_z : dc3Char S 3 = 0 := dc3Char_eq_zero (by omega)
    have h4_z : dc3Char S 4 = 0 := dc3Char_eq_zero (by omega)
    let tup : ℕ → ℕ × ℕ × ℕ := fun i =>
      if i = 0 then (S.getD 0 0, S.getD 1 0, S.getD 2 0)
      else if i = 1 then (S.getD 1 0, S.getD 2 0, 0)
      else (S.getD 2 0, 0, 0)
    let lt : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Bool := fun x y =>
      decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.1 < y.2.1) ∨
        (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 < y.2.2))
    have hlt_iff : ∀ i j, i < 3 → j < 3 →
        (lt (tup i) (tup j) = true ↔ S.toList.drop i < S.toList.drop j) := by
      intro i j hi hj
      rw [drop_lt_drop_iff_tripleLt_of_le_three hsz hpos]
      unfold dc3TripleLt
      have ht : ∀ k < 3, tup k = (dc3Char S k, dc3Char S (k + 1), dc3Char S (k + 2)) := by
        intro k hk
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl | rfl
        · rfl
        · exact Prod.ext rfl (Prod.ext rfl h3_z.symm)
        · exact Prod.ext rfl (Prod.ext h3_z.symm h4_z.symm)
      rw [ht i hi, ht j hj]
      simp [lt]
    have htot : ∀ i j, i < 3 → j < 3 → i ≠ j →
        lt (tup i) (tup j) = true ∨ lt (tup j) (tup i) = true := by
      intro i j hi hj hne
      rw [hlt_iff i j hi hj, hlt_iff j i hj hi]
      rcases lt_trichotomy (S.toList.drop i) (S.toList.drop j) with h | heq | h
      · exact Or.inl h
      · exfalso
        have := congrArg List.length heq
        simp [hS_len, hN] at this; omega
      · exact Or.inr h
    have htrans : ∀ i j k, i < 3 → j < 3 → k < 3 →
        lt (tup i) (tup j) = true → lt (tup j) (tup k) = true → lt (tup i) (tup k) = true := by
      intro i j k hi hj hk h1 h2
      rw [hlt_iff i k hi hk]
      exact lt_trans ((hlt_iff i j hi hj).mp h1) ((hlt_iff j k hj hk).mp h2)
    have hnot : ∀ i j, i < 3 → j < 3 → i ≠ j →
        lt (tup i) (tup j) = false → lt (tup j) (tup i) = true := by
      intro i j hi hj hne hf
      rcases htot i j hi hj hne with h | h
      · rw [h] at hf; contradiction
      · exact h
    have hpw3 : ∀ a b c, a < 3 → b < 3 → c < 3 →
        lt (tup a) (tup b) = true → lt (tup a) (tup c) = true → lt (tup b) (tup c) = true →
        List.Pairwise (fun i j => S.toList.drop i < S.toList.drop j) [a, b, c] := by
      intro a b c ha hb hc hab hac hbc
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_,
        List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_singleton _ _⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx
        · rw [hx]; exact (hlt_iff a b ha hb).mp hab
        · rw [hx]; exact (hlt_iff a c ha hc).mp hac
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rw [hx]; exact (hlt_iff b c hb hc).mp hbc
    unfold sort3Base
    change IsSuffixArray S.toList
      (let (x, y) := if lt (tup 0) (tup 1) then (0, 1) else (1, 0)
       let (y, z) := if lt (tup y) (tup 2) then (y, 2) else (2, y)
       let (x, y) := if lt (tup x) (tup y) then (x, y) else (y, x)
       #[x, y, z]).toList
    have hr3 : List.range S.toList.length = [0, 1, 2] := by rw [hS_len, hN]; rfl
    cases h01 : lt (tup 0) (tup 1)
    · have h10 := hnot 0 1 (by omega) (by omega) (by omega) h01
      cases h02 : lt (tup 0) (tup 2)
      · have h20 := hnot 0 2 (by omega) (by omega) (by omega) h02
        cases h12 : lt (tup 1) (tup 2)
        · have h21 := hnot 1 2 (by omega) (by omega) (by omega) h12
          simp only [h02, h12, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, hpw3 2 1 0 (by omega) (by omega) (by omega) h21 h20 h10⟩
          rw [hr3]
          exact ((List.Perm.swap 1 2 [0]).trans (List.Perm.cons 1 (List.Perm.swap 0 2 []))).trans
            (List.Perm.swap 0 1 [2])
        · simp only [h02, h12, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, hpw3 1 2 0 (by omega) (by omega) (by omega) h12 h10 h20⟩
          rw [hr3]
          exact (List.Perm.cons 1 (List.Perm.swap 0 2 [])).trans (List.Perm.swap 0 1 [2])
      · have h12 := htrans 1 0 2 (by omega) (by omega) (by omega) h10 h02
        simp only [h02, h10, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, hpw3 1 0 2 (by omega) (by omega) (by omega) h10 h12 h02⟩
        rw [hr3]
        exact List.Perm.swap 0 1 [2]
    · cases h12 : lt (tup 1) (tup 2)
      · have h21 := hnot 1 2 (by omega) (by omega) (by omega) h12
        cases h02 : lt (tup 0) (tup 2)
        · have h20 := hnot 0 2 (by omega) (by omega) (by omega) h02
          simp only [h12, h02, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, hpw3 2 0 1 (by omega) (by omega) (by omega) h20 h21 h01⟩
          rw [hr3]
          exact (List.Perm.swap 0 2 [1]).trans (List.Perm.cons 0 (List.Perm.swap 1 2 []))
        · simp only [h12, h02, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, hpw3 0 2 1 (by omega) (by omega) (by omega) h02 h01 h21⟩
          rw [hr3]
          exact List.Perm.cons 0 (List.Perm.swap 1 2 [])
      · have h02 := htrans 0 1 2 (by omega) (by omega) (by omega) h01 h12
        simp only [h01, h12, ↓reduceIte]
        refine ⟨?_, hpw3 0 1 2 (by omega) (by omega) (by omega) h01 h02 h12⟩
        rw [hr3]
  | n + 4 => omega

end Papers.arxiv_1901_10722

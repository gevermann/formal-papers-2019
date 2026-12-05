module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagannath Bhanja, Ram Krishna Pandey,
   "Inverse problems for certain subsequence sums in integers", arXiv:1909.00194 (v1),
   https://arxiv.org/abs/1909.00194, DOI: https://doi.org/10.1016/j.disc.2020.112148. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_1909_00194.OrderedSubsetSums

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct and Inverse Problems for Cardinality-Restricted Subset Sums in `ℤ`

This module formalizes Section 2 (direct and inverse problems for threshold-restricted subset sums
in `ℤ`) of Jagannath Bhanja and Ram Krishna Pandey, *Inverse problems for certain subsequence sums
in integers* (`arXiv:1909.00194v1`): complementary zero-erasure
(`Finset.subsetSumCompl_erase_zero`), sharp lower bounds and interval tightness for positive and
`0`-containing nonnegative `k`-element sets, dilation characterizations for `4 ≤ k` (positive) and
`5 ≤ k` (nonnegative), the threshold-`k - 2` complementary sumset decomposition and period-`2`
difference relation, `α = 0` corollaries, boundary/small-cardinality extremal families, and an
algebraic progression witness at `k = 5, d = 3, α = 2`.

All declarations are isolated inside `namespace Papers.arxiv_1909_00194.Finset`.

## Main declarations

* `Papers.arxiv_1909_00194.Finset.subsetSumCompl_erase_zero`: zero-erasure identity for `1 ≤ α`.
* `Papers.arxiv_1909_00194.Finset.le_card_subsetSumGe_int_of_pos`,
  `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_int_ge_of_pos`,
  `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_add_le_pred_int`,
  `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_Icc_one_int`,
  `Papers.arxiv_1909_00194.Finset.exists_pos_finset_int_card_subsetSumGe_eq`: positive direct
  bound, step, and tightness.
* `Papers.arxiv_1909_00194.Finset.le_card_subsetSumGe_int_of_nonneg`,
  `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_Icc_zero_int`,
  `Papers.arxiv_1909_00194.Finset.exists_nonneg_finset_int_card_subsetSumGe_eq`: nonnegative
  `0 ∈ A` direct bound and tightness.
* `Papers.arxiv_1909_00194.Finset.le_card_subsetSum_int_of_pos`,
  `Papers.arxiv_1909_00194.Finset.le_card_subsetSum_int_of_nonneg`: unrestricted subset-sum
  direct corollaries (`α = 0`).
* `Papers.arxiv_1909_00194.Finset.subsetSumCompl_sub_two_eq_union`,
  `Papers.arxiv_1909_00194.Finset.orderEmbOfFin_sub_eq_of_card_subsetSumGe_sub_two_eq`,
  `Papers.arxiv_1909_00194.Finset.eq_image_mul_Icc_one_of_card_subsetSumGe_eq`,
  `Papers.arxiv_1909_00194.Finset.exists_pos_mul_Icc_one_of_card_subsetSumGe_eq`: positive inverse
  theorem and threshold `k - 2` structure.
* `Papers.arxiv_1909_00194.Finset.eq_image_mul_Icc_zero_of_card_subsetSumGe_eq`,
  `Papers.arxiv_1909_00194.Finset.exists_pos_mul_Icc_zero_of_card_subsetSumGe_eq`,
  `Papers.arxiv_1909_00194.Finset.exists_pos_mul_Icc_one_of_card_subsetSum_eq`,
  `Papers.arxiv_1909_00194.Finset.exists_pos_mul_Icc_zero_of_card_subsetSum_eq`: nonnegative and
  `α = 0` inverse theorems.
* `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_int_eq_at_top_and_pred`,
  `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_int_of_card_eq_two`,
  `Papers.arxiv_1909_00194.Finset.extremal_sum_triple_int_of_pos`,
  `Papers.arxiv_1909_00194.Finset.extremal_zero_pair_triple_int`,
  `Papers.arxiv_1909_00194.Finset.extremal_zero_sum_quadruple_int`,
  `Papers.arxiv_1909_00194.Finset.subsetSumGe_int_progression_witness`:
  boundary/small-cardinality extremal families and joint progression witness.

## Source correspondence

From `main.tex` (`arXiv:1909.00194v1`):

* Section 1 (`lines 105–151`, Definition 1.1): `Finset.subsetSumGe`, `Finset.subsetSumCompl`,
  `Finset.subsetSumLe`, `Finset.subsetSumGe_zero`, `Finset.subsetSumCompl_zero`,
  `Finset.subsetSumGe_eq_singleton_sum_sub`, `Finset.card_subsetSumGe_eq_card_subsetSumCompl`,
  `Finset.card_subsetSumGe_eq_card_subsetSumLe`, `Finset.subsetSumGe_anti`,
  `Finset.subsetSumCompl_anti` (in `Papers.arxiv_1909_00194.RestrictedSumsets`)
* Theorem 2.1, Eqs. `(2.1)`–`(2.2)`: `card_subsetSumGe_add_le_pred_int`,
  `card_subsetSumGe_int_ge_of_pos`, `le_card_subsetSumGe_int_of_pos`,
  `card_subsetSumGe_Icc_one_int`, `exists_pos_finset_int_card_subsetSumGe_eq`
* Corollary 2.1, Eqs. `(2.3)`–`(2.5)`: `Finset.subsetSumCompl_zero_erase_zero`,
  `subsetSumCompl_erase_zero`, `le_card_subsetSumGe_int_of_nonneg`,
  `card_subsetSumGe_Icc_zero_int`, `exists_nonneg_finset_int_card_subsetSumGe_eq`
* Corollary 2.2, Eqs. `(2.6)`–`(2.7)`: `le_card_subsetSum_int_of_pos`,
  `card_subsetSum_Icc_one_int`, `exists_pos_finset_int_card_subsetSum_eq`,
  `le_card_subsetSum_int_of_nonneg`, `card_subsetSum_Icc_zero_int`,
  `exists_nonneg_finset_int_card_subsetSum_eq`
* Remark 2.2: `card_subsetSumGe_int_eq_at_top_and_pred`,
  `exists_pos_non_progression_subsetSumGe_top_and_pred`,
  `card_subsetSumGe_int_of_card_eq_two`, `card_subsetSumGe_pair_one_three_int`,
  `Finset.card_subsetSumGe_zero_triple_eq_seven_iff`,
  `Finset.card_subsetSumGe_one_triple_eq_six_iff`, `extremal_sum_triple_int_of_pos`
* Theorem 2.3, Eqs. `(2.8)`–`(2.10)`: `subsetSumCompl_sub_two_eq_union`,
  `orderEmbOfFin_sub_eq_of_card_subsetSumGe_sub_two_eq`,
  `eq_image_mul_Icc_one_of_card_subsetSumGe_nat_eq`,
  `exists_pos_mul_Icc_one_of_card_subsetSumGe_nat_eq`,
  `eq_image_mul_Icc_one_of_card_subsetSumGe_eq`,
  `exists_pos_mul_Icc_one_of_card_subsetSumGe_eq`
* Remark 2.4: `card_subsetSumGe_int_nonneg_eq_at_top_and_pred`,
  `exists_nonneg_non_progression_subsetSumGe_top_and_pred`,
  `extremal_zero_pair_triple_int`, `extremal_zero_sum_quadruple_int`
* Corollary 2.3, Eq. `(2.11)`: `eq_image_mul_Icc_zero_of_card_subsetSumGe_eq`,
  `exists_pos_mul_Icc_zero_of_card_subsetSumGe_eq`
* Corollary 2.4: `exists_pos_mul_Icc_one_of_card_subsetSum_eq`,
  `exists_pos_mul_Icc_zero_of_card_subsetSum_eq`,
  `subsetSumGe_int_progression_witness`
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_1909_00194

namespace Finset

open _root_.Finset

section IntervalBridges

private lemma image_mul_Icc_one_eq_image_nsmul (d : ℤ) (k : ℕ) :
    (Finset.Icc (1 : ℤ) k).image (d * ·) = (Finset.Icc 1 k).image (· • d) := by
  ext x; simp only [mem_image, mem_Icc, nsmul_eq_mul]
  exact ⟨fun ⟨z, ⟨hz1, hzk⟩, hx⟩ ↦ ⟨z.toNat, ⟨by omega, by omega⟩,
      by rw [Int.toNat_of_nonneg (by omega), mul_comm, hx]⟩,
    fun ⟨n, ⟨hn1, hnk⟩, hx⟩ ↦ ⟨(n : ℤ), ⟨by omega, by omega⟩, (mul_comm d (n : ℤ)).trans hx⟩⟩

private lemma Icc_one_int_eq_image_nsmul (k : ℕ) :
    Finset.Icc (1 : ℤ) k = (Finset.Icc 1 k).image (· • (1 : ℤ)) := by
  simpa using image_mul_Icc_one_eq_image_nsmul 1 k

private lemma image_mul_Icc_zero_eq_image_nsmul {k : ℕ} (hk : 1 ≤ k) (d : ℤ) :
    (Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).image (d * ·) = (Finset.Icc 0 (k - 1)).image (· • d) := by
  ext x; simp only [mem_image, mem_Icc, nsmul_eq_mul]
  exact ⟨fun ⟨z, ⟨hz0, hzk⟩, hx⟩ ↦ ⟨z.toNat, ⟨Nat.zero_le _, by omega⟩,
      by rw [Int.toNat_of_nonneg hz0, mul_comm, hx]⟩,
    fun ⟨n, ⟨_, hnk⟩, hx⟩ ↦
      ⟨(n : ℤ), ⟨Nat.cast_nonneg n, by omega⟩, (mul_comm d (n : ℤ)).trans hx⟩⟩

private lemma Icc_zero_int_eq_image_nsmul {k : ℕ} (hk : 1 ≤ k) :
    Finset.Icc (0 : ℤ) ((k : ℤ) - 1) = (Finset.Icc 0 (k - 1)).image (· • (1 : ℤ)) := by
  simpa using image_mul_Icc_zero_eq_image_nsmul hk 1

private lemma erase_zero_image_mul_Icc_zero {d : ℤ} (hd : 0 < d) (m : ℤ) :
    ((Finset.Icc (0 : ℤ) m).image (d * ·)).erase 0 = (Finset.Icc (1 : ℤ) m).image (d * ·) := by
  ext z; simp only [mem_erase, mem_image, mem_Icc]
  refine ⟨?_, fun ⟨y, ⟨hy1, hym⟩, hy⟩ ↦ ⟨hy ▸ (mul_pos hd (by omega)).ne', y, ⟨by omega, hym⟩, hy⟩⟩
  rintro ⟨hz0, y, ⟨hy0, hym⟩, rfl⟩
  rcases hy0.eq_or_lt with rfl | hlt
  · exact absurd (mul_zero d) hz0
  · exact ⟨y, ⟨by omega, hym⟩, rfl⟩

private lemma natCast_triangular_int (m : ℕ) :
    ((m * (m + 1) / 2 : ℕ) : ℤ) = ((m : ℤ) * ((m : ℤ) + 1)) / 2 := by
  have hdvd : 2 ∣ m * (m + 1) := by
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · exact ⟨q * (2 * q + 1), by ring⟩
    · exact ⟨(2 * q + 1) * (q + 1), by ring⟩
  obtain ⟨q, hq⟩ := hdvd
  have hqZ : (m : ℤ) * ((m : ℤ) + 1) = 2 * (q : ℤ) := by exact_mod_cast hq
  rw [hq, hqZ]; omega

private lemma natCast_triangular_diff_int {k α : ℕ} (hα : α ≤ k) :
    ((k * (k + 1) / 2 - α * (α + 1) / 2 + 1 : ℕ) : ℤ) =
      ((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((α : ℤ) * ((α : ℤ) + 1)) / 2 + 1 := by
  have hmono : α * (α + 1) / 2 ≤ k * (k + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hα (Nat.add_le_add_right hα 1))
  rw [Nat.cast_add, Nat.cast_sub hmono, natCast_triangular_int, natCast_triangular_int,
    Nat.cast_one]

private lemma pred_triangular_diff {k : ℕ} (hk : 1 ≤ k) :
    k * (k + 1) / 2 - (k - 1) * (k - 1 + 1) / 2 + 1 = k + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hstep : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
  rw [Nat.add_sub_cancel, hstep, Nat.add_mul_div_left _ _ (by positivity)]; omega

end IntervalBridges

/-! ### Complementary zero-erasure and Section 2.1 direct problem -/

section DirectProblem

/-- If `0 ∈ A` and `1 ≤ α`, erasing `0` shifts `Finset.subsetSumCompl` down by `1`. -/
theorem subsetSumCompl_erase_zero {M : Type*} [DecidableEq M] [AddCommMonoid M]
    {A : Finset M} {α : ℕ} (h0 : (0 : M) ∈ A) (hα : 1 ≤ α) :
    subsetSumCompl α A = subsetSumCompl (α - 1) (A.erase 0) := by
  conv_lhs => rw [← Nat.sub_add_cancel hα]
  exact subsetSumCompl_succ_erase_zero h0 (α - 1)

/-- Single-element removal step for positive integer sets: `#(subsetSumGe α A) + α ≤`
`#(subsetSumGe (α - 1) A)` whenever `∀ a ∈ A, 0 < a` and `1 ≤ α ≤ #A`. -/
theorem card_subsetSumGe_add_le_pred_int {A : Finset ℤ} {α : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hα₀ : 1 ≤ α) (hα : α ≤ #A) :
    #(subsetSumGe α A) + α ≤ #(subsetSumGe (α - 1) A) :=
  card_subsetSumGe_add_le_card_subsetSumGe_pred hpos hα₀ hα

/-- Direct lower bound (`ℕ`-form) for threshold-restricted subset sums of `k` positive integers
(`1 ≤ k`, `α ≤ k`). -/
theorem card_subsetSumGe_int_ge_of_pos {k α : ℕ} {A : Finset ℤ}
    (hk : 1 ≤ k) (hα : α ≤ k) (hcard : #A = k) (hpos : ∀ a ∈ A, 0 < a) :
    k * (k + 1) / 2 - α * (α + 1) / 2 + 1 ≤ #(subsetSumGe α A) := by
  rcases hα.eq_or_lt with rfl | hlt
  · rw [← hcard, card_subsetSumGe_card]; omega
  · rcases (Nat.le_sub_one_of_lt hlt).eq_or_lt with rfl | hlt2
    · have hsub1 : #(subsetSumGe (k - 1) A) = k + 1 := by
        simpa [hcard] using card_subsetSumGe_card_sub_one (card_pos.mp (hcard.symm ▸ hk)) hpos
      rw [hsub1, pred_triangular_diff hk]
    · simpa [hcard] using card_subsetSumGe_ge_of_pos hpos (by omega : α ≤ #A)

/-- Direct lower bound (`ℤ`-form) for threshold-restricted subset sums of `k` positive integers
(`1 ≤ k`, `α ≤ k`). -/
theorem le_card_subsetSumGe_int_of_pos {k α : ℕ} {A : Finset ℤ}
    (hk : 1 ≤ k) (hα : α ≤ k) (hcard : #A = k) (hpos : ∀ a ∈ A, 0 < a) :
    ((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((α : ℤ) * ((α : ℤ) + 1)) / 2 + 1 ≤
      (#(subsetSumGe α A) : ℤ) := by
  rw [← natCast_triangular_diff_int hα]
  exact Nat.cast_le.mpr (card_subsetSumGe_int_ge_of_pos hk hα hcard hpos)

/-- Exact restricted subset-sum cardinality of `Finset.Icc (1 : ℤ) k` (`1 ≤ k`, `α ≤ k`). -/
theorem card_subsetSumGe_Icc_one_int {k α : ℕ} (hk : 1 ≤ k) (hα : α ≤ k) :
    (#(subsetSumGe α (Finset.Icc (1 : ℤ) k)) : ℤ) =
      ((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((α : ℤ) * ((α : ℤ) + 1)) / 2 + 1 := by
  have hcard : #(Finset.Icc (1 : ℤ) k) = k := by
    rw [Icc_one_int_eq_image_nsmul]; exact card_image_nsmul_Icc_one zero_lt_one k
  have hpos : ∀ a ∈ Finset.Icc (1 : ℤ) k, 0 < a := fun a ha ↦ by
    rw [Icc_one_int_eq_image_nsmul] at ha; exact pos_of_mem_image_nsmul_Icc_one zero_lt_one ha
  refine le_antisymm ?_ (le_card_subsetSumGe_int_of_pos hk hα hcard hpos)
  rw [Icc_one_int_eq_image_nsmul]
  exact (natCast_card_subsetSumGe_image_nsmul_Icc_one zero_lt_one hα).le

/-- Best-possible witness for threshold-restricted subset sums of `k` positive integers (`1 ≤ k`,
`α ≤ k`). -/
theorem exists_pos_finset_int_card_subsetSumGe_eq {k α : ℕ} (hk : 1 ≤ k) (hα : α ≤ k) :
    ∃ A : Finset ℤ, #A = k ∧ (∀ a ∈ A, 0 < a) ∧
      (#(subsetSumGe α A) : ℤ) =
        ((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((α : ℤ) * ((α : ℤ) + 1)) / 2 + 1 := by
  refine ⟨Finset.Icc (1 : ℤ) k, ?_, fun a ha ↦ ?_, card_subsetSumGe_Icc_one_int hk hα⟩
  · rw [Icc_one_int_eq_image_nsmul]; exact card_image_nsmul_Icc_one zero_lt_one k
  · rw [mem_Icc] at ha; omega

/-- Direct lower bound for threshold-restricted subset sums of `k` nonnegative integers containing
`0` (`2 ≤ k`, `α ≤ k`). -/
theorem le_card_subsetSumGe_int_of_nonneg {k α : ℕ} {A : Finset ℤ}
    (hk : 2 ≤ k) (hα : α ≤ k) (hcard : #A = k)
    (hnonneg : ∀ a ∈ A, 0 ≤ a) (hzero : (0 : ℤ) ∈ A) :
    (((k : ℤ) - 1) * (k : ℤ)) / 2 - (((α : ℤ) - 1) * (α : ℤ)) / 2 + 1 ≤
      (#(subsetSumGe α A) : ℤ) := by
  have hcard' : #(A.erase 0) = k - 1 := by rw [card_erase_of_mem hzero, hcard]
  have hk' : 1 ≤ k - 1 := by omega
  have hpos' : ∀ a ∈ A.erase 0, 0 < a := fun a ha ↦
    lt_of_le_of_ne (hnonneg a (mem_of_mem_erase ha)) (ne_of_mem_erase ha).symm
  have hk_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rcases α.eq_zero_or_pos with rfl | hα_pos
  · have heq : #(subsetSumGe 0 A) = #(subsetSumGe 0 (A.erase 0)) := by
      rw [card_subsetSumGe_eq_card_subsetSumCompl, subsetSumCompl_zero_erase_zero,
        ← card_subsetSumGe_eq_card_subsetSumCompl]
    rw [heq]; simpa [hk_cast, sub_add_cancel] using
      le_card_subsetSumGe_int_of_pos hk' (Nat.zero_le _) hcard' hpos'
  · have heq : #(subsetSumGe α A) = #(subsetSumGe (α - 1) (A.erase 0)) := by
      rw [card_subsetSumGe_eq_card_subsetSumCompl, subsetSumCompl_erase_zero hzero hα_pos,
        ← card_subsetSumGe_eq_card_subsetSumCompl]
    have hα_cast : ((α - 1 : ℕ) : ℤ) = (α : ℤ) - 1 := by omega
    rw [heq]; simpa [hk_cast, hα_cast, sub_add_cancel] using
      le_card_subsetSumGe_int_of_pos hk' (by omega : α - 1 ≤ k - 1) hcard' hpos'

/-- Exact threshold-restricted subset-sum cardinality of `Finset.Icc (0 : ℤ) ((k : ℤ) - 1)`
(`2 ≤ k`, `α ≤ k`). -/
theorem card_subsetSumGe_Icc_zero_int {k α : ℕ} (hk : 2 ≤ k) (hα : α ≤ k) :
    (#(subsetSumGe α (Finset.Icc (0 : ℤ) ((k : ℤ) - 1))) : ℤ) =
      (((k : ℤ) - 1) * (k : ℤ)) / 2 - (((α : ℤ) - 1) * (α : ℤ)) / 2 + 1 := by
  rw [Icc_zero_int_eq_image_nsmul (Nat.one_le_of_lt hk)]
  exact natCast_card_subsetSumGe_image_nsmul_Icc_zero zero_lt_one (Nat.one_le_of_lt hk) hα

/-- Best-possible witness for threshold-restricted subset sums of `k` nonnegative integers with
`0 ∈ A` (`2 ≤ k`, `α ≤ k`). -/
theorem exists_nonneg_finset_int_card_subsetSumGe_eq {k α : ℕ} (hk : 2 ≤ k) (hα : α ≤ k) :
    ∃ A : Finset ℤ, #A = k ∧ (∀ a ∈ A, 0 ≤ a) ∧ (0 : ℤ) ∈ A ∧
      (#(subsetSumGe α A) : ℤ) =
        (((k : ℤ) - 1) * (k : ℤ)) / 2 - (((α : ℤ) - 1) * (α : ℤ)) / 2 + 1 := by
  have hk1 : 1 ≤ k := Nat.one_le_of_lt hk
  refine ⟨Finset.Icc (0 : ℤ) ((k : ℤ) - 1), ?_, fun _ ha ↦ (mem_Icc.mp ha).1,
    mem_Icc.mpr ⟨le_rfl, by omega⟩, card_subsetSumGe_Icc_zero_int hk hα⟩
  rw [Icc_zero_int_eq_image_nsmul hk1]; exact card_image_nsmul_Icc_zero zero_lt_one hk1

/-- Unrestricted subset-sum lower bound for `k` positive integers (`1 ≤ k`). -/
theorem le_card_subsetSum_int_of_pos {k : ℕ} {A : Finset ℤ}
    (hk : 1 ≤ k) (hcard : #A = k) (hpos : ∀ a ∈ A, 0 < a) :
    ((k : ℤ) * ((k : ℤ) + 1)) / 2 + 1 ≤ (#A.subsetSum : ℤ) := by
  rw [← subsetSumGe_zero]; simpa using le_card_subsetSumGe_int_of_pos hk (Nat.zero_le k) hcard hpos

/-- Exact unrestricted subset-sum cardinality of `Finset.Icc (1 : ℤ) k` (`1 ≤ k`). -/
theorem card_subsetSum_Icc_one_int {k : ℕ} (hk : 1 ≤ k) :
    (#(Finset.Icc (1 : ℤ) k).subsetSum : ℤ) = ((k : ℤ) * ((k : ℤ) + 1)) / 2 + 1 := by
  rw [← subsetSumGe_zero]; simpa using card_subsetSumGe_Icc_one_int hk (Nat.zero_le k)

/-- Best-possible witness for unrestricted subset sums of `k` positive integers (`1 ≤ k`). -/
theorem exists_pos_finset_int_card_subsetSum_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ A : Finset ℤ, #A = k ∧ (∀ a ∈ A, 0 < a) ∧
      (#A.subsetSum : ℤ) = ((k : ℤ) * ((k : ℤ) + 1)) / 2 + 1 := by
  obtain ⟨A, hcard, hpos, heq⟩ := exists_pos_finset_int_card_subsetSumGe_eq hk (Nat.zero_le k)
  exact ⟨A, hcard, hpos, by rw [← subsetSumGe_zero]; simpa using heq⟩

/-- Unrestricted subset-sum lower bound for `k` nonnegative integers with `0 ∈ A` (`2 ≤ k`). -/
theorem le_card_subsetSum_int_of_nonneg {k : ℕ} {A : Finset ℤ}
    (hk : 2 ≤ k) (hcard : #A = k) (hnonneg : ∀ a ∈ A, 0 ≤ a) (hzero : (0 : ℤ) ∈ A) :
    (((k : ℤ) - 1) * (k : ℤ)) / 2 + 1 ≤ (#A.subsetSum : ℤ) := by
  rw [← subsetSumGe_zero]
  simpa using le_card_subsetSumGe_int_of_nonneg hk (Nat.zero_le k) hcard hnonneg hzero

/-- Exact unrestricted subset-sum cardinality of `Finset.Icc (0 : ℤ) ((k : ℤ) - 1)` (`2 ≤ k`). -/
theorem card_subsetSum_Icc_zero_int {k : ℕ} (hk : 2 ≤ k) :
    (#(Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).subsetSum : ℤ) =
      (((k : ℤ) - 1) * (k : ℤ)) / 2 + 1 := by
  rw [← subsetSumGe_zero]; simpa using card_subsetSumGe_Icc_zero_int hk (Nat.zero_le k)

/-- Best-possible witness for unrestricted subset sums of `k` nonnegative integers with `0 ∈ A`. -/
theorem exists_nonneg_finset_int_card_subsetSum_eq {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : Finset ℤ, #A = k ∧ (∀ a ∈ A, 0 ≤ a) ∧ (0 : ℤ) ∈ A ∧
      (#A.subsetSum : ℤ) = (((k : ℤ) - 1) * (k : ℤ)) / 2 + 1 := by
  obtain ⟨A, hcard, hnn, h0, heq⟩ :=
    exists_nonneg_finset_int_card_subsetSumGe_eq hk (Nat.zero_le k)
  exact ⟨A, hcard, hnn, h0, by rw [← subsetSumGe_zero]; simpa using heq⟩

end DirectProblem

/-! ### Section 2.2: Inverse problem and extremal structure in `ℤ` -/

section InverseProblem

/-- Every `k`-element set `A` of positive integers (`1 ≤ k`) satisfies `#(subsetSumGe k A) = 1` and
`#(subsetSumGe (k - 1) A) = k + 1`, attaining the direct bound at `α = k` and `α = k - 1`. -/
theorem card_subsetSumGe_int_eq_at_top_and_pred {k : ℕ} {A : Finset ℤ}
    (hk : 1 ≤ k) (hcard : #A = k) (hpos : ∀ a ∈ A, 0 < a) :
    #(subsetSumGe k A) = 1 ∧ #(subsetSumGe (k - 1) A) = k + 1 ∧
      (#(subsetSumGe k A) : ℤ) =
        ((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((k : ℤ) * ((k : ℤ) + 1)) / 2 + 1 ∧
      (#(subsetSumGe (k - 1) A) : ℤ) =
        ((k : ℤ) * ((k : ℤ) + 1)) / 2 -
          (((k - 1 : ℕ) : ℤ) * (((k - 1 : ℕ) : ℤ) + 1)) / 2 + 1 := by
  have hk_top : #(subsetSumGe k A) = 1 := hcard ▸ card_subsetSumGe_card A
  have hk_pred : #(subsetSumGe (k - 1) A) = k + 1 := by
    simpa [hcard] using card_subsetSumGe_card_sub_one (card_pos.mp (hcard.symm ▸ hk)) hpos
  refine ⟨hk_top, hk_pred, by simp [hk_top], ?_⟩
  rw [hk_pred, ← pred_triangular_diff hk, natCast_triangular_diff_int (Nat.sub_le k 1)]

/-- Non-progression witness (`2 ≤ k`) for positive sets at thresholds `α = k` and `α = k - 1`. -/
theorem exists_pos_non_progression_subsetSumGe_top_and_pred {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : Finset ℤ, #A = k ∧ (∀ a ∈ A, 0 < a) ∧
      #(subsetSumGe k A) = 1 ∧ #(subsetSumGe (k - 1) A) = k + 1 ∧
      ∀ d : ℤ, A ≠ (Finset.Icc (1 : ℤ) k).image (d * ·) := by
  let A : Finset ℤ := insert ((k : ℤ) + 1) (Finset.Icc (1 : ℤ) ((k : ℤ) - 1))
  have hnotMem : ((k : ℤ) + 1) ∉ Finset.Icc (1 : ℤ) ((k : ℤ) - 1) := by rw [mem_Icc]; omega
  have hIcc_eq : Finset.Icc (1 : ℤ) ((k : ℤ) - 1) = Finset.Icc (1 : ℤ) (k - 1 : ℕ) := by
    congr 1; omega
  have hcard : #A = k := by
    rw [card_insert_of_notMem hnotMem, hIcc_eq, Icc_one_int_eq_image_nsmul,
      card_image_nsmul_Icc_one zero_lt_one (k - 1)]; omega
  have hpos : ∀ a ∈ A, 0 < a := fun a ha ↦ by
    rcases mem_insert.mp ha with rfl | ha' <;> [omega; (have := (mem_Icc.mp ha').1; omega)]
  obtain ⟨htop, hpred, -, -⟩ :=
    card_subsetSumGe_int_eq_at_top_and_pred (Nat.one_le_of_lt hk) hcard hpos
  refine ⟨A, hcard, hpos, htop, hpred, fun d hd ↦ ?_⟩
  have h1_mem : (1 : ℤ) ∈ A := mem_insert_of_mem (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  rw [hd, mem_image] at h1_mem
  obtain ⟨x, hx, hdx⟩ := h1_mem
  have hx1 : 1 ≤ x := (mem_Icc.mp hx).1
  have hd1 : d = 1 := by nlinarith
  subst hd1
  have hk1_mem : ((k : ℤ) + 1) ∈ A := mem_insert_self _ _
  rw [hd] at hk1_mem; simp only [one_mul, image_id', mem_Icc] at hk1_mem; omega

/-- Every `2`-element set `A` of positive integers attains the direct bound for all `α ≤ 2`. -/
theorem card_subsetSumGe_int_of_card_eq_two {A : Finset ℤ} {α : ℕ}
    (hcard : #A = 2) (hpos : ∀ a ∈ A, 0 < a) (hα : α ≤ 2) :
    (#(subsetSumGe α A) : ℤ) = ((2 : ℤ) * 3) / 2 - ((α : ℤ) * ((α : ℤ) + 1)) / 2 + 1 := by
  rcases (by omega : α = 0 ∨ α = 1 ∨ α = 2) with rfl | rfl | rfl
  · rw [card_subsetSumGe_zero_of_card_eq_two hcard hpos]; norm_num
  · have h1 : #(subsetSumGe 1 A) = 3 := by
      simpa [hcard] using card_subsetSumGe_card_sub_one (card_pos.mp (by omega)) hpos
    rw [h1]; norm_num
  · rw [show #(subsetSumGe 2 A) = 1 from hcard ▸ card_subsetSumGe_card A]; norm_num

/-- Non-progression `2`-element positive set `{1, 3}` attaining the bound for every `α ≤ 2`. -/
theorem card_subsetSumGe_pair_one_three_int :
    let A : Finset ℤ := {1, 3}
    #A = 2 ∧ (∀ a ∈ A, 0 < a) ∧
      (∀ α ≤ 2, (#(subsetSumGe α A) : ℤ) =
        ((2 : ℤ) * 3) / 2 - ((α : ℤ) * ((α : ℤ) + 1)) / 2 + 1) ∧
      ∀ d : ℤ, A ≠ (Finset.Icc (1 : ℤ) 2).image (d * ·) := by
  intro A
  have hcard : #A = 2 := by decide
  have hpos : ∀ a ∈ A, 0 < a := by decide
  refine ⟨hcard, hpos, fun α hα ↦ card_subsetSumGe_int_of_card_eq_two hcard hpos hα, fun d hd ↦ ?_⟩
  have h1_mem : (1 : ℤ) ∈ A := by simp [A]
  rw [hd, mem_image] at h1_mem; obtain ⟨x, hx, hdx⟩ := h1_mem
  have hx1 : 1 ≤ x := (mem_Icc.mp hx).1
  have hd1 : d = 1 := by nlinarith
  subst hd1
  have h3_mem : (3 : ℤ) ∈ A := by simp [A]
  rw [hd] at h3_mem; simp only [one_mul, image_id', mem_Icc] at h3_mem; omega

private lemma Icc_one_three_image_mul (d : ℤ) :
    (Finset.Icc (1 : ℤ) 3).image (d * ·) = {d, 2 * d, 3 * d} := by
  have hIcc : Finset.Icc (1 : ℤ) 3 = {1, 2, 3} := by
    ext x; simp only [mem_Icc, mem_insert, mem_singleton]; omega
  rw [hIcc]; ext x; simp only [mem_image, mem_insert, mem_singleton]
  exact ⟨fun ⟨_, h, hx⟩ ↦ by rcases h with rfl | rfl | rfl <;> [left; right; right] <;> omega,
    fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨1, by simp, by ring⟩,
      ⟨2, by simp, by ring⟩, ⟨3, by simp, by ring⟩]⟩

/-- For `0 < a₁ < a₂` in `ℤ`, `A = {a₁, a₂, a₁ + a₂}` attains the direct bound for all `α ≤ 3` and
is not `(Finset.Icc (1 : ℤ) 3).image (d * ·)` whenever `a₂ ≠ 2 * a₁`. -/
theorem extremal_sum_triple_int_of_pos {a₁ a₂ : ℤ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) :
    let A : Finset ℤ := {a₁, a₂, a₁ + a₂}
    #A = 3 ∧ (∀ a ∈ A, 0 < a) ∧
      (∀ α ≤ 3, (#(subsetSumGe α A) : ℤ) =
        ((3 : ℤ) * 4) / 2 - ((α : ℤ) * ((α : ℤ) + 1)) / 2 + 1) ∧
      (a₂ ≠ 2 * a₁ → ∀ d : ℤ, A ≠ (Finset.Icc (1 : ℤ) 3).image (d * ·)) := by
  intro A
  have ha₂₃ : a₂ < a₁ + a₂ := by omega
  have hcard : #A = 3 := by
    rw [card_insert_of_notMem, card_pair ha₂₃.ne]
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha₁₂.ne, by omega⟩
  have hpos : ∀ a ∈ A, 0 < a := fun a ha ↦ by
    simp only [A, mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> omega
  refine ⟨hcard, hpos, fun α hα ↦ ?_, fun hne d hd ↦ ?_⟩
  · rcases (by omega : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3) with rfl | rfl | rfl | rfl
    · rw [(card_subsetSumGe_zero_triple_eq_seven_iff ha₁ ha₁₂ ha₂₃).mpr rfl]; norm_num
    · rw [(card_subsetSumGe_one_triple_eq_six_iff ha₁ ha₁₂ ha₂₃).mpr rfl]; norm_num
    · have h2 : #(subsetSumGe 2 A) = 4 := by
        simpa [hcard] using card_subsetSumGe_card_sub_one (card_pos.mp (by omega)) hpos
      rw [h2]; norm_num
    · rw [show #(subsetSumGe 3 A) = 1 from hcard ▸ card_subsetSumGe_card A]; norm_num
  · rw [Icc_one_three_image_mul] at hd
    have ha₁_mem : a₁ ∈ A := mem_insert_self a₁ _; rw [hd] at ha₁_mem
    have hd_mem : d ∈ A := by rw [hd]; exact mem_insert_self d _
    simp only [mem_insert, mem_singleton] at ha₁_mem
    have hd_le_a₁ : d ≤ a₁ := by rcases ha₁_mem with rfl | h | h <;> omega
    simp only [A, mem_insert, mem_singleton] at hd_mem
    have ha₁_le_d : a₁ ≤ d := by rcases hd_mem with rfl | rfl | rfl <;> omega
    have hd_eq : d = a₁ := le_antisymm hd_le_a₁ ha₁_le_d
    have h2_mem : 2 * a₁ ∈ A := by rw [hd, ← hd_eq]; exact mem_insert_of_mem (mem_insert_self _ _)
    simp only [A, mem_insert, mem_singleton] at h2_mem
    rcases h2_mem with h | h | h <;> [omega; exact hne h.symm; omega]

/-! #### Complementary threshold-`k - 2` decomposition and positive inverse theorem -/

private lemma strictMono_fin_of_lt_succ {n : ℕ} {f : Fin n → ℤ}
    (h : ∀ m (hm : m + 1 < n), f ⟨m, Nat.lt_of_succ_lt hm⟩ < f ⟨m + 1, hm⟩) :
    StrictMono f := by
  have hstep : ∀ (x d : ℕ) (hy : x + d + 1 < n), f ⟨x, by omega⟩ < f ⟨x + d + 1, hy⟩ := by
    intro x d
    induction d with
    | zero => intro hy; exact h x hy
    | succ d ih => intro hy; exact (ih (by omega)).trans (h (x + d + 1) hy)
  intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have hlt : x < y := hxy
  have hy_eq : (⟨y, hy⟩ : Fin n) = ⟨x + (y - x - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hy_eq]
  exact hstep x (y - x - 1) (by omega)

private def complTwoEnum {k : ℕ} (hk : 4 ≤ k) (a : Fin k ↪o ℤ) (m : Fin (2 * k)) : ℤ :=
  if (m : ℕ) = 0 then 0
  else if (m : ℕ) = 1 then a ⟨0, by omega⟩
  else if (m : ℕ) = 2 then a ⟨1, by omega⟩
  else
    let t := (m : ℕ) - 3
    a ⟨t / 2, by have := m.isLt; omega⟩ + a ⟨t / 2 + 1 + t % 2, by have := m.isLt; omega⟩

private lemma complTwoEnum_add_three {k : ℕ} (hk : 4 ≤ k) (a : Fin k ↪o ℤ)
    {t : ℕ} (ht : t + 3 < 2 * k) :
    complTwoEnum hk a ⟨t + 3, ht⟩ =
      a ⟨t / 2, by omega⟩ + a ⟨t / 2 + 1 + t % 2, by omega⟩ := by
  have h0 : ¬ t + 3 = 0 := by omega
  have h1 : ¬ t + 3 = 1 := by omega
  have h2 : ¬ t + 3 = 2 := by omega
  simp only [complTwoEnum, h0, h1, h2, ↓reduceIte, Nat.add_sub_cancel]

private lemma complTwoEnum_even {k : ℕ} (hk : 4 ≤ k) (a : Fin k ↪o ℤ)
    {j : ℕ} (hj : j + 1 < k) :
    complTwoEnum hk a ⟨2 * j + 3, by omega⟩ = a ⟨j, by omega⟩ + a ⟨j + 1, hj⟩ := by
  rw [complTwoEnum_add_three hk a,
    show (⟨(2 * j) / 2, by omega⟩ : Fin k) = ⟨j, by omega⟩ from Fin.ext (by dsimp; omega),
    show (⟨(2 * j) / 2 + 1 + (2 * j) % 2, by omega⟩ : Fin k) = ⟨j + 1, hj⟩ from
      Fin.ext (by dsimp; omega)]

private lemma complTwoEnum_odd {k : ℕ} (hk : 4 ≤ k) (a : Fin k ↪o ℤ)
    {j : ℕ} (hj : j + 2 < k) :
    complTwoEnum hk a ⟨(2 * j + 1) + 3, by omega⟩ = a ⟨j, by omega⟩ + a ⟨j + 2, hj⟩ := by
  rw [complTwoEnum_add_three hk a,
    show (⟨(2 * j + 1) / 2, by omega⟩ : Fin k) = ⟨j, by omega⟩ from Fin.ext (by dsimp; omega),
    show (⟨(2 * j + 1) / 2 + 1 + (2 * j + 1) % 2, by omega⟩ : Fin k) = ⟨j + 2, hj⟩ from
      Fin.ext (by dsimp; omega)]

private lemma complTwoEnum_strictMono {k : ℕ} (hk : 4 ≤ k) (a : Fin k ↪o ℤ)
    (ha0 : 0 < a ⟨0, by omega⟩) : StrictMono (complTwoEnum hk a) := by
  refine strictMono_fin_of_lt_succ fun n hn ↦ ?_
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn3
  · simpa [complTwoEnum] using ha0
  · simp [complTwoEnum]
  · have h3 := complTwoEnum_add_three hk a (t := 0) hn
    have h2 : complTwoEnum hk a ⟨2, Nat.lt_of_succ_lt hn⟩ = a ⟨1, by omega⟩ := by
      simp [complTwoEnum]
    rw [h2, h3]; linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn3
    rw [show (⟨3 + t, Nat.lt_of_succ_lt hn⟩ : Fin (2 * k)) = ⟨t + 3, by omega⟩ from
        Fin.ext (by dsimp; omega),
      show (⟨3 + t + 1, hn⟩ : Fin (2 * k)) = ⟨(t + 1) + 3, by omega⟩ from
        Fin.ext (by dsimp; omega),
      complTwoEnum_add_three hk a, complTwoEnum_add_three hk a]
    rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with heven | hodd
    · have hl : (⟨t / 2, by omega⟩ : Fin k) = ⟨(t + 1) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hr : a ⟨t / 2 + 1 + t % 2, by omega⟩ < a ⟨(t + 1) / 2 + 1 + (t + 1) % 2, by omega⟩ :=
        a.strictMono (Fin.mk_lt_mk.mpr (by omega))
      rw [hl]; linarith
    · have hl : a ⟨t / 2, by omega⟩ < a ⟨(t + 1) / 2, by omega⟩ :=
        a.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hr : (⟨t / 2 + 1 + t % 2, by omega⟩ : Fin k) =
          ⟨(t + 1) / 2 + 1 + (t + 1) % 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hr]; linarith

private lemma image_complTwoEnum_eq_union {k : ℕ} (hk : 4 ≤ k) (a : Fin k ↪o ℤ) :
    Finset.univ.image (complTwoEnum hk a) =
      ({0, a ⟨0, by omega⟩, a ⟨1, by omega⟩} : Finset ℤ) ∪
        (Finset.univ.biUnion fun i : Fin (k - 2) ↦
          ({a ⟨i, by omega⟩ + a ⟨(i : ℕ) + 1, by omega⟩,
            a ⟨i, by omega⟩ + a ⟨(i : ℕ) + 2, by omega⟩} : Finset ℤ)) ∪
        {a ⟨k - 2, by omega⟩ + a ⟨k - 1, by omega⟩} := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_union, mem_insert, mem_singleton, mem_biUnion]
  constructor
  · rintro ⟨⟨m, hm⟩, rfl⟩
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ (3 ≤ m ∧ m < 2 * k - 1) ∨ m = 2 * k - 1) with
      rfl | rfl | rfl | ⟨hm3, hmlt⟩ | rfl
    · exact Or.inl (Or.inl (Or.inl (by simp [complTwoEnum])))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (by simp [complTwoEnum]))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (by simp [complTwoEnum]))))
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm3
      have hm_eq : (⟨3 + t, hm⟩ : Fin (2 * k)) = ⟨t + 3, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hm_eq, complTwoEnum_add_three hk a]
      refine Or.inl (Or.inr ⟨⟨t / 2, by omega⟩, ?_⟩)
      rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with hr0 | hr1
      · left; rw [show (⟨t / 2 + 1 + t % 2, by omega⟩ : Fin k) = ⟨t / 2 + 1, by omega⟩ from
          Fin.ext (by dsimp; omega)]
      · right; rw [show (⟨t / 2 + 1 + t % 2, by omega⟩ : Fin k) = ⟨t / 2 + 2, by omega⟩ from
          Fin.ext (by dsimp; omega)]
    · have hm_eq : (⟨2 * k - 1, hm⟩ : Fin (2 * k)) = ⟨2 * (k - 2) + 3, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hm_eq, complTwoEnum_even hk a (by omega)]; right
      rw [show (⟨k - 2 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
  · rintro (((rfl | rfl | rfl) | ⟨i, rfl | rfl⟩) | rfl)
    · exact ⟨⟨0, by omega⟩, by simp [complTwoEnum]⟩
    · exact ⟨⟨1, by omega⟩, by simp [complTwoEnum]⟩
    · exact ⟨⟨2, by omega⟩, by simp [complTwoEnum]⟩
    · exact ⟨⟨2 * (i : ℕ) + 3, by have := i.isLt; omega⟩,
        complTwoEnum_even hk a (by have := i.isLt; omega)⟩
    · exact ⟨⟨(2 * (i : ℕ) + 1) + 3, by have := i.isLt; omega⟩,
        complTwoEnum_odd hk a (by have := i.isLt; omega)⟩
    · refine ⟨⟨2 * (k - 2) + 3, by omega⟩, (complTwoEnum_even hk a (by omega)).trans ?_⟩
      rw [show (⟨k - 2 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega)]

private lemma pair_orderEmbOfFin_mem_subsetSumCompl_sub_two {k : ℕ} {A : Finset ℤ}
    (hk : 4 ≤ k) (hcard : #A = k) {u v : Fin k} (huv : u < v) :
    A.orderEmbOfFin hcard u + A.orderEmbOfFin hcard v ∈ subsetSumCompl (k - 2) A := by
  have hne : A.orderEmbOfFin hcard u ≠ A.orderEmbOfFin hcard v :=
    ((A.orderEmbOfFin hcard).strictMono huv).ne
  rw [subsetSumCompl_eq_subsetSumLe (by omega : k - 2 ≤ #A), show #A - (k - 2) = 2 by omega]
  refine mem_subsetSumLe_iff.mpr ⟨{A.orderEmbOfFin hcard u, A.orderEmbOfFin hcard v}, ?_,
    by rw [card_pair hne], sum_pair hne⟩
  intro z hz
  rcases mem_insert.mp hz with rfl | hz'
  · exact orderEmbOfFin_mem A hcard u
  · exact (mem_singleton.mp hz') ▸ orderEmbOfFin_mem A hcard v

/-- Exact enumeration of `subsetSumCompl (k - 2) A` for a `k`-element set `A` of positive integers
(`4 ≤ k`) satisfying `#(subsetSumGe (k - 2) A) = 2 * k`, in terms of its increasing enumeration
`a := A.orderEmbOfFin hcard`. -/
theorem subsetSumCompl_sub_two_eq_union {k : ℕ} {A : Finset ℤ}
    (hk : 4 ≤ k) (hcard : #A = k) (hpos : ∀ x ∈ A, 0 < x)
    (heq : #(subsetSumGe (k - 2) A) = 2 * k) :
    let a := A.orderEmbOfFin hcard
    subsetSumCompl (k - 2) A =
      ({0, a ⟨0, by omega⟩, a ⟨1, by omega⟩} : Finset ℤ) ∪
        (Finset.univ.biUnion fun i : Fin (k - 2) ↦
          ({a ⟨i, by omega⟩ + a ⟨(i : ℕ) + 1, by omega⟩,
            a ⟨i, by omega⟩ + a ⟨(i : ℕ) + 2, by omega⟩} : Finset ℤ)) ∪
        {a ⟨k - 2, by omega⟩ + a ⟨k - 1, by omega⟩} := by
  dsimp only
  rw [← image_complTwoEnum_eq_union hk (A.orderEmbOfFin hcard)]
  have hsub : Finset.univ.image (complTwoEnum hk (A.orderEmbOfFin hcard)) ⊆
      subsetSumCompl (k - 2) A := by
    rw [image_complTwoEnum_eq_union hk (A.orderEmbOfFin hcard)]
    intro x hx
    simp only [mem_union, mem_insert, mem_singleton, mem_biUnion, mem_univ, true_and] at hx
    rcases hx with ((rfl | ha | ha) | ⟨i, rfl | rfl⟩) | rfl
    · rw [subsetSumCompl_eq_subsetSumLe (by omega : k - 2 ≤ #A)]; exact zero_mem_subsetSumLe _ A
    · rw [ha, subsetSumCompl_eq_subsetSumLe (by omega : k - 2 ≤ #A), show #A - (k - 2) = 2 by omega]
      exact subsetSumLe_mono_left (by decide : 1 ≤ 2)
        (subsetSumLe_one A ▸ mem_insert_of_mem (orderEmbOfFin_mem A hcard _))
    · rw [ha, subsetSumCompl_eq_subsetSumLe (by omega : k - 2 ≤ #A), show #A - (k - 2) = 2 by omega]
      exact subsetSumLe_mono_left (by decide : 1 ≤ 2)
        (subsetSumLe_one A ▸ mem_insert_of_mem (orderEmbOfFin_mem A hcard _))
    all_goals
      exact pair_orderEmbOfFin_mem_subsetSumCompl_sub_two hk hcard (Fin.mk_lt_mk.mpr (by omega))
  have ha0 : 0 < A.orderEmbOfFin hcard ⟨0, by omega⟩ := hpos _ (orderEmbOfFin_mem A hcard _)
  have hcard_im : #(Finset.univ.image (complTwoEnum hk (A.orderEmbOfFin hcard))) = 2 * k := by
    rw [card_image_of_injective _ (complTwoEnum_strictMono hk _ ha0).injective, card_fin]
  have hcard_compl : #(subsetSumCompl (k - 2) A) = 2 * k := by
    rwa [← card_subsetSumGe_eq_card_subsetSumCompl]
  exact (eq_of_subset_of_card_le hsub (by omega)).symm

/-- Period-`2` difference relation for the sorted elements `a := A.orderEmbOfFin hcard` of a
`k`-element set `A` of positive integers (`4 ≤ k`) satisfying `#(subsetSumGe (k - 2) A) = 2 * k`:
for every `i : Fin (k - 3)`, `a_{i + 3} - a_{i + 2} = a_{i + 1} - a_i`. -/
theorem orderEmbOfFin_sub_eq_of_card_subsetSumGe_sub_two_eq {k : ℕ} {A : Finset ℤ}
    (hk : 4 ≤ k) (hcard : #A = k) (hpos : ∀ x ∈ A, 0 < x)
    (heq : #(subsetSumGe (k - 2) A) = 2 * k) (i : Fin (k - 3)) :
    let a := A.orderEmbOfFin hcard
    a ⟨(i : ℕ) + 3, by omega⟩ - a ⟨(i : ℕ) + 2, by omega⟩ =
      a ⟨(i : ℕ) + 1, by omega⟩ - a ⟨i, by omega⟩ := by
  dsimp only
  have hcompl : subsetSumCompl (k - 2) A =
      Finset.univ.image (complTwoEnum hk (A.orderEmbOfFin hcard)) := by
    rw [subsetSumCompl_sub_two_eq_union hk hcard hpos heq,
      image_complTwoEnum_eq_union hk (A.orderEmbOfFin hcard)]
  have hmem : A.orderEmbOfFin hcard ⟨i, by omega⟩ +
      A.orderEmbOfFin hcard ⟨(i : ℕ) + 3, by omega⟩ ∈ subsetSumCompl (k - 2) A :=
    pair_orderEmbOfFin_mem_subsetSumCompl_sub_two hk hcard
      (Fin.mk_lt_mk.mpr (by omega : (i : ℕ) < (i : ℕ) + 3))
  have ha0 : 0 < A.orderEmbOfFin hcard ⟨0, by omega⟩ := hpos _ (orderEmbOfFin_mem A hcard _)
  rw [hcompl, mem_image] at hmem
  generalize A.orderEmbOfFin hcard = a at hmem ha0 ⊢
  obtain ⟨m, -, hm_eq⟩ := hmem
  have hsmono := complTwoEnum_strictMono hk a ha0
  have hφ_lo := complTwoEnum_odd hk a (j := i) (by omega)
  have hφ_mid := complTwoEnum_even hk a (j := (i : ℕ) + 1) (by omega)
  have hφ_hi := complTwoEnum_odd hk a (j := (i : ℕ) + 1) (by omega)
  have h3_eq : (⟨((i : ℕ) + 1) + 2, by omega⟩ : Fin k) = ⟨(i : ℕ) + 3, by omega⟩ := Fin.ext rfl
  have h2_eq : (⟨((i : ℕ) + 1) + 1, by omega⟩ : Fin k) = ⟨(i : ℕ) + 2, by omega⟩ := Fin.ext rfl
  rw [h3_eq] at hφ_hi
  rw [h2_eq] at hφ_mid
  have h23 : a ⟨(i : ℕ) + 2, by omega⟩ < a ⟨(i : ℕ) + 3, by omega⟩ :=
    a.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h01 : a ⟨i, by omega⟩ < a ⟨(i : ℕ) + 1, by omega⟩ :=
    a.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hlt_lo : complTwoEnum hk a ⟨(2 * (i : ℕ) + 1) + 3, by omega⟩ <
      complTwoEnum hk a m := by linarith
  have hlt_hi : complTwoEnum hk a m <
      complTwoEnum hk a ⟨(2 * ((i : ℕ) + 1) + 1) + 3, by omega⟩ := by linarith
  have hm_lo : (2 * (i : ℕ) + 1) + 3 < (m : ℕ) := Fin.lt_def.mp (hsmono.lt_iff_lt.mp hlt_lo)
  have hm_hi : (m : ℕ) < (2 * ((i : ℕ) + 1) + 1) + 3 := Fin.lt_def.mp (hsmono.lt_iff_lt.mp hlt_hi)
  have hm_mid : m = ⟨2 * ((i : ℕ) + 1) + 3, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hm_mid, hφ_mid] at hm_eq
  omega

/-- Inverse theorem (`ℕ`-form) for positive integer sets (`4 ≤ k`, `α ≤ k - 2`). -/
theorem eq_image_mul_Icc_one_of_card_subsetSumGe_nat_eq {k α : ℕ} {A : Finset ℤ}
    (hk : 4 ≤ k) (hα : α ≤ k - 2) (hcard : #A = k) (hpos : ∀ a ∈ A, 0 < a)
    (heq : #(subsetSumGe α A) = k * (k + 1) / 2 - α * (α + 1) / 2 + 1) :
    A = (Finset.Icc (1 : ℤ) k).image (A.min' (card_pos.mp (by omega)) * ·) := by
  rw [image_mul_Icc_one_eq_image_nsmul]
  simpa [hcard] using eq_image_nsmul_Icc_of_card_subsetSumGe_eq
    (by omega : 4 ≤ #A) hpos (by omega : α + 2 ≤ #A) (by simpa [hcard] using heq)

/-- Existential inverse theorem (`ℕ`-form) for positive integer sets (`4 ≤ k`, `α ≤ k - 2`). -/
theorem exists_pos_mul_Icc_one_of_card_subsetSumGe_nat_eq {k α : ℕ} {A : Finset ℤ}
    (hk : 4 ≤ k) (hα : α ≤ k - 2) (hcard : #A = k) (hpos : ∀ a ∈ A, 0 < a)
    (heq : #(subsetSumGe α A) = k * (k + 1) / 2 - α * (α + 1) / 2 + 1) :
    ∃ d : ℤ, 0 < d ∧ A = (Finset.Icc (1 : ℤ) k).image (d * ·) :=
  ⟨A.min' (card_pos.mp (by omega)), hpos _ (min'_mem A _),
    eq_image_mul_Icc_one_of_card_subsetSumGe_nat_eq hk hα hcard hpos heq⟩

/-- Inverse theorem (`ℤ`-form) for positive integer sets (`4 ≤ k`, `α ≤ k - 2`). -/
theorem eq_image_mul_Icc_one_of_card_subsetSumGe_eq {k α : ℕ} {A : Finset ℤ}
    (hk : 4 ≤ k) (hα : α ≤ k - 2) (hcard : #A = k) (hpos : ∀ a ∈ A, 0 < a)
    (heq : (#(subsetSumGe α A) : ℤ) =
      ((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((α : ℤ) * ((α : ℤ) + 1)) / 2 + 1) :
    A = (Finset.Icc (1 : ℤ) k).image (A.min' (card_pos.mp (by omega)) * ·) := by
  rw [image_mul_Icc_one_eq_image_nsmul]
  have hcast : (#(subsetSumGe α A) : ℤ) =
      ((#A : ℤ) * (#A + 1)) / 2 - ((α : ℤ) * (α + 1)) / 2 + 1 := by simpa [hcard] using heq
  simpa [hcard] using eq_image_nsmul_Icc_of_natCast_card_subsetSumGe_eq
    (by omega : 4 ≤ #A) hpos (by omega : α + 2 ≤ #A) hcast

/-- Existential inverse theorem (`ℤ`-form) for positive integer sets (`4 ≤ k`, `α ≤ k - 2`). -/
theorem exists_pos_mul_Icc_one_of_card_subsetSumGe_eq {k α : ℕ} {A : Finset ℤ}
    (hk : 4 ≤ k) (hα : α ≤ k - 2) (hcard : #A = k) (hpos : ∀ a ∈ A, 0 < a)
    (heq : (#(subsetSumGe α A) : ℤ) =
      ((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((α : ℤ) * ((α : ℤ) + 1)) / 2 + 1) :
    ∃ d : ℤ, 0 < d ∧ A = (Finset.Icc (1 : ℤ) k).image (d * ·) :=
  ⟨A.min' (card_pos.mp (by omega)), hpos _ (min'_mem A _),
    eq_image_mul_Icc_one_of_card_subsetSumGe_eq hk hα hcard hpos heq⟩

/-! #### Boundary/small-cardinality families and inverse theorems for nonnegative sets -/

/-- Every `k`-element nonnegative set `A` with `0 ∈ A` (`2 ≤ k`) satisfies `#(subsetSumGe k A) = 1`
and `#(subsetSumGe (k - 1) A) = k`, attaining the bound at `α = k` and `α = k - 1`. -/
theorem card_subsetSumGe_int_nonneg_eq_at_top_and_pred {k : ℕ} {A : Finset ℤ}
    (hk : 2 ≤ k) (hcard : #A = k) (hnonneg : ∀ a ∈ A, 0 ≤ a) (hzero : (0 : ℤ) ∈ A) :
    #(subsetSumGe k A) = 1 ∧ #(subsetSumGe (k - 1) A) = k ∧
      (#(subsetSumGe k A) : ℤ) =
        (((k : ℤ) - 1) * (k : ℤ)) / 2 - (((k : ℤ) - 1) * (k : ℤ)) / 2 + 1 ∧
      (#(subsetSumGe (k - 1) A) : ℤ) =
        (((k : ℤ) - 1) * (k : ℤ)) / 2 - ((((k - 1 : ℕ) : ℤ) - 1) * ((k - 1 : ℕ) : ℤ)) / 2 + 1 := by
  have hcard' : #(A.erase 0) = k - 1 := by rw [card_erase_of_mem hzero, hcard]
  have hpos' : ∀ a ∈ A.erase 0, 0 < a := fun a ha ↦
    lt_of_le_of_ne (hnonneg a (mem_of_mem_erase ha)) (ne_of_mem_erase ha).symm
  obtain ⟨-, hpred', -, hpred_eq'⟩ :=
    card_subsetSumGe_int_eq_at_top_and_pred (by omega : 1 ≤ k - 1) hcard' hpos'
  have hk_top : #(subsetSumGe k A) = 1 := hcard ▸ card_subsetSumGe_card A
  have hk_pred : #(subsetSumGe (k - 1) A) = k := by
    rw [show k - 1 = (k - 2) + 1 by omega, card_subsetSumGe_succ_erase_zero hzero,
      show k - 2 = (k - 1) - 1 by omega, hpred']; omega
  have hk1_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hk2_cast : ((k - 1 - 1 : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - 1 := by omega
  refine ⟨hk_top, hk_pred, by simp [hk_top], ?_⟩
  rw [hk_pred]; rw [hpred', hk2_cast] at hpred_eq'
  simpa [hk1_cast, sub_add_cancel] using hpred_eq'

/-- Non-progression witness (`3 ≤ k`) for `0 ∈ A` nonnegative sets at `α = k` and `α = k - 1`. -/
theorem exists_nonneg_non_progression_subsetSumGe_top_and_pred {k : ℕ} (hk : 3 ≤ k) :
    ∃ A : Finset ℤ, #A = k ∧ (∀ a ∈ A, 0 ≤ a) ∧ (0 : ℤ) ∈ A ∧
      #(subsetSumGe k A) = 1 ∧ #(subsetSumGe (k - 1) A) = k ∧
      ∀ d : ℤ, A ≠ (Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).image (d * ·) := by
  obtain ⟨A', hcard', hpos', -, -, hnot_prog⟩ :=
    exists_pos_non_progression_subsetSumGe_top_and_pred (by omega : 2 ≤ k - 1)
  let A := insert (0 : ℤ) A'
  have h0_notMem : (0 : ℤ) ∉ A' := fun h0 ↦ (hpos' 0 h0).false
  have hcard : #A = k := by rw [card_insert_of_notMem h0_notMem, hcard']; omega
  have hnonneg : ∀ a ∈ A, 0 ≤ a := fun a ha ↦
    (mem_insert.mp ha).elim (fun h ↦ h.ge) fun ha' ↦ (hpos' a ha').le
  have hzero : (0 : ℤ) ∈ A := mem_insert_self 0 A'
  obtain ⟨htop, hpred, -, -⟩ :=
    card_subsetSumGe_int_nonneg_eq_at_top_and_pred (by omega : 2 ≤ k) hcard hnonneg hzero
  refine ⟨A, hcard, hnonneg, hzero, htop, hpred, fun d hd ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ : A'.Nonempty := card_pos.mp (by omega)
  have hx₀_pos : 0 < x₀ := hpos' x₀ hx₀
  have hx₀_mem : x₀ ∈ A := mem_insert_of_mem hx₀; rw [hd] at hx₀_mem
  obtain ⟨y₀, hy₀, hdy₀⟩ := mem_image.mp hx₀_mem
  have hy₀_nonneg : 0 ≤ y₀ := (mem_Icc.mp hy₀).1
  have hd_pos : 0 < d := by nlinarith
  have herase := congr_arg (·.erase 0) hd
  rw [erase_insert h0_notMem, erase_zero_image_mul_Icc_zero hd_pos,
    show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega] at herase
  exact hnot_prog d herase

/-- For `0 < a₁ < a₂`, `A = {0, a₁, a₂}` attains the nonnegative bound for all `α ≤ 3` and is not
`(Finset.Icc (0 : ℤ) 2).image (d * ·)` whenever `a₂ ≠ 2 * a₁`. -/
theorem extremal_zero_pair_triple_int {a₁ a₂ : ℤ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) :
    let A : Finset ℤ := {0, a₁, a₂}
    #A = 3 ∧ (∀ a ∈ A, 0 ≤ a) ∧ (0 : ℤ) ∈ A ∧
      (∀ α ≤ 3, (#(subsetSumGe α A) : ℤ) =
        (((3 : ℤ) - 1) * 3) / 2 - (((α : ℤ) - 1) * (α : ℤ)) / 2 + 1) ∧
      (a₂ ≠ 2 * a₁ → ∀ d : ℤ, A ≠ (Finset.Icc (0 : ℤ) 2).image (d * ·)) := by
  intro A
  let A' : Finset ℤ := {a₁, a₂}
  have h0_notMem : (0 : ℤ) ∉ A' := by
    simp only [A', mem_insert, mem_singleton, not_or]; exact ⟨ha₁.ne, (ha₁.trans ha₁₂).ne⟩
  have hcard' : #A' = 2 := card_pair ha₁₂.ne
  have hpos' : ∀ a ∈ A', 0 < a := fun a ha ↦ by
    rcases mem_insert.mp ha with rfl | ha2
    · exact ha₁
    · exact (mem_singleton.mp ha2) ▸ ha₁.trans ha₁₂
  have hA_erase : A.erase 0 = A' := erase_insert h0_notMem
  have hcard : #A = 3 := by rw [card_insert_of_notMem h0_notMem, hcard']
  have hzero : (0 : ℤ) ∈ A := mem_insert_self 0 A'
  have hnonneg : ∀ a ∈ A, 0 ≤ a := fun a ha ↦
    (mem_insert.mp ha).elim (fun h ↦ h.ge) fun ha' ↦ (hpos' a ha').le
  refine ⟨hcard, hnonneg, hzero, fun α hα ↦ ?_, fun hne d hd ↦ ?_⟩
  · rcases α.eq_zero_or_pos with rfl | hα_pos
    · rw [card_subsetSumGe_zero_erase_zero, hA_erase,
        card_subsetSumGe_int_of_card_eq_two hcard' hpos' (by omega)]; norm_num
    · obtain ⟨β, rfl⟩ : ∃ β, α = β + 1 := ⟨α - 1, by omega⟩
      rw [card_subsetSumGe_succ_erase_zero hzero β, hA_erase,
        card_subsetSumGe_int_of_card_eq_two hcard' hpos' (by omega)]
      rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2) with rfl | rfl | rfl <;> norm_num
  · have ha₁_mem : a₁ ∈ A := mem_insert_of_mem (mem_insert_self a₁ _); rw [hd] at ha₁_mem
    obtain ⟨y₀, hy₀, hdy₀⟩ := mem_image.mp ha₁_mem
    have hy₀_nonneg : 0 ≤ y₀ := (mem_Icc.mp hy₀).1
    have hd_pos : 0 < d := by nlinarith
    have herase := congr_arg (·.erase 0) hd
    rw [hA_erase, erase_zero_image_mul_Icc_zero hd_pos] at herase
    have h12 : (Finset.Icc (1 : ℤ) 2).image (d * ·) = {d, 2 * d} := by
      have hI : Finset.Icc (1 : ℤ) 2 = {1, 2} := by
        ext x; simp only [mem_Icc, mem_insert, mem_singleton]; omega
      rw [hI]; simp only [image_insert, mul_one, image_singleton]; rw [mul_comm d 2]
    rw [h12] at herase
    have ha₁_in : a₁ ∈ ({d, 2 * d} : Finset ℤ) := herase ▸ mem_insert_self a₁ _
    have hd_in : d ∈ A' := herase.symm ▸ mem_insert_self d _
    simp only [A', mem_insert, mem_singleton] at ha₁_in hd_in
    have hd_eq : d = a₁ := by rcases ha₁_in with h1 | h1 <;> rcases hd_in with h2 | h2 <;> omega
    have h2_in : 2 * a₁ ∈ A' := by rw [herase, ← hd_eq]; simp
    simp only [A', mem_insert, mem_singleton] at h2_in
    rcases h2_in with h | h <;> [omega; exact hne h.symm]

/-- For `0 < a₁ < a₂`, `A = {0, a₁, a₂, a₁ + a₂}` attains the nonnegative bound for all `α ≤ 4` and
is not `(Finset.Icc (0 : ℤ) 3).image (d * ·)` whenever `a₂ ≠ 2 * a₁`. -/
theorem extremal_zero_sum_quadruple_int {a₁ a₂ : ℤ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) :
    let A : Finset ℤ := {0, a₁, a₂, a₁ + a₂}
    #A = 4 ∧ (∀ a ∈ A, 0 ≤ a) ∧ (0 : ℤ) ∈ A ∧
      (∀ α ≤ 4, (#(subsetSumGe α A) : ℤ) =
        (((4 : ℤ) - 1) * 4) / 2 - (((α : ℤ) - 1) * (α : ℤ)) / 2 + 1) ∧
      (a₂ ≠ 2 * a₁ → ∀ d : ℤ, A ≠ (Finset.Icc (0 : ℤ) 3).image (d * ·)) := by
  intro A
  obtain ⟨hcard3, hpos3, hext3, hnot3⟩ := extremal_sum_triple_int_of_pos ha₁ ha₁₂
  let A' : Finset ℤ := {a₁, a₂, a₁ + a₂}
  have h0_notMem : (0 : ℤ) ∉ A' := fun h0 ↦ (hpos3 0 h0).false
  have hA_erase : A.erase 0 = A' := erase_insert h0_notMem
  have hcard : #A = 4 := by
    rw [show A = insert 0 A' from rfl, card_insert_of_notMem h0_notMem, hcard3]
  have hzero : (0 : ℤ) ∈ A := mem_insert_self 0 A'
  have hnonneg : ∀ a ∈ A, 0 ≤ a := fun a ha ↦
    (mem_insert.mp ha).elim (fun h ↦ h.ge) fun ha' ↦ (hpos3 a ha').le
  refine ⟨hcard, hnonneg, hzero, fun α hα ↦ ?_, fun hne d hd ↦ ?_⟩
  · rcases α.eq_zero_or_pos with rfl | hα_pos
    · rw [card_subsetSumGe_zero_erase_zero, hA_erase, hext3 0 (by omega)]; norm_num
    · obtain ⟨β, rfl⟩ : ∃ β, α = β + 1 := ⟨α - 1, by omega⟩
      rw [card_subsetSumGe_succ_erase_zero hzero β, hA_erase, hext3 β (by omega)]
      rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3) with rfl | rfl | rfl | rfl <;> norm_num
  · have ha₁_mem : a₁ ∈ A := mem_insert_of_mem (mem_insert_self a₁ _)
    rw [hd] at ha₁_mem
    obtain ⟨y₀, hy₀, hdy₀⟩ := mem_image.mp ha₁_mem
    have hy₀_nonneg : 0 ≤ y₀ := (mem_Icc.mp hy₀).1
    have hd_pos : 0 < d := by nlinarith
    have herase := congr_arg (·.erase 0) hd
    rw [hA_erase, erase_zero_image_mul_Icc_zero hd_pos] at herase
    exact hnot3 hne d herase

/-- Inverse theorem for `k` nonnegative integers containing `0` (`5 ≤ k`, `α ≤ k - 2`). -/
theorem eq_image_mul_Icc_zero_of_card_subsetSumGe_eq {k α : ℕ} {A : Finset ℤ}
    (hk : 5 ≤ k) (hα : α ≤ k - 2) (hcard : #A = k)
    (hnonneg : ∀ a ∈ A, 0 ≤ a) (hzero : (0 : ℤ) ∈ A)
    (heq : (#(subsetSumGe α A) : ℤ) =
      (((k : ℤ) - 1) * (k : ℤ)) / 2 - (((α : ℤ) - 1) * (α : ℤ)) / 2 + 1) :
    A = (Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).image
      ((A.erase 0).min' (card_pos.mp (by have := card_erase_add_one hzero; omega)) * ·) := by
  rw [image_mul_Icc_zero_eq_image_nsmul (by omega : 1 ≤ k)]
  have hcast : (#(subsetSumGe α A) : ℤ) =
      (((#A : ℤ) - 1) * #A) / 2 - (((α : ℤ) - 1) * α) / 2 + 1 := by simpa [hcard] using heq
  simpa [hcard] using eq_image_nsmul_Icc_zero_of_natCast_card_subsetSumGe_eq
    (by omega : 5 ≤ #A) hnonneg hzero (by omega : α + 2 ≤ #A) hcast

/-- Existential inverse theorem for `k` nonnegative integers with `0 ∈ A` (`5 ≤ k`, `α ≤ k - 2`). -/
theorem exists_pos_mul_Icc_zero_of_card_subsetSumGe_eq {k α : ℕ} {A : Finset ℤ}
    (hk : 5 ≤ k) (hα : α ≤ k - 2) (hcard : #A = k)
    (hnonneg : ∀ a ∈ A, 0 ≤ a) (hzero : (0 : ℤ) ∈ A)
    (heq : (#(subsetSumGe α A) : ℤ) =
      (((k : ℤ) - 1) * (k : ℤ)) / 2 - (((α : ℤ) - 1) * (α : ℤ)) / 2 + 1) :
    ∃ d : ℤ, 0 < d ∧ A = (Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).image (d * ·) := by
  have hne : (A.erase 0).Nonempty := card_pos.mp (by have := card_erase_add_one hzero; omega)
  have hd_mem := min'_mem (A.erase 0) hne
  exact ⟨(A.erase 0).min' hne,
    lt_of_le_of_ne (hnonneg _ (mem_of_mem_erase hd_mem)) (ne_of_mem_erase hd_mem).symm,
    eq_image_mul_Icc_zero_of_card_subsetSumGe_eq hk hα hcard hnonneg hzero heq⟩

/-- Unrestricted subset-sum inverse corollary for `k` positive integers (`4 ≤ k`). -/
theorem exists_pos_mul_Icc_one_of_card_subsetSum_eq {k : ℕ} {A : Finset ℤ}
    (hk : 4 ≤ k) (hcard : #A = k) (hpos : ∀ a ∈ A, 0 < a)
    (heq : (#A.subsetSum : ℤ) = ((k : ℤ) * ((k : ℤ) + 1)) / 2 + 1) :
    ∃ d : ℤ, 0 < d ∧ A = (Finset.Icc (1 : ℤ) k).image (d * ·) :=
  exists_pos_mul_Icc_one_of_card_subsetSumGe_eq (α := 0) hk (Nat.zero_le _) hcard hpos
    (by rw [subsetSumGe_zero]; simpa using heq)

/-- Unrestricted subset-sum inverse corollary for `k` nonnegative integers containing `0`
(`5 ≤ k`). -/
theorem exists_pos_mul_Icc_zero_of_card_subsetSum_eq {k : ℕ} {A : Finset ℤ}
    (hk : 5 ≤ k) (hcard : #A = k) (hnonneg : ∀ a ∈ A, 0 ≤ a) (hzero : (0 : ℤ) ∈ A)
    (heq : (#A.subsetSum : ℤ) = (((k : ℤ) - 1) * (k : ℤ)) / 2 + 1) :
    ∃ d : ℤ, 0 < d ∧ A = (Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).image (d * ·) :=
  exists_pos_mul_Icc_zero_of_card_subsetSumGe_eq (α := 0) hk (Nat.zero_le _) hcard hnonneg hzero
    (by rw [subsetSumGe_zero]; simpa using heq)

end InverseProblem

/-! ### Joint intended-domain progression witness -/

section Witness

/-- Joint intended-domain witness in `ℤ` (`k = 5, d = 3, α = 2`) on `A = {3, 6, 9, 12, 15}` and
`A₀ = {0, 3, 6, 9, 12}` verifying the positive and nonnegative inverse theorems algebraically. -/
theorem subsetSumGe_int_progression_witness :
    let A : Finset ℤ := {3, 6, 9, 12, 15}
    let A₀ : Finset ℤ := {0, 3, 6, 9, 12}
    #A = 5 ∧ (∀ a ∈ A, 0 < a) ∧ #(subsetSumGe 2 A) = 13 ∧
      (∃ d : ℤ, 0 < d ∧ A = (Finset.Icc (1 : ℤ) 5).image (d * ·)) ∧
      A = (Finset.Icc (1 : ℤ) 5).image (3 * ·) ∧
      #A₀ = 5 ∧ (∀ a ∈ A₀, 0 ≤ a) ∧ (0 : ℤ) ∈ A₀ ∧ #(subsetSumGe 2 A₀) = 10 ∧
      (∃ d : ℤ, 0 < d ∧ A₀ = (Finset.Icc (0 : ℤ) 4).image (d * ·)) ∧
      A₀ = (Finset.Icc (0 : ℤ) 4).image (3 * ·) := by
  intro A A₀
  have hA_nsmul : A = (Finset.Icc 1 5).image (· • (3 : ℤ)) :=
    (by decide : A = (Finset.Icc (1 : ℤ) 5).image (3 * ·)).trans
      (image_mul_Icc_one_eq_image_nsmul 3 5)
  have hA₀_nsmul : A₀ = (Finset.Icc 0 (5 - 1)).image (· • (3 : ℤ)) :=
    (by decide : A₀ = (Finset.Icc (0 : ℤ) ((5 : ℤ) - 1)).image (3 * ·)).trans
      (image_mul_Icc_zero_eq_image_nsmul (by omega : 1 ≤ 5) 3)
  have hd3 : (0 : ℤ) < 3 := by omega
  have hA_card : #A = 5 := hA_nsmul ▸ card_image_nsmul_Icc_one hd3 5
  have hA_pos : ∀ a ∈ A, 0 < a := fun a ha ↦ pos_of_mem_image_nsmul_Icc_one hd3 (hA_nsmul ▸ ha)
  have hA_sum : #(subsetSumGe 2 A) = 13 := by
    rw [hA_nsmul, card_subsetSumGe_image_nsmul_Icc_one hd3 (by omega : 2 ≤ 5)]
  have hA₀_card : #A₀ = 5 := hA₀_nsmul ▸ card_image_nsmul_Icc_zero hd3 (by omega : 1 ≤ 5)
  have hA₀_nn : ∀ a ∈ A₀, 0 ≤ a := fun a ha ↦
    nonneg_of_mem_image_nsmul_Icc_zero hd3.le (hA₀_nsmul ▸ ha)
  have hA₀_zero : (0 : ℤ) ∈ A₀ := hA₀_nsmul ▸ zero_mem_image_nsmul_Icc_zero (3 : ℤ) 5
  have hA₀_sum : #(subsetSumGe 2 A₀) = 10 := by
    rw [hA₀_nsmul, card_subsetSumGe_image_nsmul_Icc_zero hd3 (by omega) (by omega) (by omega)]
  have hA_ex := exists_pos_mul_Icc_one_of_card_subsetSumGe_eq (k := 5) (α := 2) (A := A)
    (by omega) (by omega) hA_card hA_pos (by rw [hA_sum]; norm_num)
  have hA_min : A.min' (card_pos.mp (by omega)) = 3 :=
    le_antisymm (min'_le _ 3 (by decide)) (le_min' _ _ _ (by decide))
  have hA_rec := eq_image_mul_Icc_one_of_card_subsetSumGe_eq (k := 5) (α := 2) (A := A)
    (by omega) (by omega) hA_card hA_pos (by rw [hA_sum]; norm_num)
  rw [hA_min] at hA_rec
  have hA₀_ex := exists_pos_mul_Icc_zero_of_card_subsetSumGe_eq (k := 5) (α := 2) (A := A₀)
    (by omega) (by omega) hA₀_card hA₀_nn hA₀_zero (by rw [hA₀_sum]; norm_num)
  have hA₀_min :
      (A₀.erase 0).min' (card_pos.mp (by have := card_erase_add_one hA₀_zero; omega)) = 3 :=
    le_antisymm (min'_le _ 3 (by decide)) (le_min' _ _ _ (by decide))
  have hA₀_rec := eq_image_mul_Icc_zero_of_card_subsetSumGe_eq (k := 5) (α := 2) (A := A₀)
    (by omega) (by omega) hA₀_card hA₀_nn hA₀_zero (by rw [hA₀_sum]; norm_num)
  rw [hA₀_min] at hA₀_rec
  exact ⟨hA_card, hA_pos, hA_sum, by simpa using hA_ex, by simpa using hA_rec,
    hA₀_card, hA₀_nn, hA₀_zero, hA₀_sum, by simpa using hA₀_ex, by simpa using hA₀_rec⟩

end Witness
end Finset

end Papers.arxiv_1909_00194

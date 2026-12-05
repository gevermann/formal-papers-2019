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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_1909_00194.SubsetSums
public import Papers.arxiv_1909_00194.SubsequenceDirect

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse Theorems for Cardinality-Restricted Subsequence Sums in `ℤ`

This module formalizes the main inverse theorems of Section 3.2 in Jagannath Bhanja and
Ram Krishna Pandey, *Inverse problems for certain subsequence sums in integers*
(`arXiv:1909.00194v1`):

1. **Threshold-`∑ r_i - 2` base case and Theorem 3.2**:
   exact decompositions of `Σ^{∑ r_i - 2}(𝒜)` when `r_k = 1` (size `2k`) and `r_k ≥ 2` (size
   `2k + 1`), reduction to the underlying `k`-element set `A`, and downward induction proving
   `𝒜 = a_1 * [1, k]_{r̄}` for `k ≥ 4` and `0 ≤ α ≤ ∑ r_i - 2`.
2. **Zero-initial nonnegative inverse theorem (Corollary 3.4)**:
   tail reduction proving `𝒜 = a_2 * [0, k - 1]_{r̄}` for `k ≥ 5` and `0 ≤ α ≤ ∑ r_i - 2`.
3. **Uniform-multiplicity inverse corollaries (Corollary 3.5 and Corollary 3.6)**:
   inverse characterization for `𝒜 = d * [1, k]_r` (`k ≥ 5`, `0 ≤ α ≤ rk - 2`), explicit
   counterexample and sharp repair for the nonnegative `0 ∈ 𝒜` clause of Corollary 3.5, and
   recovery of Mistri–Pandey's unrestricted subsequence-sum inverse theorem (`α = 0`).

All declarations are isolated inside `namespace Papers.arxiv_1909_00194.Multiset`.

## Main declarations

* `Papers.arxiv_1909_00194.Multiset.subsumSetCompl_ofRepSeq_sub_two_of_rk_eq_one`,
  `Papers.arxiv_1909_00194.Multiset.subsumSetCompl_ofRepSeq_sub_two_of_rk_ge_two`,
  `Papers.arxiv_1909_00194.Multiset.eq_map_mul_posIntervalRepSeq_of_card_subsumSetGe_sub_two_eq`:
  base-case structure at `α = ∑ r_i - 2`.
* `Papers.arxiv_1909_00194.Multiset.eq_map_mul_posIntervalRepSeq_of_card_subsumSetGe_eq` and
  `Papers.arxiv_1909_00194.Multiset.exists_pos_map_mul_posIntervalRepSeq_of_card_subsumSetGe_eq`:
  positive inverse theorem (Theorem 3.2).
* `Papers.arxiv_1909_00194.Multiset.exists_counterexample_source_cor_3_6`,
  `Papers.arxiv_1909_00194.Multiset.not_source_cor_3_6`,
  `Papers.arxiv_1909_00194.Multiset.eq_map_mul_nonnegIntervalRepSeq_of_card_subsumSetGe_eq`:
  disproof at `α = ∑ r_i - 1` and repaired `a_1 = 0` inverse theorem (Corollary 3.4).
* `Papers.arxiv_1909_00194.Multiset.exists_pos_nsmul_Icc_one_of_card_subsumSetGe_const_mult_eq`,
  `Papers.arxiv_1909_00194.Multiset.exists_counterexample_source_cor_3_7_nonneg`,
  `Papers.arxiv_1909_00194.Multiset.not_source_cor_3_7_nonneg`,
  `Papers.arxiv_1909_00194.Multiset.exists_pos_nsmul_Icc_zero_of_card_subsumSetGe_const_mult_eq`:
  uniform-multiplicity inverse theorems (Corollary 3.5) and disproof + sharp repair of its
  nonnegative clause.
* `Multiset.exists_pos_nsmul_Icc_one_of_card_subsetSumSpan_const_mult_eq` and
  `Multiset.exists_pos_nsmul_Icc_zero_of_card_subsetSumSpan_const_mult_eq`:
  unrestricted `α = 0` inverse corollaries (Corollary 3.6).

## Source correspondence

From `main.tex` (`arXiv:1909.00194v1`):

* Theorem 3.2, Eq. `(3.11)`: `subsumSetCompl_ofRepSeq_sub_two_of_rk_eq_one`,
  `subsumSetCompl_ofRepSeq_sub_two_of_rk_ge_two`,
  `eq_map_mul_posIntervalRepSeq_of_card_subsumSetGe_sub_two_eq`,
  `eq_map_mul_posIntervalRepSeq_of_card_subsumSetGe_eq`,
  `exists_pos_map_mul_posIntervalRepSeq_of_card_subsumSetGe_eq`
* Corollary 3.4, Eq. `(3.12)`: `exists_counterexample_source_cor_3_6`,
  `not_source_cor_3_6`, `eq_map_mul_nonnegIntervalRepSeq_of_card_subsumSetGe_eq`,
  `exists_pos_map_mul_nonnegIntervalRepSeq_of_card_subsumSetGe_eq`
* Corollary 3.5: `exists_pos_nsmul_Icc_one_of_card_subsumSetGe_const_mult_eq`,
  `exists_counterexample_source_cor_3_7_nonneg`, `not_source_cor_3_7_nonneg`,
  `exists_pos_nsmul_Icc_zero_of_card_subsumSetGe_const_mult_eq`
* Corollary 3.6: `exists_pos_nsmul_Icc_one_of_card_subsetSumSpan_const_mult_eq`,
  `exists_pos_nsmul_Icc_zero_of_card_subsetSumSpan_const_mult_eq`,
  `subsequenceInverse_int_witness`

## Formalization notes

* **Corollary 3.4, Eq. `(3.12)` (`arXiv:1909.00194v1`)**:
  The preprint states Corollary 3.4 for `0 ≤ α ≤ ∑_{i=1}^k r_i - 1`, whereas at
  `α = ∑_{i=1}^k r_i - 1` (`m = k`), every sequence `0 = a_1 < a_2 < ⋯ < a_k` satisfies
  `|Σ_{∑ r_i - 1}(r̄, 𝒜)| = k = (k - 1)(r_k - (r_k - 1)) + 1`. At `k = 5, r̄ = (1, 1, 1, 1, 1),
  α = 4, m = 5`, `𝒜 = (0, 1, 2, 3, 5)_{(1,1,1,1,1)}` attains equality in Eq. `(3.12)` without
  being `d * [0, 4]_{r̄}` (`exists_counterexample_source_cor_3_6`, `not_source_cor_3_6`).
  Restricting to `0 ≤ α ≤ ∑_{i=1}^k r_i - 2` yields the sharp inverse theorem
  `eq_map_mul_nonnegIntervalRepSeq_of_card_subsumSetGe_eq`.
* **Corollary 3.5, second clause (`arXiv:1909.00194v1`)**:
  For `k ≥ 5` distinct nonnegative integers containing `0` each of multiplicity `r ≥ 1`,
  `0 ≤ α ≤ rk - 2`, and `(m - 1) r ≤ α < m r`, the preprint states that if
  `|Σ_α(r, 𝒜)| = r [k(k + 1)/2 - m(m + 1)/2] + (m - 1)(mr - α) + 1`, then
  `𝒜 = d * [0, k - 1]_r` for some positive integer `d` (propagating the `k(k + 1)/2 - m(m + 1)/2`
  expression from Eq. `(3.8)` instead of `(k - 1)k/2 - (m - 1)m/2`). At `k = 5, r = 1, α = 0,
  m = 1`, the non-progression set `𝒜 = {0, 1, 2, 4, 7}` has `#(subsumSetGe 0 𝒜) = 15 =
  1 * (15 - 1) + 0 + 1` yet is not `d * [0, 4]` for any `d : ℤ`
  (`exists_counterexample_source_cor_3_7_nonneg`, `not_source_cor_3_7_nonneg`). The intended
  inverse theorem with `r [((k - 1)k)/2 - ((m - 1)m)/2] + (m - 1)(mr - α) + 1` is proved in
  `exists_pos_nsmul_Icc_zero_of_card_subsumSetGe_const_mult_eq`.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_1909_00194

namespace Multiset

open _root_.Multiset

/-! ### Helper bridges between `ofRepSeq r a` and its support set `Finset.univ.image a` -/

section SupportBridges

private lemma val_image_le_ofRepSeq {k : ℕ} {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {a : Fin k → ℤ} (ha : StrictMono a) :
    (Finset.univ.image a).val ≤ ofRepSeq r a := by
  rw [le_iff_count]
  intro x
  by_cases hx : x ∈ Finset.univ.image a
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_val.mpr hx),
      count_ofRepSeq_of_injective ha.injective]
    exact hr i
  · rw [Multiset.count_eq_zero.mpr (by simpa [Finset.mem_val] using hx)]
    exact Nat.zero_le _

private lemma subsetSumLe_image_subset_subsumSetLe {k : ℕ} {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {a : Fin k → ℤ} (ha : StrictMono a) (m : ℕ) :
    Finset.subsetSumLe m (Finset.univ.image a) ⊆ subsumSetLe m (ofRepSeq r a) := by
  intro x hx
  obtain ⟨B, hBA, hBm, rfl⟩ := Finset.mem_subsetSumLe_iff.mp hx
  have hBval : B.val ≤ ofRepSeq r a :=
    (Finset.val_le_iff.mpr hBA).trans (val_image_le_ofRepSeq hr ha)
  exact mem_subsumSetLe_iff.mpr ⟨B.val, hBval, by simpa using hBm, by simp⟩

private lemma two_mul_last_mem_subsumSetLe_two {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hrk : 2 ≤ r ⟨k - 1, by omega⟩) (a : Fin k → ℤ) :
    2 * a ⟨k - 1, by omega⟩ ∈ subsumSetLe 2 (ofRepSeq r a) := by
  let idx : Fin k := ⟨k - 1, by omega⟩
  have hrep : Multiset.replicate 2 (a idx) ≤ ofRepSeq r a := by
    rw [le_iff_count]
    intro x
    rw [count_replicate]
    split_ifs with h
    · subst h
      calc 2 ≤ r idx := hrk
        _ ≤ ∑ i : Fin k with a i = a idx, r i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, rfl⟩)
        _ = (ofRepSeq r a).count (a idx) := (count_ofRepSeq r a (a idx)).symm
    · exact Nat.zero_le _
  refine mem_subsumSetLe_iff.mpr ⟨Multiset.replicate 2 (a idx), hrep, by simp, ?_⟩
  simp [idx, two_mul]

private lemma two_mul_last_notMem_subsetSumLe_two {k : ℕ} {a : Fin k → ℤ}
    (hpos : ∀ i, 0 < a i) (hmono : StrictMono a) (hk : 1 ≤ k) :
    2 * a ⟨k - 1, by omega⟩ ∉ Finset.subsetSumLe 2 (Finset.univ.image a) := by
  intro hx
  obtain ⟨B, hBA, hB2, hsum⟩ := Finset.mem_subsetSumLe_iff.mp hx
  let idx : Fin k := ⟨k - 1, by omega⟩
  have hB_le : ∀ b ∈ B, b ≤ a idx := by
    intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hBA hb)
    have hle : (i : ℕ) ≤ (idx : ℕ) := by dsimp [idx]; have := i.isLt; omega
    exact hmono.monotone (Fin.le_iff_val_le_val.mpr hle)
  rcases (by omega : #B = 0 ∨ #B = 1 ∨ #B = 2) with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum
    have := hpos idx; linarith
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.sum_singleton] at hsum
    have hb_le := hB_le b (Finset.mem_singleton_self b)
    have := hpos idx; linarith
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.sum_pair huv] at hsum
    have hu_le := hB_le u (Finset.mem_insert_self u {v})
    have hv_le := hB_le v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have hlt : u < a idx ∨ v < a idx := by
      by_contra! hall
      exact huv ((hu_le.antisymm hall.1).trans (hv_le.antisymm hall.2).symm)
    rcases hlt with hu_lt | hv_lt <;> linarith

private lemma card_subsumSetGe_sub_two_bound {k : ℕ} (hk : 4 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) :
    let m := if r ⟨k - 1, by omega⟩ = 1 then k - 1 else k
    (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
      (∑ i : Fin k with Fin.val i < m, ((i : ℤ) + 1) * (r i : ℤ)) +
      (m : ℤ) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (((∑ i, r i) - 2 : ℕ) : ℤ)) + 1 =
    if r ⟨k - 1, by omega⟩ = 1 then (2 * k : ℤ) else (2 * k + 1 : ℤ) := by
  intro m
  have hsum_ge4 : 4 ≤ ∑ i : Fin k, r i := by
    calc 4 ≤ k := hk
      _ = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, r i := Finset.sum_le_sum fun i _ ↦ hr i
  have hsub2 : (((∑ i, r i) - 2 : ℕ) : ℤ) = (∑ i, (r i : ℤ)) - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  by_cases hrk : r ⟨k - 1, by omega⟩ = 1
  · have hm : m = k - 1 := ite_eq_left hrk
    rw [ite_eq_left hrk, hm, hsub2]
    have hflt : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < k - 1) =
        Finset.univ.erase ⟨k - 1, by omega⟩ := by
      ext i
      have hi1 : Fin.val i < (k - 1) + 1 := by have := i.isLt; omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
        Fin.ext_iff]
      omega
    have hw : (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
        (∑ i : Fin k with Fin.val i < k - 1, ((i : ℤ) + 1) * (r i : ℤ)) =
        (((⟨k - 1, by omega⟩ : Fin k) : ℤ) + 1) * (r ⟨k - 1, by omega⟩ : ℤ) := by
      rw [hflt, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨k - 1, by omega⟩)]
      ring
    have hr_diff : (∑ i : Fin k with Fin.val i < k - 1, (r i : ℤ)) - ((∑ i, (r i : ℤ)) - 2) =
        2 - (r ⟨k - 1, by omega⟩ : ℤ) := by
      rw [hflt, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨k - 1, by omega⟩)]
      ring
    have hk_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hw, hr_diff, hrk, hk_cast]
    push_cast
    ring
  · have hm : m = k := ite_eq_right hrk
    rw [ite_eq_right hrk, hm, hsub2]
    have hflt : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < k) = Finset.univ := by
      ext i; simp
    rw [hflt]
    ring

private lemma strictMono_image_eq_posInterval_iff {k : ℕ} {a : Fin k → ℤ}
    (ha : StrictMono a) {c : ℤ} (hc : 0 < c) :
    Finset.univ.image a = (Finset.Icc 1 k).image (· • c) ↔
      ∀ i : Fin k, a i = c * ((i : ℤ) + 1) := by
  have hIcc : (Finset.Icc 1 k).image (· • c) =
      Finset.univ.image (fun i : Fin k ↦ c * ((i : ℤ) + 1)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_univ, true_and, nsmul_eq_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, ⟨hn1, hnk⟩, rfl⟩
      exact ⟨⟨n - 1, by omega⟩, by dsimp; rw [Nat.cast_sub hn1]; push_cast; ring⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(i : ℕ) + 1, ⟨by omega, by have := i.isLt; omega⟩, by push_cast; ring⟩
  rw [hIcc]
  refine ⟨fun himg ↦ fun i ↦ ?_, fun h ↦ congr_arg (Finset.univ.image) (funext h)⟩
  have hb : StrictMono (fun j : Fin k ↦ c * ((j : ℤ) + 1)) := fun i j hij ↦
    mul_lt_mul_of_pos_left (by exact_mod_cast Nat.add_lt_add_right hij 1) hc
  have hmem : a i ∈ Finset.univ.image (fun j : Fin k ↦ c * ((j : ℤ) + 1)) :=
    himg ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)
  obtain ⟨j, -, hij⟩ := Finset.mem_image.mp hmem
  have hlt_card : ∀ (f : Fin k → ℤ), StrictMono f → ∀ idx : Fin k,
      #((Finset.univ.image f).filter (· < f idx)) = (idx : ℕ) := fun f hf idx ↦ by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
    have hflt : (Finset.univ.filter fun u : Fin k ↦ f u < f idx) = Finset.Iio idx := by
      ext u; simp [hf.lt_iff_lt]
    rw [hflt, Fin.card_Iio]
  have hidx : (i : ℕ) = (j : ℕ) := by rw [← hlt_card a ha i, himg, ← hij, hlt_card _ hb j]
  exact congr_arg (fun j : Fin k ↦ c * ((j : ℤ) + 1)) (Fin.ext hidx) ▸ hij.symm

private lemma subsumSetCompl_sub_two_eq_subsumSetLe_two {k : ℕ} (hk : 4 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) (a : Fin k → ℤ) :
    subsumSetCompl ((∑ i, r i) - 2) (ofRepSeq r a) = subsumSetLe 2 (ofRepSeq r a) := by
  have hsum_ge4 : 4 ≤ ∑ i : Fin k, r i := by
    calc 4 ≤ k := hk
      _ = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, r i := Finset.sum_le_sum fun i _ ↦ hr i
  rw [subsumSetCompl_eq_subsumSetLe (by rw [card_ofRepSeq]; omega), card_ofRepSeq,
    show (∑ i, r i) - ((∑ i, r i) - 2) = 2 by omega]

private lemma two_mul_le_card_image_subsetSumLe_two {k : ℕ} (hk : 4 ≤ k)
    {a : Fin k → ℤ} (hpos : ∀ i, 0 < a i) (hmono : StrictMono a) :
    2 * k ≤ #(Finset.subsetSumLe 2 (Finset.univ.image a)) := by
  let A := Finset.univ.image a
  change 2 * k ≤ #(Finset.subsetSumLe 2 A)
  have hA_card : #A = k := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]
  have hA_pos : ∀ x ∈ A, 0 < x := by
    intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hpos i
  have hdir := Finset.card_subsetSumGe_ge_of_pos hA_pos (by omega : k - 2 ≤ #A)
  have hcompl_A := Finset.card_subsetSumGe_eq_card_subsetSumLe (A := A) (by omega : k - 2 ≤ #A)
  rw [hA_card, show k - (k - 2) = 2 by omega] at hcompl_A
  have htri : k * (k + 1) / 2 - (k - 2) * (k - 2 + 1) / 2 + 1 = 2 * k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have h1 : (m + 2) * (m + 3) = m * (m + 1) + 2 * (2 * m + 3) := by ring
    rw [Nat.add_sub_cancel, show m + 2 + 1 = m + 3 by omega, h1,
      Nat.add_mul_div_left _ _ (by positivity)]
    omega
  rw [hA_card, htri] at hdir
  omega

private lemma card_image_univ_eq {k : ℕ} {a : Fin k → ℤ} (hmono : StrictMono a) :
    #(Finset.univ.image a) = k := by
  rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]

private lemma pos_of_mem_image_univ {k : ℕ} {a : Fin k → ℤ} (hpos : ∀ i, 0 < a i)
    {x : ℤ} (hx : x ∈ Finset.univ.image a) : 0 < x := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  exact hpos i

end SupportBridges

/-! ### Theorem 3.2: Inverse theorem for positive sequences -/

section PositiveInverse

/-- Base case of Theorem 3.2 at `α = ∑ r_i - 2` when `r_k = 1`: equality
`#(subsumSetGe ((∑ i, r i) - 2) (ofRepSeq r a)) = 2 * k` forces `𝒜 = a_0 * [1, k]_{r̄}` and
explicitly decomposes `Σ^{∑ r_i - 2}(𝒜)` into the `2k`-element union from `main.tex` line 594. -/
theorem subsumSetCompl_ofRepSeq_sub_two_of_rk_eq_one {k : ℕ} (hk : 4 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {a : Fin k → ℤ} (hpos : ∀ i, 0 < a i) (hmono : StrictMono a)
    (heq : #(subsumSetGe ((∑ i, r i) - 2) (ofRepSeq r a)) = 2 * k) :
    subsumSetCompl ((∑ i, r i) - 2) (ofRepSeq r a) =
      ({0, a ⟨0, by omega⟩, a ⟨1, by omega⟩} : Finset ℤ) ∪
        (Finset.univ.biUnion fun i : Fin (k - 2) ↦
          ({a ⟨i, by omega⟩ + a ⟨(i : ℕ) + 1, by omega⟩,
            a ⟨i, by omega⟩ + a ⟨(i : ℕ) + 2, by omega⟩} : Finset ℤ)) ∪
        {a ⟨k - 2, by omega⟩ + a ⟨k - 1, by omega⟩} := by
  let A := Finset.univ.image a
  have hA_card : #A = k := card_image_univ_eq hmono
  have hA_pos : ∀ x ∈ A, 0 < x := fun _ hx ↦ pos_of_mem_image_univ hpos hx
  have hcompl_card : #(subsumSetCompl ((∑ i, r i) - 2) (ofRepSeq r a)) = 2 * k := by
    rwa [← card_subsumSetGe_eq_card_subsumSetCompl]
  have hle2_eq := subsumSetCompl_sub_two_eq_subsumSetLe_two hk hr a
  have hsub : Finset.subsetSumLe 2 A ⊆ subsumSetLe 2 (ofRepSeq r a) :=
    subsetSumLe_image_subset_subsumSetLe hr hmono 2
  have hA_low : 2 * k ≤ #(Finset.subsetSumLe 2 A) :=
    two_mul_le_card_image_subsetSumLe_two hk hpos hmono
  have hle2_card : #(subsumSetLe 2 (ofRepSeq r a)) = 2 * k := by rwa [← hle2_eq]
  have hA_eq : Finset.subsetSumLe 2 A = subsumSetLe 2 (ofRepSeq r a) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hA_ge_card : #(Finset.subsetSumGe (k - 2) A) = 2 * k := by
    rw [Finset.card_subsetSumGe_eq_card_subsetSumLe (by omega : k - 2 ≤ #A), hA_card,
      show k - (k - 2) = 2 by omega, hA_eq, hle2_card]
  have hu := Finset.orderEmbOfFin_unique hA_card
    (fun i : Fin k ↦ Finset.mem_image_of_mem a (Finset.mem_univ i)) hmono
  have hunion := Papers.arxiv_1909_00194.Finset.subsetSumCompl_sub_two_eq_union
    hk hA_card hA_pos hA_ge_card
  dsimp only at hunion
  rw [← hu, Finset.subsetSumCompl_eq_subsetSumLe (by omega : k - 2 ≤ #A), hA_card,
    show k - (k - 2) = 2 by omega, hA_eq, ← hle2_eq] at hunion
  exact hunion

/-- Base case of Theorem 3.2 at `α = ∑ r_i - 2` when `r_k ≥ 2`: equality
`#(subsumSetGe ((∑ i, r i) - 2) (ofRepSeq r a)) = 2 * k + 1` explicitly decomposes
`Σ^{∑ r_i - 2}(𝒜)` into the `(2k + 1)`-element union from `main.tex` line 598. -/
theorem subsumSetCompl_ofRepSeq_sub_two_of_rk_ge_two {k : ℕ} (hk : 4 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) (hrk : 2 ≤ r ⟨k - 1, by omega⟩)
    {a : Fin k → ℤ} (hpos : ∀ i, 0 < a i) (hmono : StrictMono a)
    (heq : #(subsumSetGe ((∑ i, r i) - 2) (ofRepSeq r a)) = 2 * k + 1) :
    subsumSetCompl ((∑ i, r i) - 2) (ofRepSeq r a) =
      ({0, a ⟨0, by omega⟩, a ⟨1, by omega⟩} : Finset ℤ) ∪
        (Finset.univ.biUnion fun i : Fin (k - 2) ↦
          ({a ⟨i, by omega⟩ + a ⟨(i : ℕ) + 1, by omega⟩,
            a ⟨i, by omega⟩ + a ⟨(i : ℕ) + 2, by omega⟩} : Finset ℤ)) ∪
        {a ⟨k - 2, by omega⟩ + a ⟨k - 1, by omega⟩, 2 * a ⟨k - 1, by omega⟩} := by
  let A := Finset.univ.image a
  have hA_card : #A = k := card_image_univ_eq hmono
  have hA_pos : ∀ x ∈ A, 0 < x := fun _ hx ↦ pos_of_mem_image_univ hpos hx
  have hcompl_card : #(subsumSetCompl ((∑ i, r i) - 2) (ofRepSeq r a)) = 2 * k + 1 := by
    rwa [← card_subsumSetGe_eq_card_subsumSetCompl]
  have hle2_eq := subsumSetCompl_sub_two_eq_subsumSetLe_two hk hr a
  have hsub_ins : insert (2 * a ⟨k - 1, by omega⟩) (Finset.subsetSumLe 2 A) ⊆
      subsumSetLe 2 (ofRepSeq r a) := by
    rw [Finset.insert_subset_iff]
    exact ⟨two_mul_last_mem_subsumSetLe_two (by omega) hrk a,
      subsetSumLe_image_subset_subsumSetLe hr hmono 2⟩
  have hnotMem : 2 * a ⟨k - 1, by omega⟩ ∉ Finset.subsetSumLe 2 A :=
    two_mul_last_notMem_subsetSumLe_two hpos hmono (by omega)
  have hA_low : 2 * k ≤ #(Finset.subsetSumLe 2 A) :=
    two_mul_le_card_image_subsetSumLe_two hk hpos hmono
  have hins_card : #(insert (2 * a ⟨k - 1, by omega⟩) (Finset.subsetSumLe 2 A)) =
      #(Finset.subsetSumLe 2 A) + 1 := Finset.card_insert_of_notMem hnotMem
  have hle2_card : #(subsumSetLe 2 (ofRepSeq r a)) = 2 * k + 1 := by rwa [← hle2_eq]
  have hcard_le : #(Finset.subsetSumLe 2 A) + 1 ≤ 2 * k + 1 := by
    rw [← hins_card, ← hle2_card]; exact Finset.card_le_card hsub_ins
  have hA_card_eq : #(Finset.subsetSumLe 2 A) = 2 * k := by omega
  have hA_ge_card : #(Finset.subsetSumGe (k - 2) A) = 2 * k := by
    rw [Finset.card_subsetSumGe_eq_card_subsetSumLe (by omega : k - 2 ≤ #A), hA_card,
      show k - (k - 2) = 2 by omega, hA_card_eq]
  have hu := Finset.orderEmbOfFin_unique hA_card
    (fun i : Fin k ↦ Finset.mem_image_of_mem a (Finset.mem_univ i)) hmono
  have hunion := Papers.arxiv_1909_00194.Finset.subsetSumCompl_sub_two_eq_union
    hk hA_card hA_pos hA_ge_card
  dsimp only at hunion
  rw [← hu, Finset.subsetSumCompl_eq_subsetSumLe (by omega : k - 2 ≤ #A), hA_card,
    show k - (k - 2) = 2 by omega] at hunion
  have hcompl_eq_ins : subsumSetCompl ((∑ i, r i) - 2) (ofRepSeq r a) =
      insert (2 * a ⟨k - 1, by omega⟩) (Finset.subsetSumLe 2 A) := by
    rw [hle2_eq]
    exact (Finset.eq_of_subset_of_card_le hsub_ins (by rw [hins_card, hle2_card]; omega)).symm
  rw [hcompl_eq_ins, hunion, ← Finset.union_insert]
  congr 1
  exact Finset.pair_comm _ _

/-- Base case of Theorem 3.2 at `α = ∑ r_i - 2`: attaining the lower bound forces
`ofRepSeq r a = (posIntervalRepSeq r).map (a 0 * ·)`. -/
theorem eq_map_mul_posIntervalRepSeq_of_card_subsumSetGe_sub_two_eq {k : ℕ} (hk : 4 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {a : Fin k → ℤ} (hpos : ∀ i, 0 < a i) (hmono : StrictMono a)
    (heq : (#(subsumSetGe ((∑ i, r i) - 2) (ofRepSeq r a)) : ℤ) =
      if r ⟨k - 1, by omega⟩ = 1 then (2 * k : ℤ) else (2 * k + 1 : ℤ)) :
    ofRepSeq r a = (posIntervalRepSeq r).map (a ⟨0, by omega⟩ * ·) := by
  let A := Finset.univ.image a
  have hA_card : #A = k := card_image_univ_eq hmono
  have hA_pos : ∀ x ∈ A, 0 < x := fun _ hx ↦ pos_of_mem_image_univ hpos hx
  have hle2_eq := subsumSetCompl_sub_two_eq_subsumSetLe_two hk hr a
  have htri : k * (k + 1) / 2 - (k - 2) * (k - 2 + 1) / 2 + 1 = 2 * k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have h1 : (m + 2) * (m + 3) = m * (m + 1) + 2 * (2 * m + 3) := by ring
    rw [Nat.add_sub_cancel, show m + 2 + 1 = m + 3 by omega, h1,
      Nat.add_mul_div_left _ _ (by positivity)]
    omega
  have hA_low : 2 * k ≤ #(Finset.subsetSumLe 2 A) :=
    two_mul_le_card_image_subsetSumLe_two hk hpos hmono
  have hA_ge_card : #(Finset.subsetSumGe (k - 2) A) = 2 * k := by
    by_cases hrk : r ⟨k - 1, by omega⟩ = 1
    · rw [ite_eq_left hrk] at heq
      have h2k : #(subsumSetLe 2 (ofRepSeq r a)) = 2 * k := by
        rw [← hle2_eq, ← card_subsumSetGe_eq_card_subsumSetCompl]; exact_mod_cast heq
      have hupp : #(Finset.subsetSumLe 2 A) ≤ 2 * k :=
        (Finset.card_le_card (subsetSumLe_image_subset_subsumSetLe hr hmono 2)).trans_eq h2k
      rw [Finset.card_subsetSumGe_eq_card_subsetSumLe (by omega : k - 2 ≤ #A), hA_card,
        show k - (k - 2) = 2 by omega]
      omega
    · rw [ite_eq_right hrk] at heq
      have h2k1 : #(subsumSetLe 2 (ofRepSeq r a)) = 2 * k + 1 := by
        rw [← hle2_eq, ← card_subsumSetGe_eq_card_subsumSetCompl]; exact_mod_cast heq
      have hsub_ins : insert (2 * a ⟨k - 1, by omega⟩) (Finset.subsetSumLe 2 A) ⊆
          subsumSetLe 2 (ofRepSeq r a) := by
        rw [Finset.insert_subset_iff]
        exact ⟨two_mul_last_mem_subsumSetLe_two (by omega)
            (by have := hr ⟨k - 1, by omega⟩; omega) a,
          subsetSumLe_image_subset_subsumSetLe hr hmono 2⟩
      have hnotMem := two_mul_last_notMem_subsetSumLe_two hpos hmono (by omega)
      have hupp : #(Finset.subsetSumLe 2 A) + 1 ≤ 2 * k + 1 := by
        rw [← Finset.card_insert_of_notMem hnotMem, ← h2k1]; exact Finset.card_le_card hsub_ins
      rw [Finset.card_subsetSumGe_eq_card_subsetSumLe (by omega : k - 2 ≤ #A), hA_card,
        show k - (k - 2) = 2 by omega]
      omega
  have hA_prog := Finset.eq_image_nsmul_Icc_of_card_subsetSumGe_eq (A := A) (α := k - 2)
    (by omega) hA_pos (by omega) (by rw [hA_card, htri, hA_ge_card])
  have hmin_eq : A.min' (Finset.card_pos.mp (by omega)) = a ⟨0, by omega⟩ := by
    refine le_antisymm (Finset.min'_le A _ (Finset.mem_image_of_mem a (Finset.mem_univ _))) ?_
    refine Finset.le_min' A _ _ fun x hx ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hmono.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  simp only [hA_card, hmin_eq] at hA_prog
  rw [ofRepSeq_eq_map_mul_posIntervalRepSeq_iff hmono hr (hpos ⟨0, by omega⟩)]
  exact (strictMono_image_eq_posInterval_iff hmono (hpos ⟨0, by omega⟩)).mp hA_prog

/-- **Theorem 3.2 (Eq. `(3.11)`)**: Let `k ≥ 4`, `r_i ≥ 1`, `0 ≤ α ≤ ∑ r_i - 2`, and
`m ∈ [1, k]` with `∑_{i + 1 < m} r_i ≤ α < ∑_{i < m} r_i`. If `0 < a_1 < ⋯ < a_k` and
`#(subsumSetGe α (ofRepSeq r a))` attains the direct lower bound of Theorem 3.1, then
`ofRepSeq r a = (posIntervalRepSeq r).map (a 0 * ·)`. -/
theorem eq_map_mul_posIntervalRepSeq_of_card_subsumSetGe_eq {k : ℕ} (hk : 4 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α m : ℕ} (hα : α ≤ (∑ i, r i) - 2) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hlo : (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α)
    (hhi : α < ∑ i : Fin k with Fin.val i < m, r i)
    {a : Fin k → ℤ} (hpos : ∀ i, 0 < a i) (hmono : StrictMono a)
    (heq : (#(subsumSetGe α (ofRepSeq r a)) : ℤ) =
      (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
        (∑ i : Fin k with Fin.val i < m, ((i : ℤ) + 1) * (r i : ℤ)) +
        (m : ℤ) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1) :
    ofRepSeq r a = (posIntervalRepSeq r).map (a ⟨0, by omega⟩ * ·) := by
  have hsum_ge4 : 4 ≤ ∑ i : Fin k, r i := by
    calc 4 ≤ k := hk
      _ = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, r i := Finset.sum_le_sum fun i _ ↦ hr i
  suffices hind : ∀ d : ℕ, ∀ β : ℕ, β + d = (∑ i, r i) - 2 →
      ∀ n : ℕ, 1 ≤ n → n ≤ k →
        (∑ i : Fin k with Fin.val i + 1 < n, r i) ≤ β →
        β < ∑ i : Fin k with Fin.val i < n, r i →
        (#(subsumSetGe β (ofRepSeq r a)) : ℤ) =
          (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
            (∑ i : Fin k with Fin.val i < n, ((i : ℤ) + 1) * (r i : ℤ)) +
            (n : ℤ) * ((∑ i : Fin k with Fin.val i < n, (r i : ℤ)) - (β : ℤ)) + 1 →
        ofRepSeq r a = (posIntervalRepSeq r).map (a ⟨0, by omega⟩ * ·) from
    hind ((∑ i, r i) - 2 - α) α (by omega) m hm1 hmk hlo hhi heq
  intro d
  induction d with
  | zero =>
    intro β hβ n hn1 hnk hlo' hhi' heq'
    have hβ_eq : β = (∑ i, r i) - 2 := by omega
    subst hβ_eq
    let m₀ := if r ⟨k - 1, by omega⟩ = 1 then k - 1 else k
    have hlo₀ : (∑ i : Fin k with Fin.val i + 1 < m₀, r i) ≤ (∑ i, r i) - 2 := by
      dsimp [m₀]
      split_ifs with hrk
      · let idx1 : Fin k := ⟨k - 1, by omega⟩
        let idx2 : Fin k := ⟨k - 2, by omega⟩
        have hflt : (Finset.univ.filter fun i : Fin k ↦ Fin.val i + 1 < k - 1) =
            (Finset.univ.erase idx1).erase idx2 := by
          ext i
          have hi2 : Fin.val i < (k - 2) + 2 := by have := i.isLt; omega
          have hk12 : (k - 2) + 1 = k - 1 := by omega
          dsimp only [idx1, idx2]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
            ne_eq, Fin.ext_iff]
          omega
        have hmem2 : idx2 ∈ Finset.univ.erase idx1 :=
          Finset.mem_erase.mpr ⟨by simp [idx1, idx2, Fin.ext_iff]; omega, Finset.mem_univ idx2⟩
        have hsplit2 := Finset.add_sum_erase (Finset.univ.erase idx1) r hmem2
        have hsplit1 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ idx1)
        have hr2 := hr idx2
        rw [hflt]
        dsimp only [idx1, idx2] at hsplit1 hsplit2 hr2 ⊢
        omega
      · let idx1 : Fin k := ⟨k - 1, by omega⟩
        have hflt : (Finset.univ.filter fun i : Fin k ↦ Fin.val i + 1 < k) =
            Finset.univ.erase idx1 := by
          ext i
          have hi1 : Fin.val i < (k - 1) + 1 := by have := i.isLt; omega
          dsimp only [idx1]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
            ne_eq, Fin.ext_iff]
          omega
        have hsplit1 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ idx1)
        have hr1 := hr idx1
        rw [hflt]
        dsimp only [idx1] at hsplit1 hr1 ⊢
        omega
    have hhi₀ : (∑ i, r i) - 2 < ∑ i : Fin k with Fin.val i < m₀, r i := by
      dsimp [m₀]
      split_ifs with hrk
      · let idx1 : Fin k := ⟨k - 1, by omega⟩
        have hflt : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < k - 1) =
            Finset.univ.erase idx1 := by
          ext i
          have hi1 : Fin.val i < (k - 1) + 1 := by have := i.isLt; omega
          dsimp only [idx1]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
            ne_eq, Fin.ext_iff]
          omega
        have hsplit1 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ idx1)
        rw [hflt]
        dsimp only [idx1] at hsplit1 ⊢
        omega
      · have hflt : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < k) = Finset.univ := by
          ext i; simp
        rw [hflt]; omega
    have hn_eq : n = m₀ := eq_of_mem_interval hlo' hhi' hlo₀ hhi₀
    rw [hn_eq, card_subsumSetGe_sub_two_bound hk hr] at heq'
    exact eq_map_mul_posIntervalRepSeq_of_card_subsumSetGe_sub_two_eq hk hr hpos hmono heq'
  | succ d ih =>
    intro β hβ n hn1 hnk hlo' hhi' heq'
    by_cases hlt_succ : β + 1 < ∑ i : Fin k with Fin.val i < n, r i
    · have hstep := card_subsumSetGe_add_le_pred_of_lt hpos hmono hr hn1 hnk
        (by omega : (∑ i : Fin k with Fin.val i + 1 < n, r i) < β + 1) hlt_succ
      simp only [Nat.add_sub_cancel] at hstep
      have hstep_z : (#(subsumSetGe (β + 1) (ofRepSeq r a)) : ℤ) + (n : ℤ) ≤
          (#(subsumSetGe β (ofRepSeq r a)) : ℤ) := by exact_mod_cast hstep
      have hdir := le_card_subsumSetGe_of_pos_of_mem_interval hpos hmono hr hn1 hnk
        (by omega : (∑ i : Fin k with Fin.val i + 1 < n, r i) ≤ β + 1) hlt_succ
      have heq_succ : (#(subsumSetGe (β + 1) (ofRepSeq r a)) : ℤ) =
          (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
            (∑ i : Fin k with Fin.val i < n, ((i : ℤ) + 1) * (r i : ℤ)) +
            (n : ℤ) * ((∑ i : Fin k with Fin.val i < n, (r i : ℤ)) - ((β + 1 : ℕ) : ℤ)) + 1 := by
        push_cast at hdir ⊢
        linarith
      exact ih (β + 1) (by omega) n hn1 hnk (by omega) hlt_succ heq_succ
    · have heq_succ : β + 1 = ∑ i : Fin k with Fin.val i < n, r i := by omega
      have hnk_lt : n < k := by
        by_contra hge
        have hflt : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < k) = Finset.univ := by
          ext i; simp
        rw [show n = k by omega, hflt] at heq_succ
        omega
      have hflt_n1 : (Finset.univ.filter fun i : Fin k ↦ Fin.val i + 1 < n + 1) =
          (Finset.univ.filter fun i : Fin k ↦ Fin.val i < n) := by ext i; simp
      have hlo_n1 : (∑ i : Fin k with Fin.val i + 1 < n + 1, r i) = β + 1 := by
        rw [hflt_n1, heq_succ]
      have hhi_n1 : β + 1 < ∑ i : Fin k with Fin.val i < n + 1, r i := by
        have hsub : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < n) ⊆
            (Finset.univ.filter fun i : Fin k ↦ Fin.val i < n + 1) := fun i hi ↦ by
          rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
        have hmem : (⟨n, hnk_lt⟩ : Fin k) ∈
            (Finset.univ.filter fun i : Fin k ↦ Fin.val i < n + 1) \
              (Finset.univ.filter fun i : Fin k ↦ Fin.val i < n) := by simp
        have hsum_lt : (∑ i : Fin k with Fin.val i < n, r i) <
            ∑ i : Fin k with Fin.val i < n + 1, r i := by
          rw [← Finset.sum_sdiff hsub]
          have hrn : 0 < r ⟨n, hnk_lt⟩ := hr _
          have hpos_sdiff : 0 < ∑ i ∈ (Finset.univ.filter fun i : Fin k ↦ Fin.val i < n + 1) \
              (Finset.univ.filter fun i : Fin k ↦ Fin.val i < n), r i :=
            Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨⟨n, hnk_lt⟩, hmem, hrn⟩
          omega
        omega
      have hstep := card_subsumSetGe_add_pred_le_pred_of_eq hpos hmono hr
        (by omega : 2 ≤ n + 1) hnk_lt hlo_n1.symm
      simp only [Nat.add_sub_cancel] at hstep
      have hstep_z : (#(subsumSetGe (β + 1) (ofRepSeq r a)) : ℤ) + (n : ℤ) ≤
          (#(subsumSetGe β (ofRepSeq r a)) : ℤ) := by exact_mod_cast hstep
      have hdir := le_card_subsumSetGe_of_pos_of_mem_interval hpos hmono hr
        (by omega : 1 ≤ n + 1) hnk_lt hlo_n1.le hhi_n1
      have hflt_w : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < n + 1) =
          insert ⟨n, hnk_lt⟩ (Finset.univ.filter fun i : Fin k ↦ Fin.val i < n) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : (⟨n, hnk_lt⟩ : Fin k) ∉
          Finset.univ.filter (fun i : Fin k ↦ Fin.val i < n) := by simp
      have hw1 : (∑ i : Fin k with Fin.val i < n + 1, ((i : ℤ) + 1) * (r i : ℤ)) =
          ((n : ℤ) + 1) * (r ⟨n, hnk_lt⟩ : ℤ) +
            ∑ i : Fin k with Fin.val i < n, ((i : ℤ) + 1) * (r i : ℤ) := by
        rw [hflt_w, Finset.sum_insert hnotmem]
      have hw2 : (∑ i : Fin k with Fin.val i < n + 1, (r i : ℤ)) =
          (r ⟨n, hnk_lt⟩ : ℤ) + ∑ i : Fin k with Fin.val i < n, (r i : ℤ) := by
        rw [hflt_w, Finset.sum_insert hnotmem]
      have heq_succ_z : ((β + 1 : ℕ) : ℤ) = ∑ i : Fin k with Fin.val i < n, (r i : ℤ) := by
        exact_mod_cast heq_succ
      have hS_sub : (∑ i : Fin k with Fin.val i < n, (r i : ℤ)) - (β : ℤ) = 1 := by
        push_cast at heq_succ_z
        linarith
      have h_rhs_eq :
          (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
            (∑ i : Fin k with Fin.val i < n + 1, ((i : ℤ) + 1) * (r i : ℤ)) +
            ((n + 1 : ℕ) : ℤ) * ((∑ i : Fin k with Fin.val i < n + 1, (r i : ℤ)) -
              ((β + 1 : ℕ) : ℤ)) + 1 + (n : ℤ) =
          (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
            (∑ i : Fin k with Fin.val i < n, ((i : ℤ) + 1) * (r i : ℤ)) +
            (n : ℤ) * ((∑ i : Fin k with Fin.val i < n, (r i : ℤ)) - (β : ℤ)) + 1 := by
        rw [hw1, hw2, heq_succ_z, hS_sub]
        push_cast
        ring
      have hsucc_eq : (#(subsumSetGe (β + 1) (ofRepSeq r a)) : ℤ) =
          (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
            (∑ i : Fin k with Fin.val i < n + 1, ((i : ℤ) + 1) * (r i : ℤ)) +
            ((n + 1 : ℕ) : ℤ) * ((∑ i : Fin k with Fin.val i < n + 1, (r i : ℤ)) -
              ((β + 1 : ℕ) : ℤ)) + 1 := by
        linarith
      exact ih (β + 1) (by omega) (n + 1) (by omega) hnk_lt hlo_n1.le hhi_n1 hsucc_eq

/-- Existential form of Theorem 3.2. -/
theorem exists_pos_map_mul_posIntervalRepSeq_of_card_subsumSetGe_eq {k : ℕ} (hk : 4 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α m : ℕ} (hα : α ≤ (∑ i, r i) - 2) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hlo : (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α)
    (hhi : α < ∑ i : Fin k with Fin.val i < m, r i)
    {a : Fin k → ℤ} (hpos : ∀ i, 0 < a i) (hmono : StrictMono a)
    (heq : (#(subsumSetGe α (ofRepSeq r a)) : ℤ) =
      (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
        (∑ i : Fin k with Fin.val i < m, ((i : ℤ) + 1) * (r i : ℤ)) +
        (m : ℤ) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1) :
    ∃ d : ℤ, 0 < d ∧ ofRepSeq r a = (posIntervalRepSeq r).map (d * ·) :=
  ⟨a ⟨0, by omega⟩, hpos _,
    eq_map_mul_posIntervalRepSeq_of_card_subsumSetGe_eq hk hr hα hm1 hmk hlo hhi hpos hmono heq⟩

end PositiveInverse

/-! ### Corollary 3.4: Nonnegative sequences starting at `0` -/

section NonnegInverse

/-- Counterexample to the printed boundary hypothesis of Corollary 3.4 (`arXiv:1909.00194v1`):
at `k = 5`, `r̄ = (1, 1, 1, 1, 1)`, `α = 4 = ∑ r_i - 1`, `m = 5`, the non-progression sequence
`𝒜 = (0, 1, 2, 3, 5)_{(1,1,1,1,1)}` satisfies `#(subsumSetGe 4 𝒜) = 5` (equality in
Eq. `(3.12)`), yet `𝒜` is not of the form `d * [0, 4]_{r̄}` for any `d > 0`. -/
theorem exists_counterexample_source_cor_3_6 :
    ∃ (k : ℕ) (r : Fin k → ℕ) (α m : ℕ) (a : Fin k → ℤ),
      ∃ (hk : 5 ≤ k), (∀ i, 1 ≤ r i) ∧ α ≤ (∑ i, r i) - 1 ∧ 1 ≤ m ∧ m ≤ k ∧
        (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α ∧
        α < (∑ i : Fin k with Fin.val i < m, r i) ∧
        a ⟨0, by omega⟩ = 0 ∧ StrictMono a ∧
        (#(subsumSetGe α (ofRepSeq r a)) : ℤ) =
          (∑ i : Fin k, (i : ℤ) * (r i : ℤ)) -
            (∑ i : Fin k with Fin.val i < m, (i : ℤ) * (r i : ℤ)) +
            ((m : ℤ) - 1) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1 ∧
        ∀ d : ℤ, 0 < d → ofRepSeq r a ≠ (nonnegIntervalRepSeq r).map (d * ·) := by
  refine ⟨5, ![1, 1, 1, 1, 1], 4, 5, ![0, 1, 2, 3, 5], by decide,
    fun i ↦ by fin_cases i <;> decide, by simp [Fin.sum_univ_five], by decide, by decide,
    by decide, by decide, by decide, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, ?_,
    fun d hd heq ↦ ?_⟩
  · have h1 :
        #(subsumSetGe 4 (ofRepSeq (![1, 1, 1, 1, 1] : Fin 5 → ℕ) (![0, 1, 2, 3, 5] : Fin 5 → ℤ))) =
          5 := by
      have hset :
          subsumSetGe 4 (ofRepSeq (![1, 1, 1, 1, 1] : Fin 5 → ℕ) (![0, 1, 2, 3, 5] : Fin 5 → ℤ)) =
            {6, 8, 9, 10, 11} := by decide
      rw [hset]; decide
    rw [h1]
    decide
  · have h1 : (1 : ℤ) ∈ ofRepSeq (![1, 1, 1, 1, 1] : Fin 5 → ℕ) (![0, 1, 2, 3, 5] : Fin 5 → ℤ) := by
      decide
    rw [heq, Multiset.mem_map] at h1
    obtain ⟨y, hy, hdy⟩ := h1
    have hd1 : d = 1 := Int.eq_one_of_mul_eq_one_right hd.le hdy
    subst hd1
    have h5 : (5 : ℤ) ∈ ofRepSeq (![1, 1, 1, 1, 1] : Fin 5 → ℕ) (![0, 1, 2, 3, 5] : Fin 5 → ℤ) := by
      decide
    rw [heq, Multiset.mem_map] at h5
    obtain ⟨z, hz, hdz⟩ := h5
    rw [nonnegIntervalRepSeq_def, mem_ofRepSeq_iff] at hz
    obtain ⟨i, -, rfl⟩ := hz
    have := i.isLt
    omega

/-- Negation of the printed `0 ≤ α ≤ ∑ r_i - 1` statement of Corollary 3.4 in
`arXiv:1909.00194v1`. -/
theorem not_source_cor_3_6 :
    ¬ ∀ (k : ℕ) (r : Fin k → ℕ) (α m : ℕ) (a : Fin k → ℤ) (hk : 5 ≤ k),
      (∀ i, 1 ≤ r i) → α ≤ (∑ i, r i) - 1 → 1 ≤ m → m ≤ k →
        (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α →
        α < (∑ i : Fin k with Fin.val i < m, r i) →
        a ⟨0, by omega⟩ = 0 → StrictMono a →
        (#(subsumSetGe α (ofRepSeq r a)) : ℤ) =
          (∑ i : Fin k, (i : ℤ) * (r i : ℤ)) -
            (∑ i : Fin k with Fin.val i < m, (i : ℤ) * (r i : ℤ)) +
            ((m : ℤ) - 1) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1 →
        ∃ d : ℤ, 0 < d ∧ ofRepSeq r a = (nonnegIntervalRepSeq r).map (d * ·) := by
  intro hall
  obtain ⟨k, r, α, m, a, hk, hr, hα, hm1, hmk, hlo, hhi, ha0, hmono, heq, hnot⟩ :=
    exists_counterexample_source_cor_3_6
  obtain ⟨d, hd, hrep⟩ := hall k r α m a hk hr hα hm1 hmk hlo hhi ha0 hmono heq
  exact hnot d hd hrep

/-- **Repaired Corollary 3.4 (Eq. `(3.12)`)**: Let `k ≥ 5`, `r_i ≥ 1`,
`0 ≤ α ≤ ∑ r_i - 2`, and `m ∈ [1, k]` with `∑_{i + 1 < m} r_i ≤ α < ∑_{i < m} r_i`. If
`0 = a_1 < a_2 < ⋯ < a_k` and `#(subsumSetGe α (ofRepSeq r a))` attains the lower bound of
Corollary 3.1, then `ofRepSeq r a = (nonnegIntervalRepSeq r).map (a 1 * ·)`. -/
theorem eq_map_mul_nonnegIntervalRepSeq_of_card_subsumSetGe_eq {k : ℕ} (hk : 5 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α m : ℕ} (hα : α ≤ (∑ i, r i) - 2) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hlo : (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α)
    (hhi : α < ∑ i : Fin k with Fin.val i < m, r i)
    {a : Fin k → ℤ} (ha0 : a ⟨0, by omega⟩ = 0) (hmono : StrictMono a)
    (heq : (#(subsumSetGe α (ofRepSeq r a)) : ℤ) =
      (∑ i : Fin k, (i : ℤ) * (r i : ℤ)) -
        (∑ i : Fin k with Fin.val i < m, (i : ℤ) * (r i : ℤ)) +
        ((m : ℤ) - 1) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1) :
    ofRepSeq r a = (nonnegIntervalRepSeq r).map (a ⟨1, by omega⟩ * ·) := by
  let r' : Fin (k - 1) → ℕ := fun j ↦ r ⟨(j : ℕ) + 1, by omega⟩
  let a' : Fin (k - 1) → ℤ := fun j ↦ a ⟨(j : ℕ) + 1, by omega⟩
  have hr' : ∀ j, 1 ≤ r' j := fun j ↦ hr _
  have ha'_pos : ∀ j, 0 < a' j := fun j ↦
    ha0 ▸ hmono (Fin.mk_lt_mk.mpr (by omega))
  have ha'_mono : StrictMono a' := fun _ _ hij ↦ hmono (Nat.add_lt_add_right hij 1)
  have hsum_tail_ge : 4 ≤ ∑ j : Fin (k - 1), r' j := by
    calc 4 ≤ k - 1 := by omega
      _ = ∑ _j : Fin (k - 1), 1 := by simp
      _ ≤ ∑ j : Fin (k - 1), r' j := Finset.sum_le_sum fun j _ ↦ hr' j
  have hshift_tot : (∑ j : Fin (k - 1), ((j : ℤ) + 1) * (r' j : ℤ)) =
      ∑ i : Fin k, (i : ℤ) * (r i : ℤ) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]; rfl
  refine ofRepSeq_eq_map_mul_nonnegIntervalRepSeq_of_tailRepSeq (by omega) ha0 hmono hr
    (ha'_pos ⟨0, by omega⟩) ?_
  rw [tailRepSeq_def]
  change ofRepSeq r' a' = (posIntervalRepSeq r').map (a' ⟨0, by omega⟩ * ·)
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hf1 : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < 1) = {⟨0, by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    have hα_lt_r0 : α < r ⟨0, by omega⟩ := by rwa [hf1, Finset.sum_singleton] at hhi
    have hcompl := subsumSetCompl_ofRepSeq_eq_tail_zero (by omega) ha0 hmono hα_lt_r0.le
    have hcard_tail : #(subsumSetGe 0 (ofRepSeq r' a')) = #(subsumSetGe α (ofRepSeq r a)) := by
      rw [card_subsumSetGe_eq_card_subsumSetCompl, card_subsumSetGe_eq_card_subsumSetCompl,
        ← tailRepSeq_def, hcompl]
    have h1_lt : 0 < ∑ j : Fin (k - 1), r' j := by omega
    obtain ⟨m', ⟨hm'1, hm'k, hlo', hhi'⟩, -⟩ := existsUnique_mem_interval_of_lt_sum h1_lt
    have hm'1_eq : m' = 1 := by
      refine eq_of_mem_interval hlo' hhi' (by simp) ?_
      have hf' : (Finset.univ.filter fun j : Fin (k - 1) ↦ Fin.val j < 1) = {⟨0, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [hf', Finset.sum_singleton]; exact hr' _
    subst hm'1_eq
    have hf' : (Finset.univ.filter fun j : Fin (k - 1) ↦ Fin.val j < 1) = {⟨0, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    refine eq_map_mul_posIntervalRepSeq_of_card_subsumSetGe_eq (by omega) hr'
      (by omega) le_rfl hm'k hlo' hhi' ha'_pos ha'_mono ?_
    rw [hcard_tail, heq, hf1, Finset.sum_singleton, Finset.sum_singleton, hf',
      Finset.sum_singleton, Finset.sum_singleton, hshift_tot]
    simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one, sub_self, one_mul]
    ring
  · have hr0_le : r ⟨0, by omega⟩ ≤ α := by
      have h0_mem : (⟨0, by omega⟩ : Fin k) ∈
          Finset.univ.filter (fun i : Fin k ↦ Fin.val i + 1 < m) := by simp [hm2]
      exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0_mem).trans hlo
    have hcompl := subsumSetCompl_ofRepSeq_eq_tail_sub (by omega) ha0 hmono hr0_le
    have hcard_tail : #(subsumSetGe (α - r ⟨0, by omega⟩) (ofRepSeq r' a')) =
        #(subsumSetGe α (ofRepSeq r a)) := by
      rw [card_subsumSetGe_eq_card_subsumSetCompl, card_subsumSetGe_eq_card_subsumSetCompl,
        ← tailRepSeq_def, hcompl]
    have hshift_part : ∀ (f : Fin k → ℤ),
        (∑ i : Fin k with Fin.val i < m, f i) =
          f ⟨0, by omega⟩ +
            ∑ j : Fin (k - 1) with Fin.val j < m - 1,
              f ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩ := by
      intro f
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      have hflt : (Finset.univ.filter fun i : Fin (n + 1) ↦ Fin.val i < m) =
          insert (0 : Fin (n + 1))
            ((Finset.univ.filter fun j : Fin n ↦ Fin.val j < m - 1).map
              ⟨Fin.succ, Fin.succ_injective n⟩) := by
        ext i; refine Fin.cases ?_ ?_ i
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, Finset.mem_insert,
            true_or, iff_true]; omega
        · intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
            Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map]
          exact ⟨fun hj ↦ ⟨j, by omega, rfl⟩,
            fun ⟨j', hj', hj_eq⟩ ↦ Fin.succ_inj.mp hj_eq ▸ by omega⟩
      rw [hflt, Finset.sum_insert, Finset.sum_map]
      · rfl
      · simp
    have hshift_part_nat :
        (∑ i : Fin k with Fin.val i < m, r i) =
          r ⟨0, by omega⟩ + ∑ j : Fin (k - 1) with Fin.val j < m - 1, r' j := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      have hflt : (Finset.univ.filter fun i : Fin (n + 1) ↦ Fin.val i < m) =
          insert (0 : Fin (n + 1))
            ((Finset.univ.filter fun j : Fin n ↦ Fin.val j < m - 1).map
              ⟨Fin.succ, Fin.succ_injective n⟩) := by
        ext i; refine Fin.cases ?_ ?_ i
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, Finset.mem_insert,
            true_or, iff_true]; omega
        · intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
            Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map]
          exact ⟨fun hj ↦ ⟨j, by omega, rfl⟩,
            fun ⟨j', hj', hj_eq⟩ ↦ Fin.succ_inj.mp hj_eq ▸ by omega⟩
      rw [hflt, Finset.sum_insert, Finset.sum_map]
      · rfl
      · simp
    have hlo' : (∑ j : Fin (k - 1) with Fin.val j + 1 < m - 1, r' j) ≤ α - r ⟨0, by omega⟩ := by
      rcases eq_or_lt_of_le (by omega : 2 ≤ m) with rfl | hm3
      · simp
      · have hs : (∑ i : Fin k with Fin.val i < m - 1, r i) =
            r ⟨0, by omega⟩ + ∑ j : Fin (k - 1) with Fin.val j < m - 1 - 1, r' j := by
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
          have hflt : (Finset.univ.filter fun i : Fin (n + 1) ↦ Fin.val i < m - 1) =
              insert (0 : Fin (n + 1))
                ((Finset.univ.filter fun j : Fin n ↦ Fin.val j < m - 1 - 1).map
                  ⟨Fin.succ, Fin.succ_injective n⟩) := by
            ext i; refine Fin.cases ?_ ?_ i
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero,
                Finset.mem_insert, true_or, iff_true]; omega
            · intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
                Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map]
              exact ⟨fun hj ↦ ⟨j, by omega, rfl⟩,
                fun ⟨j', hj', hj_eq⟩ ↦ Fin.succ_inj.mp hj_eq ▸ by omega⟩
          rw [hflt, Finset.sum_insert, Finset.sum_map]
          · rfl
          · simp
        have hf1 : (Finset.univ.filter fun i : Fin k ↦ Fin.val i + 1 < m) =
            (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m - 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hf2 : (Finset.univ.filter fun j : Fin (k - 1) ↦ Fin.val j + 1 < m - 1) =
            (Finset.univ.filter fun j : Fin (k - 1) ↦ Fin.val j < m - 1 - 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hf1, hs] at hlo; rw [hf2]; omega
    have hhi' : α - r ⟨0, by omega⟩ < ∑ j : Fin (k - 1) with Fin.val j < m - 1, r' j := by
      rw [hshift_part_nat] at hhi; omega
    have htot_eq : ∑ i : Fin k, r i = r ⟨0, by omega⟩ + ∑ j : Fin (k - 1), r' j := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      rw [Fin.sum_univ_succ]; rfl
    have hα_sub : α - r ⟨0, by omega⟩ ≤ (∑ j : Fin (k - 1), r' j) - 2 := by
      rw [htot_eq] at hα
      omega
    refine eq_map_mul_posIntervalRepSeq_of_card_subsumSetGe_eq (by omega) hr'
      hα_sub (by omega) (by omega) hlo' hhi' ha'_pos ha'_mono ?_
    rw [hcard_tail, heq]
    have hpart_w := hshift_part (fun i : Fin k ↦ (i : ℤ) * (r i : ℤ))
    have hpart_r := hshift_part (fun i : Fin k ↦ (r i : ℤ))
    have hm_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have hα_cast : ((α - r ⟨0, by omega⟩ : ℕ) : ℤ) = (α : ℤ) - (r ⟨0, by omega⟩ : ℤ) :=
      Nat.cast_sub hr0_le
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one] at hpart_w
    rw [hm_cast, hα_cast, hshift_tot, hpart_w, hpart_r]
    dsimp only [r']
    ring

/-- Existential form of Corollary 3.4. -/
theorem exists_pos_map_mul_nonnegIntervalRepSeq_of_card_subsumSetGe_eq {k : ℕ} (hk : 5 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α m : ℕ} (hα : α ≤ (∑ i, r i) - 2) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hlo : (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α)
    (hhi : α < ∑ i : Fin k with Fin.val i < m, r i)
    {a : Fin k → ℤ} (ha0 : a ⟨0, by omega⟩ = 0) (hmono : StrictMono a)
    (heq : (#(subsumSetGe α (ofRepSeq r a)) : ℤ) =
      (∑ i : Fin k, (i : ℤ) * (r i : ℤ)) -
        (∑ i : Fin k with Fin.val i < m, (i : ℤ) * (r i : ℤ)) +
        ((m : ℤ) - 1) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1) :
    ∃ d : ℤ, 0 < d ∧ ofRepSeq r a = (nonnegIntervalRepSeq r).map (d * ·) :=
  ⟨a ⟨1, by omega⟩, ha0 ▸ hmono (Fin.mk_lt_mk.mpr Nat.zero_lt_one),
    eq_map_mul_nonnegIntervalRepSeq_of_card_subsumSetGe_eq hk hr hα hm1 hmk hlo hhi ha0 hmono heq⟩

end NonnegInverse

/-! ### Corollary 3.5 and Corollary 3.6: Uniform-multiplicity inverse theorems -/

section UniformInverse

private lemma map_mul_nsmul_val (r : ℕ) (S : Finset ℤ) (d : ℤ) :
    (r • S.val).map (d * ·) = r • (S.val.map (d * ·)) := by
  induction r with
  | zero => simp
  | succ r ih => rw [succ_nsmul, succ_nsmul, Multiset.map_add, ih]

private lemma image_Icc_one_val_of_pos {k : ℕ} {d : ℤ} (hd : 0 < d) :
    ((Finset.Icc (1 : ℤ) k).image (d * ·)).val = (Finset.Icc (1 : ℤ) k).val.map (d * ·) := by
  have hinj : Set.InjOn (d * ·) (Finset.Icc (1 : ℤ) k : Set ℤ) := fun _ _ _ _ h ↦
    mul_left_cancel₀ hd.ne' h
  exact Finset.image_val_of_injOn hinj

private lemma image_Icc_zero_val_of_pos {k : ℕ} {d : ℤ} (hd : 0 < d) :
    ((Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).image (d * ·)).val =
      (Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).val.map (d * ·) := by
  have hinj : Set.InjOn (d * ·) (Finset.Icc (0 : ℤ) ((k : ℤ) - 1) : Set ℤ) := fun _ _ _ _ h ↦
    mul_left_cancel₀ hd.ne' h
  exact Finset.image_val_of_injOn hinj

private lemma sum_fin_add_one_eq (k : ℕ) :
    (∑ i : Fin k, ((i : ℤ) + 1)) = ((k : ℤ) * ((k : ℤ) + 1)) / 2 := by
  have htwo : (k : ℤ) * ((k : ℤ) + 1) = 2 * ∑ i : Fin k, ((i : ℤ) + 1) := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      have h1 : ((n : ℤ) + 1) * ((n : ℤ) + 1) + ((n : ℤ) + 1) * 1 =
          (n : ℤ) * ((n : ℤ) + 1) + 2 * ((n : ℤ) + 1) := by ring
      linarith [ih, h1]
  rw [htwo, Int.mul_ediv_cancel_left _ (by decide)]

private lemma sum_fin_val_eq (k : ℕ) :
    (∑ i : Fin k, (i : ℤ)) = (((k : ℤ) - 1) * (k : ℤ)) / 2 := by
  have htwo : ((k : ℤ) - 1) * (k : ℤ) = 2 * ∑ i : Fin k, (i : ℤ) := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      have h1 : ((n : ℤ) + 1 - 1) * ((n : ℤ) + 1) =
          ((n : ℤ) - 1) * (n : ℤ) + 2 * (n : ℤ) := by ring
      linarith [ih, h1]
  rw [htwo, Int.mul_ediv_cancel_left _ (by decide)]

private lemma choose_two_add_one_eq (k : ℕ) :
    ((k + 1).choose 2 : ℤ) = ((k : ℤ) * ((k : ℤ) + 1)) / 2 := by
  have htwo : (k : ℤ) * ((k : ℤ) + 1) = 2 * ((k + 1).choose 2 : ℤ) := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
      push_cast
      have hlin : ((n : ℤ) + 1) * ((n : ℤ) + 1 + 1) =
          (n : ℤ) * ((n : ℤ) + 1) + 2 * ((n : ℤ) + 1) := by ring
      rw [hlin, ih]
      ring
  rw [htwo, Int.mul_ediv_cancel_left _ (by decide)]

private lemma choose_two_eq (k : ℕ) :
    (k.choose 2 : ℤ) = (((k : ℤ) - 1) * (k : ℤ)) / 2 := by
  have htwo : ((k : ℤ) - 1) * (k : ℤ) = 2 * (k.choose 2 : ℤ) := by
    cases k with
    | zero => simp
    | succ n =>
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
        push_cast at ih ⊢
        have hlin : ((m : ℤ) + 1 + 1 - 1) * ((m : ℤ) + 1 + 1) =
            ((m : ℤ) + 1 - 1) * ((m : ℤ) + 1) + 2 * ((m : ℤ) + 1) := by ring
        rw [hlin, ih]
        ring
  rw [htwo, Int.mul_ediv_cancel_left _ (by decide)]

/-- **Corollary 3.5 (first clause)**: Let `k ≥ 5`, `r ≥ 1`, `0 ≤ α ≤ r * k - 2`, and
`1 ≤ m ≤ k` with `(m - 1) * r ≤ α < m * r`. If `𝒜` is a multiset of `k` distinct positive integers
each of multiplicity `r` such that `#(subsumSetGe α 𝒜)` attains the lower bound of Corollary 3.2,
then `𝒜 = r • ((Finset.Icc (1 : ℤ) k).image (d * ·)).val` for some `d > 0`. -/
theorem exists_pos_nsmul_Icc_one_of_card_subsumSetGe_const_mult_eq {k r α m : ℕ}
    (hk : 5 ≤ k) (hr : 1 ≤ r) (hα : α ≤ r * k - 2)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) (hm_lo : (m - 1) * r ≤ α) (hm_hi : α < m * r)
    {𝒜 : Multiset ℤ} (hpos : ∀ x ∈ 𝒜, 0 < x)
    (hdist : #𝒜.toFinset = k) (hmult : ∀ x ∈ 𝒜, 𝒜.count x = r)
    (heq : (#(subsumSetGe α 𝒜) : ℤ) =
      (r : ℤ) * (((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((m : ℤ) * ((m : ℤ) + 1)) / 2) +
        (m : ℤ) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1) :
    ∃ d : ℤ, 0 < d ∧ 𝒜 = r • ((Finset.Icc (1 : ℤ) k).image (d * ·)).val := by
  obtain ⟨a, hmono, ha_mem, rfl⟩ := exists_strictMono_ofRepSeq_const hdist hmult
  have hsum_r : ∑ _i : Fin k, r = r * k := by simp [mul_comm]
  have h1 : (Finset.univ.filter fun i : Fin k ↦ Fin.val i + 1 < m) =
      (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m - 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hmap_lo : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m - 1) =
      Finset.univ.map ⟨fun j : Fin (m - 1) ↦ ⟨(j : ℕ), by omega⟩,
        fun _ _ hj ↦ Fin.ext (Fin.mk.inj hj)⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hi ↦ ⟨⟨(i : ℕ), hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  have hmap_hi : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m) =
      Finset.univ.map ⟨fun j : Fin m ↦ ⟨(j : ℕ), by omega⟩,
        fun _ _ hj ↦ Fin.ext (Fin.mk.inj hj)⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hi ↦ ⟨⟨(i : ℕ), hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  have hlo : (∑ i : Fin k with Fin.val i + 1 < m, r) ≤ α := by
    rw [h1, hmap_lo, Finset.sum_map]; simpa [Finset.sum_const, smul_eq_mul] using hm_lo
  have hhi : α < ∑ i : Fin k with Fin.val i < m, r := by
    rw [hmap_hi, Finset.sum_map]; simpa [Finset.sum_const, smul_eq_mul] using hm_hi
  have hsum_add : (∑ i : Fin k, ((i : ℤ) + 1)) = ((k : ℤ) * ((k : ℤ) + 1)) / 2 :=
    sum_fin_add_one_eq k
  have hsum_add_m : (∑ i : Fin k with Fin.val i < m, ((i : ℤ) + 1)) =
      ((m : ℤ) * ((m : ℤ) + 1)) / 2 := by
    rw [hmap_hi, Finset.sum_map]
    exact sum_fin_add_one_eq m
  have hbound_eq :
      (∑ i : Fin k, ((i : ℤ) + 1) * (r : ℤ)) -
        (∑ i : Fin k with Fin.val i < m, ((i : ℤ) + 1) * (r : ℤ)) +
        (m : ℤ) * ((∑ i : Fin k with Fin.val i < m, (r : ℤ)) - (α : ℤ)) + 1 =
      (r : ℤ) * (((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((m : ℤ) * ((m : ℤ) + 1)) / 2) +
        (m : ℤ) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1 := by
    rw [← Finset.sum_mul, hsum_add, ← Finset.sum_mul, hsum_add_m, hmap_hi, Finset.sum_map]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  obtain ⟨d, hd, hrep⟩ := exists_pos_map_mul_posIntervalRepSeq_of_card_subsumSetGe_eq (by omega)
    (fun _ ↦ hr) (by omega) hm1 hmk hlo hhi (fun i ↦ hpos (a i) (ha_mem i)) hmono
    (heq.trans hbound_eq.symm)
  refine ⟨d, hd, ?_⟩
  rw [hrep, posIntervalRepSeq_const, map_mul_nsmul_val, image_Icc_one_val_of_pos hd]

/-- Counterexample to the printed second clause of Corollary 3.5 (`arXiv:1909.00194v1`):
at `k = 5, r = 1, α = 0, m = 1`, the set `𝒜 = {0, 1, 2, 4, 7}` consists of `5` distinct
nonnegative integers containing `0` each of multiplicity `1`, satisfies the printed hypothesis
`#(subsumSetGe 0 𝒜) = 15 = 1 * (5 * 6 / 2 - 1 * 2 / 2) + (1 - 1)(1 * 1 - 0) + 1`, yet is not
of the form `d * [0, 4]_1` for any `d : ℤ`. -/
theorem exists_counterexample_source_cor_3_7_nonneg :
    ∃ (k r α m : ℕ) (𝒜 : Multiset ℤ),
      5 ≤ k ∧ 1 ≤ r ∧ α ≤ r * k - 2 ∧ 1 ≤ m ∧ m ≤ k ∧ (m - 1) * r ≤ α ∧ α < m * r ∧
        (∀ x ∈ 𝒜, 0 ≤ x) ∧ (0 : ℤ) ∈ 𝒜 ∧ #𝒜.toFinset = k ∧ (∀ x ∈ 𝒜, 𝒜.count x = r) ∧
        (#(subsumSetGe α 𝒜) : ℤ) =
          (r : ℤ) * (((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((m : ℤ) * ((m : ℤ) + 1)) / 2) +
            ((m : ℤ) - 1) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1 ∧
        ∀ d : ℤ, 0 < d → 𝒜 ≠ r • ((Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).image (d * ·)).val := by
  refine ⟨5, 1, 0, 1, {0, 1, 2, 4, 7}, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun d hd heq ↦ ?_⟩
  have h1 : (1 : ℤ) ∈ ({0, 1, 2, 4, 7} : Multiset ℤ) := by decide
  rw [heq, one_nsmul, Finset.mem_val, Finset.mem_image] at h1
  obtain ⟨y, hy, hdy⟩ := h1
  have hd1 : d = 1 := Int.eq_one_of_mul_eq_one_right hd.le hdy
  subst hd1
  have h7 : (7 : ℤ) ∈ ({0, 1, 2, 4, 7} : Multiset ℤ) := by decide
  rw [heq, one_nsmul, Finset.mem_val, Finset.mem_image] at h7
  obtain ⟨z, hz, hdz⟩ := h7
  rw [Finset.mem_Icc] at hz
  omega

/-- Negation of the universally quantified printed second claim of Corollary 3.5 in
`arXiv:1909.00194v1`. -/
theorem not_source_cor_3_7_nonneg :
    ¬ ∀ (k r α m : ℕ) (𝒜 : Multiset ℤ),
      5 ≤ k → 1 ≤ r → α ≤ r * k - 2 → 1 ≤ m → m ≤ k → (m - 1) * r ≤ α → α < m * r →
        (∀ x ∈ 𝒜, 0 ≤ x) → (0 : ℤ) ∈ 𝒜 → #𝒜.toFinset = k → (∀ x ∈ 𝒜, 𝒜.count x = r) →
        (#(subsumSetGe α 𝒜) : ℤ) =
          (r : ℤ) * (((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((m : ℤ) * ((m : ℤ) + 1)) / 2) +
            ((m : ℤ) - 1) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1 →
        ∃ d : ℤ, 0 < d ∧ 𝒜 = r • ((Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).image (d * ·)).val := by
  intro hall
  obtain ⟨k, r, α, m, 𝒜, hk, hr, hα, hm1, hmk, hlo, hhi, hnn, h0, hdist, hmult, heq, hnot⟩ :=
    exists_counterexample_source_cor_3_7_nonneg
  obtain ⟨d, hd, h𝒜⟩ := hall k r α m 𝒜 hk hr hα hm1 hmk hlo hhi hnn h0 hdist hmult heq
  exact hnot d hd h𝒜

/-- **Repaired Corollary 3.5 (second clause)**: Let `k ≥ 5`, `r ≥ 1`, `0 ≤ α ≤ r * k - 2`,
and `1 ≤ m ≤ k` with `(m - 1) * r ≤ α < m * r`. If `𝒜` is a multiset of `k` distinct nonnegative
integers containing `0` each of multiplicity `r` such that `#(subsumSetGe α 𝒜)` attains the sharp
lower bound `r [((k - 1)k)/2 - ((m - 1)m)/2] + (m - 1)(mr - α) + 1`, then
`𝒜 = r • ((Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).image (d * ·)).val` for some `d > 0`. -/
theorem exists_pos_nsmul_Icc_zero_of_card_subsumSetGe_const_mult_eq {k r α m : ℕ}
    (hk : 5 ≤ k) (hr : 1 ≤ r) (hα : α ≤ r * k - 2)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) (hm_lo : (m - 1) * r ≤ α) (hm_hi : α < m * r)
    {𝒜 : Multiset ℤ} (hnonneg : ∀ x ∈ 𝒜, 0 ≤ x) (h0 : (0 : ℤ) ∈ 𝒜)
    (hdist : #𝒜.toFinset = k) (hmult : ∀ x ∈ 𝒜, 𝒜.count x = r)
    (heq : (#(subsumSetGe α 𝒜) : ℤ) =
      (r : ℤ) * ((((k : ℤ) - 1) * (k : ℤ)) / 2 - (((m : ℤ) - 1) * (m : ℤ)) / 2) +
        ((m : ℤ) - 1) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1) :
    ∃ d : ℤ, 0 < d ∧ 𝒜 = r • ((Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).image (d * ·)).val := by
  obtain ⟨a, hmono, ha_mem, h𝒜_eq⟩ := exists_strictMono_ofRepSeq_const hdist hmult
  have ha0 : a ⟨0, by omega⟩ = 0 := by
    obtain ⟨i, -, hi⟩ := mem_ofRepSeq_iff.mp (h𝒜_eq ▸ h0)
    have h0le : (⟨0, by omega⟩ : Fin k) ≤ i := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    exact le_antisymm (hi ▸ hmono.monotone h0le) (hnonneg _ (ha_mem ⟨0, by omega⟩))
  rw [h𝒜_eq] at heq ⊢
  have hsum_r : ∑ _i : Fin k, r = r * k := by simp [mul_comm]
  have h1 : (Finset.univ.filter fun i : Fin k ↦ Fin.val i + 1 < m) =
      (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m - 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hmap_lo : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m - 1) =
      Finset.univ.map ⟨fun j : Fin (m - 1) ↦ ⟨(j : ℕ), by omega⟩,
        fun _ _ hj ↦ Fin.ext (Fin.mk.inj hj)⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hi ↦ ⟨⟨(i : ℕ), hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  have hmap_hi : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m) =
      Finset.univ.map ⟨fun j : Fin m ↦ ⟨(j : ℕ), by omega⟩,
        fun _ _ hj ↦ Fin.ext (Fin.mk.inj hj)⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hi ↦ ⟨⟨(i : ℕ), hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  have hlo : (∑ i : Fin k with Fin.val i + 1 < m, r) ≤ α := by
    rw [h1, hmap_lo, Finset.sum_map]; simpa [Finset.sum_const, smul_eq_mul] using hm_lo
  have hhi : α < ∑ i : Fin k with Fin.val i < m, r := by
    rw [hmap_hi, Finset.sum_map]; simpa [Finset.sum_const, smul_eq_mul] using hm_hi
  have hsum_val : (∑ i : Fin k, (i : ℤ)) = (((k : ℤ) - 1) * (k : ℤ)) / 2 :=
    sum_fin_val_eq k
  have hsum_val_m : (∑ i : Fin k with Fin.val i < m, (i : ℤ)) = (((m : ℤ) - 1) * (m : ℤ)) / 2 := by
    rw [hmap_hi, Finset.sum_map]
    exact sum_fin_val_eq m
  have hbound_eq :
      (∑ i : Fin k, (i : ℤ) * (r : ℤ)) -
        (∑ i : Fin k with Fin.val i < m, (i : ℤ) * (r : ℤ)) +
        ((m : ℤ) - 1) * ((∑ i : Fin k with Fin.val i < m, (r : ℤ)) - (α : ℤ)) + 1 =
      (r : ℤ) * ((((k : ℤ) - 1) * (k : ℤ)) / 2 - (((m : ℤ) - 1) * (m : ℤ)) / 2) +
        ((m : ℤ) - 1) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1 := by
    rw [← Finset.sum_mul, hsum_val, ← Finset.sum_mul, hsum_val_m, hmap_hi, Finset.sum_map]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  obtain ⟨d, hd, hrep⟩ := exists_pos_map_mul_nonnegIntervalRepSeq_of_card_subsumSetGe_eq hk
    (fun _ ↦ hr) (by omega) hm1 hmk hlo hhi ha0 hmono (heq.trans hbound_eq.symm)
  refine ⟨d, hd, ?_⟩
  rw [hrep, nonnegIntervalRepSeq_const, map_mul_nsmul_val, image_Icc_zero_val_of_pos hd]

/-- **Corollary 3.6 (Mistri–Pandey Theorem 2.3, positive clause)**: Let `k ≥ 5` and
`r ≥ 1`. If `𝒜` is a multiset of `k` distinct positive integers each of multiplicity `r` such that
`#(subsetSumSpan 𝒜) = r * (k + 1).choose 2 + 1`, then
`𝒜 = r • ((Finset.Icc (1 : ℤ) k).image (d * ·)).val` for some `d > 0`. -/
theorem exists_pos_nsmul_Icc_one_of_card_subsetSumSpan_const_mult_eq {k r : ℕ}
    (hk : 5 ≤ k) (hr : 1 ≤ r) {𝒜 : Multiset ℤ} (hpos : ∀ x ∈ 𝒜, 0 < x)
    (hdist : #𝒜.toFinset = k) (hmult : ∀ x ∈ 𝒜, 𝒜.count x = r)
    (heq : (#(subsetSumSpan 𝒜) : ℤ) = (r : ℤ) * ((k + 1).choose 2 : ℤ) + 1) :
    ∃ d : ℤ, 0 < d ∧ 𝒜 = r • ((Finset.Icc (1 : ℤ) k).image (d * ·)).val := by
  refine exists_pos_nsmul_Icc_one_of_card_subsumSetGe_const_mult_eq (α := 0) (m := 1)
    hk hr (by omega) le_rfl (by omega) (by simp) (by omega) hpos hdist hmult ?_
  rw [subsumSetGe_zero, heq, choose_two_add_one_eq]
  norm_num
  ring

/-- **Corollary 3.6 (Mistri–Pandey Theorem 2.3, nonnegative `0 ∈ 𝒜` clause)**: Let
`k ≥ 5` and `r ≥ 1`. If `𝒜` is a multiset of `k` distinct nonnegative integers containing `0`
each of multiplicity `r` such that `#(subsetSumSpan 𝒜) = r * k.choose 2 + 1`, then
`𝒜 = r • ((Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).image (d * ·)).val` for some `d > 0`. -/
theorem exists_pos_nsmul_Icc_zero_of_card_subsetSumSpan_const_mult_eq {k r : ℕ}
    (hk : 5 ≤ k) (hr : 1 ≤ r) {𝒜 : Multiset ℤ} (hnonneg : ∀ x ∈ 𝒜, 0 ≤ x) (h0 : (0 : ℤ) ∈ 𝒜)
    (hdist : #𝒜.toFinset = k) (hmult : ∀ x ∈ 𝒜, 𝒜.count x = r)
    (heq : (#(subsetSumSpan 𝒜) : ℤ) = (r : ℤ) * (k.choose 2 : ℤ) + 1) :
    ∃ d : ℤ, 0 < d ∧ 𝒜 = r • ((Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).image (d * ·)).val := by
  refine exists_pos_nsmul_Icc_zero_of_card_subsumSetGe_const_mult_eq (α := 0) (m := 1)
    hk hr (by omega) le_rfl (by omega) (by simp) (by omega) hnonneg h0 hdist hmult ?_
  rw [subsumSetGe_zero, heq, choose_two_eq]
  norm_num

end UniformInverse

/-! ### Joint intended-domain witness for Section 3.2 -/

section Witness

/-- Joint intended-domain non-vacuity witness on multi-multiplicity progressions
`𝒜 = (3, 6, 9, 12)_{(2, 1, 3, 2)}` (`k = 4, d = 3, α = 4, m = 3`) and
`𝒜₀ = (0, 3, 6, 9, 12)_{(2, 2, 1, 3, 2)}` (`k = 5, d = 3, α = 6, m = 4`), verifying all
hypotheses and conclusions of Theorem 3.2 and Corollary 3.4. -/
theorem subsequenceInverse_int_witness :
    let r : Fin 4 → ℕ := ![2, 1, 3, 2]
    let a : Fin 4 → ℤ := ![3, 6, 9, 12]
    let r₀ : Fin 5 → ℕ := ![2, 2, 1, 3, 2]
    let a₀ : Fin 5 → ℤ := ![0, 3, 6, 9, 12]
    #(subsumSetGe 4 (ofRepSeq r a)) = 15 ∧
      ofRepSeq r a = (posIntervalRepSeq r).map (3 * ·) ∧
      #(subsumSetGe 6 (ofRepSeq r₀ a₀)) = 15 ∧
      ofRepSeq r₀ a₀ = (nonnegIntervalRepSeq r₀).map (3 * ·) := by
  intro r a r₀ a₀
  have ha_eq : ofRepSeq r a = (posIntervalRepSeq r).map (3 * ·) := by
    rw [posIntervalRepSeq_def, map_mul_ofRepSeq]
    congr 1; ext i; fin_cases i <;> rfl
  have ha₀_eq : ofRepSeq r₀ a₀ = (nonnegIntervalRepSeq r₀).map (3 * ·) := by
    rw [nonnegIntervalRepSeq_def, map_mul_ofRepSeq]
    congr 1; ext i; fin_cases i <;> rfl
  have hpos : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> decide
  have hmono : StrictMono a := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a]
  have hr : ∀ i, 1 ≤ r i := fun i ↦ by fin_cases i <;> decide
  have hcard1 : #(subsumSetGe 4 (ofRepSeq r a)) = 15 := by
    have hmul : (3 * · : ℤ → ℤ) = (AddMonoidHom.mulLeft (3 : ℤ)) := rfl
    rw [ha_eq, hmul, card_subsumSetGe_map_of_injective (mul_right_injective₀ (by decide))]
    have hval := card_subsumSetGe_posIntervalRepSeq hr (α := 4) (m := 3)
      (by decide) (by decide) (by decide) (by decide)
    have hnum :
        (∑ i : Fin 4, ((i : ℤ) + 1) * (r i : ℤ)) -
          (∑ i : Fin 4 with Fin.val i < 3, ((i : ℤ) + 1) * (r i : ℤ)) +
          (3 : ℤ) * ((∑ i : Fin 4 with Fin.val i < 3, (r i : ℤ)) - (4 : ℤ)) + 1 = 15 := by
      decide
    omega
  have ha₀_0 : a₀ 0 = 0 := rfl
  have hmono₀ : StrictMono a₀ := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a₀]
  have hr₀ : ∀ i, 1 ≤ r₀ i := fun i ↦ by fin_cases i <;> decide
  have hcard2 : #(subsumSetGe 6 (ofRepSeq r₀ a₀)) = 15 := by
    have hmul : (3 * · : ℤ → ℤ) = (AddMonoidHom.mulLeft (3 : ℤ)) := rfl
    rw [ha₀_eq, hmul, card_subsumSetGe_map_of_injective (mul_right_injective₀ (by decide))]
    have hval := card_subsumSetGe_nonnegIntervalRepSeq (by omega : 2 ≤ 5) hr₀ (α := 6) (m := 4)
      (by decide) (by decide) (by decide) (by decide)
    have hnum :
        (∑ i : Fin 5, (i : ℤ) * (r₀ i : ℤ)) -
          (∑ i : Fin 5 with Fin.val i < 4, (i : ℤ) * (r₀ i : ℤ)) +
          ((4 : ℤ) - 1) * ((∑ i : Fin 5 with Fin.val i < 4, (r₀ i : ℤ)) - (6 : ℤ)) + 1 = 15 := by
      decide
    omega
  exact ⟨hcard1, ha_eq, hcard2, ha₀_eq⟩

end Witness

end Multiset

end Papers.arxiv_1909_00194

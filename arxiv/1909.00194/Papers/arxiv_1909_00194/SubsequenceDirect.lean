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
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_1909_00194.RestrictedSumsets

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Direct Problem for Cardinality-Restricted Subsequence Sums in `ℤ`

This module formalizes the multiplicity-sequence infrastructure and Section 3.1 (the direct problem
for threshold-restricted subsequence sums in `ℤ`) of Jagannath Bhanja and Ram Krishna Pandey,
*Inverse problems for certain subsequence sums in integers* (`arXiv:1909.00194v1`):

1. **Multiplicity-sequence constructors and progression characterizations**:
   `ofRepSeq r a` models `(a_1, …, a_k)_{r̄}`, with `posIntervalRepSeq r`,
   `nonnegIntervalRepSeq r`, `tailRepSeq r a`, positive-dilation characterizations,
   uniform-multiplicity bridges to `Finset.Icc`, canonical sorting
   `exists_strictMono_ofRepSeq_const`, and Section 1 duality and boundary lemmas.
2. **Unique interval index and threshold-decrement step inequalities**:
   uniqueness and existence of `m ∈ [1, k]` with `∑_{i + 1 < m} r_i ≤ α < ∑_{i < m} r_i`, the
   interior step `#(Σ_α) + m ≤ #(Σ_{α - 1})`, and the boundary step
   `#(Σ_α) + (m - 1) ≤ #(Σ_{α - 1})`.
3. **Sharp lower bounds and tightness**:
   general-multiplicity lower bounds on `#(subsumSetGe α (ofRepSeq r a))` for positive strictly
   increasing tuples and zero-initial nonnegative strictly increasing tuples, with exact equality on
   `posIntervalRepSeq r` and `nonnegIntervalRepSeq r`.
4. **Uniform-multiplicity and unrestricted specializations**:
   sharp bounds for uniform multiplicity `r` at arbitrary `α` and at `α = 0` (`subsetSumSpan`),
   together with a disproof and sharp repair of Eq. `(3.8)` in Corollary 3.2.

All declarations are isolated inside `namespace Papers.arxiv_1909_00194.Multiset`.

## Main declarations

* `Papers.arxiv_1909_00194.Multiset.ofRepSeq`,
  `Papers.arxiv_1909_00194.Multiset.posIntervalRepSeq`,
  `Papers.arxiv_1909_00194.Multiset.nonnegIntervalRepSeq`,
  `Papers.arxiv_1909_00194.Multiset.tailRepSeq`: multiplicity-sequence constructors and tail
  reduction.
* `Papers.arxiv_1909_00194.Multiset.ofRepSeq_eq_map_mul_posIntervalRepSeq_iff`,
  `Papers.arxiv_1909_00194.Multiset.ofRepSeq_eq_map_mul_nonnegIntervalRepSeq_iff`,
  `Papers.arxiv_1909_00194.Multiset.exists_strictMono_ofRepSeq_const`: interval dilation
  characterizations and sorting.
* `Papers.arxiv_1909_00194.Multiset.card_subsumSetGe_add_le_pred_of_lt`,
  `Papers.arxiv_1909_00194.Multiset.card_subsumSetGe_add_pred_le_pred_of_eq`: threshold-decrement
  step inequalities.
* `Papers.arxiv_1909_00194.Multiset.exists_index_and_le_card_subsumSetGe_of_pos`,
  `Papers.arxiv_1909_00194.Multiset.le_card_subsumSetGe_of_pos_of_mem_interval`,
  `Papers.arxiv_1909_00194.Multiset.card_subsumSetGe_posIntervalRepSeq`: positive direct bound
  and tightness.
* `Papers.arxiv_1909_00194.Multiset.subsumSetCompl_ofRepSeq_eq_tail_zero`,
  `Papers.arxiv_1909_00194.Multiset.subsumSetCompl_ofRepSeq_eq_tail_sub`,
  `Papers.arxiv_1909_00194.Multiset.exists_index_and_le_card_subsumSetGe_of_zero_first`,
  `Papers.arxiv_1909_00194.Multiset.card_subsumSetGe_nonnegIntervalRepSeq`: zero-first
  reduction, bound, and tightness.
* `Papers.arxiv_1909_00194.Multiset.le_card_subsumSetGe_of_pos_const_mult`,
  `Papers.arxiv_1909_00194.Multiset.exists_counterexample_source_eqn_3_8`,
  `Papers.arxiv_1909_00194.Multiset.not_le_card_subsumSetGe_source_eqn_3_8`,
  `Papers.arxiv_1909_00194.Multiset.le_card_subsumSetGe_of_nonneg_const_mult`:
  uniform-multiplicity bounds and disproof + sharp repair of Eq. `(3.8)`.
* `Papers.arxiv_1909_00194.Multiset.le_card_subsetSumSpan_of_pos_const_mult`,
  `Papers.arxiv_1909_00194.Multiset.le_card_subsetSumSpan_of_nonneg_const_mult`: unrestricted
  subsequence-sum corollaries.

## Source correspondence

From `main.tex` (`arXiv:1909.00194v1`):

* Section 1 (`lines 114–195`, `line 419`): `ofRepSeq`, `posIntervalRepSeq`,
  `nonnegIntervalRepSeq`, `subsumSetGe_zero_ofRepSeq`, `subsumSetCompl_zero_ofRepSeq`,
  `subsumSetGe_ofRepSeq_eq_singleton_sum_sub`, `card_subsumSetGe_ofRepSeq_eq_card_subsumSetCompl`,
  `subsumSetGe_ofRepSeq_anti`, `subsumSetCompl_ofRepSeq_anti`,
  `subsumSetGe_ofRepSeq_sum_eq_singleton`, `card_subsumSetGe_ofRepSeq_sum`
* Theorem 3.1, Eqs. `(3.1)`–`(3.3)`: `existsUnique_mem_interval_of_lt_sum`,
  `existsUnique_mem_interval_of_le_sum_sub_one`, `card_subsumSetGe_add_le_pred_of_lt`,
  `card_subsumSetGe_add_pred_le_pred_of_eq`, `exists_index_and_le_card_subsumSetGe_of_pos`,
  `le_card_subsumSetGe_of_pos_of_mem_interval`, `card_subsumSetGe_posIntervalRepSeq`,
  `exists_pos_ofRepSeq_card_subsumSetGe_eq`
* Corollary 3.1, Eqs. `(3.4)`–`(3.6)`: `tailRepSeq`,
  `subsumSetCompl_ofRepSeq_eq_tail_zero`, `subsumSetCompl_ofRepSeq_eq_tail_sub`,
  `exists_index_and_le_card_subsumSetGe_of_zero_first`,
  `le_card_subsumSetGe_of_zero_first_of_mem_interval`, `card_subsumSetGe_nonnegIntervalRepSeq`,
  `exists_zero_first_ofRepSeq_card_subsumSetGe_eq`
* Corollary 3.2, Eqs. `(3.7)`–`(3.8)`: `le_card_subsumSetGe_of_pos_const_mult`,
  `card_subsumSetGe_nsmul_Icc_one`, `exists_pos_const_mult_card_subsumSetGe_eq`,
  `exists_counterexample_source_eqn_3_8`, `not_le_card_subsumSetGe_source_eqn_3_8`,
  `le_card_subsumSetGe_of_nonneg_const_mult`, `card_subsumSetGe_nsmul_Icc_zero`,
  `exists_nonneg_const_mult_card_subsumSetGe_eq`
* Corollary 3.3, Eqs. `(3.9)`–`(3.10)`: `le_card_subsetSumSpan_of_pos_const_mult`,
  `card_subsetSumSpan_nsmul_Icc_one`, `exists_pos_const_mult_card_subsetSumSpan_eq`,
  `le_card_subsetSumSpan_of_nonneg_const_mult`, `card_subsetSumSpan_nsmul_Icc_zero`,
  `exists_nonneg_const_mult_card_subsetSumSpan_eq`

## Formalization notes

* **Corollary 3.2, Eq. `(3.8)` (`arXiv:1909.00194v1`)**:
  For `k` distinct nonnegative integers containing `0` each of multiplicity `r` and
  `(m - 1) r ≤ α < m r`, the preprint prints
  `|Σ_α(r, 𝒜)| ≥ r [k(k + 1)/2 - m(m + 1)/2] + (m - 1)(mr - α) + 1` instead of
  `r [((k - 1)k)/2 - ((m - 1)m)/2] + (m - 1)(mr - α) + 1`. At `k = 2, r = 1, α = 0, m = 1,
  𝒜 = {0, 1}`, `#(subsumSetGe 0 𝒜) = 2 < 3` (`exists_counterexample_source_eqn_3_8`,
  `not_le_card_subsumSetGe_source_eqn_3_8`). The sharp intended bound and equality on
  `r • (Finset.Icc 0 (k - 1)).val` are proved in `le_card_subsumSetGe_of_nonneg_const_mult`
  and `card_subsumSetGe_nsmul_Icc_zero`.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_1909_00194

namespace Multiset

open _root_.Multiset

/-! ### Section 1: Multiplicity-sequence constructors and basic properties -/

/-- The integer multiset `(a_1, …, a_k)_{r̄}` generated by multiplicity sequence `r : Fin k → ℕ`
and term sequence `a : Fin k → ℤ`, containing `r i` copies of `a i` summed over `i : Fin k`. -/
@[expose] def ofRepSeq {k : ℕ} (r : Fin k → ℕ) (a : Fin k → ℤ) : Multiset ℤ :=
  ∑ i : Fin k, Multiset.replicate (r i) (a i)

/-- The positive integer interval multiset `[1, k]_{r̄}` with multiplicity `r i` at `(i : ℤ) + 1`
for each `i : Fin k`. -/
@[expose] def posIntervalRepSeq {k : ℕ} (r : Fin k → ℕ) : Multiset ℤ :=
  ofRepSeq r fun i ↦ (i : ℤ) + 1

/-- The nonnegative integer interval multiset `[0, k - 1]_{r̄}` with multiplicity `r i` at `(i : ℤ)`
for each `i : Fin k`. -/
@[expose] def nonnegIntervalRepSeq {k : ℕ} (r : Fin k → ℕ) : Multiset ℤ :=
  ofRepSeq r fun i ↦ (i : ℤ)

/-- The tail multiset `(a_2, …, a_k)_{r̄'}` obtained by dropping index `0` from `r` and `a`. -/
@[expose] def tailRepSeq {k : ℕ} (r : Fin k → ℕ) (a : Fin k → ℤ) : Multiset ℤ :=
  ofRepSeq (fun i : Fin (k - 1) ↦ r ⟨(i : ℕ) + 1, by omega⟩)
    (fun i : Fin (k - 1) ↦ a ⟨(i : ℕ) + 1, by omega⟩)

/-- Definitional unfolding of `Multiset.ofRepSeq`. -/
theorem ofRepSeq_def {k : ℕ} (r : Fin k → ℕ) (a : Fin k → ℤ) :
    ofRepSeq r a = ∑ i : Fin k, Multiset.replicate (r i) (a i) := rfl

/-- Definitional unfolding of `Multiset.posIntervalRepSeq`. -/
theorem posIntervalRepSeq_def {k : ℕ} (r : Fin k → ℕ) :
    posIntervalRepSeq r = ofRepSeq r fun i ↦ (i : ℤ) + 1 := rfl

/-- Definitional unfolding of `Multiset.nonnegIntervalRepSeq`. -/
theorem nonnegIntervalRepSeq_def {k : ℕ} (r : Fin k → ℕ) :
    nonnegIntervalRepSeq r = ofRepSeq r fun i ↦ (i : ℤ) := rfl

/-- Definitional unfolding of `Multiset.tailRepSeq`. -/
theorem tailRepSeq_def {k : ℕ} (r : Fin k → ℕ) (a : Fin k → ℤ) :
    tailRepSeq r a =
      ofRepSeq (fun i : Fin (k - 1) ↦ r ⟨(i : ℕ) + 1, by omega⟩)
        (fun i : Fin (k - 1) ↦ a ⟨(i : ℕ) + 1, by omega⟩) := rfl

@[simp, grind =]
theorem card_ofRepSeq {k : ℕ} (r : Fin k → ℕ) (a : Fin k → ℤ) :
    (ofRepSeq r a).card = ∑ i, r i := by simp [ofRepSeq_def]

@[simp, grind =]
theorem card_posIntervalRepSeq {k : ℕ} (r : Fin k → ℕ) :
    (posIntervalRepSeq r).card = ∑ i, r i := by simp [posIntervalRepSeq_def]

@[simp, grind =]
theorem card_nonnegIntervalRepSeq {k : ℕ} (r : Fin k → ℕ) :
    (nonnegIntervalRepSeq r).card = ∑ i, r i := by simp [nonnegIntervalRepSeq_def]

@[simp, grind =]
theorem sum_ofRepSeq {k : ℕ} (r : Fin k → ℕ) (a : Fin k → ℤ) :
    (ofRepSeq r a).sum = ∑ i, (r i : ℤ) * a i := by
  rw [ofRepSeq_def]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp, grind =]
theorem sum_posIntervalRepSeq {k : ℕ} (r : Fin k → ℕ) :
    (posIntervalRepSeq r).sum = ∑ i : Fin k, (r i : ℤ) * ((i : ℤ) + 1) := by
  simp [posIntervalRepSeq_def]

@[simp, grind =]
theorem sum_nonnegIntervalRepSeq {k : ℕ} (r : Fin k → ℕ) :
    (nonnegIntervalRepSeq r).sum = ∑ i : Fin k, (r i : ℤ) * (i : ℤ) := by
  simp [nonnegIntervalRepSeq_def]

/-- Multiplicity of `x` in `ofRepSeq r a` expressed as the sum of `r i` over `a i = x`. -/
theorem count_ofRepSeq {k : ℕ} (r : Fin k → ℕ) (a : Fin k → ℤ) (x : ℤ) :
    (ofRepSeq r a).count x = ∑ i : Fin k with a i = x, r i := by
  rw [ofRepSeq_def, count_sum', Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [count_replicate, eq_comm]

/-- When `a` is injective, `a i` appears in `ofRepSeq r a` with multiplicity `r i`. -/
theorem count_ofRepSeq_of_injective {k : ℕ} {r : Fin k → ℕ} {a : Fin k → ℤ}
    (ha : Function.Injective a) (i : Fin k) :
    (ofRepSeq r a).count (a i) = r i := by
  rw [count_ofRepSeq]
  have hflt : (Finset.univ.filter fun j : Fin k ↦ a j = a i) = {i} := by ext j; simp [ha.eq_iff]
  rw [hflt, Finset.sum_singleton]

/-- Any integer outside `Set.range a` has multiplicity `0` in `ofRepSeq r a`. -/
theorem count_ofRepSeq_eq_zero {k : ℕ} {r : Fin k → ℕ} {a : Fin k → ℤ} {x : ℤ}
    (hx : x ∉ Set.range a) :
    (ofRepSeq r a).count x = 0 := by
  rw [count_ofRepSeq]
  exact Finset.sum_eq_zero fun i hi ↦ absurd ⟨i, (Finset.mem_filter.mp hi).2⟩ hx

@[simp, grind =]
theorem mem_ofRepSeq_iff {k : ℕ} {r : Fin k → ℕ} {a : Fin k → ℤ} {x : ℤ} :
    x ∈ ofRepSeq r a ↔ ∃ i, 0 < r i ∧ a i = x := by
  rw [← count_pos, count_ofRepSeq, Finset.sum_pos_iff]
  simp [and_comm]

@[simp, grind =]
theorem mem_posIntervalRepSeq_iff {k : ℕ} {r : Fin k → ℕ} {x : ℤ} :
    x ∈ posIntervalRepSeq r ↔ ∃ i : Fin k, 0 < r i ∧ (i : ℤ) + 1 = x := by
  rw [posIntervalRepSeq_def, mem_ofRepSeq_iff]

@[simp, grind =]
theorem mem_nonnegIntervalRepSeq_iff {k : ℕ} {r : Fin k → ℕ} {x : ℤ} :
    x ∈ nonnegIntervalRepSeq r ↔ ∃ i : Fin k, 0 < r i ∧ (i : ℤ) = x := by
  rw [nonnegIntervalRepSeq_def, mem_ofRepSeq_iff]

/-- When all multiplicities `r i` are positive, `(ofRepSeq r a).toFinset` is the image of `a`. -/
theorem toFinset_ofRepSeq_of_pos {k : ℕ} {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) (a : Fin k → ℤ) :
    (ofRepSeq r a).toFinset = Finset.univ.image a := by
  ext x
  simp only [mem_toFinset, mem_ofRepSeq_iff, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, hr i, hi⟩⟩

/-- When `a` is injective and all `r i ≥ 1`, `ofRepSeq r a` has `k` distinct elements. -/
theorem card_toFinset_ofRepSeq {k : ℕ} {r : Fin k → ℕ} {a : Fin k → ℤ}
    (ha : Function.Injective a) (hr : ∀ i, 1 ≤ r i) :
    #(ofRepSeq r a).toFinset = k := by
  rw [toFinset_ofRepSeq_of_pos hr, Finset.card_image_of_injective _ ha, Finset.card_fin]

@[simp, grind =]
theorem map_mul_ofRepSeq {k : ℕ} (r : Fin k → ℕ) (a : Fin k → ℤ) (c : ℤ) :
    (ofRepSeq r a).map (c * ·) = ofRepSeq r fun i ↦ c * a i := by
  rw [ofRepSeq_def, ofRepSeq_def]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Pointwise dominance of multiplicity functions induces multiset inclusion on `ofRepSeq`. -/
theorem ofRepSeq_le_ofRepSeq_of_le {k : ℕ} {r₁ r₂ : Fin k → ℕ}
    (h : ∀ i, r₁ i ≤ r₂ i) (a : Fin k → ℤ) :
    ofRepSeq r₁ a ≤ ofRepSeq r₂ a := by
  rw [le_iff_count]
  intro x
  rw [count_ofRepSeq, count_ofRepSeq]
  exact Finset.sum_le_sum fun i _ ↦ h i

/-- Every submultiset of `ofRepSeq r a` with injective `a` is uniquely `ofRepSeq` of its pointwise
multiplicities along `a`. -/
theorem eq_ofRepSeq_count_of_le {k : ℕ} {r : Fin k → ℕ} {a : Fin k → ℤ}
    (ha : Function.Injective a) {T : Multiset ℤ} (hT : T ≤ ofRepSeq r a) :
    T = ofRepSeq (fun i ↦ T.count (a i)) a := by
  ext x
  by_cases hx : x ∈ Set.range a
  · obtain ⟨i, rfl⟩ := hx
    exact (@count_ofRepSeq_of_injective k (fun j ↦ T.count (a j)) a ha i).symm
  · have hTx : T.count x = 0 :=
      Nat.eq_zero_of_le_zero ((le_iff_count.mp hT x).trans (count_ofRepSeq_eq_zero hx).le)
    rw [hTx, count_ofRepSeq_eq_zero hx]

private lemma strictMono_eq_of_image_eq {k : ℕ} {a b : Fin k → ℤ}
    (ha : StrictMono a) (hb : StrictMono b)
    (himg : Finset.univ.image a = Finset.univ.image b) : a = b := by
  funext i
  have hmem : a i ∈ Finset.univ.image b := himg ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)
  obtain ⟨j, -, hij⟩ := Finset.mem_image.mp hmem
  have hlt_card : ∀ (f : Fin k → ℤ), StrictMono f → ∀ idx : Fin k,
      #((Finset.univ.image f).filter (· < f idx)) = (idx : ℕ) := fun f hf idx ↦ by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
    have hflt : (Finset.univ.filter fun u : Fin k ↦ f u < f idx) = Finset.Iio idx := by
      ext u; simp [hf.lt_iff_lt]
    rw [hflt, Fin.card_Iio]
  have hidx : (i : ℕ) = (j : ℕ) := by rw [← hlt_card a ha i, himg, ← hij, hlt_card b hb j]
  exact congr_arg b (Fin.ext hidx) ▸ hij.symm

/-- For strictly increasing `a`, positive multiplicities `r i ≥ 1`, and `c > 0`, `ofRepSeq r a`
equals the `c`-dilated positive interval `(posIntervalRepSeq r).map (c * ·)` if and only if
`a i = c * ((i : ℤ) + 1)` for every `i : Fin k`. -/
theorem ofRepSeq_eq_map_mul_posIntervalRepSeq_iff {k : ℕ} {r : Fin k → ℕ} {a : Fin k → ℤ} {c : ℤ}
    (ha : StrictMono a) (hr : ∀ i, 1 ≤ r i) (hc : 0 < c) :
    ofRepSeq r a = (posIntervalRepSeq r).map (c * ·) ↔ ∀ i : Fin k, a i = c * ((i : ℤ) + 1) := by
  rw [posIntervalRepSeq_def, map_mul_ofRepSeq]
  refine ⟨fun h ↦ ?_, fun h ↦ congr_arg (ofRepSeq r) (funext h)⟩
  have hb : StrictMono (fun i : Fin k ↦ c * ((i : ℤ) + 1)) := fun i j hij ↦
    mul_lt_mul_of_pos_left (by exact_mod_cast Nat.add_lt_add_right hij 1) hc
  have himg : Finset.univ.image a = Finset.univ.image (fun i : Fin k ↦ c * ((i : ℤ) + 1)) := by
    rw [← toFinset_ofRepSeq_of_pos hr a, h, toFinset_ofRepSeq_of_pos hr]
  exact congr_fun (strictMono_eq_of_image_eq ha hb himg)

/-- For strictly increasing `a`, positive multiplicities `r i ≥ 1`, and `c > 0`, `ofRepSeq r a`
equals the `c`-dilated nonnegative interval `(nonnegIntervalRepSeq r).map (c * ·)` if and only if
`a i = c * (i : ℤ)` for every `i : Fin k`. -/
theorem ofRepSeq_eq_map_mul_nonnegIntervalRepSeq_iff {k : ℕ} {r : Fin k → ℕ} {a : Fin k → ℤ}
    {c : ℤ} (ha : StrictMono a) (hr : ∀ i, 1 ≤ r i) (hc : 0 < c) :
    ofRepSeq r a = (nonnegIntervalRepSeq r).map (c * ·) ↔ ∀ i : Fin k, a i = c * (i : ℤ) := by
  rw [nonnegIntervalRepSeq_def, map_mul_ofRepSeq]
  refine ⟨fun h ↦ ?_, fun h ↦ congr_arg (ofRepSeq r) (funext h)⟩
  have hb : StrictMono (fun i : Fin k ↦ c * (i : ℤ)) := fun i j hij ↦
    mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hc
  have himg : Finset.univ.image a = Finset.univ.image (fun i : Fin k ↦ c * (i : ℤ)) := by
    rw [← toFinset_ofRepSeq_of_pos hr a, h, toFinset_ofRepSeq_of_pos hr]
  exact congr_fun (strictMono_eq_of_image_eq ha hb himg)

/-- Uniform-multiplicity bridge identifying `[1, k]_r` with `r • (Finset.Icc (1 : ℤ) k).val`. -/
theorem posIntervalRepSeq_const (k r : ℕ) :
    posIntervalRepSeq (fun _ : Fin k ↦ r) = r • (Finset.Icc (1 : ℤ) k).val := by
  ext x
  rw [posIntervalRepSeq_def, count_nsmul]
  have hinj : Function.Injective (fun i : Fin k ↦ (i : ℤ) + 1) := fun i j hij ↦ by
    change (i : ℤ) + 1 = (j : ℤ) + 1 at hij; exact Fin.ext (by omega)
  by_cases hx : 1 ≤ x ∧ x ≤ k
  · lift x - 1 to ℕ using (by omega) with n hn
    have hnk : n < k := by omega
    have hxi : ((⟨n, hnk⟩ : Fin k) : ℤ) + 1 = x := by change (n : ℤ) + 1 = x; omega
    rw [← hxi, count_ofRepSeq_of_injective hinj, hxi,
      count_eq_one_of_mem (Finset.nodup _) (Finset.mem_val.mpr (Finset.mem_Icc.mpr hx)), mul_one]
  · have hnotmem : x ∉ (Finset.Icc (1 : ℤ) k).val := by simpa [Finset.mem_Icc] using hx
    have hrange : x ∉ Set.range (fun i : Fin k ↦ (i : ℤ) + 1) := by
      rintro ⟨i, rfl⟩; dsimp at hx; exact hx ⟨by omega, by omega⟩
    rw [count_ofRepSeq_eq_zero hrange, count_eq_zero.mpr hnotmem, mul_zero]

/-- Uniform-multiplicity bridge identifying `[0, k - 1]_r` with
`r • (Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).val`. -/
theorem nonnegIntervalRepSeq_const (k r : ℕ) :
    nonnegIntervalRepSeq (fun _ : Fin k ↦ r) = r • (Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).val := by
  ext x
  rw [nonnegIntervalRepSeq_def, count_nsmul]
  have hinj : Function.Injective (fun i : Fin k ↦ (i : ℤ)) := fun i j hij ↦ by
    change (i : ℤ) = (j : ℤ) at hij; exact Fin.ext (by omega)
  by_cases hx : 0 ≤ x ∧ x ≤ (k : ℤ) - 1
  · lift x to ℕ using hx.1 with n
    have hnk : n < k := by omega
    change (ofRepSeq (fun _ : Fin k ↦ r) fun i ↦ (i : ℤ)).count ((⟨n, hnk⟩ : Fin k) : ℤ) = _
    rw [count_ofRepSeq_of_injective hinj,
      count_eq_one_of_mem (Finset.nodup _) (Finset.mem_val.mpr (Finset.mem_Icc.mpr hx)), mul_one]
  · have hnotmem : x ∉ (Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).val := by simpa [Finset.mem_Icc] using hx
    have hrange : x ∉ Set.range (fun i : Fin k ↦ (i : ℤ)) := by
      rintro ⟨i, rfl⟩; dsimp at hx; exact hx ⟨by omega, by omega⟩
    rw [count_ofRepSeq_eq_zero hrange, count_eq_zero.mpr hnotmem, mul_zero]

/-- Any integer multiset `𝒜` with `k` distinct elements each of multiplicity `r` admits a strictly
increasing parameterization `a : Fin k → ℤ` with `a i ∈ 𝒜` and `𝒜 = ofRepSeq (fun _ ↦ r) a`. -/
theorem exists_strictMono_ofRepSeq_const {k r : ℕ} {𝒜 : Multiset ℤ}
    (hdist : #𝒜.toFinset = k) (hmult : ∀ x ∈ 𝒜, 𝒜.count x = r) :
    ∃ a : Fin k → ℤ, StrictMono a ∧ (∀ i, a i ∈ 𝒜) ∧ 𝒜 = ofRepSeq (fun _ ↦ r) a := by
  let e : Fin k ≃o 𝒜.toFinset := 𝒜.toFinset.orderIsoOfFin hdist
  let a : Fin k → ℤ := fun i ↦ (e i : ℤ)
  have ha_mono : StrictMono a := fun _ _ hij ↦ e.strictMono hij
  have ha_mem : ∀ i, a i ∈ 𝒜 := fun i ↦ mem_toFinset.mp (e i).prop
  refine ⟨a, ha_mono, ha_mem, ?_⟩
  ext x
  by_cases hx : x ∈ 𝒜
  · let i : Fin k := e.symm ⟨x, mem_toFinset.mpr hx⟩
    have hai : a i = x := by simp [a, i]
    rw [hmult x hx, ← hai, count_ofRepSeq_of_injective ha_mono.injective]
  · have hrange : x ∉ Set.range a := by rintro ⟨i, rfl⟩; exact hx (ha_mem i)
    rw [count_eq_zero.mpr hx, count_ofRepSeq_eq_zero hrange]

/-- Splitting `ofRepSeq r a` at index `0` into `replicate (r 0) (a 0) + tailRepSeq r a` when
`1 ≤ k`. -/
theorem ofRepSeq_eq_replicate_add_tailRepSeq {k : ℕ} (hk : 1 ≤ k)
    (r : Fin k → ℕ) (a : Fin k → ℤ) :
    ofRepSeq r a = Multiset.replicate (r ⟨0, hk⟩) (a ⟨0, hk⟩) + tailRepSeq r a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [ofRepSeq_def, tailRepSeq_def, ofRepSeq_def, Fin.sum_univ_succ]
  rfl

/-- Filtering out `0` from `ofRepSeq r a` when `a 0 = 0` and `a` is strictly increasing recovers
`tailRepSeq r a`. -/
theorem filter_ne_zero_ofRepSeq_eq_tailRepSeq {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} {a : Fin k → ℤ}
    (ha0 : a ⟨0, hk⟩ = 0) (hmono : StrictMono a) :
    (ofRepSeq r a).filter (· ≠ 0) = tailRepSeq r a := by
  rw [ofRepSeq_eq_replicate_add_tailRepSeq hk r a, ha0, filter_add]
  have hrep : (Multiset.replicate (r ⟨0, hk⟩) (0 : ℤ)).filter (· ≠ 0) = 0 :=
    filter_eq_nil.mpr fun x hx ↦ by simp [eq_of_mem_replicate hx]
  have htail : (tailRepSeq r a).filter (· ≠ 0) = tailRepSeq r a := by
    rw [filter_eq_self]
    intro x hx
    rw [tailRepSeq_def, mem_ofRepSeq_iff] at hx
    obtain ⟨i, _, rfl⟩ := hx
    have hpos : 0 < a ⟨(i : ℕ) + 1, by omega⟩ :=
      ha0 ▸ hmono (by simp : (⟨0, hk⟩ : Fin k) < ⟨(i : ℕ) + 1, by omega⟩)
    exact hpos.ne'
  rw [hrep, htail, zero_add]

/-- The tail of `nonnegIntervalRepSeq r` equals `posIntervalRepSeq` of shifted multiplicities. -/
theorem tailRepSeq_nonnegIntervalRepSeq {k : ℕ} (r : Fin k → ℕ) :
    tailRepSeq r (fun i ↦ (i : ℤ)) =
      posIntervalRepSeq (fun i : Fin (k - 1) ↦ r ⟨(i : ℕ) + 1, by omega⟩) := by
  rw [tailRepSeq_def, posIntervalRepSeq_def]
  congr 1

/-- Upgrading a progression identity on `tailRepSeq r a` to `ofRepSeq r a` when `a 0 = 0` and
`a` is strictly increasing. -/
theorem ofRepSeq_eq_map_mul_nonnegIntervalRepSeq_of_tailRepSeq {k : ℕ} (hk : 2 ≤ k)
    {r : Fin k → ℕ} {a : Fin k → ℤ} (ha0 : a ⟨0, by omega⟩ = 0) (hmono : StrictMono a)
    (hr : ∀ i, 1 ≤ r i) {c : ℤ} (hc : 0 < c)
    (htail : tailRepSeq r a =
      (posIntervalRepSeq (fun i : Fin (k - 1) ↦ r ⟨(i : ℕ) + 1, by omega⟩)).map (c * ·)) :
    ofRepSeq r a = (nonnegIntervalRepSeq r).map (c * ·) := by
  rw [ofRepSeq_eq_map_mul_nonnegIntervalRepSeq_iff hmono hr hc]
  have ha'_mono : StrictMono (fun i : Fin (k - 1) ↦ a ⟨(i : ℕ) + 1, by omega⟩) :=
    fun _ _ hij ↦ hmono (Nat.add_lt_add_right hij 1)
  rw [tailRepSeq_def, ofRepSeq_eq_map_mul_posIntervalRepSeq_iff ha'_mono (fun _ ↦ hr _) hc] at htail
  intro i
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hi_pos
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, ha0]; simp
  · let j : Fin (k - 1) := ⟨(i : ℕ) - 1, by omega⟩
    have hj : (⟨(j : ℕ) + 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp [j]; omega)
    have hcast : ((j : ℤ) + 1) = (i : ℤ) := by dsimp [j]; omega
    have hstep := htail j
    rwa [hj, hcast] at hstep

/-! #### Section 1 subsequence-sum properties and full-sum boundary -/

/-- At threshold `0`, `subsumSetGe 0 (ofRepSeq r a)` equals `subsetSumSpan (ofRepSeq r a)`. -/
theorem subsumSetGe_zero_ofRepSeq {k : ℕ} (r : Fin k → ℕ) (a : Fin k → ℤ) :
    subsumSetGe 0 (ofRepSeq r a) = subsetSumSpan (ofRepSeq r a) :=
  subsumSetGe_zero (ofRepSeq r a)

/-- At threshold `0`, `subsumSetCompl 0 (ofRepSeq r a)` coincides with
`subsetSumSpan (ofRepSeq r a)`. -/
theorem subsumSetCompl_zero_ofRepSeq {k : ℕ} (r : Fin k → ℕ) (a : Fin k → ℤ) :
    subsumSetCompl 0 (ofRepSeq r a) = subsetSumSpan (ofRepSeq r a) :=
  subsumSetCompl_zero (ofRepSeq r a)

/-- Complementation duality on `ofRepSeq r a`: `Σ_α(r̄, 𝒜) = {∑ r_i a_i} - Σ^α(r̄, 𝒜)`. -/
theorem subsumSetGe_ofRepSeq_eq_singleton_sum_sub {k : ℕ} (α : ℕ)
    (r : Fin k → ℕ) (a : Fin k → ℤ) :
    subsumSetGe α (ofRepSeq r a) =
      ({∑ i, (r i : ℤ) * a i} : Finset ℤ) - subsumSetCompl α (ofRepSeq r a) := by
  rw [subsumSetGe_eq_singleton_sum_sub, sum_ofRepSeq]

/-- Complementation preserves subsequence-sum cardinality on `ofRepSeq r a`. -/
theorem card_subsumSetGe_ofRepSeq_eq_card_subsumSetCompl {k : ℕ} (α : ℕ)
    (r : Fin k → ℕ) (a : Fin k → ℤ) :
    #(subsumSetGe α (ofRepSeq r a)) = #(subsumSetCompl α (ofRepSeq r a)) :=
  card_subsumSetGe_eq_card_subsumSetCompl α (ofRepSeq r a)

/-- Antitonicity of `subsumSetGe · (ofRepSeq r a)` in the threshold `α`. -/
theorem subsumSetGe_ofRepSeq_anti {k : ℕ} {α α' : ℕ} (h : α ≤ α')
    (r : Fin k → ℕ) (a : Fin k → ℤ) :
    subsumSetGe α' (ofRepSeq r a) ⊆ subsumSetGe α (ofRepSeq r a) :=
  subsumSetGe_anti h

/-- Antitonicity of `subsumSetCompl · (ofRepSeq r a)` in the threshold `α`. -/
theorem subsumSetCompl_ofRepSeq_anti {k : ℕ} {α α' : ℕ} (h : α ≤ α')
    (r : Fin k → ℕ) (a : Fin k → ℤ) :
    subsumSetCompl α' (ofRepSeq r a) ⊆ subsumSetCompl α (ofRepSeq r a) :=
  subsumSetCompl_anti h

/-- At threshold `∑ i, r i`, `subsumSetGe · (ofRepSeq r a)` is the singleton `{∑ i, r_i a_i}`. -/
theorem subsumSetGe_ofRepSeq_sum_eq_singleton {k : ℕ} (r : Fin k → ℕ) (a : Fin k → ℤ) :
    subsumSetGe (∑ i, r i) (ofRepSeq r a) = {∑ i, (r i : ℤ) * a i} := by
  rw [← card_ofRepSeq r a, subsumSetGe_card, sum_ofRepSeq]

/-- At threshold `∑ i, r i`, `subsumSetGe · (ofRepSeq r a)` has cardinality `1`. -/
@[simp, grind =]
theorem card_subsumSetGe_ofRepSeq_sum {k : ℕ} (r : Fin k → ℕ) (a : Fin k → ℤ) :
    #(subsumSetGe (∑ i, r i) (ofRepSeq r a)) = 1 := by
  rw [subsumSetGe_ofRepSeq_sum_eq_singleton, Finset.card_singleton]

/-! ### Section 3.1: Direct problem for subsequence sums -/

/-! #### Unique interval index and step inequalities -/

/-- Uniqueness of the cumulative-multiplicity interval index `m` containing `α`. -/
theorem eq_of_mem_interval {k : ℕ} {r : Fin k → ℕ} {α m₁ m₂ : ℕ}
    (hlo₁ : (∑ i : Fin k with Fin.val i + 1 < m₁, r i) ≤ α)
    (hhi₁ : α < ∑ i : Fin k with Fin.val i < m₁, r i)
    (hlo₂ : (∑ i : Fin k with Fin.val i + 1 < m₂, r i) ≤ α)
    (hhi₂ : α < ∑ i : Fin k with Fin.val i < m₂, r i) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · have hsub : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m₁) ⊆
        (Finset.univ.filter fun i : Fin k ↦ Fin.val i + 1 < m₂) := fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
    have hsum := Finset.sum_le_sum_of_subset hsub (f := r)
    omega
  · rfl
  · have hsub : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m₂) ⊆
        (Finset.univ.filter fun i : Fin k ↦ Fin.val i + 1 < m₁) := fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
    have hsum := Finset.sum_le_sum_of_subset hsub (f := r)
    omega

/-- Existence and uniqueness of `m ∈ [1, k]` with `∑_{i + 1 < m} r_i ≤ α < ∑_{i < m} r_i` whenever
`α < ∑ i, r i`. -/
theorem existsUnique_mem_interval_of_lt_sum {k : ℕ} {r : Fin k → ℕ} {α : ℕ}
    (hα : α < ∑ i, r i) :
    ∃! m : ℕ, 1 ≤ m ∧ m ≤ k ∧
      (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α ∧
      α < ∑ i : Fin k with Fin.val i < m, r i := by
  classical
  have hflt_k : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < k) = Finset.univ := by ext i; simp
  have hex : ∃ m : ℕ, α < ∑ i : Fin k with Fin.val i < m, r i := ⟨k, by rwa [hflt_k]⟩
  let m := Nat.find hex
  have hm_spec : α < ∑ i : Fin k with Fin.val i < m, r i := Nat.find_spec hex
  have hmk : m ≤ k := Nat.find_min' hex (by rwa [hflt_k])
  have hm1 : 1 ≤ m := by
    by_contra hm0
    rw [show m = 0 by omega] at hm_spec
    simp at hm_spec
  have hlo : (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α := by
    have hmin := Nat.find_min hex (Nat.sub_lt hm1 Nat.zero_lt_one)
    have hflt : (Finset.univ.filter fun i : Fin k ↦ Fin.val i + 1 < m) =
        (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m - 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hflt]
    exact Nat.le_of_not_lt hmin
  exact ⟨m, ⟨hm1, hmk, hlo, hm_spec⟩, fun m' ⟨_, _, hlo', hhi'⟩ ↦
    eq_of_mem_interval hlo' hhi' hlo hm_spec⟩

/-- Existence and uniqueness of `m ∈ [1, k]` with `∑_{i + 1 < m} r_i ≤ α < ∑_{i < m} r_i` when
`1 ≤ k`, `∀ i, 1 ≤ r i`, and `α ≤ (∑ i, r i) - 1`. -/
theorem existsUnique_mem_interval_of_le_sum_sub_one {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) {α : ℕ} (hα : α ≤ (∑ i, r i) - 1) :
    ∃! m : ℕ, 1 ≤ m ∧ m ≤ k ∧
      (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α ∧
      α < ∑ i : Fin k with Fin.val i < m, r i := by
  have hsum_pos : 1 ≤ ∑ i, r i :=
    (hr ⟨0, hk⟩).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  exact existsUnique_mem_interval_of_lt_sum (by omega)

private lemma filter_lt_eq_insert {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m) =
      insert ⟨m - 1, by omega⟩ (Finset.univ.filter fun i : Fin k ↦ Fin.val i + 1 < m) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma sum_filter_lt_eq_add {M : Type*} [AddCommMonoid M] {k m : ℕ}
    (hm1 : 1 ≤ m) (hmk : m ≤ k) (f : Fin k → M) :
    (∑ i : Fin k with Fin.val i < m, f i) =
      f ⟨m - 1, by omega⟩ + ∑ i : Fin k with Fin.val i + 1 < m, f i := by
  rw [filter_lt_eq_insert hm1 hmk, Finset.sum_insert]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private def greedyMult {k : ℕ} (r : Fin k → ℕ) (m α : ℕ) (i : Fin k) : ℕ :=
  if Fin.val i + 1 < m then r i
  else if Fin.val i + 1 = m then α - ∑ j : Fin k with Fin.val j + 1 < m, r j
  else 0

private def greedyPrefix {k : ℕ} (r : Fin k → ℕ) (a : Fin k → ℤ) (m α : ℕ) : Multiset ℤ :=
  ofRepSeq (greedyMult r m α) a

private lemma greedyMult_le {k m α : ℕ} {r : Fin k → ℕ}
    (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hhi : α ≤ ∑ i : Fin k with Fin.val i < m, r i) (i : Fin k) :
    greedyMult r m α i ≤ r i := by
  dsimp [greedyMult]
  split_ifs with hlt heq
  · exact le_rfl
  · have hsum := sum_filter_lt_eq_add hm1 hmk r
    have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq]
    omega
  · exact Nat.zero_le _

private lemma sum_greedyPrefix_eq {k m α : ℕ} {r : Fin k → ℕ} (a : Fin k → ℤ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hlo : (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α) :
    (greedyPrefix r a m α).sum =
      (∑ i : Fin k with Fin.val i < m, (r i : ℤ) * a i) -
        ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) * a ⟨m - 1, by omega⟩ := by
  rw [show greedyPrefix r a m α = ofRepSeq (greedyMult r m α) a from rfl, sum_ofRepSeq]
  have hsplit : (∑ i : Fin k, (greedyMult r m α i : ℤ) * a i) =
      ∑ i : Fin k with Fin.val i < m, (greedyMult r m α i : ℤ) * a i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h0 : greedyMult r m α i = 0 := by dsimp [greedyMult]; split_ifs <;> omega
    simp [h0]
  rw [hsplit, sum_filter_lt_eq_add hm1 hmk, sum_filter_lt_eq_add hm1 hmk,
    sum_filter_lt_eq_add hm1 hmk (fun i ↦ (r i : ℤ))]
  have hmid : greedyMult r m α ⟨m - 1, by omega⟩ =
      α - ∑ j : Fin k with Fin.val j + 1 < m, r j := by
    dsimp [greedyMult]; split_ifs <;> omega
  have hprev : (∑ i : Fin k with Fin.val i + 1 < m, (greedyMult r m α i : ℤ) * a i) =
      ∑ i : Fin k with Fin.val i + 1 < m, (r i : ℤ) * a i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    simp only [greedyMult, hi.2, ↓reduceIte]
  have hcast : ((α - ∑ j : Fin k with Fin.val j + 1 < m, r j : ℕ) : ℤ) =
      (α : ℤ) - ∑ j : Fin k with Fin.val j + 1 < m, (r j : ℤ) := by
    rw [Nat.cast_sub hlo, Nat.cast_sum]
  rw [hmid, hprev, hcast]
  ring

private lemma sum_greedyMult {k m α : ℕ} {r : Fin k → ℕ}
    (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hlo : (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α) :
    ∑ i : Fin k, greedyMult r m α i = α := by
  have h := sum_greedyPrefix_eq (fun _ : Fin k ↦ (1 : ℤ)) hm1 hmk hlo
  rw [show greedyPrefix r (fun _ : Fin k ↦ (1 : ℤ)) m α =
    ofRepSeq (greedyMult r m α) (fun _ ↦ 1) from rfl, sum_ofRepSeq] at h
  simp only [mul_one, ← Nat.cast_sum] at h
  omega

private lemma sum_greedyPrefix_le_of_mem {k m α : ℕ} {a : Fin k → ℤ}
    (hpos : ∀ i, 0 < a i) (hmono : StrictMono a) {r : Fin k → ℕ}
    (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hlo : (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α)
    {x : ℤ} (hx : x ∈ subsumSetGe α (ofRepSeq r a)) :
    (greedyPrefix r a m α).sum ≤ x := by
  obtain ⟨T, hT, hcard, rfl⟩ := mem_subsumSetGe_iff.mp hx
  have hTeq := eq_ofRepSeq_count_of_le hmono.injective hT
  let idx_m : Fin k := ⟨m - 1, by omega⟩
  have hcardT : ∑ i : Fin k, T.count (a i) = T.card := by
    have hc := congr_arg Multiset.card hTeq; rw [card_ofRepSeq] at hc; exact hc.symm
  have hsumT : T.sum = ∑ i : Fin k, (T.count (a i) : ℤ) * a i := by
    have hs := congr_arg Multiset.sum hTeq; rwa [sum_ofRepSeq] at hs
  have hpt : ∀ i : Fin k,
      ((T.count (a i) : ℤ) - (greedyMult r m α i : ℤ)) * a idx_m ≤
        ((T.count (a i) : ℤ) - (greedyMult r m α i : ℤ)) * a i := by
    intro i
    dsimp [greedyMult]
    split_ifs with hlt heq
    · have hle_r : T.count (a i) ≤ r i :=
        (le_iff_count.mp hT (a i)).trans (count_ofRepSeq_of_injective hmono.injective i).le
      have hai : a i ≤ a idx_m := hmono.monotone (by simp [idx_m, Fin.le_iff_val_le_val]; omega)
      exact mul_le_mul_of_nonpos_left hai (by omega)
    · rw [show i = idx_m from Fin.ext (by dsimp [idx_m]; omega)]
    · have hai : a idx_m ≤ a i := hmono.monotone (by simp [idx_m, Fin.le_iff_val_le_val]; omega)
      exact mul_le_mul_of_nonneg_left hai (by omega)
  have hsum_ineq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  have hlhs : (0 : ℤ) ≤ ∑ i : Fin k,
      ((T.count (a i) : ℤ) - (greedyMult r m α i : ℤ)) * a idx_m := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
      hcardT, sum_greedyMult hm1 hmk hlo]
    exact mul_nonneg (by omega) (hpos idx_m).le
  have hrhs : (∑ i : Fin k, ((T.count (a i) : ℤ) - (greedyMult r m α i : ℤ)) * a i) =
      T.sum - (greedyPrefix r a m α).sum := by
    rw [show greedyPrefix r a m α = ofRepSeq (greedyMult r m α) a from rfl]
    simp only [sum_ofRepSeq, hsumT, ← Finset.sum_sub_distrib, sub_mul]
  linarith

private lemma card_subsumSetGe_add_le_of_erase_family {k α n : ℕ} {a : Fin k → ℤ}
    (hpos : ∀ i, 0 < a i) (hmono : StrictMono a) {r : Fin k → ℕ}
    {T₀ : Multiset ℤ} (hT₀_le : T₀ ≤ ofRepSeq r a) (hT₀_card : T₀.card = α)
    (hT₀_min : ∀ x ∈ subsumSetGe α (ofRepSeq r a), T₀.sum ≤ x)
    (hnk : n ≤ k) (hmem : ∀ j : Fin n, a ⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt hnk⟩ ∈ T₀) :
    #(subsumSetGe α (ofRepSeq r a)) + n ≤ #(subsumSetGe (α - 1) (ofRepSeq r a)) := by
  let g : Fin n → ℤ := fun j ↦ T₀.sum - a ⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt hnk⟩
  let F : Finset ℤ := Finset.univ.image g
  have hg_inj : Function.Injective g := fun j₁ j₂ hj ↦ by
    have ha_eq : a ⟨(j₁ : ℕ), Nat.lt_of_lt_of_le j₁.isLt hnk⟩ =
        a ⟨(j₂ : ℕ), Nat.lt_of_lt_of_le j₂.isLt hnk⟩ := by dsimp [g] at hj; linarith
    exact Fin.ext (Fin.mk.inj (hmono.injective ha_eq))
  have hF_sub : F ⊆ subsumSetGe (α - 1) (ofRepSeq r a) := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    let aj := a ⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt hnk⟩
    have haj : aj ∈ T₀ := hmem j
    refine mem_subsumSetGe_iff.mpr ⟨T₀.erase aj, (erase_le aj T₀).trans hT₀_le, ?_, ?_⟩
    · rw [card_erase_of_mem haj, hT₀_card, Nat.pred_eq_sub_one]
    · have hsum_cons : (aj ::ₘ T₀.erase aj).sum = T₀.sum := congr_arg Multiset.sum (cons_erase haj)
      rw [sum_cons] at hsum_cons; dsimp [g, aj] at hsum_cons ⊢; linarith
  have hdisj : Disjoint (subsumSetGe α (ofRepSeq r a)) F := by
    rw [Finset.disjoint_left]
    intro x hx hxF
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxF
    have hmin := hT₀_min _ hx
    have hapos := hpos ⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt hnk⟩
    dsimp [g] at hmin; linarith
  calc
    #(subsumSetGe α (ofRepSeq r a)) + n
      = #(subsumSetGe α (ofRepSeq r a)) + #F := by
          rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
    _ = #(subsumSetGe α (ofRepSeq r a) ∪ F) := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ #(subsumSetGe (α - 1) (ofRepSeq r a)) :=
        Finset.card_le_card (Finset.union_subset (subsumSetGe_anti (Nat.sub_le α 1)) hF_sub)

/-- At threshold `(∑ i, r i) - 1`, a strictly increasing positive sequence `ofRepSeq r a` with
`r i ≥ 1` has `#(subsumSetGe ((∑ i, r i) - 1) (ofRepSeq r a)) = k + 1`. -/
theorem card_subsumSetGe_ofRepSeq_sum_sub_one {k : ℕ} {a : Fin k → ℤ}
    (hpos : ∀ i, 0 < a i) (hmono : StrictMono a) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) :
    #(subsumSetGe ((∑ i, r i) - 1) (ofRepSeq r a)) = k + 1 := by
  apply le_antisymm
  · rw [card_subsumSetGe_eq_card_subsumSetCompl,
      subsumSetCompl_eq_subsumSetLe (by rw [card_ofRepSeq]; exact Nat.sub_le _ _), card_ofRepSeq]
    have hsub : subsumSetLe ((∑ i, r i) - ((∑ i, r i) - 1)) (ofRepSeq r a) ⊆
        insert 0 (ofRepSeq r a).toFinset := by
      intro x hx
      obtain ⟨T, hT, hTc, rfl⟩ := mem_subsumSetLe_iff.mp hx
      rcases Nat.eq_zero_or_pos T.card with h0 | h1
      · rw [card_eq_zero.mp h0, sum_zero]; exact Finset.mem_insert_self 0 _
      · obtain ⟨y, rfl⟩ := card_eq_one.mp (by omega : T.card = 1)
        rw [sum_singleton]
        exact Finset.mem_insert_of_mem (mem_toFinset.mpr (subset_of_le hT (mem_singleton_self y)))
    have h0not : (0 : ℤ) ∉ (ofRepSeq r a).toFinset := by
      rw [mem_toFinset, mem_ofRepSeq_iff]; rintro ⟨i, _, hi⟩; exact (hpos i).ne' hi
    calc
      #(subsumSetLe ((∑ i, r i) - ((∑ i, r i) - 1)) (ofRepSeq r a))
        ≤ #(insert 0 (ofRepSeq r a).toFinset) := Finset.card_le_card hsub
      _ = #(ofRepSeq r a).toFinset + 1 := Finset.card_insert_of_notMem h0not
      _ = k + 1 := by rw [card_toFinset_ofRepSeq hmono.injective hr]
  · have hmin : ∀ x ∈ subsumSetGe (∑ i, r i) (ofRepSeq r a), (ofRepSeq r a).sum ≤ x := by
      intro x hx
      rw [subsumSetGe_ofRepSeq_sum_eq_singleton, ← sum_ofRepSeq, Finset.mem_singleton] at hx
      exact hx.ge
    have hstep := card_subsumSetGe_add_le_of_erase_family hpos hmono le_rfl (card_ofRepSeq r a)
      hmin le_rfl (fun j ↦ mem_ofRepSeq_iff.mpr ⟨j, hr j, rfl⟩)
    rw [card_subsumSetGe_ofRepSeq_sum, add_comm] at hstep
    exact hstep

/-- Strict-interior step inequality: when `0 < a_1 < ⋯ < a_k`, `r_i ≥ 1`, `1 ≤ m ≤ k`, and
`∑_{i + 1 < m} r_i < α < ∑_{i < m} r_i`, lowering the threshold by `1` increases `#(Σ_α(r̄, 𝒜))`
by at least `m`. -/
theorem card_subsumSetGe_add_le_pred_of_lt {k : ℕ} {a : Fin k → ℤ}
    (hpos : ∀ i, 0 < a i) (hmono : StrictMono a) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hlo : (∑ i : Fin k with Fin.val i + 1 < m, r i) < α)
    (hhi : α < ∑ i : Fin k with Fin.val i < m, r i) :
    #(subsumSetGe α (ofRepSeq r a)) + m ≤ #(subsumSetGe (α - 1) (ofRepSeq r a)) := by
  refine card_subsumSetGe_add_le_of_erase_family hpos hmono
    (ofRepSeq_le_ofRepSeq_of_le (greedyMult_le hm1 hmk hhi.le) a)
    ((card_ofRepSeq _ a).trans (sum_greedyMult hm1 hmk hlo.le))
    (fun _ hx ↦ sum_greedyPrefix_le_of_mem hpos hmono hm1 hmk hlo.le hx) hmk ?_
  intro j
  rw [mem_ofRepSeq_iff]
  refine ⟨⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt hmk⟩, ?_, rfl⟩
  dsimp [greedyMult]
  split_ifs with hlt heq
  · exact hr _
  · omega
  · exfalso; have := j.isLt; omega

/-- Boundary step inequality: when `0 < a_1 < ⋯ < a_k`, `r_i ≥ 1`, `2 ≤ m ≤ k`, and
`α = ∑_{i + 1 < m} r_i`, lowering the threshold by `1` increases `#(Σ_α(r̄, 𝒜))` by at least
`m - 1`. -/
theorem card_subsumSetGe_add_pred_le_pred_of_eq {k : ℕ} {a : Fin k → ℤ}
    (hpos : ∀ i, 0 < a i) (hmono : StrictMono a) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α m : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ k)
    (hα : α = ∑ i : Fin k with Fin.val i + 1 < m, r i) :
    #(subsumSetGe α (ofRepSeq r a)) + (m - 1) ≤ #(subsumSetGe (α - 1) (ofRepSeq r a)) := by
  have hm1 : 1 ≤ m := by omega
  have hlo : (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α := hα.symm.le
  have hhi : α ≤ ∑ i : Fin k with Fin.val i < m, r i := by
    rw [hα, sum_filter_lt_eq_add hm1 hmk]; omega
  refine card_subsumSetGe_add_le_of_erase_family hpos hmono
    (ofRepSeq_le_ofRepSeq_of_le (greedyMult_le hm1 hmk hhi) a)
    ((card_ofRepSeq _ a).trans (sum_greedyMult hm1 hmk hlo))
    (fun _ hx ↦ sum_greedyPrefix_le_of_mem hpos hmono hm1 hmk hlo hx) (by omega) ?_
  intro j
  have hj_lt : (j : ℕ) + 1 < m := by have := j.isLt; omega
  rw [mem_ofRepSeq_iff]
  refine ⟨⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt (by omega)⟩, ?_, rfl⟩
  simp only [greedyMult, hj_lt, ↓reduceIte]
  exact hr _

/-! #### Sharp lower bound and tightness for positive sequences -/

private lemma posSubseqBound_step_boundary {k m : ℕ} (hmk : m + 1 ≤ k) (r : Fin k → ℕ) :
    (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
        (∑ i : Fin k with Fin.val i < m + 1, ((i : ℤ) + 1) * (r i : ℤ)) +
        (((m + 1 : ℕ) : ℤ) * ((∑ i : Fin k with Fin.val i < m + 1, (r i : ℤ)) -
          (∑ i : Fin k with Fin.val i < m, (r i : ℤ)))) + 1 + (m : ℤ) =
      (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
        (∑ i : Fin k with Fin.val i < m, ((i : ℤ) + 1) * (r i : ℤ)) +
        (m : ℤ) * 1 + 1 := by
  have h1 := sum_filter_lt_eq_add (Nat.le_add_left 1 m) hmk
    (fun i : Fin k ↦ ((i : ℤ) + 1) * (r i : ℤ))
  have h2 := sum_filter_lt_eq_add (Nat.le_add_left 1 m) hmk (fun i : Fin k ↦ (r i : ℤ))
  have hflt : (Finset.univ.filter fun i : Fin k ↦ Fin.val i + 1 < m + 1) =
      (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m) := by ext i; simp
  rw [hflt] at h1 h2
  have hidx : ((((⟨m + 1 - 1, by omega⟩ : Fin k) : ℤ) + 1) *
      (r ⟨m + 1 - 1, by omega⟩ : ℤ)) =
      ((m + 1 : ℕ) : ℤ) * (r ⟨m + 1 - 1, by omega⟩ : ℤ) := by congr 1
  rw [h1, h2, hidx]
  ring

/-- Sharp lower bound on `#(subsumSetGe α (ofRepSeq r a))` for any strictly increasing positive
sequence `a` and `α ≤ (∑ i, r i) - 1`, together with the cumulative-multiplicity interval index
`m ∈ [1, k]`. -/
theorem exists_index_and_le_card_subsumSetGe_of_pos {k : ℕ} (hk : 1 ≤ k)
    {a : Fin k → ℤ} (hpos : ∀ i, 0 < a i) (hmono : StrictMono a)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) {α : ℕ} (hα : α ≤ (∑ i, r i) - 1) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧
      (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α ∧
      α < ∑ i : Fin k with Fin.val i < m, r i ∧
      (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
        (∑ i : Fin k with Fin.val i < m, ((i : ℤ) + 1) * (r i : ℤ)) +
        (m : ℤ) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1 ≤
          (#(subsumSetGe α (ofRepSeq r a)) : ℤ) := by
  have hsum_pos : 1 ≤ ∑ i, r i :=
    (hr ⟨0, hk⟩).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  suffices hmain : ∀ d : ℕ, ∀ β : ℕ, β + d = (∑ i, r i) - 1 →
      ∀ m : ℕ, m ≤ k →
        (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ β →
        β < ∑ i : Fin k with Fin.val i < m, r i →
        (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
          (∑ i : Fin k with Fin.val i < m, ((i : ℤ) + 1) * (r i : ℤ)) +
          (m : ℤ) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (β : ℤ)) + 1 ≤
            (#(subsumSetGe β (ofRepSeq r a)) : ℤ) by
    obtain ⟨m, ⟨hm1, hmk, hlo, hhi⟩, -⟩ := existsUnique_mem_interval_of_le_sum_sub_one hk hr hα
    exact ⟨m, hm1, hmk, hlo, hhi, hmain ((∑ i, r i) - 1 - α) α (by omega) m hmk hlo hhi⟩
  intro d
  induction d with
  | zero =>
    intro β hβ m hmk _ hhi
    have hβ_eq : β = (∑ i, r i) - 1 := by omega
    have hmk_eq : m = k := by
      by_contra hne
      have hnotmem : (⟨k - 1, by omega⟩ : Fin k) ∉
          Finset.univ.filter (fun i : Fin k ↦ Fin.val i < m) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hle_sum : (∑ i : Fin k with Fin.val i < m, r i) + r ⟨k - 1, by omega⟩ ≤ ∑ i, r i := by
        rw [add_comm, ← Finset.sum_insert hnotmem]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hrk : 1 ≤ r ⟨k - 1, by omega⟩ := hr _
      omega
    have hflt_all : ∀ f : Fin k → ℤ, (∑ i : Fin k with Fin.val i < k, f i) = ∑ i : Fin k, f i :=
      fun _ ↦ by congr 1; ext i; simp
    rw [hmk_eq, hβ_eq, hflt_all, hflt_all, card_subsumSetGe_ofRepSeq_sum_sub_one hpos hmono hr,
      ← Nat.cast_sum, Nat.cast_sub hsum_pos]
    push_cast
    linarith
  | succ d ih =>
    intro β hβ m hmk hlo hhi
    have hm1 : 1 ≤ m := by
      by_contra hm0; rw [show m = 0 by omega] at hhi; simp at hhi
    by_cases hlt_curr : β + 1 < ∑ i : Fin k with Fin.val i < m, r i
    · have hlo_succ : (∑ i : Fin k with Fin.val i + 1 < m, r i) < β + 1 := by omega
      have hih := ih (β + 1) (by omega) m hmk hlo_succ.le hlt_curr
      have hstep := card_subsumSetGe_add_le_pred_of_lt hpos hmono hr hm1 hmk hlo_succ hlt_curr
      simp only [Nat.add_sub_cancel] at hstep
      have hstep_z : (#(subsumSetGe (β + 1) (ofRepSeq r a)) : ℤ) + (m : ℤ) ≤
          (#(subsumSetGe β (ofRepSeq r a)) : ℤ) := by exact_mod_cast hstep
      push_cast at hih
      linarith
    · have heq_curr : β + 1 = ∑ i : Fin k with Fin.val i < m, r i := by omega
      have hmk_lt : m < k := by
        by_contra hge
        have hflt : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < k) = Finset.univ := by
          ext i; simp
        rw [show m = k by omega, hflt] at heq_curr
        omega
      have hflt_m1 : (Finset.univ.filter fun i : Fin k ↦ Fin.val i + 1 < m + 1) =
          (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m) := by ext i; simp
      have hlo_m1 : (∑ i : Fin k with Fin.val i + 1 < m + 1, r i) = β + 1 := by
        rw [hflt_m1, heq_curr]
      have hhi_m1 : β + 1 < ∑ i : Fin k with Fin.val i < m + 1, r i := by
        rw [sum_filter_lt_eq_add (Nat.le_add_left 1 m) hmk_lt r, hflt_m1, ← heq_curr]
        have hr_pos := hr ⟨m + 1 - 1, by omega⟩
        omega
      have hih := ih (β + 1) (by omega) (m + 1) hmk_lt hlo_m1.le hhi_m1
      have hstep := card_subsumSetGe_add_pred_le_pred_of_eq hpos hmono hr
        (by omega : 2 ≤ m + 1) hmk_lt hlo_m1.symm
      simp only [Nat.add_sub_cancel] at hstep
      have hstep_z : (#(subsumSetGe (β + 1) (ofRepSeq r a)) : ℤ) + (m : ℤ) ≤
          (#(subsumSetGe β (ofRepSeq r a)) : ℤ) := by exact_mod_cast hstep
      have halg := posSubseqBound_step_boundary hmk_lt r
      have heq_curr_z : ((β + 1 : ℕ) : ℤ) = ∑ i : Fin k with Fin.val i < m, (r i : ℤ) := by
        exact_mod_cast heq_curr
      have hdiff_z : (∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (β : ℤ) = 1 := by
        push_cast at heq_curr_z; linarith
      rw [heq_curr_z] at hih
      rw [hdiff_z]
      linarith

/-- Given-`m` form of the positive subsequence-sum lower bound when `1 ≤ m ≤ k` and
`∑_{i + 1 < m} r_i ≤ α < ∑_{i < m} r_i`. -/
theorem le_card_subsumSetGe_of_pos_of_mem_interval {k : ℕ} {a : Fin k → ℤ}
    (hpos : ∀ i, 0 < a i) (hmono : StrictMono a) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hlo : (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α)
    (hhi : α < ∑ i : Fin k with Fin.val i < m, r i) :
    (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
      (∑ i : Fin k with Fin.val i < m, ((i : ℤ) + 1) * (r i : ℤ)) +
      (m : ℤ) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1 ≤
        (#(subsumSetGe α (ofRepSeq r a)) : ℤ) := by
  have hk : 1 ≤ k := hm1.trans hmk
  have hα_lt : α < ∑ i, r i :=
    hhi.trans_le (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  obtain ⟨m', _, _, hlo', hhi', hbound⟩ :=
    exists_index_and_le_card_subsumSetGe_of_pos hk hpos hmono hr (α := α) (by omega)
  rwa [eq_of_mem_interval hlo' hhi' hlo hhi] at hbound

/-- Tightness on `posIntervalRepSeq r` (`[1, k]_{r̄}`): `#(subsumSetGe α (posIntervalRepSeq r))`
attains the exact lower bound whenever `1 ≤ m ≤ k` and `∑_{i + 1 < m} r_i ≤ α < ∑_{i < m} r_i`. -/
theorem card_subsumSetGe_posIntervalRepSeq {k : ℕ} {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hlo : (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α)
    (hhi : α < ∑ i : Fin k with Fin.val i < m, r i) :
    (#(subsumSetGe α (posIntervalRepSeq r)) : ℤ) =
      (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
        (∑ i : Fin k with Fin.val i < m, ((i : ℤ) + 1) * (r i : ℤ)) +
        (m : ℤ) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1 := by
  let a : Fin k → ℤ := fun i ↦ (i : ℤ) + 1
  have hpos : ∀ i, 0 < a i := fun _ ↦ by dsimp [a]; omega
  have hmono : StrictMono a := fun _ _ hij ↦ by
    dsimp [a]; exact_mod_cast Nat.add_lt_add_right hij 1
  apply le_antisymm
  · let lo := (greedyPrefix r a m α).sum
    let hi := (posIntervalRepSeq r).sum
    have hsub : subsumSetGe α (posIntervalRepSeq r) ⊆ Finset.Icc lo hi := by
      intro x hx
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · rw [posIntervalRepSeq_def] at hx
        exact sum_greedyPrefix_le_of_mem hpos hmono hm1 hmk hlo hx
      · obtain ⟨T, hT, -, rfl⟩ := mem_subsumSetGe_iff.mp hx
        obtain ⟨U, hU⟩ := _root_.le_iff_exists_add.mp hT
        have hU_nonneg : 0 ≤ U.sum := sum_nonneg fun y hy ↦ by
          obtain ⟨i, -, rfl⟩ := mem_posIntervalRepSeq_iff.mp (hU ▸ mem_add.mpr (Or.inr hy))
          omega
        have hsum_eq : (posIntervalRepSeq r).sum = T.sum + U.sum := by rw [hU, sum_add]
        dsimp [hi]; linarith
    have hlo_le_hi : lo ≤ hi := by
      have hα_le : α ≤ (posIntervalRepSeq r).card := by
        rw [card_posIntervalRepSeq]
        exact hhi.le.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
      obtain ⟨x, hx⟩ := subsumSetGe_nonempty_iff.mpr hα_le
      exact (Finset.mem_Icc.mp (hsub hx)).1.trans (Finset.mem_Icc.mp (hsub hx)).2
    have hcard_le : (#(subsumSetGe α (posIntervalRepSeq r)) : ℤ) ≤ #(Finset.Icc lo hi) := by
      exact_mod_cast Finset.card_le_card hsub
    have hIcc : (#(Finset.Icc lo hi) : ℤ) = hi - lo + 1 := by rw [Int.card_Icc]; omega
    have hlo_val := sum_greedyPrefix_eq a hm1 hmk hlo
    have ham : a ⟨m - 1, by omega⟩ = (m : ℤ) := by dsimp [a]; omega
    have hhi_val : hi = ∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ) := by
      dsimp [hi]; rw [sum_posIntervalRepSeq]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hlo_val' : lo = (∑ i : Fin k with Fin.val i < m, ((i : ℤ) + 1) * (r i : ℤ)) -
        (m : ℤ) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) := by
      dsimp [lo]; rw [hlo_val, ham]
      have hcomm : (∑ i : Fin k with Fin.val i < m, (r i : ℤ) * a i) =
          ∑ i : Fin k with Fin.val i < m, ((i : ℤ) + 1) * (r i : ℤ) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm]; ring
    linarith
  · rw [posIntervalRepSeq_def]
    exact le_card_subsumSetGe_of_pos_of_mem_interval hpos hmono hr hm1 hmk hlo hhi

/-- Best-possible witness for the positive subsequence-sum lower bound: for every `1 ≤ k`,
`r : Fin k → ℕ` with `r i ≥ 1`, and `α ≤ (∑ i, r i) - 1`, there exists a strictly increasing
positive tuple `a : Fin k → ℤ` attaining equality. -/
theorem exists_pos_ofRepSeq_card_subsumSetGe_eq {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) {α : ℕ} (hα : α ≤ (∑ i, r i) - 1) :
    ∃ a : Fin k → ℤ, (∀ i, 0 < a i) ∧ StrictMono a ∧
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧
        (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α ∧
        α < ∑ i : Fin k with Fin.val i < m, r i ∧
        (#(subsumSetGe α (ofRepSeq r a)) : ℤ) =
          (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
            (∑ i : Fin k with Fin.val i < m, ((i : ℤ) + 1) * (r i : ℤ)) +
            (m : ℤ) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1 := by
  obtain ⟨m, ⟨hm1, hmk, hlo, hhi⟩, -⟩ := existsUnique_mem_interval_of_le_sum_sub_one hk hr hα
  refine ⟨fun i ↦ (i : ℤ) + 1, fun _ ↦ by dsimp; omega,
    fun _ _ hij ↦ by dsimp; exact_mod_cast Nat.add_lt_add_right hij 1, m, hm1, hmk, hlo, hhi, ?_⟩
  rw [← posIntervalRepSeq_def]
  exact card_subsumSetGe_posIntervalRepSeq hr hm1 hmk hlo hhi

/-! #### Zero-multiplicity reduction and sharp lower bound for nonnegative sequences with `0` -/

/-- When `1 ≤ k`, `a 0 = 0`, `a` is strictly increasing, and `α ≤ r 0`, the complementary sumset
`subsumSetCompl α (ofRepSeq r a)` reduces to `subsumSetCompl 0 (tailRepSeq r a)`. -/
theorem subsumSetCompl_ofRepSeq_eq_tail_zero {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℕ} {a : Fin k → ℤ} (ha0 : a ⟨0, hk⟩ = 0) (hmono : StrictMono a)
    {α : ℕ} (hα : α ≤ r ⟨0, hk⟩) :
    subsumSetCompl α (ofRepSeq r a) = subsumSetCompl 0 (tailRepSeq r a) := by
  have hcount : (ofRepSeq r a).count 0 = r ⟨0, hk⟩ := by
    rw [← ha0, count_ofRepSeq_of_injective hmono.injective]
  rw [subsumSetCompl_eq_filter_ne_zero_zero (hcount ▸ hα),
    filter_ne_zero_ofRepSeq_eq_tailRepSeq hk ha0 hmono]

/-- When `1 ≤ k`, `a 0 = 0`, `a` is strictly increasing, and `r 0 ≤ α`, the complementary sumset
`subsumSetCompl α (ofRepSeq r a)` reduces to `subsumSetCompl (α - r 0) (tailRepSeq r a)`. -/
theorem subsumSetCompl_ofRepSeq_eq_tail_sub {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℕ} {a : Fin k → ℤ} (ha0 : a ⟨0, hk⟩ = 0) (hmono : StrictMono a)
    {α : ℕ} (hα : r ⟨0, hk⟩ ≤ α) :
    subsumSetCompl α (ofRepSeq r a) = subsumSetCompl (α - r ⟨0, hk⟩) (tailRepSeq r a) := by
  have hcount : (ofRepSeq r a).count 0 = r ⟨0, hk⟩ := by
    rw [← ha0, count_ofRepSeq_of_injective hmono.injective]
  conv_lhs => rw [show α = (ofRepSeq r a).count 0 + (α - r ⟨0, hk⟩) by omega]
  rw [subsumSetCompl_count_zero_add, filter_ne_zero_ofRepSeq_eq_tailRepSeq hk ha0 hmono]

private lemma sum_shift_tail_weight {k : ℕ} (hk : 1 ≤ k) (r : Fin k → ℕ) :
    (∑ j : Fin (k - 1), ((j : ℤ) + 1) * (r ⟨(j : ℕ) + 1, by omega⟩ : ℤ)) =
      ∑ i : Fin k, (i : ℤ) * (r i : ℤ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rfl

private lemma sum_filter_lt_shift_tail {M : Type*} [AddCommMonoid M] {k m : ℕ}
    (hm2 : 2 ≤ m) (hmk : m ≤ k) (f : Fin k → M) :
    (∑ i : Fin k with Fin.val i < m, f i) =
      f ⟨0, by omega⟩ +
        ∑ j : Fin (k - 1) with Fin.val j < m - 1, f ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have hflt : (Finset.univ.filter fun i : Fin (n + 1) ↦ Fin.val i < m) =
      insert (0 : Fin (n + 1))
        ((Finset.univ.filter fun j : Fin n ↦ Fin.val j < m - 1).map
          ⟨Fin.succ, Fin.succ_injective n⟩) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, Finset.mem_insert,
        true_or, iff_true]
      omega
    · intro j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Finset.mem_insert,
        Fin.succ_ne_zero, false_or, Finset.mem_map]
      exact ⟨fun hj ↦ ⟨j, by omega, rfl⟩, fun ⟨j', hj', heq⟩ ↦ Fin.succ_inj.mp heq ▸ by omega⟩
  rw [hflt, Finset.sum_insert, Finset.sum_map]
  · rfl
  · simp

private lemma zero_first_tail_reduction {k : ℕ} (hk : 2 ≤ k)
    {a : Fin k → ℤ} (ha0 : a ⟨0, by omega⟩ = 0) (hmono : StrictMono a)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hlo : (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α)
    (hhi : α < ∑ i : Fin k with Fin.val i < m, r i) :
    ∃ (α' m' : ℕ), 1 ≤ m' ∧ m' ≤ k - 1 ∧
      (∑ j : Fin (k - 1) with Fin.val j + 1 < m', r ⟨(j : ℕ) + 1, by omega⟩) ≤ α' ∧
      α' < (∑ j : Fin (k - 1) with Fin.val j < m', r ⟨(j : ℕ) + 1, by omega⟩) ∧
      #(subsumSetGe α (ofRepSeq r a)) = #(subsumSetGe α' (tailRepSeq r a)) ∧
      (∑ j : Fin (k - 1), ((j : ℤ) + 1) * (r ⟨(j : ℕ) + 1, by omega⟩ : ℤ)) -
        (∑ j : Fin (k - 1) with Fin.val j < m',
          ((j : ℤ) + 1) * (r ⟨(j : ℕ) + 1, by omega⟩ : ℤ)) +
        (m' : ℤ) * ((∑ j : Fin (k - 1) with Fin.val j < m',
          (r ⟨(j : ℕ) + 1, by omega⟩ : ℤ)) - (α' : ℤ)) + 1 =
        (∑ i : Fin k, (i : ℤ) * (r i : ℤ)) -
          (∑ i : Fin k with Fin.val i < m, (i : ℤ) * (r i : ℤ)) +
          ((m : ℤ) - 1) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1 := by
  have htot := sum_shift_tail_weight (by omega) r
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hflt1 : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < 1) = {⟨0, by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    have hf : (Finset.univ.filter fun j : Fin (k - 1) ↦ Fin.val j < 1) = {⟨0, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    have hhi0 : α < r ⟨0, by omega⟩ := by rwa [hflt1, Finset.sum_singleton] at hhi
    have hcompl := subsumSetCompl_ofRepSeq_eq_tail_zero (by omega) ha0 hmono hhi0.le
    refine ⟨0, 1, le_rfl, by omega, by simp,
      by rw [hf, Finset.sum_singleton]; exact hr _, ?_, ?_⟩
    · rw [card_subsumSetGe_eq_card_subsumSetCompl, card_subsumSetGe_eq_card_subsumSetCompl, hcompl]
    · rw [hf, Finset.sum_singleton, Finset.sum_singleton, hflt1, Finset.sum_singleton,
        Finset.sum_singleton, htot]
      simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, sub_zero, Nat.cast_one, sub_self]
      ring
  · have hr0_le : r ⟨0, by omega⟩ ≤ α := by
      have h0_mem : (⟨0, by omega⟩ : Fin k) ∈
          Finset.univ.filter (fun i : Fin k ↦ Fin.val i + 1 < m) := by simp [hm2]
      exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0_mem).trans hlo
    have hcompl := subsumSetCompl_ofRepSeq_eq_tail_sub (by omega) ha0 hmono hr0_le
    refine ⟨α - r ⟨0, by omega⟩, m - 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le (by omega : 2 ≤ m) with rfl | hm3
      · simp
      · have hs := sum_filter_lt_shift_tail (by omega : 2 ≤ m - 1) (by omega) r
        have hf1 : (Finset.univ.filter fun i : Fin k ↦ Fin.val i + 1 < m) =
            (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m - 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hf2 : (Finset.univ.filter fun j : Fin (k - 1) ↦ Fin.val j + 1 < m - 1) =
            (Finset.univ.filter fun j : Fin (k - 1) ↦ Fin.val j < m - 1 - 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hf1, hs] at hlo
        rw [hf2]
        omega
    · have hs := sum_filter_lt_shift_tail hm2 hmk r
      rw [hs] at hhi
      omega
    · rw [card_subsumSetGe_eq_card_subsumSetCompl, card_subsumSetGe_eq_card_subsumSetCompl, hcompl]
    · have hpart_w := sum_filter_lt_shift_tail hm2 hmk (fun i : Fin k ↦ (i : ℤ) * (r i : ℤ))
      have hpart_r := sum_filter_lt_shift_tail hm2 hmk (fun i : Fin k ↦ (r i : ℤ))
      have hm_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      have hα_cast : ((α - r ⟨0, by omega⟩ : ℕ) : ℤ) = (α : ℤ) - (r ⟨0, by omega⟩ : ℤ) :=
        Nat.cast_sub hr0_le
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one] at hpart_w
      rw [hm_cast, hα_cast, htot, hpart_w, hpart_r]
      ring

/-- Given-`m` form of the subsequence-sum lower bound for strictly increasing sequences starting
at `a 0 = 0` (`2 ≤ k`), when `1 ≤ m ≤ k` and `∑_{i + 1 < m} r_i ≤ α < ∑_{i < m} r_i`. -/
theorem le_card_subsumSetGe_of_zero_first_of_mem_interval {k : ℕ} (hk : 2 ≤ k)
    {a : Fin k → ℤ} (ha0 : a ⟨0, by omega⟩ = 0) (hmono : StrictMono a)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hlo : (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α)
    (hhi : α < ∑ i : Fin k with Fin.val i < m, r i) :
    (∑ i : Fin k, (i : ℤ) * (r i : ℤ)) -
      (∑ i : Fin k with Fin.val i < m, (i : ℤ) * (r i : ℤ)) +
      ((m : ℤ) - 1) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1 ≤
        (#(subsumSetGe α (ofRepSeq r a)) : ℤ) := by
  obtain ⟨α', m', hm'1, hm'k, hlo', hhi', hcard_eq, hval_eq⟩ :=
    zero_first_tail_reduction hk ha0 hmono hr hm1 hmk hlo hhi
  have ha'_pos : ∀ j : Fin (k - 1), 0 < a ⟨(j : ℕ) + 1, by omega⟩ := fun j ↦
    ha0 ▸ hmono (by simp : (⟨0, by omega⟩ : Fin k) < ⟨(j : ℕ) + 1, by omega⟩)
  have ha'_mono : StrictMono (fun j : Fin (k - 1) ↦ a ⟨(j : ℕ) + 1, by omega⟩) :=
    fun _ _ hj ↦ hmono (Nat.add_lt_add_right hj 1)
  rw [hcard_eq, tailRepSeq_def, ← hval_eq]
  exact le_card_subsumSetGe_of_pos_of_mem_interval ha'_pos ha'_mono (fun _ ↦ hr _)
    hm'1 hm'k hlo' hhi'

/-- Sharp lower bound on `#(subsumSetGe α (ofRepSeq r a))` for any strictly increasing nonnegative
sequence `a` with `2 ≤ k`, `a 0 = 0`, `r i ≥ 1`, and `α ≤ (∑ i, r i) - 1`. -/
theorem exists_index_and_le_card_subsumSetGe_of_zero_first {k : ℕ} (hk : 2 ≤ k)
    {a : Fin k → ℤ} (ha0 : a ⟨0, by omega⟩ = 0) (hmono : StrictMono a)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) {α : ℕ} (hα : α ≤ (∑ i, r i) - 1) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧
      (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α ∧
      α < ∑ i : Fin k with Fin.val i < m, r i ∧
      (∑ i : Fin k, (i : ℤ) * (r i : ℤ)) -
        (∑ i : Fin k with Fin.val i < m, (i : ℤ) * (r i : ℤ)) +
        ((m : ℤ) - 1) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1 ≤
          (#(subsumSetGe α (ofRepSeq r a)) : ℤ) := by
  obtain ⟨m, ⟨hm1, hmk, hlo, hhi⟩, -⟩ :=
    existsUnique_mem_interval_of_le_sum_sub_one (by omega) hr hα
  exact ⟨m, hm1, hmk, hlo, hhi,
    le_card_subsumSetGe_of_zero_first_of_mem_interval hk ha0 hmono hr hm1 hmk hlo hhi⟩

/-- Tightness on `nonnegIntervalRepSeq r` (`[0, k - 1]_{r̄}`): when `2 ≤ k`, `1 ≤ m ≤ k`, and
`∑_{i + 1 < m} r_i ≤ α < ∑_{i < m} r_i`, `#(subsumSetGe α (nonnegIntervalRepSeq r))` equals the
sharp lower bound. -/
theorem card_subsumSetGe_nonnegIntervalRepSeq {k : ℕ} (hk : 2 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hlo : (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α)
    (hhi : α < ∑ i : Fin k with Fin.val i < m, r i) :
    (#(subsumSetGe α (nonnegIntervalRepSeq r)) : ℤ) =
      (∑ i : Fin k, (i : ℤ) * (r i : ℤ)) -
        (∑ i : Fin k with Fin.val i < m, (i : ℤ) * (r i : ℤ)) +
        ((m : ℤ) - 1) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1 := by
  have hmono : StrictMono (fun i : Fin k ↦ (i : ℤ)) := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  obtain ⟨α', m', hm'1, hm'k, hlo', hhi', hcard_eq, hval_eq⟩ :=
    zero_first_tail_reduction hk rfl hmono hr hm1 hmk hlo hhi
  rw [nonnegIntervalRepSeq_def, hcard_eq, tailRepSeq_nonnegIntervalRepSeq, ← hval_eq]
  exact card_subsumSetGe_posIntervalRepSeq (fun _ ↦ hr _) hm'1 hm'k hlo' hhi'

/-- Best-possible witness for nonnegative subsequence sums containing `0`: for every `2 ≤ k`,
`r : Fin k → ℕ` with `r i ≥ 1`, and `α ≤ (∑ i, r i) - 1`, there exists a strictly increasing
tuple `a : Fin k → ℤ` with `a 0 = 0` attaining equality. -/
theorem exists_zero_first_ofRepSeq_card_subsumSetGe_eq {k : ℕ} (hk : 2 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) {α : ℕ} (hα : α ≤ (∑ i, r i) - 1) :
    ∃ a : Fin k → ℤ, a ⟨0, by omega⟩ = 0 ∧ StrictMono a ∧
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧
        (∑ i : Fin k with Fin.val i + 1 < m, r i) ≤ α ∧
        α < ∑ i : Fin k with Fin.val i < m, r i ∧
        (#(subsumSetGe α (ofRepSeq r a)) : ℤ) =
          (∑ i : Fin k, (i : ℤ) * (r i : ℤ)) -
            (∑ i : Fin k with Fin.val i < m, (i : ℤ) * (r i : ℤ)) +
            ((m : ℤ) - 1) * ((∑ i : Fin k with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1 := by
  obtain ⟨m, ⟨hm1, hmk, hlo, hhi⟩, -⟩ :=
    existsUnique_mem_interval_of_le_sum_sub_one (by omega) hr hα
  refine ⟨fun i ↦ (i : ℤ), rfl, fun _ _ hij ↦ Nat.cast_lt.mpr hij, m, hm1, hmk, hlo, hhi, ?_⟩
  rw [← nonnegIntervalRepSeq_def]
  exact card_subsumSetGe_nonnegIntervalRepSeq hk hr hm1 hmk hlo hhi

/-! #### Uniform-multiplicity subsequence sums and Corollary 3.2, Eq. `(3.8)` -/

private lemma sum_fin_add_one_int (n : ℕ) :
    (∑ i : Fin n, ((i : ℤ) + 1)) = ((n : ℤ) * ((n : ℤ) + 1)) / 2 := by
  have htwo : (n : ℤ) * ((n : ℤ) + 1) = 2 * ∑ i : Fin n, ((i : ℤ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      linarith
  rw [htwo, Int.mul_ediv_cancel_left _ (by decide)]

private lemma sum_fin_val_int (n : ℕ) :
    (∑ i : Fin n, (i : ℤ)) = (((n : ℤ) - 1) * (n : ℤ)) / 2 := by
  have htwo : ((n : ℤ) - 1) * (n : ℤ) = 2 * ∑ i : Fin n, (i : ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      linarith
  rw [htwo, Int.mul_ediv_cancel_left _ (by decide)]

private lemma sum_filter_lt_eq_sum_fin {M : Type*} [AddCommMonoid M] {k m : ℕ}
    (hmk : m ≤ k) (f : ℕ → M) :
    (∑ i : Fin k with Fin.val i < m, f (i : ℕ)) = ∑ j : Fin m, f (j : ℕ) := by
  have hmap : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m) =
      Finset.univ.map ⟨fun j : Fin m ↦ ⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt hmk⟩,
        fun _ _ hj ↦ Fin.ext (Fin.mk.inj hj)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hi ↦ ⟨⟨(i : ℕ), hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hmap, Finset.sum_map]
  rfl

private lemma const_mult_interval_bounds {k r α m : ℕ}
    (hm1 : 1 ≤ m) (hmk : m ≤ k) (hm_lo : (m - 1) * r ≤ α) (hm_hi : α < m * r) :
    (∑ i : Fin k with Fin.val i + 1 < m, r) ≤ α ∧
      α < ∑ i : Fin k with Fin.val i < m, r := by
  have h1 : (Finset.univ.filter fun i : Fin k ↦ Fin.val i + 1 < m) =
      (Finset.univ.filter fun i : Fin k ↦ Fin.val i < m - 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [h1, sum_filter_lt_eq_sum_fin (by omega : m - 1 ≤ k) (fun _ ↦ r),
    sum_filter_lt_eq_sum_fin hmk (fun _ ↦ r)]
  simpa [Finset.sum_const, smul_eq_mul] using ⟨hm_lo, hm_hi⟩

private lemma pos_const_mult_bound_eq {k r α m : ℕ} (hmk : m ≤ k) :
    (∑ i : Fin k, ((i : ℤ) + 1) * (r : ℤ)) -
        (∑ i : Fin k with Fin.val i < m, ((i : ℤ) + 1) * (r : ℤ)) +
        (m : ℤ) * ((∑ i : Fin k with Fin.val i < m, (r : ℤ)) - (α : ℤ)) + 1 =
      (r : ℤ) * (((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((m : ℤ) * ((m : ℤ) + 1)) / 2) +
        (m : ℤ) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1 := by
  rw [← Finset.sum_mul, sum_fin_add_one_int,
    sum_filter_lt_eq_sum_fin hmk (fun n ↦ ((n : ℤ) + 1) * (r : ℤ)),
    ← Finset.sum_mul, sum_fin_add_one_int,
    sum_filter_lt_eq_sum_fin hmk (fun _ ↦ (r : ℤ))]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private lemma nonneg_const_mult_bound_eq {k r α m : ℕ} (hmk : m ≤ k) :
    (∑ i : Fin k, (i : ℤ) * (r : ℤ)) -
        (∑ i : Fin k with Fin.val i < m, (i : ℤ) * (r : ℤ)) +
        ((m : ℤ) - 1) * ((∑ i : Fin k with Fin.val i < m, (r : ℤ)) - (α : ℤ)) + 1 =
      (r : ℤ) * ((((k : ℤ) - 1) * (k : ℤ)) / 2 - (((m : ℤ) - 1) * (m : ℤ)) / 2) +
        ((m : ℤ) - 1) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1 := by
  rw [← Finset.sum_mul, sum_fin_val_int,
    sum_filter_lt_eq_sum_fin hmk (fun n ↦ (n : ℤ) * (r : ℤ)),
    ← Finset.sum_mul, sum_fin_val_int,
    sum_filter_lt_eq_sum_fin hmk (fun _ ↦ (r : ℤ))]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Sharp lower bound on `#(subsumSetGe α 𝒜)` for a multiset `𝒜` of `k ≥ 2` distinct positive
integers each of multiplicity `r ≥ 1`, when `(m - 1) r ≤ α < m r`. -/
theorem le_card_subsumSetGe_of_pos_const_mult {k r α m : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hα : α < r * k)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) (hm_lo : (m - 1) * r ≤ α) (hm_hi : α < m * r)
    {𝒜 : Multiset ℤ} (hpos : ∀ x ∈ 𝒜, 0 < x)
    (hdist : #𝒜.toFinset = k) (hmult : ∀ x ∈ 𝒜, 𝒜.count x = r) :
    (r : ℤ) * (((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((m : ℤ) * ((m : ℤ) + 1)) / 2) +
      (m : ℤ) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1 ≤ (#(subsumSetGe α 𝒜) : ℤ) := by
  obtain ⟨a, hmono, ha_mem, rfl⟩ := exists_strictMono_ofRepSeq_const hdist hmult
  have hα_le : α ≤ (∑ _i : Fin k, r) - 1 := by
    have : ∑ _i : Fin k, r = r * k := by simp [mul_comm]
    omega
  obtain ⟨m', _, _, hlo', hhi', hbound⟩ :=
    exists_index_and_le_card_subsumSetGe_of_pos (Nat.one_le_of_lt hk)
      (fun i ↦ hpos (a i) (ha_mem i)) hmono (fun _ ↦ hr) hα_le
  obtain ⟨hlo, hhi⟩ := const_mult_interval_bounds hm1 hmk hm_lo hm_hi
  rwa [eq_of_mem_interval hlo' hhi' hlo hhi, pos_const_mult_bound_eq hmk] at hbound

/-- Exact evaluation of `#(subsumSetGe α (r • (Finset.Icc (1 : ℤ) k).val))` when `1 ≤ r`,
`1 ≤ m ≤ k`, and `(m - 1) r ≤ α < m r`. -/
theorem card_subsumSetGe_nsmul_Icc_one {k r α m : ℕ}
    (hr : 1 ≤ r) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hm_lo : (m - 1) * r ≤ α) (hm_hi : α < m * r) :
    (#(subsumSetGe α (r • (Finset.Icc (1 : ℤ) k).val)) : ℤ) =
      (r : ℤ) * (((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((m : ℤ) * ((m : ℤ) + 1)) / 2) +
        (m : ℤ) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1 := by
  obtain ⟨hlo, hhi⟩ := const_mult_interval_bounds hm1 hmk hm_lo hm_hi
  rw [← posIntervalRepSeq_const, card_subsumSetGe_posIntervalRepSeq (fun _ ↦ hr) hm1 hmk hlo hhi,
    pos_const_mult_bound_eq hmk]

/-- Best-possible witness for positive uniform-multiplicity subsequence sums. -/
theorem exists_pos_const_mult_card_subsumSetGe_eq {k r α m : ℕ}
    (hr : 1 ≤ r) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hm_lo : (m - 1) * r ≤ α) (hm_hi : α < m * r) :
    ∃ 𝒜 : Multiset ℤ, (∀ x ∈ 𝒜, 0 < x) ∧ #𝒜.toFinset = k ∧ (∀ x ∈ 𝒜, 𝒜.count x = r) ∧
      (#(subsumSetGe α 𝒜) : ℤ) =
        (r : ℤ) * (((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((m : ℤ) * ((m : ℤ) + 1)) / 2) +
          (m : ℤ) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1 := by
  have hinj : Function.Injective (fun i : Fin k ↦ (i : ℤ) + 1) := fun i j hij ↦ by
    change (i : ℤ) + 1 = (j : ℤ) + 1 at hij; exact Fin.ext (by omega)
  refine ⟨posIntervalRepSeq (fun _ : Fin k ↦ r), ?_, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨i, -, rfl⟩ := mem_posIntervalRepSeq_iff.mp hx; omega
  · rw [posIntervalRepSeq_def]; exact card_toFinset_ofRepSeq hinj (fun _ ↦ hr)
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_posIntervalRepSeq_iff.mp hx
    exact posIntervalRepSeq_def _ ▸ count_ofRepSeq_of_injective hinj i
  · rw [posIntervalRepSeq_const]
    exact card_subsumSetGe_nsmul_Icc_one hr hm1 hmk hm_lo hm_hi

/-- Explicit counterexample to the printed formula `(3.8)` in Corollary 3.2 of `arXiv:1909.00194v1`:
`k = 2`, `r = 1`, `α = 0`, `m = 1`, and `𝒜 = {0, 1}` satisfy all hypotheses, yet
`#(subsumSetGe 0 𝒜) = 2` is strictly smaller than
`r [k(k + 1)/2 - m(m + 1)/2] + (m - 1)(mr - α) + 1 = 3`. -/
theorem exists_counterexample_source_eqn_3_8 :
    ∃ (k r α m : ℕ) (𝒜 : Multiset ℤ),
      2 ≤ k ∧ 1 ≤ r ∧ α < r * k ∧ 1 ≤ m ∧ m ≤ k ∧ (m - 1) * r ≤ α ∧ α < m * r ∧
        (∀ x ∈ 𝒜, 0 ≤ x) ∧ (0 : ℤ) ∈ 𝒜 ∧ #𝒜.toFinset = k ∧ (∀ x ∈ 𝒜, 𝒜.count x = r) ∧
        (#(subsumSetGe α 𝒜) : ℤ) <
          (r : ℤ) * (((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((m : ℤ) * ((m : ℤ) + 1)) / 2) +
            ((m : ℤ) - 1) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1 :=
  ⟨2, 1, 0, 1, {0, 1}, by decide⟩

/-- Negation of the universally quantified printed claim `(3.8)` in Corollary 3.2 of
`arXiv:1909.00194v1`. -/
theorem not_le_card_subsumSetGe_source_eqn_3_8 :
    ¬ ∀ (k r α m : ℕ) (𝒜 : Multiset ℤ),
      2 ≤ k → 1 ≤ r → α < r * k → 1 ≤ m → m ≤ k → (m - 1) * r ≤ α → α < m * r →
        (∀ x ∈ 𝒜, 0 ≤ x) → (0 : ℤ) ∈ 𝒜 → #𝒜.toFinset = k → (∀ x ∈ 𝒜, 𝒜.count x = r) →
        (r : ℤ) * (((k : ℤ) * ((k : ℤ) + 1)) / 2 - ((m : ℤ) * ((m : ℤ) + 1)) / 2) +
          ((m : ℤ) - 1) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1 ≤ (#(subsumSetGe α 𝒜) : ℤ) := by
  intro hall
  obtain ⟨k, r, α, m, 𝒜, hk, hr, hα, hm1, hmk, hlo, hhi, hnn, h0, hdist, hmult, hlt⟩ :=
    exists_counterexample_source_eqn_3_8
  exact not_le_of_gt hlt (hall k r α m 𝒜 hk hr hα hm1 hmk hlo hhi hnn h0 hdist hmult)

/-- Repaired sharp lower bound on `#(subsumSetGe α 𝒜)` for a multiset `𝒜` of `k ≥ 2` distinct
nonnegative integers containing `0` each of multiplicity `r ≥ 1`, when `(m - 1) r ≤ α < m r`:
`r [((k - 1)k)/2 - ((m - 1)m)/2] + (m - 1)(mr - α) + 1 ≤ #(subsumSetGe α 𝒜)`. -/
theorem le_card_subsumSetGe_of_nonneg_const_mult {k r α m : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hα : α < r * k)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) (hm_lo : (m - 1) * r ≤ α) (hm_hi : α < m * r)
    {𝒜 : Multiset ℤ} (hnonneg : ∀ x ∈ 𝒜, 0 ≤ x) (h0 : (0 : ℤ) ∈ 𝒜)
    (hdist : #𝒜.toFinset = k) (hmult : ∀ x ∈ 𝒜, 𝒜.count x = r) :
    (r : ℤ) * ((((k : ℤ) - 1) * (k : ℤ)) / 2 - (((m : ℤ) - 1) * (m : ℤ)) / 2) +
      ((m : ℤ) - 1) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1 ≤ (#(subsumSetGe α 𝒜) : ℤ) := by
  obtain ⟨a, hmono, ha_mem, h𝒜_eq⟩ := exists_strictMono_ofRepSeq_const hdist hmult
  have ha0 : a ⟨0, by omega⟩ = 0 := by
    obtain ⟨i, -, hi⟩ := mem_ofRepSeq_iff.mp (h𝒜_eq ▸ h0)
    have h0le : (⟨0, by omega⟩ : Fin k) ≤ i := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    exact le_antisymm (hi ▸ hmono.monotone h0le) (hnonneg _ (ha_mem ⟨0, by omega⟩))
  rw [h𝒜_eq]
  have hα_le : α ≤ (∑ _i : Fin k, r) - 1 := by
    have : ∑ _i : Fin k, r = r * k := by simp [mul_comm]
    omega
  obtain ⟨m', _, _, hlo', hhi', hbound⟩ :=
    exists_index_and_le_card_subsumSetGe_of_zero_first hk ha0 hmono (fun _ ↦ hr) hα_le
  obtain ⟨hlo, hhi⟩ := const_mult_interval_bounds hm1 hmk hm_lo hm_hi
  rwa [eq_of_mem_interval hlo' hhi' hlo hhi, nonneg_const_mult_bound_eq hmk] at hbound

/-- Exact evaluation of `#(subsumSetGe α (r • (Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).val))` when
`2 ≤ k`, `1 ≤ r`, `1 ≤ m ≤ k`, and `(m - 1) r ≤ α < m r`. -/
theorem card_subsumSetGe_nsmul_Icc_zero {k r α m : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hm_lo : (m - 1) * r ≤ α) (hm_hi : α < m * r) :
    (#(subsumSetGe α (r • (Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).val)) : ℤ) =
      (r : ℤ) * ((((k : ℤ) - 1) * (k : ℤ)) / 2 - (((m : ℤ) - 1) * (m : ℤ)) / 2) +
        ((m : ℤ) - 1) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1 := by
  obtain ⟨hlo, hhi⟩ := const_mult_interval_bounds hm1 hmk hm_lo hm_hi
  rw [← nonnegIntervalRepSeq_const,
    card_subsumSetGe_nonnegIntervalRepSeq hk (fun _ ↦ hr) hm1 hmk hlo hhi,
    nonneg_const_mult_bound_eq hmk]

/-- Best-possible witness for nonnegative uniform-multiplicity subsequence sums containing `0`. -/
theorem exists_nonneg_const_mult_card_subsumSetGe_eq {k r α m : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hm_lo : (m - 1) * r ≤ α) (hm_hi : α < m * r) :
    ∃ 𝒜 : Multiset ℤ, (∀ x ∈ 𝒜, 0 ≤ x) ∧ (0 : ℤ) ∈ 𝒜 ∧ #𝒜.toFinset = k ∧
      (∀ x ∈ 𝒜, 𝒜.count x = r) ∧
      (#(subsumSetGe α 𝒜) : ℤ) =
        (r : ℤ) * ((((k : ℤ) - 1) * (k : ℤ)) / 2 - (((m : ℤ) - 1) * (m : ℤ)) / 2) +
          ((m : ℤ) - 1) * ((m : ℤ) * (r : ℤ) - (α : ℤ)) + 1 := by
  have hinj : Function.Injective (fun i : Fin k ↦ (i : ℤ)) := fun i j hij ↦ by
    change (i : ℤ) = (j : ℤ) at hij; exact Fin.ext (by omega)
  refine ⟨nonnegIntervalRepSeq (fun _ : Fin k ↦ r), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨i, -, rfl⟩ := mem_nonnegIntervalRepSeq_iff.mp hx; omega
  · exact mem_nonnegIntervalRepSeq_iff.mpr ⟨⟨0, by omega⟩, hr, by simp⟩
  · rw [nonnegIntervalRepSeq_def]; exact card_toFinset_ofRepSeq hinj (fun _ ↦ hr)
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_nonnegIntervalRepSeq_iff.mp hx
    exact nonnegIntervalRepSeq_def _ ▸ count_ofRepSeq_of_injective hinj i
  · rw [nonnegIntervalRepSeq_const]
    exact card_subsumSetGe_nsmul_Icc_zero hk hr hm1 hmk hm_lo hm_hi

/-! #### Unrestricted uniform-multiplicity subsequence-sum corollaries (`α = 0`) -/

private lemma pos_const_mult_zero_eq (k r : ℕ) :
    (r : ℤ) * (((k : ℤ) * ((k : ℤ) + 1)) / 2 - (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) + 1)) / 2) +
      ((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) * (r : ℤ) - ((0 : ℕ) : ℤ)) + 1 =
    (r : ℤ) * ((k + 1).choose 2 : ℤ) + 1 := by
  have hchoose : ((k + 1).choose 2 : ℤ) = ((k : ℤ) * ((k : ℤ) + 1)) / 2 := by
    rw [← sum_fin_add_one_int]
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Fin.sum_univ_castSucc]
      simp [add_comm]
  rw [hchoose]
  norm_num
  ring

private lemma nonneg_const_mult_zero_eq (k r : ℕ) :
    (r : ℤ) * ((((k : ℤ) - 1) * (k : ℤ)) / 2 - ((((1 : ℕ) : ℤ) - 1) * ((1 : ℕ) : ℤ)) / 2) +
      (((1 : ℕ) : ℤ) - 1) * (((1 : ℕ) : ℤ) * (r : ℤ) - ((0 : ℕ) : ℤ)) + 1 =
    (r : ℤ) * (k.choose 2 : ℤ) + 1 := by
  have hchoose : (k.choose 2 : ℤ) = (((k : ℤ) - 1) * (k : ℤ)) / 2 := by
    cases k with
    | zero => simp
    | succ n =>
      have hs := pos_const_mult_zero_eq n 1
      norm_num at hs
      rw [← hs]
      push_cast
      congr 1
      ring
  rw [hchoose]
  norm_num

/-- Unrestricted subsequence-sum lower bound (`α = 0`) for `k ≥ 2` distinct positive integers each
of multiplicity `r ≥ 1`: `r * (k + 1).choose 2 + 1 ≤ #(subsetSumSpan 𝒜)`. -/
theorem le_card_subsetSumSpan_of_pos_const_mult {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    {𝒜 : Multiset ℤ} (hpos : ∀ x ∈ 𝒜, 0 < x)
    (hdist : #𝒜.toFinset = k) (hmult : ∀ x ∈ 𝒜, 𝒜.count x = r) :
    (r : ℤ) * ((k + 1).choose 2 : ℤ) + 1 ≤ (#(subsetSumSpan 𝒜) : ℤ) := by
  rw [← subsumSetGe_zero, ← pos_const_mult_zero_eq]
  exact le_card_subsumSetGe_of_pos_const_mult hk hr (Nat.mul_pos hr (by omega))
    le_rfl (by omega : 1 ≤ k) (by simp) (by omega : 0 < 1 * r) hpos hdist hmult

/-- Exact evaluation of `#(subsetSumSpan (r • (Finset.Icc (1 : ℤ) k).val))` when `1 ≤ k` and
`1 ≤ r`. -/
theorem card_subsetSumSpan_nsmul_Icc_one {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (#(subsetSumSpan (r • (Finset.Icc (1 : ℤ) k).val)) : ℤ) =
      (r : ℤ) * ((k + 1).choose 2 : ℤ) + 1 := by
  rw [← subsumSetGe_zero, ← pos_const_mult_zero_eq]
  exact card_subsumSetGe_nsmul_Icc_one hr le_rfl hk (by simp) (by omega : 0 < 1 * r)

/-- Best-possible witness for unrestricted positive uniform-multiplicity subsequence sums. -/
theorem exists_pos_const_mult_card_subsetSumSpan_eq {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ∃ 𝒜 : Multiset ℤ, (∀ x ∈ 𝒜, 0 < x) ∧ #𝒜.toFinset = k ∧ (∀ x ∈ 𝒜, 𝒜.count x = r) ∧
      (#(subsetSumSpan 𝒜) : ℤ) = (r : ℤ) * ((k + 1).choose 2 : ℤ) + 1 := by
  obtain ⟨𝒜, hpos, hdist, hmult, hcard⟩ :=
    exists_pos_const_mult_card_subsumSetGe_eq hr le_rfl hk (by simp) (by omega : 0 < 1 * r)
  exact ⟨𝒜, hpos, hdist, hmult, by rw [← subsumSetGe_zero, hcard, pos_const_mult_zero_eq]⟩

/-- Unrestricted subsequence-sum lower bound (`α = 0`) for `k ≥ 2` distinct nonnegative integers
containing `0` each of multiplicity `r ≥ 1`: `r * k.choose 2 + 1 ≤ #(subsetSumSpan 𝒜)`. -/
theorem le_card_subsetSumSpan_of_nonneg_const_mult {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    {𝒜 : Multiset ℤ} (hnonneg : ∀ x ∈ 𝒜, 0 ≤ x) (h0 : (0 : ℤ) ∈ 𝒜)
    (hdist : #𝒜.toFinset = k) (hmult : ∀ x ∈ 𝒜, 𝒜.count x = r) :
    (r : ℤ) * (k.choose 2 : ℤ) + 1 ≤ (#(subsetSumSpan 𝒜) : ℤ) := by
  rw [← subsumSetGe_zero, ← nonneg_const_mult_zero_eq]
  exact le_card_subsumSetGe_of_nonneg_const_mult hk hr (Nat.mul_pos hr (by omega))
    le_rfl (by omega : 1 ≤ k) (by simp) (by omega : 0 < 1 * r) hnonneg h0 hdist hmult

/-- Exact evaluation of `#(subsetSumSpan (r • (Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).val))` when
`2 ≤ k` and `1 ≤ r`. -/
theorem card_subsetSumSpan_nsmul_Icc_zero {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    (#(subsetSumSpan (r • (Finset.Icc (0 : ℤ) ((k : ℤ) - 1)).val)) : ℤ) =
      (r : ℤ) * (k.choose 2 : ℤ) + 1 := by
  rw [← subsumSetGe_zero, ← nonneg_const_mult_zero_eq]
  exact card_subsumSetGe_nsmul_Icc_zero hk hr le_rfl (by omega : 1 ≤ k)
    (by simp) (by omega : 0 < 1 * r)

/-- Best-possible witness for unrestricted nonnegative uniform-multiplicity subsequence sums
containing `0`. -/
theorem exists_nonneg_const_mult_card_subsetSumSpan_eq {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    ∃ 𝒜 : Multiset ℤ, (∀ x ∈ 𝒜, 0 ≤ x) ∧ (0 : ℤ) ∈ 𝒜 ∧ #𝒜.toFinset = k ∧
      (∀ x ∈ 𝒜, 𝒜.count x = r) ∧
      (#(subsetSumSpan 𝒜) : ℤ) = (r : ℤ) * (k.choose 2 : ℤ) + 1 := by
  obtain ⟨𝒜, hnn, h0, hdist, hmult, hcard⟩ :=
    exists_nonneg_const_mult_card_subsumSetGe_eq hk hr le_rfl (by omega : 1 ≤ k)
      (by simp) (by omega : 0 < 1 * r)
  exact ⟨𝒜, hnn, h0, hdist, hmult, by rw [← subsumSetGe_zero, hcard, nonneg_const_mult_zero_eq]⟩

end Multiset

end Papers.arxiv_1909_00194

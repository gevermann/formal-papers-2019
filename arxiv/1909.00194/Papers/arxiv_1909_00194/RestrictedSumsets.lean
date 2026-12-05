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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Combinatorics.Additive.SubsetSum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Multiset.Powerset

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Count

/-!
# Cardinality-Restricted Subset and Subsequence Sumsets

This module formalizes Section 1 (Definitions 1.1 and 1.2 and their standing properties) of
Jagannath Bhanja and Ram Krishna Pandey, *Inverse problems for certain subsequence sums in
integers* (`arXiv:1909.00194v1`):

1. **Threshold-restricted subset sumsets**: `Finset.subsetSumGe α A` (`Σ_α(A)`),
   `Finset.subsetSumLe m A` (`Σ_{≤ m}(A)`), and `Finset.subsetSumCompl α A` (`Σ^α(A)`), recovering
   Mathlib's `Finset.subsetSum` at `α = 0`.
2. **Threshold-restricted submultiset sumsets**: `Multiset.subsetSumSpan S` (`Σ(S)`),
   `Multiset.subsumSetGe α S` (`Σ_α(S)`), `Multiset.subsumSetLe m S` (`Σ_{≤ m}(S)`), and
   `Multiset.subsumSetCompl α S` (`Σ^α(S)`), with bridges between `Finset` and `Multiset`.
3. **Monotonicity, boundary values, homomorphic transport, complementation duality, and
   zero-reduction**: antitonicity in `α`, monotonicity in `m` and the carrier, boundary evaluations,
   additive-homomorphism transport, complementation duality `Σ_α = {total sum} - Σ^α`, and
   zero-erasure / zero-multiplicity reduction identities.

All declarations are isolated inside `namespace Papers.arxiv_1909_00194`.

## Main declarations

* `Papers.arxiv_1909_00194.Finset.subsetSumGe`,
  `Papers.arxiv_1909_00194.Finset.subsetSumLe`,
  `Papers.arxiv_1909_00194.Finset.subsetSumCompl`: threshold-restricted subset sumsets.
* `Papers.arxiv_1909_00194.Multiset.subsetSumSpan`,
  `Papers.arxiv_1909_00194.Multiset.subsumSetGe`,
  `Papers.arxiv_1909_00194.Multiset.subsumSetLe`,
  `Papers.arxiv_1909_00194.Multiset.subsumSetCompl`: unrestricted and threshold-restricted
  submultiset sumsets.
* `Papers.arxiv_1909_00194.Finset.subsetSumGe_eq_singleton_sum_sub`,
  `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_eq_card_subsetSumCompl`,
  `Papers.arxiv_1909_00194.Multiset.subsumSetGe_eq_singleton_sum_sub`,
  `Papers.arxiv_1909_00194.Multiset.card_subsumSetGe_eq_card_subsumSetCompl`: complementation
  duality in abelian groups.
* `Papers.arxiv_1909_00194.Finset.subsetSumCompl_succ_erase_zero`,
  `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_succ_erase_zero`,
  `Papers.arxiv_1909_00194.Multiset.subsumSetCompl_count_zero_add`,
  `Papers.arxiv_1909_00194.Multiset.card_subsumSetGe_count_zero_add`: zero-erasure and
  zero-multiplicity reduction identities.

## Source correspondence

From `main.tex` (`arXiv:1909.00194v1`):

* Section 1 (`lines 105–151`, Definition 1.1): `Finset.subsetSumGe`, `Finset.subsetSumCompl`,
  `Finset.subsetSumLe`, `Finset.subsetSumGe_zero`, `Finset.subsetSumCompl_zero`,
  `Finset.subsetSumGe_eq_singleton_sum_sub`, `Finset.card_subsetSumGe_eq_card_subsetSumCompl`,
  `Finset.subsetSumGe_anti`, `Finset.subsetSumCompl_anti`
* Section 1 (`lines 155–175`, Definition 1.2): `Multiset.subsetSumSpan`, `Multiset.subsumSetGe`,
  `Multiset.subsumSetCompl`, `Multiset.subsumSetLe`, `Multiset.subsumSetGe_zero`,
  `Multiset.subsumSetCompl_zero`, `Multiset.subsumSetGe_eq_singleton_sum_sub`,
  `Multiset.card_subsumSetGe_eq_card_subsumSetCompl`, `Multiset.subsumSetGe_anti`,
  `Multiset.subsumSetCompl_anti`
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_1909_00194

/-! ### Restricted subset sumsets on `Finset` -/

namespace Finset

open _root_.Finset

section AddCommMonoid

variable {M : Type*} [DecidableEq M] [AddCommMonoid M]

/-- The lower-threshold subset sumset `Σ_α(A)` of a finite set `A`, consisting of all sums
`∑ b ∈ B, b` over subsets `B ⊆ A` of cardinality `α ≤ #B`. -/
@[expose] def subsetSumGe (α : ℕ) (A : _root_.Finset M) : _root_.Finset M :=
  (A.powerset.filter fun B ↦ α ≤ #B).image fun B ↦ ∑ b ∈ B, b

/-- The upper-bounded subset sumset `Σ_{≤ m}(A)` of a finite set `A`, consisting of all sums
`∑ b ∈ B, b` over subsets `B ⊆ A` of cardinality `#B ≤ m`. -/
@[expose] def subsetSumLe (m : ℕ) (A : _root_.Finset M) : _root_.Finset M :=
  (A.powerset.filter fun B ↦ #B ≤ m).image fun B ↦ ∑ b ∈ B, b

/-- The complementary-threshold subset sumset `Σ^α(A)` of a finite set `A`, consisting of all sums
`∑ b ∈ B, b` over subsets `B ⊆ A` satisfying `#B + α ≤ #A` (avoiding truncated `ℕ`-subtraction when
`#A < α`). -/
@[expose] def subsetSumCompl (α : ℕ) (A : _root_.Finset M) : _root_.Finset M :=
  (A.powerset.filter fun B ↦ #B + α ≤ #A).image fun B ↦ ∑ b ∈ B, b

/-- Membership characterization for `subsetSumGe`. -/
theorem mem_subsetSumGe_iff {α : ℕ} {A : _root_.Finset M} {x : M} :
    x ∈ subsetSumGe α A ↔ ∃ B ⊆ A, α ≤ #B ∧ ∑ b ∈ B, b = x := by
  simp only [subsetSumGe, mem_image, mem_filter, mem_powerset, and_assoc]

/-- Membership characterization for `subsetSumLe`. -/
theorem mem_subsetSumLe_iff {m : ℕ} {A : _root_.Finset M} {x : M} :
    x ∈ subsetSumLe m A ↔ ∃ B ⊆ A, #B ≤ m ∧ ∑ b ∈ B, b = x := by
  simp only [subsetSumLe, mem_image, mem_filter, mem_powerset, and_assoc]

/-- Membership characterization for `subsetSumCompl`. -/
theorem mem_subsetSumCompl_iff {α : ℕ} {A : _root_.Finset M} {x : M} :
    x ∈ subsetSumCompl α A ↔ ∃ B ⊆ A, #B + α ≤ #A ∧ ∑ b ∈ B, b = x := by
  simp only [subsetSumCompl, mem_image, mem_filter, mem_powerset, and_assoc]

/-- When `α ≤ #A`, `subsetSumCompl α A` coincides with `subsetSumLe (#A - α) A`. -/
theorem subsetSumCompl_eq_subsetSumLe {α : ℕ} {A : _root_.Finset M} (hα : α ≤ #A) :
    subsetSumCompl α A = subsetSumLe (#A - α) A := by
  ext x
  simp only [mem_subsetSumCompl_iff, mem_subsetSumLe_iff]
  exact exists_congr fun B ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ by omega

/-- Guarded `ℕ`-subtraction characterization of membership in `subsetSumCompl α A` when
`α ≤ #A`. -/
theorem mem_subsetSumCompl_iff_of_le {α : ℕ} {A : _root_.Finset M} {x : M} (hα : α ≤ #A) :
    x ∈ subsetSumCompl α A ↔ ∃ B ⊆ A, #B ≤ #A - α ∧ ∑ b ∈ B, b = x := by
  rw [subsetSumCompl_eq_subsetSumLe hα, mem_subsetSumLe_iff]

/-- At threshold `0`, `subsetSumGe` recovers Mathlib's unrestricted `Finset.subsetSum`. -/
@[simp, grind =]
theorem subsetSumGe_zero (A : _root_.Finset M) : subsetSumGe 0 A = A.subsetSum := by
  ext x
  simp only [mem_subsetSumGe_iff, Nat.zero_le, true_and, mem_subsetSum_iff]

/-- At threshold `0`, `subsetSumCompl` recovers Mathlib's unrestricted `Finset.subsetSum`. -/
@[simp, grind =]
theorem subsetSumCompl_zero (A : _root_.Finset M) : subsetSumCompl 0 A = A.subsetSum := by
  ext x
  simp only [mem_subsetSumCompl_iff, add_zero, mem_subsetSum_iff]
  exact exists_congr fun B ↦ and_congr_right fun hBA ↦ by simp [card_le_card hBA]

/-- At cardinality bound `0`, `subsetSumLe` consists solely of `0`. -/
@[simp, grind =]
theorem subsetSumLe_zero (A : _root_.Finset M) : subsetSumLe 0 A = {0} := by
  ext x
  simp only [mem_subsetSumLe_iff, Nat.le_zero, card_eq_zero, mem_singleton]
  exact ⟨fun ⟨_, _, h, hx⟩ ↦ by subst h hx; exact sum_empty,
    fun h ↦ h ▸ ⟨∅, empty_subset A, rfl, sum_empty⟩⟩

/-- At cardinality bound `1`, `subsetSumLe 1 A` equals `insert 0 A`. -/
theorem subsetSumLe_one (A : _root_.Finset M) : subsetSumLe 1 A = insert 0 A := by
  ext x
  simp only [mem_subsetSumLe_iff, card_le_one_iff_subset_singleton, mem_insert]
  constructor
  · rintro ⟨B, hBA, ⟨a, hBa⟩, rfl⟩
    rcases subset_singleton_iff.mp hBa with rfl | rfl
    · exact Or.inl sum_empty
    · exact Or.inr (by simpa using hBA (mem_singleton_self a))
  · rintro (rfl | hx)
    · exact ⟨∅, empty_subset A, ⟨0, empty_subset _⟩, sum_empty⟩
    · exact ⟨{x}, singleton_subset_iff.mpr hx, ⟨x, Subset.rfl⟩, by simp⟩

/-- At cardinality bound `#A`, `subsetSumLe` recovers Mathlib's unrestricted `Finset.subsetSum`. -/
@[simp, grind =]
theorem subsetSumLe_card (A : _root_.Finset M) : subsetSumLe #A A = A.subsetSum := by
  ext x
  simp only [mem_subsetSumLe_iff, mem_subsetSum_iff]
  exact exists_congr fun B ↦ and_congr_right fun hBA ↦ by simp [card_le_card hBA]

/-- At threshold `#A`, `subsetSumGe` consists solely of the total sum `∑ a ∈ A, a`. -/
@[simp, grind =]
theorem subsetSumGe_card (A : _root_.Finset M) : subsetSumGe #A A = {∑ a ∈ A, a} := by
  ext x
  simp only [mem_subsetSumGe_iff, mem_singleton]
  exact ⟨fun ⟨B, hBA, hcard, hx⟩ ↦ hx.symm.trans (by rw [eq_of_subset_of_card_le hBA hcard]),
    fun h ↦ h ▸ ⟨A, Subset.rfl, le_rfl, rfl⟩⟩

/-- At threshold `#A`, `subsetSumCompl` consists solely of `0`. -/
@[simp, grind =]
theorem subsetSumCompl_card (A : _root_.Finset M) : subsetSumCompl #A A = {0} := by
  rw [subsetSumCompl_eq_subsetSumLe le_rfl, Nat.sub_self, subsetSumLe_zero]

/-- Above `#A`, `subsetSumGe` is empty. -/
theorem subsetSumGe_eq_empty_of_lt {α : ℕ} {A : _root_.Finset M} (h : #A < α) :
    subsetSumGe α A = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨B, hBA, hcard, -⟩ := mem_subsetSumGe_iff.mp hx
  exact absurd (hcard.trans (card_le_card hBA)) (not_le_of_gt h)

/-- Above `#A`, `subsetSumCompl` is empty. -/
theorem subsetSumCompl_eq_empty_of_lt {α : ℕ} {A : _root_.Finset M} (h : #A < α) :
    subsetSumCompl α A = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨_, _, hcard, -⟩ := mem_subsetSumCompl_iff.mp hx
  omega

/-- The empty-subset sum `0` belongs to `subsetSumLe m A` for every `m : ℕ`. -/
theorem zero_mem_subsetSumLe (m : ℕ) (A : _root_.Finset M) : (0 : M) ∈ subsetSumLe m A :=
  mem_subsetSumLe_iff.mpr ⟨∅, empty_subset A, by simp, sum_empty⟩

/-- `subsetSumLe m A` is nonempty for every `m : ℕ`. -/
@[simp]
theorem subsetSumLe_nonempty (m : ℕ) (A : _root_.Finset M) : (subsetSumLe m A).Nonempty :=
  ⟨0, zero_mem_subsetSumLe m A⟩

/-- `subsetSumGe α A` is nonempty if and only if `α ≤ #A`. -/
@[simp, grind =]
theorem subsetSumGe_nonempty_iff {α : ℕ} {A : _root_.Finset M} :
    (subsetSumGe α A).Nonempty ↔ α ≤ #A :=
  ⟨fun ⟨_, hx⟩ ↦ let ⟨_, hBA, hcard, _⟩ := mem_subsetSumGe_iff.mp hx
    hcard.trans (card_le_card hBA),
    fun hα ↦ ⟨∑ a ∈ A, a, mem_subsetSumGe_iff.mpr ⟨A, Subset.rfl, hα, rfl⟩⟩⟩

/-- `subsetSumCompl α A` is nonempty if and only if `α ≤ #A`. -/
@[simp, grind =]
theorem subsetSumCompl_nonempty_iff {α : ℕ} {A : _root_.Finset M} :
    (subsetSumCompl α A).Nonempty ↔ α ≤ #A :=
  ⟨fun ⟨_, hx⟩ ↦ let ⟨_, _, hcard, _⟩ := mem_subsetSumCompl_iff.mp hx; by omega,
    fun hα ↦ ⟨0, mem_subsetSumCompl_iff.mpr ⟨∅, empty_subset A, by simpa using hα, sum_empty⟩⟩⟩

/-- Antitonicity of `subsetSumGe` in the threshold `α`. -/
theorem subsetSumGe_anti {α β : ℕ} {A : _root_.Finset M} (h : α ≤ β) :
    subsetSumGe β A ⊆ subsetSumGe α A := fun _ hx ↦
  let ⟨B, hBA, hB, hsum⟩ := mem_subsetSumGe_iff.mp hx
  mem_subsetSumGe_iff.mpr ⟨B, hBA, h.trans hB, hsum⟩

/-- Antitonicity of `subsetSumCompl` in the threshold `α`. -/
theorem subsetSumCompl_anti {α β : ℕ} {A : _root_.Finset M} (h : α ≤ β) :
    subsetSumCompl β A ⊆ subsetSumCompl α A := fun _ hx ↦
  let ⟨B, hBA, hB, hsum⟩ := mem_subsetSumCompl_iff.mp hx
  mem_subsetSumCompl_iff.mpr ⟨B, hBA, by omega, hsum⟩

/-- Monotonicity of `subsetSumLe` in the cardinality bound `m`. -/
theorem subsetSumLe_mono_left {m n : ℕ} {A : _root_.Finset M} (h : m ≤ n) :
    subsetSumLe m A ⊆ subsetSumLe n A := fun _ hx ↦
  let ⟨B, hBA, hB, hsum⟩ := mem_subsetSumLe_iff.mp hx
  mem_subsetSumLe_iff.mpr ⟨B, hBA, hB.trans h, hsum⟩

/-- Monotonicity of `subsetSumGe` under set inclusion. -/
@[gcongr]
theorem subsetSumGe_mono {α : ℕ} {A B : _root_.Finset M} (hAB : A ⊆ B) :
    subsetSumGe α A ⊆ subsetSumGe α B := fun _ hx ↦
  let ⟨C, hCA, hC, hsum⟩ := mem_subsetSumGe_iff.mp hx
  mem_subsetSumGe_iff.mpr ⟨C, hCA.trans hAB, hC, hsum⟩

/-- Monotonicity of `subsetSumLe` under set inclusion. -/
@[gcongr]
theorem subsetSumLe_mono {m : ℕ} {A B : _root_.Finset M} (hAB : A ⊆ B) :
    subsetSumLe m A ⊆ subsetSumLe m B := fun _ hx ↦
  let ⟨C, hCA, hC, hsum⟩ := mem_subsetSumLe_iff.mp hx
  mem_subsetSumLe_iff.mpr ⟨C, hCA.trans hAB, hC, hsum⟩

/-- Zero-erasure at threshold `0` for `subsetSumCompl`. -/
theorem subsetSumCompl_zero_erase_zero (A : _root_.Finset M) :
    subsetSumCompl 0 A = subsetSumCompl 0 (A.erase 0) := by
  rw [subsetSumCompl_zero, subsetSumCompl_zero, subsetSum_erase_zero]

/-- If `0 ∈ A`, then `subsetSumCompl (α + 1) A = subsetSumCompl α (A.erase 0)` for every
`α : ℕ`. -/
theorem subsetSumCompl_succ_erase_zero {A : _root_.Finset M} (h0 : (0 : M) ∈ A) (α : ℕ) :
    subsetSumCompl (α + 1) A = subsetSumCompl α (A.erase 0) := by
  have hcardA : #(A.erase 0) + 1 = #A := card_erase_add_one h0
  ext x
  simp only [mem_subsetSumCompl_iff]
  constructor
  · rintro ⟨B, hBA, hcard, rfl⟩
    have hBe : #(B.erase 0) ≤ #B := card_erase_le
    exact ⟨B.erase 0, erase_subset_erase 0 hBA, by omega, sum_erase B rfl⟩
  · rintro ⟨B', hB'A, hcard', rfl⟩
    exact ⟨B', hB'A.trans (erase_subset 0 A), by omega, rfl⟩

end AddCommMonoid

section HomTransport

variable {M N : Type*} [DecidableEq M] [DecidableEq N] [AddCommMonoid M] [AddCommMonoid N]

private lemma subsetSumFilter_image_of_injOn {f : M →+ N} {A : _root_.Finset M}
    (hf : Set.InjOn f A) (P : ℕ → Prop) [DecidablePred P] :
    ((A.image f).powerset.filter fun C ↦ P #C).image (fun C ↦ ∑ c ∈ C, c) =
      ((A.powerset.filter fun B ↦ P #B).image fun B ↦ ∑ b ∈ B, b).image f := by
  ext y
  simp only [mem_image, mem_filter, mem_powerset]
  constructor
  · rintro ⟨C, ⟨hC, hPC⟩, rfl⟩
    let B := A.filter fun a ↦ f a ∈ C
    have hBA : B ⊆ A := filter_subset _ A
    have hfB : B.image f = C := by
      ext z
      simp only [B, mem_image, mem_filter]
      exact ⟨fun ⟨_, ⟨_, hfa⟩, h⟩ ↦ h ▸ hfa,
        fun hz ↦ let ⟨a, haA, hfa⟩ := mem_image.mp (hC hz); ⟨a, ⟨haA, hfa ▸ hz⟩, hfa⟩⟩
    have hinjB : Set.InjOn f B := hf.mono (coe_subset.mpr hBA)
    have hcardB : #B = #C := by rw [← hfB, card_image_of_injOn hinjB]
    exact ⟨∑ b ∈ B, b, ⟨B, ⟨hBA, hcardB ▸ hPC⟩, rfl⟩, by rw [← hfB, sum_image hinjB, map_sum]⟩
  · rintro ⟨_, ⟨B, ⟨hBA, hPB⟩, rfl⟩, rfl⟩
    have hinjB : Set.InjOn f B := hf.mono (coe_subset.mpr hBA)
    exact ⟨B.image f, ⟨image_subset_image hBA, by rwa [card_image_of_injOn hinjB]⟩,
      by rw [sum_image hinjB, map_sum]⟩

/-- Transport of `subsetSumGe` along an additive monoid homomorphism injective on `A`. -/
theorem subsetSumGe_image_of_injOn {f : M →+ N} {A : _root_.Finset M} (hf : Set.InjOn f A)
    (α : ℕ) : subsetSumGe α (A.image f) = (subsetSumGe α A).image f :=
  subsetSumFilter_image_of_injOn hf (α ≤ ·)

/-- Transport of `subsetSumLe` along an additive monoid homomorphism injective on `A`. -/
theorem subsetSumLe_image_of_injOn {f : M →+ N} {A : _root_.Finset M} (hf : Set.InjOn f A)
    (m : ℕ) : subsetSumLe m (A.image f) = (subsetSumLe m A).image f :=
  subsetSumFilter_image_of_injOn hf (· ≤ m)

/-- Transport of `subsetSumCompl` along an additive monoid homomorphism injective on `A`. -/
theorem subsetSumCompl_image_of_injOn {f : M →+ N} {A : _root_.Finset M} (hf : Set.InjOn f A)
    (α : ℕ) : subsetSumCompl α (A.image f) = (subsetSumCompl α A).image f := by
  have hcardA : #(A.image f) = #A := card_image_of_injOn hf
  by_cases hα : α ≤ #A
  · rw [subsetSumCompl_eq_subsetSumLe (hcardA ▸ hα), hcardA,
      subsetSumLe_image_of_injOn hf, ← subsetSumCompl_eq_subsetSumLe hα]
  · have hlt : #A < α := Nat.lt_of_not_ge hα
    rw [subsetSumCompl_eq_empty_of_lt (hcardA ▸ hlt), subsetSumCompl_eq_empty_of_lt hlt,
      image_empty]

/-- An injective additive monoid homomorphism preserves the cardinality of `subsetSumGe`. -/
theorem card_subsetSumGe_image_of_injective {f : M →+ N} (hf : Function.Injective f)
    (α : ℕ) (A : _root_.Finset M) : #(subsetSumGe α (A.image f)) = #(subsetSumGe α A) := by
  rw [subsetSumGe_image_of_injOn hf.injOn, card_image_of_injective _ hf]

/-- An injective additive monoid homomorphism preserves the cardinality of `subsetSumCompl`. -/
theorem card_subsetSumCompl_image_of_injective {f : M →+ N} (hf : Function.Injective f)
    (α : ℕ) (A : _root_.Finset M) : #(subsetSumCompl α (A.image f)) = #(subsetSumCompl α A) := by
  rw [subsetSumCompl_image_of_injOn hf.injOn, card_image_of_injective _ hf]

end HomTransport

section AddCommGroup

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

/-- Complementation duality: `subsetSumGe α A` is the image of `subsetSumCompl α A` under
`x ↦ (∑ a ∈ A, a) - x`. -/
theorem subsetSumGe_eq_image_sum_sub (α : ℕ) (A : _root_.Finset G) :
    subsetSumGe α A = (subsetSumCompl α A).image fun x ↦ (∑ a ∈ A, a) - x := by
  ext y
  simp only [mem_subsetSumGe_iff, mem_image, mem_subsetSumCompl_iff]
  constructor
  · rintro ⟨B, hBA, hcardB, rfl⟩
    have hcard : #(A \ B) + #B = #A := card_sdiff_add_card_eq_card hBA
    have hsum : ∑ b ∈ A \ B, b + ∑ b ∈ B, b = ∑ a ∈ A, a := sum_sdiff hBA
    exact ⟨∑ c ∈ A \ B, c, ⟨A \ B, sdiff_subset, by omega, rfl⟩, sub_eq_of_eq_add' hsum.symm⟩
  · rintro ⟨_, ⟨C, hCA, hcardC, rfl⟩, rfl⟩
    have hcard : #(A \ C) + #C = #A := card_sdiff_add_card_eq_card hCA
    have hsum : ∑ b ∈ A \ C, b + ∑ c ∈ C, c = ∑ a ∈ A, a := sum_sdiff hCA
    exact ⟨A \ C, sdiff_subset, by omega, eq_sub_of_add_eq hsum⟩

/-- Complementation duality: `subsetSumCompl α A` is the image of `subsetSumGe α A` under
`x ↦ (∑ a ∈ A, a) - x`. -/
theorem subsetSumCompl_eq_image_sum_sub (α : ℕ) (A : _root_.Finset G) :
    subsetSumCompl α A = (subsetSumGe α A).image fun x ↦ (∑ a ∈ A, a) - x := by
  rw [subsetSumGe_eq_image_sum_sub, image_image]
  have hid : ((fun x : G ↦ (∑ a ∈ A, a) - x) ∘ fun x : G ↦ (∑ a ∈ A, a) - x) = id := by
    ext x; simp
  rw [hid, image_id]

/-- Pointwise-subtraction form of subset complementation duality:
`subsetSumGe α A = {∑ a ∈ A, a} - subsetSumCompl α A`. -/
theorem subsetSumGe_eq_singleton_sum_sub (α : ℕ) (A : _root_.Finset G) :
    subsetSumGe α A = ({∑ a ∈ A, a} : _root_.Finset G) - subsetSumCompl α A := by
  rw [subsetSumGe_eq_image_sum_sub, singleton_sub]

/-- Complementation preserves restricted subset-sum cardinality:
`#(subsetSumGe α A) = #(subsetSumCompl α A)`. -/
theorem card_subsetSumGe_eq_card_subsetSumCompl (α : ℕ) (A : _root_.Finset G) :
    #(subsetSumGe α A) = #(subsetSumCompl α A) := by
  rw [subsetSumGe_eq_image_sum_sub]
  exact card_image_of_injective _ sub_right_injective

/-- When `α ≤ #A`, `#(subsetSumGe α A) = #(subsetSumLe (#A - α) A)`. -/
theorem card_subsetSumGe_eq_card_subsetSumLe {α : ℕ} {A : _root_.Finset G} (hα : α ≤ #A) :
    #(subsetSumGe α A) = #(subsetSumLe (#A - α) A) := by
  rw [card_subsetSumGe_eq_card_subsetSumCompl, subsetSumCompl_eq_subsetSumLe hα]

/-- Zero-erasure preserves `#(subsetSumGe 0 A)` in an abelian group. -/
theorem card_subsetSumGe_zero_erase_zero (A : _root_.Finset G) :
    #(subsetSumGe 0 A) = #(subsetSumGe 0 (A.erase 0)) := by
  rw [card_subsetSumGe_eq_card_subsetSumCompl, card_subsetSumGe_eq_card_subsetSumCompl,
    subsetSumCompl_zero_erase_zero]

/-- If `0 ∈ A`, erasing `0` shifts the lower threshold of `#(subsetSumGe · A)` down by `1`. -/
theorem card_subsetSumGe_succ_erase_zero {A : _root_.Finset G} (h0 : (0 : G) ∈ A) (α : ℕ) :
    #(subsetSumGe (α + 1) A) = #(subsetSumGe α (A.erase 0)) := by
  rw [card_subsetSumGe_eq_card_subsetSumCompl, card_subsetSumGe_eq_card_subsetSumCompl,
    subsetSumCompl_succ_erase_zero h0]

end AddCommGroup

end Finset

/-! ### Restricted submultiset sumsets on `Multiset` -/

namespace Multiset

open _root_.Multiset

section AddCommMonoid

variable {M : Type*} [DecidableEq M] [AddCommMonoid M]

/-- The unrestricted submultiset sumset `Σ(S)` of a finite multiset `S`, consisting of all sums
`T.sum` over submultisets `T ≤ S`. -/
@[expose] def subsetSumSpan (S : _root_.Multiset M) : _root_.Finset M :=
  S.powerset.toFinset.image _root_.Multiset.sum

/-- Membership characterization for `subsetSumSpan`. -/
theorem mem_subsetSumSpan_iff {S : _root_.Multiset M} {x : M} :
    x ∈ subsetSumSpan S ↔ ∃ T ≤ S, T.sum = x := by
  simp only [subsetSumSpan, _root_.Finset.mem_image, mem_toFinset, mem_powerset]

/-- The lower-threshold submultiset sumset `Σ_α(S)` of a finite multiset `S`, consisting of all
sums `T.sum` over submultisets `T ≤ S` of cardinality `α ≤ T.card`. -/
@[expose] def subsumSetGe (α : ℕ) (S : _root_.Multiset M) : _root_.Finset M :=
  (S.powerset.filter fun T ↦ α ≤ T.card).toFinset.image _root_.Multiset.sum

/-- The upper-bounded submultiset sumset `Σ_{≤ m}(S)` of a finite multiset `S`, consisting of all
sums `T.sum` over submultisets `T ≤ S` of cardinality `T.card ≤ m`. -/
@[expose] def subsumSetLe (m : ℕ) (S : _root_.Multiset M) : _root_.Finset M :=
  (S.powerset.filter fun T ↦ T.card ≤ m).toFinset.image _root_.Multiset.sum

/-- The complementary-threshold submultiset sumset `Σ^α(S)` of a finite multiset `S`, consisting of
all sums `T.sum` over submultisets `T ≤ S` satisfying `T.card + α ≤ S.card`. -/
@[expose] def subsumSetCompl (α : ℕ) (S : _root_.Multiset M) : _root_.Finset M :=
  (S.powerset.filter fun T ↦ T.card + α ≤ S.card).toFinset.image _root_.Multiset.sum

/-- Membership characterization for `subsumSetGe`. -/
theorem mem_subsumSetGe_iff {α : ℕ} {S : _root_.Multiset M} {x : M} :
    x ∈ subsumSetGe α S ↔ ∃ T ≤ S, α ≤ T.card ∧ T.sum = x := by
  simp only [subsumSetGe, _root_.Finset.mem_image, mem_toFinset, mem_filter, mem_powerset,
    and_assoc]

/-- Membership characterization for `subsumSetLe`. -/
theorem mem_subsumSetLe_iff {m : ℕ} {S : _root_.Multiset M} {x : M} :
    x ∈ subsumSetLe m S ↔ ∃ T ≤ S, T.card ≤ m ∧ T.sum = x := by
  simp only [subsumSetLe, _root_.Finset.mem_image, mem_toFinset, mem_filter, mem_powerset,
    and_assoc]

/-- Membership characterization for `subsumSetCompl`. -/
theorem mem_subsumSetCompl_iff {α : ℕ} {S : _root_.Multiset M} {x : M} :
    x ∈ subsumSetCompl α S ↔ ∃ T ≤ S, T.card + α ≤ S.card ∧ T.sum = x := by
  simp only [subsumSetCompl, _root_.Finset.mem_image, mem_toFinset, mem_filter, mem_powerset,
    and_assoc]

/-- When `α ≤ S.card`, `subsumSetCompl α S` coincides with `subsumSetLe (S.card - α) S`. -/
theorem subsumSetCompl_eq_subsumSetLe {α : ℕ} {S : _root_.Multiset M} (hα : α ≤ S.card) :
    subsumSetCompl α S = subsumSetLe (S.card - α) S := by
  ext x
  simp only [mem_subsumSetCompl_iff, mem_subsumSetLe_iff]
  exact exists_congr fun T ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ by omega

/-- Guarded `ℕ`-subtraction characterization of membership in `subsumSetCompl α S` when
`α ≤ S.card`. -/
theorem mem_subsumSetCompl_iff_of_le {α : ℕ} {S : _root_.Multiset M} {x : M} (hα : α ≤ S.card) :
    x ∈ subsumSetCompl α S ↔ ∃ T ≤ S, T.card ≤ S.card - α ∧ T.sum = x := by
  rw [subsumSetCompl_eq_subsumSetLe hα, mem_subsumSetLe_iff]

/-- At threshold `0`, `subsumSetGe` recovers `subsetSumSpan`. -/
@[simp, grind =]
theorem subsumSetGe_zero (S : _root_.Multiset M) : subsumSetGe 0 S = subsetSumSpan S := by
  ext x
  simp only [mem_subsumSetGe_iff, Nat.zero_le, true_and, mem_subsetSumSpan_iff]

/-- At threshold `0`, `subsumSetCompl` recovers `subsetSumSpan`. -/
@[simp, grind =]
theorem subsumSetCompl_zero (S : _root_.Multiset M) : subsumSetCompl 0 S = subsetSumSpan S := by
  ext x
  simp only [mem_subsumSetCompl_iff, add_zero, mem_subsetSumSpan_iff]
  exact exists_congr fun T ↦ and_congr_right fun hTS ↦ by simp [card_le_card hTS]

/-- At cardinality bound `0`, `subsumSetLe` consists solely of `0`. -/
@[simp, grind =]
theorem subsumSetLe_zero (S : _root_.Multiset M) : subsumSetLe 0 S = {0} := by
  ext x
  simp only [mem_subsumSetLe_iff, Nat.le_zero, card_eq_zero, _root_.Finset.mem_singleton]
  exact ⟨fun ⟨_, _, h, hx⟩ ↦ by subst h hx; exact sum_zero,
    fun h ↦ h ▸ ⟨0, S.zero_le, rfl, sum_zero⟩⟩

/-- At cardinality bound `S.card`, `subsumSetLe` recovers `subsetSumSpan`. -/
@[simp, grind =]
theorem subsumSetLe_card (S : _root_.Multiset M) : subsumSetLe S.card S = subsetSumSpan S := by
  ext x
  simp only [mem_subsumSetLe_iff, mem_subsetSumSpan_iff]
  exact exists_congr fun T ↦ and_congr_right fun hTS ↦ by simp [card_le_card hTS]

/-- At threshold `S.card`, `subsumSetGe` consists solely of `S.sum`. -/
@[simp, grind =]
theorem subsumSetGe_card (S : _root_.Multiset M) : subsumSetGe S.card S = {S.sum} := by
  ext x
  simp only [mem_subsumSetGe_iff, _root_.Finset.mem_singleton]
  constructor
  · rintro ⟨T, hTS, hcard, rfl⟩
    obtain ⟨U, rfl⟩ := le_iff_exists_add.mp hTS
    have hU : U = 0 := card_eq_zero.mp (by simp only [card_add] at hcard; omega)
    simp [hU]
  · rintro rfl
    exact ⟨S, le_rfl, le_rfl, rfl⟩

/-- At threshold `S.card`, `subsumSetCompl` consists solely of `0`. -/
@[simp, grind =]
theorem subsumSetCompl_card (S : _root_.Multiset M) : subsumSetCompl S.card S = {0} := by
  rw [subsumSetCompl_eq_subsumSetLe le_rfl, Nat.sub_self, subsumSetLe_zero]

/-- Above `S.card`, `subsumSetGe` is empty. -/
theorem subsumSetGe_eq_empty_of_lt {α : ℕ} {S : _root_.Multiset M} (h : S.card < α) :
    subsumSetGe α S = ∅ := by
  rw [_root_.Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨T, hTS, hcard, -⟩ := mem_subsumSetGe_iff.mp hx
  exact absurd (hcard.trans (card_le_card hTS)) (not_le_of_gt h)

/-- Above `S.card`, `subsumSetCompl` is empty. -/
theorem subsumSetCompl_eq_empty_of_lt {α : ℕ} {S : _root_.Multiset M} (h : S.card < α) :
    subsumSetCompl α S = ∅ := by
  rw [_root_.Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨_, _, hcard, -⟩ := mem_subsumSetCompl_iff.mp hx
  omega

/-- The empty-submultiset sum `0` belongs to `subsumSetLe m S` for every `m : ℕ`. -/
theorem zero_mem_subsumSetLe (m : ℕ) (S : _root_.Multiset M) : (0 : M) ∈ subsumSetLe m S :=
  mem_subsumSetLe_iff.mpr ⟨0, S.zero_le, by simp, sum_zero⟩

/-- `subsumSetLe m S` is nonempty for every `m : ℕ`. -/
@[simp]
theorem subsumSetLe_nonempty (m : ℕ) (S : _root_.Multiset M) : (subsumSetLe m S).Nonempty :=
  ⟨0, zero_mem_subsumSetLe m S⟩

/-- `subsumSetGe α S` is nonempty if and only if `α ≤ S.card`. -/
@[simp, grind =]
theorem subsumSetGe_nonempty_iff {α : ℕ} {S : _root_.Multiset M} :
    (subsumSetGe α S).Nonempty ↔ α ≤ S.card :=
  ⟨fun ⟨_, hx⟩ ↦ let ⟨_, hTS, hcard, _⟩ := mem_subsumSetGe_iff.mp hx
    hcard.trans (card_le_card hTS),
    fun hα ↦ ⟨S.sum, mem_subsumSetGe_iff.mpr ⟨S, le_rfl, hα, rfl⟩⟩⟩

/-- `subsumSetCompl α S` is nonempty if and only if `α ≤ S.card`. -/
@[simp, grind =]
theorem subsumSetCompl_nonempty_iff {α : ℕ} {S : _root_.Multiset M} :
    (subsumSetCompl α S).Nonempty ↔ α ≤ S.card :=
  ⟨fun ⟨_, hx⟩ ↦ let ⟨_, _, hcard, _⟩ := mem_subsumSetCompl_iff.mp hx; by omega,
    fun hα ↦ ⟨0, mem_subsumSetCompl_iff.mpr ⟨0, S.zero_le, by simpa using hα, sum_zero⟩⟩⟩

private lemma subsumSetFilter_val (P : ℕ → Prop) [DecidablePred P] (A : _root_.Finset M) :
    (A.val.powerset.filter fun T ↦ P T.card).toFinset.image _root_.Multiset.sum =
      (A.powerset.filter fun B ↦ P #B).image fun B ↦ ∑ b ∈ B, b := by
  ext x
  simp only [_root_.Finset.mem_image, mem_toFinset, mem_filter, mem_powerset,
    _root_.Finset.mem_filter, _root_.Finset.mem_powerset]
  constructor
  · rintro ⟨T, ⟨hTA, hPT⟩, rfl⟩
    have hnodup : T.Nodup := nodup_of_le hTA A.nodup
    have hval : T.toFinset.val = T := (toFinset_val T).trans hnodup.dedup
    have hcard : #T.toFinset = T.card := congr_arg _root_.Multiset.card hval
    refine ⟨T.toFinset, ⟨fun y hy ↦ subset_of_le hTA (mem_toFinset.mp hy), hcard.symm ▸ hPT⟩, ?_⟩
    exact (congr_arg _root_.Multiset.sum (map_id' T.toFinset.val)).trans
      (congr_arg _root_.Multiset.sum hval)
  · rintro ⟨B, ⟨hBA, hPB⟩, rfl⟩
    exact ⟨B.val, ⟨(le_iff_subset B.nodup).mpr fun y hy ↦ hBA (_root_.Finset.mem_val.mp hy), hPB⟩,
      (congr_arg _root_.Multiset.sum (map_id' B.val)).symm⟩

/-- Viewing a `Finset` as a `Multiset` preserves lower-threshold sumsets. -/
theorem subsumSetGe_val (α : ℕ) (A : _root_.Finset M) :
    subsumSetGe α A.val = Finset.subsetSumGe α A :=
  subsumSetFilter_val (α ≤ ·) A

/-- Viewing a `Finset` as a `Multiset` preserves upper-bounded sumsets. -/
theorem subsumSetLe_val (m : ℕ) (A : _root_.Finset M) :
    subsumSetLe m A.val = Finset.subsetSumLe m A :=
  subsumSetFilter_val (· ≤ m) A

/-- Viewing a `Finset` as a `Multiset` preserves complementary-threshold sumsets. -/
theorem subsumSetCompl_val (α : ℕ) (A : _root_.Finset M) :
    subsumSetCompl α A.val = Finset.subsetSumCompl α A := by
  by_cases hα : α ≤ #A
  · rw [subsumSetCompl_eq_subsumSetLe hα, Finset.subsetSumCompl_eq_subsetSumLe hα]
    exact subsumSetLe_val (#A - α) A
  · have hlt : #A < α := Nat.lt_of_not_ge hα
    rw [subsumSetCompl_eq_empty_of_lt hlt, Finset.subsetSumCompl_eq_empty_of_lt hlt]

/-- Antitonicity of `subsumSetGe` in the threshold `α`. -/
theorem subsumSetGe_anti {α β : ℕ} {S : _root_.Multiset M} (h : α ≤ β) :
    subsumSetGe β S ⊆ subsumSetGe α S := fun _ hx ↦
  let ⟨T, hTS, hT, hsum⟩ := mem_subsumSetGe_iff.mp hx
  mem_subsumSetGe_iff.mpr ⟨T, hTS, h.trans hT, hsum⟩

/-- Antitonicity of `subsumSetCompl` in the threshold `α`. -/
theorem subsumSetCompl_anti {α β : ℕ} {S : _root_.Multiset M} (h : α ≤ β) :
    subsumSetCompl β S ⊆ subsumSetCompl α S := fun _ hx ↦
  let ⟨T, hTS, hT, hsum⟩ := mem_subsumSetCompl_iff.mp hx
  mem_subsumSetCompl_iff.mpr ⟨T, hTS, by omega, hsum⟩

/-- Monotonicity of `subsumSetLe` in the cardinality bound `m`. -/
theorem subsumSetLe_mono_left {m n : ℕ} {S : _root_.Multiset M} (h : m ≤ n) :
    subsumSetLe m S ⊆ subsumSetLe n S := fun _ hx ↦
  let ⟨T, hTS, hT, hsum⟩ := mem_subsumSetLe_iff.mp hx
  mem_subsumSetLe_iff.mpr ⟨T, hTS, hT.trans h, hsum⟩

/-- Monotonicity of `subsumSetGe` under multiset inclusion. -/
theorem subsumSetGe_mono {α : ℕ} {S₁ S₂ : _root_.Multiset M} (h : S₁ ≤ S₂) :
    subsumSetGe α S₁ ⊆ subsumSetGe α S₂ := fun _ hx ↦
  let ⟨T, hT, hcard, hsum⟩ := mem_subsumSetGe_iff.mp hx
  mem_subsumSetGe_iff.mpr ⟨T, hT.trans h, hcard, hsum⟩

/-- Monotonicity of `subsumSetLe` under multiset inclusion. -/
theorem subsumSetLe_mono {m : ℕ} {S₁ S₂ : _root_.Multiset M} (h : S₁ ≤ S₂) :
    subsumSetLe m S₁ ⊆ subsumSetLe m S₂ := fun _ hx ↦
  let ⟨T, hT, hcard, hsum⟩ := mem_subsumSetLe_iff.mp hx
  mem_subsumSetLe_iff.mpr ⟨T, hT.trans h, hcard, hsum⟩

private lemma sum_filter_ne_zero (T : _root_.Multiset M) : (T.filter (· ≠ 0)).sum = T.sum := by
  conv_rhs => rw [← filter_add_not (· = (0 : M)) T]
  have h0 : (T.filter (· = (0 : M))).sum = 0 := sum_eq_zero fun _ hx ↦ (mem_filter.mp hx).2
  rw [sum_add, h0, zero_add]

private lemma card_eq_count_zero_add_card_filter_ne_zero (S : _root_.Multiset M) :
    S.card = S.count 0 + (S.filter (· ≠ 0)).card := by
  conv_lhs => rw [← filter_add_not (· = (0 : M)) S]
  rw [card_add, filter_eq', card_replicate]

/-- For `α ≤ S.count 0`, `subsumSetCompl α S` reduces to
`subsumSetCompl 0 (S.filter (· ≠ 0))`. -/
theorem subsumSetCompl_eq_filter_ne_zero_zero {S : _root_.Multiset M} {α : ℕ}
    (hα : α ≤ S.count 0) :
    subsumSetCompl α S = subsumSetCompl 0 (S.filter (· ≠ 0)) := by
  have hcardS := card_eq_count_zero_add_card_filter_ne_zero S
  ext x
  simp only [mem_subsumSetCompl_iff, add_zero]
  constructor
  · rintro ⟨T, hTS, _, rfl⟩
    have hTf : T.filter (· ≠ 0) ≤ S.filter (· ≠ 0) := filter_le_filter _ hTS
    exact ⟨T.filter (· ≠ 0), hTf, card_le_card hTf, sum_filter_ne_zero T⟩
  · rintro ⟨T', hT'S, hcard', rfl⟩
    exact ⟨T', hT'S.trans (filter_le _ S), by omega, rfl⟩

/-- Zero-multiplicity reduction: `subsumSetCompl (S.count 0 + β) S` equals
`subsumSetCompl β (S.filter (· ≠ 0))` for every `β : ℕ`. -/
theorem subsumSetCompl_count_zero_add {S : _root_.Multiset M} (β : ℕ) :
    subsumSetCompl (S.count 0 + β) S = subsumSetCompl β (S.filter (· ≠ 0)) := by
  have hcardS := card_eq_count_zero_add_card_filter_ne_zero S
  ext x
  simp only [mem_subsumSetCompl_iff]
  constructor
  · rintro ⟨T, hTS, hcardT, rfl⟩
    have hTf : T.filter (· ≠ 0) ≤ S.filter (· ≠ 0) := filter_le_filter _ hTS
    have hcardTf : (T.filter (· ≠ 0)).card ≤ T.card := card_le_card (filter_le _ T)
    exact ⟨T.filter (· ≠ 0), hTf, by omega, sum_filter_ne_zero T⟩
  · rintro ⟨T', hT'S, hcard', rfl⟩
    exact ⟨T', hT'S.trans (filter_le _ S), by omega, rfl⟩

end AddCommMonoid

section HomTransport

variable {M N : Type*} [DecidableEq M] [DecidableEq N] [AddCommMonoid M] [AddCommMonoid N]

private lemma subsumSetFilter_map (f : M →+ N) (P : ℕ → Prop) [DecidablePred P]
    (S : _root_.Multiset M) :
    (((S.map f).powerset.filter fun U ↦ P U.card).toFinset.image _root_.Multiset.sum) =
      ((S.powerset.filter fun T ↦ P T.card).toFinset.image _root_.Multiset.sum).image f := by
  ext y
  simp only [_root_.Finset.mem_image, mem_toFinset, mem_filter, mem_powerset]
  constructor
  · rintro ⟨U, ⟨hUS, hPU⟩, rfl⟩
    have hmem : U ∈ powersetCard U.card (S.map f) := mem_powersetCard.mpr ⟨hUS, rfl⟩
    rw [powersetCard_map, mem_map] at hmem
    obtain ⟨T, hT, rfl⟩ := hmem
    rw [card_map] at hPU
    exact ⟨T.sum, ⟨T, ⟨(mem_powersetCard.mp hT).1, hPU⟩, rfl⟩, f.map_multiset_sum T⟩
  · rintro ⟨_, ⟨T, ⟨hTS, hPT⟩, rfl⟩, rfl⟩
    exact ⟨T.map f, ⟨map_le_map hTS, by rwa [card_map]⟩, (f.map_multiset_sum T).symm⟩

/-- Transport of `subsumSetGe` along an additive monoid homomorphism. -/
theorem subsumSetGe_map (f : M →+ N) (α : ℕ) (S : _root_.Multiset M) :
    subsumSetGe α (S.map f) = (subsumSetGe α S).image f :=
  subsumSetFilter_map f (α ≤ ·) S

/-- Transport of `subsumSetLe` along an additive monoid homomorphism. -/
theorem subsumSetLe_map (f : M →+ N) (m : ℕ) (S : _root_.Multiset M) :
    subsumSetLe m (S.map f) = (subsumSetLe m S).image f :=
  subsumSetFilter_map f (· ≤ m) S

/-- Transport of `subsumSetCompl` along an additive monoid homomorphism. -/
theorem subsumSetCompl_map (f : M →+ N) (α : ℕ) (S : _root_.Multiset M) :
    subsumSetCompl α (S.map f) = (subsumSetCompl α S).image f := by
  have hcard : (S.map f).card = S.card := card_map f S
  by_cases hα : α ≤ S.card
  · rw [subsumSetCompl_eq_subsumSetLe (hcard ▸ hα), hcard, subsumSetLe_map,
      ← subsumSetCompl_eq_subsumSetLe hα]
  · have hlt : S.card < α := Nat.lt_of_not_ge hα
    rw [subsumSetCompl_eq_empty_of_lt (hcard ▸ hlt), subsumSetCompl_eq_empty_of_lt hlt,
      _root_.Finset.image_empty]

/-- An injective additive monoid homomorphism preserves the cardinality of `subsumSetGe`. -/
theorem card_subsumSetGe_map_of_injective {f : M →+ N} (hf : Function.Injective f)
    (α : ℕ) (S : _root_.Multiset M) : #(subsumSetGe α (S.map f)) = #(subsumSetGe α S) := by
  rw [subsumSetGe_map, _root_.Finset.card_image_of_injective _ hf]

/-- An injective additive monoid homomorphism preserves the cardinality of `subsumSetCompl`. -/
theorem card_subsumSetCompl_map_of_injective {f : M →+ N} (hf : Function.Injective f)
    (α : ℕ) (S : _root_.Multiset M) : #(subsumSetCompl α (S.map f)) = #(subsumSetCompl α S) := by
  rw [subsumSetCompl_map, _root_.Finset.card_image_of_injective _ hf]

end HomTransport

section AddCommGroup

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

/-- Submultiset complementation duality: `subsumSetGe α S` is the image of `subsumSetCompl α S`
under `x ↦ S.sum - x`. -/
theorem subsumSetGe_eq_image_sum_sub (α : ℕ) (S : _root_.Multiset G) :
    subsumSetGe α S = (subsumSetCompl α S).image fun x ↦ S.sum - x := by
  ext y
  simp only [mem_subsumSetGe_iff, _root_.Finset.mem_image, mem_subsumSetCompl_iff]
  constructor
  · rintro ⟨T, hTS, hcardT, rfl⟩
    obtain ⟨U, hSTU⟩ := le_iff_exists_add.mp hTS
    have hUS : U ≤ S := hSTU.symm ▸ le_add_left U T
    have hcard : S.card = T.card + U.card := by rw [hSTU, card_add]
    have hsum : T.sum + U.sum = S.sum := by rw [← sum_add, ← hSTU]
    exact ⟨U.sum, ⟨U, hUS, by omega, rfl⟩, (eq_sub_of_add_eq hsum).symm⟩
  · rintro ⟨_, ⟨U, hUS, hcardU, rfl⟩, rfl⟩
    obtain ⟨T, hSUT⟩ := le_iff_exists_add.mp hUS
    have hTS : T ≤ S := hSUT.symm ▸ le_add_left T U
    have hcard : S.card = U.card + T.card := by rw [hSUT, card_add]
    have hsum : T.sum + U.sum = S.sum := by rw [add_comm, ← sum_add, ← hSUT]
    exact ⟨T, hTS, by omega, eq_sub_of_add_eq hsum⟩

/-- Submultiset complementation duality: `subsumSetCompl α S` is the image of `subsumSetGe α S`
under `x ↦ S.sum - x`. -/
theorem subsumSetCompl_eq_image_sum_sub (α : ℕ) (S : _root_.Multiset G) :
    subsumSetCompl α S = (subsumSetGe α S).image fun x ↦ S.sum - x := by
  rw [subsumSetGe_eq_image_sum_sub, _root_.Finset.image_image]
  have hid : ((fun x : G ↦ S.sum - x) ∘ fun x : G ↦ S.sum - x) = id := by
    ext x; simp
  rw [hid, _root_.Finset.image_id]

/-- Pointwise-subtraction form of submultiset complementation duality:
`subsumSetGe α S = {S.sum} - subsumSetCompl α S`. -/
theorem subsumSetGe_eq_singleton_sum_sub (α : ℕ) (S : _root_.Multiset G) :
    subsumSetGe α S = ({S.sum} : _root_.Finset G) - subsumSetCompl α S := by
  rw [subsumSetGe_eq_image_sum_sub, _root_.Finset.singleton_sub]

/-- Complementation preserves restricted submultiset-sum cardinality:
`#(subsumSetGe α S) = #(subsumSetCompl α S)`. -/
theorem card_subsumSetGe_eq_card_subsumSetCompl (α : ℕ) (S : _root_.Multiset G) :
    #(subsumSetGe α S) = #(subsumSetCompl α S) := by
  rw [subsumSetGe_eq_image_sum_sub]
  exact _root_.Finset.card_image_of_injective _ sub_right_injective

/-- When `α ≤ S.card`, `#(subsumSetGe α S) = #(subsumSetLe (S.card - α) S)`. -/
theorem card_subsumSetGe_eq_card_subsumSetLe {α : ℕ} {S : _root_.Multiset G} (hα : α ≤ S.card) :
    #(subsumSetGe α S) = #(subsumSetLe (S.card - α) S) := by
  rw [card_subsumSetGe_eq_card_subsumSetCompl, subsumSetCompl_eq_subsumSetLe hα]

/-- For `α ≤ S.count 0`, `#(subsumSetGe α S) = #(subsumSetGe 0 (S.filter (· ≠ 0)))`. -/
theorem card_subsumSetGe_eq_filter_ne_zero_zero {S : _root_.Multiset G} {α : ℕ}
    (hα : α ≤ S.count 0) :
    #(subsumSetGe α S) = #(subsumSetGe 0 (S.filter (· ≠ 0))) := by
  rw [card_subsumSetGe_eq_card_subsumSetCompl, card_subsumSetGe_eq_card_subsumSetCompl,
    subsumSetCompl_eq_filter_ne_zero_zero hα]

/-- Zero-multiplicity reduction for `#(subsumSetGe · S)` in an abelian group:
`#(subsumSetGe (S.count 0 + β) S) = #(subsumSetGe β (S.filter (· ≠ 0)))`. -/
theorem card_subsumSetGe_count_zero_add {S : _root_.Multiset G} (β : ℕ) :
    #(subsumSetGe (S.count 0 + β) S) = #(subsumSetGe β (S.filter (· ≠ 0))) := by
  rw [card_subsumSetGe_eq_card_subsumSetCompl, card_subsumSetGe_eq_card_subsumSetCompl,
    subsumSetCompl_count_zero_add]

end AddCommGroup

end Multiset

end Papers.arxiv_1909_00194

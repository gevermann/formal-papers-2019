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

public import Papers.arxiv_1909_00194.RestrictedSumsets
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Direct and Inverse Subset-Sum Theorems in Ordered Abelian Groups

This module proves the linearly ordered abelian group counterparts of Section 2 of Jagannath Bhanja
and Ram Krishna Pandey, *Inverse problems for certain subsequence sums in integers*
(`arXiv:1909.00194v1`), which `Papers.arxiv_1909_00194.SubsetSums` specializes to `ℤ`:

1. **Minimum-sum single-element removal step**: for a strictly positive finite subset `A ⊆ G` and
   `α ≤ #A`, removing each of the `α` smallest elements yields
   `#(subsetSumGe α A) + α ≤ #(subsetSumGe (α - 1) A)`.
2. **Sharp direct lower bounds**: `#A * (#A + 1) / 2 - α * (α + 1) / 2 + 1 ≤ #(subsetSumGe α A)`
   for strictly positive `A` and `α ≤ #A`, attained by `(Finset.Icc 1 k).image (· • g)` (`0 < g`),
   and the corresponding `0 ∈ A` nonnegative bounds attained by
   `(Finset.Icc 0 (k - 1)).image (· • g)`.
3. **Inverse theorems**: for `4 ≤ #A` strictly positive elements and `α + 2 ≤ #A`, equality forces
   `A = (Finset.Icc 1 #A).image (· • A.min' _)`; zero-erasure yields the `5 ≤ #A` nonnegative
   inverse theorem, and `α = 0` recovers Nathanson's unrestricted subset-sum inverse theorem.
4. **Boundary and small-cardinality classification**: exact evaluations at `α ∈ {#A - 1, #A}` and
   `#A = 2`, together with the `#A = 3` extremal characterization `a₃ = a₁ + a₂`.

All declarations are isolated inside `namespace Papers.arxiv_1909_00194.Finset`.

## Main declarations

* `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_add_le_card_subsetSumGe_pred`: single-element
  removal step.
* `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_ge_of_pos`,
  `Papers.arxiv_1909_00194.Finset.natCast_card_subsetSumGe_ge_of_pos`,
  `Papers.arxiv_1909_00194.Finset.card_image_nsmul_Icc_one`,
  `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_image_nsmul_Icc_one`,
  `Papers.arxiv_1909_00194.Finset.natCast_card_subsetSumGe_image_nsmul_Icc_one`: positive direct
  lower bound and progression sharpness.
* `Papers.arxiv_1909_00194.Finset.natCast_card_subsetSumGe_ge_of_nonneg`,
  `Papers.arxiv_1909_00194.Finset.card_image_nsmul_Icc_zero`,
  `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_image_nsmul_Icc_zero`,
  `Papers.arxiv_1909_00194.Finset.natCast_card_subsetSumGe_image_nsmul_Icc_zero`: nonnegative
  `0 ∈ A` direct lower bound and sharpness.
* `Papers.arxiv_1909_00194.Finset.eq_image_nsmul_Icc_of_card_subsetSumGe_eq`,
  `Papers.arxiv_1909_00194.Finset.eq_image_nsmul_Icc_of_natCast_card_subsetSumGe_eq`,
  `Papers.arxiv_1909_00194.Finset.eq_image_nsmul_Icc_zero_of_natCast_card_subsetSumGe_eq`:
  ordered-group inverse theorems.
* `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_card_sub_one`,
  `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_zero_of_card_eq_two`,
  `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_one_triple_eq_six_iff`,
  `Papers.arxiv_1909_00194.Finset.card_subsetSumGe_zero_triple_eq_seven_iff`: boundary and
  small-cardinality extremal classifications.
-/

public section

open scoped Finset

namespace Papers.arxiv_1909_00194

namespace Finset

open _root_.Finset

/-! ### Triangular-number and monoid/order preliminaries -/

section TriangularHelpers

private lemma two_dvd_mul_succ (m : ℕ) : 2 ∣ m * (m + 1) := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · exact ⟨q * (2 * q + 1), by ring⟩
  · exact ⟨(2 * q + 1) * (q + 1), by ring⟩

private lemma triangular_succ (m : ℕ) :
    (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
  have h : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by positivity)]

private lemma triangular_mono {α β : ℕ} (h : α ≤ β) : α * (α + 1) / 2 ≤ β * (β + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

private lemma natCast_triangular (m : ℕ) :
    ((m * (m + 1) / 2 : ℕ) : ℤ) = ((m : ℤ) * (m + 1)) / 2 := by
  obtain ⟨q, hq⟩ := two_dvd_mul_succ m
  have hqZ : ((m : ℤ) * (m + 1)) = 2 * (q : ℤ) := by exact_mod_cast hq
  rw [hq, hqZ]; omega

private lemma natCast_triangular_bound {k α : ℕ} (hα : α ≤ k) :
    ((k * (k + 1) / 2 - α * (α + 1) / 2 + 1 : ℕ) : ℤ) =
      ((k : ℤ) * (k + 1)) / 2 - ((α : ℤ) * (α + 1)) / 2 + 1 := by
  rw [Nat.cast_add, Nat.cast_sub (triangular_mono hα), natCast_triangular, natCast_triangular,
    Nat.cast_one]

private lemma natCast_pred_triangular {m : ℕ} (hm : 1 ≤ m) :
    (((m - 1) * m / 2 : ℕ) : ℤ) = (((m : ℤ) - 1) * m) / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  change ((n * (n + 1) / 2 : ℕ) : ℤ) = (((n + 1 : ℕ) : ℤ) - 1) * ((n + 1 : ℕ) : ℤ) / 2
  rw [natCast_triangular]; push_cast; ring_nf

private lemma sum_Icc_one_eq_triangular (m : ℕ) :
    ∑ i ∈ _root_.Finset.Icc 1 m, i = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [_root_.Finset.sum_Icc_succ_top (by omega), ih, triangular_succ]

end TriangularHelpers

section AddCommMonoid

variable {M : Type*} [DecidableEq M] [AddCommMonoid M]

/-- At the upper boundary threshold `α = #A`, `subsetSumGe #A A` has cardinality `1`. -/
theorem card_subsetSumGe_card (A : _root_.Finset M) : #(subsetSumGe #A A) = 1 := by
  rw [subsetSumGe_card, card_singleton]

/-- For any finite subset `A` of a commutative monoid,
`subsetSumGe 0 A = insert 0 (subsetSumGe 1 A)`. -/
theorem subsetSumGe_zero_eq_insert_subsetSumGe_one (A : _root_.Finset M) :
    subsetSumGe 0 A = insert 0 (subsetSumGe 1 A) := by
  ext x
  simp only [mem_subsetSumGe_iff, Nat.zero_le, true_and, mem_insert]
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hBA, rfl⟩
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · exact Or.inl sum_empty
    · exact Or.inr ⟨B, hBA, card_pos.mpr hBne, rfl⟩
  · rintro (rfl | ⟨B, hBA, -, rfl⟩)
    · exact ⟨∅, empty_subset A, sum_empty⟩
    · exact ⟨B, hBA, rfl⟩

/-- `0` belongs to `(Finset.Icc 0 (k - 1)).image (· • g)` for every `g` and `k`. -/
theorem zero_mem_image_nsmul_Icc_zero (g : M) (k : ℕ) :
    (0 : M) ∈ (_root_.Finset.Icc 0 (k - 1)).image (· • g) :=
  mem_image.mpr ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, zero_nsmul g⟩

private lemma insert_zero_image_nsmul_Icc_one (d : M) (m : ℕ) :
    insert (0 : M) ((_root_.Finset.Icc 1 m).image (· • d)) =
      (_root_.Finset.Icc 0 m).image (· • d) := by
  ext x
  simp only [mem_insert, mem_image, mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨n, ⟨hn1, hnm⟩, rfl⟩)
    · exact ⟨0, ⟨le_rfl, Nat.zero_le m⟩, zero_nsmul d⟩
    · exact ⟨n, ⟨by omega, hnm⟩, rfl⟩
  · rintro ⟨n, ⟨-, hnm⟩, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn_pos
    · exact Or.inl (zero_nsmul d)
    · exact Or.inr ⟨n, ⟨hn_pos, hnm⟩, rfl⟩

private lemma add_mem_subsetSumLe_two_of_ne {A : _root_.Finset M} {u v : M}
    (hu : u ∈ A) (hv : v ∈ A) (hne : u ≠ v) : u + v ∈ subsetSumLe 2 A := by
  refine mem_subsetSumLe_iff.mpr ⟨{u, v}, ?_, card_pair hne ▸ le_rfl, sum_pair hne⟩
  intro z hz
  rcases mem_insert.mp hz with rfl | hz'
  · exact hu
  · exact (mem_singleton.mp hz') ▸ hv

end AddCommMonoid

section LinearOrderPreliminary

private lemma fin_val_le_of_strictMono {r k : ℕ} {e : Fin r → Fin k} (he : StrictMono e)
    (j : Fin r) : (j : ℕ) ≤ (e j : ℕ) := by
  have haux : ∀ (n : ℕ) (hn : n < r), n ≤ (e ⟨n, hn⟩ : ℕ) := by
    intro n; induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hlt : (e ⟨n, Nat.lt_of_succ_lt hn⟩ : ℕ) < (e ⟨n + 1, hn⟩ : ℕ) :=
        he (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
      have hle := ih (Nat.lt_of_succ_lt hn); omega
  exact haux j.val j.isLt

private lemma orderEmbOfCardLe_le_of_subset {α : Type*} [LinearOrder α] {A B : _root_.Finset α}
    {m : ℕ} (hBA : B ⊆ A) (hA : m ≤ #A) (hB : m ≤ #B) (i : Fin m) :
    A.orderEmbOfCardLe hA i ≤ B.orderEmbOfCardLe hB i := by
  let e : Fin #B → Fin #A := fun j ↦
    (A.orderIsoOfFin rfl).symm ⟨B.orderEmbOfFin rfl j, hBA (orderEmbOfFin_mem B rfl j)⟩
  have he_strict : StrictMono e := fun _ _ hj ↦
    (A.orderIsoOfFin rfl).symm.strictMono
      (Subtype.mk_lt_mk.mpr ((B.orderEmbOfFin rfl).strictMono hj))
  have hj_le : Fin.castLE hA i ≤ e (Fin.castLE hB i) :=
    Fin.le_iff_val_le_val.mpr (fin_val_le_of_strictMono he_strict (Fin.castLE hB i))
  refine ((A.orderEmbOfFin rfl).monotone hj_le).trans_eq ?_
  rw [← coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]; rfl

private lemma card_image_orderEmbOfCardLe {α : Type*} [LinearOrder α] (A : _root_.Finset α)
    {m : ℕ} (hm : m ≤ #A) : #(univ.image (A.orderEmbOfCardLe hm)) = m := by
  rw [card_image_of_injective _ (A.orderEmbOfCardLe hm).injective, card_fin]

private lemma image_orderEmbOfCardLe_subset {α : Type*} [LinearOrder α] (A : _root_.Finset α)
    {m : ℕ} (hm : m ≤ #A) : univ.image (A.orderEmbOfCardLe hm) ⊆ A :=
  image_subset_iff.mpr fun i _ ↦ orderEmbOfCardLe_mem A hm i

/-- The sum of the `α` smallest elements of `A` belongs to `subsetSumGe α A` whenever `α ≤ #A`. -/
theorem sum_orderEmbOfCardLe_mem_subsetSumGe {M : Type*} [AddCommMonoid M] [LinearOrder M]
    {A : _root_.Finset M} {α : ℕ} (hα : α ≤ #A) :
    (∑ i : Fin α, A.orderEmbOfCardLe hα i) ∈ subsetSumGe α A :=
  mem_subsetSumGe_iff.mpr ⟨univ.image (A.orderEmbOfCardLe hα), image_orderEmbOfCardLe_subset A hα,
    (card_image_orderEmbOfCardLe A hα).ge,
    sum_image fun _ _ _ _ h ↦ (A.orderEmbOfCardLe hα).injective h⟩

/-- For any nonempty finite subset `A` of strictly positive elements in an abelian group with a
linear order, `#(subsetSumGe (#A - 1) A) = #A + 1`. -/
theorem card_subsetSumGe_card_sub_one {G : Type*} [AddCommGroup G] [LinearOrder G]
    {A : _root_.Finset G} (hA : A.Nonempty) (hpos : ∀ a ∈ A, 0 < a) :
    #(subsetSumGe (#A - 1) A) = #A + 1 := by
  have h1 : 1 ≤ #A := card_pos.mpr hA
  rw [card_subsetSumGe_eq_card_subsetSumLe (Nat.sub_le #A 1), show #A - (#A - 1) = 1 by omega,
    subsetSumLe_one, card_insert_of_notMem fun h0 ↦ (hpos 0 h0).false]

end LinearOrderPreliminary

/-! ### Ordered abelian group theory: direct and inverse theorems -/

section LinearOrderedAddCommGroup

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-! #### Minimum-sum single-element removal step -/

/-- In a linearly ordered abelian group, if every element of `A` is strictly positive and
`α ≤ #A`, then every subset `B ⊆ A` of cardinality `α ≤ #B` distinct from the `α` smallest
elements of `A` has sum strictly greater than `∑ i : Fin α, A.orderEmbOfCardLe hα i`. -/
theorem sum_orderEmbOfCardLe_lt_sum_of_ne {A B : _root_.Finset G} {α : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hα : α ≤ #A) (hBA : B ⊆ A) (hB : α ≤ #B)
    (hne : B ≠ univ.image (A.orderEmbOfCardLe hα)) :
    ∑ i : Fin α, A.orderEmbOfCardLe hα i < ∑ b ∈ B, b := by
  let B₀ := univ.image (B.orderEmbOfCardLe hB)
  have hB₀_sub : B₀ ⊆ B := image_orderEmbOfCardLe_subset B hB
  have hB₀_card : #B₀ = α := card_image_orderEmbOfCardLe B hB
  have hB₀_sum : ∑ b ∈ B₀, b = ∑ i : Fin α, B.orderEmbOfCardLe hB i :=
    sum_image fun _ _ _ _ h ↦ (B.orderEmbOfCardLe hB).injective h
  have hle_pt : ∀ i : Fin α, A.orderEmbOfCardLe hα i ≤ B.orderEmbOfCardLe hB i :=
    orderEmbOfCardLe_le_of_subset hBA hα hB
  rcases hB.eq_or_lt with hBeq | hBlt
  · have hB₀_eq : B₀ = B := eq_of_subset_of_card_le hB₀_sub (by omega)
    have hex : ∃ i ∈ (univ : _root_.Finset (Fin α)),
        A.orderEmbOfCardLe hα i < B.orderEmbOfCardLe hB i := by
      by_contra! hall
      have hfun : (A.orderEmbOfCardLe hα : Fin α → G) = B.orderEmbOfCardLe hB :=
        funext fun i ↦ (hle_pt i).antisymm (hall i (mem_univ i))
      exact hne (by rw [← hB₀_eq]; simp [B₀, hfun])
    rw [← hB₀_eq, hB₀_sum]
    exact sum_lt_sum (fun i _ ↦ hle_pt i) hex
  · have hsdiff_card := card_sdiff_add_card_eq_card hB₀_sub
    have hsdiff_pos : 0 < ∑ b ∈ B \ B₀, b :=
      sum_pos (fun b hb ↦ hpos b (hBA (sdiff_subset hb))) (card_pos.mp (by omega))
    calc ∑ i : Fin α, A.orderEmbOfCardLe hα i
        ≤ ∑ i : Fin α, B.orderEmbOfCardLe hB i := sum_le_sum fun i _ ↦ hle_pt i
      _ = ∑ b ∈ B₀, b := hB₀_sum.symm
      _ < ∑ b ∈ B \ B₀, b + ∑ b ∈ B₀, b := lt_add_of_pos_left _ hsdiff_pos
      _ = ∑ b ∈ B, b := sum_sdiff hB₀_sub

/-- For a strictly positive finite subset `A` of a linearly ordered abelian group and `α ≤ #A`,
the minimum element of `subsetSumGe α A` equals the sum of the `α` smallest elements of `A`. -/
theorem min'_subsetSumGe_eq_sum_orderEmbOfCardLe {A : _root_.Finset G} {α : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hα : α ≤ #A) :
    (subsetSumGe α A).min' (subsetSumGe_nonempty_iff.mpr hα) =
      ∑ i : Fin α, A.orderEmbOfCardLe hα i := by
  refine le_antisymm (min'_le _ _ (sum_orderEmbOfCardLe_mem_subsetSumGe hα))
    (le_min' _ _ _ fun x hx ↦ ?_)
  obtain ⟨B, hBA, hB, rfl⟩ := mem_subsetSumGe_iff.mp hx
  by_cases hne : B = univ.image (A.orderEmbOfCardLe hα)
  · rw [hne, sum_image fun _ _ _ _ h ↦ (A.orderEmbOfCardLe hα).injective h]
  · exact (sum_orderEmbOfCardLe_lt_sum_of_ne hpos hα hBA hB hne).le

/-- Subtracting the `i`-th smallest element of `A` from the sum of the `α` smallest elements is
strictly antitone in `i : Fin α`. -/
theorem strictAnti_sum_orderEmbOfCardLe_sub {A : _root_.Finset G} {α : ℕ} (hα : α ≤ #A) :
    StrictAnti fun i : Fin α ↦
      (∑ j : Fin α, A.orderEmbOfCardLe hα j) - A.orderEmbOfCardLe hα i :=
  fun _ _ hij ↦ sub_lt_sub_left ((A.orderEmbOfCardLe hα).strictMono hij) _

/-- Removing the `i`-th smallest element from the `α` smallest elements of a strictly positive set
`A` produces an element of `subsetSumGe (α - 1) A \ subsetSumGe α A`. -/
theorem sum_orderEmbOfCardLe_sub_mem_sdiff_subsetSumGe {A : _root_.Finset G} {α : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hα : α ≤ #A) (i : Fin α) :
    (∑ j : Fin α, A.orderEmbOfCardLe hα j) - A.orderEmbOfCardLe hα i ∈
      subsetSumGe (α - 1) A \ subsetSumGe α A := by
  let B₀ := univ.image (A.orderEmbOfCardLe hα)
  let a_i := A.orderEmbOfCardLe hα i
  have ha_mem : a_i ∈ B₀ := mem_image_of_mem _ (mem_univ i)
  have hB₀_sum : ∑ b ∈ B₀, b = ∑ j : Fin α, A.orderEmbOfCardLe hα j :=
    sum_image fun _ _ _ _ h ↦ (A.orderEmbOfCardLe hα).injective h
  refine mem_sdiff.mpr ⟨mem_subsetSumGe_iff.mpr ⟨B₀.erase a_i,
    (erase_subset a_i B₀).trans (image_orderEmbOfCardLe_subset A hα), ?_, ?_⟩, fun hmem ↦ ?_⟩
  · rw [card_erase_of_mem ha_mem, card_image_orderEmbOfCardLe]
  · rw [← hB₀_sum, sum_erase_eq_sub ha_mem]
  · have hle := min'_le _ _ hmem
    rw [min'_subsetSumGe_eq_sum_orderEmbOfCardLe hpos hα] at hle
    exact (sub_lt_self _ (hpos a_i (orderEmbOfCardLe_mem A hα i))).not_ge hle

/-- Successor-threshold form of the minimum-sum single-element removal step: when `α + 1 ≤ #A` and
every element of `A` is strictly positive,
`#(subsetSumGe (α + 1) A) + (α + 1) ≤ #(subsetSumGe α A)`. -/
theorem card_subsetSumGe_succ_add_le_card_subsetSumGe {A : _root_.Finset G} {α : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hα : α + 1 ≤ #A) :
    #(subsetSumGe (α + 1) A) + (α + 1) ≤ #(subsetSumGe α A) := by
  let φ : Fin (α + 1) → G := fun i ↦
    (∑ j : Fin (α + 1), A.orderEmbOfCardLe hα j) - A.orderEmbOfCardLe hα i
  have hφ_inj : Function.Injective φ := (strictAnti_sum_orderEmbOfCardLe_sub hα).injective
  have hφ_sdiff : univ.image φ ⊆ subsetSumGe α A \ subsetSumGe (α + 1) A :=
    image_subset_iff.mpr fun i _ ↦ sum_orderEmbOfCardLe_sub_mem_sdiff_subsetSumGe hpos hα i
  have hdisj : Disjoint (subsetSumGe (α + 1) A) (univ.image φ) :=
    disjoint_left.mpr fun _ hx hφx ↦ (mem_sdiff.mp (hφ_sdiff hφx)).2 hx
  have hunion : subsetSumGe (α + 1) A ∪ univ.image φ ⊆ subsetSumGe α A :=
    union_subset (subsetSumGe_anti (Nat.le_succ α)) (hφ_sdiff.trans sdiff_subset)
  calc #(subsetSumGe (α + 1) A) + (α + 1)
      = #(subsetSumGe (α + 1) A) + #(univ.image φ) := by
        rw [card_image_of_injective _ hφ_inj, card_fin]
    _ = #(subsetSumGe (α + 1) A ∪ univ.image φ) := (card_union_of_disjoint hdisj).symm
    _ ≤ #(subsetSumGe α A) := card_le_card hunion

/-- Minimum-sum single-element removal step: for a strictly positive finite subset `A` of a
linearly ordered abelian group and `1 ≤ α ≤ #A`,
`#(subsetSumGe α A) + α ≤ #(subsetSumGe (α - 1) A)`. -/
theorem card_subsetSumGe_add_le_card_subsetSumGe_pred {A : _root_.Finset G} {α : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hα₀ : 1 ≤ α) (hα : α ≤ #A) :
    #(subsetSumGe α A) + α ≤ #(subsetSumGe (α - 1) A) := by
  obtain ⟨β, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hα₀)
  exact card_subsetSumGe_succ_add_le_card_subsetSumGe hpos hα

/-! #### Direct lower bound and homogeneous progression sharpness -/

private lemma nsmul_pos_of_pos {g : G} (hg : 0 < g) {n : ℕ} (hn : 0 < n) : 0 < n • g := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero => rw [show Nat.succ 0 = 1 from rfl, one_nsmul]; exact hg
  | succ m ih => rw [succ_nsmul]; exact add_pos ih hg

private lemma strictMono_nsmul_of_pos {g : G} (hg : 0 < g) : StrictMono (· • g : ℕ → G) := by
  intro m n hmn
  calc m • g < m • g + (n - m) • g := lt_add_of_pos_right _ (nsmul_pos_of_pos hg (by omega))
    _ = n • g := by rw [← add_nsmul, Nat.add_sub_of_le hmn.le]

private def nsmulAddHom (g : G) : ℕ →+ G where
  toFun n := n • g
  map_zero' := zero_nsmul g
  map_add' m n := add_nsmul g m n

private lemma card_subsetSumGe_add_triangular_sub_le {A : _root_.Finset G} {α β : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hαβ : α ≤ β) (hβ : β ≤ #A) :
    #(subsetSumGe β A) + (β * (β + 1) / 2 - α * (α + 1) / 2) ≤ #(subsetSumGe α A) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hαβ
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc] at hβ ⊢
    have hstep := card_subsetSumGe_succ_add_le_card_subsetSumGe hpos hβ
    have hih := ih (Nat.le_add_right α d) (by omega)
    have htri := triangular_succ (α + d)
    have hmono := triangular_mono (Nat.le_add_right α d)
    omega

/-- Sharp direct lower bound (`ℕ`-form): for any finite subset `A` of strictly positive elements
in a linearly ordered abelian group `G` and any threshold `α ≤ #A`,
`#A * (#A + 1) / 2 - α * (α + 1) / 2 + 1 ≤ #(subsetSumGe α A)`. -/
theorem card_subsetSumGe_ge_of_pos {A : _root_.Finset G} {α : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hα : α ≤ #A) :
    #A * (#A + 1) / 2 - α * (α + 1) / 2 + 1 ≤ #(subsetSumGe α A) := by
  have htel := card_subsetSumGe_add_triangular_sub_le hpos hα le_rfl
  rw [subsetSumGe_card, card_singleton] at htel; omega

/-- Sharp direct lower bound (subtraction-free `ℤ`-form): for any finite subset `A` of strictly
positive elements in a linearly ordered abelian group `G` and `α ≤ #A`,
`((#A : ℤ) * (#A + 1)) / 2 - ((α : ℤ) * (α + 1)) / 2 + 1 ≤ (#(subsetSumGe α A) : ℤ)`. -/
theorem natCast_card_subsetSumGe_ge_of_pos {A : _root_.Finset G} {α : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hα : α ≤ #A) :
    ((#A : ℤ) * (#A + 1)) / 2 - ((α : ℤ) * (α + 1)) / 2 + 1 ≤ (#(subsetSumGe α A) : ℤ) := by
  rw [← natCast_triangular_bound hα]
  exact Nat.cast_le.mpr (card_subsetSumGe_ge_of_pos hpos hα)

/-- For `0 < g`, the homogeneous progression `(Finset.Icc 1 k).image (· • g)` has
cardinality `k`. -/
theorem card_image_nsmul_Icc_one {g : G} (hg : 0 < g) (k : ℕ) :
    #((_root_.Finset.Icc 1 k).image (· • g)) = k := by
  rw [card_image_of_injective _ (strictMono_nsmul_of_pos hg).injective, Nat.card_Icc]; omega

/-- Every element of `(Finset.Icc 1 k).image (· • g)` (`0 < g`) is strictly positive. -/
theorem pos_of_mem_image_nsmul_Icc_one {g : G} {k : ℕ} {x : G} (hg : 0 < g)
    (hx : x ∈ (_root_.Finset.Icc 1 k).image (· • g)) : 0 < x := by
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
  exact nsmul_pos_of_pos hg (mem_Icc.mp hn).1

private lemma triangular_le_sum_of_subset_Icc_one {k α : ℕ} {B : _root_.Finset ℕ}
    (hBI : B ⊆ _root_.Finset.Icc 1 k) (hBα : α ≤ #B) :
    α * (α + 1) / 2 ≤ ∑ b ∈ B, b := by
  let g := B.orderEmbOfCardLe hBα
  have hpt : ∀ (n : ℕ) (hn : n < α), n + 1 ≤ g ⟨n, hn⟩ := by
    intro n; induction n with
    | zero => intro hn; exact (mem_Icc.mp (hBI (orderEmbOfCardLe_mem B hBα ⟨0, hn⟩))).1
    | succ n ih =>
      intro hn
      have hlt : g ⟨n, Nat.lt_of_succ_lt hn⟩ < g ⟨n + 1, hn⟩ :=
        g.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
      have hprev := ih (Nat.lt_of_succ_lt hn); omega
  have hbij : ∑ i : Fin α, ((i : ℕ) + 1) = ∑ m ∈ _root_.Finset.Icc 1 α, m :=
    sum_bij (fun i _ ↦ (i : ℕ) + 1)
      (fun i _ ↦ mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.add_right_cancel h))
      (fun m hm ↦ ⟨⟨m - 1, by obtain ⟨h1, h2⟩ := mem_Icc.mp hm; omega⟩, mem_univ _,
        Nat.sub_add_cancel (mem_Icc.mp hm).1⟩)
      (fun _ _ ↦ rfl)
  have hsum_im : ∑ b ∈ univ.image g, b = ∑ i : Fin α, g i :=
    sum_image fun _ _ _ _ h ↦ g.injective h
  calc α * (α + 1) / 2
      = ∑ i : Fin α, ((i : ℕ) + 1) := (hbij.trans (sum_Icc_one_eq_triangular α)).symm
    _ ≤ ∑ i : Fin α, g i := sum_le_sum fun i _ ↦ hpt i.val i.isLt
    _ = ∑ b ∈ univ.image g, b := hsum_im.symm
    _ ≤ ∑ b ∈ B, b := sum_le_sum_of_subset (image_orderEmbOfCardLe_subset B hBα)

/-- Homogeneous progressions `(Finset.Icc 1 k).image (· • g)` (`0 < g`) attain the direct lower
bound at every threshold `α ≤ k` (`ℕ`-form). -/
theorem card_subsetSumGe_image_nsmul_Icc_one {g : G} {k α : ℕ} (hg : 0 < g) (hα : α ≤ k) :
    #(subsetSumGe α ((_root_.Finset.Icc 1 k).image (· • g))) =
      k * (k + 1) / 2 - α * (α + 1) / 2 + 1 := by
  let P := (_root_.Finset.Icc 1 k).image (· • g)
  have hP_card : #P = k := card_image_nsmul_Icc_one hg k
  have hlow : k * (k + 1) / 2 - α * (α + 1) / 2 + 1 ≤ #(subsetSumGe α P) := by
    rw [← hP_card]
    exact card_subsetSumGe_ge_of_pos (fun _ hx ↦ pos_of_mem_image_nsmul_Icc_one hg hx)
      (hP_card.symm ▸ hα)
  have hhom_G : #(subsetSumGe α ((_root_.Finset.Icc 1 k).image (nsmulAddHom g))) =
      #(subsetSumGe α (_root_.Finset.Icc 1 k)) :=
    card_subsetSumGe_image_of_injective (strictMono_nsmul_of_pos hg).injective α
      (_root_.Finset.Icc 1 k)
  have hsub_Icc : subsetSumGe α (_root_.Finset.Icc 1 k) ⊆
      _root_.Finset.Icc (α * (α + 1) / 2) (k * (k + 1) / 2) := fun _ hn ↦ by
    obtain ⟨B, hBI, hBα, rfl⟩ := mem_subsetSumGe_iff.mp hn
    exact mem_Icc.mpr ⟨triangular_le_sum_of_subset_Icc_one hBI hBα,
      (sum_le_sum_of_subset hBI).trans_eq (sum_Icc_one_eq_triangular k)⟩
  have hupp : #(subsetSumGe α P) ≤ k * (k + 1) / 2 - α * (α + 1) / 2 + 1 := by
    change #(subsetSumGe α ((_root_.Finset.Icc 1 k).image (nsmulAddHom g))) ≤ _
    rw [hhom_G]
    calc #(subsetSumGe α (_root_.Finset.Icc 1 k))
        ≤ #(_root_.Finset.Icc (α * (α + 1) / 2) (k * (k + 1) / 2)) := card_le_card hsub_Icc
      _ = k * (k + 1) / 2 - α * (α + 1) / 2 + 1 := by
        rw [Nat.card_Icc]; have := triangular_mono hα; omega
  exact le_antisymm hupp hlow

/-- Homogeneous progressions `(Finset.Icc 1 k).image (· • g)` (`0 < g`) attain the direct lower
bound at every threshold `α ≤ k` (`ℤ`-form). -/
theorem natCast_card_subsetSumGe_image_nsmul_Icc_one {g : G} {k α : ℕ} (hg : 0 < g) (hα : α ≤ k) :
    (#(subsetSumGe α ((_root_.Finset.Icc 1 k).image (· • g))) : ℤ) =
      ((k : ℤ) * (k + 1)) / 2 - ((α : ℤ) * (α + 1)) / 2 + 1 := by
  rw [card_subsetSumGe_image_nsmul_Icc_one hg hα, natCast_triangular_bound hα]

/-! #### Direct lower bound and sharpness for nonnegative sets containing `0` -/

/-- Direct lower bound for a finite subset `A` of nonnegative elements containing `0` (unified
subtraction-free `ℤ`-form valid for all `α ≤ #A`). -/
theorem natCast_card_subsetSumGe_ge_of_nonneg {A : _root_.Finset G} {α : ℕ}
    (hnonneg : ∀ a ∈ A, 0 ≤ a) (hzero : (0 : G) ∈ A) (hα : α ≤ #A) :
    (((#A : ℤ) - 1) * #A) / 2 - (((α : ℤ) - 1) * α) / 2 + 1 ≤ (#(subsetSumGe α A) : ℤ) := by
  have hcard_erase : #(A.erase 0) + 1 = #A := card_erase_add_one hzero
  have hpos_erase : ∀ a ∈ A.erase 0, 0 < a := fun a ha ↦
    lt_of_le_of_ne (hnonneg a (mem_of_mem_erase ha)) (ne_of_mem_erase ha).symm
  have hcast : (#(A.erase 0) : ℤ) = (#A : ℤ) - 1 := by omega
  rcases α.eq_zero_or_pos with rfl | hα_pos
  · rw [card_subsetSumGe_zero_erase_zero]
    simpa [hcast] using natCast_card_subsetSumGe_ge_of_pos hpos_erase (Nat.zero_le _)
  · obtain ⟨β, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα_pos.ne'
    rw [card_subsetSumGe_succ_erase_zero hzero]
    simpa [hcast, add_sub_cancel_right] using
      natCast_card_subsetSumGe_ge_of_pos hpos_erase (by omega : β ≤ #(A.erase 0))

private lemma image_nsmul_Icc_zero_erase_zero {g : G} (hg : 0 < g) (k : ℕ) :
    ((_root_.Finset.Icc 0 (k - 1)).image (· • g)).erase 0 =
      (_root_.Finset.Icc 1 (k - 1)).image (· • g) := by
  ext x
  simp only [mem_erase, mem_image, mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨hx0, n, ⟨-, hnk⟩, rfl⟩
    have hn0 : n ≠ 0 := by rintro rfl; exact hx0 (zero_nsmul g)
    exact ⟨n, ⟨by omega, hnk⟩, rfl⟩
  · rintro ⟨n, ⟨hn1, hnk⟩, rfl⟩
    exact ⟨(nsmul_pos_of_pos hg hn1).ne', n, ⟨by omega, hnk⟩, rfl⟩

/-- For `0 < g` and `1 ≤ k`, `(Finset.Icc 0 (k - 1)).image (· • g)` has cardinality `k`. -/
theorem card_image_nsmul_Icc_zero {g : G} {k : ℕ} (hg : 0 < g) (hk : 1 ≤ k) :
    #((_root_.Finset.Icc 0 (k - 1)).image (· • g)) = k := by
  rw [card_image_of_injective _ (strictMono_nsmul_of_pos hg).injective, Nat.card_Icc]; omega

/-- Every element of `(Finset.Icc 0 (k - 1)).image (· • g)` is nonnegative when `0 ≤ g`. -/
theorem nonneg_of_mem_image_nsmul_Icc_zero {g : G} {k : ℕ} {x : G} (hg : 0 ≤ g)
    (hx : x ∈ (_root_.Finset.Icc 0 (k - 1)).image (· • g)) : 0 ≤ x := by
  obtain ⟨n, -, rfl⟩ := mem_image.mp hx; exact nsmul_nonneg hg n

/-- Sharpness of the nonnegative direct lower bound on `(Finset.Icc 0 (k - 1)).image (· • g)`
(unified `ℤ`-form valid for all `1 ≤ k` and `α ≤ k`). -/
theorem natCast_card_subsetSumGe_image_nsmul_Icc_zero {g : G} {k α : ℕ}
    (hg : 0 < g) (hk : 1 ≤ k) (hα : α ≤ k) :
    (#(subsetSumGe α ((_root_.Finset.Icc 0 (k - 1)).image (· • g))) : ℤ) =
      (((k : ℤ) - 1) * k) / 2 - (((α : ℤ) - 1) * α) / 2 + 1 := by
  have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rcases α.eq_zero_or_pos with rfl | hα_pos
  · rw [card_subsetSumGe_zero_erase_zero, image_nsmul_Icc_zero_erase_zero hg k,
      natCast_card_subsetSumGe_image_nsmul_Icc_one hg (Nat.zero_le (k - 1)), hcast]
    ring_nf
  · obtain ⟨β, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα_pos.ne'
    rw [card_subsetSumGe_succ_erase_zero (zero_mem_image_nsmul_Icc_zero g k),
      image_nsmul_Icc_zero_erase_zero hg k,
      natCast_card_subsetSumGe_image_nsmul_Icc_one hg (by omega : β ≤ k - 1), hcast]
    push_cast; ring_nf

/-- For `0 < g` and `1 ≤ α ≤ k`, `(Finset.Icc 0 (k - 1)).image (· • g)` has threshold-`α`
subset-sum cardinality `(k - 1) * k / 2 - (α - 1) * α / 2 + 1`. -/
theorem card_subsetSumGe_image_nsmul_Icc_zero {g : G} {k α : ℕ}
    (hg : 0 < g) (hk : 1 ≤ k) (hα₀ : 1 ≤ α) (hα : α ≤ k) :
    #(subsetSumGe α ((_root_.Finset.Icc 0 (k - 1)).image (· • g))) =
      (k - 1) * k / 2 - (α - 1) * α / 2 + 1 := by
  obtain ⟨β, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hα₀)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [card_subsetSumGe_succ_erase_zero (zero_mem_image_nsmul_Icc_zero g (m + 1)),
    image_nsmul_Icc_zero_erase_zero hg (m + 1), Nat.add_sub_cancel,
    card_subsetSumGe_image_nsmul_Icc_one hg (by omega : β ≤ m)]
  simp

/-! #### Inverse theorem for strictly positive sets -/

private lemma subsetSumLe_two_eq_insert_union_of_card_eq {A : _root_.Finset G} (hA : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) (hcard : #(subsetSumLe 2 A) = 2 * #A) :
    subsetSumLe 2 A = insert 0 (A ∪ (A.erase (A.max' hA)).image (· + A.max' hA)) := by
  let amax := A.max' hA
  have hamax_mem : amax ∈ A := max'_mem A hA
  let S := (A.erase amax).image (· + amax)
  have hC_sub : insert 0 (A ∪ S) ⊆ subsetSumLe 2 A := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxU
    · exact zero_mem_subsetSumLe 2 A
    · rcases mem_union.mp hxU with hxA | hxS
      · exact subsetSumLe_mono_left (by decide : 1 ≤ 2) (subsetSumLe_one A ▸ mem_insert_of_mem hxA)
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hxS
        exact add_mem_subsetSumLe_two_of_ne (mem_of_mem_erase hy) hamax_mem (ne_of_mem_erase hy)
  have hdisj : Disjoint A S := disjoint_left.mpr fun x hxA hxS ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hxS
    exact (lt_add_of_pos_left amax (hpos y (mem_of_mem_erase hy))).not_ge (le_max' A _ hxA)
  have h0_notMem : (0 : G) ∉ A ∪ S := by
    rw [mem_union, not_or]
    refine ⟨fun h0 ↦ (hpos 0 h0).false, fun h0S ↦ ?_⟩
    obtain ⟨y, hy, hy0⟩ := mem_image.mp h0S
    exact (add_pos (hpos y (mem_of_mem_erase hy)) (hpos amax hamax_mem)).ne' hy0
  have hA_ge1 : 1 ≤ #A := card_pos.mpr hA
  have hC_card : #(insert 0 (A ∪ S)) = 2 * #A := by
    rw [card_insert_of_notMem h0_notMem, card_union_of_disjoint hdisj,
      card_image_of_injective _ (add_left_injective amax), card_erase_of_mem hamax_mem]
    omega
  exact (eq_of_subset_of_card_le hC_sub (by omega)).symm

private lemma orderEmbOfFin_succ_succ_eq_add_of_card_subsetSumLe_two_eq {A : _root_.Finset G}
    (hk : 3 ≤ #A) (hpos : ∀ a ∈ A, 0 < a) (hcard : #(subsetSumLe 2 A) = 2 * #A)
    (t : Fin (#A - 2)) :
    A.orderEmbOfFin rfl ⟨(t : ℕ) + 2, by omega⟩ =
      A.orderEmbOfFin rfl ⟨0, by omega⟩ + A.orderEmbOfFin rfl ⟨(t : ℕ) + 1, by omega⟩ := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  let a := A.orderEmbOfFin rfl
  let a₀ := a ⟨0, by omega⟩
  let a₁ := a ⟨1, by omega⟩
  let amax := A.max' hA
  have hamax_eq : amax = a ⟨#A - 1, by omega⟩ := (orderEmbOfFin_last rfl (by omega)).symm
  have ha₀_pos : 0 < a₀ := hpos a₀ (orderEmbOfFin_mem A rfl _)
  have ha₀_min : ∀ x ∈ A, a₀ ≤ x := by
    have hmin : a₀ = A.min' hA := orderEmbOfFin_zero rfl (by omega)
    exact fun x hx ↦ hmin ▸ min'_le A x hx
  have hexh := subsetSumLe_two_eq_insert_union_of_card_eq hA hpos hcard
  let U := (subsetSumLe 2 A).filter fun x ↦ a₁ < x ∧ x < a₀ + amax
  have hU_eq : U = A.filter fun x ↦ a₁ < x := by
    ext x; simp only [U, mem_filter]
    refine ⟨?_, fun ⟨hxA, ha₁x⟩ ↦ ⟨subsetSumLe_mono_left (by decide : 1 ≤ 2)
      (subsetSumLe_one A ▸ mem_insert_of_mem hxA), ha₁x,
      (le_max' A x hxA).trans_lt (lt_add_of_pos_left amax ha₀_pos)⟩⟩
    rintro ⟨hx2, ha₁x, hxmax⟩
    rw [hexh] at hx2
    rcases mem_insert.mp hx2 with rfl | hxU
    · exact absurd ha₁x (hpos a₁ (orderEmbOfFin_mem A rfl _)).not_gt
    · rcases mem_union.mp hxU with hxA | hxS
      · exact ⟨hxA, ha₁x⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hxS
        exact absurd hxmax (not_lt_of_ge (add_le_add_left (ha₀_min y (mem_of_mem_erase hy)) amax))
  let f₁ : Fin (#A - 2) → G := fun s ↦ a₀ + a ⟨(s : ℕ) + 1, by omega⟩
  let f₂ : Fin (#A - 2) → G := fun s ↦ a ⟨(s : ℕ) + 2, by omega⟩
  have hf₁_mono : StrictMono f₁ := fun s₁ s₂ hs ↦ by
    dsimp only [f₁]
    have hlt := a.strictMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hs 1) :
      (⟨(s₁ : ℕ) + 1, by omega⟩ : Fin #A) < ⟨(s₂ : ℕ) + 1, by omega⟩)
    gcongr
  have hf₂_mono : StrictMono f₂ := fun _ _ hs ↦
    a.strictMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hs 2))
  have hf₂_im : univ.image f₂ = U := by
    ext x; rw [hU_eq, mem_filter, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, -, rfl⟩
      exact ⟨orderEmbOfFin_mem A rfl _, a.strictMono (Fin.mk_lt_mk.mpr (by omega))⟩
    · rintro ⟨hxA, ha₁x⟩
      obtain ⟨j, -, rfl⟩ := mem_image.mp (by rwa [image_orderEmbOfFin_univ] : x ∈ univ.image a)
      have hj : 1 < (j : ℕ) := Fin.lt_def.mp (a.lt_iff_lt.mp ha₁x)
      exact ⟨⟨(j : ℕ) - 2, by omega⟩, mem_univ _, congr_arg a (by ext; dsimp only; omega)⟩
  have hf₁_mem : ∀ s : Fin (#A - 2), f₁ s ∈ U := fun s ↦ by
    let idx : Fin #A := ⟨(s : ℕ) + 1, by omega⟩
    have hpair_mem : a₀ + a idx ∈ subsetSumLe 2 A :=
      add_mem_subsetSumLe_two_of_ne (orderEmbOfFin_mem A rfl _) (orderEmbOfFin_mem A rfl _)
        (a.strictMono (Fin.mk_lt_mk.mpr (by omega))).ne
    have hgt : a₁ < a₀ + a idx :=
      (a.monotone (Fin.le_iff_val_le_val.mpr (by dsimp [idx]; omega))).trans_lt
        (lt_add_of_pos_left _ ha₀_pos)
    have hlt : a₀ + a idx < a₀ + amax := by
      rw [hamax_eq]
      have hidx_lt : a idx < a ⟨#A - 1, by omega⟩ :=
        a.strictMono (Fin.mk_lt_mk.mpr (by have := s.isLt; omega))
      gcongr
    exact mem_filter.mpr ⟨hpair_mem, hgt, hlt⟩
  have hU_card : #U = #A - 2 := by
    rw [← hf₂_im, card_image_of_injective _ hf₂_mono.injective, card_fin]
  have hf₁_eq := orderEmbOfFin_unique hU_card hf₁_mem hf₁_mono
  have hf₂_eq := orderEmbOfFin_unique hU_card
    (fun s ↦ hf₂_im ▸ mem_image_of_mem _ (mem_univ s)) hf₂_mono
  exact congr_fun (hf₂_eq.trans hf₁_eq.symm) t

/-- Inverse theorem for restricted subset sums in linearly ordered abelian groups (`ℕ`-form): if
`A ⊆ G` consists of `4 ≤ #A` strictly positive elements, `α + 2 ≤ #A`, and
`#(subsetSumGe α A) = #A * (#A + 1) / 2 - α * (α + 1) / 2 + 1`, then
`A = (Finset.Icc 1 #A).image (· • A.min' _)` with common difference `A.min' _ > 0`. -/
theorem eq_image_nsmul_Icc_of_card_subsetSumGe_eq {A : _root_.Finset G} {α : ℕ}
    (hk : 4 ≤ #A) (hpos : ∀ a ∈ A, 0 < a) (hα : α + 2 ≤ #A)
    (hcard : #(subsetSumGe α A) = #A * (#A + 1) / 2 - α * (α + 1) / 2 + 1) :
    A = (_root_.Finset.Icc 1 #A).image (· • A.min' (card_pos.mp (by omega))) := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  have htel := card_subsetSumGe_add_triangular_sub_le hpos (by omega : α ≤ #A - 2) (Nat.sub_le #A 2)
  have hdir := card_subsetSumGe_ge_of_pos hpos (Nat.sub_le #A 2)
  have htri_diff : #A * (#A + 1) / 2 = (#A - 2) * (#A - 2 + 1) / 2 + (2 * #A - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, #A = m + 2 := ⟨#A - 2, by omega⟩
    rw [show #A - 2 = m by omega, hm]
    change (m + 1 + 1) * (m + 1 + 1 + 1) / 2 = m * (m + 1) / 2 + (2 * (m + 2) - 1)
    rw [triangular_succ (m + 1), triangular_succ m]; omega
  have htri_mono := triangular_mono (by omega : α ≤ #A - 2)
  have hcard_le2 : #(subsetSumLe 2 A) = 2 * #A := by
    have hcompl := card_subsetSumGe_eq_card_subsetSumLe (A := A) (Nat.sub_le #A 2)
    rwa [show #A - (#A - 2) = 2 by omega, show #(subsetSumGe (#A - 2) A) = 2 * #A by omega,
      eq_comm] at hcompl
  let a := A.orderEmbOfFin rfl
  let a₀ := a ⟨0, by omega⟩
  let a₁ := a ⟨1, by omega⟩
  let amax := A.max' hA
  have hamax_eq : amax = a ⟨#A - 1, by omega⟩ := (orderEmbOfFin_last rfl (by omega)).symm
  have hstep := orderEmbOfFin_succ_succ_eq_add_of_card_subsetSumLe_two_eq
    (by omega) hpos hcard_le2
  let idx_penult : Fin #A := ⟨#A - 2, by omega⟩
  have hpenult_step : amax = a₀ + a idx_penult := by
    rw [hamax_eq]
    simpa [idx_penult, show (#A - 3) + 2 = #A - 1 by omega,
      show (#A - 3) + 1 = #A - 2 by omega] using hstep ⟨#A - 3, by omega⟩
  have hx_mem : a₁ + a idx_penult ∈ subsetSumLe 2 A :=
    add_mem_subsetSumLe_two_of_ne (orderEmbOfFin_mem A rfl _) (orderEmbOfFin_mem A rfl _)
      (a.strictMono (Fin.mk_lt_mk.mpr (by omega))).ne
  have hx_gt : amax < a₁ + a idx_penult := by
    rw [hpenult_step]
    have h01 : a₀ < a₁ := a.strictMono (Fin.mk_lt_mk.mpr (by omega)); gcongr
  have hx_lt : a₁ + a idx_penult < a₁ + amax := by
    rw [hamax_eq]
    have hp : a idx_penult < a ⟨#A - 1, by omega⟩ := a.strictMono (Fin.mk_lt_mk.mpr (by omega))
    gcongr
  rw [subsetSumLe_two_eq_insert_union_of_card_eq hA hpos hcard_le2] at hx_mem
  have hx_in_S : a₁ + a idx_penult ∈ (A.erase amax).image (· + amax) := by
    rcases mem_insert.mp hx_mem with h0 | hxU
    · exact absurd (h0 ▸ hx_gt) (hpos amax (max'_mem A hA)).not_gt
    · exact (mem_union.mp hxU).resolve_left fun hxA ↦ (le_max' A _ hxA).not_gt hx_gt
  obtain ⟨y, hy, hy_eq⟩ := mem_image.mp hx_in_S
  obtain ⟨j, -, rfl⟩ := mem_image.mp
    (by rw [image_orderEmbOfFin_univ]; exact mem_of_mem_erase hy : y ∈ univ.image a)
  have hj0 : j = ⟨0, by omega⟩ := by
    have hj_val : (j : ℕ) < 1 :=
      Fin.lt_def.mp (a.lt_iff_lt.mp (lt_of_add_lt_add_right (hy_eq.trans_lt hx_lt)))
    ext; dsimp only; omega
  have ha₁_eq : a₁ = 2 • a₀ := by
    have hsum_eq : a₀ + a₀ + a idx_penult = a₁ + a idx_penult := by
      rw [add_assoc, ← hpenult_step, ← hy_eq, hj0]
    rw [two_nsmul]; exact (add_right_cancel hsum_eq).symm
  have ha_nsmul : ∀ (m : ℕ) (hm : m < #A), a ⟨m, hm⟩ = (m + 1) • a₀ := by
    intro m; induction m with
    | zero => intro _; exact (one_nsmul a₀).symm
    | succ m ih =>
      intro hm; rcases m with _ | m
      · exact ha₁_eq
      · rw [hstep ⟨m, by omega⟩, ih (by omega), succ_nsmul' a₀ (m + 2)]
  have ha₀_min_eq : a₀ = A.min' (card_pos.mp (by omega)) := orderEmbOfFin_zero rfl (by omega)
  have him_univ : univ.image a = A := image_orderEmbOfFin_univ A rfl
  rw [← ha₀_min_eq]; conv_lhs => rw [← him_univ]
  ext x; simp only [mem_image, mem_univ, true_and, mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(j : ℕ) + 1, ⟨by omega, by have := j.isLt; omega⟩, (ha_nsmul j j.isLt).symm⟩
  · rintro ⟨n, ⟨hn1, hnk⟩, rfl⟩
    exact ⟨⟨n - 1, by omega⟩, by rw [ha_nsmul (n - 1) (by omega), Nat.sub_add_cancel hn1]⟩

/-- Inverse theorem for restricted subset sums in linearly ordered abelian groups (subtraction-free
`ℤ`-form). -/
theorem eq_image_nsmul_Icc_of_natCast_card_subsetSumGe_eq {A : _root_.Finset G} {α : ℕ}
    (hk : 4 ≤ #A) (hpos : ∀ a ∈ A, 0 < a) (hα : α + 2 ≤ #A)
    (hcard : (#(subsetSumGe α A) : ℤ) =
      ((#A : ℤ) * (#A + 1)) / 2 - ((α : ℤ) * (α + 1)) / 2 + 1) :
    A = (_root_.Finset.Icc 1 #A).image (· • A.min' (card_pos.mp (by omega))) :=
  eq_image_nsmul_Icc_of_card_subsetSumGe_eq hk hpos hα <|
    Nat.cast_injective (R := ℤ) (hcard.trans (natCast_triangular_bound (by omega)).symm)

/-! #### Nonnegative `0 ∈ A` inverse corollary -/

/-- Inverse theorem for nonnegative finite subsets containing `0` (unified `ℤ`-form covering all
`0 ≤ α` with `α + 2 ≤ #A` and `5 ≤ #A`): equality in the nonnegative lower bound forces
`A = (Finset.Icc 0 (#A - 1)).image (· • (A.erase 0).min' _)`. -/
theorem eq_image_nsmul_Icc_zero_of_natCast_card_subsetSumGe_eq {A : _root_.Finset G} {α : ℕ}
    (hk : 5 ≤ #A) (hnonneg : ∀ a ∈ A, 0 ≤ a) (hzero : (0 : G) ∈ A) (hα : α + 2 ≤ #A)
    (hcard : (#(subsetSumGe α A) : ℤ) =
      (((#A : ℤ) - 1) * #A) / 2 - (((α : ℤ) - 1) * α) / 2 + 1) :
    A = (_root_.Finset.Icc 0 (#A - 1)).image
      (· • (A.erase 0).min' (card_pos.mp (by have := card_erase_add_one hzero; omega))) := by
  let A' := A.erase 0
  have hA'_card : #A' = #A - 1 := card_erase_of_mem hzero
  have hk' : 4 ≤ #A' := by omega
  have hpos' : ∀ a ∈ A', 0 < a := fun a ha ↦
    lt_of_le_of_ne (hnonneg a (mem_of_mem_erase ha)) (ne_of_mem_erase ha).symm
  let d := (A.erase 0).min' (card_pos.mp (by have := card_erase_add_one hzero; omega))
  have hcast : (#A' : ℤ) = (#A : ℤ) - 1 := by omega
  have hA'_eq : A' = (_root_.Finset.Icc 1 #A').image (· • d) := by
    rcases α.eq_zero_or_pos with rfl | hα_pos
    · refine eq_image_nsmul_Icc_of_natCast_card_subsetSumGe_eq (α := 0) hk' hpos' (by omega) ?_
      rw [← card_subsetSumGe_zero_erase_zero, hcard, hcast]; ring_nf
    · obtain ⟨β, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα_pos.ne'
      refine eq_image_nsmul_Icc_of_natCast_card_subsetSumGe_eq (α := β) hk' hpos' (by omega) ?_
      rw [← card_subsetSumGe_succ_erase_zero hzero, hcard, hcast]; push_cast; ring_nf
  conv_lhs => rw [← insert_erase hzero]
  change insert (0 : G) A' = (_root_.Finset.Icc 0 (#A - 1)).image (· • d)
  rw [hA'_eq, hA'_card, insert_zero_image_nsmul_Icc_one]

/-! #### Small-cardinality extremal classification (`#A ∈ {2, 3}`) -/

/-- For any strictly positive finite subset `A ⊆ G`,
`#(subsetSumGe 0 A) = #(subsetSumGe 1 A) + 1`. -/
theorem card_subsetSumGe_zero_eq_card_subsetSumGe_one_add_one {A : _root_.Finset G}
    (hpos : ∀ a ∈ A, 0 < a) :
    #(subsetSumGe 0 A) = #(subsetSumGe 1 A) + 1 := by
  have h0_notMem : (0 : G) ∉ subsetSumGe 1 A := fun h0 ↦ by
    obtain ⟨B, hBA, hB1, hsum⟩ := mem_subsetSumGe_iff.mp h0
    exact (sum_pos (fun b hb ↦ hpos b (hBA hb)) (card_pos.mp hB1)).ne' hsum
  rw [subsetSumGe_zero_eq_insert_subsetSumGe_one A, card_insert_of_notMem h0_notMem]

/-- Every `2`-element strictly positive subset `A ⊆ G` satisfies `#(subsetSumGe 0 A) = 4`. -/
theorem card_subsetSumGe_zero_of_card_eq_two {A : _root_.Finset G}
    (hcard : #A = 2) (hpos : ∀ a ∈ A, 0 < a) :
    #(subsetSumGe 0 A) = 4 := by
  have hlow := card_subsetSumGe_ge_of_pos hpos (Nat.zero_le #A)
  have hupp : #(subsetSumGe 0 A) ≤ 2 ^ #A :=
    (card_image_le.trans (card_filter_le _ _)).trans_eq (card_powerset A)
  rw [hcard] at hlow hupp; omega

/-- Classification of `3`-element strictly positive extremal sets at threshold `1`: for
`0 < a₁ < a₂ < a₃` in `G`, `#(subsetSumGe 1 {a₁, a₂, a₃}) = 6 ↔ a₃ = a₁ + a₂`. -/
theorem card_subsetSumGe_one_triple_eq_six_iff {a₁ a₂ a₃ : G}
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (ha₂₃ : a₂ < a₃) :
    #(subsetSumGe 1 ({a₁, a₂, a₃} : _root_.Finset G)) = 6 ↔ a₃ = a₁ + a₂ := by
  let A : _root_.Finset G := {a₁, a₂, a₃}
  have ha₁₃ : a₁ < a₃ := ha₁₂.trans ha₂₃
  have hA_card : #A = 3 := by
    rw [card_insert_of_notMem, card_pair ha₂₃.ne]; simp [ha₁₂.ne, ha₁₃.ne]
  have hpos : ∀ a ∈ A, 0 < a := fun a ha ↦ by
    rcases mem_insert.mp ha with rfl | ha'
    · exact ha₁
    · rcases mem_insert.mp ha' with rfl | ha''
      · exact ha₁.trans ha₁₂
      · exact ha₁.trans ((mem_singleton.mp ha'') ▸ ha₁₃)
  refine ⟨fun h6 ↦ ?_, fun ha₃_eq ↦ ?_⟩
  · have hle2 : #(subsetSumLe 2 A) = 2 * #A := by
      have hcompl := card_subsetSumGe_eq_card_subsetSumLe (A := A) (by omega : 1 ≤ #A)
      rw [hA_card] at hcompl ⊢; simpa using hcompl.symm.trans h6
    let f : Fin 3 → G := ![a₁, a₂, a₃]
    have hu : f = A.orderEmbOfFin hA_card :=
      orderEmbOfFin_unique hA_card (fun i ↦ by fin_cases i <;> simp [A, f])
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f])
    have hf_at : ∀ (n : ℕ) (hn : n < 3), A.orderEmbOfFin rfl ⟨n, by omega⟩ = f ⟨n, hn⟩ :=
      fun n hn ↦ ((orderEmbOfFin_eq_orderEmbOfFin_iff (s := A) (i := ⟨n, by omega⟩)
        (j := ⟨n, hn⟩) (h := rfl) (h' := hA_card)).mpr rfl).trans (congr_fun hu ⟨n, hn⟩).symm
    have hstep := orderEmbOfFin_succ_succ_eq_add_of_card_subsetSumLe_two_eq
      (by omega : 3 ≤ #A) hpos hle2 ⟨0, by omega⟩
    rw [hf_at 2 (by omega), hf_at 0 (by omega), hf_at 1 (by omega)] at hstep
    simpa [f] using hstep
  · have hlow : 6 ≤ #(subsetSumGe 1 A) := by
      have h := card_subsetSumGe_ge_of_pos hpos (by omega : 1 ≤ #A)
      rw [hA_card] at h; omega
    let T : _root_.Finset G := {0, a₁, a₂, a₃, a₁ + a₃, a₂ + a₃}
    have hsub : subsetSumLe 2 A ⊆ T := fun x hx ↦ by
      obtain ⟨B, hBA, hB2, rfl⟩ := mem_subsetSumLe_iff.mp hx
      rcases (by omega : #B = 0 ∨ #B = 1 ∨ #B = 2) with h0 | h1 | h2
      · rw [card_eq_zero.mp h0, sum_empty]; simp [T]
      · obtain ⟨b, rfl⟩ := card_eq_one.mp h1
        have hbA := hBA (mem_singleton_self b)
        simp only [A, T, sum_singleton, mem_insert, mem_singleton] at hbA ⊢; tauto
      · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp h2
        have huA := hBA (mem_insert_self u {v})
        have hvA := hBA (mem_insert_of_mem (mem_singleton_self v))
        rw [sum_pair huv]; simp only [A, mem_insert, mem_singleton] at huA hvA
        rcases huA with rfl | rfl | rfl <;> rcases hvA with rfl | rfl | rfl <;>
          first | exact absurd rfl huv | simp [T, ha₃_eq, add_comm]
    have hT_le : #T ≤ 6 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      simpa using card_insert_le (a₁ + a₃) ({a₂ + a₃} : _root_.Finset G)
    have hupp : #(subsetSumGe 1 A) ≤ 6 := by
      rw [card_subsetSumGe_eq_card_subsetSumLe (by omega : 1 ≤ #A), show #A - 1 = 2 by omega]
      exact (card_le_card hsub).trans hT_le
    exact le_antisymm hupp hlow

/-- Classification of `3`-element strictly positive extremal sets at threshold `0`: for
`0 < a₁ < a₂ < a₃` in `G`, `#(subsetSumGe 0 {a₁, a₂, a₃}) = 7 ↔ a₃ = a₁ + a₂`. -/
theorem card_subsetSumGe_zero_triple_eq_seven_iff {a₁ a₂ a₃ : G}
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (ha₂₃ : a₂ < a₃) :
    #(subsetSumGe 0 ({a₁, a₂, a₃} : _root_.Finset G)) = 7 ↔ a₃ = a₁ + a₂ := by
  have hpos : ∀ a ∈ ({a₁, a₂, a₃} : _root_.Finset G), 0 < a := fun a ha ↦ by
    rcases mem_insert.mp ha with rfl | ha'
    · exact ha₁
    · rcases mem_insert.mp ha' with rfl | ha''
      · exact ha₁.trans ha₁₂
      · exact ha₁.trans (ha₁₂.trans ((mem_singleton.mp ha'') ▸ ha₂₃))
  rw [card_subsetSumGe_zero_eq_card_subsetSumGe_one_add_one hpos,
    Nat.add_right_cancel_iff, card_subsetSumGe_one_triple_eq_six_iff ha₁ ha₁₂ ha₂₃]

end LinearOrderedAddCommGroup

end Finset

end Papers.arxiv_1909_00194

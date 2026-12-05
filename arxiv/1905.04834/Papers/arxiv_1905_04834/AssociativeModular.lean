module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ganesa Moorthy, SG. Karpagavalli,
   "Reduction of Quasi-Lattices to Lattices", arXiv:1905.04834 (v1, 2019-05-12),
   https://arxiv.org/abs/1905.04834v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.ModularLattice
public import Papers.arxiv_1905_04834.Defs

import Mathlib.Data.Fintype.Card

/-!
# Associative and Modular Quasi-Lattices, Quasi-Ideals, Quasi-Filters, and Convexity

This module formalizes Sections 2 and 3 of C. Ganesa Moorthy and SG. Karpagavalli,
*"Reduction of Quasi-Lattices to Lattices"* (`arXiv:1905.04834v1`), under standard Lean axioms.

We prove that a quasi-lattice `(P, ≤)` reduces unconditionally to a lattice whenever its setwise
quasi-join and quasi-meet operations are associative (`isAssocQuasiLattice_iff_isLatticeOrder`) or
satisfy the modular law (`IsModularQuasiLattice.isLatticeOrder`), without any finiteness or chain
assumptions on `P`. We also develop quasi-ideals (`IsQuasiIdeal`, `QuasiIdeal`), quasi-filters
(`IsQuasiFilter`, `QuasiFilter`), sub-quasi-lattices (`IsSubQuasiLattice`), convex subsets
(`IsConvexSubset`), generated ideals `(A]` and filters `[A)`, and the complete lattice structures
on `QuasiIdeal P` under inclusion and on `QuasiFilter P` under inclusion and inverse inclusion.

## Main declarations

* `Papers.arxiv_1905_04834.IsAssocQuasiLattice`,
  `Papers.arxiv_1905_04834.isAssocQuasiLattice_iff_elementwise`,
  `Papers.arxiv_1905_04834.qJoin_assoc`, `Papers.arxiv_1905_04834.qMeet_assoc`:
  associative quasi-lattices, elementwise reformulation, and general setwise associativity.
* `Papers.arxiv_1905_04834.quasiLattice_identities`,
  `Papers.arxiv_1905_04834.assocQuasiLattice_identities`,
  `Papers.arxiv_1905_04834.IsLatticeOrder.exists_singleton_qJoin_qMeet`,
  `Papers.arxiv_1905_04834.isLatticeOrder_iff_singleton_of_wellFounded`,
  `Papers.arxiv_1905_04834.isLatticeOrder_iff_singleton_of_finite`:
  packaged identities `(A1)`–`(A8)` and singleton characterization of lattices.
* `Papers.arxiv_1905_04834.isAssocQuasiLattice_iff_isLatticeOrder`,
  `Papers.arxiv_1905_04834.IsAssocQuasiLattice.toLattice`,
  `Papers.arxiv_1905_04834.instIsAssocQuasiLatticeOfLattice`,
  `Papers.arxiv_1905_04834.isAssocQuasiLattice_iff_exists_lattice`:
  unconditional equivalence between associative quasi-lattices and lattices.
* `Papers.arxiv_1905_04834.IsModularQuasiLattice`,
  `Papers.arxiv_1905_04834.IsModularQuasiLattice.isLatticeOrder`,
  `Papers.arxiv_1905_04834.IsModularQuasiLattice.toLattice`,
  `Papers.arxiv_1905_04834.IsModularQuasiLattice.toIsModularLattice`,
  `Papers.arxiv_1905_04834.instIsModularQuasiLatticeOfModularLattice`,
  `Papers.arxiv_1905_04834.isModularQuasiLattice_iff_exists_modularLattice`:
  modular quasi-lattices and unconditional equivalence with modular lattices.
* `Papers.arxiv_1905_04834.IsQuasiIdeal`, `Papers.arxiv_1905_04834.IsQuasiFilter`,
  `Papers.arxiv_1905_04834.QuasiIdeal`, `Papers.arxiv_1905_04834.QuasiFilter`,
  `Papers.arxiv_1905_04834.IsSubQuasiLattice`, `Papers.arxiv_1905_04834.IsConvexSubset`:
  ideals, filters, arbitrary intersections, sub-quasi-lattices, convexity, generated ideals `(A]`
  and filters `[A)`, Galois insertions, complete lattices under inclusion and inverse inclusion,
  and nontrivial witnesses on `Fig1Poset`.

## Source correspondence

* Section 2, Definition 2.1 & line 115 (`main.tex`, lines 109–115): `IsAssocQuasiLattice`,
  `isAssocQuasiLattice_iff_elementwise`, `qJoin_assoc`, `qMeet_assoc`,
  `instIsAssocQuasiLatticeOrderDual`, `not_isAssocQuasiLattice_fig1Poset`.
* Section 2, Proposition 2.2 & lines 122–127 (`main.tex`, lines 116–127):
  `quasiLattice_identities`, `assocQuasiLattice_identities`,
  `IsLatticeOrder.exists_singleton_qJoin_qMeet`, `isLatticeOrder_iff_singleton_of_wellFounded`,
  `isLatticeOrder_iff_singleton_of_finite`.
* Section 2, Theorem 2.3 (`main.tex`, lines 128–133): `isAssocQuasiLattice_iff_isLatticeOrder`,
  `IsAssocQuasiLattice.toLattice`, `instIsAssocQuasiLatticeOfLattice`,
  `isAssocQuasiLattice_iff_exists_lattice`.
* Section 3, Definition 3.1 & Theorem 3.2 (`main.tex`, lines 135–147): `IsModularQuasiLattice`,
  `instIsModularQuasiLatticeOrderDual`, `not_isModularQuasiLattice_fig1Poset`,
  `IsModularQuasiLattice.isLatticeOrder`, `IsModularQuasiLattice.toLattice`,
  `IsModularQuasiLattice.toIsModularLattice`, `instIsModularQuasiLatticeOfModularLattice`,
  `isModularQuasiLattice_iff_exists_modularLattice`.
* Section 3, Definitions 3.3–3.4, Notation 3.5 & Proposition 3.6 (`main.tex`, lines 149–166):
  `IsQuasiIdeal`, `IsQuasiFilter`, `QuasiIdeal`, `QuasiFilter`, `IsQuasiIdeal.sInter`,
  `IsQuasiIdeal.iInter`, `IsQuasiFilter.sInter`, `IsQuasiFilter.iInter`, `IsSubQuasiLattice`,
  `IsSubQuasiLattice.isQuasiLattice`, `IsQuasiFilter.isSubQuasiLattice_inter_isQuasiIdeal`,
  `IsConvexSubset`, `isConvexSubset_iff_ordConnected`,
  `IsQuasiFilter.isConvexSubset_inter_isQuasiIdeal`, `QuasiIdeal.span`, `QuasiFilter.span`,
  `QuasiIdeal.isLeast_span`, `QuasiFilter.isLeast_span`, `QuasiIdeal.gi`, `QuasiFilter.gi`,
  `instCompleteLatticeQuasiIdeal`, `QuasiIdeal.coe_sInf`, `QuasiIdeal.sSup_eq_span_sUnion`,
  `instCompleteLatticeQuasiFilter`, `instCompleteLatticeOrderDualQuasiFilter`,
  `QuasiFilter.dual_le_iff`, `QuasiFilter.coe_ofDual_sSup`,
  `QuasiFilter.ofDual_sInf_eq_span_sUnion`, `fig1_quasiIdeal_span_x`, `fig1_quasiFilter_span_yz`.
-/

@[expose] public section

namespace Papers.arxiv_1905_04834

/-! ### Associative quasi-lattices and elementwise characterization -/

/-- A quasi-lattice `(P, ≤)` is associative if setwise quasi-join and setwise quasi-meet are
associative on singleton subsets `{a}`, `{b}`, `{c}` for all `a, b, c : P`. -/
class IsAssocQuasiLattice (P : Type*) [PartialOrder P] [IsQuasiLattice P] : Prop where
  /-- Associativity of setwise quasi-join on singletons:
  `{a} ∨ ({b} ∨ {c}) = ({a} ∨ {b}) ∨ {c}`. -/
  qJoin_assoc_singleton : ∀ a b c : P, qJoin {a} (qJoin {b} {c}) = qJoin (qJoin {a} {b}) {c}
  /-- Associativity of setwise quasi-meet on singletons:
  `{a} ∧ ({b} ∧ {c}) = ({a} ∧ {b}) ∧ {c}`. -/
  qMeet_assoc_singleton : ∀ a b c : P, qMeet {a} (qMeet {b} {c}) = qMeet (qMeet {a} {b}) {c}

section AssocElementwise

variable {P : Type*} [PartialOrder P]

/-- Elementwise characterization of singleton quasi-join associativity `{a} ∨ ({b} ∨ {c}) =
({a} ∨ {b}) ∨ {c}` in terms of minimal upper bounds of pairs. -/
theorem qJoin_assoc_singleton_iff_elementwise (a b c : P) :
    qJoin {a} (qJoin {b} {c}) = qJoin (qJoin {a} {b}) {c} ↔
      (∀ a₁ a₂ : P, IsMinUpperBound {b, c} a₁ → IsMinUpperBound {a, a₁} a₂ →
        ∃ a₃, IsMinUpperBound {a, b} a₃ ∧ IsMinUpperBound {a₃, c} a₂) ∧
      (∀ b₁ b₂ : P, IsMinUpperBound {a, b} b₁ → IsMinUpperBound {b₁, c} b₂ →
        ∃ b₃, IsMinUpperBound {b, c} b₃ ∧ IsMinUpperBound {a, b₃} b₂) := by
  rw [Set.Subset.antisymm_iff]
  refine ⟨fun ⟨hlr, hrl⟩ ↦ ⟨fun a₁ a₂ ha₁ ha₂ ↦ ?_, fun b₁ b₂ hb₁ hb₂ ↦ ?_⟩,
    fun ⟨hlr, hrl⟩ ↦ ⟨fun a₂ hmem ↦ ?_, fun b₂ hmem ↦ ?_⟩⟩
  · obtain ⟨a₃, ha₃, ha₂'⟩ := mem_qJoin_singleton_right.mp
      (hlr (mem_qJoin_singleton_left.mpr ⟨a₁, mem_qJoin_singleton.mpr ha₁, ha₂⟩))
    exact ⟨a₃, mem_qJoin_singleton.mp ha₃, ha₂'⟩
  · obtain ⟨b₃, hb₃, hb₂'⟩ := mem_qJoin_singleton_left.mp
      (hrl (mem_qJoin_singleton_right.mpr ⟨b₁, mem_qJoin_singleton.mpr hb₁, hb₂⟩))
    exact ⟨b₃, mem_qJoin_singleton.mp hb₃, hb₂'⟩
  · obtain ⟨a₁, ha₁, ha₂⟩ := mem_qJoin_singleton_left.mp hmem
    obtain ⟨a₃, ha₃, ha₂'⟩ := hlr a₁ a₂ (mem_qJoin_singleton.mp ha₁) ha₂
    exact mem_qJoin_singleton_right.mpr ⟨a₃, mem_qJoin_singleton.mpr ha₃, ha₂'⟩
  · obtain ⟨b₁, hb₁, hb₂⟩ := mem_qJoin_singleton_right.mp hmem
    obtain ⟨b₃, hb₃, hb₂'⟩ := hrl b₁ b₂ (mem_qJoin_singleton.mp hb₁) hb₂
    exact mem_qJoin_singleton_left.mpr ⟨b₃, mem_qJoin_singleton.mpr hb₃, hb₂'⟩

/-- Elementwise characterization of singleton quasi-meet associativity `{a} ∧ ({b} ∧ {c}) =
({a} ∧ {b}) ∧ {c}` in terms of maximal lower bounds of pairs. -/
theorem qMeet_assoc_singleton_iff_elementwise (a b c : P) :
    qMeet {a} (qMeet {b} {c}) = qMeet (qMeet {a} {b}) {c} ↔
      (∀ a₁ a₂ : P, IsMaxLowerBound {b, c} a₁ → IsMaxLowerBound {a, a₁} a₂ →
        ∃ a₃, IsMaxLowerBound {a, b} a₃ ∧ IsMaxLowerBound {a₃, c} a₂) ∧
      (∀ b₁ b₂ : P, IsMaxLowerBound {a, b} b₁ → IsMaxLowerBound {b₁, c} b₂ →
        ∃ b₃, IsMaxLowerBound {b, c} b₃ ∧ IsMaxLowerBound {a, b₃} b₂) := by
  rw [Set.Subset.antisymm_iff]
  refine ⟨fun ⟨hlr, hrl⟩ ↦ ⟨fun a₁ a₂ ha₁ ha₂ ↦ ?_, fun b₁ b₂ hb₁ hb₂ ↦ ?_⟩,
    fun ⟨hlr, hrl⟩ ↦ ⟨fun a₂ hmem ↦ ?_, fun b₂ hmem ↦ ?_⟩⟩
  · obtain ⟨a₃, ha₃, ha₂'⟩ := mem_qMeet_singleton_right.mp
      (hlr (mem_qMeet_singleton_left.mpr ⟨a₁, mem_qMeet_singleton.mpr ha₁, ha₂⟩))
    exact ⟨a₃, mem_qMeet_singleton.mp ha₃, ha₂'⟩
  · obtain ⟨b₃, hb₃, hb₂'⟩ := mem_qMeet_singleton_left.mp
      (hrl (mem_qMeet_singleton_right.mpr ⟨b₁, mem_qMeet_singleton.mpr hb₁, hb₂⟩))
    exact ⟨b₃, mem_qMeet_singleton.mp hb₃, hb₂'⟩
  · obtain ⟨a₁, ha₁, ha₂⟩ := mem_qMeet_singleton_left.mp hmem
    obtain ⟨a₃, ha₃, ha₂'⟩ := hlr a₁ a₂ (mem_qMeet_singleton.mp ha₁) ha₂
    exact mem_qMeet_singleton_right.mpr ⟨a₃, mem_qMeet_singleton.mpr ha₃, ha₂'⟩
  · obtain ⟨b₁, hb₁, hb₂⟩ := mem_qMeet_singleton_right.mp hmem
    obtain ⟨b₃, hb₃, hb₂'⟩ := hrl b₁ b₂ (mem_qMeet_singleton.mp hb₁) hb₂
    exact mem_qMeet_singleton_left.mpr ⟨b₃, mem_qMeet_singleton.mpr hb₃, hb₂'⟩

/-- Equivalence between `IsAssocQuasiLattice P` and the explicit elementwise minimal-upper-bound
and maximal-lower-bound associativity conditions. -/
theorem isAssocQuasiLattice_iff_elementwise [IsQuasiLattice P] :
    IsAssocQuasiLattice P ↔
      ((∀ a b c a₁ a₂ : P, IsMinUpperBound {b, c} a₁ → IsMinUpperBound {a, a₁} a₂ →
          ∃ a₃, IsMinUpperBound {a, b} a₃ ∧ IsMinUpperBound {a₃, c} a₂) ∧
        (∀ a b c b₁ b₂ : P, IsMinUpperBound {a, b} b₁ → IsMinUpperBound {b₁, c} b₂ →
          ∃ b₃, IsMinUpperBound {b, c} b₃ ∧ IsMinUpperBound {a, b₃} b₂)) ∧
      ((∀ a b c a₁ a₂ : P, IsMaxLowerBound {b, c} a₁ → IsMaxLowerBound {a, a₁} a₂ →
          ∃ a₃, IsMaxLowerBound {a, b} a₃ ∧ IsMaxLowerBound {a₃, c} a₂) ∧
        (∀ a b c b₁ b₂ : P, IsMaxLowerBound {a, b} b₁ → IsMaxLowerBound {b₁, c} b₂ →
          ∃ b₃, IsMaxLowerBound {b, c} b₃ ∧ IsMaxLowerBound {a, b₃} b₂)) := by
  refine ⟨fun h ↦ ⟨⟨fun a b c ↦ ((qJoin_assoc_singleton_iff_elementwise a b c).mp
      (h.qJoin_assoc_singleton a b c)).1,
    fun a b c ↦ ((qJoin_assoc_singleton_iff_elementwise a b c).mp
      (h.qJoin_assoc_singleton a b c)).2⟩,
    ⟨fun a b c ↦ ((qMeet_assoc_singleton_iff_elementwise a b c).mp
      (h.qMeet_assoc_singleton a b c)).1,
    fun a b c ↦ ((qMeet_assoc_singleton_iff_elementwise a b c).mp
      (h.qMeet_assoc_singleton a b c)).2⟩⟩,
    fun ⟨⟨hj₁, hj₂⟩, ⟨hm₁, hm₂⟩⟩ ↦
      { qJoin_assoc_singleton := fun a b c ↦
          (qJoin_assoc_singleton_iff_elementwise a b c).mpr ⟨hj₁ a b c, hj₂ a b c⟩
        qMeet_assoc_singleton := fun a b c ↦
          (qMeet_assoc_singleton_iff_elementwise a b c).mpr ⟨hm₁ a b c, hm₂ a b c⟩ }⟩

end AssocElementwise

section AssocProperties

variable {P : Type*} [PartialOrder P] [IsQuasiLattice P]

private lemma preimage_toDual_singleton {Q : Type*} (x : Qᵒᵈ) :
    OrderDual.toDual ⁻¹' ({x} : Set Qᵒᵈ) = {OrderDual.ofDual x} := by ext; rfl

private lemma eq_of_preimage_toDual_eq {Q : Type*} {S T : Set Qᵒᵈ}
    (h : OrderDual.toDual ⁻¹' S = OrderDual.toDual ⁻¹' T) : S = T := by
  ext x; exact Set.ext_iff.mp h (OrderDual.ofDual x)

/-- The order dual of an associative quasi-lattice is an associative quasi-lattice. -/
instance instIsAssocQuasiLatticeOrderDual [IsAssocQuasiLattice P] :
    IsAssocQuasiLattice Pᵒᵈ where
  qJoin_assoc_singleton a b c := by
    apply eq_of_preimage_toDual_eq
    rw [preimage_toDual_qJoin, preimage_toDual_qJoin, preimage_toDual_qJoin, preimage_toDual_qJoin,
      preimage_toDual_singleton, preimage_toDual_singleton, preimage_toDual_singleton]
    exact IsAssocQuasiLattice.qMeet_assoc_singleton _ _ _
  qMeet_assoc_singleton a b c := by
    apply eq_of_preimage_toDual_eq
    rw [preimage_toDual_qMeet, preimage_toDual_qMeet, preimage_toDual_qMeet, preimage_toDual_qMeet,
      preimage_toDual_singleton, preimage_toDual_singleton, preimage_toDual_singleton]
    exact IsAssocQuasiLattice.qJoin_assoc_singleton _ _ _

private lemma qJoin_assoc_sub [IsAssocQuasiLattice P] (A B C : Set P) :
    qJoin A (qJoin B C) ⊆ qJoin (qJoin A B) C := by
  intro u hu
  obtain ⟨a, ha, x, hx, hux⟩ := mem_qJoin.mp hu
  obtain ⟨b, hb, c, hc, hbc⟩ := mem_qJoin.mp hx
  have hu' : u ∈ qJoin (qJoin {a} {b}) {c} := by
    rw [← IsAssocQuasiLattice.qJoin_assoc_singleton a b c]
    exact mem_qJoin_singleton_left.mpr ⟨x, mem_qJoin_singleton.mpr hbc, hux⟩
  obtain ⟨y, hy, huy⟩ := mem_qJoin_singleton_right.mp hu'
  exact mem_qJoin.mpr ⟨y, mem_qJoin.mpr ⟨a, ha, b, hb, mem_qJoin_singleton.mp hy⟩, c, hc, huy⟩

/-- In an associative quasi-lattice, setwise quasi-join is associative on arbitrary subsets. -/
theorem qJoin_assoc [IsAssocQuasiLattice P] (A B C : Set P) :
    qJoin A (qJoin B C) = qJoin (qJoin A B) C := by
  refine Set.Subset.antisymm (qJoin_assoc_sub A B C) ?_
  rw [qJoin_comm (qJoin A B) C, qJoin_comm A B, qJoin_comm A (qJoin B C), qJoin_comm B C]
  exact qJoin_assoc_sub C B A

/-- In an associative quasi-lattice, setwise quasi-meet is associative on arbitrary subsets. -/
theorem qMeet_assoc [IsAssocQuasiLattice P] (A B C : Set P) :
    qMeet A (qMeet B C) = qMeet (qMeet A B) C := by
  have h := qJoin_assoc (P := Pᵒᵈ)
    (OrderDual.ofDual ⁻¹' A) (OrderDual.ofDual ⁻¹' B) (OrderDual.ofDual ⁻¹' C)
  have hpre : ∀ S : Set P, OrderDual.toDual ⁻¹' (OrderDual.ofDual ⁻¹' S) = S := fun _ ↦ rfl
  have hlhs : OrderDual.toDual ⁻¹'
      qJoin (OrderDual.ofDual ⁻¹' A) (qJoin (OrderDual.ofDual ⁻¹' B) (OrderDual.ofDual ⁻¹' C)) =
      qMeet A (qMeet B C) := by rw [preimage_toDual_qJoin, preimage_toDual_qJoin, hpre, hpre, hpre]
  have hrhs : OrderDual.toDual ⁻¹'
      qJoin (qJoin (OrderDual.ofDual ⁻¹' A) (OrderDual.ofDual ⁻¹' B)) (OrderDual.ofDual ⁻¹' C) =
      qMeet (qMeet A B) C := by rw [preimage_toDual_qJoin, preimage_toDual_qJoin, hpre, hpre, hpre]
  rw [← hlhs, ← hrhs, h]

/-- Packaged idempotence, commutativity, and absorption identities `(A1)`–`(A6)` valid in every
quasi-lattice. -/
theorem quasiLattice_identities :
    (∀ a : P, qJoin {a} {a} = {a}) ∧ (∀ a : P, qMeet {a} {a} = {a}) ∧
    (∀ a b : P, qJoin {a} {b} = qJoin {b} {a}) ∧ (∀ a b : P, qMeet {a} {b} = qMeet {b} {a}) ∧
    (∀ a b : P, qJoin {a} (qMeet {a} {b}) = {a} ∧ qJoin (qMeet {a} {b}) {a} = {a}) ∧
    (∀ a b : P, qMeet {a} (qJoin {a} {b}) = {a} ∧ qMeet (qJoin {a} {b}) {a} = {a}) :=
  ⟨qJoin_singleton_self, qMeet_singleton_self, fun a b ↦ qJoin_comm {a} {b},
    fun a b ↦ qMeet_comm {a} {b},
    fun a b ↦ ⟨qJoin_qMeet_self a b, qMeet_qJoin_self_right a b⟩,
    fun a b ↦ ⟨qMeet_qJoin_self a b, qJoin_qMeet_self_right a b⟩⟩

/-- Packaged algebraic identities `(A1)`–`(A8)` valid in every associative quasi-lattice. -/
theorem assocQuasiLattice_identities [IsAssocQuasiLattice P] :
    (∀ a : P, qJoin {a} {a} = {a}) ∧ (∀ a : P, qMeet {a} {a} = {a}) ∧
    (∀ a b : P, qJoin {a} {b} = qJoin {b} {a}) ∧ (∀ a b : P, qMeet {a} {b} = qMeet {b} {a}) ∧
    (∀ a b : P, qJoin {a} (qMeet {a} {b}) = {a} ∧ qJoin (qMeet {a} {b}) {a} = {a}) ∧
    (∀ a b : P, qMeet {a} (qJoin {a} {b}) = {a} ∧ qMeet (qJoin {a} {b}) {a} = {a}) ∧
    (∀ a b c : P, qJoin {a} (qJoin {b} {c}) = qJoin (qJoin {a} {b}) {c}) ∧
    (∀ a b c : P, qMeet {a} (qMeet {b} {c}) = qMeet (qMeet {a} {b}) {c}) :=
  ⟨qJoin_singleton_self, qMeet_singleton_self, fun a b ↦ qJoin_comm {a} {b},
    fun a b ↦ qMeet_comm {a} {b},
    fun a b ↦ ⟨qJoin_qMeet_self a b, qMeet_qJoin_self_right a b⟩,
    fun a b ↦ ⟨qMeet_qJoin_self a b, qJoin_qMeet_self_right a b⟩,
    IsAssocQuasiLattice.qJoin_assoc_singleton, IsAssocQuasiLattice.qMeet_assoc_singleton⟩

end AssocProperties

/-- The eight-element quasi-lattice `Fig1Poset` is not associative. -/
theorem not_isAssocQuasiLattice_fig1Poset : ¬ IsAssocQuasiLattice Fig1Poset := fun h ↦
  fig1_qJoin_not_assoc (h.qJoin_assoc_singleton .x .y .z).symm

/-! ### Singleton characterization of lattices -/

section SingletonCharacterization

variable {P : Type*} [PartialOrder P]

/-- In any partial order satisfying `IsLatticeOrder`, every pairwise quasi-join `{a} ∨ {b}` and
pairwise quasi-meet `{a} ∧ {b}` is a singleton subset. -/
theorem IsLatticeOrder.exists_singleton_qJoin_qMeet (h : IsLatticeOrder P) (a b : P) :
    (∃ u, qJoin {a} {b} = {u}) ∧ (∃ l, qMeet {a} {b} = {l}) := by
  obtain ⟨hsup, hinf⟩ := isLatticeOrder_iff.mp h
  obtain ⟨u, hu⟩ := hsup a b; obtain ⟨l, hl⟩ := hinf a b
  refine ⟨⟨u, ?_⟩, ⟨l, ?_⟩⟩
  · ext x; rw [mem_qJoin_singleton, Set.mem_singleton_iff, isMinUpperBound_iff_eq_of_isLUB hu]
  · ext x; rw [mem_qMeet_singleton, Set.mem_singleton_iff, isMaxLowerBound_iff_eq_of_isGLB hl]

/-- In a partially ordered set whose strict order `<` and dual strict order `>` are both
well-founded, `IsLatticeOrder P` holds if and only if `{a} ∨ {b}` and `{a} ∧ {b}` are singletons
for all `a, b : P`. -/
theorem isLatticeOrder_iff_singleton_of_wellFounded [WellFoundedLT P] [WellFoundedGT P] :
    IsLatticeOrder P ↔ ∀ a b : P, (∃ u, qJoin {a} {b} = {u}) ∧ (∃ l, qMeet {a} {b} = {l}) := by
  refine ⟨fun h a b ↦ h.exists_singleton_qJoin_qMeet a b, fun h ↦ isLatticeOrder_iff.mpr ⟨?_, ?_⟩⟩
  · intro a b
    obtain ⟨u, hu⟩ := (h a b).1
    have hu_min : IsMinUpperBound {a, b} u := mem_qJoin_singleton.mp (hu ▸ Set.mem_singleton u)
    refine ⟨u, (isMinUpperBound_iff.mp hu_min).1, fun c hc ↦ ?_⟩
    obtain ⟨d, hd⟩ := exists_minimal_of_wellFoundedLT
      (fun x : P ↦ x ∈ upperBounds {a, b} ∧ x ≤ c) ⟨c, hc, le_rfl⟩
    have hd_mem : d ∈ qJoin {a} {b} := mem_qJoin_singleton.mpr
      (isMinUpperBound_iff.mpr ⟨hd.prop.1, fun e he hed ↦ hd.2 ⟨he, hed.trans hd.prop.2⟩ hed⟩)
    rw [hu, Set.mem_singleton_iff] at hd_mem; exact hd_mem ▸ hd.prop.2
  · intro a b
    obtain ⟨l, hl⟩ := (h a b).2
    have hl_max : IsMaxLowerBound {a, b} l := mem_qMeet_singleton.mp (hl ▸ Set.mem_singleton l)
    refine ⟨l, (isMaxLowerBound_iff.mp hl_max).1, fun c hc ↦ ?_⟩
    obtain ⟨d, hd⟩ := exists_maximal_of_wellFoundedGT
      (fun x : P ↦ x ∈ lowerBounds {a, b} ∧ c ≤ x) ⟨c, hc, le_rfl⟩
    have hd_mem : d ∈ qMeet {a} {b} := mem_qMeet_singleton.mpr
      (isMaxLowerBound_iff.mpr ⟨hd.prop.1, fun e he hde ↦ hd.2 ⟨he, hd.prop.2.trans hde⟩ hde⟩)
    rw [hl, Set.mem_singleton_iff] at hd_mem; exact hd_mem ▸ hd.prop.2

/-- In any finite partially ordered set, `IsLatticeOrder P` holds if and only if `{a} ∨ {b}` and
`{a} ∧ {b}` are singletons for all `a, b : P`. -/
theorem isLatticeOrder_iff_singleton_of_finite [Finite P] :
    IsLatticeOrder P ↔ ∀ a b : P, (∃ u, qJoin {a} {b} = {u}) ∧ (∃ l, qMeet {a} {b} = {l}) :=
  isLatticeOrder_iff_singleton_of_wellFounded

end SingletonCharacterization

/-! ### Unconditional equivalence between associative quasi-lattices and lattices -/

section AssocEquivLattice

/-- Every `Lattice` is an associative quasi-lattice. -/
instance instIsAssocQuasiLatticeOfLattice {L : Type*} [Lattice L] : IsAssocQuasiLattice L where
  qJoin_assoc_singleton a b c := by
    rw [qJoin_singleton_eq_sup, qJoin_singleton_eq_sup, qJoin_singleton_eq_sup,
      qJoin_singleton_eq_sup, sup_assoc]
  qMeet_assoc_singleton a b c := by
    rw [qMeet_singleton_eq_inf, qMeet_singleton_eq_inf, qMeet_singleton_eq_inf,
      qMeet_singleton_eq_inf, inf_assoc]

section GeneralPoset

variable {P : Type*}

/-- A quasi-lattice `(P, ≤)` is associative if and only if it is a lattice (unconditionally, with
no finiteness or chain conditions on `P`). -/
theorem isAssocQuasiLattice_iff_isLatticeOrder [PartialOrder P] [IsQuasiLattice P] :
    IsAssocQuasiLattice P ↔ IsLatticeOrder P := by
  constructor
  · intro _
    refine isLatticeOrder_iff.mpr ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · obtain ⟨u, hu⟩ := qJoin_singleton_nonempty x y
      refine ⟨u, (isMinUpperBound_iff.mp (mem_qJoin_singleton.mp hu)).1, fun c hc ↦ ?_⟩
      have heq : qJoin (qJoin {x} {y}) {c} = {c} := by
        rw [← IsAssocQuasiLattice.qJoin_assoc_singleton x y c,
          qJoin_singleton_of_le (hc (Set.mem_insert_of_mem x rfl)),
          qJoin_singleton_of_le (hc (Set.mem_insert x {y}))]
      have hsub : qJoin {u} {c} ⊆ {c} :=
        (qJoin_mono (Set.singleton_subset_iff.mpr hu) Set.Subset.rfl).trans heq.subset
      obtain ⟨w, hw⟩ := qJoin_singleton_nonempty u c
      exact (mem_qJoin_singleton.mp ((Set.mem_singleton_iff.mp (hsub hw)) ▸ hw)).left
    · obtain ⟨l, hl⟩ := qMeet_singleton_nonempty x y
      refine ⟨l, (isMaxLowerBound_iff.mp (mem_qMeet_singleton.mp hl)).1, fun c hc ↦ ?_⟩
      have heq : qMeet (qMeet {x} {y}) {c} = {c} := by
        rw [← IsAssocQuasiLattice.qMeet_assoc_singleton x y c,
          qMeet_singleton_of_ge (hc (Set.mem_insert_of_mem x rfl)),
          qMeet_singleton_of_ge (hc (Set.mem_insert x {y}))]
      have hsub : qMeet {l} {c} ⊆ {c} :=
        (qMeet_mono (Set.singleton_subset_iff.mpr hl) Set.Subset.rfl).trans heq.subset
      obtain ⟨w, hw⟩ := qMeet_singleton_nonempty l c
      exact (mem_qMeet_singleton.mp ((Set.mem_singleton_iff.mp (hsub hw)) ▸ hw)).left
  · intro h
    let _ : Lattice P := h.toLattice
    exact instIsAssocQuasiLatticeOfLattice

/-- In an associative quasi-lattice, every pairwise quasi-join `{x} ∨ {y}` has at most one
element. -/
theorem IsAssocQuasiLattice.qJoin_subsingleton [PartialOrder P] [IsQuasiLattice P]
    [h : IsAssocQuasiLattice P] (x y : P) : (qJoin {x} {y}).Subsingleton := by
  obtain ⟨u, hu⟩ := ((isAssocQuasiLattice_iff_isLatticeOrder.mp h).exists_singleton_qJoin_qMeet
    x y).1
  rw [hu]; exact Set.subsingleton_singleton

/-- In an associative quasi-lattice, every pairwise quasi-meet `{x} ∧ {y}` has at most one
element. -/
theorem IsAssocQuasiLattice.qMeet_subsingleton [PartialOrder P] [IsQuasiLattice P]
    [h : IsAssocQuasiLattice P] (x y : P) : (qMeet {x} {y}).Subsingleton := by
  obtain ⟨l, hl⟩ := ((isAssocQuasiLattice_iff_isLatticeOrder.mp h).exists_singleton_qJoin_qMeet
    x y).2
  rw [hl]; exact Set.subsingleton_singleton

/-- Canonical `Lattice` structure on an associative quasi-lattice, extending the given
`PartialOrder` instance definitionally. -/
@[instance_reducible]
noncomputable def IsAssocQuasiLattice.toLattice [PartialOrder P] [IsQuasiLattice P]
    [h : IsAssocQuasiLattice P] : Lattice P :=
  (isAssocQuasiLattice_iff_isLatticeOrder.mp h).toLattice

/-- `IsAssocQuasiLattice.toLattice` recovers the original `PartialOrder` definitionally. -/
theorem IsAssocQuasiLattice.toLattice_toPartialOrder [inst : PartialOrder P] [IsQuasiLattice P]
    [IsAssocQuasiLattice P] :
    (IsAssocQuasiLattice.toLattice (P := P)).toPartialOrder = inst := rfl

/-- A quasi-lattice `(P, ≤)` is associative if and only if its partial order extends to a
`Lattice P` structure. -/
theorem isAssocQuasiLattice_iff_exists_lattice [inst : PartialOrder P] [IsQuasiLattice P] :
    IsAssocQuasiLattice P ↔ ∃ L : Lattice P, L.toPartialOrder = inst := by
  rw [isAssocQuasiLattice_iff_isLatticeOrder, isLatticeOrder_iff_exists_lattice]

end GeneralPoset

end AssocEquivLattice

/-! ### Modular quasi-lattices and reduction to modular lattices -/

/-- A quasi-lattice `(P, ≤)` is modular if `{x} ∨ ({y} ∧ {z}) = ({x} ∨ {y}) ∧ {z}` holds for all
`x, y, z : P` satisfying `x ≤ z`. -/
class IsModularQuasiLattice (P : Type*) [PartialOrder P] [IsQuasiLattice P] : Prop where
  /-- Modularity identity on singletons whenever `x ≤ z`:
  `{x} ∨ ({y} ∧ {z}) = ({x} ∨ {y}) ∧ {z}`. -/
  qJoin_qMeet_eq_of_le :
    ∀ ⦃x y z : P⦄, x ≤ z → qJoin {x} (qMeet {y} {z}) = qMeet (qJoin {x} {y}) {z}

section ModularQuasiLattice

variable {P : Type*}

/-- The order dual of a modular quasi-lattice is a modular quasi-lattice. -/
instance instIsModularQuasiLatticeOrderDual [PartialOrder P] [IsQuasiLattice P]
    [IsModularQuasiLattice P] : IsModularQuasiLattice Pᵒᵈ where
  qJoin_qMeet_eq_of_le := by
    intro x y z hxz
    have hzx : OrderDual.ofDual z ≤ OrderDual.ofDual x := hxz
    apply eq_of_preimage_toDual_eq
    rw [preimage_toDual_qJoin, preimage_toDual_qMeet, preimage_toDual_qMeet, preimage_toDual_qJoin,
      preimage_toDual_singleton, preimage_toDual_singleton, preimage_toDual_singleton]
    have hmod := IsModularQuasiLattice.qJoin_qMeet_eq_of_le (P := P) (y := OrderDual.ofDual y) hzx
    rw [qJoin_comm {OrderDual.ofDual z}, qMeet_comm {OrderDual.ofDual y},
      qMeet_comm _ {OrderDual.ofDual x}, qJoin_comm {OrderDual.ofDual z}] at hmod
    exact hmod.symm

/-- In a modular quasi-lattice, every pairwise quasi-meet `{x} ∧ {y}` contains at most one
element. -/
theorem IsModularQuasiLattice.qMeet_subsingleton [PartialOrder P] [IsQuasiLattice P]
    [IsModularQuasiLattice P] (x y : P) : (qMeet {x} {y}).Subsingleton := by
  intro a ha b hb
  have hax : a ≤ x := (mem_qMeet_singleton.mp ha).left
  have hay : a ≤ y := (mem_qMeet_singleton.mp ha).right
  have heq : qJoin (qMeet {x} {y}) {a} = qMeet {x} {y} := by
    rw [qJoin_comm, qMeet_comm {x} {y}, IsModularQuasiLattice.qJoin_qMeet_eq_of_le (y := y) hax,
      qJoin_singleton_of_le hay, qMeet_comm]
  have hsub : qJoin {b} {a} ⊆ qMeet {x} {y} :=
    (qJoin_mono (Set.singleton_subset_iff.mpr hb) Set.Subset.rfl).trans heq.subset
  obtain ⟨u, hu_join⟩ := qJoin_singleton_nonempty b a
  have hu_meet : u ∈ qMeet {x} {y} := hsub hu_join
  have hux : u ≤ x := (mem_qMeet_singleton.mp hu_meet).left
  have huy : u ≤ y := (mem_qMeet_singleton.mp hu_meet).right
  have hua : u = a :=
    (mem_qMeet_singleton.mp ha).eq_of_le hux huy (mem_qJoin_singleton.mp hu_join).right
  have hub : u = b :=
    (mem_qMeet_singleton.mp hb).eq_of_le hux huy (mem_qJoin_singleton.mp hu_join).left
  exact hua.symm.trans hub

/-- In a modular quasi-lattice, every pairwise quasi-join `{x} ∨ {y}` contains at most one
element. -/
theorem IsModularQuasiLattice.qJoin_subsingleton [PartialOrder P] [IsQuasiLattice P]
    [IsModularQuasiLattice P] (x y : P) : (qJoin {x} {y}).Subsingleton := by
  intro a ha b hb
  have hsub := IsModularQuasiLattice.qMeet_subsingleton (P := Pᵒᵈ)
    (OrderDual.toDual x) (OrderDual.toDual y)
  have ha' : OrderDual.toDual a ∈ qMeet {OrderDual.toDual x} {OrderDual.toDual y} := by
    rw [qMeet_toDual_singleton]; exact ha
  have hb' : OrderDual.toDual b ∈ qMeet {OrderDual.toDual x} {OrderDual.toDual y} := by
    rw [qMeet_toDual_singleton]; exact hb
  exact congrArg OrderDual.ofDual (hsub ha' hb')

/-- Every modular quasi-lattice is a lattice (unconditionally, with no finiteness or chain
assumptions on `P`). -/
theorem IsModularQuasiLattice.isLatticeOrder [PartialOrder P] [IsQuasiLattice P]
    [IsModularQuasiLattice P] : IsLatticeOrder P := by
  refine isLatticeOrder_iff.mpr ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · obtain ⟨u, hu⟩ := qJoin_singleton_nonempty x y
    have hu_eq : qJoin {x} {y} = {u} := Set.Subset.antisymm
      (fun z hz ↦ Set.mem_singleton_iff.mpr (IsModularQuasiLattice.qJoin_subsingleton x y hz hu))
      (Set.singleton_subset_iff.mpr hu)
    refine ⟨u, (isMinUpperBound_iff.mp (mem_qJoin_singleton.mp hu)).1, fun c hc ↦ ?_⟩
    have hmod := IsModularQuasiLattice.qJoin_qMeet_eq_of_le (y := y) (hc (Set.mem_insert x {y}))
    rw [qMeet_singleton_of_le (hc (Set.mem_insert_of_mem x rfl)), hu_eq] at hmod
    exact (mem_qMeet_singleton.mp (hmod ▸ Set.mem_singleton u)).right
  · obtain ⟨l, hl⟩ := qMeet_singleton_nonempty x y
    have hl_eq : qMeet {x} {y} = {l} := Set.Subset.antisymm
      (fun z hz ↦ Set.mem_singleton_iff.mpr (IsModularQuasiLattice.qMeet_subsingleton x y hz hl))
      (Set.singleton_subset_iff.mpr hl)
    refine ⟨l, (isMaxLowerBound_iff.mp (mem_qMeet_singleton.mp hl)).1, fun c hc ↦ ?_⟩
    have hmod := IsModularQuasiLattice.qJoin_qMeet_eq_of_le (y := y) (hc (Set.mem_insert x {y}))
    rw [qMeet_comm {y} {x}, hl_eq, qJoin_singleton_of_le (hc (Set.mem_insert_of_mem x rfl)),
      qMeet_comm {y} {x}, hl_eq] at hmod
    exact (mem_qJoin_singleton.mp (hmod.symm ▸ Set.mem_singleton l)).left

/-- Every modular quasi-lattice is an associative quasi-lattice. -/
theorem IsModularQuasiLattice.isAssocQuasiLattice [PartialOrder P] [IsQuasiLattice P]
    [IsModularQuasiLattice P] : IsAssocQuasiLattice P :=
  isAssocQuasiLattice_iff_isLatticeOrder.mpr IsModularQuasiLattice.isLatticeOrder

/-- Canonical `Lattice` structure on a modular quasi-lattice, extending the given `PartialOrder`
instance definitionally. -/
@[instance_reducible]
noncomputable def IsModularQuasiLattice.toLattice [PartialOrder P] [IsQuasiLattice P]
    [IsModularQuasiLattice P] : Lattice P :=
  (IsModularQuasiLattice.isLatticeOrder (P := P)).toLattice

/-- `IsModularQuasiLattice.toLattice` recovers the original `PartialOrder` definitionally. -/
theorem IsModularQuasiLattice.toLattice_toPartialOrder [inst : PartialOrder P] [IsQuasiLattice P]
    [IsModularQuasiLattice P] :
    (IsModularQuasiLattice.toLattice (P := P)).toPartialOrder = inst := rfl

/-- The `Lattice` structure induced by a modular quasi-lattice is a modular lattice. -/
theorem IsModularQuasiLattice.toIsModularLattice [PartialOrder P] [IsQuasiLattice P]
    [IsModularQuasiLattice P] : @IsModularLattice P IsModularQuasiLattice.toLattice := by
  let _ : Lattice P := IsModularQuasiLattice.toLattice (P := P)
  refine ⟨fun {x} y {z} hxz ↦ ?_⟩
  have hmod := IsModularQuasiLattice.qJoin_qMeet_eq_of_le (P := P) (y := y) hxz
  rw [qMeet_singleton_eq_inf, qJoin_singleton_eq_sup, qJoin_singleton_eq_sup,
    qMeet_singleton_eq_inf] at hmod
  exact (Set.singleton_eq_singleton_iff.mp hmod).symm.le

/-- Every modular lattice is a modular quasi-lattice. -/
instance instIsModularQuasiLatticeOfModularLattice {L : Type*} [Lattice L] [IsModularLattice L] :
    IsModularQuasiLattice L where
  qJoin_qMeet_eq_of_le := by
    intro x y z hxz
    rw [qMeet_singleton_eq_inf, qJoin_singleton_eq_sup, qJoin_singleton_eq_sup,
      qMeet_singleton_eq_inf, sup_inf_assoc_of_le y hxz]

/-- A quasi-lattice `(P, ≤)` is modular if and only if its partial order extends to a modular
`Lattice P` structure. -/
theorem isModularQuasiLattice_iff_exists_modularLattice [inst : PartialOrder P]
    [IsQuasiLattice P] :
    IsModularQuasiLattice P ↔
      ∃ L : Lattice P, L.toPartialOrder = inst ∧ @IsModularLattice P L := by
  refine ⟨fun _ ↦ ⟨IsModularQuasiLattice.toLattice, rfl, IsModularQuasiLattice.toIsModularLattice⟩,
    ?_⟩
  rintro ⟨L, rfl, _⟩
  let _ : Lattice P := L
  exact instIsModularQuasiLatticeOfModularLattice

end ModularQuasiLattice

/-- The eight-element quasi-lattice `Fig1Poset` is not modular. -/
theorem not_isModularQuasiLattice_fig1Poset : ¬ IsModularQuasiLattice Fig1Poset := fun h ↦
  not_isLatticeOrder_fig1Poset (@IsModularQuasiLattice.isLatticeOrder Fig1Poset _ _ h)

/-! ### Ideals, filters, sub-quasi-lattices, and convexity -/

section IdealsFiltersPredicates

variable {P : Type*} [PartialOrder P]

/-- A subset `I` of a partially ordered set `P` is a quasi-ideal if `I` is closed under pairwise
setwise quasi-joins and downward closed under `≤`. -/
def IsQuasiIdeal (I : Set P) : Prop :=
  (∀ ⦃a b⦄, a ∈ I → b ∈ I → qJoin {a} {b} ⊆ I) ∧ (∀ ⦃a b⦄, a ∈ I → b ≤ a → b ∈ I)

/-- A subset `F` of a partially ordered set `P` is a quasi-filter if `F` is closed under pairwise
setwise quasi-meets and upward closed under `≤`. -/
def IsQuasiFilter (F : Set P) : Prop :=
  (∀ ⦃a b⦄, a ∈ F → b ∈ F → qMeet {a} {b} ⊆ F) ∧ (∀ ⦃a b⦄, a ∈ F → a ≤ b → b ∈ F)

theorem isQuasiIdeal_def (I : Set P) :
    IsQuasiIdeal I =
      ((∀ ⦃a b⦄, a ∈ I → b ∈ I → qJoin {a} {b} ⊆ I) ∧ (∀ ⦃a b⦄, a ∈ I → b ≤ a → b ∈ I)) := rfl
theorem isQuasiFilter_def (F : Set P) :
    IsQuasiFilter F =
      ((∀ ⦃a b⦄, a ∈ F → b ∈ F → qMeet {a} {b} ⊆ F) ∧ (∀ ⦃a b⦄, a ∈ F → a ≤ b → b ∈ F)) := rfl
@[grind =] theorem isQuasiIdeal_iff {I : Set P} :
    IsQuasiIdeal I ↔
      (∀ ⦃a b⦄, a ∈ I → b ∈ I → qJoin {a} {b} ⊆ I) ∧ (∀ ⦃a b⦄, a ∈ I → b ≤ a → b ∈ I) := Iff.rfl
@[grind =] theorem isQuasiFilter_iff {F : Set P} :
    IsQuasiFilter F ↔
      (∀ ⦃a b⦄, a ∈ F → b ∈ F → qMeet {a} {b} ⊆ F) ∧ (∀ ⦃a b⦄, a ∈ F → a ≤ b → b ∈ F) := Iff.rfl

/-- Closure of a quasi-ideal under pairwise setwise quasi-joins. -/
theorem IsQuasiIdeal.qJoin_subset {I : Set P} (hI : IsQuasiIdeal I) {a b : P}
    (ha : a ∈ I) (hb : b ∈ I) : qJoin {a} {b} ⊆ I := hI.1 ha hb
/-- Downward closure of a quasi-ideal. -/
theorem IsQuasiIdeal.mem_of_le {I : Set P} (hI : IsQuasiIdeal I) {a b : P}
    (ha : a ∈ I) (hba : b ≤ a) : b ∈ I := hI.2 ha hba
/-- Closure of a quasi-filter under pairwise setwise quasi-meets. -/
theorem IsQuasiFilter.qMeet_subset {F : Set P} (hF : IsQuasiFilter F) {a b : P}
    (ha : a ∈ F) (hb : b ∈ F) : qMeet {a} {b} ⊆ F := hF.1 ha hb
/-- Upward closure of a quasi-filter. -/
theorem IsQuasiFilter.mem_of_le {F : Set P} (hF : IsQuasiFilter F) {a b : P}
    (ha : a ∈ F) (hab : a ≤ b) : b ∈ F := hF.2 ha hab

@[simp] theorem isQuasiIdeal_empty : IsQuasiIdeal (∅ : Set P) :=
  ⟨fun _ _ ha ↦ False.elim ha, fun _ _ ha ↦ False.elim ha⟩
@[simp] theorem isQuasiIdeal_univ : IsQuasiIdeal (Set.univ : Set P) :=
  ⟨fun _ _ _ _ _ _ ↦ Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _⟩
@[simp] theorem isQuasiFilter_empty : IsQuasiFilter (∅ : Set P) :=
  ⟨fun _ _ ha ↦ False.elim ha, fun _ _ ha ↦ False.elim ha⟩
@[simp] theorem isQuasiFilter_univ : IsQuasiFilter (Set.univ : Set P) :=
  ⟨fun _ _ _ _ _ _ ↦ Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _⟩

/-- Binary intersection of quasi-ideals is a quasi-ideal. -/
theorem IsQuasiIdeal.inter {I J : Set P} (hI : IsQuasiIdeal I) (hJ : IsQuasiIdeal J) :
    IsQuasiIdeal (I ∩ J) :=
  ⟨fun _ _ ha hb _ hu ↦ ⟨hI.1 ha.1 hb.1 hu, hJ.1 ha.2 hb.2 hu⟩,
    fun _ _ ha hba ↦ ⟨hI.2 ha.1 hba, hJ.2 ha.2 hba⟩⟩
/-- Arbitrary `Set.sInter` intersection of quasi-ideals is a quasi-ideal. -/
theorem IsQuasiIdeal.sInter {S : Set (Set P)} (hS : ∀ I ∈ S, IsQuasiIdeal I) :
    IsQuasiIdeal (⋂₀ S) :=
  ⟨fun _ _ ha hb _ hu I hI ↦ (hS I hI).1 (ha I hI) (hb I hI) hu,
    fun _ _ ha hba I hI ↦ (hS I hI).2 (ha I hI) hba⟩
/-- Arbitrary indexed intersection of quasi-ideals is a quasi-ideal. -/
theorem IsQuasiIdeal.iInter {ι : Sort*} {f : ι → Set P} (hf : ∀ i, IsQuasiIdeal (f i)) :
    IsQuasiIdeal (⋂ i, f i) :=
  ⟨fun _ _ ha hb _ hu ↦ Set.mem_iInter.mpr fun i ↦
      (hf i).1 (Set.mem_iInter.mp ha i) (Set.mem_iInter.mp hb i) hu,
    fun _ _ ha hba ↦ Set.mem_iInter.mpr fun i ↦ (hf i).2 (Set.mem_iInter.mp ha i) hba⟩

/-- Binary intersection of quasi-filters is a quasi-filter. -/
theorem IsQuasiFilter.inter {F G : Set P} (hF : IsQuasiFilter F) (hG : IsQuasiFilter G) :
    IsQuasiFilter (F ∩ G) :=
  ⟨fun _ _ ha hb _ hl ↦ ⟨hF.1 ha.1 hb.1 hl, hG.1 ha.2 hb.2 hl⟩,
    fun _ _ ha hab ↦ ⟨hF.2 ha.1 hab, hG.2 ha.2 hab⟩⟩
/-- Arbitrary `Set.sInter` intersection of quasi-filters is a quasi-filter. -/
theorem IsQuasiFilter.sInter {S : Set (Set P)} (hS : ∀ F ∈ S, IsQuasiFilter F) :
    IsQuasiFilter (⋂₀ S) :=
  ⟨fun _ _ ha hb _ hl F hF ↦ (hS F hF).1 (ha F hF) (hb F hF) hl,
    fun _ _ ha hab F hF ↦ (hS F hF).2 (ha F hF) hab⟩
/-- Arbitrary indexed intersection of quasi-filters is a quasi-filter. -/
theorem IsQuasiFilter.iInter {ι : Sort*} {f : ι → Set P} (hf : ∀ i, IsQuasiFilter (f i)) :
    IsQuasiFilter (⋂ i, f i) :=
  ⟨fun _ _ ha hb _ hl ↦ Set.mem_iInter.mpr fun i ↦
      (hf i).1 (Set.mem_iInter.mp ha i) (Set.mem_iInter.mp hb i) hl,
    fun _ _ ha hab ↦ Set.mem_iInter.mpr fun i ↦ (hf i).2 (Set.mem_iInter.mp ha i) hab⟩

/-- Order-duality bridge: `ofDual ⁻¹' F` is a quasi-ideal in `Pᵒᵈ` iff `F` is a quasi-filter in
`P`. -/
theorem isQuasiIdeal_preimage_ofDual_iff {F : Set P} :
    IsQuasiIdeal (OrderDual.ofDual ⁻¹' F) ↔ IsQuasiFilter F := by
  refine ⟨fun ⟨hj, hle⟩ ↦ ⟨fun a b ha hb l hl ↦ ?_, fun a b ha hab ↦
      hle (a := OrderDual.toDual a) (b := OrderDual.toDual b) ha hab⟩,
    fun ⟨hm, hle⟩ ↦ ⟨fun a b ha hb u hu ↦ ?_, fun a b ha hba ↦
      hle (a := OrderDual.ofDual a) (b := OrderDual.ofDual b) ha hba⟩⟩
  · exact hj ha hb ((qJoin_toDual_singleton a b).symm ▸ hl)
  · have hu' : u ∈ qJoin {OrderDual.toDual (OrderDual.ofDual a)}
        {OrderDual.toDual (OrderDual.ofDual b)} := hu
    rw [qJoin_toDual_singleton] at hu'; exact hm ha hb hu'

/-- Order-duality bridge: `ofDual ⁻¹' I` is a quasi-filter in `Pᵒᵈ` iff `I` is a quasi-ideal in
`P`. -/
theorem isQuasiFilter_preimage_ofDual_iff {I : Set P} :
    IsQuasiFilter (OrderDual.ofDual ⁻¹' I) ↔ IsQuasiIdeal I :=
  (isQuasiIdeal_preimage_ofDual_iff (P := Pᵒᵈ) (F := OrderDual.ofDual ⁻¹' I)).symm

/-- A subset `Q` of a partially ordered set `P` is a sub-quasi-lattice if `{x} ∨ {y} ⊆ Q` and
`{x} ∧ {y} ⊆ Q` whenever `x, y ∈ Q`. -/
def IsSubQuasiLattice (Q : Set P) : Prop :=
  ∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q → qJoin {x} {y} ⊆ Q ∧ qMeet {x} {y} ⊆ Q

theorem isSubQuasiLattice_def (Q : Set P) :
    IsSubQuasiLattice Q = (∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q → qJoin {x} {y} ⊆ Q ∧ qMeet {x} {y} ⊆ Q) :=
  rfl
@[simp, grind =] theorem isSubQuasiLattice_iff {Q : Set P} :
    IsSubQuasiLattice Q ↔ ∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q → qJoin {x} {y} ⊆ Q ∧ qMeet {x} {y} ⊆ Q :=
  Iff.rfl

/-- Every sub-quasi-lattice `Q` of a quasi-lattice `P` is itself a quasi-lattice under the induced
partial order on `Q`. -/
theorem IsSubQuasiLattice.isQuasiLattice [IsQuasiLattice P] {Q : Set P}
    (hQ : IsSubQuasiLattice Q) : IsQuasiLattice Q where
  exists_isMinUpperBound := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦
    let ⟨u, hu⟩ := IsQuasiLattice.exists_isMinUpperBound x y
    ⟨⟨u, (hQ hx hy).1 (mem_qJoin_singleton.mpr hu)⟩, isMinUpperBound_pair_iff.mpr
      ⟨hu.left, hu.right, fun ⟨_, _⟩ hxd hyd hdu ↦ Subtype.ext (hu.eq_of_ge hxd hyd hdu)⟩⟩
  exists_isMaxLowerBound := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦
    let ⟨l, hl⟩ := IsQuasiLattice.exists_isMaxLowerBound x y
    ⟨⟨l, (hQ hx hy).2 (mem_qMeet_singleton.mpr hl)⟩, isMaxLowerBound_pair_iff.mpr
      ⟨hl.left, hl.right, fun ⟨_, _⟩ hdx hdy hld ↦ Subtype.ext (hl.eq_of_le hdx hdy hld)⟩⟩

/-- The intersection of a quasi-filter and a quasi-ideal is a sub-quasi-lattice. -/
theorem IsQuasiFilter.isSubQuasiLattice_inter_isQuasiIdeal {F I : Set P}
    (hF : IsQuasiFilter F) (hI : IsQuasiIdeal I) : IsSubQuasiLattice (F ∩ I) :=
  fun _ hx _ hy ↦
    ⟨fun _ hu ↦ ⟨hF.mem_of_le hx.1 (mem_qJoin_singleton.mp hu).left, hI.qJoin_subset hx.2 hy.2 hu⟩,
      fun _ hl ↦ ⟨hF.qMeet_subset hx.1 hy.1 hl, hI.mem_of_le hx.2 (mem_qMeet_singleton.mp hl).left⟩⟩

/-- A subset `C` of a partially ordered set `P` is convex if `a ∈ C` whenever `x, y ∈ C` and
`x ≤ a ≤ y`. -/
def IsConvexSubset (C : Set P) : Prop := ∀ ⦃x y a : P⦄, x ∈ C → y ∈ C → x ≤ a → a ≤ y → a ∈ C
theorem isConvexSubset_def (C : Set P) :
    IsConvexSubset C = (∀ ⦃x y a : P⦄, x ∈ C → y ∈ C → x ≤ a → a ≤ y → a ∈ C) := rfl
/-- Equivalence between `IsConvexSubset C` and Mathlib's `Set.OrdConnected C`. -/
@[simp, grind =] theorem isConvexSubset_iff_ordConnected {C : Set P} :
    IsConvexSubset C ↔ C.OrdConnected :=
  ⟨fun h ↦ ⟨fun _ hx _ hy _ ha ↦ h hx hy ha.1 ha.2⟩,
    fun h _ _ _ hx hy hxa hay ↦ h.out' hx hy ⟨hxa, hay⟩⟩

/-- The intersection of a quasi-filter and a quasi-ideal is a convex subset. -/
theorem IsQuasiFilter.isConvexSubset_inter_isQuasiIdeal {F I : Set P}
    (hF : IsQuasiFilter F) (hI : IsQuasiIdeal I) : IsConvexSubset (F ∩ I) :=
  fun _ _ _ hx hy hxa hay ↦ ⟨hF.mem_of_le hx.1 hxa, hI.mem_of_le hy.2 hay⟩

end IdealsFiltersPredicates

/-! ### Bundled quasi-ideals, `(A]`, Galois insertion, and complete lattice -/

/-- Bundled ideal of a partially ordered set (in particular, of a quasi-lattice): a subset closed
under pairwise setwise quasi-joins and downward order relations. -/
@[ext]
structure QuasiIdeal (P : Type*) [PartialOrder P] where
  /-- Underlying carrier subset of the quasi-ideal. -/
  carrier : Set P
  /-- Closure under pairwise setwise quasi-joins. -/
  qJoin_subset' : ∀ ⦃a b⦄, a ∈ carrier → b ∈ carrier → qJoin {a} {b} ⊆ carrier
  /-- Downward closure under the partial order. -/
  mem_of_le' : ∀ ⦃a b⦄, a ∈ carrier → b ≤ a → b ∈ carrier

section QuasiIdealAPI

variable {P : Type*} [PartialOrder P]

instance instSetLikeQuasiIdeal : SetLike (QuasiIdeal P) P where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

instance instPartialOrderQuasiIdeal : PartialOrder (QuasiIdeal P) :=
  PartialOrder.ofSetLike (QuasiIdeal P)

namespace QuasiIdeal

@[simp] theorem carrier_eq_coe (I : QuasiIdeal P) : I.carrier = (I : Set P) := rfl
theorem mem_carrier {I : QuasiIdeal P} {x : P} : x ∈ I.carrier ↔ x ∈ I := Iff.rfl
@[simp] theorem coe_mk (s : Set P) (hj hle) : ((mk s hj hle : QuasiIdeal P) : Set P) = s := rfl
@[simp] theorem mem_mk {s : Set P} {hj hle} {x : P} :
    x ∈ (mk s hj hle : QuasiIdeal P) ↔ x ∈ s := Iff.rfl
theorem le_def {I J : QuasiIdeal P} : (I ≤ J) = ((I : Set P) ⊆ J) := rfl
@[grind =] theorem coe_subset_coe {I J : QuasiIdeal P} : (I : Set P) ⊆ J ↔ I ≤ J := Iff.rfl
@[simp] theorem isQuasiIdeal (I : QuasiIdeal P) : IsQuasiIdeal (I : Set P) :=
  ⟨I.qJoin_subset', I.mem_of_le'⟩

/-- Construct a bundled `QuasiIdeal` from a subset satisfying `IsQuasiIdeal`. -/
def ofIsQuasiIdeal (s : Set P) (hs : IsQuasiIdeal s) : QuasiIdeal P := ⟨s, hs.1, hs.2⟩
@[simp] theorem coe_ofIsQuasiIdeal (s : Set P) (hs : IsQuasiIdeal s) :
    (ofIsQuasiIdeal s hs : Set P) = s := rfl

/-- Pairwise quasi-join closure and downward closure of a `QuasiIdeal`. -/
theorem qJoin_subset (I : QuasiIdeal P) {a b : P} (ha : a ∈ I) (hb : b ∈ I) :
    qJoin {a} {b} ⊆ I := I.qJoin_subset' ha hb
/-- Downward closure of a `QuasiIdeal`. -/
theorem mem_of_le (I : QuasiIdeal P) {a b : P} (ha : a ∈ I) (hba : b ≤ a) : b ∈ I :=
  I.mem_of_le' ha hba

instance instTop : Top (QuasiIdeal P) := ⟨⟨Set.univ, isQuasiIdeal_univ.1, isQuasiIdeal_univ.2⟩⟩
instance instBot : Bot (QuasiIdeal P) := ⟨⟨∅, isQuasiIdeal_empty.1, isQuasiIdeal_empty.2⟩⟩
instance instInhabited : Inhabited (QuasiIdeal P) := ⟨⊥⟩
instance instMin : Min (QuasiIdeal P) :=
  ⟨fun I J ↦ ofIsQuasiIdeal ((I : Set P) ∩ J) (I.isQuasiIdeal.inter J.isQuasiIdeal)⟩
instance instInfSet : InfSet (QuasiIdeal P) :=
  ⟨fun S ↦ ofIsQuasiIdeal (⋂ I ∈ S, (I : Set P))
    (IsQuasiIdeal.iInter fun I ↦ IsQuasiIdeal.iInter fun _ ↦ I.isQuasiIdeal)⟩

@[simp] theorem coe_top : ((⊤ : QuasiIdeal P) : Set P) = Set.univ := rfl
@[simp] theorem coe_bot : ((⊥ : QuasiIdeal P) : Set P) = ∅ := rfl
@[simp] theorem coe_inf (I J : QuasiIdeal P) :
    ((I ⊓ J : QuasiIdeal P) : Set P) = (I : Set P) ∩ J := rfl
/-- The underlying set of `sInf S` is the intersection `⋂ I ∈ S, (I : Set P)`. -/
@[simp] theorem coe_sInf (S : Set (QuasiIdeal P)) :
    ((sInf S : QuasiIdeal P) : Set P) = ⋂ I ∈ S, (I : Set P) := rfl
@[simp] theorem mem_top (x : P) : x ∈ (⊤ : QuasiIdeal P) := Set.mem_univ x
@[simp] theorem notMem_bot (x : P) : x ∉ (⊥ : QuasiIdeal P) := id
@[simp] theorem mem_inf {I J : QuasiIdeal P} {x : P} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl
@[simp] theorem mem_sInf {S : Set (QuasiIdeal P)} {x : P} : x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  change x ∈ (⋂ I ∈ S, (I : Set P)) ↔ ∀ I ∈ S, x ∈ I; simp only [Set.mem_iInter, SetLike.mem_coe]

/-- The quasi-ideal `(A]` generated by a subset `A ⊆ P`, defined as the intersection of all
quasi-ideals containing `A`. -/
def span (A : Set P) : QuasiIdeal P := sInf {I : QuasiIdeal P | A ⊆ I}
theorem span_def (A : Set P) : span A = sInf {I : QuasiIdeal P | A ⊆ I} := rfl
@[simp, grind =] theorem mem_span_iff {A : Set P} {x : P} :
    x ∈ span A ↔ ∀ I : QuasiIdeal P, A ⊆ I → x ∈ I := by rw [span_def, mem_sInf]; rfl
/-- Every subset `A` is contained in `span A`. -/
theorem subset_span (A : Set P) : A ⊆ (span A : Set P) :=
  fun _ ha ↦ mem_span_iff.mpr fun _ hI ↦ hI ha
@[simp, grind =] theorem span_le {A : Set P} {I : QuasiIdeal P} : span A ≤ I ↔ A ⊆ I :=
  ⟨fun h ↦ (subset_span A).trans h, fun hA _ hx ↦ mem_span_iff.mp hx I hA⟩
/-- `span A` is the least quasi-ideal containing `A`. -/
theorem isLeast_span (A : Set P) : IsLeast {I : QuasiIdeal P | A ⊆ I} (span A) :=
  ⟨subset_span A, fun _ hI ↦ span_le.mpr hI⟩
/-- Monotonicity of `QuasiIdeal.span`. -/
theorem span_mono {A B : Set P} (hAB : A ⊆ B) : span A ≤ span B :=
  span_le.mpr (hAB.trans (subset_span B))
@[simp] theorem span_coe (I : QuasiIdeal P) : span (I : Set P) = I :=
  le_antisymm (span_le.mpr Set.Subset.rfl) (subset_span (I : Set P))
@[simp] theorem span_empty : span (∅ : Set P) = ⊥ :=
  le_antisymm (span_le.mpr (Set.empty_subset _)) (Set.empty_subset _)
@[simp] theorem span_univ : span (Set.univ : Set P) = ⊤ :=
  le_antisymm (Set.subset_univ _) (subset_span _)

/-- Galois insertion between `QuasiIdeal.span` and the carrier coercion `SetLike.coe`. -/
def gi : GaloisInsertion (span (P := P)) SetLike.coe where
  choice A hA := ofIsQuasiIdeal A (by
    have heq : (span A : Set P) = A := Set.Subset.antisymm hA (subset_span A)
    exact heq ▸ (span A).isQuasiIdeal)
  gc _ _ := span_le
  le_l_u _ := subset_span _
  choice_eq A hA := SetLike.coe_injective (Set.Subset.antisymm hA (subset_span A)).symm

instance instMax : Max (QuasiIdeal P) := ⟨fun I J ↦ span ((I : Set P) ∪ J)⟩
instance instSupSet : SupSet (QuasiIdeal P) := ⟨fun S ↦ span (⋃ I ∈ S, (I : Set P))⟩
theorem sup_eq_span_union (I J : QuasiIdeal P) : I ⊔ J = span ((I : Set P) ∪ J) := rfl
/-- Arbitrary supremum in `QuasiIdeal P` equals `QuasiIdeal.span (⋃ I ∈ S, (I : Set P))`. -/
theorem sSup_eq_span_sUnion (S : Set (QuasiIdeal P)) :
    sSup S = span (⋃ I ∈ S, (I : Set P)) := rfl

end QuasiIdeal

/-- The collection `QuasiIdeal P` of all ideals of `P` forms a complete lattice under inclusion. -/
instance instCompleteLatticeQuasiIdeal : CompleteLattice (QuasiIdeal P) where
  __ := instPartialOrderQuasiIdeal
  sup := (· ⊔ ·); inf := (· ⊓ ·); sSup := sSup; sInf := sInf; top := ⊤; bot := ⊥
  le_sup_left I J := Set.subset_union_left.trans (QuasiIdeal.subset_span ((I : Set P) ∪ J))
  le_sup_right I J := Set.subset_union_right.trans (QuasiIdeal.subset_span ((I : Set P) ∪ J))
  sup_le _ _ _ hIK hJK := QuasiIdeal.span_le.mpr (Set.union_subset hIK hJK)
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ hIJ hIK _ hx := ⟨hIJ hx, hIK hx⟩
  isLUB_sSup S :=
    ⟨fun I hI _ hx ↦ QuasiIdeal.subset_span _
        (by simp only [Set.mem_iUnion, exists_prop]; exact ⟨I, hI, hx⟩),
      fun _ hJ ↦ QuasiIdeal.span_le.mpr fun _ hx ↦ by
        simp only [Set.mem_iUnion, exists_prop] at hx; obtain ⟨I, hI, hxI⟩ := hx; exact hJ hI hxI⟩
  isGLB_sInf S :=
    ⟨fun I hI _ hx ↦ QuasiIdeal.mem_sInf.mp hx I hI,
      fun _ hJ _ hx ↦ QuasiIdeal.mem_sInf.mpr fun I hI ↦ hJ hI hx⟩
  le_top _ _ _ := Set.mem_univ _
  bot_le _ _ hx := False.elim hx

end QuasiIdealAPI

/-! ### Bundled quasi-filters, `[A)`, Galois insertion, and complete lattices -/

/-- Bundled filter of a partially ordered set (in particular, of a quasi-lattice): a subset closed
under pairwise setwise quasi-meets and upward order relations. -/
@[ext]
structure QuasiFilter (P : Type*) [PartialOrder P] where
  /-- Underlying carrier subset of the quasi-filter. -/
  carrier : Set P
  /-- Closure under pairwise setwise quasi-meets. -/
  qMeet_subset' : ∀ ⦃a b⦄, a ∈ carrier → b ∈ carrier → qMeet {a} {b} ⊆ carrier
  /-- Upward closure under the partial order. -/
  mem_of_le' : ∀ ⦃a b⦄, a ∈ carrier → a ≤ b → b ∈ carrier

section QuasiFilterAPI

variable {P : Type*} [PartialOrder P]

instance instSetLikeQuasiFilter : SetLike (QuasiFilter P) P where
  coe F := F.carrier
  coe_injective F G h := by cases F; cases G; congr

instance instPartialOrderQuasiFilter : PartialOrder (QuasiFilter P) :=
  PartialOrder.ofSetLike (QuasiFilter P)

namespace QuasiFilter

@[simp] theorem carrier_eq_coe (F : QuasiFilter P) : F.carrier = (F : Set P) := rfl
theorem mem_carrier {F : QuasiFilter P} {x : P} : x ∈ F.carrier ↔ x ∈ F := Iff.rfl
@[simp] theorem coe_mk (s : Set P) (hm hle) : ((mk s hm hle : QuasiFilter P) : Set P) = s := rfl
@[simp] theorem mem_mk {s : Set P} {hm hle} {x : P} :
    x ∈ (mk s hm hle : QuasiFilter P) ↔ x ∈ s := Iff.rfl
theorem le_def {F G : QuasiFilter P} : (F ≤ G) = ((F : Set P) ⊆ G) := rfl
@[grind =] theorem coe_subset_coe {F G : QuasiFilter P} : (F : Set P) ⊆ G ↔ F ≤ G := Iff.rfl
@[simp] theorem isQuasiFilter (F : QuasiFilter P) : IsQuasiFilter (F : Set P) :=
  ⟨F.qMeet_subset', F.mem_of_le'⟩

/-- Construct a bundled `QuasiFilter` from a subset satisfying `IsQuasiFilter`. -/
def ofIsQuasiFilter (s : Set P) (hs : IsQuasiFilter s) : QuasiFilter P := ⟨s, hs.1, hs.2⟩
@[simp] theorem coe_ofIsQuasiFilter (s : Set P) (hs : IsQuasiFilter s) :
    (ofIsQuasiFilter s hs : Set P) = s := rfl

/-- Pairwise quasi-meet closure of a `QuasiFilter`. -/
theorem qMeet_subset (F : QuasiFilter P) {a b : P} (ha : a ∈ F) (hb : b ∈ F) :
    qMeet {a} {b} ⊆ F := F.qMeet_subset' ha hb
/-- Upward closure of a `QuasiFilter`. -/
theorem mem_of_le (F : QuasiFilter P) {a b : P} (ha : a ∈ F) (hab : a ≤ b) : b ∈ F :=
  F.mem_of_le' ha hab

instance instTop : Top (QuasiFilter P) := ⟨⟨Set.univ, isQuasiFilter_univ.1, isQuasiFilter_univ.2⟩⟩
instance instBot : Bot (QuasiFilter P) := ⟨⟨∅, isQuasiFilter_empty.1, isQuasiFilter_empty.2⟩⟩
instance instInhabited : Inhabited (QuasiFilter P) := ⟨⊥⟩
instance instMin : Min (QuasiFilter P) :=
  ⟨fun F G ↦ ofIsQuasiFilter ((F : Set P) ∩ G) (F.isQuasiFilter.inter G.isQuasiFilter)⟩
instance instInfSet : InfSet (QuasiFilter P) :=
  ⟨fun S ↦ ofIsQuasiFilter (⋂ F ∈ S, (F : Set P))
    (IsQuasiFilter.iInter fun F ↦ IsQuasiFilter.iInter fun _ ↦ F.isQuasiFilter)⟩

@[simp] theorem coe_top : ((⊤ : QuasiFilter P) : Set P) = Set.univ := rfl
@[simp] theorem coe_bot : ((⊥ : QuasiFilter P) : Set P) = ∅ := rfl
@[simp] theorem coe_inf (F G : QuasiFilter P) :
    ((F ⊓ G : QuasiFilter P) : Set P) = (F : Set P) ∩ G := rfl
/-- The underlying set of `sInf S` in `QuasiFilter P` is `⋂ F ∈ S, (F : Set P)`. -/
@[simp] theorem coe_sInf (S : Set (QuasiFilter P)) :
    ((sInf S : QuasiFilter P) : Set P) = ⋂ F ∈ S, (F : Set P) := rfl
@[simp] theorem mem_top (x : P) : x ∈ (⊤ : QuasiFilter P) := Set.mem_univ x
@[simp] theorem notMem_bot (x : P) : x ∉ (⊥ : QuasiFilter P) := id
@[simp] theorem mem_inf {F G : QuasiFilter P} {x : P} : x ∈ F ⊓ G ↔ x ∈ F ∧ x ∈ G := Iff.rfl
@[simp] theorem mem_sInf {S : Set (QuasiFilter P)} {x : P} : x ∈ sInf S ↔ ∀ F ∈ S, x ∈ F := by
  change x ∈ (⋂ F ∈ S, (F : Set P)) ↔ ∀ F ∈ S, x ∈ F; simp only [Set.mem_iInter, SetLike.mem_coe]

/-- The quasi-filter `[A)` generated by a subset `A ⊆ P`, defined as the intersection of all
quasi-filters containing `A`. -/
def span (A : Set P) : QuasiFilter P := sInf {F : QuasiFilter P | A ⊆ F}
theorem span_def (A : Set P) : span A = sInf {F : QuasiFilter P | A ⊆ F} := rfl
@[simp, grind =] theorem mem_span_iff {A : Set P} {x : P} :
    x ∈ span A ↔ ∀ F : QuasiFilter P, A ⊆ F → x ∈ F := by rw [span_def, mem_sInf]; rfl
/-- Every subset `A` is contained in `span A`. -/
theorem subset_span (A : Set P) : A ⊆ (span A : Set P) :=
  fun _ ha ↦ mem_span_iff.mpr fun _ hF ↦ hF ha
@[simp, grind =] theorem span_le {A : Set P} {F : QuasiFilter P} : span A ≤ F ↔ A ⊆ F :=
  ⟨fun h ↦ (subset_span A).trans h, fun hA _ hx ↦ mem_span_iff.mp hx F hA⟩
/-- `span A` is the least quasi-filter (under inclusion) containing `A`. -/
theorem isLeast_span (A : Set P) : IsLeast {F : QuasiFilter P | A ⊆ F} (span A) :=
  ⟨subset_span A, fun _ hF ↦ span_le.mpr hF⟩
/-- Monotonicity of `QuasiFilter.span`. -/
theorem span_mono {A B : Set P} (hAB : A ⊆ B) : span A ≤ span B :=
  span_le.mpr (hAB.trans (subset_span B))
@[simp] theorem span_coe (F : QuasiFilter P) : span (F : Set P) = F :=
  le_antisymm (span_le.mpr Set.Subset.rfl) (subset_span (F : Set P))
@[simp] theorem span_empty : span (∅ : Set P) = ⊥ :=
  le_antisymm (span_le.mpr (Set.empty_subset _)) (Set.empty_subset _)
@[simp] theorem span_univ : span (Set.univ : Set P) = ⊤ :=
  le_antisymm (Set.subset_univ _) (subset_span _)

/-- Galois insertion between `QuasiFilter.span` and the carrier coercion `SetLike.coe`. -/
def gi : GaloisInsertion (span (P := P)) SetLike.coe where
  choice A hA := ofIsQuasiFilter A (by
    have heq : (span A : Set P) = A := Set.Subset.antisymm hA (subset_span A)
    exact heq ▸ (span A).isQuasiFilter)
  gc _ _ := span_le
  le_l_u _ := subset_span _
  choice_eq A hA := SetLike.coe_injective (Set.Subset.antisymm hA (subset_span A)).symm

instance instMax : Max (QuasiFilter P) := ⟨fun F G ↦ span ((F : Set P) ∪ G)⟩
instance instSupSet : SupSet (QuasiFilter P) := ⟨fun S ↦ span (⋃ F ∈ S, (F : Set P))⟩
theorem sup_eq_span_union (F G : QuasiFilter P) : F ⊔ G = span ((F : Set P) ∪ G) := rfl
/-- Arbitrary supremum in `QuasiFilter P` under inclusion equals
`QuasiFilter.span (⋃ F ∈ S, (F : Set P))`. -/
theorem sSup_eq_span_sUnion (S : Set (QuasiFilter P)) :
    sSup S = span (⋃ F ∈ S, (F : Set P)) := rfl

end QuasiFilter

/-- The collection `QuasiFilter P` of all filters of `P` forms a complete lattice under subset
inclusion. -/
instance instCompleteLatticeQuasiFilter : CompleteLattice (QuasiFilter P) where
  __ := instPartialOrderQuasiFilter
  sup := (· ⊔ ·); inf := (· ⊓ ·); sSup := sSup; sInf := sInf; top := ⊤; bot := ⊥
  le_sup_left F G := Set.subset_union_left.trans (QuasiFilter.subset_span ((F : Set P) ∪ G))
  le_sup_right F G := Set.subset_union_right.trans (QuasiFilter.subset_span ((F : Set P) ∪ G))
  sup_le _ _ _ hFH hGH := QuasiFilter.span_le.mpr (Set.union_subset hFH hGH)
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ hFG hFH _ hx := ⟨hFG hx, hFH hx⟩
  isLUB_sSup S :=
    ⟨fun F hF _ hx ↦ QuasiFilter.subset_span _
        (by simp only [Set.mem_iUnion, exists_prop]; exact ⟨F, hF, hx⟩),
      fun _ hG ↦ QuasiFilter.span_le.mpr fun _ hx ↦ by
        simp only [Set.mem_iUnion, exists_prop] at hx; obtain ⟨F, hF, hxF⟩ := hx; exact hG hF hxF⟩
  isGLB_sInf S :=
    ⟨fun F hF _ hx ↦ QuasiFilter.mem_sInf.mp hx F hF,
      fun _ hG _ hx ↦ QuasiFilter.mem_sInf.mpr fun F hF ↦ hG hF hx⟩
  le_top _ _ _ := Set.mem_univ _
  bot_le _ _ hx := False.elim hx

/-- Under the inverse-inclusion partial order (`OrderDual.toDual F₁ ≤ OrderDual.toDual F₂ ↔
(F₂ : Set P) ⊆ F₁`), the collection `(QuasiFilter P)ᵒᵈ` of filters of `P` forms a complete
lattice. -/
instance instCompleteLatticeOrderDualQuasiFilter : CompleteLattice (QuasiFilter P)ᵒᵈ :=
  OrderDual.instCompleteLattice

namespace QuasiFilter

/-- In `(QuasiFilter P)ᵒᵈ`, the order relation is inverse subset inclusion:
`OrderDual.toDual F₁ ≤ OrderDual.toDual F₂ ↔ (F₂ : Set P) ⊆ F₁`. -/
theorem dual_le_iff {F₁ F₂ : QuasiFilter P} :
    OrderDual.toDual F₁ ≤ OrderDual.toDual F₂ ↔ (F₂ : Set P) ⊆ F₁ := Iff.rfl

/-- In the inverse-inclusion complete lattice `(QuasiFilter P)ᵒᵈ`, the supremum `sSup S` has
underlying set equal to the intersection `⋂ F ∈ S, (OrderDual.ofDual F : Set P)`. -/
theorem coe_ofDual_sSup (S : Set (QuasiFilter P)ᵒᵈ) :
    ((OrderDual.ofDual (sSup S) : QuasiFilter P) : Set P) =
      ⋂ F ∈ S, ((OrderDual.ofDual F : QuasiFilter P) : Set P) := by
  rw [ofDual_sSup, coe_sInf]; ext x; simp only [Set.mem_iInter, Set.mem_preimage]
  exact ⟨fun h F hF ↦ h (OrderDual.ofDual F) hF, fun h G hG ↦ h (OrderDual.toDual G) hG⟩

/-- In the inverse-inclusion complete lattice `(QuasiFilter P)ᵒᵈ`, the infimum `sInf S` is the
generated filter `[⋃ F ∈ S, F)`. -/
theorem ofDual_sInf_eq_span_sUnion (S : Set (QuasiFilter P)ᵒᵈ) :
    OrderDual.ofDual (sInf S) =
      span (⋃ F ∈ S, ((OrderDual.ofDual F : QuasiFilter P) : Set P)) := by
  have hset : (⋃ G ∈ OrderDual.toDual ⁻¹' S, (G : Set P)) =
      ⋃ F ∈ S, ((OrderDual.ofDual F : QuasiFilter P) : Set P) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
    exact ⟨fun ⟨G, hG, hx⟩ ↦ ⟨OrderDual.toDual G, hG, hx⟩,
      fun ⟨F, hF, hx⟩ ↦ ⟨OrderDual.ofDual F, hF, hx⟩⟩
  rw [ofDual_sInf, sSup_eq_span_sUnion, hset]

end QuasiFilter

end QuasiFilterAPI

/-! ### Concrete nontrivial ideals, filters, and sub-quasi-lattices on `Fig1Poset` -/

section Fig1Examples

/-- Concrete two-element quasi-ideal `{zero, x}` of `Fig1Poset`. -/
def fig1IdealX : QuasiIdeal Fig1Poset where
  carrier := {.zero, .x}
  qJoin_subset' := by
    intro a b ha hb u hu
    have htot : a ≤ b ∨ b ≤ a := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    rcases htot with hab | hba
    · rw [qJoin_singleton_of_le hab] at hu; exact Set.mem_singleton_iff.mp hu ▸ hb
    · rw [qJoin_singleton_of_ge hba] at hu; exact Set.mem_singleton_iff.mp hu ▸ ha
  mem_of_le' := by intro a b ha hba; rcases ha with rfl | rfl <;> cases b <;> revert hba <;> decide

/-- Concrete three-element quasi-filter `{yz, x_yz, xy_z}` of `Fig1Poset`. -/
def fig1FilterYz : QuasiFilter Fig1Poset where
  carrier := {.yz, .x_yz, .xy_z}
  qMeet_subset' := by
    intro a b ha hb l hl
    have htot : a ≤ b ∨ b ≤ a := by
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
    rcases htot with hab | hba
    · rw [qMeet_singleton_of_le hab] at hl; exact Set.mem_singleton_iff.mp hl ▸ ha
    · rw [qMeet_singleton_of_ge hba] at hl; exact Set.mem_singleton_iff.mp hl ▸ hb
  mem_of_le' := by
    intro a b ha hab; rcases ha with rfl | rfl | rfl <;> cases b <;> revert hab <;> decide

/-- In `Fig1Poset`, the generated quasi-ideal `({x}]` equals `{zero, x}`. -/
theorem fig1_quasiIdeal_span_x :
    (QuasiIdeal.span {Fig1Poset.x} : Set Fig1Poset) = {Fig1Poset.zero, Fig1Poset.x} := by
  change (QuasiIdeal.span {Fig1Poset.x} : Set Fig1Poset) = (fig1IdealX : Set Fig1Poset)
  refine congrArg SetLike.coe (le_antisymm
    (QuasiIdeal.span_le.mpr (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))) ?_)
  intro u hu
  have hx : Fig1Poset.x ∈ QuasiIdeal.span {Fig1Poset.x} :=
    QuasiIdeal.subset_span {Fig1Poset.x} (Set.mem_singleton _)
  rcases hu with rfl | rfl
  · exact (QuasiIdeal.span {Fig1Poset.x}).mem_of_le hx (by decide)
  · exact hx

/-- The generated quasi-ideal `({x}]` in `Fig1Poset` is strictly between `⊥` and `⊤`. -/
theorem fig1_quasiIdeal_span_x_nontrivial :
    ⊥ < QuasiIdeal.span {Fig1Poset.x} ∧ QuasiIdeal.span {Fig1Poset.x} < ⊤ := by
  refine ⟨lt_of_le_of_ne bot_le fun h ↦ ?_, lt_of_le_of_ne le_top fun h ↦ ?_⟩
  · have hx := QuasiIdeal.subset_span {Fig1Poset.x} (Set.mem_singleton _)
    rw [← h] at hx; exact hx
  · have hy : Fig1Poset.y ∈ (QuasiIdeal.span {Fig1Poset.x} : Set Fig1Poset) := by
      rw [h]; exact Set.mem_univ _
    rw [fig1_quasiIdeal_span_x] at hy; revert hy; decide

/-- In `Fig1Poset`, the generated quasi-filter `[{yz})` equals `{yz, x_yz, xy_z}`. -/
theorem fig1_quasiFilter_span_yz :
    (QuasiFilter.span {Fig1Poset.yz} : Set Fig1Poset) =
      {Fig1Poset.yz, Fig1Poset.x_yz, Fig1Poset.xy_z} := by
  change (QuasiFilter.span {Fig1Poset.yz} : Set Fig1Poset) = (fig1FilterYz : Set Fig1Poset)
  refine congrArg SetLike.coe (le_antisymm
    (QuasiFilter.span_le.mpr (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))) ?_)
  intro u hu
  have hyz : Fig1Poset.yz ∈ QuasiFilter.span {Fig1Poset.yz} :=
    QuasiFilter.subset_span {Fig1Poset.yz} (Set.mem_singleton _)
  rcases hu with rfl | rfl | rfl
  · exact hyz
  · exact (QuasiFilter.span {Fig1Poset.yz}).mem_of_le hyz (by decide)
  · exact (QuasiFilter.span {Fig1Poset.yz}).mem_of_le hyz (by decide)

/-- The generated quasi-filter `[{yz})` in `Fig1Poset` is strictly between `⊥` and `⊤`. -/
theorem fig1_quasiFilter_span_yz_nontrivial :
    ⊥ < QuasiFilter.span {Fig1Poset.yz} ∧ QuasiFilter.span {Fig1Poset.yz} < ⊤ := by
  refine ⟨lt_of_le_of_ne bot_le fun h ↦ ?_, lt_of_le_of_ne le_top fun h ↦ ?_⟩
  · have hyz := QuasiFilter.subset_span {Fig1Poset.yz} (Set.mem_singleton _)
    rw [← h] at hyz; exact hyz
  · have hx : Fig1Poset.x ∈ (QuasiFilter.span {Fig1Poset.yz} : Set Fig1Poset) := by
      rw [h]; exact Set.mem_univ _
    rw [fig1_quasiFilter_span_yz] at hx; revert hx; decide

end Fig1Examples

end Papers.arxiv_1905_04834

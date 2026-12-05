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

public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Order.Sublattice
public import Papers.arxiv_1905_04834.Defs

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Card

/-!
# Congruence Relations and the Fundamental Homomorphism Theorem for Quasi-Lattices

This module formalizes congruence relations, quasi-lattice homomorphisms, the star condition for
equivalence relations, and the fundamental homomorphism theorem reducing quasi-lattices to lattices
from Section 4 of C. Ganesa Moorthy and SG. Karpagavalli, *"Reduction of Quasi-Lattices to
Lattices"* (`arXiv:1905.04834v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1905_04834.equivClass`, `Papers.arxiv_1905_04834.SetRel`:
  equivalence classes `[z]` and setwise equivalence `A ≡ B (mod θ)`.
* `Papers.arxiv_1905_04834.IsQuasiCongruence`, `Papers.arxiv_1905_04834.QuasiCongruence`:
  congruences on a quasi-lattice, `instCompleteLatticeQuasiCongruence`, `quasiCongruenceSublattice`,
  and `subsingleton_quasiCongruence_fig1Poset`.
* `Papers.arxiv_1905_04834.IsQuasiCongruence.rel_of_mem_qMeet_mem_qJoin_Icc`,
  `Papers.arxiv_1905_04834.IsQuasiCongruence.rel_of_le_of_le`:
  order-convexity of congruence classes.
* `Papers.arxiv_1905_04834.IsQLatticeHom`, `Papers.arxiv_1905_04834.QLatticeHom`,
  `Papers.arxiv_1905_04834.IsStarCondition`:
  quasi-lattice homomorphisms and the star condition on equivalence relations.
* `Papers.arxiv_1905_04834.instPartialOrderQuotient`,
  `Papers.arxiv_1905_04834.QuasiCongruence.isLatticeOrder_quotient`,
  `Papers.arxiv_1905_04834.QuasiCongruence.quotientLattice`,
  `Papers.arxiv_1905_04834.QuasiCongruence.isQLatticeHom_mk`:
  quotient poset, quotient lattice, and quotient quasi-lattice homomorphism.
* `Papers.arxiv_1905_04834.classes_ker_eq_range_preimage`,
  `Papers.arxiv_1905_04834.isPartition_preimage_of_surjective`,
  `Papers.arxiv_1905_04834.isQuasiCongruence_ker`,
  `Papers.arxiv_1905_04834.quotientKerOrderIso`,
  `Papers.arxiv_1905_04834.isStarCondition_ker_of_wellFounded`,
  `Papers.arxiv_1905_04834.isStarCondition_ker_of_finite`,
  `Papers.arxiv_1905_04834.fundamental_homomorphism_converse_of_wellFounded`:
  converse half of the fundamental homomorphism theorem and benchmark on
  `(Bool × Bool) × Fig1Poset`.

## Source correspondence

* Section 4, Definition 4.1 (`main.tex`, lines 169–174): `equivClass`, `SetRel`,
  `IsQuasiCongruence`, `QuasiCongruence`, `instCompleteLatticeQuasiCongruence`,
  `quasiCongruenceSublattice`.
* Section 4, Lemma 4.2 (`main.tex`, lines 175–179):
  `IsQuasiCongruence.rel_of_mem_qMeet_mem_qJoin_Icc`,
  `QuasiCongruence.rel_of_mem_qMeet_mem_qJoin_Icc`, `IsQuasiCongruence.rel_of_le_of_le`.
* Section 4, Definition 4.3 (`main.tex`, lines 180–181): `IsQLatticeHom`, `QLatticeHom`,
  `IsQLatticeHom.monotone`.
* Section 4, Definition 4.4 (`main.tex`, lines 182–187): `IsStarCondition`.
* Section 4, Theorem 4.5, First Part (`main.tex`, lines 189–197): `QuasiCongruence.Quotient`,
  `QuasiCongruence.mk`, `instPartialOrderQuotient`, `QuasiCongruence.isGLB_mk_of_mem_qMeet`,
  `QuasiCongruence.isLUB_mk_of_mem_qJoin`, `QuasiCongruence.isLatticeOrder_quotient`,
  `QuasiCongruence.quotientLattice`, `QuasiCongruence.isQLatticeHom_mk`.
* Section 4, Theorem 4.5, Second Part (`main.tex`, lines 189, 198–199):
  `classes_ker_eq_range_preimage`, `isPartition_preimage_of_surjective`, `isQuasiCongruence_ker`,
  `kerQuasiCongruence`, `quotientKerOrderIso`, `isStarCondition_ker_of_wellFounded`,
  `isStarCondition_ker_of_finite`, `fundamental_homomorphism_converse_of_wellFounded`,
  `fundamental_homomorphism_converse_of_finite`.

## Formalization Notes

* In Section 4, Definition 4.1(ii) (`main.tex`, line 172), *"to each `b ∈ B`, there is an `a ∈ B`
  such that `a ≡ b (mod θ)`"* is a minor typographical slip for `a ∈ A`, symmetric to clause (i);
  `SetRel` formalizes `a ∈ A`.
* In Section 4, Theorem 4.5, Second Part (`main.tex`, lines 189, 198–199), the fiber partition,
  kernel congruence, and quotient order isomorphism hold unconditionally for every quasi-lattice
  `P`, whereas obtaining a minimal upper bound in `{a₂} ∨ {b₂}` below `d₁` (and dually in
  `{a₂} ∧ {b₂}` above `d₁`) requires well-foundedness of `<` and `>` on `P`
  (`isStarCondition_ker_of_wellFounded`, `isStarCondition_ker_of_finite`); see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_1905_04834

/-! ### Equivalence classes and setwise lift of an equivalence relation -/

/-- The equivalence class `[z]` of `z : P` determined by an equivalence relation `θ`. -/
def equivClass {P : Type*} (θ : Setoid P) (z : P) : Set P := {w | θ w z}

theorem equivClass_def {P : Type*} (θ : Setoid P) (z : P) : equivClass θ z = {w | θ w z} := rfl

@[simp, grind =]
theorem mem_equivClass {P : Type*} {θ : Setoid P} {z w : P} : w ∈ equivClass θ z ↔ θ w z := Iff.rfl

/-- Every element belongs to its own equivalence class. -/
theorem self_mem_equivClass {P : Type*} (θ : Setoid P) (z : P) : z ∈ equivClass θ z := θ.refl' z

/-- Two elements determine the same equivalence class if and only if they are related by `θ`. -/
theorem equivClass_eq_iff {P : Type*} {θ : Setoid P} {x y : P} :
    equivClass θ x = equivClass θ y ↔ θ x y := by
  refine ⟨fun h ↦ mem_equivClass.mp (h ▸ self_mem_equivClass θ x), fun hxy ↦ ?_⟩
  ext w; simp only [mem_equivClass]
  exact ⟨fun hwx ↦ θ.trans' hwx hxy, fun hwy ↦ θ.trans' hwy (θ.symm' hxy)⟩

/-- Every equivalence class `equivClass θ z` belongs to `θ.classes`. -/
theorem equivClass_mem_classes {P : Type*} (θ : Setoid P) (z : P) :
    equivClass θ z ∈ θ.classes := θ.mem_classes z

/-- Setwise equivalence `A ≡ B (mod θ)` of subsets `A, B ⊆ P`: every element of `A` is related by
`θ` to some element of `B`, and every element of `B` is related by `θ` to some element of `A`. -/
def SetRel {P : Type*} (θ : Setoid P) (A B : Set P) : Prop :=
  (∀ a ∈ A, ∃ b ∈ B, θ a b) ∧ (∀ b ∈ B, ∃ a ∈ A, θ a b)

theorem setRel_def {P : Type*} (θ : Setoid P) (A B : Set P) :
    SetRel θ A B = ((∀ a ∈ A, ∃ b ∈ B, θ a b) ∧ (∀ b ∈ B, ∃ a ∈ A, θ a b)) := rfl

/-- Reflexivity of setwise equivalence `SetRel θ`. -/
theorem SetRel.refl {P : Type*} (θ : Setoid P) (A : Set P) : SetRel θ A A :=
  ⟨fun a ha ↦ ⟨a, ha, θ.refl' a⟩, fun a ha ↦ ⟨a, ha, θ.refl' a⟩⟩

/-- Symmetry of setwise equivalence `SetRel θ`. -/
theorem SetRel.symm {P : Type*} {θ : Setoid P} {A B : Set P} (h : SetRel θ A B) :
    SetRel θ B A :=
  ⟨fun b hb ↦ let ⟨a, ha, hab⟩ := h.2 b hb; ⟨a, ha, θ.symm' hab⟩,
    fun a ha ↦ let ⟨b, hb, hab⟩ := h.1 a ha; ⟨b, hb, θ.symm' hab⟩⟩

/-- Transitivity of setwise equivalence `SetRel θ`. -/
theorem SetRel.trans {P : Type*} {θ : Setoid P} {A B C : Set P}
    (hAB : SetRel θ A B) (hBC : SetRel θ B C) : SetRel θ A C := by
  refine ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨b, hb, hab⟩ := hAB.1 a ha; obtain ⟨c, hc, hbc⟩ := hBC.1 b hb
    exact ⟨c, hc, θ.trans' hab hbc⟩
  · obtain ⟨b, hb, hbc⟩ := hBC.2 c hc; obtain ⟨a, ha, hab⟩ := hAB.2 b hb
    exact ⟨a, ha, θ.trans' hab hbc⟩

/-- Setwise equivalence of singleton sets reduces to the underlying relation `θ`. -/
@[simp] theorem setRel_singleton_singleton {P : Type*} {θ : Setoid P} {x y : P} :
    SetRel θ {x} {y} ↔ θ x y := by
  simp only [setRel_def, Set.mem_singleton_iff, exists_eq_left, forall_eq, and_self]

/-! ### Quasi-congruences and the complete lattice of congruences -/

section QuasiCongruence

variable {P : Type*}

/-- An equivalence relation `θ` on a partially ordered set `P` is a quasi-congruence if pairwise
setwise quasi-meets and quasi-joins respect `SetRel θ` and every pairwise quasi-meet `{x} ∧ {y}`
and pairwise quasi-join `{x} ∨ {y}` is contained in a single `θ`-equivalence class. -/
def IsQuasiCongruence [PartialOrder P] (θ : Setoid P) : Prop :=
  (∀ ⦃x₁ x₂ y₁ y₂ : P⦄, θ x₁ x₂ → θ y₁ y₂ →
    SetRel θ (qMeet {x₁} {y₁}) (qMeet {x₂} {y₂}) ∧
      SetRel θ (qJoin {x₁} {y₁}) (qJoin {x₂} {y₂})) ∧
  (∀ ⦃x y z : P⦄, z ∈ qMeet {x} {y} → qMeet {x} {y} ⊆ equivClass θ z) ∧
  (∀ ⦃x y z : P⦄, z ∈ qJoin {x} {y} → qJoin {x} {y} ⊆ equivClass θ z)

theorem isQuasiCongruence_def [PartialOrder P] (θ : Setoid P) :
    IsQuasiCongruence θ =
      ((∀ ⦃x₁ x₂ y₁ y₂ : P⦄, θ x₁ x₂ → θ y₁ y₂ →
        SetRel θ (qMeet {x₁} {y₁}) (qMeet {x₂} {y₂}) ∧
          SetRel θ (qJoin {x₁} {y₁}) (qJoin {x₂} {y₂})) ∧
      (∀ ⦃x y z : P⦄, z ∈ qMeet {x} {y} → qMeet {x} {y} ⊆ equivClass θ z) ∧
      (∀ ⦃x y z : P⦄, z ∈ qJoin {x} {y} → qJoin {x} {y} ⊆ equivClass θ z)) := rfl

theorem isQuasiCongruence_iff [PartialOrder P] {θ : Setoid P} :
    IsQuasiCongruence θ ↔
      (∀ ⦃x₁ x₂ y₁ y₂ : P⦄, θ x₁ x₂ → θ y₁ y₂ →
        SetRel θ (qMeet {x₁} {y₁}) (qMeet {x₂} {y₂}) ∧
          SetRel θ (qJoin {x₁} {y₁}) (qJoin {x₂} {y₂})) ∧
      (∀ ⦃x y z : P⦄, z ∈ qMeet {x} {y} → qMeet {x} {y} ⊆ equivClass θ z) ∧
      (∀ ⦃x y z : P⦄, z ∈ qJoin {x} {y} → qJoin {x} {y} ⊆ equivClass θ z) := Iff.rfl

/-- Under a quasi-congruence `θ`, any element of `qMeet {x₁} {y₁}` is `θ`-equivalent to any element
of `qMeet {x₂} {y₂}` whenever `θ x₁ x₂` and `θ y₁ y₂`. -/
theorem IsQuasiCongruence.rel_of_mem_qMeet [PartialOrder P] {θ : Setoid P}
    (hθ : IsQuasiCongruence θ) {x₁ x₂ y₁ y₂ a b : P}
    (hx : θ x₁ x₂) (hy : θ y₁ y₂) (ha : a ∈ qMeet {x₁} {y₁}) (hb : b ∈ qMeet {x₂} {y₂}) :
    θ a b := by
  obtain ⟨b', hb', hab'⟩ := (hθ.1 hx hy).1.1 a ha
  exact θ.trans' hab' (mem_equivClass.mp (hθ.2.1 hb hb'))

/-- Under a quasi-congruence `θ`, any element of `qJoin {x₁} {y₁}` is `θ`-equivalent to any element
of `qJoin {x₂} {y₂}` whenever `θ x₁ x₂` and `θ y₁ y₂`. -/
theorem IsQuasiCongruence.rel_of_mem_qJoin [PartialOrder P] {θ : Setoid P}
    (hθ : IsQuasiCongruence θ) {x₁ x₂ y₁ y₂ a b : P}
    (hx : θ x₁ x₂) (hy : θ y₁ y₂) (ha : a ∈ qJoin {x₁} {y₁}) (hb : b ∈ qJoin {x₂} {y₂}) :
    θ a b := by
  obtain ⟨b', hb', hab'⟩ := (hθ.1 hx hy).2.1 a ha
  exact θ.trans' hab' (mem_equivClass.mp (hθ.2.2 hb hb'))

/-- In a quasi-lattice, `IsQuasiCongruence θ` is equivalent to pairwise `θ`-compatibility on all
members of `qMeet` and `qJoin` of congruent singletons. -/
theorem isQuasiCongruence_iff_rel_of_mem [PartialOrder P] [IsQuasiLattice P] {θ : Setoid P} :
    IsQuasiCongruence θ ↔
      (∀ ⦃x₁ x₂ y₁ y₂ a b : P⦄, θ x₁ x₂ → θ y₁ y₂ →
        a ∈ qMeet {x₁} {y₁} → b ∈ qMeet {x₂} {y₂} → θ a b) ∧
      (∀ ⦃x₁ x₂ y₁ y₂ a b : P⦄, θ x₁ x₂ → θ y₁ y₂ →
        a ∈ qJoin {x₁} {y₁} → b ∈ qJoin {x₂} {y₂} → θ a b) := by
  refine ⟨fun hθ ↦ ⟨fun _ _ _ _ _ _ ↦ hθ.rel_of_mem_qMeet,
    fun _ _ _ _ _ _ ↦ hθ.rel_of_mem_qJoin⟩, fun ⟨hMeet, hJoin⟩ ↦ ?_⟩
  refine ⟨fun x₁ x₂ y₁ y₂ hx hy ↦ ⟨?_, ?_⟩,
    fun x y z hz w hw ↦ hMeet (θ.refl' x) (θ.refl' y) hw hz,
    fun x y z hz w hw ↦ hJoin (θ.refl' x) (θ.refl' y) hw hz⟩
  · exact ⟨fun a ha ↦ let ⟨b, hb⟩ := qMeet_singleton_nonempty x₂ y₂; ⟨b, hb, hMeet hx hy ha hb⟩,
      fun b hb ↦ let ⟨a, ha⟩ := qMeet_singleton_nonempty x₁ y₁; ⟨a, ha, hMeet hx hy ha hb⟩⟩
  · exact ⟨fun a ha ↦ let ⟨b, hb⟩ := qJoin_singleton_nonempty x₂ y₂; ⟨b, hb, hJoin hx hy ha hb⟩,
      fun b hb ↦ let ⟨a, ha⟩ := qJoin_singleton_nonempty x₁ y₁; ⟨a, ha, hJoin hx hy ha hb⟩⟩

/-- Bundled congruence relation on a partially ordered set `P`. -/
structure QuasiCongruence (P : Type*) [PartialOrder P] where
  /-- Construct a bundled `QuasiCongruence` from a `Setoid` and an `IsQuasiCongruence` proof. -/
  ofSetoid ::
  /-- The underlying equivalence relation on `P`. -/
  toSetoid : Setoid P
  /-- Proof that `toSetoid` satisfies the quasi-congruence axioms. -/
  isQuasiCongruence' : IsQuasiCongruence toSetoid

namespace QuasiCongruence

variable [PartialOrder P]

/-- `FunLike` coercion interpreting a bundled `QuasiCongruence` as a binary relation on `P`. -/
instance instFunLike : FunLike (QuasiCongruence P) P (P → Prop) where
  coe c := ⇑c.toSetoid
  coe_injective := by rintro ⟨s₁, _⟩ ⟨s₂, _⟩ h; congr 1; exact Setoid.eq_iff_rel_eq.mpr h

@[simp, grind =]
theorem apply_iff {c : QuasiCongruence P} {x y : P} : c x y ↔ c.toSetoid x y := Iff.rfl

@[simp]
theorem coe_ofSetoid (θ : Setoid P) (hθ : IsQuasiCongruence θ) : ⇑(ofSetoid θ hθ) = ⇑θ := rfl

/-- Injectivity of `QuasiCongruence.toSetoid`. -/
theorem toSetoid_injective : Function.Injective (toSetoid (P := P)) := by
  rintro ⟨s₁, _⟩ ⟨s₂, _⟩ rfl; rfl

/-- Two bundled quasi-congruences are equal iff they relate the same pairs of elements. -/
@[ext] theorem ext {c₁ c₂ : QuasiCongruence P} (h : ∀ x y : P, c₁ x y ↔ c₂ x y) : c₁ = c₂ :=
  toSetoid_injective (Setoid.ext h)

/-- The underlying `Setoid` of a `QuasiCongruence` satisfies `IsQuasiCongruence`. -/
theorem isQuasiCongruence (c : QuasiCongruence P) : IsQuasiCongruence c.toSetoid :=
  c.isQuasiCongruence'

/-- Reflexivity of a bundled `QuasiCongruence`. -/
@[refl] theorem refl (c : QuasiCongruence P) (x : P) : c x x := c.toSetoid.refl' x

/-- Symmetry of a bundled `QuasiCongruence`. -/
@[symm] theorem symm {c : QuasiCongruence P} {x y : P} (h : c x y) : c y x := c.toSetoid.symm' h

/-- Transitivity of a bundled `QuasiCongruence`. -/
@[trans] theorem trans {c : QuasiCongruence P} {x y z : P} (hxy : c x y) (hyz : c y z) : c x z :=
  c.toSetoid.trans' hxy hyz

/-- Pointwise `qMeet` compatibility for a bundled `QuasiCongruence`. -/
theorem rel_of_mem_qMeet (c : QuasiCongruence P) {x₁ x₂ y₁ y₂ a b : P}
    (hx : c x₁ x₂) (hy : c y₁ y₂) (ha : a ∈ qMeet {x₁} {y₁}) (hb : b ∈ qMeet {x₂} {y₂}) : c a b :=
  c.isQuasiCongruence.rel_of_mem_qMeet hx hy ha hb

/-- Pointwise `qJoin` compatibility for a bundled `QuasiCongruence`. -/
theorem rel_of_mem_qJoin (c : QuasiCongruence P) {x₁ x₂ y₁ y₂ a b : P}
    (hx : c x₁ x₂) (hy : c y₁ y₂) (ha : a ∈ qJoin {x₁} {y₁}) (hb : b ∈ qJoin {x₂} {y₂}) : c a b :=
  c.isQuasiCongruence.rel_of_mem_qJoin hx hy ha hb

/-- Refinement partial order on `QuasiCongruence P`, induced by `Setoid P`. -/
instance instPartialOrder : PartialOrder (QuasiCongruence P) where
  le c₁ c₂ := c₁.toSetoid ≤ c₂.toSetoid
  le_refl c := by exact le_refl c.toSetoid
  le_trans _ _ _ h₁₂ h₂₃ := by exact le_trans h₁₂ h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := by exact toSetoid_injective (le_antisymm h₁₂ h₂₁)

theorem le_def {c₁ c₂ : QuasiCongruence P} : c₁ ≤ c₂ ↔ c₁.toSetoid ≤ c₂.toSetoid := Iff.rfl

@[simp] theorem toSetoid_le_toSetoid {c₁ c₂ : QuasiCongruence P} :
    c₁.toSetoid ≤ c₂.toSetoid ↔ c₁ ≤ c₂ := Iff.rfl

theorem le_iff {c₁ c₂ : QuasiCongruence P} : c₁ ≤ c₂ ↔ ∀ ⦃x y : P⦄, c₁ x y → c₂ x y := Iff.rfl

end QuasiCongruence

section CongruenceLattice

variable [PartialOrder P] [IsQuasiLattice P]

/-- The indiscrete equivalence relation `⊤ : Setoid P` is a quasi-congruence on any
quasi-lattice. -/
theorem isQuasiCongruence_top : IsQuasiCongruence (⊤ : Setoid P) :=
  isQuasiCongruence_iff_rel_of_mem.mpr ⟨fun _ _ _ _ _ _ _ _ _ _ ↦ trivial,
    fun _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩

/-- Arbitrary infima in `Setoid P` of quasi-congruences are quasi-congruences. -/
theorem IsQuasiCongruence.sInf {S : Set (Setoid P)} (hS : ∀ θ ∈ S, IsQuasiCongruence θ) :
    IsQuasiCongruence (sInf S) :=
  isQuasiCongruence_iff_rel_of_mem.mpr
    ⟨fun _ _ _ _ _ _ hx hy ha hb θ hθ ↦ (hS θ hθ).rel_of_mem_qMeet (hx θ hθ) (hy θ hθ) ha hb,
      fun _ _ _ _ _ _ hx hy ha hb θ hθ ↦ (hS θ hθ).rel_of_mem_qJoin (hx θ hθ) (hy θ hθ) ha hb⟩

/-- Binary infima in `Setoid P` of quasi-congruences are quasi-congruences. -/
theorem IsQuasiCongruence.inf {θ₁ θ₂ : Setoid P}
    (h₁ : IsQuasiCongruence θ₁) (h₂ : IsQuasiCongruence θ₂) :
    IsQuasiCongruence (θ₁ ⊓ θ₂) :=
  isQuasiCongruence_iff_rel_of_mem.mpr
    ⟨fun _ _ _ _ _ _ hx hy ha hb ↦
      ⟨h₁.rel_of_mem_qMeet hx.1 hy.1 ha hb, h₂.rel_of_mem_qMeet hx.2 hy.2 ha hb⟩,
      fun _ _ _ _ _ _ hx hy ha hb ↦
      ⟨h₁.rel_of_mem_qJoin hx.1 hy.1 ha hb, h₂.rel_of_mem_qJoin hx.2 hy.2 ha hb⟩⟩

private theorem qMeet_rel_sup_left {θ₁ θ₂ : Setoid P}
    (h₁ : IsQuasiCongruence θ₁) (h₂ : IsQuasiCongruence θ₂)
    {x₁ x₂ : P} (y : P) (hx : (θ₁ ⊔ θ₂) x₁ x₂) {a b : P}
    (ha : a ∈ qMeet {x₁} {y}) (hb : b ∈ qMeet {x₂} {y}) :
    (θ₁ ⊔ θ₂) a b := by
  replace hx : Relation.EqvGen (fun u v ↦ θ₁ u v ∨ θ₂ u v) x₁ x₂ := by
    change (Relation.EqvGen.setoid fun u v ↦ θ₁ u v ∨ θ₂ u v) x₁ x₂
    rwa [← Setoid.sup_eq_eqvGen]
  induction hx generalizing a b with
  | rel u v huv =>
    rcases huv with huv | huv
    · exact (le_sup_left : θ₁ ≤ θ₁ ⊔ θ₂) (h₁.rel_of_mem_qMeet huv (θ₁.refl' y) ha hb)
    · exact (le_sup_right : θ₂ ≤ θ₁ ⊔ θ₂) (h₂.rel_of_mem_qMeet huv (θ₂.refl' y) ha hb)
  | refl u =>
    exact (le_sup_left : θ₁ ≤ θ₁ ⊔ θ₂) (h₁.rel_of_mem_qMeet (θ₁.refl' u) (θ₁.refl' y) ha hb)
  | symm _ _ _ ih => exact (θ₁ ⊔ θ₂).symm' (ih hb ha)
  | trans _ v _ _ _ ih₁ ih₂ =>
    obtain ⟨m, hm⟩ := qMeet_singleton_nonempty v y
    exact (θ₁ ⊔ θ₂).trans' (ih₁ ha hm) (ih₂ hm hb)

private theorem qJoin_rel_sup_left {θ₁ θ₂ : Setoid P}
    (h₁ : IsQuasiCongruence θ₁) (h₂ : IsQuasiCongruence θ₂)
    {x₁ x₂ : P} (y : P) (hx : (θ₁ ⊔ θ₂) x₁ x₂) {a b : P}
    (ha : a ∈ qJoin {x₁} {y}) (hb : b ∈ qJoin {x₂} {y}) :
    (θ₁ ⊔ θ₂) a b := by
  replace hx : Relation.EqvGen (fun u v ↦ θ₁ u v ∨ θ₂ u v) x₁ x₂ := by
    change (Relation.EqvGen.setoid fun u v ↦ θ₁ u v ∨ θ₂ u v) x₁ x₂
    rwa [← Setoid.sup_eq_eqvGen]
  induction hx generalizing a b with
  | rel u v huv =>
    rcases huv with huv | huv
    · exact (le_sup_left : θ₁ ≤ θ₁ ⊔ θ₂) (h₁.rel_of_mem_qJoin huv (θ₁.refl' y) ha hb)
    · exact (le_sup_right : θ₂ ≤ θ₁ ⊔ θ₂) (h₂.rel_of_mem_qJoin huv (θ₂.refl' y) ha hb)
  | refl u =>
    exact (le_sup_left : θ₁ ≤ θ₁ ⊔ θ₂) (h₁.rel_of_mem_qJoin (θ₁.refl' u) (θ₁.refl' y) ha hb)
  | symm _ _ _ ih => exact (θ₁ ⊔ θ₂).symm' (ih hb ha)
  | trans _ v _ _ _ ih₁ ih₂ =>
    obtain ⟨m, hm⟩ := qJoin_singleton_nonempty v y
    exact (θ₁ ⊔ θ₂).trans' (ih₁ ha hm) (ih₂ hm hb)

/-- Binary suprema in `Setoid P` of quasi-congruences are quasi-congruences. -/
theorem IsQuasiCongruence.sup {θ₁ θ₂ : Setoid P}
    (h₁ : IsQuasiCongruence θ₁) (h₂ : IsQuasiCongruence θ₂) :
    IsQuasiCongruence (θ₁ ⊔ θ₂) := by
  refine isQuasiCongruence_iff_rel_of_mem.mpr ⟨?_, ?_⟩
  · intro x₁ x₂ y₁ y₂ a b hx hy ha hb
    obtain ⟨m, hm⟩ := qMeet_singleton_nonempty x₂ y₁
    have ham := qMeet_rel_sup_left h₁ h₂ y₁ hx ha hm
    rw [qMeet_comm] at hm hb
    exact (θ₁ ⊔ θ₂).trans' ham (qMeet_rel_sup_left h₁ h₂ x₂ hy hm hb)
  · intro x₁ x₂ y₁ y₂ a b hx hy ha hb
    obtain ⟨m, hm⟩ := qJoin_singleton_nonempty x₂ y₁
    have ham := qJoin_rel_sup_left h₁ h₂ y₁ hx ha hm
    rw [qJoin_comm] at hm hb
    exact (θ₁ ⊔ θ₂).trans' ham (qJoin_rel_sup_left h₁ h₂ x₂ hy hm hb)

/-- Complete lattice structure on the quasi-congruences of a quasi-lattice `P` ordered by
refinement. -/
instance instCompleteLatticeQuasiCongruence : CompleteLattice (QuasiCongruence P) where
  __ := QuasiCongruence.instPartialOrder
  sInf S := ⟨sInf (QuasiCongruence.toSetoid '' S), by
    refine IsQuasiCongruence.sInf ?_; rintro _ ⟨c, _, rfl⟩; exact c.isQuasiCongruence⟩
  isGLB_sInf S := by
    refine ⟨fun c hc x y hxy ↦ Setoid.sInf_iff.mp hxy c.toSetoid ⟨c, hc, rfl⟩,
      fun c hc x y hxy ↦ Setoid.sInf_iff.mpr ?_⟩
    rintro _ ⟨d, hd, rfl⟩; exact hc hd hxy
  top := ⟨⊤, by exact isQuasiCongruence_top⟩
  le_top c := by exact (le_top : c.toSetoid ≤ ⊤)
  bot := ⟨sInf (QuasiCongruence.toSetoid '' (Set.univ : Set (QuasiCongruence P))), by
    refine IsQuasiCongruence.sInf ?_; rintro _ ⟨c, _, rfl⟩; exact c.isQuasiCongruence⟩
  bot_le c := by intro x y hxy; exact Setoid.sInf_iff.mp hxy c.toSetoid ⟨c, Set.mem_univ c, rfl⟩
  inf c₁ c₂ := ⟨c₁.toSetoid ⊓ c₂.toSetoid, by
    exact c₁.isQuasiCongruence.inf c₂.isQuasiCongruence⟩
  inf_le_left c₁ c₂ := by exact (inf_le_left : c₁.toSetoid ⊓ c₂.toSetoid ≤ c₁.toSetoid)
  inf_le_right c₁ c₂ := by exact (inf_le_right : c₁.toSetoid ⊓ c₂.toSetoid ≤ c₂.toSetoid)
  le_inf c₁ c₂ c₃ h₁ h₂ := by exact (le_inf h₁ h₂ : c₁.toSetoid ≤ c₂.toSetoid ⊓ c₃.toSetoid)
  sup c₁ c₂ := ⟨c₁.toSetoid ⊔ c₂.toSetoid, by
    exact c₁.isQuasiCongruence.sup c₂.isQuasiCongruence⟩
  le_sup_left c₁ c₂ := by exact (le_sup_left : c₁.toSetoid ≤ c₁.toSetoid ⊔ c₂.toSetoid)
  le_sup_right c₁ c₂ := by exact (le_sup_right : c₂.toSetoid ≤ c₁.toSetoid ⊔ c₂.toSetoid)
  sup_le c₁ c₂ c₃ h₁ h₂ := by exact (sup_le h₁ h₂ : c₁.toSetoid ⊔ c₂.toSetoid ≤ c₃.toSetoid)
  sSup S := ⟨sInf (QuasiCongruence.toSetoid '' {c : QuasiCongruence P | ∀ d ∈ S, d ≤ c}), by
    refine IsQuasiCongruence.sInf ?_; rintro _ ⟨c, _, rfl⟩; exact c.isQuasiCongruence⟩
  isLUB_sSup S := by
    refine ⟨fun d hd x y hxy ↦ Setoid.sInf_iff.mpr ?_,
      fun c hc x y hxy ↦ Setoid.sInf_iff.mp hxy c.toSetoid ⟨c, fun d hd ↦ hc hd, rfl⟩⟩
    rintro _ ⟨e, he, rfl⟩; exact he d hd hxy

@[simp] theorem QuasiCongruence.toSetoid_top : (⊤ : QuasiCongruence P).toSetoid = ⊤ := rfl
@[simp] theorem QuasiCongruence.toSetoid_inf (c₁ c₂ : QuasiCongruence P) :
    (c₁ ⊓ c₂).toSetoid = c₁.toSetoid ⊓ c₂.toSetoid := rfl
@[simp] theorem QuasiCongruence.toSetoid_sup (c₁ c₂ : QuasiCongruence P) :
    (c₁ ⊔ c₂).toSetoid = c₁.toSetoid ⊔ c₂.toSetoid := rfl
@[simp] theorem QuasiCongruence.toSetoid_sInf (S : Set (QuasiCongruence P)) :
    (sInf S).toSetoid = sInf (QuasiCongruence.toSetoid '' S) := rfl

/-- The collection of all quasi-congruences on a quasi-lattice `P` forms a sublattice of the
lattice `Setoid P` of equivalence relations. -/
def quasiCongruenceSublattice : Sublattice (Setoid P) where
  carrier := {θ : Setoid P | IsQuasiCongruence θ}
  supClosed' := by intro _ h₁ _ h₂; exact h₁.sup h₂
  infClosed' := by intro _ h₁ _ h₂; exact h₁.inf h₂

@[simp] theorem mem_quasiCongruenceSublattice {θ : Setoid P} :
    θ ∈ quasiCongruenceSublattice (P := P) ↔ IsQuasiCongruence θ := Iff.rfl
@[simp] theorem coe_quasiCongruenceSublattice :
    (quasiCongruenceSublattice (P := P) : Set (Setoid P)) = {θ : Setoid P | IsQuasiCongruence θ} :=
  rfl

end CongruenceLattice

/-- Every quasi-congruence on the eight-element quasi-lattice `Fig1Poset` equals `⊤`. -/
theorem eq_top_of_quasiCongruence_fig1Poset (c : QuasiCongruence Fig1Poset) : c = ⊤ := by
  ext a b
  simp only [QuasiCongruence.apply_iff, Setoid.top_def, Pi.top_apply, Prop.top_eq_true, iff_true]
  have hθ := c.isQuasiCongruence
  have hxy_mem1 : Fig1Poset.xy ∈ qJoin {Fig1Poset.x} {Fig1Poset.y} :=
    mem_qJoin_singleton.mpr fig1_xy_mem_minUpperBounds_x_y
  have hxy_mem2 : Fig1Poset.x_yz ∈ qJoin {Fig1Poset.x} {Fig1Poset.y} :=
    mem_qJoin_singleton.mpr fig1_x_yz_mem_minUpperBounds_x_y
  have h1 : c.toSetoid .xy .x_yz :=
    hθ.rel_of_mem_qJoin (c.refl .x) (c.refl .y) hxy_mem1 hxy_mem2
  have hx_meet : Fig1Poset.x ∈ qMeet {Fig1Poset.xy} {Fig1Poset.x_yz} := by
    rw [mem_qMeet_singleton, isMaxLowerBound_pair_iff]; decide
  have hy_meet : Fig1Poset.y ∈ qMeet {Fig1Poset.xy} {Fig1Poset.x_yz} := by
    rw [mem_qMeet_singleton, isMaxLowerBound_pair_iff]; decide
  have h2 : c.toSetoid .x .y :=
    hθ.rel_of_mem_qMeet (c.refl .xy) (c.refl .x_yz) hx_meet hy_meet
  have h0_meet : Fig1Poset.zero ∈ qMeet {Fig1Poset.x} {Fig1Poset.y} := by
    rw [mem_qMeet_singleton, isMaxLowerBound_pair_iff]; decide
  have hx_self : Fig1Poset.x ∈ qMeet {Fig1Poset.x} {Fig1Poset.x} := by
    rw [qMeet_singleton_self]; exact Set.mem_singleton _
  have h3 : c.toSetoid .zero .x :=
    hθ.rel_of_mem_qMeet (c.refl .x) (c.symm h2) h0_meet hx_self
  have hy_join0 : Fig1Poset.y ∈ qJoin {Fig1Poset.zero} {Fig1Poset.y} := by
    rw [qJoin_singleton_of_le (by decide)]; exact Set.mem_singleton _
  have h4 : c.toSetoid .y .xy :=
    hθ.rel_of_mem_qJoin h3 (c.refl .y) hy_join0 hxy_mem1
  have htop_join : Fig1Poset.xy_z ∈ qJoin {Fig1Poset.xy} {Fig1Poset.z} := by
    rw [mem_qJoin_singleton, isMinUpperBound_pair_iff]; decide
  have hxyz_join : Fig1Poset.x_yz ∈ qJoin {Fig1Poset.x_yz} {Fig1Poset.z} := by
    rw [qJoin_singleton_of_ge (by decide)]; exact Set.mem_singleton _
  have h5 : c.toSetoid .xy_z .x_yz :=
    hθ.rel_of_mem_qJoin h1 (c.refl .z) htop_join hxyz_join
  have h0_top : c.toSetoid .zero .xy_z :=
    c.trans h3 (c.trans h2 (c.trans h4 (c.trans h1 (c.symm h5))))
  have hall : ∀ w : Fig1Poset, c.toSetoid w .xy_z := by
    intro w
    have h0w : Fig1Poset.zero ≤ w := by cases w <;> decide
    have hwtop_le : w ≤ Fig1Poset.xy_z := by cases w <;> decide
    have hw0 : w ∈ qJoin {Fig1Poset.zero} {w} := by
      rw [qJoin_singleton_of_le h0w]; exact Set.mem_singleton _
    have hwtop : Fig1Poset.xy_z ∈ qJoin {Fig1Poset.xy_z} {w} := by
      rw [qJoin_singleton_of_ge hwtop_le]; exact Set.mem_singleton _
    exact hθ.rel_of_mem_qJoin h0_top (c.refl w) hw0 hwtop
  exact c.trans (hall a) (c.symm (hall b))

/-- The congruence lattice of `Fig1Poset` is a subsingleton, demonstrating simplicity of
`Fig1Poset`. -/
theorem subsingleton_quasiCongruence_fig1Poset : Subsingleton (QuasiCongruence Fig1Poset) :=
  ⟨fun c₁ c₂ ↦ (eq_top_of_quasiCongruence_fig1Poset c₁).trans
    (eq_top_of_quasiCongruence_fig1Poset c₂).symm⟩

instance instSubsingletonQuasiCongruenceFig1Poset : Subsingleton (QuasiCongruence Fig1Poset) :=
  subsingleton_quasiCongruence_fig1Poset

end QuasiCongruence

/-! ### Order-convexity of congruence classes -/

section IntervalConvexity

variable {P : Type*} [PartialOrder P] [IsQuasiLattice P]

/-- If `u` and `v` are congruent under `θ` and `x` lies between some `a ∈ qMeet {u} {v}` and some
`b ∈ qJoin {u} {v}`, then `u` and `x` are congruent under `θ`. -/
theorem IsQuasiCongruence.rel_of_mem_qMeet_mem_qJoin_Icc {θ : Setoid P}
    (hθ : IsQuasiCongruence θ) {u v a b x : P}
    (huv : θ u v) (ha : a ∈ qMeet {u} {v}) (hb : b ∈ qJoin {u} {v})
    (hax : a ≤ x) (hxb : x ≤ b) : θ u x := by
  have hu_meet : u ∈ qMeet {u} {u} := by rw [qMeet_singleton_self]; exact Set.mem_singleton u
  have hu_join : u ∈ qJoin {u} {u} := by rw [qJoin_singleton_self]; exact Set.mem_singleton u
  have hau : θ a u := hθ.rel_of_mem_qMeet (θ.refl' u) (θ.symm' huv) ha hu_meet
  have hbu : θ b u := hθ.rel_of_mem_qJoin (θ.refl' u) (θ.symm' huv) hb hu_join
  obtain ⟨j, hj⟩ := qJoin_singleton_nonempty x u
  have hx_join : x ∈ qJoin {x} {a} := by rw [qJoin_singleton_of_ge hax]; exact Set.mem_singleton x
  have hxj : θ x j := hθ.rel_of_mem_qJoin (θ.refl' x) hau hx_join hj
  obtain ⟨m, hm⟩ := qMeet_singleton_nonempty x u
  have hx_meet : x ∈ qMeet {x} {b} := by rw [qMeet_singleton_of_le hxb]; exact Set.mem_singleton x
  have hxm : θ x m := hθ.rel_of_mem_qMeet (θ.refl' x) hbu hx_meet hm
  have hu_meet_j : u ∈ qMeet {u} {j} := by
    rw [qMeet_singleton_of_le (mem_qJoin_singleton.mp hj).right]; exact Set.mem_singleton u
  rw [qMeet_comm] at hm
  exact θ.trans' (hθ.rel_of_mem_qMeet (θ.refl' u) (θ.symm' hxj) hu_meet_j hm) (θ.symm' hxm)

/-- Bundled version of `IsQuasiCongruence.rel_of_mem_qMeet_mem_qJoin_Icc`. -/
theorem QuasiCongruence.rel_of_mem_qMeet_mem_qJoin_Icc (c : QuasiCongruence P)
    {u v a b x : P} (huv : c u v) (ha : a ∈ qMeet {u} {v}) (hb : b ∈ qJoin {u} {v})
    (hax : a ≤ x) (hxb : x ≤ b) : c u x :=
  c.isQuasiCongruence.rel_of_mem_qMeet_mem_qJoin_Icc huv ha hb hax hxb

/-- Order-convexity of congruence classes: if `θ u v` and `u ≤ x ≤ v`, then `θ u x`. -/
theorem IsQuasiCongruence.rel_of_le_of_le {θ : Setoid P} (hθ : IsQuasiCongruence θ)
    {u v x : P} (huv : θ u v) (hux : u ≤ x) (hxv : x ≤ v) : θ u x := by
  have hu : u ∈ qMeet {u} {v} := by
    rw [qMeet_singleton_of_le (hux.trans hxv)]; exact Set.mem_singleton u
  have hv : v ∈ qJoin {u} {v} := by
    rw [qJoin_singleton_of_le (hux.trans hxv)]; exact Set.mem_singleton v
  exact hθ.rel_of_mem_qMeet_mem_qJoin_Icc huv hu hv hux hxv

/-- Bundled version of `IsQuasiCongruence.rel_of_le_of_le`. -/
theorem QuasiCongruence.rel_of_le_of_le (c : QuasiCongruence P)
    {u v x : P} (huv : c u v) (hux : u ≤ x) (hxv : x ≤ v) : c u x :=
  c.isQuasiCongruence.rel_of_le_of_le huv hux hxv

end IntervalConvexity

/-! ### Quasi-lattice homomorphisms -/

section QLatticeHom

variable {P₁ P₂ P₃ : Type*} [PartialOrder P₁] [PartialOrder P₂] [PartialOrder P₃]

/-- A map `T : P₁ → P₂` between partially ordered sets is a quasi-lattice homomorphism if it
maps pairwise setwise quasi-joins and quasi-meets onto the corresponding pairwise quasi-joins and
quasi-meets in `P₂`. -/
def IsQLatticeHom (T : P₁ → P₂) : Prop :=
  (∀ x y : P₁, T '' qJoin {x} {y} = qJoin {T x} {T y}) ∧
    (∀ x y : P₁, T '' qMeet {x} {y} = qMeet {T x} {T y})

theorem isQLatticeHom_def (T : P₁ → P₂) :
    IsQLatticeHom T =
      ((∀ x y : P₁, T '' qJoin {x} {y} = qJoin {T x} {T y}) ∧
        (∀ x y : P₁, T '' qMeet {x} {y} = qMeet {T x} {T y})) := rfl

theorem isQLatticeHom_iff {T : P₁ → P₂} :
    IsQLatticeHom T ↔
      (∀ x y : P₁, T '' qJoin {x} {y} = qJoin {T x} {T y}) ∧
        (∀ x y : P₁, T '' qMeet {x} {y} = qMeet {T x} {T y}) := Iff.rfl

/-- Every quasi-lattice homomorphism is monotone. -/
theorem IsQLatticeHom.monotone {T : P₁ → P₂} (hT : IsQLatticeHom T) : Monotone T := by
  intro x y hxy
  have himg := hT.1 x y
  rw [qJoin_singleton_of_le hxy, Set.image_singleton] at himg
  exact qJoin_singleton_eq_right_iff.mp himg.symm

/-- The identity map is a quasi-lattice homomorphism. -/
theorem isQLatticeHom_id : IsQLatticeHom (id : P₁ → P₁) :=
  ⟨fun _ _ ↦ Set.image_id _, fun _ _ ↦ Set.image_id _⟩

/-- Composition of quasi-lattice homomorphisms is a quasi-lattice homomorphism. -/
theorem IsQLatticeHom.comp {S : P₂ → P₃} {T : P₁ → P₂}
    (hS : IsQLatticeHom S) (hT : IsQLatticeHom T) : IsQLatticeHom (S ∘ T) :=
  ⟨fun x y ↦ by rw [Set.image_comp, hT.1, hS.1]; rfl,
    fun x y ↦ by rw [Set.image_comp, hT.2, hS.2]; rfl⟩

/-- First projection from a product of quasi-lattices is a quasi-lattice homomorphism. -/
theorem isQLatticeHom_fst [IsQuasiLattice P₂] : IsQLatticeHom (Prod.fst : P₁ × P₂ → P₁) :=
  ⟨fun x y ↦ by
      rw [qJoin_prod_singleton]; exact Set.fst_image_prod _ (qJoin_singleton_nonempty _ _),
    fun x y ↦ by
      rw [qMeet_prod_singleton]; exact Set.fst_image_prod _ (qMeet_singleton_nonempty _ _)⟩

/-- Second projection from a product of quasi-lattices is a quasi-lattice homomorphism. -/
theorem isQLatticeHom_snd [IsQuasiLattice P₁] : IsQLatticeHom (Prod.snd : P₁ × P₂ → P₂) :=
  ⟨fun x y ↦ by
      rw [qJoin_prod_singleton]; exact Set.snd_image_prod (qJoin_singleton_nonempty _ _) _,
    fun x y ↦ by
      rw [qMeet_prod_singleton]; exact Set.snd_image_prod (qMeet_singleton_nonempty _ _) _⟩

end QLatticeHom

/-- Bundled quasi-lattice homomorphism between partially ordered sets. -/
@[ext]
structure QLatticeHom (P₁ P₂ : Type*) [PartialOrder P₁] [PartialOrder P₂] where
  /-- The underlying function of a quasi-lattice homomorphism. -/
  toFun : P₁ → P₂
  /-- Preservation of pairwise setwise quasi-joins. -/
  map_qJoin_singleton' : ∀ x y : P₁, toFun '' qJoin {x} {y} = qJoin {toFun x} {toFun y}
  /-- Preservation of pairwise setwise quasi-meets. -/
  map_qMeet_singleton' : ∀ x y : P₁, toFun '' qMeet {x} {y} = qMeet {toFun x} {toFun y}

namespace QLatticeHom

variable {P₁ P₂ P₃ : Type*} [PartialOrder P₁] [PartialOrder P₂] [PartialOrder P₃]

instance instFunLike : FunLike (QLatticeHom P₁ P₂) P₁ P₂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

instance instOrderHomClass : OrderHomClass (QLatticeHom P₁ P₂) P₁ P₂ where
  map_rel f _ _ hxy :=
    (IsQLatticeHom.monotone ⟨f.map_qJoin_singleton', f.map_qMeet_singleton'⟩) hxy

@[simp] theorem coe_mk (f : P₁ → P₂) (hj hm) : ⇑(mk f hj hm) = f := rfl

/-- The underlying function of a bundled `QLatticeHom` satisfies `IsQLatticeHom`. -/
theorem isQLatticeHom (f : QLatticeHom P₁ P₂) : IsQLatticeHom f :=
  ⟨f.map_qJoin_singleton', f.map_qMeet_singleton'⟩

/-- Construct a bundled `QLatticeHom` from `IsQLatticeHom`. -/
def ofIsQLatticeHom (f : P₁ → P₂) (hf : IsQLatticeHom f) : QLatticeHom P₁ P₂ := ⟨f, hf.1, hf.2⟩

@[simp] theorem coe_ofIsQLatticeHom (f : P₁ → P₂) (hf : IsQLatticeHom f) :
    ⇑(ofIsQLatticeHom f hf) = f := rfl

/-- Every bundled `QLatticeHom` is monotone. -/
protected theorem monotone (f : QLatticeHom P₁ P₂) : Monotone f := f.isQLatticeHom.monotone

@[simp] theorem image_qJoin_singleton (f : QLatticeHom P₁ P₂) (x y : P₁) :
    f '' qJoin {x} {y} = qJoin {f x} {f y} := f.map_qJoin_singleton' x y

@[simp] theorem image_qMeet_singleton (f : QLatticeHom P₁ P₂) (x y : P₁) :
    f '' qMeet {x} {y} = qMeet {f x} {f y} := f.map_qMeet_singleton' x y

variable (P₁) in
/-- Identity quasi-lattice homomorphism on `P₁`. -/
protected def id : QLatticeHom P₁ P₁ := ofIsQLatticeHom _root_.id isQLatticeHom_id

@[simp] theorem coe_id : ⇑(QLatticeHom.id P₁) = _root_.id := rfl
@[simp] theorem id_apply (x : P₁) : QLatticeHom.id P₁ x = x := rfl

/-- Composition of bundled quasi-lattice homomorphisms. -/
def comp (g : QLatticeHom P₂ P₃) (f : QLatticeHom P₁ P₂) : QLatticeHom P₁ P₃ :=
  ofIsQLatticeHom (g ∘ f) (g.isQLatticeHom.comp f.isQLatticeHom)

@[simp] theorem coe_comp (g : QLatticeHom P₂ P₃) (f : QLatticeHom P₁ P₂) :
    ⇑(g.comp f) = g ∘ f := rfl
@[simp] theorem comp_apply (g : QLatticeHom P₂ P₃) (f : QLatticeHom P₁ P₂) (x : P₁) :
    g.comp f x = g (f x) := rfl

end QLatticeHom

/-! ### The star condition on equivalence relations -/

/-- The star condition on an equivalence relation `θ` on `P`: whenever `x` and `y` lie in distinct
`θ`-classes and share an upper bound `z` (respectively, a lower bound `z`), there exist
representatives `a ∈ equivClass θ x` and `b ∈ equivClass θ y` admitting `d ∈ qJoin {a} {b}` with
`d ≤ z` (respectively, `d ∈ qMeet {a} {b}` with `z ≤ d`). -/
def IsStarCondition {P : Type*} [PartialOrder P] (θ : Setoid P) : Prop :=
  (∀ ⦃x y z : P⦄, equivClass θ x ≠ equivClass θ y → x ≤ z → y ≤ z →
    ∃ a ∈ equivClass θ x, ∃ b ∈ equivClass θ y, ∃ d ∈ qJoin {a} {b}, d ≤ z) ∧
  (∀ ⦃x y z : P⦄, equivClass θ x ≠ equivClass θ y → z ≤ x → z ≤ y →
    ∃ a ∈ equivClass θ x, ∃ b ∈ equivClass θ y, ∃ d ∈ qMeet {a} {b}, z ≤ d)

theorem isStarCondition_def {P : Type*} [PartialOrder P] (θ : Setoid P) :
    IsStarCondition θ =
      ((∀ ⦃x y z : P⦄, equivClass θ x ≠ equivClass θ y → x ≤ z → y ≤ z →
        ∃ a ∈ equivClass θ x, ∃ b ∈ equivClass θ y, ∃ d ∈ qJoin {a} {b}, d ≤ z) ∧
      (∀ ⦃x y z : P⦄, equivClass θ x ≠ equivClass θ y → z ≤ x → z ≤ y →
        ∃ a ∈ equivClass θ x, ∃ b ∈ equivClass θ y, ∃ d ∈ qMeet {a} {b}, z ≤ d)) := rfl

theorem isStarCondition_iff {P : Type*} [PartialOrder P] {θ : Setoid P} :
    IsStarCondition θ ↔
      (∀ ⦃x y z : P⦄, equivClass θ x ≠ equivClass θ y → x ≤ z → y ≤ z →
        ∃ a ∈ equivClass θ x, ∃ b ∈ equivClass θ y, ∃ d ∈ qJoin {a} {b}, d ≤ z) ∧
      (∀ ⦃x y z : P⦄, equivClass θ x ≠ equivClass θ y → z ≤ x → z ≤ y →
        ∃ a ∈ equivClass θ x, ∃ b ∈ equivClass θ y, ∃ d ∈ qMeet {a} {b}, z ≤ d) := Iff.rfl

/-! ### Fundamental homomorphism theorem: quotient poset and quotient lattice -/

namespace QuasiCongruence

/-- The quotient type `P / c` of `P` by a bundled `QuasiCongruence`. -/
def Quotient {P : Type*} [PartialOrder P] (c : QuasiCongruence P) : Type _ :=
  _root_.Quotient c.toSetoid

/-- The canonical quotient projection `P → c.Quotient`. -/
def mk {P : Type*} [PartialOrder P] (c : QuasiCongruence P) (x : P) : c.Quotient :=
  _root_.Quotient.mk c.toSetoid x

/-- Surjectivity of the quotient projection `c.mk`. -/
theorem mk_surjective {P : Type*} [PartialOrder P] (c : QuasiCongruence P) :
    Function.Surjective c.mk := _root_.Quotient.mk_surjective

@[simp, grind =] theorem mk_eq_iff {P : Type*} [PartialOrder P] {c : QuasiCongruence P} {x y : P} :
    c.mk x = c.mk y ↔ c x y := _root_.Quotient.eq

/-- Left-witness lifting for the quotient relation: if some representative of `[x]` is below some
representative of `[y]`, then every `a₂ ∈ [x]` lies below some `b₂ ∈ [y]`. -/
theorem exists_mem_equivClass_right_ge {P : Type*} [PartialOrder P] [IsQuasiLattice P]
    (c : QuasiCongruence P) {x y a₂ : P}
    (h : ∃ a ∈ equivClass c.toSetoid x, ∃ b ∈ equivClass c.toSetoid y, a ≤ b)
    (ha₂ : a₂ ∈ equivClass c.toSetoid x) :
    ∃ b₂ ∈ equivClass c.toSetoid y, a₂ ≤ b₂ := by
  obtain ⟨a₁, ha₁, b₁, hb₁, hab⟩ := h
  obtain ⟨b₂, hb₂⟩ := qJoin_singleton_nonempty b₁ a₂
  have hb₁_join : b₁ ∈ qJoin {b₁} {a₁} := by
    rw [qJoin_singleton_of_ge hab]; exact Set.mem_singleton b₁
  have hb₂b₁ : c b₂ b₁ := c.rel_of_mem_qJoin (c.refl b₁) (c.trans ha₂ (c.symm ha₁)) hb₂ hb₁_join
  exact ⟨b₂, c.trans hb₂b₁ hb₁, (mem_qJoin_singleton.mp hb₂).right⟩

/-- Right-witness lifting for the quotient relation: if some representative of `[x]` is below some
representative of `[y]`, then every `b₂ ∈ [y]` lies above some `a₂ ∈ [x]`. -/
theorem exists_mem_equivClass_left_le {P : Type*} [PartialOrder P] [IsQuasiLattice P]
    (c : QuasiCongruence P) {x y b₂ : P}
    (h : ∃ a ∈ equivClass c.toSetoid x, ∃ b ∈ equivClass c.toSetoid y, a ≤ b)
    (hb₂ : b₂ ∈ equivClass c.toSetoid y) :
    ∃ a₂ ∈ equivClass c.toSetoid x, a₂ ≤ b₂ := by
  obtain ⟨a₁, ha₁, b₁, hb₁, hab⟩ := h
  obtain ⟨a₂, ha₂⟩ := qMeet_singleton_nonempty a₁ b₂
  have ha₁_meet : a₁ ∈ qMeet {a₁} {b₁} := by
    rw [qMeet_singleton_of_le hab]; exact Set.mem_singleton a₁
  have ha₂a₁ : c a₂ a₁ := c.rel_of_mem_qMeet (c.refl a₁) (c.trans hb₂ (c.symm hb₁)) ha₂ ha₁_meet
  exact ⟨a₂, c.trans ha₂a₁ ha₁, (mem_qMeet_singleton.mp ha₂).right⟩

end QuasiCongruence

/-- Canonical partial order on the quotient `c.Quotient` of a quasi-lattice `P` by a
quasi-congruence `c`, defined by `[x] ≤ [y]` iff `a ≤ b` for some `a ∈ [x]` and `b ∈ [y]`. -/
instance instPartialOrderQuotient {P : Type*} [PartialOrder P] [IsQuasiLattice P]
    (c : QuasiCongruence P) : PartialOrder c.Quotient where
  le := _root_.Quotient.lift₂
    (fun x y ↦ ∃ a ∈ equivClass c.toSetoid x, ∃ b ∈ equivClass c.toSetoid y, a ≤ b)
    (by intro x₁ y₁ x₂ y₂ hx hy; rw [equivClass_eq_iff.mpr hx, equivClass_eq_iff.mpr hy])
  le_refl := by
    intro q; induction q using _root_.Quotient.inductionOn with | _ x =>
    exact ⟨x, self_mem_equivClass c.toSetoid x, x, self_mem_equivClass c.toSetoid x, le_rfl⟩
  le_trans := by
    intro q₁ q₂ q₃; induction q₁, q₂, q₃ using _root_.Quotient.inductionOn₃ with | _ x y z =>
    intro hxy hyz
    obtain ⟨y₁, hy₁, hxy₁⟩ :=
      c.exists_mem_equivClass_right_ge hxy (self_mem_equivClass c.toSetoid x)
    obtain ⟨z₁, hz₁, hy₁z₁⟩ := c.exists_mem_equivClass_right_ge hyz hy₁
    exact ⟨x, self_mem_equivClass c.toSetoid x, z₁, hz₁, hxy₁.trans hy₁z₁⟩
  le_antisymm := by
    intro q₁ q₂; induction q₁, q₂ using _root_.Quotient.inductionOn₂ with | _ x y =>
    intro hxy hyx
    obtain ⟨y₁, hy₁, hxy₁⟩ :=
      c.exists_mem_equivClass_right_ge hxy (self_mem_equivClass c.toSetoid x)
    obtain ⟨x₁, hx₁, hy₁x₁⟩ := c.exists_mem_equivClass_right_ge hyx hy₁
    exact QuasiCongruence.mk_eq_iff.mpr (c.trans (c.rel_of_le_of_le (c.symm hx₁) hxy₁ hy₁x₁) hy₁)

namespace QuasiCongruence

variable {P : Type*} [PartialOrder P] [IsQuasiLattice P]

@[simp, grind =] theorem mk_le_mk_iff {c : QuasiCongruence P} {x y : P} :
    c.mk x ≤ c.mk y ↔ ∃ a ∈ equivClass c.toSetoid x, ∃ b ∈ equivClass c.toSetoid y, a ≤ b := Iff.rfl

/-- Characterization of `c.mk x ≤ c.mk y` with `x` fixed on the left. -/
theorem mk_le_mk_iff_exists_right {c : QuasiCongruence P} {x y : P} :
    c.mk x ≤ c.mk y ↔ ∃ b ∈ equivClass c.toSetoid y, x ≤ b :=
  ⟨fun h ↦ c.exists_mem_equivClass_right_ge h (self_mem_equivClass c.toSetoid x),
    fun ⟨b, hb, hxb⟩ ↦ ⟨x, self_mem_equivClass c.toSetoid x, b, hb, hxb⟩⟩

/-- Characterization of `c.mk x ≤ c.mk y` with `y` fixed on the right. -/
theorem mk_le_mk_iff_exists_left {c : QuasiCongruence P} {x y : P} :
    c.mk x ≤ c.mk y ↔ ∃ a ∈ equivClass c.toSetoid x, a ≤ y :=
  ⟨fun h ↦ c.exists_mem_equivClass_left_le h (self_mem_equivClass c.toSetoid y),
    fun ⟨a, ha, hay⟩ ↦ ⟨a, ha, y, self_mem_equivClass c.toSetoid y, hay⟩⟩

/-- Monotonicity of the canonical quotient map `c.mk`. -/
theorem mk_mono (c : QuasiCongruence P) : Monotone c.mk :=
  fun x y hxy ↦ ⟨x, self_mem_equivClass c.toSetoid x, y, self_mem_equivClass c.toSetoid y, hxy⟩

/-- Under `IsStarCondition c.toSetoid`, the class `c.mk m` of any `m ∈ qMeet {x} {y}` is the
greatest lower bound of `{c.mk x, c.mk y}` in `c.Quotient`. -/
theorem isGLB_mk_of_mem_qMeet (c : QuasiCongruence P) (hstar : IsStarCondition c.toSetoid)
    {x y m : P} (hm : m ∈ qMeet {x} {y}) : IsGLB {c.mk x, c.mk y} (c.mk m) := by
  have hm_pair := mem_qMeet_singleton.mp hm
  refine ⟨?_, fun q hq ↦ ?_⟩
  · simp only [lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      forall_eq_or_imp, forall_eq]
    exact ⟨c.mk_mono hm_pair.left, c.mk_mono hm_pair.right⟩
  · obtain ⟨b, rfl⟩ := c.mk_surjective q
    simp only [lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      forall_eq_or_imp, forall_eq] at hq
    rcases hq with ⟨hbx, hby⟩
    by_cases hxy : c x y
    · have hx_self : x ∈ qMeet {x} {x} := by rw [qMeet_singleton_self]; exact Set.mem_singleton x
      rwa [mk_eq_iff.mpr (c.rel_of_mem_qMeet (c.refl x) hxy hx_self hm)] at hbx
    · obtain ⟨c₁, hc₁, hbc₁⟩ := mk_le_mk_iff_exists_right.mp hbx
      obtain ⟨c₂, hc₂, hbc₂⟩ := mk_le_mk_iff_exists_right.mp hby
      have hne : equivClass c.toSetoid c₁ ≠ equivClass c.toSetoid c₂ := by
        rw [equivClass_eq_iff.mpr hc₁, equivClass_eq_iff.mpr hc₂]
        exact mt equivClass_eq_iff.mp hxy
      obtain ⟨a₁, ha₁, a₂, ha₂, d, hd, hbd⟩ := hstar.2 hne hbc₁ hbc₂
      exact mk_le_mk_iff_exists_right.mpr
        ⟨d, c.rel_of_mem_qMeet (c.trans ha₁ hc₁) (c.trans ha₂ hc₂) hd hm, hbd⟩

/-- Under `IsStarCondition c.toSetoid`, the class `c.mk j` of any `j ∈ qJoin {x} {y}` is the
least upper bound of `{c.mk x, c.mk y}` in `c.Quotient`. -/
theorem isLUB_mk_of_mem_qJoin (c : QuasiCongruence P) (hstar : IsStarCondition c.toSetoid)
    {x y j : P} (hj : j ∈ qJoin {x} {y}) : IsLUB {c.mk x, c.mk y} (c.mk j) := by
  have hj_pair := mem_qJoin_singleton.mp hj
  refine ⟨?_, fun q hq ↦ ?_⟩
  · simp only [upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      forall_eq_or_imp, forall_eq]
    exact ⟨c.mk_mono hj_pair.left, c.mk_mono hj_pair.right⟩
  · obtain ⟨z, rfl⟩ := c.mk_surjective q
    simp only [upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      forall_eq_or_imp, forall_eq] at hq
    rcases hq with ⟨hxz, hyz⟩
    by_cases hxy : c x y
    · have hx_self : x ∈ qJoin {x} {x} := by rw [qJoin_singleton_self]; exact Set.mem_singleton x
      rwa [mk_eq_iff.mpr (c.rel_of_mem_qJoin (c.refl x) hxy hx_self hj)] at hxz
    · obtain ⟨c₁, hc₁, hc₁z⟩ := mk_le_mk_iff_exists_left.mp hxz
      obtain ⟨c₂, hc₂, hc₂z⟩ := mk_le_mk_iff_exists_left.mp hyz
      have hne : equivClass c.toSetoid c₁ ≠ equivClass c.toSetoid c₂ := by
        rw [equivClass_eq_iff.mpr hc₁, equivClass_eq_iff.mpr hc₂]
        exact mt equivClass_eq_iff.mp hxy
      obtain ⟨a₁, ha₁, a₂, ha₂, d, hd, hdz⟩ := hstar.1 hne hc₁z hc₂z
      exact mk_le_mk_iff_exists_left.mpr
        ⟨d, c.rel_of_mem_qJoin (c.trans ha₁ hc₁) (c.trans ha₂ hc₂) hd hj, hdz⟩

/-- Under `IsStarCondition c.toSetoid`, the quotient partial order `c.Quotient` is a lattice
order. -/
theorem isLatticeOrder_quotient (c : QuasiCongruence P) (hstar : IsStarCondition c.toSetoid) :
    IsLatticeOrder c.Quotient := by
  rw [isLatticeOrder_iff]
  refine ⟨fun q₁ q₂ ↦ ?_, fun q₁ q₂ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := c.mk_surjective q₁; obtain ⟨y, rfl⟩ := c.mk_surjective q₂
    obtain ⟨j, hj⟩ := qJoin_singleton_nonempty x y
    exact ⟨c.mk j, c.isLUB_mk_of_mem_qJoin hstar hj⟩
  · obtain ⟨x, rfl⟩ := c.mk_surjective q₁; obtain ⟨y, rfl⟩ := c.mk_surjective q₂
    obtain ⟨m, hm⟩ := qMeet_singleton_nonempty x y
    exact ⟨c.mk m, c.isGLB_mk_of_mem_qMeet hstar hm⟩

/-- Canonical `Lattice` structure on `c.Quotient` when `c.toSetoid` satisfies `IsStarCondition`,
extending `instPartialOrderQuotient c` definitionally. -/
@[instance_reducible]
noncomputable def quotientLattice (c : QuasiCongruence P) (hstar : IsStarCondition c.toSetoid) :
    Lattice c.Quotient := (c.isLatticeOrder_quotient hstar).toLattice

/-- `QuasiCongruence.quotientLattice` recovers `instPartialOrderQuotient c` definitionally. -/
theorem quotientLattice_toPartialOrder (c : QuasiCongruence P)
    (hstar : IsStarCondition c.toSetoid) :
    (c.quotientLattice hstar).toPartialOrder = instPartialOrderQuotient c := rfl

/-- In `c.quotientLattice hstar`, `[x] ⊓ [y] = [m]` for every `m ∈ qMeet {x} {y}`. -/
theorem quotientLattice_inf_mk_of_mem_qMeet (c : QuasiCongruence P)
    (hstar : IsStarCondition c.toSetoid) {x y m : P} (hm : m ∈ qMeet {x} {y}) :
    let _ := c.quotientLattice hstar; c.mk x ⊓ c.mk y = c.mk m := by
  let _ := c.quotientLattice hstar
  exact isGLB_pair.unique (c.isGLB_mk_of_mem_qMeet hstar hm)

/-- In `c.quotientLattice hstar`, `[x] ⊔ [y] = [j]` for every `j ∈ qJoin {x} {y}`. -/
theorem quotientLattice_sup_mk_of_mem_qJoin (c : QuasiCongruence P)
    (hstar : IsStarCondition c.toSetoid) {x y j : P} (hj : j ∈ qJoin {x} {y}) :
    let _ := c.quotientLattice hstar; c.mk x ⊔ c.mk y = c.mk j := by
  let _ := c.quotientLattice hstar
  exact isLUB_pair.unique (c.isLUB_mk_of_mem_qJoin hstar hj)

/-- Under `IsStarCondition c.toSetoid`, the quotient projection `c.mk : P → c.Quotient` is a
quasi-lattice homomorphism. -/
theorem isQLatticeHom_mk (c : QuasiCongruence P) (hstar : IsStarCondition c.toSetoid) :
    IsQLatticeHom c.mk := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · obtain ⟨j₀, hj₀⟩ := qJoin_singleton_nonempty x y; ext q
    rw [mem_qJoin_singleton, isMinUpperBound_iff_eq_of_isLUB (c.isLUB_mk_of_mem_qJoin hstar hj₀),
      Set.mem_image]
    exact ⟨fun ⟨j, hj, hq⟩ ↦ hq ▸ mk_eq_iff.mpr (c.rel_of_mem_qJoin (c.refl x) (c.refl y) hj hj₀),
      fun hq ↦ ⟨j₀, hj₀, hq.symm⟩⟩
  · obtain ⟨m₀, hm₀⟩ := qMeet_singleton_nonempty x y; ext q
    rw [mem_qMeet_singleton, isMaxLowerBound_iff_eq_of_isGLB (c.isGLB_mk_of_mem_qMeet hstar hm₀),
      Set.mem_image]
    exact ⟨fun ⟨m, hm, hq⟩ ↦ hq ▸ mk_eq_iff.mpr (c.rel_of_mem_qMeet (c.refl x) (c.refl y) hm hm₀),
      fun hq ↦ ⟨m₀, hm₀, hq.symm⟩⟩

/-- Bundled quotient quasi-lattice homomorphism `P → c.Quotient` under `IsStarCondition`. -/
def mkQLatticeHom (c : QuasiCongruence P) (hstar : IsStarCondition c.toSetoid) :
    QLatticeHom P c.Quotient :=
  QLatticeHom.ofIsQLatticeHom c.mk (c.isQLatticeHom_mk hstar)

@[simp] theorem coe_mkQLatticeHom (c : QuasiCongruence P) (hstar : IsStarCondition c.toSetoid) :
    ⇑(c.mkQLatticeHom hstar) = c.mk := rfl

end QuasiCongruence

/-! ### Fundamental homomorphism theorem: kernel congruences and fiber partitions -/

section HomomorphismConverse

/-- For a surjective map `T : P → L`, the equivalence classes of `Setoid.ker T` coincide with the
collection `{T⁻¹({a}) : a ∈ L}` of point fibers. -/
theorem classes_ker_eq_range_preimage {P L : Type*} {T : P → L} (hsurj : Function.Surjective T) :
    (Setoid.ker T).classes = {S : Set P | ∃ a : L, S = T ⁻¹' {a}} := by
  ext S
  simp only [Setoid.classes, Setoid.ker_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨T y, hy⟩, fun ⟨a, ha⟩ ↦ let ⟨y, hy⟩ := hsurj a; ⟨y, hy ▸ ha⟩⟩

/-- For a surjective map `T : P → L`, the point fibers `{T⁻¹({a}) : a ∈ L}` form a partition of
`P`. -/
theorem isPartition_preimage_of_surjective {P L : Type*} {T : P → L}
    (hsurj : Function.Surjective T) :
    Setoid.IsPartition {S : Set P | ∃ a : L, S = T ⁻¹' {a}} := by
  rw [← classes_ker_eq_range_preimage hsurj]
  exact Setoid.isPartition_classes (Setoid.ker T)

private theorem apply_eq_inf_of_mem_qMeet {P L : Type*} [PartialOrder P] [Lattice L] {T : P → L}
    (hhom : IsQLatticeHom T) {x y m : P} (hm : m ∈ qMeet {x} {y}) : T m = T x ⊓ T y := by
  have himg : T m ∈ T '' qMeet {x} {y} := Set.mem_image_of_mem T hm
  rwa [hhom.2 x y, qMeet_singleton_eq_inf, Set.mem_singleton_iff] at himg

private theorem apply_eq_sup_of_mem_qJoin {P L : Type*} [PartialOrder P] [Lattice L] {T : P → L}
    (hhom : IsQLatticeHom T) {x y j : P} (hj : j ∈ qJoin {x} {y}) : T j = T x ⊔ T y := by
  have himg : T j ∈ T '' qJoin {x} {y} := Set.mem_image_of_mem T hj
  rwa [hhom.1 x y, qJoin_singleton_eq_sup, Set.mem_singleton_iff] at himg

/-- For any quasi-lattice homomorphism `T : P → L` into a lattice `L`, the kernel equivalence
relation `Setoid.ker T` is a quasi-congruence on `P`. -/
theorem isQuasiCongruence_ker {P L : Type*} [PartialOrder P] [Lattice L] {T : P → L}
    (hhom : IsQLatticeHom T) : IsQuasiCongruence (Setoid.ker T) := by
  refine ⟨fun x₁ x₂ y₁ y₂ (hx : T x₁ = T x₂) (hy : T y₁ = T y₂) ↦ ⟨⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩,
    ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩,
    fun x y z hz w hw ↦ ?_, fun x y z hz w hw ↦ ?_⟩
  · obtain ⟨b, hb, hTb⟩ : T x₂ ⊓ T y₂ ∈ T '' qMeet {x₂} {y₂} := by
      rw [hhom.2 x₂ y₂, qMeet_singleton_eq_inf]; exact Set.mem_singleton _
    exact ⟨b, hb, by rw [Setoid.ker_def, apply_eq_inf_of_mem_qMeet hhom ha, hx, hy, hTb]⟩
  · obtain ⟨a, ha, hTa⟩ : T x₁ ⊓ T y₁ ∈ T '' qMeet {x₁} {y₁} := by
      rw [hhom.2 x₁ y₁, qMeet_singleton_eq_inf]; exact Set.mem_singleton _
    exact ⟨a, ha, by rw [Setoid.ker_def, hTa, hx, hy, apply_eq_inf_of_mem_qMeet hhom hb]⟩
  · obtain ⟨b, hb, hTb⟩ : T x₂ ⊔ T y₂ ∈ T '' qJoin {x₂} {y₂} := by
      rw [hhom.1 x₂ y₂, qJoin_singleton_eq_sup]; exact Set.mem_singleton _
    exact ⟨b, hb, by rw [Setoid.ker_def, apply_eq_sup_of_mem_qJoin hhom ha, hx, hy, hTb]⟩
  · obtain ⟨a, ha, hTa⟩ : T x₁ ⊔ T y₁ ∈ T '' qJoin {x₁} {y₁} := by
      rw [hhom.1 x₁ y₁, qJoin_singleton_eq_sup]; exact Set.mem_singleton _
    exact ⟨a, ha, by rw [Setoid.ker_def, hTa, hx, hy, apply_eq_sup_of_mem_qJoin hhom hb]⟩
  · rw [mem_equivClass, Setoid.ker_def, apply_eq_inf_of_mem_qMeet hhom hw,
      apply_eq_inf_of_mem_qMeet hhom hz]
  · rw [mem_equivClass, Setoid.ker_def, apply_eq_sup_of_mem_qJoin hhom hw,
      apply_eq_sup_of_mem_qJoin hhom hz]

/-- Bundled kernel `QuasiCongruence` associated to a quasi-lattice homomorphism `T : P → L` into a
lattice `L`. -/
def kerQuasiCongruence {P L : Type*} [PartialOrder P] [Lattice L]
    (T : P → L) (hhom : IsQLatticeHom T) : QuasiCongruence P :=
  ⟨Setoid.ker T, isQuasiCongruence_ker hhom⟩

@[simp] theorem toSetoid_kerQuasiCongruence {P L : Type*} [PartialOrder P] [Lattice L]
    (T : P → L) (hhom : IsQLatticeHom T) :
    (kerQuasiCongruence T hhom).toSetoid = Setoid.ker T := rfl

theorem kerQuasiCongruence_apply {P L : Type*} [PartialOrder P] [Lattice L]
    {T : P → L} (hhom : IsQLatticeHom T) {x y : P} :
    kerQuasiCongruence T hhom x y ↔ T x = T y := Iff.rfl

/-- Canonical order isomorphism `(P / ker T) ≃o L` induced by a surjective quasi-lattice
homomorphism `T : P → L` from a quasi-lattice `P` onto a lattice `L`. -/
noncomputable def quotientKerOrderIso {P L : Type*} [PartialOrder P] [IsQuasiLattice P] [Lattice L]
    {T : P → L} (hsurj : Function.Surjective T) (hhom : IsQLatticeHom T) :
    (kerQuasiCongruence T hhom).Quotient ≃o L where
  toEquiv := Setoid.quotientKerEquivOfSurjective T hsurj
  map_rel_iff' := by
    intro q₁ q₂
    obtain ⟨x, rfl⟩ := (kerQuasiCongruence T hhom).mk_surjective q₁
    obtain ⟨y, rfl⟩ := (kerQuasiCongruence T hhom).mk_surjective q₂
    change T x ≤ T y ↔ (kerQuasiCongruence T hhom).mk x ≤ (kerQuasiCongruence T hhom).mk y
    rw [QuasiCongruence.mk_le_mk_iff]
    refine ⟨fun hle ↦ ?_, fun ⟨a, (ha : T a = T x), b, (hb : T b = T y), hab⟩ ↦ ?_⟩
    · obtain ⟨a, ha⟩ := qMeet_singleton_nonempty x y
      have hTa : T a = T x := by rw [apply_eq_inf_of_mem_qMeet hhom ha, inf_eq_left.mpr hle]
      exact ⟨a, hTa, y, rfl, (mem_qMeet_singleton.mp ha).right⟩
    · rw [← ha, ← hb]; exact hhom.monotone hab

@[simp] theorem quotientKerOrderIso_mk {P L : Type*} [PartialOrder P] [IsQuasiLattice P]
    [Lattice L] {T : P → L} (hsurj : Function.Surjective T) (hhom : IsQLatticeHom T) (x : P) :
    quotientKerOrderIso hsurj hhom ((kerQuasiCongruence T hhom).mk x) = T x := rfl

/-- When `<` and `>` on a quasi-lattice `P` are well-founded, the kernel `Setoid.ker T` of any
quasi-lattice homomorphism `T : P → L` into a lattice `L` satisfies `IsStarCondition`. -/
theorem isStarCondition_ker_of_wellFounded {P L : Type*} [PartialOrder P] [IsQuasiLattice P]
    [Lattice L] [WellFoundedLT P] [WellFoundedGT P] {T : P → L} (hhom : IsQLatticeHom T) :
    IsStarCondition (Setoid.ker T) := by
  refine ⟨fun x y z _ hxz hyz ↦ ?_, fun x y z _ hzx hzy ↦ ?_⟩
  · obtain ⟨u₁, hu₁⟩ := qJoin_singleton_nonempty x y
    have hTu₁ : T u₁ = T x ⊔ T y := apply_eq_sup_of_mem_qJoin hhom hu₁
    have hTu₁_le : T u₁ ≤ T z := hTu₁ ▸ sup_le (hhom.monotone hxz) (hhom.monotone hyz)
    obtain ⟨w, hw⟩ := qMeet_singleton_nonempty u₁ z
    have hTw : T w = T x ⊔ T y := by
      rw [apply_eq_inf_of_mem_qMeet hhom hw, inf_eq_left.mpr hTu₁_le, hTu₁]
    obtain ⟨a₂, ha₂⟩ := qMeet_singleton_nonempty x w
    have hTa₂ : T a₂ = T x := by rw [apply_eq_inf_of_mem_qMeet hhom ha₂, hTw, inf_sup_self]
    obtain ⟨b₂, hb₂⟩ := qMeet_singleton_nonempty y w
    have hTb₂ : T b₂ = T y := by
      rw [apply_eq_inf_of_mem_qMeet hhom hb₂, hTw, sup_comm, inf_sup_self]
    have hw_ub : w ∈ upperBounds {a₂, b₂} := by
      simp only [upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        forall_eq_or_imp, forall_eq]
      exact ⟨(mem_qMeet_singleton.mp ha₂).right, (mem_qMeet_singleton.mp hb₂).right⟩
    obtain ⟨d, hd⟩ := exists_minimal_of_wellFoundedLT
      (fun v : P ↦ v ∈ upperBounds {a₂, b₂} ∧ v ≤ w) ⟨w, hw_ub, le_rfl⟩
    have hd_min : d ∈ qJoin {a₂} {b₂} := by
      rw [mem_qJoin_singleton, isMinUpperBound_iff]
      exact ⟨hd.1.1, fun v hv hvd ↦ hd.2 ⟨hv, hvd.trans hd.1.2⟩ hvd⟩
    exact ⟨a₂, hTa₂, b₂, hTb₂, d, hd_min, hd.1.2.trans (mem_qMeet_singleton.mp hw).right⟩
  · obtain ⟨l₁, hl₁⟩ := qMeet_singleton_nonempty x y
    have hTl₁ : T l₁ = T x ⊓ T y := apply_eq_inf_of_mem_qMeet hhom hl₁
    have hTl₁_ge : T z ≤ T l₁ := hTl₁ ▸ le_inf (hhom.monotone hzx) (hhom.monotone hzy)
    obtain ⟨w, hw⟩ := qJoin_singleton_nonempty l₁ z
    have hTw : T w = T x ⊓ T y := by
      rw [apply_eq_sup_of_mem_qJoin hhom hw, sup_eq_left.mpr hTl₁_ge.ge, hTl₁]
    obtain ⟨a₂, ha₂⟩ := qJoin_singleton_nonempty x w
    have hTa₂ : T a₂ = T x := by rw [apply_eq_sup_of_mem_qJoin hhom ha₂, hTw, sup_inf_self]
    obtain ⟨b₂, hb₂⟩ := qJoin_singleton_nonempty y w
    have hTb₂ : T b₂ = T y := by
      rw [apply_eq_sup_of_mem_qJoin hhom hb₂, hTw, inf_comm, sup_inf_self]
    have hw_lb : w ∈ lowerBounds {a₂, b₂} := by
      simp only [lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        forall_eq_or_imp, forall_eq]
      exact ⟨(mem_qJoin_singleton.mp ha₂).right, (mem_qJoin_singleton.mp hb₂).right⟩
    obtain ⟨d, hd⟩ := exists_maximal_of_wellFoundedGT
      (fun v : P ↦ v ∈ lowerBounds {a₂, b₂} ∧ w ≤ v) ⟨w, hw_lb, le_rfl⟩
    have hd_max : d ∈ qMeet {a₂} {b₂} := by
      rw [mem_qMeet_singleton, isMaxLowerBound_iff]
      exact ⟨hd.1.1, fun v hv hdv ↦ hd.2 ⟨hv, hd.1.2.trans hdv⟩ hdv⟩
    exact ⟨a₂, hTa₂, b₂, hTb₂, d, hd_max, (mem_qJoin_singleton.mp hw).right.trans hd.1.2⟩

/-- On any finite quasi-lattice `P`, the kernel `Setoid.ker T` of a quasi-lattice homomorphism
`T : P → L` into a lattice `L` satisfies `IsStarCondition`. -/
theorem isStarCondition_ker_of_finite {P L : Type*} [PartialOrder P] [IsQuasiLattice P]
    [Lattice L] [Finite P] {T : P → L} (hhom : IsQLatticeHom T) :
    IsStarCondition (Setoid.ker T) := isStarCondition_ker_of_wellFounded hhom

/-- Converse part of the fundamental homomorphism theorem for quasi-lattices with well-founded `<`
and `>`: for any surjective quasi-lattice homomorphism `T : P → L` onto a lattice `L`, the fibers
`{T⁻¹({a}) : a ∈ L}` partition `P` and are the classes of the kernel quasi-congruence
`Setoid.ker T`, which satisfies `IsStarCondition`. -/
theorem fundamental_homomorphism_converse_of_wellFounded
    {P L : Type*} [PartialOrder P] [IsQuasiLattice P] [Lattice L]
    [WellFoundedLT P] [WellFoundedGT P] {T : P → L}
    (hsurj : Function.Surjective T) (hhom : IsQLatticeHom T) :
    Setoid.IsPartition {S : Set P | ∃ a : L, S = T ⁻¹' {a}} ∧
      (Setoid.ker T).classes = {S : Set P | ∃ a : L, S = T ⁻¹' {a}} ∧
      IsQuasiCongruence (Setoid.ker T) ∧ IsStarCondition (Setoid.ker T) :=
  ⟨isPartition_preimage_of_surjective hsurj, classes_ker_eq_range_preimage hsurj,
    isQuasiCongruence_ker hhom, isStarCondition_ker_of_wellFounded hhom⟩

/-- Finite-domain specialization of `fundamental_homomorphism_converse_of_wellFounded`. -/
theorem fundamental_homomorphism_converse_of_finite
    {P L : Type*} [PartialOrder P] [IsQuasiLattice P] [Lattice L] [Finite P] {T : P → L}
    (hsurj : Function.Surjective T) (hhom : IsQLatticeHom T) :
    Setoid.IsPartition {S : Set P | ∃ a : L, S = T ⁻¹' {a}} ∧
      (Setoid.ker T).classes = {S : Set P | ∃ a : L, S = T ⁻¹' {a}} ∧
      IsQuasiCongruence (Setoid.ker T) ∧ IsStarCondition (Setoid.ker T) :=
  fundamental_homomorphism_converse_of_wellFounded hsurj hhom

end HomomorphismConverse

/-! ### Non-degenerate joint benchmark on `(Bool × Bool) × Fig1Poset` -/

/-- The 32-element product quasi-lattice `(Bool × Bool) × Fig1Poset` is not a lattice. -/
theorem not_isLatticeOrder_boolProd_fig1Poset :
    ¬ IsLatticeOrder ((Bool × Bool) × Fig1Poset) := by
  intro h
  obtain ⟨u, hu⟩ := h.1 ((false, false), .x) ((false, false), .y)
  have hmin_ff : IsMinUpperBound {(false, false), (false, false)} (false, false) := by
    rw [Set.pair_eq_singleton]; exact IsLUB.isMinUpperBound isLUB_singleton
  have hu1 : IsMinUpperBound {((false, false), Fig1Poset.x), ((false, false), Fig1Poset.y)}
      ((false, false), Fig1Poset.xy) :=
    isMinUpperBound_prod_iff.mpr ⟨hmin_ff, fig1_xy_mem_minUpperBounds_x_y⟩
  have hu2 : IsMinUpperBound {((false, false), Fig1Poset.x), ((false, false), Fig1Poset.y)}
      ((false, false), Fig1Poset.x_yz) :=
    isMinUpperBound_prod_iff.mpr ⟨hmin_ff, fig1_x_yz_mem_minUpperBounds_x_y⟩
  have heq1 : ((false, false), Fig1Poset.xy) = u := (isMinUpperBound_iff_eq_of_isLUB hu).mp hu1
  have heq2 : ((false, false), Fig1Poset.x_yz) = u := (isMinUpperBound_iff_eq_of_isLUB hu).mp hu2
  have hxy : Fig1Poset.xy = Fig1Poset.x_yz := congrArg Prod.snd (heq1.trans heq2.symm)
  nomatch hxy

/-- First projection `(Bool × Bool) × Fig1Poset → Bool × Bool` is a quasi-lattice homomorphism from
a genuine non-lattice quasi-lattice onto the four-element diamond lattice `Bool × Bool`. -/
theorem isQLatticeHom_fst_boolProd_fig1Poset :
    IsQLatticeHom (Prod.fst : (Bool × Bool) × Fig1Poset → Bool × Bool) := isQLatticeHom_fst

/-- The kernel of `Prod.fst : (Bool × Bool) × Fig1Poset → Bool × Bool` satisfies
`IsStarCondition`. -/
theorem isStarCondition_ker_fst_boolProd_fig1Poset :
    IsStarCondition (Setoid.ker (Prod.fst : (Bool × Bool) × Fig1Poset → Bool × Bool)) :=
  isStarCondition_ker_of_finite isQLatticeHom_fst_boolProd_fig1Poset

/-- The quotient of `(Bool × Bool) × Fig1Poset` by `ker Prod.fst` is order-isomorphic to the
four-element diamond lattice `Bool × Bool`. -/
noncomputable def quotientKer_fst_boolProd_fig1Poset_orderIso :
    (kerQuasiCongruence (Prod.fst : (Bool × Bool) × Fig1Poset → Bool × Bool)
      isQLatticeHom_fst_boolProd_fig1Poset).Quotient ≃o Bool × Bool :=
  quotientKerOrderIso Prod.fst_surjective isQLatticeHom_fst_boolProd_fig1Poset

end Papers.arxiv_1905_04834

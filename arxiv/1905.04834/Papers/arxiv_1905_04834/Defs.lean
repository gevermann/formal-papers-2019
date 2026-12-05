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

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Minimal

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Quasi-Lattices, Setwise Quasi-Join and Quasi-Meet, and the Eight-Element Non-Associative Example

This module formalizes the foundational order-theoretic definitions and introductory example of
C. Ganesa Moorthy and SG. Karpagavalli, *"Reduction of Quasi-Lattices to Lattices"*
(`arXiv:1905.04834v1`), under standard Lean axioms.

Given a partially ordered set `P`, an element `a : P` is a maximal lower bound of `A ⊆ P` when `a`
is maximal in `lowerBounds A`, and dually `a` is a minimal upper bound of `A` when `a` is minimal
in `upperBounds A`. Extending pairwise minimal upper bounds and maximal lower bounds to subsets
`A, B ⊆ P` yields the set-valued quasi-join `qJoin A B` and quasi-meet `qMeet A B`. A partially
ordered set is a quasi-lattice (`IsQuasiLattice P`) when every pair of elements admits at least one
minimal upper bound and at least one maximal lower bound.

## Main declarations

* `Papers.arxiv_1905_04834.IsMaxLowerBound`, `Papers.arxiv_1905_04834.IsMinUpperBound`,
  `Papers.arxiv_1905_04834.maxLowerBounds`, `Papers.arxiv_1905_04834.minUpperBounds`:
  maximal lower bounds and minimal upper bounds of subsets of a partially ordered set.
* `Papers.arxiv_1905_04834.qJoin`, `Papers.arxiv_1905_04834.qMeet`:
  setwise quasi-join and quasi-meet operations on `Set P`, together with idempotence,
  commutativity, monotonicity, union/insertion distributivity, comparable-singleton evaluations,
  and `OrderDual` bridges.
* `Papers.arxiv_1905_04834.IsQuasiLattice`: typeclass asserting that every pair of elements has
  a minimal upper bound and a maximal lower bound, with absorption laws (`qJoin_qMeet_self`,
  `qMeet_qJoin_self_right`, `qMeet_qJoin_self`, `qJoin_qMeet_self_right`) and instances for
  `Pᵒᵈ`, `P × Q`, well-founded/finite bounded posets, and lattices.
* `Papers.arxiv_1905_04834.IsLatticeOrder`, `Papers.arxiv_1905_04834.IsLatticeOrder.toLattice`:
  existence of binary least upper bounds and greatest lower bounds on a `PartialOrder`, together
  with canonical conversion to a `Lattice` preserving the underlying `PartialOrder` definitionally.
* `Papers.arxiv_1905_04834.Fig1Poset`: the eight-element bounded quasi-lattice from Figure 1 of
  `arXiv:1905.04834v1`, proved not to be a lattice (`not_isLatticeOrder_fig1Poset`) and to fail
  associativity of `qJoin` (`fig1_qJoin_not_assoc`).

## Source correspondence

* Section 1 (`main.tex`, line 30): lattice and quasi-lattice definitions ->
  `IsLatticeOrder`, `IsQuasiLattice`, `instIsQuasiLatticeOfLattice`.
* Section 1 (`main.tex`, line 31): maximal lower bounds and minimal upper bounds ->
  `IsMaxLowerBound`, `IsMinUpperBound`, `isMaxLowerBound_iff_forall_and_not_exists_lt`,
  `isMinUpperBound_iff_forall_and_not_exists_lt`.
* Example 1.1 & Figure 1 (`main.tex`, lines 32–106): eight-element Hasse diagram ->
  `Fig1Poset`, `instIsQuasiLatticeFig1Poset`, `fig1_qJoin_x_y`, `not_isLatticeOrder_fig1Poset`,
  `fig1_qJoin_y_z`, `fig1_qJoin_x_qJoin_y_z`, `fig1_qJoin_qJoin_x_y_z`, `fig1_qJoin_not_assoc`.
* Section 2, Proposition 2.2 (`main.tex`, lines 116–127): setwise `A ∨ B` and `A ∧ B` operations,
  nonemptiness characterization of quasi-lattices, and identities `(A1)`–`(A6)` ->
  `qJoin`, `qMeet`, `isQuasiLattice_iff_qJoin_qMeet_nonempty`, `qJoin_singleton_self`,
  `qMeet_singleton_self`, `qJoin_comm`, `qMeet_comm`, `qJoin_qMeet_self`,
  `qMeet_qJoin_self_right`, `qMeet_qJoin_self`, `qJoin_qMeet_self_right`.

## Formalization Notes

* In Section 1 (`main.tex`, line 30), the introductory prose writes *"Every quasi-lattice is a
  lattice"* as a typographical transposition for *"Every lattice is a quasi-lattice"*; Example 1.1
  (`main.tex`, lines 32–106) immediately exhibits a finite quasi-lattice that is not a lattice
  (`instIsQuasiLatticeFig1Poset`, `not_isLatticeOrder_fig1Poset`), while
  `instIsQuasiLatticeOfLattice` formalizes that every lattice is a quasi-lattice.
-/

@[expose] public section

namespace Papers.arxiv_1905_04834

/-! ### Maximal lower bounds and minimal upper bounds -/

section Bounds

variable {P : Type*} [PartialOrder P]

/-- An element `a` of a partially ordered set `P` is a maximal lower bound of `A ⊆ P` if `a` is
maximal among the lower bounds of `A`. -/
def IsMaxLowerBound (A : Set P) (a : P) : Prop :=
  Maximal (· ∈ lowerBounds A) a

/-- An element `a` of a partially ordered set `P` is a minimal upper bound of `A ⊆ P` if `a` is
minimal among the upper bounds of `A`. -/
def IsMinUpperBound (A : Set P) (a : P) : Prop :=
  Minimal (· ∈ upperBounds A) a

/-- The set of all maximal lower bounds of a subset `A` of a partially ordered set. -/
def maxLowerBounds (A : Set P) : Set P :=
  {a | IsMaxLowerBound A a}

/-- The set of all minimal upper bounds of a subset `A` of a partially ordered set. -/
def minUpperBounds (A : Set P) : Set P :=
  {a | IsMinUpperBound A a}

theorem isMaxLowerBound_def (A : Set P) (a : P) :
    IsMaxLowerBound A a = Maximal (· ∈ lowerBounds A) a := rfl

theorem isMinUpperBound_def (A : Set P) (a : P) :
    IsMinUpperBound A a = Minimal (· ∈ upperBounds A) a := rfl

theorem maxLowerBounds_def (A : Set P) : maxLowerBounds A = {a | IsMaxLowerBound A a} := rfl

theorem minUpperBounds_def (A : Set P) : minUpperBounds A = {a | IsMinUpperBound A a} := rfl

@[simp, grind =]
theorem mem_maxLowerBounds {A : Set P} {a : P} :
    a ∈ maxLowerBounds A ↔ IsMaxLowerBound A a := Iff.rfl

@[simp, grind =]
theorem mem_minUpperBounds {A : Set P} {a : P} :
    a ∈ minUpperBounds A ↔ IsMinUpperBound A a := Iff.rfl

@[simp, grind =]
theorem isMaxLowerBound_iff {A : Set P} {a : P} :
    IsMaxLowerBound A a ↔ a ∈ lowerBounds A ∧ ∀ ⦃d⦄, d ∈ lowerBounds A → a ≤ d → d ≤ a := Iff.rfl

@[simp, grind =]
theorem isMinUpperBound_iff {A : Set P} {a : P} :
    IsMinUpperBound A a ↔ a ∈ upperBounds A ∧ ∀ ⦃d⦄, d ∈ upperBounds A → d ≤ a → a ≤ d := Iff.rfl

/-- Strict-order characterization of a maximal lower bound: `a` bounds every element of `A` from
below and no lower bound of `A` is strictly greater than `a`. -/
theorem isMaxLowerBound_iff_forall_and_not_exists_lt {A : Set P} {a : P} :
    IsMaxLowerBound A a ↔ (∀ x ∈ A, a ≤ x) ∧ ¬ ∃ d, (∀ x ∈ A, d ≤ x) ∧ a < d := by
  rw [isMaxLowerBound_def, maximal_iff_forall_gt, mem_lowerBounds]
  exact ⟨fun ⟨ha, hmax⟩ ↦ ⟨ha, fun ⟨_, hd, had⟩ ↦ hmax had hd⟩,
    fun ⟨ha, hno⟩ ↦ ⟨ha, fun d had hd ↦ hno ⟨d, hd, had⟩⟩⟩

/-- Strict-order characterization of a minimal upper bound: `a` bounds every element of `A` from
above and no upper bound of `A` is strictly less than `a`. -/
theorem isMinUpperBound_iff_forall_and_not_exists_lt {A : Set P} {a : P} :
    IsMinUpperBound A a ↔ (∀ x ∈ A, x ≤ a) ∧ ¬ ∃ d, (∀ x ∈ A, x ≤ d) ∧ d < a := by
  rw [isMinUpperBound_def, minimal_iff_forall_lt, mem_upperBounds]
  exact ⟨fun ⟨ha, hmin⟩ ↦ ⟨ha, fun ⟨_, hd, hda⟩ ↦ hmin hda hd⟩,
    fun ⟨ha, hno⟩ ↦ ⟨ha, fun d hda hd ↦ hno ⟨d, hd, hda⟩⟩⟩

/-- Characterization of a maximal lower bound of a two-element set `{x, y}`. -/
theorem isMaxLowerBound_pair_iff {x y a : P} :
    IsMaxLowerBound {x, y} a ↔ a ≤ x ∧ a ≤ y ∧ ∀ ⦃d⦄, d ≤ x → d ≤ y → a ≤ d → d = a := by
  rw [isMaxLowerBound_iff]
  simp only [lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    forall_eq_or_imp, forall_eq]
  exact ⟨fun ⟨⟨hax, hay⟩, hmax⟩ ↦
      ⟨hax, hay, fun d hdx hdy had ↦ (hmax ⟨hdx, hdy⟩ had).antisymm had⟩,
    fun ⟨hax, hay, hmax⟩ ↦ ⟨⟨hax, hay⟩, fun d ⟨hdx, hdy⟩ had ↦ (hmax hdx hdy had).le⟩⟩

/-- Characterization of a minimal upper bound of a two-element set `{x, y}`. -/
theorem isMinUpperBound_pair_iff {x y a : P} :
    IsMinUpperBound {x, y} a ↔ x ≤ a ∧ y ≤ a ∧ ∀ ⦃d⦄, x ≤ d → y ≤ d → d ≤ a → d = a := by
  rw [isMinUpperBound_iff]
  simp only [upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    forall_eq_or_imp, forall_eq]
  exact ⟨fun ⟨⟨hxa, hya⟩, hmin⟩ ↦
      ⟨hxa, hya, fun d hxd hyd hda ↦ hda.antisymm (hmin ⟨hxd, hyd⟩ hda)⟩,
    fun ⟨hxa, hya, hmin⟩ ↦ ⟨⟨hxa, hya⟩, fun d ⟨hxd, hyd⟩ hda ↦ (hmin hxd hyd hda).ge⟩⟩

/-- A maximal lower bound of `{x, y}` is less than or equal to `x`. -/
theorem IsMaxLowerBound.left {x y a : P} (h : IsMaxLowerBound {x, y} a) : a ≤ x :=
  (isMaxLowerBound_pair_iff.mp h).1

/-- A maximal lower bound of `{x, y}` is less than or equal to `y`. -/
theorem IsMaxLowerBound.right {x y a : P} (h : IsMaxLowerBound {x, y} a) : a ≤ y :=
  (isMaxLowerBound_pair_iff.mp h).2.1

/-- Any lower bound `d` of `{x, y}` satisfying `a ≤ d` equals the maximal lower bound `a`. -/
theorem IsMaxLowerBound.eq_of_le {x y a d : P} (h : IsMaxLowerBound {x, y} a)
    (hdx : d ≤ x) (hdy : d ≤ y) (had : a ≤ d) : d = a :=
  (isMaxLowerBound_pair_iff.mp h).2.2 hdx hdy had

/-- A minimal upper bound of `{x, y}` is greater than or equal to `x`. -/
theorem IsMinUpperBound.left {x y a : P} (h : IsMinUpperBound {x, y} a) : x ≤ a :=
  (isMinUpperBound_pair_iff.mp h).1

/-- A minimal upper bound of `{x, y}` is greater than or equal to `y`. -/
theorem IsMinUpperBound.right {x y a : P} (h : IsMinUpperBound {x, y} a) : y ≤ a :=
  (isMinUpperBound_pair_iff.mp h).2.1

/-- Any upper bound `d` of `{x, y}` satisfying `d ≤ a` equals the minimal upper bound `a`. -/
theorem IsMinUpperBound.eq_of_ge {x y a d : P} (h : IsMinUpperBound {x, y} a)
    (hxd : x ≤ d) (hyd : y ≤ d) (hda : d ≤ a) : d = a :=
  (isMinUpperBound_pair_iff.mp h).2.2 hxd hyd hda

/-- Symmetry of maximal lower bounds for unordered pairs. -/
theorem isMaxLowerBound_pair_comm {x y a : P} :
    IsMaxLowerBound {x, y} a ↔ IsMaxLowerBound {y, x} a := by rw [Set.pair_comm]

/-- Symmetry of minimal upper bounds for unordered pairs. -/
theorem isMinUpperBound_pair_comm {x y a : P} :
    IsMinUpperBound {x, y} a ↔ IsMinUpperBound {y, x} a := by rw [Set.pair_comm]

/-- Symmetry of `IsMaxLowerBound` on pairs as an implication. -/
theorem IsMaxLowerBound.symm {x y a : P} (h : IsMaxLowerBound {x, y} a) :
    IsMaxLowerBound {y, x} a := isMaxLowerBound_pair_comm.mp h

/-- Symmetry of `IsMinUpperBound` on pairs as an implication. -/
theorem IsMinUpperBound.symm {x y a : P} (h : IsMinUpperBound {x, y} a) :
    IsMinUpperBound {y, x} a := isMinUpperBound_pair_comm.mp h

/-- Every greatest lower bound of a set is a maximal lower bound of that set. -/
theorem IsGLB.isMaxLowerBound {A : Set P} {a : P} (h : IsGLB A a) : IsMaxLowerBound A a :=
  ⟨h.1, fun _ hd _ ↦ h.2 hd⟩

/-- Every least upper bound of a set is a minimal upper bound of that set. -/
theorem IsLUB.isMinUpperBound {A : Set P} {a : P} (h : IsLUB A a) : IsMinUpperBound A a :=
  ⟨h.1, fun _ hd _ ↦ h.2 hd⟩

/-- If `A` has a greatest lower bound `g`, then `g` is the unique maximal lower bound of `A`. -/
theorem isMaxLowerBound_iff_eq_of_isGLB {A : Set P} {a g : P} (hg : IsGLB A g) :
    IsMaxLowerBound A a ↔ a = g := by
  refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ IsGLB.isMaxLowerBound hg⟩
  have hag : a ≤ g := hg.2 ha.1
  exact le_antisymm hag (ha.2 hg.1 hag)

/-- If `A` has a least upper bound `u`, then `u` is the unique minimal upper bound of `A`. -/
theorem isMinUpperBound_iff_eq_of_isLUB {A : Set P} {a u : P} (hu : IsLUB A u) :
    IsMinUpperBound A a ↔ a = u := by
  refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ IsLUB.isMinUpperBound hu⟩
  have hua : u ≤ a := hu.2 ha.1
  exact le_antisymm (ha.2 hu.1 hua) hua

/-- Order-duality bridge: minimal upper bounds in `Pᵒᵈ` are maximal lower bounds in `P`. -/
theorem isMinUpperBound_toDual_iff {A : Set P} {a : P} :
    IsMinUpperBound (OrderDual.ofDual ⁻¹' A) (OrderDual.toDual a) ↔ IsMaxLowerBound A a :=
  Iff.rfl

/-- Order-duality bridge: maximal lower bounds in `Pᵒᵈ` are minimal upper bounds in `P`. -/
theorem isMaxLowerBound_toDual_iff {A : Set P} {a : P} :
    IsMaxLowerBound (OrderDual.ofDual ⁻¹' A) (OrderDual.toDual a) ↔ IsMinUpperBound A a :=
  Iff.rfl

/-- Order-duality bridge for minimal upper bounds of pairs in `Pᵒᵈ`. -/
theorem isMinUpperBound_pair_toDual_iff {x y a : P} :
    IsMinUpperBound {OrderDual.toDual x, OrderDual.toDual y} (OrderDual.toDual a) ↔
      IsMaxLowerBound {x, y} a := by
  have hset : ({OrderDual.toDual x, OrderDual.toDual y} : Set Pᵒᵈ) =
      OrderDual.ofDual ⁻¹' {x, y} := by
    ext z
    rfl
  rw [hset, isMinUpperBound_toDual_iff]

/-- Order-duality bridge for maximal lower bounds of pairs in `Pᵒᵈ`. -/
theorem isMaxLowerBound_pair_toDual_iff {x y a : P} :
    IsMaxLowerBound {OrderDual.toDual x, OrderDual.toDual y} (OrderDual.toDual a) ↔
      IsMinUpperBound {x, y} a := by
  have hset : ({OrderDual.toDual x, OrderDual.toDual y} : Set Pᵒᵈ) =
      OrderDual.ofDual ⁻¹' {x, y} := by
    ext z
    rfl
  rw [hset, isMaxLowerBound_toDual_iff]

end Bounds

/-! ### Setwise quasi-join and quasi-meet -/

section QJoinQMeet

variable {P : Type*} [PartialOrder P]

/-- The setwise quasi-join `A ∨ B` of two subsets `A, B ⊆ P`, consisting of all minimal upper
bounds of pairs `{a, b}` with `a ∈ A` and `b ∈ B`. -/
def qJoin (A B : Set P) : Set P :=
  {u | ∃ a ∈ A, ∃ b ∈ B, IsMinUpperBound {a, b} u}

/-- The setwise quasi-meet `A ∧ B` of two subsets `A, B ⊆ P`, consisting of all maximal lower
bounds of pairs `{a, b}` with `a ∈ A` and `b ∈ B`. -/
def qMeet (A B : Set P) : Set P :=
  {l | ∃ a ∈ A, ∃ b ∈ B, IsMaxLowerBound {a, b} l}

theorem qJoin_def (A B : Set P) :
    qJoin A B = {u | ∃ a ∈ A, ∃ b ∈ B, IsMinUpperBound {a, b} u} := rfl

theorem qMeet_def (A B : Set P) :
    qMeet A B = {l | ∃ a ∈ A, ∃ b ∈ B, IsMaxLowerBound {a, b} l} := rfl

@[simp, grind =]
theorem mem_qJoin {A B : Set P} {u : P} :
    u ∈ qJoin A B ↔ ∃ a ∈ A, ∃ b ∈ B, IsMinUpperBound {a, b} u := Iff.rfl

@[simp, grind =]
theorem mem_qMeet {A B : Set P} {l : P} :
    l ∈ qMeet A B ↔ ∃ a ∈ A, ∃ b ∈ B, IsMaxLowerBound {a, b} l := Iff.rfl

/-- Membership in the quasi-join of two singletons reduces to `IsMinUpperBound`. -/
theorem mem_qJoin_singleton {a b u : P} :
    u ∈ qJoin {a} {b} ↔ IsMinUpperBound {a, b} u := by
  simp only [mem_qJoin, Set.mem_singleton_iff, exists_eq_left]

/-- Membership in the quasi-meet of two singletons reduces to `IsMaxLowerBound`. -/
theorem mem_qMeet_singleton {a b l : P} :
    l ∈ qMeet {a} {b} ↔ IsMaxLowerBound {a, b} l := by
  simp only [mem_qMeet, Set.mem_singleton_iff, exists_eq_left]

/-- Membership in `qJoin {a} B` when the left argument is a singleton. -/
theorem mem_qJoin_singleton_left {a u : P} {B : Set P} :
    u ∈ qJoin {a} B ↔ ∃ b ∈ B, IsMinUpperBound {a, b} u := by
  simp only [mem_qJoin, Set.mem_singleton_iff, exists_eq_left]

/-- Membership in `qJoin A {b}` when the right argument is a singleton. -/
theorem mem_qJoin_singleton_right {A : Set P} {b u : P} :
    u ∈ qJoin A {b} ↔ ∃ a ∈ A, IsMinUpperBound {a, b} u := by
  simp only [mem_qJoin, Set.mem_singleton_iff, exists_eq_left]

/-- Membership in `qMeet {a} B` when the left argument is a singleton. -/
theorem mem_qMeet_singleton_left {a l : P} {B : Set P} :
    l ∈ qMeet {a} B ↔ ∃ b ∈ B, IsMaxLowerBound {a, b} l := by
  simp only [mem_qMeet, Set.mem_singleton_iff, exists_eq_left]

/-- Membership in `qMeet A {b}` when the right argument is a singleton. -/
theorem mem_qMeet_singleton_right {A : Set P} {b l : P} :
    l ∈ qMeet A {b} ↔ ∃ a ∈ A, IsMaxLowerBound {a, b} l := by
  simp only [mem_qMeet, Set.mem_singleton_iff, exists_eq_left]

/-- The quasi-join of `{a}` and `{b}` equals `minUpperBounds {a, b}`. -/
theorem qJoin_singleton_singleton (a b : P) : qJoin {a} {b} = minUpperBounds {a, b} := by
  ext u; rw [mem_qJoin_singleton, mem_minUpperBounds]

/-- The quasi-meet of `{a}` and `{b}` equals `maxLowerBounds {a, b}`. -/
theorem qMeet_singleton_singleton (a b : P) : qMeet {a} {b} = maxLowerBounds {a, b} := by
  ext l; rw [mem_qMeet_singleton, mem_maxLowerBounds]

@[simp] theorem qJoin_empty_left (A : Set P) : qJoin ∅ A = ∅ := by ext; simp
@[simp] theorem qJoin_empty_right (A : Set P) : qJoin A ∅ = ∅ := by ext; simp
@[simp] theorem qMeet_empty_left (A : Set P) : qMeet ∅ A = ∅ := by ext; simp
@[simp] theorem qMeet_empty_right (A : Set P) : qMeet A ∅ = ∅ := by ext; simp

/-- Setwise quasi-join is commutative. -/
theorem qJoin_comm (A B : Set P) : qJoin A B = qJoin B A := by
  ext u
  simp only [mem_qJoin, isMinUpperBound_iff]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    rw [Set.pair_comm] at h
    exact ⟨b, hb, a, ha, h⟩
  · rintro ⟨b, hb, a, ha, h⟩
    rw [Set.pair_comm] at h
    exact ⟨a, ha, b, hb, h⟩

/-- Setwise quasi-meet is commutative. -/
theorem qMeet_comm (A B : Set P) : qMeet A B = qMeet B A := by
  ext l
  simp only [mem_qMeet, isMaxLowerBound_iff]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    rw [Set.pair_comm] at h
    exact ⟨b, hb, a, ha, h⟩
  · rintro ⟨b, hb, a, ha, h⟩
    rw [Set.pair_comm] at h
    exact ⟨a, ha, b, hb, h⟩

/-- Setwise quasi-join is monotone with respect to subset inclusion in both arguments. -/
theorem qJoin_mono {A₁ A₂ B₁ B₂ : Set P} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    qJoin A₁ B₁ ⊆ qJoin A₂ B₂ := by
  rintro u ⟨a, ha, b, hb, hu⟩
  exact ⟨a, hA ha, b, hB hb, hu⟩

/-- Setwise quasi-meet is monotone with respect to subset inclusion in both arguments. -/
theorem qMeet_mono {A₁ A₂ B₁ B₂ : Set P} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    qMeet A₁ B₁ ⊆ qMeet A₂ B₂ := by
  rintro l ⟨a, ha, b, hb, hl⟩
  exact ⟨a, hA ha, b, hB hb, hl⟩

/-- Setwise quasi-join distributes over binary union on the left. -/
theorem qJoin_union_left (A₁ A₂ B : Set P) :
    qJoin (A₁ ∪ A₂) B = qJoin A₁ B ∪ qJoin A₂ B := by
  ext u
  simp only [mem_qJoin, Set.mem_union, or_and_right, exists_or]

/-- Setwise quasi-join distributes over binary union on the right. -/
theorem qJoin_union_right (A B₁ B₂ : Set P) :
    qJoin A (B₁ ∪ B₂) = qJoin A B₁ ∪ qJoin A B₂ := by
  rw [qJoin_comm, qJoin_union_left, qJoin_comm B₁, qJoin_comm B₂]

/-- Setwise quasi-meet distributes over binary union on the left. -/
theorem qMeet_union_left (A₁ A₂ B : Set P) :
    qMeet (A₁ ∪ A₂) B = qMeet A₁ B ∪ qMeet A₂ B := by
  ext l
  simp only [mem_qMeet, Set.mem_union, or_and_right, exists_or]

/-- Setwise quasi-meet distributes over binary union on the right. -/
theorem qMeet_union_right (A B₁ B₂ : Set P) :
    qMeet A (B₁ ∪ B₂) = qMeet A B₁ ∪ qMeet A B₂ := by
  rw [qMeet_comm, qMeet_union_left, qMeet_comm B₁, qMeet_comm B₂]

/-- Decomposition of `qJoin (insert a A) B` into `qJoin {a} B ∪ qJoin A B`. -/
theorem qJoin_insert_left (a : P) (A B : Set P) :
    qJoin (insert a A) B = qJoin {a} B ∪ qJoin A B := by
  rw [← Set.singleton_union, qJoin_union_left]

/-- Decomposition of `qJoin A (insert b B)` into `qJoin A {b} ∪ qJoin A B`. -/
theorem qJoin_insert_right (A : Set P) (b : P) (B : Set P) :
    qJoin A (insert b B) = qJoin A {b} ∪ qJoin A B := by
  rw [← Set.singleton_union, qJoin_union_right]

/-- Decomposition of `qMeet (insert a A) B` into `qMeet {a} B ∪ qMeet A B`. -/
theorem qMeet_insert_left (a : P) (A B : Set P) :
    qMeet (insert a A) B = qMeet {a} B ∪ qMeet A B := by
  rw [← Set.singleton_union, qMeet_union_left]

/-- Decomposition of `qMeet A (insert b B)` into `qMeet A {b} ∪ qMeet A B`. -/
theorem qMeet_insert_right (A : Set P) (b : P) (B : Set P) :
    qMeet A (insert b B) = qMeet A {b} ∪ qMeet A B := by
  rw [← Set.singleton_union, qMeet_union_right]

/-- Pointwise indexed-union expansion of `qJoin A B`. -/
theorem qJoin_eq_biUnion (A B : Set P) :
    qJoin A B = ⋃ a ∈ A, ⋃ b ∈ B, qJoin {a} {b} := by
  ext u
  simp only [mem_qJoin, Set.mem_iUnion, exists_prop, Set.mem_singleton_iff, exists_eq_left]

/-- Pointwise indexed-union expansion of `qMeet A B`. -/
theorem qMeet_eq_biUnion (A B : Set P) :
    qMeet A B = ⋃ a ∈ A, ⋃ b ∈ B, qMeet {a} {b} := by
  ext l
  simp only [mem_qMeet, Set.mem_iUnion, exists_prop, Set.mem_singleton_iff, exists_eq_left]

/-- When `a ≤ b`, the quasi-join of `{a}` and `{b}` is the singleton `{b}`. -/
theorem qJoin_singleton_of_le {a b : P} (h : a ≤ b) : qJoin {a} {b} = {b} := by
  ext u
  rw [mem_qJoin_singleton, Set.mem_singleton_iff, isMinUpperBound_pair_iff]
  constructor
  · rintro ⟨_, hbu, hmin⟩
    exact (hmin h le_rfl hbu).symm
  · rintro rfl
    exact ⟨h, le_rfl, fun d _ hbd hdb ↦ le_antisymm hdb hbd⟩

/-- When `b ≤ a`, the quasi-join of `{a}` and `{b}` is the singleton `{a}`. -/
theorem qJoin_singleton_of_ge {a b : P} (h : b ≤ a) : qJoin {a} {b} = {a} := by
  rw [qJoin_comm, qJoin_singleton_of_le h]

/-- When `a ≤ b`, the quasi-meet of `{a}` and `{b}` is the singleton `{a}`. -/
theorem qMeet_singleton_of_le {a b : P} (h : a ≤ b) : qMeet {a} {b} = {a} := by
  ext l
  rw [mem_qMeet_singleton, Set.mem_singleton_iff, isMaxLowerBound_pair_iff]
  constructor
  · rintro ⟨hla, _, hmax⟩
    exact (hmax le_rfl h hla).symm
  · rintro rfl
    exact ⟨le_rfl, h, fun d hda _ had ↦ le_antisymm hda had⟩

/-- When `b ≤ a`, the quasi-meet of `{a}` and `{b}` is the singleton `{b}`. -/
theorem qMeet_singleton_of_ge {a b : P} (h : b ≤ a) : qMeet {a} {b} = {b} := by
  rw [qMeet_comm, qMeet_singleton_of_le h]

/-- In any partial order, `qJoin {a} {b} = {b}` holds if and only if `a ≤ b`. -/
theorem qJoin_singleton_eq_right_iff {a b : P} : qJoin {a} {b} = {b} ↔ a ≤ b := by
  constructor
  · intro h
    have hb : b ∈ qJoin {a} {b} := by rw [h]; exact Set.mem_singleton b
    exact (mem_qJoin_singleton.mp hb).left
  · exact qJoin_singleton_of_le

/-- In any partial order, `qJoin {a} {b} = {a}` holds if and only if `b ≤ a`. -/
theorem qJoin_singleton_eq_left_iff {a b : P} : qJoin {a} {b} = {a} ↔ b ≤ a := by
  rw [qJoin_comm, qJoin_singleton_eq_right_iff]

/-- In any partial order, `qMeet {a} {b} = {a}` holds if and only if `a ≤ b`. -/
theorem qMeet_singleton_eq_left_iff {a b : P} : qMeet {a} {b} = {a} ↔ a ≤ b := by
  constructor
  · intro h
    have ha : a ∈ qMeet {a} {b} := by rw [h]; exact Set.mem_singleton a
    exact (mem_qMeet_singleton.mp ha).right
  · exact qMeet_singleton_of_le

/-- In any partial order, `qMeet {a} {b} = {b}` holds if and only if `b ≤ a`. -/
theorem qMeet_singleton_eq_right_iff {a b : P} : qMeet {a} {b} = {b} ↔ b ≤ a := by
  rw [qMeet_comm, qMeet_singleton_eq_left_iff]

/-- Idempotence of quasi-join on singletons: `{a} ∨ {a} = {a}`. -/
@[simp]
theorem qJoin_singleton_self (a : P) : qJoin {a} {a} = {a} :=
  qJoin_singleton_of_le le_rfl

/-- Idempotence of quasi-meet on singletons: `{a} ∧ {a} = {a}`. -/
@[simp]
theorem qMeet_singleton_self (a : P) : qMeet {a} {a} = {a} :=
  qMeet_singleton_of_le le_rfl

/-- Order-duality bridge: `ofDual ⁻¹' qJoin A B = qMeet (ofDual ⁻¹' A) (ofDual ⁻¹' B)`. -/
theorem preimage_ofDual_qJoin (A B : Set P) :
    OrderDual.ofDual ⁻¹' qJoin A B =
      qMeet (OrderDual.ofDual ⁻¹' A) (OrderDual.ofDual ⁻¹' B) := by
  ext x
  simp only [Set.mem_preimage, mem_qJoin, mem_qMeet]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨OrderDual.toDual a, ha, OrderDual.toDual b, hb, isMaxLowerBound_pair_toDual_iff.mpr h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨OrderDual.ofDual a, ha, OrderDual.ofDual b, hb, isMaxLowerBound_pair_toDual_iff.mp h⟩

/-- Order-duality bridge: `ofDual ⁻¹' qMeet A B = qJoin (ofDual ⁻¹' A) (ofDual ⁻¹' B)`. -/
theorem preimage_ofDual_qMeet (A B : Set P) :
    OrderDual.ofDual ⁻¹' qMeet A B =
      qJoin (OrderDual.ofDual ⁻¹' A) (OrderDual.ofDual ⁻¹' B) := by
  ext x
  simp only [Set.mem_preimage, mem_qJoin, mem_qMeet]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨OrderDual.toDual a, ha, OrderDual.toDual b, hb, isMinUpperBound_pair_toDual_iff.mpr h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨OrderDual.ofDual a, ha, OrderDual.ofDual b, hb, isMinUpperBound_pair_toDual_iff.mp h⟩

/-- Order-duality bridge: `toDual ⁻¹' qJoin A B = qMeet (toDual ⁻¹' A) (toDual ⁻¹' B)`. -/
theorem preimage_toDual_qJoin (A B : Set Pᵒᵈ) :
    OrderDual.toDual ⁻¹' qJoin A B =
      qMeet (OrderDual.toDual ⁻¹' A) (OrderDual.toDual ⁻¹' B) :=
  preimage_ofDual_qJoin (P := Pᵒᵈ) A B

/-- Order-duality bridge: `toDual ⁻¹' qMeet A B = qJoin (toDual ⁻¹' A) (toDual ⁻¹' B)`. -/
theorem preimage_toDual_qMeet (A B : Set Pᵒᵈ) :
    OrderDual.toDual ⁻¹' qMeet A B =
      qJoin (OrderDual.toDual ⁻¹' A) (OrderDual.toDual ⁻¹' B) :=
  preimage_ofDual_qMeet (P := Pᵒᵈ) A B

/-- Quasi-join of dual singletons in `Pᵒᵈ` equals the dual preimage of `qMeet {a} {b}`. -/
theorem qJoin_toDual_singleton (a b : P) :
    qJoin {OrderDual.toDual a} {OrderDual.toDual b} = OrderDual.ofDual ⁻¹' qMeet {a} {b} := by
  ext x
  rw [mem_qJoin_singleton, Set.mem_preimage, mem_qMeet_singleton]
  exact isMinUpperBound_pair_toDual_iff (a := OrderDual.ofDual x)

/-- Quasi-meet of dual singletons in `Pᵒᵈ` equals the dual preimage of `qJoin {a} {b}`. -/
theorem qMeet_toDual_singleton (a b : P) :
    qMeet {OrderDual.toDual a} {OrderDual.toDual b} = OrderDual.ofDual ⁻¹' qJoin {a} {b} := by
  ext x
  rw [mem_qMeet_singleton, Set.mem_preimage, mem_qJoin_singleton]
  exact isMaxLowerBound_pair_toDual_iff (a := OrderDual.ofDual x)

end QJoinQMeet

/-! ### Quasi-lattices and absorption laws -/

/-- A partially ordered set `P` is a quasi-lattice if every pair of elements in `P` admits at least
one minimal upper bound and at least one maximal lower bound. -/
class IsQuasiLattice (P : Type*) [PartialOrder P] : Prop where
  /-- Every pair of elements admits a minimal upper bound. -/
  exists_isMinUpperBound : ∀ x y : P, ∃ u, IsMinUpperBound {x, y} u
  /-- Every pair of elements admits a maximal lower bound. -/
  exists_isMaxLowerBound : ∀ x y : P, ∃ l, IsMaxLowerBound {x, y} l

section QuasiLatticeAPI

variable {P : Type*} [PartialOrder P]

/-- A partially ordered set is a quasi-lattice if and only if `{a} ∨ {b}` and `{a} ∧ {b}` are
nonempty subsets for all `a, b : P`. -/
theorem isQuasiLattice_iff_qJoin_qMeet_nonempty :
    IsQuasiLattice P ↔ ∀ a b : P, (qJoin {a} {b}).Nonempty ∧ (qMeet {a} {b}).Nonempty := by
  constructor
  · intro h a b
    obtain ⟨u, hu⟩ := h.exists_isMinUpperBound a b
    obtain ⟨l, hl⟩ := h.exists_isMaxLowerBound a b
    exact ⟨⟨u, mem_qJoin_singleton.mpr hu⟩, ⟨l, mem_qMeet_singleton.mpr hl⟩⟩
  · intro h
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · obtain ⟨u, hu⟩ := (h a b).1
      exact ⟨u, mem_qJoin_singleton.mp hu⟩
    · obtain ⟨l, hl⟩ := (h a b).2
      exact ⟨l, mem_qMeet_singleton.mp hl⟩

section WithIsQuasiLattice

variable [IsQuasiLattice P]

/-- In a quasi-lattice, `{x} ∨ {y}` is nonempty for every pair `x, y`. -/
theorem qJoin_singleton_nonempty (x y : P) : (qJoin {x} {y}).Nonempty :=
  let ⟨u, hu⟩ := IsQuasiLattice.exists_isMinUpperBound x y
  ⟨u, mem_qJoin_singleton.mpr hu⟩

/-- In a quasi-lattice, `{x} ∧ {y}` is nonempty for every pair `x, y`. -/
theorem qMeet_singleton_nonempty (x y : P) : (qMeet {x} {y}).Nonempty :=
  let ⟨l, hl⟩ := IsQuasiLattice.exists_isMaxLowerBound x y
  ⟨l, mem_qMeet_singleton.mpr hl⟩

/-- In a quasi-lattice, `qJoin A B` is nonempty whenever both `A` and `B` are nonempty. -/
theorem qJoin_nonempty {A B : Set P} (hA : A.Nonempty) (hB : B.Nonempty) :
    (qJoin A B).Nonempty := by
  obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
  obtain ⟨u, hu⟩ := IsQuasiLattice.exists_isMinUpperBound a b
  exact ⟨u, a, ha, b, hb, hu⟩

/-- In a quasi-lattice, `qMeet A B` is nonempty whenever both `A` and `B` are nonempty. -/
theorem qMeet_nonempty {A B : Set P} (hA : A.Nonempty) (hB : B.Nonempty) :
    (qMeet A B).Nonempty := by
  obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
  obtain ⟨l, hl⟩ := IsQuasiLattice.exists_isMaxLowerBound a b
  exact ⟨l, a, ha, b, hb, hl⟩

/-- Absorption identity `{a} ∨ ({a} ∧ {b}) = {a}` in any quasi-lattice. -/
theorem qJoin_qMeet_self (a b : P) : qJoin {a} (qMeet {a} {b}) = {a} := by
  ext u
  rw [mem_qJoin_singleton_left, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, hl, hu⟩
    have hla : l ≤ a := (mem_qMeet_singleton.mp hl).left
    have hu' : u ∈ qJoin {a} {l} := mem_qJoin_singleton.mpr hu
    rwa [qJoin_singleton_of_ge hla, Set.mem_singleton_iff] at hu'
  · intro hu
    rw [hu]
    obtain ⟨l, hl⟩ := qMeet_singleton_nonempty a b
    have hla : l ≤ a := (mem_qMeet_singleton.mp hl).left
    have ha : a ∈ qJoin {a} {l} := by rw [qJoin_singleton_of_ge hla]; exact Set.mem_singleton a
    exact ⟨l, hl, mem_qJoin_singleton.mp ha⟩

/-- Absorption identity `({a} ∧ {b}) ∨ {a} = {a}` in any quasi-lattice. -/
theorem qMeet_qJoin_self_right (a b : P) : qJoin (qMeet {a} {b}) {a} = {a} := by
  rw [qJoin_comm, qJoin_qMeet_self]

/-- Absorption identity `{a} ∧ ({a} ∨ {b}) = {a}` in any quasi-lattice. -/
theorem qMeet_qJoin_self (a b : P) : qMeet {a} (qJoin {a} {b}) = {a} := by
  ext l
  rw [mem_qMeet_singleton_left, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, hl⟩
    have hau : a ≤ u := (mem_qJoin_singleton.mp hu).left
    have hl' : l ∈ qMeet {a} {u} := mem_qMeet_singleton.mpr hl
    rwa [qMeet_singleton_of_le hau, Set.mem_singleton_iff] at hl'
  · intro hl
    rw [hl]
    obtain ⟨u, hu⟩ := qJoin_singleton_nonempty a b
    have hau : a ≤ u := (mem_qJoin_singleton.mp hu).left
    have ha : a ∈ qMeet {a} {u} := by rw [qMeet_singleton_of_le hau]; exact Set.mem_singleton a
    exact ⟨u, hu, mem_qMeet_singleton.mp ha⟩

/-- Absorption identity `({a} ∨ {b}) ∧ {a} = {a}` in any quasi-lattice. -/
theorem qJoin_qMeet_self_right (a b : P) : qMeet (qJoin {a} {b}) {a} = {a} := by
  rw [qMeet_comm, qMeet_qJoin_self]

/-- The order dual of a quasi-lattice is a quasi-lattice. -/
instance instIsQuasiLatticeOrderDual : IsQuasiLattice Pᵒᵈ where
  exists_isMinUpperBound x y := by
    obtain ⟨l, hl⟩ := IsQuasiLattice.exists_isMaxLowerBound (P := P)
      (OrderDual.ofDual x) (OrderDual.ofDual y)
    refine ⟨OrderDual.toDual l, ?_⟩
    change IsMinUpperBound {OrderDual.toDual (OrderDual.ofDual x),
      OrderDual.toDual (OrderDual.ofDual y)} (OrderDual.toDual l)
    exact isMinUpperBound_pair_toDual_iff.mpr hl
  exists_isMaxLowerBound x y := by
    obtain ⟨u, hu⟩ := IsQuasiLattice.exists_isMinUpperBound (P := P)
      (OrderDual.ofDual x) (OrderDual.ofDual y)
    refine ⟨OrderDual.toDual u, ?_⟩
    change IsMaxLowerBound {OrderDual.toDual (OrderDual.ofDual x),
      OrderDual.toDual (OrderDual.ofDual y)} (OrderDual.toDual u)
    exact isMaxLowerBound_pair_toDual_iff.mpr hu

end WithIsQuasiLattice

/-- Every bounded partially ordered set whose strict order `<` and dual strict order `>` are both
well-founded is a quasi-lattice. -/
theorem isQuasiLattice_of_wellFounded_bounded [BoundedOrder P]
    [WellFoundedLT P] [WellFoundedGT P] : IsQuasiLattice P where
  exists_isMinUpperBound x y :=
    exists_minimal_of_wellFoundedLT (· ∈ upperBounds {x, y}) ⟨⊤, top_mem_upperBounds {x, y}⟩
  exists_isMaxLowerBound x y :=
    exists_maximal_of_wellFoundedGT (· ∈ lowerBounds {x, y}) ⟨⊥, bot_mem_lowerBounds {x, y}⟩

/-- Every finite bounded partially ordered set is a quasi-lattice. -/
theorem isQuasiLattice_of_finite_bounded [BoundedOrder P] [Finite P] : IsQuasiLattice P :=
  isQuasiLattice_of_wellFounded_bounded

end QuasiLatticeAPI

/-! ### Products of quasi-lattices -/

section Prod

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Componentwise characterization of minimal upper bounds of pairs in a product partial order. -/
theorem isMinUpperBound_prod_iff {x y u : P × Q} :
    IsMinUpperBound {x, y} u ↔
      IsMinUpperBound {x.1, y.1} u.1 ∧ IsMinUpperBound {x.2, y.2} u.2 := by
  simp only [isMinUpperBound_pair_iff, Prod.le_def]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hmin⟩
    refine ⟨⟨hx1, hy1, fun d₁ hxd₁ hyd₁ hd₁u ↦ ?_⟩, ⟨hx2, hy2, fun d₂ hxd₂ hyd₂ hd₂u ↦ ?_⟩⟩
    · exact congrArg Prod.fst (hmin (d := (d₁, u.2)) ⟨hxd₁, hx2⟩ ⟨hyd₁, hy2⟩ ⟨hd₁u, le_rfl⟩)
    · exact congrArg Prod.snd (hmin (d := (u.1, d₂)) ⟨hx1, hxd₂⟩ ⟨hy1, hyd₂⟩ ⟨le_rfl, hd₂u⟩)
  · rintro ⟨⟨hx1, hy1, hmin1⟩, ⟨hx2, hy2, hmin2⟩⟩
    refine ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, fun d ⟨hxd1, hxd2⟩ ⟨hyd1, hyd2⟩ ⟨hdu1, hdu2⟩ ↦ ?_⟩
    exact Prod.ext (hmin1 hxd1 hyd1 hdu1) (hmin2 hxd2 hyd2 hdu2)

/-- Componentwise characterization of maximal lower bounds of pairs in a product partial order. -/
theorem isMaxLowerBound_prod_iff {x y l : P × Q} :
    IsMaxLowerBound {x, y} l ↔
      IsMaxLowerBound {x.1, y.1} l.1 ∧ IsMaxLowerBound {x.2, y.2} l.2 := by
  simp only [isMaxLowerBound_pair_iff, Prod.le_def]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hmax⟩
    refine ⟨⟨hx1, hy1, fun d₁ hd₁x hd₁y hld₁ ↦ ?_⟩, ⟨hx2, hy2, fun d₂ hd₂x hd₂y hld₂ ↦ ?_⟩⟩
    · exact congrArg Prod.fst (hmax (d := (d₁, l.2)) ⟨hd₁x, hx2⟩ ⟨hd₁y, hy2⟩ ⟨hld₁, le_rfl⟩)
    · exact congrArg Prod.snd (hmax (d := (l.1, d₂)) ⟨hx1, hd₂x⟩ ⟨hy1, hd₂y⟩ ⟨le_rfl, hld₂⟩)
  · rintro ⟨⟨hx1, hy1, hmax1⟩, ⟨hx2, hy2, hmax2⟩⟩
    refine ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, fun d ⟨hdx1, hdx2⟩ ⟨hdy1, hdy2⟩ ⟨hld1, hld2⟩ ↦ ?_⟩
    exact Prod.ext (hmax1 hdx1 hdy1 hld1) (hmax2 hdx2 hdy2 hld2)

/-- Componentwise membership in the quasi-join of singletons in `P × Q`. -/
theorem mem_qJoin_prod_singleton_iff {x y u : P × Q} :
    u ∈ qJoin {x} {y} ↔ u.1 ∈ qJoin {x.1} {y.1} ∧ u.2 ∈ qJoin {x.2} {y.2} := by
  rw [mem_qJoin_singleton, mem_qJoin_singleton, mem_qJoin_singleton, isMinUpperBound_prod_iff]

/-- Componentwise membership in the quasi-meet of singletons in `P × Q`. -/
theorem mem_qMeet_prod_singleton_iff {x y l : P × Q} :
    l ∈ qMeet {x} {y} ↔ l.1 ∈ qMeet {x.1} {y.1} ∧ l.2 ∈ qMeet {x.2} {y.2} := by
  rw [mem_qMeet_singleton, mem_qMeet_singleton, mem_qMeet_singleton, isMaxLowerBound_prod_iff]

/-- The quasi-join of singletons in `P × Q` decomposes as the Cartesian product of component
quasi-joins. -/
theorem qJoin_prod_singleton (x y : P × Q) :
    qJoin {x} {y} = qJoin {x.1} {y.1} ×ˢ qJoin {x.2} {y.2} := by
  ext u
  rw [mem_qJoin_prod_singleton_iff, Set.mem_prod]

/-- The quasi-meet of singletons in `P × Q` decomposes as the Cartesian product of component
quasi-meets. -/
theorem qMeet_prod_singleton (x y : P × Q) :
    qMeet {x} {y} = qMeet {x.1} {y.1} ×ˢ qMeet {x.2} {y.2} := by
  ext l
  rw [mem_qMeet_prod_singleton_iff, Set.mem_prod]

/-- The Cartesian product of two quasi-lattices is a quasi-lattice. -/
instance instIsQuasiLatticeProd [IsQuasiLattice P] [IsQuasiLattice Q] :
    IsQuasiLattice (P × Q) where
  exists_isMinUpperBound x y := by
    obtain ⟨u₁, hu₁⟩ := IsQuasiLattice.exists_isMinUpperBound x.1 y.1
    obtain ⟨u₂, hu₂⟩ := IsQuasiLattice.exists_isMinUpperBound x.2 y.2
    exact ⟨(u₁, u₂), isMinUpperBound_prod_iff.mpr ⟨hu₁, hu₂⟩⟩
  exists_isMaxLowerBound x y := by
    obtain ⟨l₁, hl₁⟩ := IsQuasiLattice.exists_isMaxLowerBound x.1 y.1
    obtain ⟨l₂, hl₂⟩ := IsQuasiLattice.exists_isMaxLowerBound x.2 y.2
    exact ⟨(l₁, l₂), isMaxLowerBound_prod_iff.mpr ⟨hl₁, hl₂⟩⟩

end Prod

/-! ### Lattice orders and relationship with lattices -/

/-- Order-theoretic predicate expressing that a partially ordered set `(P, ≤)` is a lattice: every
pair of elements admits a least upper bound and a greatest lower bound. -/
def IsLatticeOrder (P : Type*) [PartialOrder P] : Prop :=
  (∀ a b : P, ∃ u, IsLUB {a, b} u) ∧ (∀ a b : P, ∃ l, IsGLB {a, b} l)

section LatticeOrder

variable {P : Type*}

theorem isLatticeOrder_def [PartialOrder P] :
    IsLatticeOrder P =
      ((∀ a b : P, ∃ u, IsLUB {a, b} u) ∧ (∀ a b : P, ∃ l, IsGLB {a, b} l)) := rfl

theorem isLatticeOrder_iff [PartialOrder P] :
    IsLatticeOrder P ↔
      (∀ a b : P, ∃ u, IsLUB {a, b} u) ∧ (∀ a b : P, ∃ l, IsGLB {a, b} l) := Iff.rfl

/-- Every partial order satisfying `IsLatticeOrder` is a quasi-lattice. -/
theorem IsLatticeOrder.isQuasiLattice [PartialOrder P] (h : IsLatticeOrder P) :
    IsQuasiLattice P where
  exists_isMinUpperBound a b :=
    let ⟨u, hu⟩ := h.1 a b
    ⟨u, IsLUB.isMinUpperBound hu⟩
  exists_isMaxLowerBound a b :=
    let ⟨l, hl⟩ := h.2 a b
    ⟨l, IsGLB.isMaxLowerBound hl⟩

/-- Canonical `Lattice` structure induced by `IsLatticeOrder P`, extending the given `PartialOrder`
instance definitionally. -/
@[instance_reducible]
noncomputable def IsLatticeOrder.toLattice [inst : PartialOrder P] (h : IsLatticeOrder P) :
    Lattice P where
  __ := inst
  sup a b := (h.1 a b).choose
  le_sup_left a b := by
    exact (h.1 a b).choose_spec.1 (Set.mem_insert a {b})
  le_sup_right a b := by
    exact (h.1 a b).choose_spec.1 (Set.mem_insert_of_mem a rfl)
  sup_le a b c hac hbc := by
    refine (h.1 a b).choose_spec.2 ?_
    simp only [upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      forall_eq_or_imp, forall_eq]
    exact ⟨hac, hbc⟩
  inf a b := (h.2 a b).choose
  inf_le_left a b := by
    exact (h.2 a b).choose_spec.1 (Set.mem_insert a {b})
  inf_le_right a b := by
    exact (h.2 a b).choose_spec.1 (Set.mem_insert_of_mem a rfl)
  le_inf a b c hab hac := by
    refine (h.2 b c).choose_spec.2 ?_
    simp only [lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      forall_eq_or_imp, forall_eq]
    exact ⟨hab, hac⟩

/-- `IsLatticeOrder.toLattice` recovers the original `PartialOrder` definitionally. -/
theorem IsLatticeOrder.toLattice_toPartialOrder [inst : PartialOrder P] (h : IsLatticeOrder P) :
    (h.toLattice).toPartialOrder = inst := rfl

/-- A partial order `inst` on `P` satisfies `IsLatticeOrder` if and only if it extends to a
`Lattice P` structure with underlying partial order `inst`. -/
theorem isLatticeOrder_iff_exists_lattice [inst : PartialOrder P] :
    IsLatticeOrder P ↔ ∃ L : Lattice P, L.toPartialOrder = inst := by
  refine ⟨fun h ↦ ⟨h.toLattice, h.toLattice_toPartialOrder⟩, ?_⟩
  rintro ⟨L, rfl⟩
  let _ : Lattice P := L
  exact ⟨fun a b ↦ ⟨a ⊔ b, isLUB_pair⟩, fun a b ↦ ⟨a ⊓ b, isGLB_pair⟩⟩

end LatticeOrder

section FromLattice

variable {L : Type*} [Lattice L]

/-- Every `Lattice` satisfies `IsLatticeOrder` with respect to its underlying partial order. -/
theorem Lattice.isLatticeOrder : IsLatticeOrder L :=
  ⟨fun a b ↦ ⟨a ⊔ b, isLUB_pair⟩, fun a b ↦ ⟨a ⊓ b, isGLB_pair⟩⟩

/-- Every `Lattice` is a quasi-lattice. -/
instance instIsQuasiLatticeOfLattice : IsQuasiLattice L :=
  Lattice.isLatticeOrder.isQuasiLattice

/-- In a `Lattice`, the setwise quasi-join of `{a}` and `{b}` is the singleton `{a ⊔ b}`. -/
theorem qJoin_singleton_eq_sup (a b : L) : qJoin {a} {b} = {a ⊔ b} := by
  ext u
  rw [mem_qJoin_singleton, Set.mem_singleton_iff,
    isMinUpperBound_iff_eq_of_isLUB (isLUB_pair (a := a) (b := b))]

/-- In a `Lattice`, the setwise quasi-meet of `{a}` and `{b}` is the singleton `{a ⊓ b}`. -/
theorem qMeet_singleton_eq_inf (a b : L) : qMeet {a} {b} = {a ⊓ b} := by
  ext l
  rw [mem_qMeet_singleton, Set.mem_singleton_iff,
    isMaxLowerBound_iff_eq_of_isGLB (isGLB_pair (a := a) (b := b))]

end FromLattice

/-! ### Eight-element non-associative quasi-lattice -/

/-- The eight-element partially ordered set with bottom `zero`, atoms `x`, `y`, `z`, intermediate
elements `xy`, `yz`, `x_yz`, and top `xy_z`, exhibiting a finite bounded quasi-lattice that is
neither a lattice nor associative under `qJoin`. -/
inductive Fig1Poset : Type
  /-- Bottom element `0`. -/
  | zero
  /-- Left atom `x`. -/
  | x
  /-- Middle atom `y`. -/
  | y
  /-- Right atom `z`. -/
  | z
  /-- Minimal upper bound `x ∨ y` of `{x, y}` incomparable with `z`, `yz`, and `x_yz`. -/
  | xy
  /-- Least upper bound `y ∨ z` of `{y, z}`. -/
  | yz
  /-- Element `x ∨ (y ∨ z)`, minimal upper bound of `{x, y}` and least upper bound of `{x, yz}`. -/
  | x_yz
  /-- Top element `(x ∨ y) ∨ z`. -/
  | xy_z
  deriving DecidableEq

/-- Finite enumeration of the eight elements of `Fig1Poset`. -/
instance instFintypeFig1Poset : Fintype Fig1Poset where
  elems := ({.zero, .x, .y, .z, .xy, .yz, .x_yz, .xy_z} : Finset Fig1Poset)
  complete a := by cases a <;> decide

/-- Boolean decision procedure for the partial order on `Fig1Poset`. -/
def Fig1Poset.leBool : Fig1Poset → Fig1Poset → Bool
  | .zero, _ => true
  | .x, .x | .x, .xy | .x, .x_yz | .x, .xy_z => true
  | .y, .y | .y, .xy | .y, .yz | .y, .x_yz | .y, .xy_z => true
  | .z, .z | .z, .yz | .z, .x_yz | .z, .xy_z => true
  | .xy, .xy | .xy, .xy_z => true
  | .yz, .yz | .yz, .x_yz | .yz, .xy_z => true
  | .x_yz, .x_yz | .x_yz, .xy_z => true
  | .xy_z, .xy_z => true
  | _, _ => false

/-- Default inhabitant `Fig1Poset.zero` of `Fig1Poset`. -/
instance instInhabitedFig1Poset : Inhabited Fig1Poset :=
  ⟨.zero⟩

/-- The partial order on `Fig1Poset` generated by its Hasse diagram covering relations. -/
instance instPartialOrderFig1Poset : PartialOrder Fig1Poset where
  le a b := a.leBool b = true
  le_refl a := by cases a <;> rfl
  le_trans a := by cases a <;> decide
  le_antisymm := by decide

/-- Decidability of `≤` on `Fig1Poset`. -/
instance instDecidableRelLeFig1Poset :
    DecidableRel (· ≤ · : Fig1Poset → Fig1Poset → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a.leBool b = true))

/-- Bounded order structure on `Fig1Poset` with bottom `zero` and top `xy_z`. -/
instance instBoundedOrderFig1Poset : BoundedOrder Fig1Poset where
  top := .xy_z
  le_top a := by cases a <;> rfl
  bot := .zero
  bot_le _ := by rfl

/-- `Fig1Poset` is a quasi-lattice since it is a finite bounded partial order. -/
instance instIsQuasiLatticeFig1Poset : IsQuasiLattice Fig1Poset :=
  isQuasiLattice_of_finite_bounded

/-- In `Fig1Poset`, `x_yz` is a minimal upper bound of `{x, y}`. -/
theorem fig1_x_yz_mem_minUpperBounds_x_y :
    IsMinUpperBound {Fig1Poset.x, Fig1Poset.y} Fig1Poset.x_yz := by
  rw [isMinUpperBound_pair_iff]
  decide

/-- In `Fig1Poset`, `xy` is a minimal upper bound of `{x, y}`. -/
theorem fig1_xy_mem_minUpperBounds_x_y :
    IsMinUpperBound {Fig1Poset.x, Fig1Poset.y} Fig1Poset.xy := by
  rw [isMinUpperBound_pair_iff]
  decide

/-- In `Fig1Poset`, the quasi-join of `{x}` and `{y}` consists of the two incomparable minimal
upper bounds `xy` and `x_yz`. -/
theorem fig1_qJoin_x_y :
    qJoin {Fig1Poset.x} {Fig1Poset.y} = {Fig1Poset.xy, Fig1Poset.x_yz} := by
  ext u
  simp only [mem_qJoin_singleton, isMinUpperBound_pair_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  cases u <;> decide

/-- `Fig1Poset` is not a lattice because `{x, y}` has two distinct minimal upper bounds `xy` and
`x_yz`, hence no least upper bound. -/
theorem not_isLatticeOrder_fig1Poset : ¬ IsLatticeOrder Fig1Poset := by
  intro h
  obtain ⟨u, hu⟩ := h.1 .x .y
  have h1 : Fig1Poset.xy = u :=
    (isMinUpperBound_iff_eq_of_isLUB hu).mp fig1_xy_mem_minUpperBounds_x_y
  have h2 : Fig1Poset.x_yz = u :=
    (isMinUpperBound_iff_eq_of_isLUB hu).mp fig1_x_yz_mem_minUpperBounds_x_y
  have hxy : Fig1Poset.xy = Fig1Poset.x_yz := h1.trans h2.symm
  nomatch hxy

/-- In `Fig1Poset`, the quasi-join of `{y}` and `{z}` is the singleton `{yz}`. -/
theorem fig1_qJoin_y_z :
    qJoin {Fig1Poset.y} {Fig1Poset.z} = {Fig1Poset.yz} := by
  ext u
  simp only [mem_qJoin_singleton, isMinUpperBound_pair_iff, Set.mem_singleton_iff]
  cases u <;> decide

/-- Right-associated quasi-join `{x} ∨ ({y} ∨ {z})` in `Fig1Poset` evaluates to `{x_yz}`. -/
theorem fig1_qJoin_x_qJoin_y_z :
    qJoin {Fig1Poset.x} (qJoin {Fig1Poset.y} {Fig1Poset.z}) = {Fig1Poset.x_yz} := by
  rw [fig1_qJoin_y_z]
  ext u
  simp only [mem_qJoin_singleton, isMinUpperBound_pair_iff, Set.mem_singleton_iff]
  cases u <;> decide

/-- Left-associated quasi-join `({x} ∨ {y}) ∨ {z}` in `Fig1Poset` evaluates to `{xy_z, x_yz}`. -/
theorem fig1_qJoin_qJoin_x_y_z :
    qJoin (qJoin {Fig1Poset.x} {Fig1Poset.y}) {Fig1Poset.z} =
      {Fig1Poset.xy_z, Fig1Poset.x_yz} := by
  rw [fig1_qJoin_x_y, qJoin_insert_left]
  have h1 : qJoin {Fig1Poset.xy} {Fig1Poset.z} = {Fig1Poset.xy_z} := by
    ext u
    simp only [mem_qJoin_singleton, isMinUpperBound_pair_iff, Set.mem_singleton_iff]
    cases u <;> decide
  have h2 : qJoin {Fig1Poset.x_yz} {Fig1Poset.z} = {Fig1Poset.x_yz} :=
    qJoin_singleton_of_ge (by decide)
  rw [h1, h2, Set.singleton_union]

/-- The top element `xy_z` belongs to the left-associated quasi-join `({x} ∨ {y}) ∨ {z}`. -/
theorem fig1_xy_z_mem_left_assoc :
    Fig1Poset.xy_z ∈ qJoin (qJoin {Fig1Poset.x} {Fig1Poset.y}) {Fig1Poset.z} := by
  rw [fig1_qJoin_qJoin_x_y_z]
  exact Set.mem_insert _ _

/-- The top element `xy_z` does not belong to the right-associated quasi-join
`{x} ∨ ({y} ∨ {z})`. -/
theorem fig1_xy_z_not_mem_right_assoc :
    Fig1Poset.xy_z ∉ qJoin {Fig1Poset.x} (qJoin {Fig1Poset.y} {Fig1Poset.z}) := by
  rw [fig1_qJoin_x_qJoin_y_z, Set.mem_singleton_iff]
  decide

/-- Setwise quasi-join fails to be associative on `Fig1Poset`. -/
theorem fig1_qJoin_not_assoc :
    qJoin (qJoin {Fig1Poset.x} {Fig1Poset.y}) {Fig1Poset.z} ≠
      qJoin {Fig1Poset.x} (qJoin {Fig1Poset.y} {Fig1Poset.z}) := by
  intro h
  exact fig1_xy_z_not_mem_right_assoc (h ▸ fig1_xy_z_mem_left_assoc)

end Papers.arxiv_1905_04834

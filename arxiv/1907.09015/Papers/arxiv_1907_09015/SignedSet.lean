module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Category of Matchings and Signed Sets

Formalization of the category $\mathbf{NSet}$ of finite sets and matchings (bijections), signed
sets `SignedSet`, ambient-set finite signed sets `SignedFinset`, and subsets of a fixed signed set
`SignedSubset`, following Section 4 and Subsection 4.1 of Peter G. Doyle, *A category for bijective
combinatorics* (`arXiv:1907.09015v1`, manuscript dated Version 16, 20 June 2019; CC0 1.0 public
domain dedication). All declarations live in `namespace Papers.arxiv_1907_09015`.

## Main declarations

- **Category of matchings (`NSet`)**:
  - `NSet`, `NSet.ofType`, `NSet.homOfEquiv`, `NSet.equivOfHom`, `NSet.equivOfHom_homOfEquiv`,
    `NSet.homOfEquiv_equivOfHom`, `NSet.equivOfHom_id`, `NSet.equivOfHom_comp`.
- **Type-level signed sets (`SignedSet`)**:
  - `SignedSet`, `SignedSet.mkOfType`, `SignedSet.ofUnsigned`, `SignedSet.IsUnsigned`,
    `SignedSet.IsUnsigned.absEquivPos`, `SignedSet.abs`.
  - Algebraic operations `0`, `+`, `-`, binary `-`, decomposition equivalences
    `SignedSet.posSubNegPosEquiv` and `SignedSet.posSubNegNegEquiv`, and Euler characteristic
    `SignedSet.eulerChar`.
- **Ambient-set signed finite sets (`SignedFinset`)**:
  - `SignedFinset`, `SignedFinset.ofFinset`, `SignedFinset.IsUnsigned`, `SignedFinset.absSet`,
    `SignedFinset.subset_iff_absSet_subset`, `SignedFinset.sdiff_subset`,
    `SignedFinset.le_iff`, `SignedFinset.nonneg_iff_isUnsigned`,
    `SignedFinset.isUnsigned_iff_eq_ofFinset_pos`, `SignedFinset.isUnsigned_iff_neg_eq_empty`,
    `SignedFinset.absSet_eq_of_isUnsigned`, `SignedFinset.isUnsigned_iff_absCard_eq_posCard`,
    `SignedFinset.toSignedSet`, `SignedFinset.splitPosEquiv`, `SignedFinset.splitNegEquiv`.
- **Subsets of a fixed signed set (`SignedSubset`)**:
  - `SignedSubset`, `SignedSubset.sdiff_subset`, `SignedSubset.le_iff`,
    `SignedSubset.toSignedSet`, `SignedSubset.topSdiff`, `SignedSubset.splitPosEquiv`,
    `SignedSubset.splitNegEquiv`.

## Source correspondence

Formalizes `arXiv:1907.09015v1` (`zzz.tex`), Section 4 (lines 318–325) and
Subsection 4.1 (lines 327–399):
- Category $\mathbf{NSet}$ of finite sets and bijections (lines 320–325, with diagrammatic
  composition `(f ◁ g)(x) = g(f(x))` from Section 2, lines 181–187): `NSet` and its equivalence
  interface.
- Signed sets $A = \langle A^+, A^- \rangle$, unsigned sets, and $|A| = A^+ + A^-$
  (lines 329–342): `SignedSet`, `SignedSet.ofUnsigned`, `SignedSet.IsUnsigned`, `SignedSet.abs`.
- Inclusion $A \subset B \iff |A| \subset |B| \iff A^+ \subset B^+ \land A^- \subset B^-$,
  difference $B \setminus A$, partial order $A \le B$, and four-way characterization of unsigned
  sets (lines 344–377, with disjoint union `X × {0} ∪ Y × {1}` from line 203):
  `SignedFinset` and `SignedSubset`.
- Sum $A + B$, negation $-A$, difference $A - B = A + (-B)$, and $A = A^+ - A^-$
  (lines 379–399): `SignedSet` algebraic instances, `SignedSet.posSubNegPosEquiv`,
  `SignedSet.posSubNegNegEquiv`, and `SignedSet.eulerChar`.
-/

public section

universe u

namespace Papers.arxiv_1907_09015

section Matchings

open CategoryTheory

/-- The category of finite sets and bijections (matchings). -/
abbrev NSet := Core FintypeCat.{u}

namespace NSet

/-- Construct an object of `NSet` from a type endowed with a `Finite` instance. -/
def ofType (X : Type u) [Finite X] : NSet.{u} :=
  ⟨FintypeCat.of X⟩

/-- Definitional expansion of `(ofType X).of`. -/
@[simp]
theorem ofType_of (X : Type u) [Finite X] : (ofType X).of = FintypeCat.of X :=
  by rfl

/-- Construct a morphism (matching) in `NSet` from an equivalence between underlying finite
types. -/
noncomputable def homOfEquiv {A B : NSet.{u}} (e : A.of ≃ B.of) : A ⟶ B :=
  ⟨FintypeCat.equivEquivIso e⟩

/-- Extract the underlying equivalence from a morphism (matching) in `NSet`. -/
noncomputable def equivOfHom {A B : NSet.{u}} (f : A ⟶ B) : A.of ≃ B.of :=
  FintypeCat.equivEquivIso.symm f.iso

/-- Definitional expansion of `homOfEquiv`. -/
theorem homOfEquiv_def {A B : NSet.{u}} (e : A.of ≃ B.of) :
    homOfEquiv e = ⟨FintypeCat.equivEquivIso e⟩ :=
  by rfl

/-- Definitional expansion of `equivOfHom`. -/
theorem equivOfHom_def {A B : NSet.{u}} (f : A ⟶ B) :
    equivOfHom f = FintypeCat.equivEquivIso.symm f.iso :=
  by rfl

@[simp, grind =]
theorem homOfEquiv_apply_hom {A B : NSet.{u}} (e : A.of ≃ B.of) (x : A.of) :
    (homOfEquiv e).iso.hom x = e x :=
  by rfl

@[simp, grind =]
theorem homOfEquiv_apply_inv {A B : NSet.{u}} (e : A.of ≃ B.of) (y : B.of) :
    (homOfEquiv e).iso.inv y = e.symm y :=
  by rfl

@[simp, grind =]
theorem equivOfHom_apply {A B : NSet.{u}} (f : A ⟶ B) (x : A.of) :
    equivOfHom f x = f.iso.hom x :=
  by rfl

@[simp, grind =]
theorem equivOfHom_symm_apply {A B : NSet.{u}} (f : A ⟶ B) (y : B.of) :
    (equivOfHom f).symm y = f.iso.inv y :=
  by rfl

@[simp]
theorem equivOfHom_homOfEquiv {A B : NSet.{u}} (e : A.of ≃ B.of) :
    equivOfHom (homOfEquiv e) = e := by
  ext x
  rfl

@[simp]
theorem homOfEquiv_equivOfHom {A B : NSet.{u}} (f : A ⟶ B) :
    homOfEquiv (equivOfHom f) = f := by
  ext x
  rfl

@[simp]
theorem equivOfHom_id (A : NSet.{u}) :
    equivOfHom (𝟙 A) = Equiv.refl A.of := by
  ext x
  rfl

@[simp]
theorem equivOfHom_comp {A B C : NSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    equivOfHom (f ≫ g) = (equivOfHom f).trans (equivOfHom g) := by
  ext x
  rfl

@[simp]
theorem homOfEquiv_refl (A : NSet.{u}) :
    homOfEquiv (Equiv.refl A.of) = 𝟙 A := by
  ext x
  rfl

@[simp]
theorem homOfEquiv_trans {A B C : NSet.{u}} (e₁ : A.of ≃ B.of) (e₂ : B.of ≃ C.of) :
    homOfEquiv (e₁.trans e₂) = homOfEquiv e₁ ≫ homOfEquiv e₂ := by
  ext x
  rfl

@[simp]
theorem equivOfHom_inv {A B : NSet.{u}} (f : A ⟶ B) :
    equivOfHom (inv f) = (equivOfHom f).symm := by
  ext x
  rw [Equiv.eq_symm_apply]
  calc
    equivOfHom f (equivOfHom (inv f) x) = equivOfHom (inv f ≫ f) x := by
      rw [equivOfHom_comp]
      rfl
    _ = x := by simp

@[simp]
theorem homOfEquiv_symm {A B : NSet.{u}} (e : A.of ≃ B.of) :
    homOfEquiv e.symm = inv (homOfEquiv e) := by
  rw [← homOfEquiv_equivOfHom (inv (homOfEquiv e)), equivOfHom_inv, equivOfHom_homOfEquiv]

end NSet

end Matchings

/-- A signed set, given by an ordered pair `⟨pos, neg⟩` of finite sets. -/
@[ext]
structure SignedSet where
  /-- The positive part of the signed set. -/
  pos : FintypeCat.{u}
  /-- The negative part of the signed set. -/
  neg : FintypeCat.{u}

namespace SignedSet

/-- Construct a `SignedSet` from two types with `Finite` instances. -/
@[expose] def mkOfType (P N : Type u) [Finite P] [Finite N] : SignedSet.{u} :=
  ⟨.of P, .of N⟩

@[simp]
theorem mkOfType_pos (P N : Type u) [Finite P] [Finite N] :
    (mkOfType P N).pos = .of P :=
  rfl

@[simp]
theorem mkOfType_neg (P N : Type u) [Finite P] [Finite N] :
    (mkOfType P N).neg = .of N :=
  rfl

/-- The empty signed set `⟨∅, ∅⟩`. -/
instance : Zero SignedSet.{u} :=
  ⟨⟨.of PEmpty.{u + 1}, .of PEmpty.{u + 1}⟩⟩

@[simp]
theorem zero_pos : (0 : SignedSet.{u}).pos = .of PEmpty.{u + 1} :=
  rfl

@[simp]
theorem zero_neg : (0 : SignedSet.{u}).neg = .of PEmpty.{u + 1} :=
  rfl

/-- Default `SignedSet` instance (the empty signed set). -/
instance : Inhabited SignedSet.{u} :=
  ⟨0⟩

/-- Embed a finite set `X` as an unsigned signed set `⟨X, ∅⟩`. -/
@[expose] def ofUnsigned (X : FintypeCat.{u}) : SignedSet.{u} :=
  ⟨X, .of PEmpty.{u + 1}⟩

@[simp]
theorem ofUnsigned_pos (X : FintypeCat.{u}) :
    (ofUnsigned X).pos = X := by
  cases X
  rfl

@[simp]
theorem ofUnsigned_neg (X : FintypeCat.{u}) :
    (ofUnsigned X).neg = .of PEmpty.{u + 1} := by
  cases X
  rfl

@[simp]
theorem ofUnsigned_empty :
    ofUnsigned (.of PEmpty.{u + 1}) = (0 : SignedSet.{u}) :=
  rfl

/-- A signed set is unsigned when its negative part is empty. -/
def IsUnsigned (A : SignedSet.{u}) : Prop :=
  IsEmpty A.neg

/-- Definitional expansion of `SignedSet.IsUnsigned`. -/
theorem isUnsigned_def (A : SignedSet.{u}) : A.IsUnsigned ↔ IsEmpty A.neg :=
  Iff.rfl

@[simp, grind =]
theorem isUnsigned_iff (A : SignedSet.{u}) : A.IsUnsigned ↔ IsEmpty A.neg :=
  Iff.rfl

/-- The zero signed set `0` is unsigned. -/
theorem isUnsigned_zero : (0 : SignedSet.{u}).IsUnsigned :=
  inferInstanceAs (IsEmpty PEmpty.{u + 1})

/-- Every signed set embedded via `ofUnsigned` is unsigned. -/
theorem isUnsigned_ofUnsigned (X : FintypeCat.{u}) :
    (ofUnsigned X).IsUnsigned :=
  inferInstanceAs (IsEmpty PEmpty.{u + 1})

/-- For an unsigned signed set `A`, the total underlying set `A.pos ⊕ A.neg` is canonically
equivalent to `A.pos`. -/
def IsUnsigned.absEquivPos {A : SignedSet.{u}} (h : A.IsUnsigned) :
    A.pos ⊕ A.neg ≃ A.pos :=
  have : IsEmpty A.neg := (isUnsigned_iff A).mp h
  Equiv.sumEmpty A.pos A.neg

@[simp]
theorem IsUnsigned.absEquivPos_inl {A : SignedSet.{u}} (h : A.IsUnsigned) (x : A.pos) :
    h.absEquivPos (Sum.inl x) = x :=
  by rfl

@[simp]
theorem IsUnsigned.absEquivPos_symm_apply {A : SignedSet.{u}} (h : A.IsUnsigned) (x : A.pos) :
    h.absEquivPos.symm x = Sum.inl x :=
  by rfl

/-- The unsigned total set `|A| = A⁺ + A⁻` associated with a signed set `A`. -/
@[expose] def abs (A : SignedSet.{u}) : FintypeCat.{u} :=
  .of (A.pos ⊕ A.neg)

/-- Definitional expansion of `SignedSet.abs`. -/
theorem abs_def (A : SignedSet.{u}) : A.abs = .of (A.pos ⊕ A.neg) :=
  rfl

/-- Cardinality of the total underlying set `|A|` equals `|A⁺| + |A⁻|`. -/
@[simp]
theorem card_abs (A : SignedSet.{u}) :
    Nat.card A.abs = Nat.card A.pos + Nat.card A.neg := by
  rw [abs_def]
  exact Nat.card_sum

/-- Sum (disjoint union) of two signed sets: `A + B = ⟨A⁺ + B⁺, A⁻ + B⁻⟩`. -/
instance : Add SignedSet.{u} where
  add A B := ⟨.of (A.pos ⊕ B.pos), .of (A.neg ⊕ B.neg)⟩

@[simp]
theorem add_pos (A B : SignedSet.{u}) :
    (A + B).pos = .of (A.pos ⊕ B.pos) :=
  rfl

@[simp]
theorem add_neg (A B : SignedSet.{u}) :
    (A + B).neg = .of (A.neg ⊕ B.neg) :=
  rfl

/-- Negation of a signed set, swapping positive and negative parts: `-A = ⟨A⁻, A⁺⟩`. -/
instance : Neg SignedSet.{u} where
  neg A := ⟨A.neg, A.pos⟩

@[simp]
theorem neg_pos (A : SignedSet.{u}) : (-A).pos = A.neg := by
  cases A
  rfl

@[simp]
theorem neg_neg_val (A : SignedSet.{u}) : (-A).neg = A.pos := by
  cases A
  rfl

@[simp]
theorem neg_neg_self (A : SignedSet.{u}) : -(-A) = A :=
  rfl

@[simp]
theorem neg_zero_eq : -(0 : SignedSet.{u}) = 0 :=
  rfl

/-- Difference of two signed sets: `A - B = A + (-B) = ⟨A⁺ + B⁻, A⁻ + B⁺⟩`. -/
instance : Sub SignedSet.{u} where
  sub A B := A + (-B)

/-- Definitional identity `A - B = A + (-B)` for signed sets. -/
theorem sub_eq_add_neg (A B : SignedSet.{u}) : A - B = A + (-B) :=
  rfl

@[simp]
theorem sub_pos (A B : SignedSet.{u}) :
    (A - B).pos = .of (A.pos ⊕ B.neg) := by
  rw [sub_eq_add_neg, add_pos, neg_pos]

@[simp]
theorem sub_neg (A B : SignedSet.{u}) :
    (A - B).neg = .of (A.neg ⊕ B.pos) := by
  rw [sub_eq_add_neg, add_neg, neg_neg_val]

/-- Positive-part equivalence witnessing `A = A⁺ - A⁻` at the positive component. -/
def posSubNegPosEquiv (A : SignedSet.{u}) :
    (ofUnsigned A.pos - ofUnsigned A.neg).pos ≃ A.pos :=
  Equiv.sumEmpty A.pos PEmpty.{u + 1}

@[simp]
theorem posSubNegPosEquiv_inl (A : SignedSet.{u}) (x : A.pos) :
    posSubNegPosEquiv A (Sum.inl x) = x :=
  by rfl

@[simp]
theorem posSubNegPosEquiv_symm_apply (A : SignedSet.{u}) (x : A.pos) :
    (posSubNegPosEquiv A).symm x = Sum.inl x :=
  by rfl

/-- Negative-part equivalence witnessing `A = A⁺ - A⁻` at the negative component. -/
def posSubNegNegEquiv (A : SignedSet.{u}) :
    (ofUnsigned A.pos - ofUnsigned A.neg).neg ≃ A.neg :=
  Equiv.emptySum PEmpty.{u + 1} A.neg

@[simp]
theorem posSubNegNegEquiv_inr (A : SignedSet.{u}) (x : A.neg) :
    posSubNegNegEquiv A (Sum.inr x) = x :=
  by rfl

@[simp]
theorem posSubNegNegEquiv_symm_apply (A : SignedSet.{u}) (x : A.neg) :
    (posSubNegNegEquiv A).symm x = Sum.inr x :=
  by rfl

/-- The Euler characteristic (virtual cardinality) `|A⁺| - |A⁻|` of a signed set. -/
noncomputable def eulerChar (A : SignedSet.{u}) : ℤ :=
  (Nat.card A.pos : ℤ) - (Nat.card A.neg : ℤ)

/-- Definitional expansion of `SignedSet.eulerChar`. -/
theorem eulerChar_def (A : SignedSet.{u}) :
    A.eulerChar = (Nat.card A.pos : ℤ) - (Nat.card A.neg : ℤ) :=
  by rfl

@[simp]
theorem eulerChar_zero : (0 : SignedSet.{u}).eulerChar = 0 := by
  simp [eulerChar_def]

@[simp]
theorem eulerChar_ofUnsigned (X : FintypeCat.{u}) :
    (ofUnsigned X).eulerChar = Nat.card X := by
  simp [eulerChar_def]

@[simp]
theorem eulerChar_add (A B : SignedSet.{u}) :
    (A + B).eulerChar = A.eulerChar + B.eulerChar := by
  simp only [eulerChar_def, add_pos, add_neg]
  rw [Nat.card_sum, Nat.card_sum]
  push_cast
  omega

@[simp]
theorem eulerChar_neg (A : SignedSet.{u}) :
    (-A).eulerChar = -A.eulerChar := by
  simp [eulerChar_def]

@[simp]
theorem eulerChar_sub (A B : SignedSet.{u}) :
    (A - B).eulerChar = A.eulerChar - B.eulerChar := by
  rw [sub_eq_add_neg, eulerChar_add, eulerChar_neg, Int.sub_eq_add_neg]

/-- The formal difference `A - A` has Euler characteristic `0`. -/
theorem eulerChar_sub_self (A : SignedSet.{u}) :
    (A - A).eulerChar = 0 := by
  simp

/-- An unsigned signed set has nonnegative Euler characteristic. -/
theorem eulerChar_nonneg_of_isUnsigned {A : SignedSet.{u}} (h : A.IsUnsigned) :
    0 ≤ A.eulerChar := by
  have : IsEmpty A.neg := (isUnsigned_iff A).mp h
  simp [eulerChar_def]

end SignedSet

/-- A finite signed set inside an ambient type `α`, represented by two `Finset α` parts. -/
@[ext]
structure SignedFinset (α : Type u) where
  /-- The positive part as a finite subset of `α`. -/
  pos : Finset α
  /-- The negative part as a finite subset of `α`. -/
  neg : Finset α

namespace SignedFinset

variable {α : Type u}

/-- The empty `SignedFinset`. -/
instance : Zero (SignedFinset α) :=
  ⟨⟨∅, ∅⟩⟩

@[simp]
theorem zero_pos : (0 : SignedFinset α).pos = ∅ :=
  rfl

@[simp]
theorem zero_neg : (0 : SignedFinset α).neg = ∅ :=
  rfl

/-- Default `SignedFinset` instance (the empty `SignedFinset`). -/
instance : Inhabited (SignedFinset α) :=
  ⟨0⟩

/-- Embed a `Finset α` as an unsigned `SignedFinset α`. -/
@[expose]
def ofFinset (s : Finset α) : SignedFinset α :=
  ⟨s, ∅⟩

@[simp]
theorem ofFinset_pos (s : Finset α) : (ofFinset s).pos = s :=
  by rfl

@[simp]
theorem ofFinset_neg (s : Finset α) : (ofFinset s).neg = ∅ :=
  by rfl

@[simp]
theorem ofFinset_empty : ofFinset (∅ : Finset α) = 0 :=
  by rfl

/-- A `SignedFinset` is unsigned when its negative part is empty. -/
def IsUnsigned (A : SignedFinset α) : Prop :=
  A.neg = ∅

/-- Definitional expansion of `SignedFinset.IsUnsigned`. -/
theorem isUnsigned_def (A : SignedFinset α) : A.IsUnsigned ↔ A.neg = ∅ :=
  Iff.rfl

@[simp, grind =]
theorem isUnsigned_iff (A : SignedFinset α) : A.IsUnsigned ↔ A.neg = ∅ :=
  Iff.rfl

/-- The empty `SignedFinset` is unsigned. -/
theorem isUnsigned_zero : (0 : SignedFinset α).IsUnsigned :=
  by rfl

/-- Every `SignedFinset` embedded via `ofFinset` is unsigned. -/
theorem isUnsigned_ofFinset (s : Finset α) : (ofFinset s).IsUnsigned :=
  by rfl

/-- The disjoint-tagged total set `|A| = A⁺ × {false} ∪ A⁻ × {true}` in `α × Bool`. -/
def absSet (A : SignedFinset α) : Set (α × Bool) :=
  (Prod.mk · false) '' (A.pos : Set α) ∪ (Prod.mk · true) '' (A.neg : Set α)

/-- Definitional expansion of `SignedFinset.absSet`. -/
theorem absSet_def (A : SignedFinset α) :
    A.absSet = (Prod.mk · false) '' (A.pos : Set α) ∪ (Prod.mk · true) '' (A.neg : Set α) :=
  by rfl

@[simp, grind =]
theorem mem_absSet {A : SignedFinset α} {p : α × Bool} :
    p ∈ A.absSet ↔ (p.2 = false ∧ p.1 ∈ A.pos) ∨ (p.2 = true ∧ p.1 ∈ A.neg) := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [absSet_def]

/-- Positive-tag membership in `absSet`: `(x, false) ∈ A.absSet ↔ x ∈ A.pos`. -/
theorem mem_absSet_false {A : SignedFinset α} {x : α} :
    (x, false) ∈ A.absSet ↔ x ∈ A.pos := by
  simp

/-- Negative-tag membership in `absSet`: `(x, true) ∈ A.absSet ↔ x ∈ A.neg`. -/
theorem mem_absSet_true {A : SignedFinset α} {x : α} :
    (x, true) ∈ A.absSet ↔ x ∈ A.neg := by
  simp

@[simp]
theorem absSet_zero : (0 : SignedFinset α).absSet = ∅ := by
  ext p
  simp

@[simp]
theorem absSet_ofFinset (s : Finset α) :
    (ofFinset s).absSet = (Prod.mk · false) '' (s : Set α) := by
  simp [absSet_def]

/-- Inclusion `A ⊆ B` of signed finite sets: `A⁺ ⊆ B⁺ ∧ A⁻ ⊆ B⁻`. -/
instance : HasSubset (SignedFinset α) where
  Subset A B := A.pos ⊆ B.pos ∧ A.neg ⊆ B.neg

@[simp, grind =]
theorem subset_iff {A B : SignedFinset α} :
    A ⊆ B ↔ A.pos ⊆ B.pos ∧ A.neg ⊆ B.neg :=
  Iff.rfl

/-- Signed set inclusion `A ⊆ B` is equivalent to inclusion of tagged total sets `|A| ⊆ |B|`. -/
theorem subset_iff_absSet_subset {A B : SignedFinset α} :
    A ⊆ B ↔ A.absSet ⊆ B.absSet := by
  constructor
  · intro h p hp
    rw [mem_absSet] at hp ⊢
    rcases hp with ⟨hb, hx⟩ | ⟨hb, hx⟩
    · exact Or.inl ⟨hb, h.1 hx⟩
    · exact Or.inr ⟨hb, h.2 hx⟩
  · intro h
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact mem_absSet_false.mp (h (mem_absSet_false.mpr hx))
    · exact mem_absSet_true.mp (h (mem_absSet_true.mpr hx))

/-- Componentwise difference `B \ A = ⟨B⁺ \ A⁺, B⁻ \ A⁻⟩` on `SignedFinset`. -/
noncomputable instance : SDiff (SignedFinset α) where
  sdiff B A := by
    classical
    exact ⟨B.pos \ A.pos, B.neg \ A.neg⟩

@[simp, grind =]
theorem mem_sdiff_pos {B A : SignedFinset α} {x : α} :
    x ∈ (B \ A).pos ↔ x ∈ B.pos ∧ x ∉ A.pos := by
  classical
  exact Finset.mem_sdiff

@[simp, grind =]
theorem mem_sdiff_neg {B A : SignedFinset α} {x : α} :
    x ∈ (B \ A).neg ↔ x ∈ B.neg ∧ x ∉ A.neg := by
  classical
  exact Finset.mem_sdiff

/-- Definitional expansion of `SignedFinset` difference when `[DecidableEq α]` is available. -/
theorem sdiff_def [DecidableEq α] (B A : SignedFinset α) :
    B \ A = ⟨B.pos \ A.pos, B.neg \ A.neg⟩ := by
  ext x
  · exact mem_sdiff_pos.trans Finset.mem_sdiff.symm
  · exact mem_sdiff_neg.trans Finset.mem_sdiff.symm

@[simp]
theorem sdiff_pos [DecidableEq α] (B A : SignedFinset α) :
    (B \ A).pos = B.pos \ A.pos := by
  rw [sdiff_def]

@[simp]
theorem sdiff_neg [DecidableEq α] (B A : SignedFinset α) :
    (B \ A).neg = B.neg \ A.neg := by
  rw [sdiff_def]

/-- The set difference `B \ A` is a subset of `B`. -/
theorem sdiff_subset (A B : SignedFinset α) : B \ A ⊆ B := by
  classical
  exact ⟨Finset.sdiff_subset, Finset.sdiff_subset⟩

/-- The partial order on `SignedFinset α`: `A ≤ B ↔ A⁺ ⊆ B⁺ ∧ B⁻ ⊆ A⁻`. -/
instance : PartialOrder (SignedFinset α) where
  le A B := A.pos ⊆ B.pos ∧ B.neg ⊆ A.neg
  le_refl _ := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩
  le_antisymm _ _ h₁ h₂ :=
    SignedFinset.ext (Finset.Subset.antisymm h₁.1 h₂.1) (Finset.Subset.antisymm h₂.2 h₁.2)

@[simp, grind =]
theorem le_iff {A B : SignedFinset α} :
    A ≤ B ↔ A.pos ⊆ B.pos ∧ B.neg ⊆ A.neg :=
  Iff.rfl

/-- Being weakly positive (`0 ≤ A`) characterizes unsigned `SignedFinset`s. -/
theorem nonneg_iff_isUnsigned {A : SignedFinset α} :
    (0 : SignedFinset α) ≤ A ↔ A.IsUnsigned := by
  simp [le_iff, isUnsigned_iff]

/-- Being unsigned is equivalent to equaling the unsigned embedding of the positive part. -/
theorem isUnsigned_iff_eq_ofFinset_pos {A : SignedFinset α} :
    A.IsUnsigned ↔ A = SignedFinset.ofFinset A.pos := by
  constructor
  · intro h
    ext x <;> simp [(isUnsigned_iff A).mp h]
  · intro h
    rw [h]
    exact isUnsigned_ofFinset A.pos

/-- Being unsigned is equivalent to having empty negative part. -/
theorem isUnsigned_iff_neg_eq_empty {A : SignedFinset α} :
    A.IsUnsigned ↔ A.neg = ∅ :=
  Iff.rfl

/-- For an unsigned `SignedFinset`, its tagged total set equals the positive-tagged image of
`A.pos`. -/
theorem absSet_eq_of_isUnsigned {A : SignedFinset α} (h : A.IsUnsigned) :
    A.absSet = (Prod.mk · false) '' (A.pos : Set α) := by
  rw [absSet_def, (isUnsigned_iff A).mp h]
  simp

/-- A `SignedFinset` is unsigned iff its tagged total set equals the positive-tagged image of
`A.pos`. -/
theorem absSet_eq_iff_isUnsigned {A : SignedFinset α} :
    A.absSet = (Prod.mk · false) '' (A.pos : Set α) ↔ A.IsUnsigned := by
  constructor
  · intro h
    rw [isUnsigned_iff, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hmem : (x, true) ∈ A.absSet := mem_absSet_true.mpr hx
    rw [h] at hmem
    rcases hmem with ⟨y, _, hy⟩
    cases hy
  · exact absSet_eq_of_isUnsigned

/-- A `SignedFinset` is unsigned iff `|A⁺| + |A⁻| = |A⁺|`. -/
theorem isUnsigned_iff_absCard_eq_posCard {A : SignedFinset α} :
    A.IsUnsigned ↔ A.pos.card + A.neg.card = A.pos.card := by
  simp [isUnsigned_iff]

/-- Convert a `SignedFinset α` to a type-level `SignedSet`. -/
@[expose] def toSignedSet (A : SignedFinset α) : SignedSet.{u} :=
  ⟨.of A.pos, .of A.neg⟩

/-- Definitional expansion of `SignedFinset.toSignedSet`. -/
theorem toSignedSet_def (A : SignedFinset α) :
    A.toSignedSet = ⟨.of A.pos, .of A.neg⟩ :=
  rfl

@[simp]
theorem toSignedSet_pos (A : SignedFinset α) :
    A.toSignedSet.pos = .of A.pos :=
  rfl

@[simp]
theorem toSignedSet_neg (A : SignedFinset α) :
    A.toSignedSet.neg = .of A.neg :=
  rfl

/-- Converting `0 : SignedFinset α` to `SignedSet` produces an unsigned signed set. -/
theorem toSignedSet_zero_isUnsigned :
    (0 : SignedFinset α).toSignedSet.IsUnsigned := by
  rw [SignedSet.isUnsigned_iff]
  simp [isEmpty_subtype]

/-- Converting a `SignedFinset` to `SignedSet` preserves unsignedness. -/
theorem isUnsigned_toSignedSet_iff (A : SignedFinset α) :
    A.toSignedSet.IsUnsigned ↔ A.IsUnsigned := by
  rw [SignedSet.isUnsigned_iff, isUnsigned_iff, Finset.eq_empty_iff_forall_notMem]
  simp [isEmpty_subtype]

/-- Positive-part splitting equivalence `A⁺ ⊕ (X \ A)⁺ ≃ X⁺` for `A ⊆ X`. -/
noncomputable def splitPosEquiv {A X : SignedFinset α} (h : A ⊆ X) :
    ↥A.pos ⊕ ↥(X \ A).pos ≃ ↥X.pos := by
  classical
  refine
    { toFun := Sum.elim (fun x ↦ ⟨x.1, h.1 x.2⟩) (fun x ↦ ⟨x.1, (sdiff_subset A X).1 x.2⟩)
      invFun := fun x ↦
        if hx : x.1 ∈ A.pos then Sum.inl ⟨x.1, hx⟩
        else Sum.inr ⟨x.1, mem_sdiff_pos.mpr ⟨x.2, hx⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · simp [hx]
    · have hmem := mem_sdiff_pos.mp hx
      simp [hmem.2]
  · intro ⟨x, hx⟩
    by_cases hA : x ∈ A.pos <;> simp [hA]

@[simp]
theorem splitPosEquiv_inl {A X : SignedFinset α} (h : A ⊆ X) (x : ↥A.pos) :
    splitPosEquiv h (Sum.inl x) = ⟨x.1, h.1 x.2⟩ :=
  by rfl

@[simp]
theorem splitPosEquiv_inr {A X : SignedFinset α} (h : A ⊆ X) (x : ↥(X \ A).pos) :
    splitPosEquiv h (Sum.inr x) = ⟨x.1, (sdiff_subset A X).1 x.2⟩ :=
  by rfl

/-- Negative-part splitting equivalence `A⁻ ⊕ (X \ A)⁻ ≃ X⁻` for `A ⊆ X`. -/
noncomputable def splitNegEquiv {A X : SignedFinset α} (h : A ⊆ X) :
    ↥A.neg ⊕ ↥(X \ A).neg ≃ ↥X.neg := by
  classical
  refine
    { toFun := Sum.elim (fun x ↦ ⟨x.1, h.2 x.2⟩) (fun x ↦ ⟨x.1, (sdiff_subset A X).2 x.2⟩)
      invFun := fun x ↦
        if hx : x.1 ∈ A.neg then Sum.inl ⟨x.1, hx⟩
        else Sum.inr ⟨x.1, mem_sdiff_neg.mpr ⟨x.2, hx⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · simp [hx]
    · have hmem := mem_sdiff_neg.mp hx
      simp [hmem.2]
  · intro ⟨x, hx⟩
    by_cases hA : x ∈ A.neg <;> simp [hA]

@[simp]
theorem splitNegEquiv_inl {A X : SignedFinset α} (h : A ⊆ X) (x : ↥A.neg) :
    splitNegEquiv h (Sum.inl x) = ⟨x.1, h.2 x.2⟩ :=
  by rfl

@[simp]
theorem splitNegEquiv_inr {A X : SignedFinset α} (h : A ⊆ X) (x : ↥(X \ A).neg) :
    splitNegEquiv h (Sum.inr x) = ⟨x.1, (sdiff_subset A X).2 x.2⟩ :=
  by rfl

end SignedFinset

/-- A signed subset of a fixed signed set `X`, represented as subsets of `X.pos` and `X.neg`. -/
@[ext]
structure SignedSubset (X : SignedSet.{u}) where
  /-- The positive subset inside `X.pos`. -/
  pos : Set X.pos
  /-- The negative subset inside `X.neg`. -/
  neg : Set X.neg

namespace SignedSubset

variable {X : SignedSet.{u}}

/-- Inclusion `A ⊆ B` of signed subsets of `X`. -/
instance : HasSubset (SignedSubset X) where
  Subset A B := A.pos ⊆ B.pos ∧ A.neg ⊆ B.neg

@[simp, grind =]
theorem subset_iff {A B : SignedSubset X} :
    A ⊆ B ↔ A.pos ⊆ B.pos ∧ A.neg ⊆ B.neg :=
  Iff.rfl

/-- Difference `B \ A = ⟨B⁺ \ A⁺, B⁻ \ A⁻⟩` of signed subsets of `X`. -/
instance : SDiff (SignedSubset X) where
  sdiff B A := ⟨B.pos \ A.pos, B.neg \ A.neg⟩

/-- Definitional expansion of `SignedSubset` difference. -/
theorem sdiff_def (B A : SignedSubset X) :
    B \ A = ⟨B.pos \ A.pos, B.neg \ A.neg⟩ :=
  rfl

@[simp]
theorem sdiff_pos (B A : SignedSubset X) : (B \ A).pos = B.pos \ A.pos := by
  ext x; rfl

@[simp]
theorem sdiff_neg (B A : SignedSubset X) : (B \ A).neg = B.neg \ A.neg := by
  ext x; rfl

/-- The difference `B \ A` is a subset of `B`. -/
theorem sdiff_subset (A B : SignedSubset X) : B \ A ⊆ B :=
  ⟨Set.sdiff_subset, Set.sdiff_subset⟩

/-- The full signed subset `⊤ = ⟨Set.univ, Set.univ⟩` of `X`. -/
instance : Top (SignedSubset X) where
  top := ⟨Set.univ, Set.univ⟩

@[simp]
theorem top_pos : (⊤ : SignedSubset X).pos = Set.univ := by
  ext x; rfl

@[simp]
theorem top_neg : (⊤ : SignedSubset X).neg = Set.univ := by
  ext x; rfl

/-- Every signed subset of `X` is contained in `⊤`. -/
theorem subset_top (A : SignedSubset X) : A ⊆ ⊤ :=
  ⟨Set.subset_univ _, Set.subset_univ _⟩

/-- The empty signed subset `⊥ = ⟨∅, ∅⟩` of `X`. -/
instance : Bot (SignedSubset X) where
  bot := ⟨∅, ∅⟩

@[simp]
theorem bot_pos : (⊥ : SignedSubset X).pos = ∅ :=
  rfl

@[simp]
theorem bot_neg : (⊥ : SignedSubset X).neg = ∅ :=
  rfl

/-- The empty signed subset `⊥` is contained in every signed subset of `X`. -/
theorem bot_subset (A : SignedSubset X) : ⊥ ⊆ A :=
  ⟨Set.empty_subset _, Set.empty_subset _⟩

/-- Partial order on `SignedSubset X`: `A ≤ B ↔ A⁺ ⊆ B⁺ ∧ B⁻ ⊆ A⁻`. -/
instance : PartialOrder (SignedSubset X) where
  le A B := A.pos ⊆ B.pos ∧ B.neg ⊆ A.neg
  le_refl _ := ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩
  le_antisymm _ _ h₁ h₂ :=
    SignedSubset.ext (Set.Subset.antisymm h₁.1 h₂.1) (Set.Subset.antisymm h₂.2 h₁.2)

@[simp, grind =]
theorem le_iff {A B : SignedSubset X} :
    A ≤ B ↔ A.pos ⊆ B.pos ∧ B.neg ⊆ A.neg :=
  Iff.rfl

/-- Convert a `SignedSubset X` into a standalone `SignedSet`. -/
@[expose] def toSignedSet (A : SignedSubset X) : SignedSet.{u} :=
  ⟨.of A.pos, .of A.neg⟩

/-- Definitional expansion of `SignedSubset.toSignedSet`. -/
theorem toSignedSet_def (A : SignedSubset X) :
    A.toSignedSet = ⟨.of A.pos, .of A.neg⟩ :=
  rfl

@[simp]
theorem toSignedSet_pos (A : SignedSubset X) :
    A.toSignedSet.pos = .of A.pos :=
  rfl

@[simp]
theorem toSignedSet_neg (A : SignedSubset X) :
    A.toSignedSet.neg = .of A.neg :=
  rfl

/-- The complement `X \ A = ⊤ \ A` of a signed subset `A` of `X`. -/
def topSdiff (A : SignedSubset X) : SignedSubset X :=
  ⊤ \ A

/-- Definitional expansion of `SignedSubset.topSdiff`. -/
theorem topSdiff_def (A : SignedSubset X) : A.topSdiff = ⊤ \ A :=
  by rfl

@[simp]
theorem topSdiff_pos (A : SignedSubset X) : A.topSdiff.pos = A.posᶜ := by
  simp [topSdiff_def, Set.compl_eq_univ_sdiff]

@[simp]
theorem topSdiff_neg (A : SignedSubset X) : A.topSdiff.neg = A.negᶜ := by
  simp [topSdiff_def, Set.compl_eq_univ_sdiff]

/-- Positive-part splitting equivalence `A⁺ ⊕ (X \ A)⁺ ≃ X⁺`. -/
noncomputable def splitPosEquiv (A : SignedSubset X) :
    ↥A.pos ⊕ ↥(⊤ \ A).pos ≃ X.pos := by
  classical
  refine
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦
        if hx : x ∈ A.pos then Sum.inl ⟨x, hx⟩
        else Sum.inr ⟨x, Set.mem_univ x, hx⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · simp [hx]
    · simp at hx
      simp [hx]
  · intro x
    by_cases hx : x ∈ A.pos <;> simp [hx]

@[simp]
theorem splitPosEquiv_inl (A : SignedSubset X) (x : ↥A.pos) :
    splitPosEquiv A (Sum.inl x) = x.1 :=
  by rfl

@[simp]
theorem splitPosEquiv_inr (A : SignedSubset X) (x : ↥(⊤ \ A).pos) :
    splitPosEquiv A (Sum.inr x) = x.1 :=
  by rfl

/-- Negative-part splitting equivalence `A⁻ ⊕ (X \ A)⁻ ≃ X⁻`. -/
noncomputable def splitNegEquiv (A : SignedSubset X) :
    ↥A.neg ⊕ ↥(⊤ \ A).neg ≃ X.neg := by
  classical
  refine
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦
        if hx : x ∈ A.neg then Sum.inl ⟨x, hx⟩
        else Sum.inr ⟨x, Set.mem_univ x, hx⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · simp [hx]
    · simp at hx
      simp [hx]
  · intro x
    by_cases hx : x ∈ A.neg <;> simp [hx]

@[simp]
theorem splitNegEquiv_inl (A : SignedSubset X) (x : ↥A.neg) :
    splitNegEquiv A (Sum.inl x) = x.1 :=
  by rfl

@[simp]
theorem splitNegEquiv_inr (A : SignedSubset X) (x : ↥(⊤ \ A).neg) :
    splitNegEquiv A (Sum.inr x) = x.1 :=
  by rfl

end SignedSubset

end Papers.arxiv_1907_09015

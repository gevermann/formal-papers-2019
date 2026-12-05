module

public import Papers.arxiv_1907_09015.Cobordism

/-!
# Arithmetic with Cobordisms and Signed Subtraction

Formalization of Subsection 4.3 (*Arithmetic with cobordisms*) and Section 5 (*Signed subtraction*)
of Peter G. Doyle, *"A category for bijective combinatorics"*, `arXiv:1907.09015v1` (manuscript
dated Version 16, 20 June 2019; CC0 1.0 public domain dedication), from `zzz.tex` (lines 533–655,
together with structural object isomorphisms from lines 206–216 and 394). All declarations live in
`namespace Papers.arxiv_1907_09015`.

## Main declarations

- **Structural isomorphisms in $\mathbf{ZSet}$ (`SignedSet`, `SignedFinset`, `SignedSubset`)**:
  `SignedSet.addCommIso`, `SignedSet.addAssocIso`, `SignedSet.zeroAddIso`, `SignedSet.addZeroIso`,
  `SignedSet.negAddIso`, `SignedSet.negSubIso`, `SignedSet.posSubNegIso`,
  `SignedSet.subSelfAbsIso`, `SignedSet.subHomAbsIso`, `SignedSet.addSubSelfIso`,
  `SignedSet.isUnsigned_add`, `SignedSet.ofUnsignedAddIso`, `SignedFinset.splitIso`,
  `SignedSubset.splitIso`.
- **Sum, negation, and difference of cobordisms (`SignedSet.Cobordism`)**:
  `SignedSet.Cobordism.add`, `SignedSet.Cobordism.add_def`, `SignedSet.Cobordism.add_id`,
  `SignedSet.Cobordism.add_ofEquiv`, `SignedSet.Cobordism.add_comp`,
  `SignedSet.Cobordism.addIso`, `SignedSet.Cobordism.neg`, `SignedSet.Cobordism.neg_def`,
  `SignedSet.Cobordism.neg_toEquiv_conj`, `SignedSet.Cobordism.neg_id`,
  `SignedSet.Cobordism.neg_neg_cobordism`, `SignedSet.Cobordism.neg_ofEquiv`,
  `SignedSet.Cobordism.neg_comp`, `SignedSet.Cobordism.sub`, `SignedSet.Cobordism.sub_def`,
  `SignedSet.Cobordism.sub_comp`, `SignedSet.Cobordism.posSubNegIso_sub_id`.
- **Creation and destruction cobordisms (`SignedSet.Cobordism`)**:
  `SignedSet.Cobordism.createObj`, `SignedSet.Cobordism.destroyObj`,
  `SignedSet.Cobordism.destroyObj_eq_neg_createObj`, `SignedSet.Cobordism.createObj_abs_equiv`,
  `SignedSet.Cobordism.destroyObj_abs_equiv`, `SignedSet.Cobordism.createObj_destroyObj_id_abs`,
  `SignedSet.Cobordism.createObj_neg`, `SignedSet.Cobordism.createObj_abs`,
  `SignedSet.Cobordism.createHom`, `SignedSet.Cobordism.destroyHom`,
  `SignedSet.Cobordism.createHom_id`, `SignedSet.Cobordism.destroyHom_id`,
  `SignedSet.Cobordism.destroyHom_eq_neg_createHom`, `SignedSet.Cobordism.createHom_abs_equiv`,
  `SignedSet.Cobordism.destroyHom_abs_equiv`, `SignedSet.Cobordism.createHom_destroyHom_abs`,
  `SignedSet.Cobordism.absHom`, `SignedSet.Cobordism.createHom_neg`,
  `SignedSet.Cobordism.createHom_absHom`.
- **Signed subtraction (`SignedSet.Cobordism`)**:
  `SignedSet.Cobordism.signedSub`, `SignedSet.Cobordism.signedSub_def`,
  `SignedSet.Cobordism.add_id_destroyObj_eq_sub_id_createObj`,
  `SignedSet.Cobordism.signedSub_eq_sub_createObj`,
  `SignedSet.Cobordism.ofUnsignedEquiv_signedSub_id`,
  `SignedSet.Cobordism.ofUnsignedEquiv_signedSub_of_equiv`,
  `SignedSet.Cobordism.ofUnsignedEquiv_signedSub_ofUnsignedAddIso`.

## Source correspondence

Anchored to `arXiv:1907.09015v1` (`zzz.tex`, lines 533–655):

- Canonical structural isomorphisms in $\mathbf{ZSet}$, $A = A^+ - A^-$ (`zzz.tex:206–216, 394`),
  and subset-complement decompositions $A + (X \setminus A) \cong X$:
  `SignedSet.addCommIso`, `SignedSet.addAssocIso`, `SignedSet.zeroAddIso`, `SignedSet.addZeroIso`,
  `SignedSet.negAddIso`, `SignedSet.negSubIso`, `SignedSet.posSubNegIso`, `SignedFinset.splitIso`,
  and `SignedSubset.splitIso`.
- Sum, negation $-f : -B \Rrightarrow -A$ with $|-f| = |f|$, difference $f - g = f + (-g)$, and
  identity decomposition $\mathrm{id}(A) = \mathrm{id}(A^+) - \mathrm{id}(A^-)$
  (`zzz.tex:536–556`): `SignedSet.Cobordism.add`, `SignedSet.Cobordism.add_comp`,
  `SignedSet.Cobordism.neg`, `SignedSet.Cobordism.neg_toEquiv_conj`,
  `SignedSet.Cobordism.neg_comp`, `SignedSet.Cobordism.sub`, and
  `SignedSet.Cobordism.posSubNegIso_sub_id`.
- Object creation and destruction cobordisms $\mathrm{create}(A) : 0 \Rrightarrow A - A$ and
  $\mathrm{destroy}(A) = -\mathrm{create}(A) : A - A \Rrightarrow 0$, underlying matching
  identities $|\mathrm{create}(A)| = |\mathrm{destroy}(A)| = |\mathrm{id}(A)| = \mathrm{id}(|A|)$,
  and invariance $\mathrm{create}(A) = \mathrm{create}(-A) = \mathrm{create}(|A|)$
  (`zzz.tex:558–576`): `SignedSet.Cobordism.createObj`, `SignedSet.Cobordism.destroyObj`,
  `SignedSet.Cobordism.destroyObj_eq_neg_createObj`,
  `SignedSet.Cobordism.createObj_destroyObj_id_abs`, `SignedSet.Cobordism.createObj_neg`, and
  `SignedSet.Cobordism.createObj_abs`.
- Morphism creation and destruction cobordisms $\mathrm{create}(\phi) : 0 \Rrightarrow B - A$ and
  $\mathrm{destroy}(\phi) = -\mathrm{create}(\phi) : A - B \Rrightarrow 0$, underlying matching
  identities $|\mathrm{create}(\phi)| = |\mathrm{destroy}(\phi)| = |\phi|$, and invariance
  $\mathrm{create}(\phi) = \mathrm{create}(-\phi) = \mathrm{create}(|\phi|)$ (`zzz.tex:578–600`):
  `SignedSet.Cobordism.createHom`, `SignedSet.Cobordism.destroyHom`,
  `SignedSet.Cobordism.createHom_id`, `SignedSet.Cobordism.destroyHom_id`,
  `SignedSet.Cobordism.destroyHom_eq_neg_createHom`, `SignedSet.Cobordism.createHom_destroyHom_abs`,
  `SignedSet.Cobordism.createHom_neg`, and `SignedSet.Cobordism.createHom_absHom`.
- Section 5 (*Signed subtraction*, Corollary 5, `zzz.tex:602–643`) and unsigned specialization
  recovering simple subtraction (`zzz.tex:646–649`): `SignedSet.Cobordism.signedSub`,
  `SignedSet.Cobordism.signedSub_eq_sub_createObj`,
  `SignedSet.Cobordism.ofUnsignedEquiv_signedSub_id`, and
  `SignedSet.Cobordism.ofUnsignedEquiv_signedSub_of_equiv`.
-/

public section

universe u

namespace Papers.arxiv_1907_09015

open CategoryTheory

/-! ### Part 1: Structural Isomorphisms in `ZSet` -/

namespace SignedSet

/-- Symmetry isomorphism `A + B ≅ B + A` in `ZSet`. -/
noncomputable def addCommIso (A B : SignedSet.{u}) : A + B ≅ B + A :=
  isoOfEquiv (Equiv.sumComm A.pos B.pos) (Equiv.sumComm A.neg B.neg)

/-- Definitional expansion of `SignedSet.addCommIso`. -/
theorem addCommIso_def (A B : SignedSet.{u}) :
    addCommIso A B = isoOfEquiv (Equiv.sumComm A.pos B.pos) (Equiv.sumComm A.neg B.neg) := by rfl

@[simp] theorem addCommIso_hom (A B : SignedSet.{u}) :
    (addCommIso A B).hom =
      Cobordism.ofEquiv (Equiv.sumComm A.pos B.pos) (Equiv.sumComm A.neg B.neg) := by rfl

@[simp] theorem addCommIso_inv (A B : SignedSet.{u}) :
    (addCommIso A B).inv =
      Cobordism.ofEquiv (Equiv.sumComm B.pos A.pos) (Equiv.sumComm B.neg A.neg) := by rfl

@[simp] theorem addCommIso_symm (A B : SignedSet.{u}) :
    (addCommIso A B).symm = addCommIso B A := by rfl

/-- Associativity isomorphism `(A + B) + C ≅ A + (B + C)` in `ZSet`. -/
noncomputable def addAssocIso (A B C : SignedSet.{u}) : (A + B) + C ≅ A + (B + C) :=
  isoOfEquiv (Equiv.sumAssoc A.pos B.pos C.pos) (Equiv.sumAssoc A.neg B.neg C.neg)

/-- Definitional expansion of `SignedSet.addAssocIso`. -/
theorem addAssocIso_def (A B C : SignedSet.{u}) :
    addAssocIso A B C =
      isoOfEquiv (Equiv.sumAssoc A.pos B.pos C.pos) (Equiv.sumAssoc A.neg B.neg C.neg) := by rfl

@[simp] theorem addAssocIso_hom (A B C : SignedSet.{u}) :
    (addAssocIso A B C).hom =
      Cobordism.ofEquiv (Equiv.sumAssoc A.pos B.pos C.pos) (Equiv.sumAssoc A.neg B.neg C.neg) := by
  rfl

@[simp] theorem addAssocIso_inv (A B C : SignedSet.{u}) :
    (addAssocIso A B C).inv =
      Cobordism.ofEquiv (Equiv.sumAssoc A.pos B.pos C.pos).symm
        (Equiv.sumAssoc A.neg B.neg C.neg).symm := by rfl

/-- Left unit isomorphism `0 + A ≅ A` in `ZSet`. -/
noncomputable def zeroAddIso (A : SignedSet.{u}) : 0 + A ≅ A :=
  isoOfEquiv (Equiv.emptySum PEmpty.{u + 1} A.pos) (Equiv.emptySum PEmpty.{u + 1} A.neg)

/-- Definitional expansion of `SignedSet.zeroAddIso`. -/
theorem zeroAddIso_def (A : SignedSet.{u}) :
    zeroAddIso A =
      isoOfEquiv (Equiv.emptySum PEmpty.{u + 1} A.pos) (Equiv.emptySum PEmpty.{u + 1} A.neg) := by
  rfl

@[simp] theorem zeroAddIso_hom (A : SignedSet.{u}) :
    (zeroAddIso A).hom =
      Cobordism.ofEquiv (Equiv.emptySum PEmpty.{u + 1} A.pos)
        (Equiv.emptySum PEmpty.{u + 1} A.neg) := by rfl

@[simp] theorem zeroAddIso_inv (A : SignedSet.{u}) :
    (zeroAddIso A).inv =
      Cobordism.ofEquiv (Equiv.emptySum PEmpty.{u + 1} A.pos).symm
        (Equiv.emptySum PEmpty.{u + 1} A.neg).symm := by rfl

/-- Right unit isomorphism `A + 0 ≅ A` in `ZSet`. -/
noncomputable def addZeroIso (A : SignedSet.{u}) : A + 0 ≅ A :=
  isoOfEquiv (Equiv.sumEmpty A.pos PEmpty.{u + 1}) (Equiv.sumEmpty A.neg PEmpty.{u + 1})

/-- Definitional expansion of `SignedSet.addZeroIso`. -/
theorem addZeroIso_def (A : SignedSet.{u}) :
    addZeroIso A =
      isoOfEquiv (Equiv.sumEmpty A.pos PEmpty.{u + 1}) (Equiv.sumEmpty A.neg PEmpty.{u + 1}) := by
  rfl

@[simp] theorem addZeroIso_hom (A : SignedSet.{u}) :
    (addZeroIso A).hom =
      Cobordism.ofEquiv (Equiv.sumEmpty A.pos PEmpty.{u + 1})
        (Equiv.sumEmpty A.neg PEmpty.{u + 1}) := by rfl

@[simp] theorem addZeroIso_inv (A : SignedSet.{u}) :
    (addZeroIso A).inv =
      Cobordism.ofEquiv (Equiv.sumEmpty A.pos PEmpty.{u + 1}).symm
        (Equiv.sumEmpty A.neg PEmpty.{u + 1}).symm := by rfl

/-- Distributivity isomorphism `-(A + B) ≅ (-A) + (-B)` in `ZSet`. -/
noncomputable def negAddIso (A B : SignedSet.{u}) : -(A + B) ≅ (-A) + (-B) :=
  isoOfEquiv (Equiv.refl (A.neg ⊕ B.neg)) (Equiv.refl (A.pos ⊕ B.pos))

/-- Definitional expansion of `SignedSet.negAddIso`. -/
theorem negAddIso_def (A B : SignedSet.{u}) :
    negAddIso A B = isoOfEquiv (Equiv.refl (A.neg ⊕ B.neg)) (Equiv.refl (A.pos ⊕ B.pos)) := by rfl

@[simp] theorem negAddIso_hom (A B : SignedSet.{u}) :
    (negAddIso A B).hom =
      Cobordism.ofEquiv (Equiv.refl (A.neg ⊕ B.neg)) (Equiv.refl (A.pos ⊕ B.pos)) := by rfl

@[simp] theorem negAddIso_inv (A B : SignedSet.{u}) :
    (negAddIso A B).inv =
      Cobordism.ofEquiv (Equiv.refl (A.neg ⊕ B.neg)) (Equiv.refl (A.pos ⊕ B.pos)) := by rfl

/-- Negated-difference isomorphism `-(A - B) ≅ B - A` in `ZSet`. -/
noncomputable def negSubIso (A B : SignedSet.{u}) : -(A - B) ≅ B - A :=
  isoOfEquiv (Equiv.sumComm A.neg B.pos) (Equiv.sumComm A.pos B.neg)

/-- Definitional expansion of `SignedSet.negSubIso`. -/
theorem negSubIso_def (A B : SignedSet.{u}) :
    negSubIso A B = isoOfEquiv (Equiv.sumComm A.neg B.pos) (Equiv.sumComm A.pos B.neg) := by rfl

@[simp] theorem negSubIso_hom (A B : SignedSet.{u}) :
    (negSubIso A B).hom =
      Cobordism.ofEquiv (Equiv.sumComm A.neg B.pos) (Equiv.sumComm A.pos B.neg) := by rfl

@[simp] theorem negSubIso_inv (A B : SignedSet.{u}) :
    (negSubIso A B).inv =
      Cobordism.ofEquiv (Equiv.sumComm B.pos A.neg) (Equiv.sumComm B.neg A.pos) := by rfl

/-- Canonical decomposition isomorphism `A⁺ - A⁻ ≅ A` for any signed set `A`. -/
noncomputable def posSubNegIso (A : SignedSet.{u}) :
    ofUnsigned A.pos - ofUnsigned A.neg ≅ A :=
  isoOfEquiv (posSubNegPosEquiv A) (posSubNegNegEquiv A)

/-- Definitional expansion of `SignedSet.posSubNegIso`. -/
theorem posSubNegIso_def (A : SignedSet.{u}) :
    posSubNegIso A = isoOfEquiv (posSubNegPosEquiv A) (posSubNegNegEquiv A) := by rfl

@[simp] theorem posSubNegIso_hom (A : SignedSet.{u}) :
    (posSubNegIso A).hom = Cobordism.ofEquiv (posSubNegPosEquiv A) (posSubNegNegEquiv A) := by rfl

@[simp] theorem posSubNegIso_inv (A : SignedSet.{u}) :
    (posSubNegIso A).inv =
      Cobordism.ofEquiv (posSubNegPosEquiv A).symm (posSubNegNegEquiv A).symm := by rfl

/-- Canonical structural isomorphism `A - A ≅ |A| - |A|` identifying `(A - A)` with the
self-difference of the unsigned total set `ofUnsigned A.abs`. -/
noncomputable def subSelfAbsIso (A : SignedSet.{u}) :
    A - A ≅ ofUnsigned A.abs - ofUnsigned A.abs :=
  isoOfEquiv (Equiv.sumEmpty (A.pos ⊕ A.neg) PEmpty.{u + 1}).symm
    ((Equiv.sumComm A.neg A.pos).trans (Equiv.emptySum PEmpty.{u + 1} (A.pos ⊕ A.neg)).symm)

/-- Definitional expansion of `SignedSet.subSelfAbsIso`. -/
theorem subSelfAbsIso_def (A : SignedSet.{u}) :
    subSelfAbsIso A =
      isoOfEquiv (Equiv.sumEmpty (A.pos ⊕ A.neg) PEmpty.{u + 1}).symm
        ((Equiv.sumComm A.neg A.pos).trans
          (Equiv.emptySum PEmpty.{u + 1} (A.pos ⊕ A.neg)).symm) := by rfl

@[simp] theorem subSelfAbsIso_hom (A : SignedSet.{u}) :
    (subSelfAbsIso A).hom =
      Cobordism.ofEquiv (Equiv.sumEmpty (A.pos ⊕ A.neg) PEmpty.{u + 1}).symm
        ((Equiv.sumComm A.neg A.pos).trans
          (Equiv.emptySum PEmpty.{u + 1} (A.pos ⊕ A.neg)).symm) := by rfl

/-- Canonical structural isomorphism identifying `B - A` with the difference of unsigned sets
`ofUnsigned (.of (A.neg ⊕ B.pos)) - ofUnsigned (.of (A.pos ⊕ B.neg))`. -/
noncomputable def subHomAbsIso (A B : SignedSet.{u}) :
    B - A ≅ ofUnsigned (.of (A.neg ⊕ B.pos)) - ofUnsigned (.of (A.pos ⊕ B.neg)) :=
  isoOfEquiv
    ((Equiv.sumComm B.pos A.neg).trans (Equiv.sumEmpty (A.neg ⊕ B.pos) PEmpty.{u + 1}).symm)
    ((Equiv.sumComm B.neg A.pos).trans (Equiv.emptySum PEmpty.{u + 1} (A.pos ⊕ B.neg)).symm)

/-- Definitional expansion of `SignedSet.subHomAbsIso`. -/
theorem subHomAbsIso_def (A B : SignedSet.{u}) :
    subHomAbsIso A B =
      isoOfEquiv
        ((Equiv.sumComm B.pos A.neg).trans (Equiv.sumEmpty (A.neg ⊕ B.pos) PEmpty.{u + 1}).symm)
        ((Equiv.sumComm B.neg A.pos).trans
          (Equiv.emptySum PEmpty.{u + 1} (A.pos ⊕ B.neg)).symm) := by rfl

@[simp] theorem subHomAbsIso_hom (A B : SignedSet.{u}) :
    (subHomAbsIso A B).hom =
      Cobordism.ofEquiv
        ((Equiv.sumComm B.pos A.neg).trans (Equiv.sumEmpty (A.neg ⊕ B.pos) PEmpty.{u + 1}).symm)
        ((Equiv.sumComm B.neg A.pos).trans
          (Equiv.emptySum PEmpty.{u + 1} (A.pos ⊕ B.neg)).symm) := by rfl

/-- Canonical structural isomorphism `B + (D - D) ≅ B - (D - D)` swapping the two copies of `D`
in the second summand. -/
noncomputable def addSubSelfIso (B D : SignedSet.{u}) : B + (D - D) ≅ B - (D - D) :=
  isoOfEquiv ((Equiv.refl B.pos).sumCongr (Equiv.sumComm D.pos D.neg))
    ((Equiv.refl B.neg).sumCongr (Equiv.sumComm D.neg D.pos))

/-- Definitional expansion of `SignedSet.addSubSelfIso`. -/
theorem addSubSelfIso_def (B D : SignedSet.{u}) :
    addSubSelfIso B D =
      isoOfEquiv ((Equiv.refl B.pos).sumCongr (Equiv.sumComm D.pos D.neg))
        ((Equiv.refl B.neg).sumCongr (Equiv.sumComm D.neg D.pos)) := by rfl

@[simp] theorem addSubSelfIso_hom (B D : SignedSet.{u}) :
    (addSubSelfIso B D).hom =
      Cobordism.ofEquiv ((Equiv.refl B.pos).sumCongr (Equiv.sumComm D.pos D.neg))
        ((Equiv.refl B.neg).sumCongr (Equiv.sumComm D.neg D.pos)) := by rfl

/-- The sum of two unsigned signed sets is unsigned. -/
theorem isUnsigned_add {A B : SignedSet.{u}} (hA : A.IsUnsigned) (hB : B.IsUnsigned) :
    (A + B).IsUnsigned := by
  rw [isUnsigned_iff] at hA hB ⊢; exact @instIsEmptySum A.neg B.neg hA hB

/-- Canonical isomorphism `ofUnsigned (X ⊕ Y) ≅ ofUnsigned X + ofUnsigned Y` in `ZSet`. -/
noncomputable def ofUnsignedAddIso (X Y : FintypeCat.{u}) :
    ofUnsigned (.of (X ⊕ Y)) ≅ ofUnsigned X + ofUnsigned Y :=
  isoOfEquiv (Equiv.refl (X ⊕ Y)) (Equiv.sumEmpty PEmpty.{u + 1} PEmpty.{u + 1}).symm

/-- Definitional expansion of `SignedSet.ofUnsignedAddIso`. -/
theorem ofUnsignedAddIso_def (X Y : FintypeCat.{u}) :
    ofUnsignedAddIso X Y =
      isoOfEquiv (Equiv.refl (X ⊕ Y)) (Equiv.sumEmpty PEmpty.{u + 1} PEmpty.{u + 1}).symm := by rfl

@[simp] theorem ofUnsignedAddIso_hom (X Y : FintypeCat.{u}) :
    (ofUnsignedAddIso X Y).hom =
      Cobordism.ofEquiv (Equiv.refl (X ⊕ Y))
        (Equiv.sumEmpty PEmpty.{u + 1} PEmpty.{u + 1}).symm := by rfl

@[simp] theorem ofUnsignedAddIso_inv (X Y : FintypeCat.{u}) :
    (ofUnsignedAddIso X Y).inv =
      Cobordism.ofEquiv (Equiv.refl (X ⊕ Y))
        (Equiv.sumEmpty PEmpty.{u + 1} PEmpty.{u + 1}) := by rfl

end SignedSet

namespace SignedFinset

/-- Subset-complement splitting isomorphism `A + (X \ A) ≅ X` in `ZSet` for `A ⊆ X`. -/
noncomputable def splitIso {α : Type u} {A X : SignedFinset α} (h : A ⊆ X) :
    A.toSignedSet + (X \ A).toSignedSet ≅ X.toSignedSet :=
  SignedSet.isoOfEquiv (splitPosEquiv h) (splitNegEquiv h)

/-- Definitional expansion of `SignedFinset.splitIso`. -/
theorem splitIso_def {α : Type u} {A X : SignedFinset α} (h : A ⊆ X) :
    splitIso h = SignedSet.isoOfEquiv (splitPosEquiv h) (splitNegEquiv h) := by rfl

@[simp] theorem splitIso_hom {α : Type u} {A X : SignedFinset α} (h : A ⊆ X) :
    (splitIso h).hom = SignedSet.Cobordism.ofEquiv (splitPosEquiv h) (splitNegEquiv h) := by rfl

@[simp] theorem splitIso_inv {α : Type u} {A X : SignedFinset α} (h : A ⊆ X) :
    (splitIso h).inv =
      SignedSet.Cobordism.ofEquiv (splitPosEquiv h).symm (splitNegEquiv h).symm := by rfl

end SignedFinset

namespace SignedSubset

/-- Subset-complement splitting isomorphism `A + (X \ A) ≅ X` in `ZSet` for a signed subset `A`
of `X`. -/
noncomputable def splitIso {X : SignedSet.{u}} (A : SignedSubset X) :
    A.toSignedSet + (⊤ \ A).toSignedSet ≅ X :=
  SignedSet.isoOfEquiv (splitPosEquiv A) (splitNegEquiv A)

/-- Definitional expansion of `SignedSubset.splitIso`. -/
theorem splitIso_def {X : SignedSet.{u}} (A : SignedSubset X) :
    splitIso A = SignedSet.isoOfEquiv (splitPosEquiv A) (splitNegEquiv A) := by rfl

@[simp] theorem splitIso_hom {X : SignedSet.{u}} (A : SignedSubset X) :
    (splitIso A).hom = SignedSet.Cobordism.ofEquiv (splitPosEquiv A) (splitNegEquiv A) := by rfl

@[simp] theorem splitIso_inv {X : SignedSet.{u}} (A : SignedSubset X) :
    (splitIso A).inv =
      SignedSet.Cobordism.ofEquiv (splitPosEquiv A).symm (splitNegEquiv A).symm := by rfl

end SignedSubset

/-! ### Part 2: Sum, Negation, and Difference of Cobordisms -/

namespace SignedSet.Cobordism

private lemma cancel_apply_of_semiconj {α β γ α' β' γ' : Type*} [Finite γ] [Finite γ']
    (f : α ⊕ γ ≃ β ⊕ γ) (M : α' ⊕ γ' ≃ β' ⊕ γ') (ιB : β → β') (ιC : γ → γ') (a : α) (a' : α')
    (h0 : M (Sum.inl a') = Sum.map ιB ιC (f (Sum.inl a)))
    (hsem : Function.Semiconj (Sum.map ιB ιC) (stepSum f) (stepSum M)) :
    cancel M a' = ιB (cancel f a) := by
  obtain ⟨n, hn, hr⟩ := (cancel_apply_eq_iff f a).mp rfl
  have hiter : ∀ k : ℕ, (stepSum M)^[k] (M (Sum.inl a')) =
      Sum.map ιB ιC ((stepSum f)^[k] (f (Sum.inl a))) := fun k ↦ by
    rw [h0]; exact ((hsem.iterate_right k).eq _).symm
  refine (cancel_apply_eq_iff M a').mpr ⟨n, ?_, fun k hk ↦ ?_⟩
  · rw [hiter n, hn]; rfl
  · obtain ⟨c, hc⟩ := Sum.isRight_iff.mp (hr k hk)
    rw [hiter k, hc]; rfl

private lemma cancel_sumCongr_cancel {α₁ β₁ γ₁ α₂ β₂ γ₂ : Type*} [Finite γ₁] [Finite γ₂]
    (f : α₁ ⊕ γ₁ ≃ β₁ ⊕ γ₁) (g : α₂ ⊕ γ₂ ≃ β₂ ⊕ γ₂) :
    (cancel f).sumCongr (cancel g) =
      cancel ((Equiv.sumSumSumComm α₁ α₂ γ₁ γ₂).trans
        ((f.sumCongr g).trans (Equiv.sumSumSumComm β₁ γ₁ β₂ γ₂))) := by
  let M := (Equiv.sumSumSumComm α₁ α₂ γ₁ γ₂).trans
    ((f.sumCongr g).trans (Equiv.sumSumSumComm β₁ γ₁ β₂ γ₂))
  ext x; symm
  rcases x with a₁ | a₂
  · exact cancel_apply_of_semiconj f M Sum.inl Sum.inl a₁ (Sum.inl a₁)
      (by cases hf : f (Sum.inl a₁) <;> simp [M, hf])
      (fun y ↦ by
        rcases y with b₁ | c₁
        · rfl
        · cases hf : f (Sum.inr c₁) <;> simp [M, hf])
  · exact cancel_apply_of_semiconj g M Sum.inr Sum.inr a₂ (Sum.inr a₂)
      (by cases hg : g (Sum.inl a₂) <;> simp [M, hg])
      (fun y ↦ by
        rcases y with b₂ | c₂
        · rfl
        · cases hg : g (Sum.inr c₂) <;> simp [M, hg])

/-- Disjoint sum `f + g : A + C ⟶ B + D` of cobordisms `f : A ⟶ B` and `g : C ⟶ D`. -/
def add {A B C D : SignedSet.{u}} (f : A ⟶ B) (g : C ⟶ D) : A + C ⟶ B + D :=
  ⟨(Equiv.sumSumSumComm A.pos C.pos B.neg D.neg).trans
    ((f.toEquiv.sumCongr g.toEquiv).trans (Equiv.sumSumSumComm A.neg B.pos C.neg D.pos))⟩

/-- Definitional expansion of `SignedSet.Cobordism.add`. -/
theorem add_def {A B C D : SignedSet.{u}} (f : A ⟶ B) (g : C ⟶ D) :
    Cobordism.add f g = ⟨(Equiv.sumSumSumComm A.pos C.pos B.neg D.neg).trans
      ((f.toEquiv.sumCongr g.toEquiv).trans (Equiv.sumSumSumComm A.neg B.pos C.neg D.pos))⟩ := by
  rfl

@[simp] theorem add_toEquiv {A B C D : SignedSet.{u}} (f : A ⟶ B) (g : C ⟶ D) :
    (Cobordism.add f g).toEquiv = (Equiv.sumSumSumComm A.pos C.pos B.neg D.neg).trans
      ((f.toEquiv.sumCongr g.toEquiv).trans (Equiv.sumSumSumComm A.neg B.pos C.neg D.pos)) := by rfl

@[simp] theorem add_id (A B : SignedSet.{u}) : Cobordism.add (𝟙 A) (𝟙 B) = 𝟙 (A + B) := by
  ext x; rcases x with (a | b) | (a | b) <;> rfl

/-- Adding two structural `ofEquiv` cobordisms yields the `ofEquiv` of `Equiv.sumCongr` on positive
and negative parts. -/
theorem add_ofEquiv {A₁ B₁ A₂ B₂ : SignedSet.{u}}
    (ePos₁ : A₁.pos ≃ B₁.pos) (eNeg₁ : A₁.neg ≃ B₁.neg)
    (ePos₂ : A₂.pos ≃ B₂.pos) (eNeg₂ : A₂.neg ≃ B₂.neg) :
    Cobordism.add (ofEquiv ePos₁ eNeg₁) (ofEquiv ePos₂ eNeg₂) =
      ofEquiv (ePos₁.sumCongr ePos₂) (eNeg₁.sumCongr eNeg₂) := by
  ext x; rcases x with (a₁ | a₂) | (b₁ | b₂) <;> rfl

/-- Bifunctoriality of cobordism addition with respect to composition in `ZSet`. -/
theorem add_comp {A₁ B₁ C₁ A₂ B₂ C₂ : SignedSet.{u}}
    (f₁ : A₁ ⟶ B₁) (f₂ : B₁ ⟶ C₁) (g₁ : A₂ ⟶ B₂) (g₂ : B₂ ⟶ C₂) :
    Cobordism.add (f₁ ≫ f₂) (g₁ ≫ g₂) = Cobordism.add f₁ g₁ ≫ Cobordism.add f₂ g₂ := by
  apply hom_ext
  rw [add_toEquiv, comp_toEquiv', comp_toEquiv', comp_toEquiv', cancel_sumCongr_cancel,
    ← cancel_conj_left (Equiv.sumSumSumComm A₁.pos A₂.pos C₁.neg C₂.neg) _
      (Equiv.sumSumSumComm A₁.neg C₁.pos A₂.neg C₂.pos),
    ← cancel_conj_right _ (Equiv.sumSumSumComm B₁.pos B₁.neg B₂.pos B₂.neg)]
  congr 1
  let core := (f₁.toEquiv.sumCongr g₁.toEquiv).sumCongr (f₂.toEquiv.sumCongr g₂.toEquiv)
  have hmid₁ : (combinedMatch f₁ f₂).sumCongr (combinedMatch g₁ g₂) =
      (((wireLeft A₁ B₁ C₁).sumCongr (wireLeft A₂ B₂ C₂)).trans (Equiv.sumSumSumComm _ _ _ _)).trans
        (core.trans ((Equiv.sumSumSumComm _ _ _ _).trans
          ((wireRight A₁ B₁ C₁).sumCongr (wireRight A₂ B₂ C₂)))) := by
    rw [combinedMatch_def, combinedMatch_def]
    ext x; rcases x with ((a₁ | c₁) | (b₁ | b₁)) | ((a₂ | c₂) | (b₂ | b₂)) <;> rfl
  have hmid₂ : combinedMatch (Cobordism.add f₁ g₁) (Cobordism.add f₂ g₂) =
      ((wireLeft (A₁ + A₂) (B₁ + B₂) (C₁ + C₂)).trans
        ((Equiv.sumSumSumComm A₁.pos A₂.pos B₁.neg B₂.neg).sumCongr
          (Equiv.sumSumSumComm B₁.pos B₂.pos C₁.neg C₂.neg))).trans
        (core.trans (((Equiv.sumSumSumComm A₁.neg B₁.pos A₂.neg B₂.pos).sumCongr
          (Equiv.sumSumSumComm B₁.neg C₁.pos B₂.neg C₂.pos)).trans
          (wireRight (A₁ + A₂) (B₁ + B₂) (C₁ + C₂)))) := by
    rw [combinedMatch_def, add_toEquiv, add_toEquiv]
    ext x; rcases x with ((a₁ | a₂) | (c₁ | c₂)) | ((b₁ | b₂) | (b₁ | b₂)) <;> rfl
  have hL : (((Equiv.refl ((A₁.pos ⊕ A₂.pos) ⊕ (C₁.neg ⊕ C₂.neg))).sumCongr
        (Equiv.sumSumSumComm B₁.pos B₁.neg B₂.pos B₂.neg).symm).trans
      (((Equiv.sumSumSumComm A₁.pos A₂.pos C₁.neg C₂.neg).sumCongr
          (Equiv.refl ((B₁.pos ⊕ B₁.neg) ⊕ (B₂.pos ⊕ B₂.neg)))).trans
        ((Equiv.sumSumSumComm _ _ _ _).trans
          (((wireLeft A₁ B₁ C₁).sumCongr (wireLeft A₂ B₂ C₂)).trans
            (Equiv.sumSumSumComm _ _ _ _))))) =
      (wireLeft (A₁ + A₂) (B₁ + B₂) (C₁ + C₂)).trans
        ((Equiv.sumSumSumComm A₁.pos A₂.pos B₁.neg B₂.neg).sumCongr
          (Equiv.sumSumSumComm B₁.pos B₂.pos C₁.neg C₂.neg)) := by
    ext x; rcases x with ((a₁ | a₂) | (c₁ | c₂)) | ((b₁ | b₂) | (b₁ | b₂)) <;> rfl
  have hR : ((Equiv.sumSumSumComm (A₁.neg ⊕ B₁.pos) (A₂.neg ⊕ B₂.pos)
        (B₁.neg ⊕ C₁.pos) (B₂.neg ⊕ C₂.pos)).trans
      (((wireRight A₁ B₁ C₁).sumCongr (wireRight A₂ B₂ C₂)).trans
        ((Equiv.sumSumSumComm (A₁.neg ⊕ C₁.pos) (B₁.pos ⊕ B₁.neg)
            (A₂.neg ⊕ C₂.pos) (B₂.pos ⊕ B₂.neg)).trans
          (((Equiv.sumSumSumComm A₁.neg C₁.pos A₂.neg C₂.pos).sumCongr
              (Equiv.refl ((B₁.pos ⊕ B₁.neg) ⊕ (B₂.pos ⊕ B₂.neg)))).trans
            ((Equiv.refl ((A₁.neg ⊕ A₂.neg) ⊕ (C₁.pos ⊕ C₂.pos))).sumCongr
              (Equiv.sumSumSumComm B₁.pos B₁.neg B₂.pos B₂.neg)))))) =
      ((Equiv.sumSumSumComm A₁.neg B₁.pos A₂.neg B₂.pos).sumCongr
        (Equiv.sumSumSumComm B₁.neg C₁.pos B₂.neg C₂.pos)).trans
        (wireRight (A₁ + A₂) (B₁ + B₂) (C₁ + C₂)) := by
    ext x; rcases x with ((a₁ | b₁) | (a₂ | b₂)) | ((b₁ | c₁) | (b₂ | c₂)) <;> rfl
  rw [hmid₁, hmid₂, ← hL, ← hR]
  simp only [Equiv.trans_assoc]

/-- Disjoint sum `e₁ + e₂ : A + C ≅ B + D` of isomorphisms in `ZSet`. -/
noncomputable def addIso {A B C D : SignedSet.{u}} (e₁ : A ≅ B) (e₂ : C ≅ D) :
    A + C ≅ B + D where
  hom := Cobordism.add e₁.hom e₂.hom
  inv := Cobordism.add e₁.inv e₂.inv
  hom_inv_id := by rw [← add_comp, e₁.hom_inv_id, e₂.hom_inv_id, add_id]
  inv_hom_id := by rw [← add_comp, e₁.inv_hom_id, e₂.inv_hom_id, add_id]

@[simp] theorem addIso_hom {A B C D : SignedSet.{u}} (e₁ : A ≅ B) (e₂ : C ≅ D) :
    (addIso e₁ e₂).hom = Cobordism.add e₁.hom e₂.hom := by rfl

@[simp] theorem addIso_inv {A B C D : SignedSet.{u}} (e₁ : A ≅ B) (e₂ : C ≅ D) :
    (addIso e₁ e₂).inv = Cobordism.add e₁.inv e₂.inv := by rfl

/-- Negation `-f : -B ⟶ -A` of a cobordism `f : A ⟶ B`, reversing arrow direction by conjugating
`f.toEquiv` with `Equiv.sumComm`. -/
def neg {A B : SignedSet.{u}} (f : A ⟶ B) : -B ⟶ -A :=
  ⟨(Equiv.sumComm B.neg A.pos).trans (f.toEquiv.trans (Equiv.sumComm A.neg B.pos))⟩

/-- Definitional expansion of `SignedSet.Cobordism.neg`. -/
theorem neg_def {A B : SignedSet.{u}} (f : A ⟶ B) :
    Cobordism.neg f =
      ⟨(Equiv.sumComm B.neg A.pos).trans (f.toEquiv.trans (Equiv.sumComm A.neg B.pos))⟩ := by rfl

@[simp] theorem neg_toEquiv {A B : SignedSet.{u}} (f : A ⟶ B) :
    (Cobordism.neg f).toEquiv =
      (Equiv.sumComm B.neg A.pos).trans (f.toEquiv.trans (Equiv.sumComm A.neg B.pos)) := by rfl

/-- Conjugating `|-f| : B⁻ ⊕ A⁺ ≃ B⁺ ⊕ A⁻` by `Equiv.sumComm` recovers `|f| : A⁺ ⊕ B⁻ ≃ A⁻ ⊕ B⁺`. -/
theorem neg_toEquiv_conj {A B : SignedSet.{u}} (f : A ⟶ B) :
    (Equiv.sumComm A.pos B.neg).trans
        ((Cobordism.neg f).toEquiv.trans (Equiv.sumComm B.pos A.neg)) = f.toEquiv := by
  ext x; rcases x with a | b <;> simp

@[simp] theorem neg_id (A : SignedSet.{u}) : Cobordism.neg (𝟙 A) = 𝟙 (-A) := by
  ext x; rcases x with a | a <;> rfl

@[simp] theorem neg_neg_cobordism {A B : SignedSet.{u}} (f : A ⟶ B) :
    Cobordism.neg (Cobordism.neg f) = f := by
  ext x; rcases x with a | b <;> simp

/-- Negating a structural `ofEquiv` cobordism swaps and inverts the positive and negative
equivalences. -/
theorem neg_ofEquiv {A B : SignedSet.{u}} (ePos : A.pos ≃ B.pos) (eNeg : A.neg ≃ B.neg) :
    Cobordism.neg (ofEquiv ePos eNeg) = ofEquiv eNeg.symm ePos.symm := by
  ext x; rcases x with b | a <;> rfl

/-- Contravariant functoriality of cobordism negation: `-(f ≫ g) = (-g) ≫ (-f)`. -/
theorem neg_comp {A B C : SignedSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Cobordism.neg (f ≫ g) = Cobordism.neg g ≫ Cobordism.neg f := by
  apply hom_ext
  rw [neg_toEquiv, comp_toEquiv', comp_toEquiv',
    ← cancel_conj_left (Equiv.sumComm C.neg A.pos) _ (Equiv.sumComm A.neg C.pos),
    ← cancel_conj_right (combinedMatch (Cobordism.neg g) (Cobordism.neg f))
      (Equiv.sumComm B.neg B.pos)]
  congr 1
  let core := g.toEquiv.sumCongr f.toEquiv
  have hmid₁ : combinedMatch f g =
      ((wireLeft A B C).trans (Equiv.sumComm _ _)).trans
        (core.trans ((Equiv.sumComm _ _).trans (wireRight A B C))) := by
    rw [combinedMatch_def]; ext x; rcases x with (a | c) | (b | b) <;> rfl
  have hmid₂ : combinedMatch (Cobordism.neg g) (Cobordism.neg f) =
      ((wireLeft (-C) (-B) (-A)).trans
        ((Equiv.sumComm C.neg B.pos).sumCongr (Equiv.sumComm B.neg A.pos))).trans
        (core.trans (((Equiv.sumComm B.neg C.pos).sumCongr (Equiv.sumComm A.neg B.pos)).trans
          (wireRight (-C) (-B) (-A)))) := by
    rw [combinedMatch_def, neg_toEquiv, neg_toEquiv]
    ext x; rcases x with (c | a) | (b | b) <;> rfl
  have hL : ((Equiv.sumComm C.neg A.pos).sumCongr (Equiv.refl (B.pos ⊕ B.neg))).trans
      ((wireLeft A B C).trans (Equiv.sumComm _ _)) =
      (((Equiv.refl ((-C).pos ⊕ (-A).neg)).sumCongr (Equiv.sumComm B.neg B.pos).symm).trans
        ((wireLeft (-C) (-B) (-A)).trans
          ((Equiv.sumComm C.neg B.pos).sumCongr (Equiv.sumComm B.neg A.pos)))) := by
    ext x; rcases x with (c | a) | (b | b) <;> rfl
  have hR : ((Equiv.sumComm (B.neg ⊕ C.pos) (A.neg ⊕ B.pos)).trans
      ((wireRight A B C).trans
        ((Equiv.sumComm A.neg C.pos).sumCongr (Equiv.refl (B.pos ⊕ B.neg))))) =
      (((Equiv.sumComm B.neg C.pos).sumCongr (Equiv.sumComm A.neg B.pos)).trans
        ((wireRight (-C) (-B) (-A)).trans
          ((Equiv.refl ((-C).neg ⊕ (-A).pos)).sumCongr (Equiv.sumComm B.neg B.pos)))) := by
    ext x; rcases x with (b | c) | (a | b) <;> rfl
  rw [hmid₁, hmid₂]
  simp only [← Equiv.trans_assoc] at hL ⊢; rw [hL]
  simp only [Equiv.trans_assoc] at hR ⊢; rw [hR]

/-- Difference `f - g : A - D ⟶ B - C` of cobordisms `f : A ⟶ B` and `g : C ⟶ D`, defined as
`f + (-g)`. -/
def sub {A B C D : SignedSet.{u}} (f : A ⟶ B) (g : C ⟶ D) : A - D ⟶ B - C :=
  Cobordism.add f (Cobordism.neg g)

/-- Definitional expansion of `SignedSet.Cobordism.sub`. -/
theorem sub_def {A B C D : SignedSet.{u}} (f : A ⟶ B) (g : C ⟶ D) :
    Cobordism.sub f g = Cobordism.add f (Cobordism.neg g) := by rfl

@[simp] theorem sub_toEquiv {A B C D : SignedSet.{u}} (f : A ⟶ B) (g : C ⟶ D) :
    (Cobordism.sub f g).toEquiv = (Cobordism.add f (Cobordism.neg g)).toEquiv := by rfl

/-- Functoriality of cobordism subtraction (covariant in the first argument, contravariant in the
second). -/
theorem sub_comp {A₁ B₁ C₁ A₂ B₂ C₂ : SignedSet.{u}}
    (f₁ : A₁ ⟶ B₁) (f₂ : B₁ ⟶ C₁) (g₁ : C₂ ⟶ B₂) (g₂ : B₂ ⟶ A₂) :
    Cobordism.sub (f₁ ≫ f₂) (g₁ ≫ g₂) = Cobordism.sub f₁ g₂ ≫ Cobordism.sub f₂ g₁ := by
  rw [sub_def, sub_def, sub_def, neg_comp, add_comp]

/-- Decomposition of the identity cobordism `𝟙 A` into `𝟙 (ofUnsigned A.pos) - 𝟙 (ofUnsigned A.neg)`
along `posSubNegIso A : A⁺ - A⁻ ≅ A`. -/
theorem posSubNegIso_sub_id (A : SignedSet.{u}) :
    (posSubNegIso A).inv ≫
        Cobordism.sub (𝟙 (ofUnsigned A.pos)) (𝟙 (ofUnsigned A.neg)) ≫
        (posSubNegIso A).hom = 𝟙 A := by
  rw [posSubNegIso_inv, posSubNegIso_hom, ofEquiv_comp, comp_ofEquiv]
  ext x
  rcases x with a | a
  · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumComm_apply,
      Sum.map_inl, Equiv.symm_symm, sub_toEquiv, add_toEquiv, neg_toEquiv,
      id_toEquiv', posSubNegPosEquiv_symm_apply]
    exact congrArg Sum.inr (posSubNegPosEquiv_inl A a)
  · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply, Equiv.sumComm_apply,
      Sum.map_inr, Equiv.symm_symm, sub_toEquiv, add_toEquiv, neg_toEquiv,
      id_toEquiv', posSubNegNegEquiv_symm_apply]
    exact congrArg Sum.inl (posSubNegNegEquiv_inr A a)

/-! ### Part 3: Creation and Destruction Cobordisms -/

/-- Creation cobordism `0 ⟶ A - A` pairing the positive and negative copies of `A`. -/
def createObj (A : SignedSet.{u}) : (0 : SignedSet.{u}) ⟶ A - A :=
  ⟨(Equiv.refl PEmpty.{u + 1}).sumCongr (Equiv.sumComm A.neg A.pos)⟩

/-- Definitional expansion of `SignedSet.Cobordism.createObj`. -/
theorem createObj_def (A : SignedSet.{u}) :
    createObj A = ⟨(Equiv.refl PEmpty.{u + 1}).sumCongr (Equiv.sumComm A.neg A.pos)⟩ := by rfl

@[simp] theorem createObj_toEquiv (A : SignedSet.{u}) :
    (createObj A).toEquiv = (Equiv.refl PEmpty.{u + 1}).sumCongr (Equiv.sumComm A.neg A.pos) := by
  rfl

/-- Destruction cobordism `A - A ⟶ 0` annihilating the positive and negative copies of `A`. -/
def destroyObj (A : SignedSet.{u}) : A - A ⟶ 0 :=
  ⟨(Equiv.sumComm A.pos A.neg).sumCongr (Equiv.refl PEmpty.{u + 1})⟩

/-- Definitional expansion of `SignedSet.Cobordism.destroyObj`. -/
theorem destroyObj_def (A : SignedSet.{u}) :
    destroyObj A = ⟨(Equiv.sumComm A.pos A.neg).sumCongr (Equiv.refl PEmpty.{u + 1})⟩ := by rfl

@[simp] theorem destroyObj_toEquiv (A : SignedSet.{u}) :
    (destroyObj A).toEquiv = (Equiv.sumComm A.pos A.neg).sumCongr (Equiv.refl PEmpty.{u + 1}) := by
  rfl

/-- Destruction equals negated creation along `(negSubIso A A).inv : A - A ⟶ -(A - A)`. -/
theorem destroyObj_eq_neg_createObj (A : SignedSet.{u}) :
    destroyObj A = (negSubIso A A).inv ≫ Cobordism.neg (createObj A) := by
  rw [negSubIso_inv, ofEquiv_comp]; ext x; rcases x with (a | a) | e <;> rfl

/-- Stripping the empty summand and swapping components of `(createObj A).toEquiv` yields the
identity matching on `|A|`. -/
theorem createObj_abs_equiv (A : SignedSet.{u}) :
    (Equiv.sumComm A.pos A.neg).trans
        ((Equiv.emptySum PEmpty.{u + 1} (A.neg ⊕ A.pos)).symm.trans
          ((createObj A).toEquiv.trans (Equiv.emptySum PEmpty.{u + 1} (A.pos ⊕ A.neg)))) =
      Equiv.refl A.abs := by
  ext x; rcases x with a | a <;> rfl

/-- Stripping the empty summand and swapping components of `(destroyObj A).toEquiv` yields the
identity matching on `|A|`. -/
theorem destroyObj_abs_equiv (A : SignedSet.{u}) :
    (Equiv.sumEmpty (A.pos ⊕ A.neg) PEmpty.{u + 1}).symm.trans
        ((destroyObj A).toEquiv.trans
          ((Equiv.sumEmpty (A.neg ⊕ A.pos) PEmpty.{u + 1}).trans (Equiv.sumComm A.neg A.pos))) =
      Equiv.refl A.abs := by
  ext x; rcases x with a | a <;> rfl

/-- Four-way identity `|create(A)| = |destroy(A)| = |id(A)| = id(|A|)` after stripping `PEmpty`
unit summands and applying `Equiv.sumComm`. -/
theorem createObj_destroyObj_id_abs (A : SignedSet.{u}) :
    let createAbs := (Equiv.sumComm A.pos A.neg).trans
      ((Equiv.emptySum PEmpty.{u + 1} (A.neg ⊕ A.pos)).symm.trans
        ((createObj A).toEquiv.trans (Equiv.emptySum PEmpty.{u + 1} (A.pos ⊕ A.neg))))
    let destroyAbs := (Equiv.sumEmpty (A.pos ⊕ A.neg) PEmpty.{u + 1}).symm.trans
      ((destroyObj A).toEquiv.trans
        ((Equiv.sumEmpty (A.neg ⊕ A.pos) PEmpty.{u + 1}).trans (Equiv.sumComm A.neg A.pos)))
    let idAbs := (𝟙 A : A ⟶ A).toEquiv.trans (Equiv.sumComm A.neg A.pos)
    createAbs = destroyAbs ∧ destroyAbs = idAbs ∧ idAbs = Equiv.refl A.abs :=
  ⟨(createObj_abs_equiv A).trans (destroyObj_abs_equiv A).symm,
    (destroyObj_abs_equiv A).trans (id_toEquiv_trans_sumComm A).symm,
    id_toEquiv_trans_sumComm A⟩

/-- `createObj (-A)` agrees with `createObj A` along `addCommIso A (-A) : A - A ≅ (-A) - (-A)`. -/
theorem createObj_neg (A : SignedSet.{u}) :
    createObj (-A) = createObj A ≫ (addCommIso A (-A)).hom := by
  rw [addCommIso_hom, comp_ofEquiv]; ext x; rcases x with e | (a | a) <;> rfl

/-- `createObj (ofUnsigned A.abs)` agrees with `createObj A` along
`subSelfAbsIso A : A - A ≅ |A| - |A|`. -/
theorem createObj_abs (A : SignedSet.{u}) :
    createObj (ofUnsigned A.abs) = createObj A ≫ (subSelfAbsIso A).hom := by
  rw [subSelfAbsIso_hom]
  refine Eq.trans ?_ (comp_ofEquiv (createObj A) _ _).symm
  ext x; rcases x with e | (e | (a | a)) <;> first | rfl | exact PEmpty.elim e

/-- Creation cobordism `0 ⟶ B - A` associated with any cobordism `φ : A ⟶ B`. -/
def createHom {A B : SignedSet.{u}} (φ : A ⟶ B) : (0 : SignedSet.{u}) ⟶ B - A :=
  ⟨(Equiv.refl PEmpty.{u + 1}).sumCongr
    ((Equiv.sumComm B.neg A.pos).trans (φ.toEquiv.trans (Equiv.sumComm A.neg B.pos)))⟩

/-- Definitional expansion of `SignedSet.Cobordism.createHom`. -/
theorem createHom_def {A B : SignedSet.{u}} (φ : A ⟶ B) :
    createHom φ = ⟨(Equiv.refl PEmpty.{u + 1}).sumCongr
      ((Equiv.sumComm B.neg A.pos).trans (φ.toEquiv.trans (Equiv.sumComm A.neg B.pos)))⟩ := by rfl

@[simp] theorem createHom_toEquiv {A B : SignedSet.{u}} (φ : A ⟶ B) :
    (createHom φ).toEquiv = (Equiv.refl PEmpty.{u + 1}).sumCongr
      ((Equiv.sumComm B.neg A.pos).trans (φ.toEquiv.trans (Equiv.sumComm A.neg B.pos))) := by rfl

/-- Destruction cobordism `A - B ⟶ 0` associated with any cobordism `φ : A ⟶ B`. -/
def destroyHom {A B : SignedSet.{u}} (φ : A ⟶ B) : A - B ⟶ 0 :=
  ⟨φ.toEquiv.sumCongr (Equiv.refl PEmpty.{u + 1})⟩

/-- Definitional expansion of `SignedSet.Cobordism.destroyHom`. -/
theorem destroyHom_def {A B : SignedSet.{u}} (φ : A ⟶ B) :
    destroyHom φ = ⟨φ.toEquiv.sumCongr (Equiv.refl PEmpty.{u + 1})⟩ := by rfl

@[simp] theorem destroyHom_toEquiv {A B : SignedSet.{u}} (φ : A ⟶ B) :
    (destroyHom φ).toEquiv = φ.toEquiv.sumCongr (Equiv.refl PEmpty.{u + 1}) := by rfl

@[simp] theorem createHom_id (A : SignedSet.{u}) : createHom (𝟙 A) = createObj A := by
  ext x; rcases x with e | (a | a) <;> rfl

@[simp] theorem destroyHom_id (A : SignedSet.{u}) : destroyHom (𝟙 A) = destroyObj A := by rfl

/-- Destruction of `φ : A ⟶ B` equals negated creation along
`(negSubIso B A).inv : A - B ⟶ -(B - A)`. -/
theorem destroyHom_eq_neg_createHom {A B : SignedSet.{u}} (φ : A ⟶ B) :
    destroyHom φ = (negSubIso B A).inv ≫ Cobordism.neg (createHom φ) := by
  rw [negSubIso_inv, ofEquiv_comp]
  apply hom_ext
  ext x
  rcases (x : (A.pos ⊕ B.neg) ⊕ PEmpty.{u + 1}) with (a | b) | e
  · change Sum.inl (φ.toEquiv (Sum.inl a)) =
      ((Equiv.sumComm A.neg B.pos).symm.sumCongr (Equiv.refl PEmpty.{u + 1}))
        (Sum.inl (Equiv.sumComm A.neg B.pos (φ.toEquiv (Sum.inl a))))
    cases φ.toEquiv (Sum.inl a) <;> rfl
  · change Sum.inl (φ.toEquiv (Sum.inr b)) =
      ((Equiv.sumComm A.neg B.pos).symm.sumCongr (Equiv.refl PEmpty.{u + 1}))
        (Sum.inl (Equiv.sumComm A.neg B.pos (φ.toEquiv (Sum.inr b))))
    cases φ.toEquiv (Sum.inr b) <;> rfl
  · exact PEmpty.elim e

/-- Stripping the empty summand and swapping components of `(createHom φ).toEquiv` recovers
`φ.toEquiv : A⁺ ⊕ B⁻ ≃ A⁻ ⊕ B⁺`. -/
theorem createHom_abs_equiv {A B : SignedSet.{u}} (φ : A ⟶ B) :
    (Equiv.sumComm A.pos B.neg).trans
        ((Equiv.emptySum PEmpty.{u + 1} (B.neg ⊕ A.pos)).symm.trans
          ((createHom φ).toEquiv.trans
            ((Equiv.emptySum PEmpty.{u + 1} (B.pos ⊕ A.neg)).trans (Equiv.sumComm B.pos A.neg)))) =
      φ.toEquiv := by
  ext x; rcases x with a | b <;> simp

/-- Stripping the empty summand of `(destroyHom φ).toEquiv` recovers `φ.toEquiv`. -/
theorem destroyHom_abs_equiv {A B : SignedSet.{u}} (φ : A ⟶ B) :
    (Equiv.sumEmpty (A.pos ⊕ B.neg) PEmpty.{u + 1}).symm.trans
        ((destroyHom φ).toEquiv.trans (Equiv.sumEmpty (A.neg ⊕ B.pos) PEmpty.{u + 1})) =
      φ.toEquiv := by
  ext x; rcases x with a | b <;> simp

/-- Underlying matching identity `|create(φ)| = |destroy(φ)| = |φ| : A⁺ ⊕ B⁻ ≃ A⁻ ⊕ B⁺`. -/
theorem createHom_destroyHom_abs {A B : SignedSet.{u}} (φ : A ⟶ B) :
    let createAbs := (Equiv.sumComm A.pos B.neg).trans
      ((Equiv.emptySum PEmpty.{u + 1} (B.neg ⊕ A.pos)).symm.trans
        ((createHom φ).toEquiv.trans
          ((Equiv.emptySum PEmpty.{u + 1} (B.pos ⊕ A.neg)).trans (Equiv.sumComm B.pos A.neg))))
    let destroyAbs := (Equiv.sumEmpty (A.pos ⊕ B.neg) PEmpty.{u + 1}).symm.trans
      ((destroyHom φ).toEquiv.trans (Equiv.sumEmpty (A.neg ⊕ B.pos) PEmpty.{u + 1}))
    createAbs = destroyAbs ∧ destroyAbs = φ.toEquiv :=
  ⟨(createHom_abs_equiv φ).trans (destroyHom_abs_equiv φ).symm, destroyHom_abs_equiv φ⟩

/-- Unsigned cobordism `ofUnsigned (.of (A.pos ⊕ B.neg)) ⟶ ofUnsigned (.of (A.neg ⊕ B.pos))`
representing the underlying matching `|φ|` inside `ZSet`. -/
noncomputable def absHom {A B : SignedSet.{u}} (φ : A ⟶ B) :
    ofUnsigned (.of (A.pos ⊕ B.neg)) ⟶ ofUnsigned (.of (A.neg ⊕ B.pos)) :=
  (ofUnsignedEquiv (.of (A.pos ⊕ B.neg)) (.of (A.neg ⊕ B.pos))).symm φ.toEquiv

/-- Definitional expansion of `SignedSet.Cobordism.absHom`. -/
theorem absHom_def {A B : SignedSet.{u}} (φ : A ⟶ B) :
    absHom φ = (ofUnsignedEquiv (.of (A.pos ⊕ B.neg)) (.of (A.neg ⊕ B.pos))).symm φ.toEquiv := by
  rfl

@[simp] theorem ofUnsignedEquiv_absHom {A B : SignedSet.{u}} (φ : A ⟶ B) :
    ofUnsignedEquiv (.of (A.pos ⊕ B.neg)) (.of (A.neg ⊕ B.pos)) (absHom φ) = φ.toEquiv :=
  Equiv.apply_symm_apply _ _

/-- `createHom (-φ)` agrees with `createHom φ` along `addCommIso B (-A) : B - A ≅ (-A) - (-B)`. -/
theorem createHom_neg {A B : SignedSet.{u}} (φ : A ⟶ B) :
    createHom (Cobordism.neg φ) = createHom φ ≫ (addCommIso B (-A)).hom := by
  rw [addCommIso_hom, comp_ofEquiv]
  ext x; rcases x with e | (a | b)
  · exact PEmpty.elim e
  · dsimp; cases φ.toEquiv (Sum.inl a) <;> rfl
  · dsimp; cases φ.toEquiv (Sum.inr b) <;> rfl

/-- `createHom (absHom φ)` agrees with `createHom φ` along
`subHomAbsIso A B : B - A ≅ ofUnsigned (.of (A.neg ⊕ B.pos)) - ofUnsigned (.of (A.pos ⊕ B.neg))`. -/
theorem createHom_absHom {A B : SignedSet.{u}} (φ : A ⟶ B) :
    createHom (absHom φ) = createHom φ ≫ (subHomAbsIso A B).hom := by
  rw [subHomAbsIso_hom, absHom_def]
  refine Eq.trans ?_ (comp_ofEquiv (createHom φ) _ _).symm
  apply hom_ext; ext x
  rcases (x : PEmpty.{u + 1} ⊕ (PEmpty.{u + 1} ⊕ (A.pos ⊕ B.neg))) with e | (e | (a | b))
  · exact PEmpty.elim e
  · exact PEmpty.elim e
  · change Sum.inr (Sum.inl (φ.toEquiv (Sum.inl a))) =
      ((Equiv.refl PEmpty.{u + 1}).sumCongr
        ((Equiv.sumComm B.pos A.neg).trans (Equiv.sumEmpty (A.neg ⊕ B.pos) PEmpty.{u + 1}).symm))
        (Sum.inr (Equiv.sumComm A.neg B.pos (φ.toEquiv (Sum.inl a))))
    cases φ.toEquiv (Sum.inl a) <;> rfl
  · change Sum.inr (Sum.inl (φ.toEquiv (Sum.inr b))) =
      ((Equiv.refl PEmpty.{u + 1}).sumCongr
        ((Equiv.sumComm B.pos A.neg).trans (Equiv.sumEmpty (A.neg ⊕ B.pos) PEmpty.{u + 1}).symm))
        (Sum.inr (Equiv.sumComm A.neg B.pos (φ.toEquiv (Sum.inr b))))
    cases φ.toEquiv (Sum.inr b) <;> rfl

/-! ### Part 4: Section 5 — Signed Subtraction -/

/-- Signed subtraction: given cobordisms `f : A + C ⟶ B + D` and `g : D ⟶ C` between arbitrary
signed sets, produce a cobordism `A ⟶ B` via creation on `C`, `f - g`, and destruction on `D`. -/
noncomputable def signedSub {A B C D : SignedSet.{u}} (f : A + C ⟶ B + D) (g : D ⟶ C) : A ⟶ B :=
  (addZeroIso A).inv ≫ Cobordism.add (𝟙 A) (createObj C) ≫ (addAssocIso A C (-C)).inv ≫
    Cobordism.sub f g ≫
    (addAssocIso B D (-D)).hom ≫ Cobordism.add (𝟙 B) (destroyObj D) ≫ (addZeroIso B).hom

/-- Definitional expansion of `SignedSet.Cobordism.signedSub`. -/
theorem signedSub_def {A B C D : SignedSet.{u}} (f : A + C ⟶ B + D) (g : D ⟶ C) :
    signedSub f g =
      (addZeroIso A).inv ≫ Cobordism.add (𝟙 A) (createObj C) ≫ (addAssocIso A C (-C)).inv ≫
        Cobordism.sub f g ≫
        (addAssocIso B D (-D)).hom ≫ Cobordism.add (𝟙 B) (destroyObj D) ≫ (addZeroIso B).hom := by
  rfl

/-- `add (𝟙 B) (destroyObj D)` agrees with `sub (𝟙 B) (createObj D)` along
`addSubSelfIso B D : B + (D - D) ≅ B - (D - D)`. -/
theorem add_id_destroyObj_eq_sub_id_createObj (B D : SignedSet.{u}) :
    Cobordism.add (𝟙 B) (destroyObj D) =
      (addSubSelfIso B D).hom ≫ Cobordism.sub (𝟙 B) (createObj D) := by
  rw [addSubSelfIso_hom, ofEquiv_comp]; ext x; rcases x with (b | (d | d)) | (b | e) <;> rfl

/-- Equivalent presentation of `signedSub` using `sub (𝟙 B) (createObj D)` (`id(B) - create(D)`). -/
theorem signedSub_eq_sub_createObj {A B C D : SignedSet.{u}}
    (f : A + C ⟶ B + D) (g : D ⟶ C) :
    signedSub f g =
      (addZeroIso A).inv ≫ Cobordism.add (𝟙 A) (createObj C) ≫ (addAssocIso A C (-C)).inv ≫
        Cobordism.sub f g ≫ (addAssocIso B D (-D)).hom ≫ (addSubSelfIso B D).hom ≫
        Cobordism.sub (𝟙 B) (createObj D) ≫ (addZeroIso B).hom := by
  rw [signedSub_def, add_id_destroyObj_eq_sub_id_createObj, Category.assoc]

private noncomputable def signedSubLeft (A C : SignedSet.{u}) : A ⟶ (A + C) - C :=
  (addZeroIso A).inv ≫ Cobordism.add (𝟙 A) (createObj C) ≫ (addAssocIso A C (-C)).inv

private noncomputable def signedSubRight (B D : SignedSet.{u}) : (B + D) - D ⟶ B :=
  (addAssocIso B D (-D)).hom ≫ Cobordism.add (𝟙 B) (destroyObj D) ≫ (addZeroIso B).hom

private lemma signedSub_eq_three {A B C D : SignedSet.{u}} (f : A + C ⟶ B + D) (g : D ⟶ C) :
    signedSub f g = (signedSubLeft A C ≫ Cobordism.sub f g) ≫ signedSubRight B D := by
  simp only [signedSub_def, signedSubLeft, signedSubRight, Category.assoc]

private lemma unsigned_signedSubLeft_comp_sub (X Y Z : FintypeCat.{u})
    (f : ofUnsigned X + ofUnsigned Z ⟶ ofUnsigned Y + ofUnsigned Z) :
    (∀ x : X, (signedSubLeft (ofUnsigned X) (ofUnsigned Z) ≫
        Cobordism.sub f (𝟙 (ofUnsigned Z))).toEquiv (Sum.inl x) =
      Sum.inr (Sum.inl (unsignedEquiv (isUnsigned_add (isUnsigned_ofUnsigned X)
        (isUnsigned_ofUnsigned Z)) (isUnsigned_add (isUnsigned_ofUnsigned Y)
        (isUnsigned_ofUnsigned Z)) f (Sum.inl x)))) ∧
    (∀ z : Z, (signedSubLeft (ofUnsigned X) (ofUnsigned Z) ≫
        Cobordism.sub f (𝟙 (ofUnsigned Z))).toEquiv (Sum.inr (Sum.inr z)) =
      Sum.inr (Sum.inl (unsignedEquiv (isUnsigned_add (isUnsigned_ofUnsigned X)
        (isUnsigned_ofUnsigned Z)) (isUnsigned_add (isUnsigned_ofUnsigned Y)
        (isUnsigned_ofUnsigned Z)) f (Sum.inr z)))) := by
  let hXZ := isUnsigned_add (isUnsigned_ofUnsigned X) (isUnsigned_ofUnsigned Z)
  let hYZ := isUnsigned_add (isUnsigned_ofUnsigned Y) (isUnsigned_ofUnsigned Z)
  let e := unsignedEquiv hXZ hYZ f
  let L := signedSubLeft (ofUnsigned X) (ofUnsigned Z)
  let S := Cobordism.sub f (𝟙 (ofUnsigned Z))
  let inlXZ :
      (ofUnsigned X + ofUnsigned Z).pos → ((ofUnsigned X + ofUnsigned Z) - ofUnsigned Z).pos :=
    Sum.inl
  let inlX : X → (ofUnsigned X + ofUnsigned Z).pos := Sum.inl
  let inrZ : Z → (ofUnsigned X + ofUnsigned Z).pos := Sum.inr
  let injNegX : Z → ((ofUnsigned X + ofUnsigned Z) - ofUnsigned Z).neg := Sum.inr
  have hL_x : ∀ x : X, L.toEquiv (Sum.inl x) = Sum.inr (inlXZ (inlX x)) := fun _ ↦ by
    dsimp only [L, signedSubLeft]; rw [addZeroIso_inv, addAssocIso_inv, ofEquiv_comp, comp_ofEquiv]
    rfl
  have hL_z : ∀ z : Z, L.toEquiv (Sum.inr (Sum.inr z)) = Sum.inr (inlXZ (inrZ z)) := fun _ ↦ by
    dsimp only [L, signedSubLeft]; rw [addZeroIso_inv, addAssocIso_inv, ofEquiv_comp, comp_ofEquiv]
    rfl
  have hS_pos : ∀ u : (ofUnsigned X + ofUnsigned Z).pos,
      S.toEquiv (Sum.inl (inlXZ u)) = Sum.inr (Sum.inl (e u)) := fun u ↦ by
    have : IsEmpty (ofUnsigned X + ofUnsigned Z).neg := (isUnsigned_iff _).mp hXZ
    cases hfu : f.toEquiv (Sum.inl u) with
    | inl e0 => exact isEmptyElim e0
    | inr v =>
      have hev : e u = v := by dsimp only [e]; rw [unsignedEquiv_apply, hfu]; rfl
      dsimp only [S]; rw [sub_toEquiv, add_toEquiv]
      change Equiv.sumSumSumComm _ _ _ _ (Sum.inl (f.toEquiv (Sum.inl u))) = Sum.inr (Sum.inl (e u))
      rw [hfu, hev]; rfl
  have hS_neg : ∀ z : Z, S.toEquiv (Sum.inr (Sum.inr z)) = Sum.inl (injNegX z) := fun _ ↦ rfl
  constructor
  · intro x; rw [comp_toEquiv']
    have h0 : combinedMatch L S (Sum.inl (Sum.inl x)) = Sum.inr (Sum.inl (inlXZ (inlX x))) := by
      change wireRight _ _ _ (Sum.inl (L.toEquiv (Sum.inl x))) = _; rw [hL_x x]; rfl
    refine (cancel_apply_eq_iff (combinedMatch L S) (Sum.inl x)).mpr ⟨1, ?_, ?_⟩
    · rw [Function.iterate_one, h0, stepSum_inr]
      change wireRight _ _ _ (Sum.inr (S.toEquiv (Sum.inl (inlXZ (inlX x))))) = _
      rw [hS_pos (inlX x)]; rfl
    · intro k hk; cases k with
      | zero => rw [Function.iterate_zero_apply, h0]; rfl
      | succ _ => omega
  · intro z; rw [comp_toEquiv']
    have h0 : combinedMatch L S (Sum.inl (Sum.inr (Sum.inr z))) =
        Sum.inr (Sum.inr (injNegX z)) := by
      change wireRight _ _ _ (Sum.inr (S.toEquiv (Sum.inr (Sum.inr z)))) = _; rw [hS_neg z]; rfl
    have h1 : stepSum (combinedMatch L S) (Sum.inr (Sum.inr (injNegX z))) =
        Sum.inr (Sum.inl (inlXZ (inrZ z))) := by
      rw [stepSum_inr]
      change wireRight _ _ _ (Sum.inl (L.toEquiv (Sum.inr (Sum.inr z)))) = _; rw [hL_z z]; rfl
    refine (cancel_apply_eq_iff (combinedMatch L S) (Sum.inr (Sum.inr z))).mpr ⟨2, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_one, h0, h1, stepSum_inr]
      change wireRight _ _ _ (Sum.inr (S.toEquiv (Sum.inl (inlXZ (inrZ z))))) = _
      rw [hS_pos (inrZ z)]; rfl
    · intro k hk; cases k with
      | zero => rw [Function.iterate_zero_apply, h0]; rfl
      | succ k => cases k with
        | zero => rw [Function.iterate_one, h0, h1]; rfl
        | succ _ => omega

/-- Unsigned specialization of `signedSub`: for finite types `X, Y, Z` and any cobordism
`f : ofUnsigned X + ofUnsigned Z ⟶ ofUnsigned Y + ofUnsigned Z`, subtracting `𝟙 (ofUnsigned Z)` via
`signedSub` extracts the simple subtraction `cancel (unsignedEquiv _ _ f) : X ≃ Y`. -/
theorem ofUnsignedEquiv_signedSub_id (X Y Z : FintypeCat.{u})
    (f : ofUnsigned X + ofUnsigned Z ⟶ ofUnsigned Y + ofUnsigned Z) :
    ofUnsignedEquiv X Y (signedSub f (𝟙 (ofUnsigned Z))) =
      cancel (unsignedEquiv (isUnsigned_add (isUnsigned_ofUnsigned X) (isUnsigned_ofUnsigned Z))
        (isUnsigned_add (isUnsigned_ofUnsigned Y) (isUnsigned_ofUnsigned Z)) f) := by
  let hXZ := isUnsigned_add (isUnsigned_ofUnsigned X) (isUnsigned_ofUnsigned Z)
  let hYZ := isUnsigned_add (isUnsigned_ofUnsigned Y) (isUnsigned_ofUnsigned Z)
  let e : X ⊕ Z ≃ Y ⊕ Z := unsignedEquiv hXZ hYZ f
  let K := signedSubLeft (ofUnsigned X) (ofUnsigned Z) ≫ Cobordism.sub f (𝟙 (ofUnsigned Z))
  let R := signedSubRight (ofUnsigned Y) (ofUnsigned Z)
  obtain ⟨hKx, hKz⟩ := unsigned_signedSubLeft_comp_sub X Y Z f
  have hR_y : ∀ y : Y, R.toEquiv (Sum.inl (Sum.inl (Sum.inl y))) = Sum.inr y := fun _ ↦ by
    dsimp only [R, signedSubRight]; rw [addAssocIso_hom, addZeroIso_hom, ofEquiv_comp, comp_ofEquiv]
    rfl
  have hR_z : ∀ z : Z, R.toEquiv (Sum.inl (Sum.inl (Sum.inr z))) = Sum.inl (Sum.inr z) := fun _ ↦ by
    dsimp only [R, signedSubRight]; rw [addAssocIso_hom, addZeroIso_hom, ofEquiv_comp, comp_ofEquiv]
    rfl
  let M := combinedMatch K R
  let injPos : Y ⊕ Z → ((ofUnsigned Y + ofUnsigned Z) - ofUnsigned Z).pos := Sum.inl
  let injNeg : Z → ((ofUnsigned Y + ofUnsigned Z) - ofUnsigned Z).neg := Sum.inr
  have hStep_y : ∀ y : Y,
      stepSum M (Sum.inr (Sum.inl (injPos (Sum.inl y)))) = Sum.inl (Sum.inr y) := fun y ↦ by
    rw [stepSum_inr]
    change wireRight _ _ _ (Sum.inr (R.toEquiv (Sum.inl (Sum.inl (Sum.inl y))))) = _
    rw [hR_y y]; rfl
  have hStep_z1 : ∀ z : Z, stepSum M (Sum.inr (Sum.inl (injPos (Sum.inr z)))) =
      Sum.inr (Sum.inr (injNeg z)) := fun z ↦ by
    rw [stepSum_inr]
    change wireRight _ _ _ (Sum.inr (R.toEquiv (Sum.inl (Sum.inl (Sum.inr z))))) = _
    rw [hR_z z]; rfl
  have hStep_z2 : ∀ z : Z, stepSum M (Sum.inr (Sum.inr (injNeg z))) =
      Sum.inr (Sum.inl (injPos (e (Sum.inr z)))) := fun z ↦ by
    rw [stepSum_inr]
    change wireRight _ _ _ (Sum.inl (K.toEquiv (Sum.inr (Sum.inr z)))) = _
    rw [hKz z]; rfl
  ext x; obtain ⟨n, hn, hr⟩ := (cancel_apply_eq_iff e x).mp rfl
  have hiter : ∀ k ≤ n, (stepSum M)^[2 * k] (M (Sum.inl (Sum.inl x))) =
      Sum.inr (Sum.inl (injPos ((stepSum e)^[k] (e (Sum.inl x))))) := by
    intro k hk; induction k with
    | zero =>
      rw [Nat.mul_zero, Function.iterate_zero_apply, Function.iterate_zero_apply]
      change wireRight _ _ _ (Sum.inl (K.toEquiv (Sum.inl x))) = _
      rw [hKx x]; rfl
    | succ k ih =>
      obtain ⟨z, hz⟩ := Sum.isRight_iff.mp (hr k (Nat.lt_of_succ_le hk))
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih (Nat.le_of_succ_le hk), hz, hStep_z1 z, hStep_z2 z,
        Function.iterate_succ_apply', hz, stepSum_inr]
  have hcancel : cancel M (Sum.inl x) = Sum.inr (cancel e x) := by
    refine (cancel_apply_eq_iff M (Sum.inl x)).mpr ⟨2 * n + 1, ?_, fun j hj ↦ ?_⟩
    · rw [Function.iterate_succ_apply', hiter n le_rfl, hn, hStep_y (cancel e x)]; rfl
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
        · have hkn : k < n := by omega
          rw [hiter k (Nat.le_of_lt hkn)]; rfl
        · have hkn : k < n := by omega
          obtain ⟨z, hz⟩ := Sum.isRight_iff.mp (hr k hkn)
          rw [Function.iterate_succ_apply', hiter k (Nat.le_of_lt hkn), hz, hStep_z1 z]; rfl
      · rw [hiter n le_rfl, hn]; rfl
  rw [signedSub_eq_three, ofUnsignedEquiv_apply, comp_toEquiv', hcancel]; rfl

/-- Unsigned specialization of `signedSub` for a matching `e : X ⊕ Z ≃ Y ⊕ Z`: transporting `e` to
`ofUnsigned X + ofUnsigned Z ⟶ ofUnsigned Y + ofUnsigned Z` and subtracting `𝟙 (ofUnsigned Z)`
recovers `cancel e : X ≃ Y`. -/
theorem ofUnsignedEquiv_signedSub_of_equiv (X Y Z : FintypeCat.{u}) (e : X ⊕ Z ≃ Y ⊕ Z) :
    ofUnsignedEquiv X Y (signedSub ((unsignedEquiv
      (isUnsigned_add (isUnsigned_ofUnsigned X) (isUnsigned_ofUnsigned Z))
      (isUnsigned_add (isUnsigned_ofUnsigned Y) (isUnsigned_ofUnsigned Z))).symm e)
      (𝟙 (ofUnsigned Z))) = cancel e := by
  rw [ofUnsignedEquiv_signedSub_id]; congr 1

/-- Unsigned specialization of `signedSub` when `e : X ⊕ Z ≃ Y ⊕ Z` is transported along
`ofUnsignedAddIso`. -/
theorem ofUnsignedEquiv_signedSub_ofUnsignedAddIso (X Y Z : FintypeCat.{u}) (e : X ⊕ Z ≃ Y ⊕ Z) :
    ofUnsignedEquiv X Y (signedSub ((ofUnsignedAddIso X Z).inv ≫
      (ofUnsignedEquiv (.of (X ⊕ Z)) (.of (Y ⊕ Z))).symm e ≫ (ofUnsignedAddIso Y Z).hom)
      (𝟙 (ofUnsigned Z))) = cancel e := by
  rw [ofUnsignedEquiv_signedSub_id]; congr 1
  have hhom : (ofUnsignedAddIso X Z).inv ≫
      (ofUnsignedEquiv (.of (X ⊕ Z)) (.of (Y ⊕ Z))).symm e ≫ (ofUnsignedAddIso Y Z).hom =
      (unsignedEquiv (isUnsigned_add (isUnsigned_ofUnsigned X) (isUnsigned_ofUnsigned Z))
        (isUnsigned_add (isUnsigned_ofUnsigned Y) (isUnsigned_ofUnsigned Z))).symm e := by
    have hR : (ofUnsignedEquiv (.of (X ⊕ Z)) (.of (Y ⊕ Z))).symm e ≫ (ofUnsignedAddIso Y Z).hom =
        ⟨((Equiv.refl (X ⊕ Z)).sumCongr (Equiv.sumEmpty PEmpty.{u + 1} PEmpty.{u + 1})).trans
          (((ofUnsignedEquiv (.of (X ⊕ Z)) (.of (Y ⊕ Z))).symm e).toEquiv.trans
            ((Equiv.refl PEmpty.{u + 1}).sumCongr (Equiv.refl (Y ⊕ Z))))⟩ := by
      rw [ofUnsignedAddIso_hom]; exact comp_ofEquiv _ _ _
    rw [hR, ofUnsignedAddIso_inv]
    refine (ofEquiv_comp _ _ _).trans ?_
    ext w
    rcases (w : (X ⊕ Z) ⊕ (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})) with u | (e0 | e0) <;> rfl
  rw [hhom]; exact Equiv.apply_symm_apply _ _

end SignedSet.Cobordism

end Papers.arxiv_1907_09015

module

public import Mathlib.Data.Finset.NatAntidiagonal
public import Papers.arxiv_1907_09015.Cobordism

import Mathlib.Tactic.Ring

/-!
# Products of Signed Sets and Garsia–Milne Reciprocal Series Cancellation

Formalization of Appendix A (*Sidestepping division*) of Peter G. Doyle, *"A category for bijective
combinatorics"*, `arXiv:1907.09015v1` (manuscript dated Version 16, 20 June 2019; CC0 1.0 public
domain dedication), from `zzz.tex` (lines 796–870). All declarations live in
`namespace Papers.arxiv_1907_09015`.

While subtraction of finite and signed sets is canonical via orbit escape (`cancel`), direct
division ($f : A \times C \Rrightarrow B \times C \implies A \Rrightarrow B$) is not straightforward
bijectively. Following Garsia and Milne, when $F, G, H$ are combinatorial generating series (graded
signed sets) equipped with degreewise cobordisms
$\alpha_n : (F \cdot H)_n \Rrightarrow (G \cdot H)_n$ and a reciprocal series $K$ with
$\beta_n : (H \cdot K)_n \Rrightarrow 1_n$, multiplying by $K$ produces an explicit chain of
degreewise cobordisms
$$F_n \Rrightarrow (F \cdot 1)_n \Rrightarrow (F \cdot (H \cdot K))_n \Rrightarrow
  ((F \cdot H) \cdot K)_n \Rrightarrow ((G \cdot H) \cdot K)_n \Rrightarrow
  (G \cdot (H \cdot K))_n \Rrightarrow (G \cdot 1)_n \Rrightarrow G_n$$
from which subtraction extracts matchings $F_n^+ \simeq G_n^+$ whenever $F_n$ and $G_n$ are
unsigned.

## Main declarations

- **Products, unit, and Euler-characteristic consequences (`SignedSet`)**:
  `SignedSet.instMul`, `SignedSet.mul_pos`, `SignedSet.mul_neg`, `SignedSet.mul_neg_right`,
  `SignedSet.IsUnsigned.mul`, `SignedSet.instOne`, `SignedSet.one_def`, `SignedSet.one_pos`,
  `SignedSet.one_neg`, `SignedSet.isUnsigned_one`, `SignedSet.eulerChar_one`,
  `SignedSet.eulerChar_mul`, `SignedSet.nonempty_cobordism_iff_eulerChar_eq`,
  `SignedSet.nonempty_cobordism_zero_iff_eulerChar_eq_zero`,
  `SignedSet.eulerChar_eq_zero_or_of_mul_cobordism_zero`,
  `SignedSet.nonempty_cobordism_zero_or_of_mul`,
  `SignedSet.nonempty_cobordism_of_mul_right`.
- **Cobordism reversal, whiskering, product, and structural isomorphisms**:
  `SignedSet.Cobordism.reverse`, `SignedSet.Cobordism.unsignedEquiv_reverse`,
  `SignedSet.Cobordism.whiskerRightMul`, `SignedSet.Cobordism.whiskerLeftMul`,
  `SignedSet.Cobordism.mulHom`, `SignedSet.mulOneIso`, `SignedSet.oneMulIso`,
  `SignedSet.mulAssocIso`, `SignedSet.sigma`, `SignedSet.Cobordism.sigmaHom`.
- **Graded signed sets and Garsia–Milne reciprocal series cancellation (`SignedSet.Graded`)**:
  `SignedSet.Graded`, `SignedSet.Graded.one`, `SignedSet.Graded.mul`,
  `SignedSet.Graded.mulOneDegIso`, `SignedSet.Graded.mulAssocDegIso`,
  `SignedSet.Graded.whiskerRightGraded`, `SignedSet.Graded.whiskerLeftGraded`,
  `SignedSet.Graded.mulReciprocalIntro`, `SignedSet.Graded.mulReciprocalElim`,
  `SignedSet.Graded.reciprocalCancelCobordism`, `SignedSet.Graded.reciprocalCancelEquiv`,
  `SignedSet.Graded.reciprocalCancelEquiv_eq_cancel`.
- **Concrete reciprocal benchmark ($H = (1 - x)^{-1}$, $K = 1 - x$)**:
  `SignedSet.Graded.geomSeries`, `SignedSet.Graded.oneMinusX`,
  `SignedSet.Graded.geomMulOneMinusX`, `SignedSet.Graded.finSeries`,
  `SignedSet.Graded.antidiagSeries`, `SignedSet.Graded.finMulGeomCobordism`,
  `SignedSet.Graded.finAntidiagCancelEquiv`.

## Source correspondence

Anchored to `arXiv:1907.09015v1` (`zzz.tex`, Appendix A, lines 796–870):

- Product of signed sets and cobordisms, and the division problem
  $f : A \times C \Rrightarrow B \times C$ / $f : A \times C \Rrightarrow 0$ (`zzz.tex:812–839`):
  `SignedSet.instMul`, `SignedSet.instOne`, `SignedSet.eulerChar_mul`,
  `SignedSet.eulerChar_eq_zero_or_of_mul_cobordism_zero`,
  `SignedSet.nonempty_cobordism_zero_or_of_mul`,
  `SignedSet.nonempty_cobordism_of_mul_right`,
  `SignedSet.Cobordism.whiskerRightMul`, `SignedSet.Cobordism.whiskerLeftMul`, and
  `SignedSet.Cobordism.mulHom`.
- Generating functions (graded signed sets), Cauchy multiplication, and reciprocal cancellation
  chain $F = F \cdot H \cdot K = G \cdot H \cdot K = G$ (`zzz.tex:850–868`):
  `SignedSet.Graded`, `SignedSet.Graded.one`, `SignedSet.Graded.mul`,
  `SignedSet.Graded.mulOneDegIso`, `SignedSet.Graded.mulAssocDegIso`,
  `SignedSet.Graded.mulReciprocalIntro`, `SignedSet.Graded.mulReciprocalElim`,
  `SignedSet.Graded.reciprocalCancelCobordism`, `SignedSet.Graded.reciprocalCancelEquiv`, and
  `SignedSet.Graded.reciprocalCancelEquiv_eq_cancel`.
-/

public section

universe u v

namespace Papers.arxiv_1907_09015

open CategoryTheory

namespace SignedSet

/-! ### Product and unit of signed sets -/

/-- Product of two signed sets: `A * B = ⟨A⁺ × B⁺ + A⁻ × B⁻, A⁺ × B⁻ + A⁻ × B⁺⟩`. -/
instance instMul : Mul SignedSet.{u} where
  mul A B :=
    ⟨.of ((A.pos × B.pos) ⊕ (A.neg × B.neg)),
     .of ((A.pos × B.neg) ⊕ (A.neg × B.pos))⟩

@[simp]
theorem mul_pos (A B : SignedSet.{u}) :
    (A * B).pos = .of ((A.pos × B.pos) ⊕ (A.neg × B.neg)) := rfl

@[simp]
theorem mul_neg (A B : SignedSet.{u}) :
    (A * B).neg = .of ((A.pos × B.neg) ⊕ (A.neg × B.pos)) := rfl

/-- Negating the right factor negates the product of signed sets definitionally. -/
@[simp]
theorem mul_neg_right (A B : SignedSet.{u}) : A * (-B) = -(A * B) := rfl

/-- The product of two unsigned signed sets is unsigned. -/
theorem IsUnsigned.mul {A B : SignedSet.{u}} (hA : A.IsUnsigned) (hB : B.IsUnsigned) :
    (A * B).IsUnsigned := by
  have : IsEmpty A.neg := (isUnsigned_iff A).mp hA
  have : IsEmpty B.neg := (isUnsigned_iff B).mp hB
  rw [isUnsigned_iff, mul_neg]
  exact inferInstanceAs (IsEmpty ((A.pos × B.neg) ⊕ (A.neg × B.pos)))

/-- Multiplicative unit signed set `1 = ⟨{*}, ∅⟩`. -/
instance instOne : One SignedSet.{u} := ⟨ofUnsigned (.of PUnit.{u + 1})⟩

/-- Definitional expansion of `(1 : SignedSet)`. -/
theorem one_def : (1 : SignedSet.{u}) = ofUnsigned (.of PUnit.{u + 1}) := rfl

@[simp]
theorem one_pos : (1 : SignedSet.{u}).pos = .of PUnit.{u + 1} := rfl

@[simp]
theorem one_neg : (1 : SignedSet.{u}).neg = .of PEmpty.{u + 1} := rfl

/-- The unit signed set `1` is unsigned. -/
theorem isUnsigned_one : (1 : SignedSet.{u}).IsUnsigned := by
  rw [one_def]; exact isUnsigned_ofUnsigned (.of PUnit.{u + 1})

/-- The Euler characteristic of `1` is `1`. -/
@[simp]
theorem eulerChar_one : (1 : SignedSet.{u}).eulerChar = 1 := by
  rw [one_def, eulerChar_ofUnsigned]
  change (Nat.card PUnit.{u + 1} : ℤ) = 1
  simp

/-- Euler characteristic is multiplicative under products of signed sets. -/
@[simp]
theorem eulerChar_mul (A B : SignedSet.{u}) :
    (A * B).eulerChar = A.eulerChar * B.eulerChar := by
  simp only [eulerChar_def, mul_pos, mul_neg, Nat.card_sum, Nat.card_prod]
  push_cast
  ring

/-! ### Euler-characteristic characterization of cobordism existence and division -/

/-- Two signed sets admit a cobordism between them iff they have the same Euler characteristic. -/
theorem nonempty_cobordism_iff_eulerChar_eq (A B : SignedSet.{u}) :
    Nonempty (A ⟶ B) ↔ A.eulerChar = B.eulerChar := by
  refine ⟨fun ⟨f⟩ ↦ eulerChar_eq_of_cobordism f, fun h ↦ ?_⟩
  rw [eulerChar_def, eulerChar_def] at h
  have hcard : Nat.card (A.pos ⊕ B.neg) = Nat.card (A.neg ⊕ B.pos) := by
    rw [Nat.card_sum, Nat.card_sum]; omega
  have : Fintype (A.pos ⊕ B.neg) := Fintype.ofFinite (A.pos ⊕ B.neg)
  have : Fintype (A.neg ⊕ B.pos) := Fintype.ofFinite (A.neg ⊕ B.pos)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact ⟨⟨Fintype.equivOfCardEq hcard⟩⟩

/-- A signed set admits a cobordism to `0` iff its Euler characteristic is `0`. -/
theorem nonempty_cobordism_zero_iff_eulerChar_eq_zero (A : SignedSet.{u}) :
    Nonempty (A ⟶ 0) ↔ A.eulerChar = 0 := by
  rw [nonempty_cobordism_iff_eulerChar_eq, eulerChar_zero]

/-- If `A * C` admits a cobordism to `0`, then `A.eulerChar = 0` or `C.eulerChar = 0`. -/
theorem eulerChar_eq_zero_or_of_mul_cobordism_zero {A C : SignedSet.{u}} (f : A * C ⟶ 0) :
    A.eulerChar = 0 ∨ C.eulerChar = 0 := by
  have h := eulerChar_eq_of_cobordism f
  rw [eulerChar_mul, eulerChar_zero] at h
  exact mul_eq_zero.mp h

/-- Existential division-by-zero dichotomy: if `Nonempty (A * C ⟶ 0)`, then either
`Nonempty (A ⟶ 0)` or `Nonempty (C ⟶ 0)`. -/
theorem nonempty_cobordism_zero_or_of_mul {A C : SignedSet.{u}} (h : Nonempty (A * C ⟶ 0)) :
    Nonempty (A ⟶ 0) ∨ Nonempty (C ⟶ 0) := by
  rcases h with ⟨f⟩
  rw [nonempty_cobordism_zero_iff_eulerChar_eq_zero,
    nonempty_cobordism_zero_iff_eulerChar_eq_zero]
  exact eulerChar_eq_zero_or_of_mul_cobordism_zero f

/-- Existential cancellation of a factor with nonzero Euler characteristic: from a cobordism
`A * C ⟶ B * C` with `C.eulerChar ≠ 0`, there exists a cobordism `A ⟶ B`. -/
theorem nonempty_cobordism_of_mul_right {A B C : SignedSet.{u}}
    (hC : C.eulerChar ≠ 0) (f : A * C ⟶ B * C) : Nonempty (A ⟶ B) := by
  rw [nonempty_cobordism_iff_eulerChar_eq]
  have h := eulerChar_eq_of_cobordism f
  rw [eulerChar_mul, eulerChar_mul] at h
  exact mul_right_cancel₀ hC h

/-! ### Cobordism reversal, whiskering, and monoidal product -/

namespace Cobordism

/-- Reverse the direction of a cobordism `f : A ⟶ B` to `B ⟶ A` by inverting its underlying
matching `A⁺ + B⁻ ≃ A⁻ + B⁺` and swapping summands. -/
def reverse {A B : SignedSet.{u}} (f : A ⟶ B) : B ⟶ A :=
  ⟨(Equiv.sumComm B.pos A.neg).trans (f.toEquiv.symm.trans (Equiv.sumComm A.pos B.neg))⟩

/-- Definitional expansion of `SignedSet.Cobordism.reverse`. -/
theorem reverse_def {A B : SignedSet.{u}} (f : A ⟶ B) :
    reverse f =
      ⟨(Equiv.sumComm B.pos A.neg).trans (f.toEquiv.symm.trans (Equiv.sumComm A.pos B.neg))⟩ :=
  by rfl

@[simp]
theorem reverse_toEquiv {A B : SignedSet.{u}} (f : A ⟶ B) :
    (reverse f).toEquiv =
      (Equiv.sumComm B.pos A.neg).trans (f.toEquiv.symm.trans (Equiv.sumComm A.pos B.neg)) :=
  by rfl

@[simp]
theorem reverse_reverse {A B : SignedSet.{u}} (f : A ⟶ B) : reverse (reverse f) = f := by
  ext x; cases x <;> simp

@[simp]
theorem reverse_id (A : SignedSet.{u}) : reverse (𝟙 A) = 𝟙 A := by
  ext x; cases x <;> rfl

/-- On unsigned signed sets, `reverse` corresponds to inverting the underlying bijection. -/
theorem unsignedEquiv_reverse {A B : SignedSet.{u}} (hA : A.IsUnsigned) (hB : B.IsUnsigned)
    (f : A ⟶ B) :
    unsignedEquiv hB hA (reverse f) = (unsignedEquiv hA hB f).symm := by
  have : IsEmpty A.neg := (isUnsigned_iff A).mp hA
  have : IsEmpty B.neg := (isUnsigned_iff B).mp hB
  ext b
  rcases hfb : f.toEquiv.symm (Sum.inr b) with a | b'
  · have hfa : f.toEquiv (Sum.inl a) = Sum.inr b := by rw [← hfb, Equiv.apply_symm_apply]
    apply (unsignedEquiv hA hB f).injective
    rw [Equiv.apply_symm_apply]; simp [hfb, hfa]
  · exact isEmptyElim b'

/-- Domain reindexing equivalence for `SignedSet.Cobordism.whiskerRightMul`. -/
def whiskerRightDomEquiv (A B C : SignedSet.{u}) :
    (A * C).pos ⊕ (B * C).neg ≃ ((A.pos ⊕ B.neg) × C.pos) ⊕ ((A.neg ⊕ B.pos) × C.neg) where
  toFun
    | Sum.inl (Sum.inl (ap, cp)) => Sum.inl (Sum.inl ap, cp)
    | Sum.inl (Sum.inr (an, cn)) => Sum.inr (Sum.inl an, cn)
    | Sum.inr (Sum.inl (bp, cn)) => Sum.inr (Sum.inr bp, cn)
    | Sum.inr (Sum.inr (bn, cp)) => Sum.inl (Sum.inr bn, cp)
  invFun
    | Sum.inl (Sum.inl ap, cp) => Sum.inl (Sum.inl (ap, cp))
    | Sum.inl (Sum.inr bn, cp) => Sum.inr (Sum.inr (bn, cp))
    | Sum.inr (Sum.inl an, cn) => Sum.inl (Sum.inr (an, cn))
    | Sum.inr (Sum.inr bp, cn) => Sum.inr (Sum.inl (bp, cn))
  left_inv x := by rcases x with (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
  right_inv x := by rcases x with ⟨_ | _, _⟩ | ⟨_ | _, _⟩ <;> rfl

/-- Codomain reindexing equivalence for `SignedSet.Cobordism.whiskerRightMul`. -/
def whiskerRightCodEquiv (A B C : SignedSet.{u}) :
    ((A.neg ⊕ B.pos) × C.pos) ⊕ ((A.pos ⊕ B.neg) × C.neg) ≃ (A * C).neg ⊕ (B * C).pos where
  toFun
    | Sum.inl (Sum.inl an, cp) => Sum.inl (Sum.inr (an, cp))
    | Sum.inl (Sum.inr bp, cp) => Sum.inr (Sum.inl (bp, cp))
    | Sum.inr (Sum.inl ap, cn) => Sum.inl (Sum.inl (ap, cn))
    | Sum.inr (Sum.inr bn, cn) => Sum.inr (Sum.inr (bn, cn))
  invFun
    | Sum.inl (Sum.inl (ap, cn)) => Sum.inr (Sum.inl ap, cn)
    | Sum.inl (Sum.inr (an, cp)) => Sum.inl (Sum.inl an, cp)
    | Sum.inr (Sum.inl (bp, cp)) => Sum.inl (Sum.inr bp, cp)
    | Sum.inr (Sum.inr (bn, cn)) => Sum.inr (Sum.inr bn, cn)
  left_inv x := by rcases x with ⟨_ | _, _⟩ | ⟨_ | _, _⟩ <;> rfl
  right_inv x := by rcases x with (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩) <;> rfl

/-- Right whiskering of a cobordism `f : A ⟶ B` by a signed set `C`, acting via `f.toEquiv` on
`C⁺` and `f.toEquiv.symm` on `C⁻`. -/
def whiskerRightMul {A B : SignedSet.{u}} (f : A ⟶ B) (C : SignedSet.{u}) : A * C ⟶ B * C :=
  ⟨(whiskerRightDomEquiv A B C).trans
    (((f.toEquiv.prodCongr (Equiv.refl C.pos)).sumCongr
      (f.toEquiv.symm.prodCongr (Equiv.refl C.neg))).trans
      (whiskerRightCodEquiv A B C))⟩

@[simp]
theorem whiskerRightMul_id (A C : SignedSet.{u}) :
    whiskerRightMul (𝟙 A) C = 𝟙 (A * C) := by
  ext x; rcases x with (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩) <;> rfl

/-- Domain reindexing equivalence for `SignedSet.Cobordism.whiskerLeftMul`. -/
def whiskerLeftDomEquiv (A C D : SignedSet.{u}) :
    (A * C).pos ⊕ (A * D).neg ≃ (A.pos × (C.pos ⊕ D.neg)) ⊕ (A.neg × (C.neg ⊕ D.pos)) where
  toFun
    | Sum.inl (Sum.inl (ap, cp)) => Sum.inl (ap, Sum.inl cp)
    | Sum.inl (Sum.inr (an, cn)) => Sum.inr (an, Sum.inl cn)
    | Sum.inr (Sum.inl (ap, dn)) => Sum.inl (ap, Sum.inr dn)
    | Sum.inr (Sum.inr (an, dp)) => Sum.inr (an, Sum.inr dp)
  invFun
    | Sum.inl (ap, Sum.inl cp) => Sum.inl (Sum.inl (ap, cp))
    | Sum.inl (ap, Sum.inr dn) => Sum.inr (Sum.inl (ap, dn))
    | Sum.inr (an, Sum.inl cn) => Sum.inl (Sum.inr (an, cn))
    | Sum.inr (an, Sum.inr dp) => Sum.inr (Sum.inr (an, dp))
  left_inv x := by rcases x with (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
  right_inv x := by rcases x with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> rfl

/-- Codomain reindexing equivalence for `SignedSet.Cobordism.whiskerLeftMul`. -/
def whiskerLeftCodEquiv (A C D : SignedSet.{u}) :
    (A.pos × (C.neg ⊕ D.pos)) ⊕ (A.neg × (C.pos ⊕ D.neg)) ≃ (A * C).neg ⊕ (A * D).pos where
  toFun
    | Sum.inl (ap, Sum.inl cn) => Sum.inl (Sum.inl (ap, cn))
    | Sum.inl (ap, Sum.inr dp) => Sum.inr (Sum.inl (ap, dp))
    | Sum.inr (an, Sum.inl cp) => Sum.inl (Sum.inr (an, cp))
    | Sum.inr (an, Sum.inr dn) => Sum.inr (Sum.inr (an, dn))
  invFun
    | Sum.inl (Sum.inl (ap, cn)) => Sum.inl (ap, Sum.inl cn)
    | Sum.inl (Sum.inr (an, cp)) => Sum.inr (an, Sum.inl cp)
    | Sum.inr (Sum.inl (ap, dp)) => Sum.inl (ap, Sum.inr dp)
    | Sum.inr (Sum.inr (an, dn)) => Sum.inr (an, Sum.inr dn)
  left_inv x := by rcases x with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> rfl
  right_inv x := by rcases x with (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩) <;> rfl

/-- Left whiskering of a signed set `A` with a cobordism `g : C ⟶ D`, acting via `g.toEquiv` on
`A⁺` and `g.toEquiv.symm` on `A⁻`. -/
def whiskerLeftMul (A : SignedSet.{u}) {C D : SignedSet.{u}} (g : C ⟶ D) : A * C ⟶ A * D :=
  ⟨(whiskerLeftDomEquiv A C D).trans
    ((((Equiv.refl A.pos).prodCongr g.toEquiv).sumCongr
      ((Equiv.refl A.neg).prodCongr g.toEquiv.symm)).trans
      (whiskerLeftCodEquiv A C D))⟩

@[simp]
theorem whiskerLeftMul_id (A C : SignedSet.{u}) :
    whiskerLeftMul A (𝟙 C) = 𝟙 (A * C) := by
  ext x; rcases x with (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩) <;> rfl

/-- Product of two cobordisms `f : A ⟶ B` and `g : C ⟶ D`, defined as
`whiskerRightMul f C ≫ whiskerLeftMul B g`. -/
noncomputable def mulHom {A B C D : SignedSet.{u}} (f : A ⟶ B) (g : C ⟶ D) : A * C ⟶ B * D :=
  whiskerRightMul f C ≫ whiskerLeftMul B g

/-- Definitional expansion of `SignedSet.Cobordism.mulHom`. -/
theorem mulHom_def {A B C D : SignedSet.{u}} (f : A ⟶ B) (g : C ⟶ D) :
    mulHom f g = whiskerRightMul f C ≫ whiskerLeftMul B g := by rfl

@[simp]
theorem mulHom_id (A C : SignedSet.{u}) : mulHom (𝟙 A) (𝟙 C) = 𝟙 (A * C) := by
  simp [mulHom_def]

end Cobordism

/-! ### Structural product isomorphisms and indexed finite sums -/

/-- Positive-part equivalence `(A * 1)⁺ ≃ A⁺`. -/
def mulOnePosEquiv (A : SignedSet.{u}) : (A * 1).pos ≃ A.pos where
  toFun | Sum.inl (ap, _) => ap | Sum.inr (_, e) => PEmpty.elim e
  invFun ap := Sum.inl (ap, PUnit.unit)
  left_inv x := by rcases x with ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩; rfl
  right_inv _ := rfl

/-- Negative-part equivalence `(A * 1)⁻ ≃ A⁻`. -/
def mulOneNegEquiv (A : SignedSet.{u}) : (A * 1).neg ≃ A.neg where
  toFun | Sum.inl (_, e) => PEmpty.elim e | Sum.inr (an, _) => an
  invFun an := Sum.inr (an, PUnit.unit)
  left_inv x := by rcases x with ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩; rfl
  right_inv _ := rfl

/-- Structural right-unit isomorphism `A * 1 ≅ A` in `ZSet`. -/
noncomputable def mulOneIso (A : SignedSet.{u}) : A * 1 ≅ A :=
  isoOfEquiv (mulOnePosEquiv A) (mulOneNegEquiv A)

/-- Positive-part equivalence `(1 * A)⁺ ≃ A⁺`. -/
def oneMulPosEquiv (A : SignedSet.{u}) : (1 * A).pos ≃ A.pos where
  toFun | Sum.inl (_, ap) => ap | Sum.inr (e, _) => PEmpty.elim e
  invFun ap := Sum.inl (PUnit.unit, ap)
  left_inv x := by rcases x with ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩; rfl
  right_inv _ := rfl

/-- Negative-part equivalence `(1 * A)⁻ ≃ A⁻`. -/
def oneMulNegEquiv (A : SignedSet.{u}) : (1 * A).neg ≃ A.neg where
  toFun | Sum.inl (_, an) => an | Sum.inr (e, _) => PEmpty.elim e
  invFun an := Sum.inl (PUnit.unit, an)
  left_inv x := by rcases x with ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩; rfl
  right_inv _ := rfl

/-- Structural left-unit isomorphism `1 * A ≅ A` in `ZSet`. -/
noncomputable def oneMulIso (A : SignedSet.{u}) : 1 * A ≅ A :=
  isoOfEquiv (oneMulPosEquiv A) (oneMulNegEquiv A)

/-- Positive-part associativity equivalence `((A * B) * C)⁺ ≃ (A * (B * C))⁺`. -/
def mulAssocPosEquiv (A B C : SignedSet.{u}) :
    ((A * B) * C).pos ≃ (A * (B * C)).pos where
  toFun
    | Sum.inl (Sum.inl (ap, bp), cp) => Sum.inl (ap, Sum.inl (bp, cp))
    | Sum.inl (Sum.inr (an, bn), cp) => Sum.inr (an, Sum.inr (bn, cp))
    | Sum.inr (Sum.inl (ap, bn), cn) => Sum.inl (ap, Sum.inr (bn, cn))
    | Sum.inr (Sum.inr (an, bp), cn) => Sum.inr (an, Sum.inl (bp, cn))
  invFun
    | Sum.inl (ap, Sum.inl (bp, cp)) => Sum.inl (Sum.inl (ap, bp), cp)
    | Sum.inl (ap, Sum.inr (bn, cn)) => Sum.inr (Sum.inl (ap, bn), cn)
    | Sum.inr (an, Sum.inl (bp, cn)) => Sum.inr (Sum.inr (an, bp), cn)
    | Sum.inr (an, Sum.inr (bn, cp)) => Sum.inl (Sum.inr (an, bn), cp)
  left_inv x := by rcases x with ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ | ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ <;> rfl
  right_inv x := by rcases x with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> rfl

/-- Negative-part associativity equivalence `((A * B) * C)⁻ ≃ (A * (B * C))⁻`, obtained from
`mulAssocPosEquiv` via `A * (-B) = -(A * B)`. -/
def mulAssocNegEquiv (A B C : SignedSet.{u}) :
    ((A * B) * C).neg ≃ (A * (B * C)).neg :=
  mulAssocPosEquiv A B (-C)

/-- Structural associativity isomorphism `(A * B) * C ≅ A * (B * C)` in `ZSet`. -/
noncomputable def mulAssocIso (A B C : SignedSet.{u}) : (A * B) * C ≅ A * (B * C) :=
  isoOfEquiv (mulAssocPosEquiv A B C) (mulAssocNegEquiv A B C)

/-- Indexed finite disjoint sum of signed sets: `sigma F = ⟨Σ i, (F i)⁺, Σ i, (F i)⁻⟩`. -/
@[expose]
def sigma {ι : Type v} [Finite ι] (F : ι → SignedSet.{u}) : SignedSet.{max v u} :=
  ⟨.of (Σ i, (F i).pos), .of (Σ i, (F i).neg)⟩

/-- Definitional expansion of `SignedSet.sigma`. -/
theorem sigma_def {ι : Type v} [Finite ι] (F : ι → SignedSet.{u}) :
    sigma F = ⟨.of (Σ i, (F i).pos), .of (Σ i, (F i).neg)⟩ := rfl

@[simp]
theorem sigma_pos {ι : Type v} [Finite ι] (F : ι → SignedSet.{u}) :
    (sigma F).pos = .of (Σ i, (F i).pos) := rfl

@[simp]
theorem sigma_neg {ι : Type v} [Finite ι] (F : ι → SignedSet.{u}) :
    (sigma F).neg = .of (Σ i, (F i).neg) := rfl

/-- An indexed finite sum of signed sets is unsigned iff every summand is unsigned. -/
theorem isUnsigned_sigma_iff {ι : Type v} [Finite ι] (F : ι → SignedSet.{u}) :
    (sigma F).IsUnsigned ↔ ∀ i, (F i).IsUnsigned := by
  simp only [isUnsigned_iff, sigma_neg]; exact isEmpty_sigma

/-- Indexed finite disjoint sum of cobordisms `∀ i, F i ⟶ G i`. -/
def Cobordism.sigmaHom {ι : Type v} [Finite ι] {F G : ι → SignedSet.{u}}
    (h : ∀ i, F i ⟶ G i) : sigma F ⟶ sigma G :=
  ⟨(Equiv.sigmaSumDistrib (fun i ↦ (F i).pos) (fun i ↦ (G i).neg)).symm.trans
    ((Equiv.sigmaCongrRight fun i ↦ (h i).toEquiv).trans
      (Equiv.sigmaSumDistrib (fun i ↦ (F i).neg) (fun i ↦ (G i).pos)))⟩

/-- Definitional expansion of `SignedSet.Cobordism.sigmaHom`. -/
theorem Cobordism.sigmaHom_def {ι : Type v} [Finite ι] {F G : ι → SignedSet.{u}}
    (h : ∀ i, F i ⟶ G i) :
    Cobordism.sigmaHom h =
      ⟨(Equiv.sigmaSumDistrib (fun i ↦ (F i).pos) (fun i ↦ (G i).neg)).symm.trans
        ((Equiv.sigmaCongrRight fun i ↦ (h i).toEquiv).trans
          (Equiv.sigmaSumDistrib (fun i ↦ (F i).neg) (fun i ↦ (G i).pos)))⟩ := by rfl

@[simp]
theorem Cobordism.sigmaHom_id {ι : Type v} [Finite ι] (F : ι → SignedSet.{u}) :
    Cobordism.sigmaHom (fun i ↦ 𝟙 (F i)) = 𝟙 (sigma F) := by
  ext x; rcases x with ⟨i, a⟩ | ⟨i, b⟩ <;> rfl

/-! ### Graded signed sets and Garsia–Milne reciprocal series cancellation -/

/-- A graded signed set `ℕ → SignedSet`, representing a combinatorial formal power series
$\sum_{n \ge 0} F_n x^n$. -/
abbrev Graded := ℕ → SignedSet.{u}

namespace Graded

/-- The unit graded signed set, equal to `1` in degree `0` and `0` in all positive degrees. -/
@[expose]
def one : Graded.{u}
  | 0 => 1
  | _ + 1 => 0

/-- Multiplicative unit instance on graded signed sets. -/
instance instOne : One Graded.{u} := ⟨one⟩

/-- Definitional expansion of `(1 : Graded)`. -/
theorem one_def : (1 : Graded.{u}) = one := rfl

@[simp]
theorem one_zero : (1 : Graded.{u}) 0 = 1 := rfl

@[simp]
theorem one_succ (n : ℕ) : (1 : Graded.{u}) (n + 1) = 0 := rfl

/-- Every homogeneous component of the unit graded signed set `1` is unsigned. -/
theorem isUnsigned_one (n : ℕ) : ((1 : Graded.{u}) n).IsUnsigned := by
  cases n with
  | zero => exact SignedSet.isUnsigned_one
  | succ _ => exact SignedSet.isUnsigned_zero

/-- Cauchy product of graded signed sets:
`(F * G)_n = ∑_{(i, j) ∈ antidiagonal n} F_i * G_j`. -/
@[expose]
def mul (F G : Graded.{u}) : Graded.{u} :=
  fun n ↦ SignedSet.sigma (fun p : ↥(Finset.antidiagonal n) ↦ F p.1.1 * G p.1.2)

/-- Multiplication instance on graded signed sets given by the Cauchy product. -/
instance instMul : Mul Graded.{u} := ⟨mul⟩

/-- Definitional expansion of `(F * G)` on graded signed sets. -/
theorem mul_def (F G : Graded.{u}) : F * G = mul F G := rfl

@[simp]
theorem mul_apply (F G : Graded.{u}) (n : ℕ) :
    (F * G) n = SignedSet.sigma (fun p : ↥(Finset.antidiagonal n) ↦ F p.1.1 * G p.1.2) := rfl

/-- If `F` and `G` are degreewise unsigned, then `F * G` is degreewise unsigned. -/
theorem isUnsigned_mul {F G : Graded.{u}} (hF : ∀ n, (F n).IsUnsigned)
    (hG : ∀ n, (G n).IsUnsigned) (n : ℕ) : ((F * G) n).IsUnsigned := by
  rw [mul_apply, isUnsigned_sigma_iff]
  exact fun p ↦ (hF p.1.1).mul (hG p.1.2)

/-- Positive-part right-unit equivalence `((F * 1) n)⁺ ≃ (F n)⁺`. -/
def mulOneDegPosEquiv (F : Graded.{u}) (n : ℕ) : ((F * 1) n).pos ≃ (F n).pos where
  toFun
    | ⟨⟨(i, 0), hp⟩, x⟩ =>
      (by simpa using Finset.mem_antidiagonal.mp hp : i = n) ▸ mulOnePosEquiv (F i) x
    | ⟨⟨(_, _ + 1), _⟩, Sum.inl (_, e)⟩ | ⟨⟨(_, _ + 1), _⟩, Sum.inr (_, e)⟩ => PEmpty.elim e
  invFun y := ⟨⟨(n, 0), by simp⟩, (mulOnePosEquiv (F n)).symm y⟩
  left_inv x := by
    rcases x with ⟨⟨⟨i, _ | _⟩, hp⟩, ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩⟩
    have hi : i = n := by simpa using Finset.mem_antidiagonal.mp hp
    subst hi; rfl
  right_inv _ := rfl

/-- Negative-part right-unit equivalence `((F * 1) n)⁻ ≃ (F n)⁻`. -/
def mulOneDegNegEquiv (F : Graded.{u}) (n : ℕ) : ((F * 1) n).neg ≃ (F n).neg where
  toFun
    | ⟨⟨(i, 0), hp⟩, x⟩ =>
      (by simpa using Finset.mem_antidiagonal.mp hp : i = n) ▸ mulOneNegEquiv (F i) x
    | ⟨⟨(_, _ + 1), _⟩, Sum.inl (_, e)⟩ | ⟨⟨(_, _ + 1), _⟩, Sum.inr (_, e)⟩ => PEmpty.elim e
  invFun y := ⟨⟨(n, 0), by simp⟩, (mulOneNegEquiv (F n)).symm y⟩
  left_inv x := by
    rcases x with ⟨⟨⟨i, _ | _⟩, hp⟩, ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩⟩
    have hi : i = n := by simpa using Finset.mem_antidiagonal.mp hp
    subst hi; rfl
  right_inv _ := rfl

/-- Degreewise right-unit isomorphism `(F * 1) n ≅ F n` in `ZSet`. -/
noncomputable def mulOneDegIso (F : Graded.{u}) (n : ℕ) : (F * 1) n ≅ F n :=
  isoOfEquiv (mulOneDegPosEquiv F n) (mulOneDegNegEquiv F n)

/-- Right-distributivity of `sigma` over signed-set product on positive parts. -/
def sigmaMulPosEquiv {ι : Type} [Finite ι] (A : ι → SignedSet.{u}) (B : SignedSet.{u}) :
    (sigma A * B).pos ≃ Σ i, (A i * B).pos :=
  ((Equiv.sigmaProdDistrib (fun i ↦ (A i).pos) B.pos).sumCongr
      (Equiv.sigmaProdDistrib (fun i ↦ (A i).neg) B.neg)).trans
    (Equiv.sigmaSumDistrib _ _).symm

/-- Left-distributivity of `sigma` over product of types: `X × (Σ i, Y i) ≃ Σ i, X × Y i`. -/
def prodSigmaDistrib {ι : Type} (X : Type u) (Y : ι → Type u) :
    (X × Σ i, Y i) ≃ Σ i, X × Y i :=
  (Equiv.prodComm X _).trans
    ((Equiv.sigmaProdDistrib Y X).trans (Equiv.sigmaCongrRight fun _ ↦ Equiv.prodComm _ X))

/-- Left-distributivity of `sigma` over signed-set product on positive parts. -/
def mulSigmaPosEquiv {ι : Type} [Finite ι] (A : SignedSet.{u}) (B : ι → SignedSet.{u}) :
    (A * sigma B).pos ≃ Σ i, (A * B i).pos :=
  ((prodSigmaDistrib A.pos fun i ↦ (B i).pos).sumCongr
      (prodSigmaDistrib A.neg fun i ↦ (B i).neg)).trans
    (Equiv.sigmaSumDistrib _ _).symm

/-- Bijection between left-nested antidiagonal pairs `((i + j, k), (i, j))` and triples `(i, j, k)`
summing to `n`. -/
def antidiagLeftAssocEquiv (n : ℕ) :
    (Σ pq : ↥(Finset.antidiagonal n), ↥(Finset.antidiagonal pq.1.1)) ≃
      { t : ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2 = n } where
  toFun := fun ⟨⟨(m, k), hmk⟩, ⟨(i, j), hij⟩⟩ ↦
    ⟨(i, j, k), by
      have h1 : m + k = n := Finset.mem_antidiagonal.mp hmk
      have h2 : i + j = m := Finset.mem_antidiagonal.mp hij
      dsimp only; omega⟩
  invFun := fun ⟨(i, j, k), h⟩ ↦
    ⟨⟨(i + j, k), Finset.mem_antidiagonal.mpr h⟩, ⟨(i, j), Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨m, k⟩, hmk⟩, ⟨⟨i, j⟩, hij⟩⟩
    have h2 : i + j = m := Finset.mem_antidiagonal.mp hij; subst h2; rfl
  right_inv := by rintro ⟨⟨_, _, _⟩, _⟩; rfl

/-- Bijection between right-nested antidiagonal pairs `((i, j + k), (j, k))` and triples `(i, j, k)`
summing to `n`. -/
def antidiagRightAssocEquiv (n : ℕ) :
    (Σ ir : ↥(Finset.antidiagonal n), ↥(Finset.antidiagonal ir.1.2)) ≃
      { t : ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2 = n } where
  toFun := fun ⟨⟨(i, r), hir⟩, ⟨(j, k), hjk⟩⟩ ↦
    ⟨(i, j, k), by
      have h1 : i + r = n := Finset.mem_antidiagonal.mp hir
      have h2 : j + k = r := Finset.mem_antidiagonal.mp hjk
      dsimp only; omega⟩
  invFun := fun ⟨(i, j, k), h⟩ ↦
    ⟨⟨(i, j + k), Finset.mem_antidiagonal.mpr (by dsimp only at h ⊢; omega)⟩,
     ⟨(j, k), Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨i, r⟩, hir⟩, ⟨⟨j, k⟩, hjk⟩⟩
    have h2 : j + k = r := Finset.mem_antidiagonal.mp hjk; subst h2; rfl
  right_inv := by rintro ⟨⟨_, _, _⟩, _⟩; rfl

/-- Positive-part Cauchy-product associativity equivalence
`(((F * H) * K) n)⁺ ≃ ((F * (H * K)) n)⁺`. -/
def mulAssocDegPosEquiv (F H K : Graded.{u}) (n : ℕ) :
    (((F * H) * K) n).pos ≃ ((F * (H * K)) n).pos :=
  (Equiv.sigmaCongrRight fun pq : ↥(Finset.antidiagonal n) ↦
      sigmaMulPosEquiv (fun ij : ↥(Finset.antidiagonal pq.1.1) ↦ F ij.1.1 * H ij.1.2)
        (K pq.1.2)).trans
    ((Equiv.sigmaAssoc fun (pq : ↥(Finset.antidiagonal n))
        (ij : ↥(Finset.antidiagonal pq.1.1)) ↦ ((F ij.1.1 * H ij.1.2) * K pq.1.2).pos).symm.trans
      (((Equiv.sigmaCongrLeft (antidiagLeftAssocEquiv n)).trans
        (Equiv.sigmaCongrRight fun t ↦ mulAssocPosEquiv (F t.1.1) (H t.1.2.1) (K t.1.2.2))).trans
        ((Equiv.sigmaCongrLeft (antidiagRightAssocEquiv n)).symm.trans
          ((Equiv.sigmaAssoc fun (ir : ↥(Finset.antidiagonal n))
              (jk : ↥(Finset.antidiagonal ir.1.2)) ↦
                (F ir.1.1 * (H jk.1.1 * K jk.1.2)).pos).trans
            (Equiv.sigmaCongrRight fun ir : ↥(Finset.antidiagonal n) ↦
              (mulSigmaPosEquiv (F ir.1.1)
                (fun jk : ↥(Finset.antidiagonal ir.1.2) ↦ H jk.1.1 * K jk.1.2)).symm)))))

/-- Negative-part Cauchy-product associativity equivalence
`(((F * H) * K) n)⁻ ≃ ((F * (H * K)) n)⁻`, obtained from `mulAssocDegPosEquiv` via `-K`. -/
def mulAssocDegNegEquiv (F H K : Graded.{u}) (n : ℕ) :
    (((F * H) * K) n).neg ≃ ((F * (H * K)) n).neg :=
  mulAssocDegPosEquiv F H (fun m ↦ -(K m)) n

/-- Degreewise Cauchy-product associativity isomorphism `((F * H) * K) n ≅ (F * (H * K)) n`
constructed by purely bijective reindexing of triples summing to `n`. -/
noncomputable def mulAssocDegIso (F H K : Graded.{u}) (n : ℕ) :
    ((F * H) * K) n ≅ (F * (H * K)) n :=
  isoOfEquiv (mulAssocDegPosEquiv F H K n) (mulAssocDegNegEquiv F H K n)

/-- Degreewise right whiskering of a family of cobordisms `α : ∀ n, F n ⟶ G n` by a graded signed
set `K`. -/
def whiskerRightGraded {F G : Graded.{u}} (α : ∀ n, F n ⟶ G n) (K : Graded.{u}) (n : ℕ) :
    (F * K) n ⟶ (G * K) n :=
  Cobordism.sigmaHom (fun p : ↥(Finset.antidiagonal n) ↦
    Cobordism.whiskerRightMul (α p.1.1) (K p.1.2))

@[simp]
theorem whiskerRightGraded_id (F K : Graded.{u}) (n : ℕ) :
    whiskerRightGraded (fun m ↦ 𝟙 (F m)) K n = 𝟙 ((F * K) n) := by
  simp [whiskerRightGraded]

/-- Degreewise left whiskering of a graded signed set `F` with a family of cobordisms
`β : ∀ n, P n ⟶ Q n`. -/
def whiskerLeftGraded (F : Graded.{u}) {P Q : Graded.{u}} (β : ∀ n, P n ⟶ Q n) (n : ℕ) :
    (F * P) n ⟶ (F * Q) n :=
  Cobordism.sigmaHom (fun p : ↥(Finset.antidiagonal n) ↦
    Cobordism.whiskerLeftMul (F p.1.1) (β p.1.2))

@[simp]
theorem whiskerLeftGraded_id (F P : Graded.{u}) (n : ℕ) :
    whiskerLeftGraded F (fun m ↦ 𝟙 (P m)) n = 𝟙 ((F * P) n) := by
  simp [whiskerLeftGraded]

/-- Right-multiplication introduction cobordism `F n ⟶ ((F * H) * K) n` induced by a reciprocal
cobordism `β : ∀ n, (H * K) n ⟶ 1 n`. -/
noncomputable def mulReciprocalIntro (F : Graded.{u}) {H K : Graded.{u}}
    (β : ∀ n, (H * K) n ⟶ (1 : Graded.{u}) n) (n : ℕ) : F n ⟶ ((F * H) * K) n :=
  (mulOneDegIso F n).inv ≫
    whiskerLeftGraded F (fun m ↦ Cobordism.reverse (β m)) n ≫
    (mulAssocDegIso F H K n).inv

/-- Right-multiplication elimination cobordism `((G * H) * K) n ⟶ G n` induced by a reciprocal
cobordism `β : ∀ n, (H * K) n ⟶ 1 n`. -/
noncomputable def mulReciprocalElim (G : Graded.{u}) {H K : Graded.{u}}
    (β : ∀ n, (H * K) n ⟶ (1 : Graded.{u}) n) (n : ℕ) : ((G * H) * K) n ⟶ G n :=
  (mulAssocDegIso G H K n).hom ≫ whiskerLeftGraded G β n ≫ (mulOneDegIso G n).hom

/-- Garsia–Milne reciprocal series cancellation cobordism `F n ⟶ G n` built from degreewise
cobordisms `α : ∀ n, (F * H) n ⟶ (G * H) n` and `β : ∀ n, (H * K) n ⟶ 1 n` via the chain
`F ⟶ F * 1 ⟶ F * (H * K) ⟶ (F * H) * K ⟶ (G * H) * K ⟶ G * (H * K) ⟶ G * 1 ⟶ G`. -/
noncomputable def reciprocalCancelCobordism {F G H K : Graded.{u}}
    (α : ∀ n, (F * H) n ⟶ (G * H) n) (β : ∀ n, (H * K) n ⟶ (1 : Graded.{u}) n) (n : ℕ) :
    F n ⟶ G n :=
  mulReciprocalIntro F β n ≫ whiskerRightGraded α K n ≫ mulReciprocalElim G β n

/-- Expansion of `SignedSet.Graded.reciprocalCancelCobordism` into the 7-morphism chain. -/
theorem reciprocalCancelCobordism_def {F G H K : Graded.{u}}
    (α : ∀ n, (F * H) n ⟶ (G * H) n) (β : ∀ n, (H * K) n ⟶ (1 : Graded.{u}) n) (n : ℕ) :
    reciprocalCancelCobordism α β n =
      (mulOneDegIso F n).inv ≫
        whiskerLeftGraded F (fun m ↦ Cobordism.reverse (β m)) n ≫
        (mulAssocDegIso F H K n).inv ≫
        whiskerRightGraded α K n ≫
        (mulAssocDegIso G H K n).hom ≫
        whiskerLeftGraded G β n ≫
        (mulOneDegIso G n).hom := by
  simp only [reciprocalCancelCobordism, mulReciprocalIntro, mulReciprocalElim, Category.assoc]

/-- Degreewise Euler characteristics of `F` and `G` agree whenever `F * H` is cobordant to `G * H`
and `H * K` is cobordant to `1`. -/
theorem eulerChar_eq_of_reciprocalCancel {F G H K : Graded.{u}}
    (α : ∀ n, (F * H) n ⟶ (G * H) n) (β : ∀ n, (H * K) n ⟶ (1 : Graded.{u}) n) (n : ℕ) :
    (F n).eulerChar = (G n).eulerChar :=
  eulerChar_eq_of_cobordism (reciprocalCancelCobordism α β n)

/-- Garsia–Milne reciprocal series cancellation matching `(F n)⁺ ≃ (G n)⁺` for unsigned degree-`n`
components, extracted by subtraction from `reciprocalCancelCobordism α β n`. -/
noncomputable def reciprocalCancelEquiv {F G H K : Graded.{u}}
    (α : ∀ n, (F * H) n ⟶ (G * H) n) (β : ∀ n, (H * K) n ⟶ (1 : Graded.{u}) n) (n : ℕ)
    (hF : (F n).IsUnsigned) (hG : (G n).IsUnsigned) : (F n).pos ≃ (G n).pos :=
  Cobordism.unsignedEquiv hF hG (reciprocalCancelCobordism α β n)

/-- Definitional expansion of `SignedSet.Graded.reciprocalCancelEquiv`. -/
theorem reciprocalCancelEquiv_def {F G H K : Graded.{u}}
    (α : ∀ n, (F * H) n ⟶ (G * H) n) (β : ∀ n, (H * K) n ⟶ (1 : Graded.{u}) n) (n : ℕ)
    (hF : (F n).IsUnsigned) (hG : (G n).IsUnsigned) :
    reciprocalCancelEquiv α β n hF hG =
      Cobordism.unsignedEquiv hF hG (reciprocalCancelCobordism α β n) := by rfl

/-- Four-object chain `![F n, ((F * H) * K) n, ((G * H) * K) n, G n]` realizing
`F = F · H · K = G · H · K = G` in degree `n`. -/
@[expose]
def reciprocalChainObjs (F G H K : Graded.{u}) (n : ℕ) : Fin 4 → SignedSet.{u}
  | 0 => F n
  | 1 => ((F * H) * K) n
  | 2 => ((G * H) * K) n
  | 3 => G n

/-- Three-step cobordism chain along `reciprocalChainObjs F G H K n`. -/
noncomputable def reciprocalChainHoms {F G H K : Graded.{u}}
    (α : ∀ n, (F * H) n ⟶ (G * H) n) (β : ∀ n, (H * K) n ⟶ (1 : Graded.{u}) n) (n : ℕ) :
    ∀ i : Fin 3,
      Cobordism (reciprocalChainObjs F G H K n i.castSucc)
        (reciprocalChainObjs F G H K n i.succ)
  | 0 => mulReciprocalIntro F β n
  | 1 => whiskerRightGraded α K n
  | 2 => mulReciprocalElim G β n

/-- Expresses `reciprocalCancelEquiv` as a single `cancel` subtraction over the intermediate
signed sets `((F * H) * K) n` and `((G * H) * K) n`. -/
theorem reciprocalCancelEquiv_eq_cancel {F G H K : Graded.{u}}
    (α : ∀ n, (F * H) n ⟶ (G * H) n) (β : ∀ n, (H * K) n ⟶ (1 : Graded.{u}) n) (n : ℕ)
    (hF : (F n).IsUnsigned) (hG : (G n).IsUnsigned) :
    reciprocalCancelEquiv α β n hF hG =
      cancel
        ((((@Equiv.sumEmpty (F n).pos (G n).neg
              ((isUnsigned_iff _).mp hG)).symm).sumCongr
            (Equiv.refl (Cobordism.chainInterAbs (reciprocalChainObjs F G H K n)))).trans
          ((Cobordism.chainCombinedMatch (reciprocalChainObjs F G H K n)
              (reciprocalChainHoms α β n)).trans
            ((@Equiv.emptySum (F n).neg (G n).pos
              ((isUnsigned_iff _).mp hF)).sumCongr
                (Equiv.refl (Cobordism.chainInterAbs (reciprocalChainObjs F G H K n)))))) := by
  have hchain :
      Cobordism.compChain (reciprocalChainObjs F G H K n) (reciprocalChainHoms α β n) =
        reciprocalCancelCobordism α β n := by
    rw [Cobordism.compChain_succ, Cobordism.compChain_succ, Cobordism.compChain_zero]
    exact Category.assoc (mulReciprocalIntro F β n) (whiskerRightGraded α K n)
      (mulReciprocalElim G β n)
  rw [reciprocalCancelEquiv_def, ← hchain]
  exact Cobordism.unsignedEquiv_compChain_eq_cancel
    (reciprocalChainObjs F G H K n) (reciprocalChainHoms α β n) hF hG

/-! ### Concrete reciprocal benchmark: `geomSeries` and `oneMinusX` -/

/-- The geometric series $\sum_{n \ge 0} x^n = (1 - x)^{-1}$ in `Graded.{0}`, with `1` in every
degree. -/
@[expose]
def geomSeries : Graded.{0} := fun _ ↦ 1

@[simp]
theorem geomSeries_apply (n : ℕ) : geomSeries n = 1 := rfl

/-- The signed polynomial $1 - x$ in `Graded.{0}`, with `1` in degree `0`, `-1` in degree `1`, and
`0` in degrees `≥ 2`. -/
@[expose]
def oneMinusX : Graded.{0}
  | 0 => 1
  | 1 => -(1 : SignedSet.{0})
  | _ + 2 => 0

@[simp]
theorem oneMinusX_zero : oneMinusX 0 = 1 := rfl

@[simp]
theorem oneMinusX_one : oneMinusX 1 = -(1 : SignedSet.{0}) := rfl

@[simp]
theorem oneMinusX_add_two (n : ℕ) : oneMinusX (n + 2) = 0 := rfl

/-- Canonical reciprocal cobordism `(geomSeries * oneMinusX) n ⟶ 1 n` witnessing
$(\sum_{n \ge 0} x^n)(1 - x) = 1$: in degree `0` it identifies `1 * 1` with `1`, and in degree
`n + 1` it cancels `x^{n+1} · 1` against `x^n · (-x)`. -/
def geomMulOneMinusX : ∀ n : ℕ, (geomSeries * oneMinusX) n ⟶ (1 : Graded.{0}) n
  | 0 =>
    ⟨{ toFun := fun _ ↦ Sum.inr PUnit.unit
       invFun := fun _ ↦ Sum.inl ⟨⟨(0, 0), by simp⟩, Sum.inl (PUnit.unit, PUnit.unit)⟩
       left_inv := by
         rintro (⟨⟨⟨i, j⟩, hp⟩, x⟩ | e)
         · have hij : i + j = 0 := Finset.mem_antidiagonal.mp hp
           obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
           rcases x with ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, _⟩; rfl
         · exact PEmpty.elim e
       right_inv := by
         rintro (⟨⟨⟨i, j⟩, hp⟩, x⟩ | ⟨⟩)
         · have hij : i + j = 0 := Finset.mem_antidiagonal.mp hp
           obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
           rcases x with ⟨_, ⟨⟩⟩ | ⟨⟨⟩, _⟩
         · rfl }⟩
  | n + 1 =>
    ⟨{ toFun := fun _ ↦ Sum.inl ⟨⟨(n, 1), by simp⟩, Sum.inl (PUnit.unit, PUnit.unit)⟩
       invFun := fun _ ↦ Sum.inl ⟨⟨(n + 1, 0), by simp⟩, Sum.inl (PUnit.unit, PUnit.unit)⟩
       left_inv := by
         rintro (⟨⟨⟨i, _ | _ | _⟩, hp⟩, x⟩ | e)
         · have hi : i = n + 1 := by simpa using Finset.mem_antidiagonal.mp hp
           subst hi; rcases x with ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, _⟩; rfl
         · rcases x with ⟨_, ⟨⟩⟩ | ⟨⟨⟩, _⟩
         · rcases x with ⟨_, ⟨⟩⟩ | ⟨⟨⟩, _⟩
         · exact PEmpty.elim e
       right_inv := by
         rintro (⟨⟨⟨i, _ | _ | _⟩, hp⟩, x⟩ | e)
         · rcases x with ⟨_, ⟨⟩⟩ | ⟨⟨⟩, _⟩
         · have hi : i = n := by have hij : i + 1 = n + 1 := Finset.mem_antidiagonal.mp hp; omega
           subst hi; rcases x with ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, _⟩; rfl
         · rcases x with ⟨_, ⟨⟩⟩ | ⟨⟨⟩, _⟩
         · exact PEmpty.elim e }⟩

/-- Unsigned graded signed set with `Fin (n + 1)` in degree `n`, representing
$\sum_{n \ge 0} (n + 1) x^n = (1 - x)^{-2}$. -/
@[expose]
def finSeries : Graded.{0} := fun n ↦ ofUnsigned (.of (Fin (n + 1)))

/-- Unsigned graded signed set with `↥(Finset.antidiagonal n)` in degree `n`, also representing
$\sum_{n \ge 0} (n + 1) x^n = (1 - x)^{-2}$ via weak 2-part compositions of `n`. -/
@[expose]
def antidiagSeries : Graded.{0} := fun n ↦ ofUnsigned (.of ↥(Finset.antidiagonal n))

/-- Every component of `finSeries` is unsigned. -/
theorem isUnsigned_finSeries (n : ℕ) : (finSeries n).IsUnsigned :=
  isUnsigned_ofUnsigned (.of (Fin (n + 1)))

/-- Every component of `antidiagSeries` is unsigned. -/
theorem isUnsigned_antidiagSeries (n : ℕ) : (antidiagSeries n).IsUnsigned :=
  isUnsigned_ofUnsigned (.of ↥(Finset.antidiagonal n))

/-- Decoding `((finSeries * geomSeries) n)⁺` to triples `(i, j, k)` with `i + j = n` and
`k < i + 1`. -/
def finMulGeomDecode (n : ℕ) :
    ((finSeries * geomSeries) n).pos ≃ { t : ℕ × ℕ × ℕ // t.1 + t.2.1 = n ∧ t.2.2 < t.1 + 1 } where
  toFun
    | ⟨⟨(i, j), hij⟩, Sum.inl (k, _)⟩ => ⟨(i, j, k.1), ⟨Finset.mem_antidiagonal.mp hij, k.2⟩⟩
    | ⟨_, Sum.inr (e, _)⟩ => PEmpty.elim e
  invFun := fun ⟨(i, j, k), ⟨hij, hk⟩⟩ ↦
    ⟨⟨(i, j), Finset.mem_antidiagonal.mpr hij⟩, Sum.inl (⟨k, hk⟩, PUnit.unit)⟩
  left_inv := by
    rintro ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, ⟨⟩⟩ | ⟨e, _⟩⟩
    · rfl
    · exact PEmpty.elim e
  right_inv := by rintro ⟨⟨_, _, _⟩, ⟨_, _⟩⟩; rfl

/-- Decoding `((antidiagSeries * geomSeries) n)⁺` to triples `(a, b, j')` summing to `n`. -/
def antidiagMulGeomDecode (n : ℕ) :
    ((antidiagSeries * geomSeries) n).pos ≃ { t : ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2 = n } where
  toFun
    | ⟨⟨(i', j'), hi'j'⟩, Sum.inl (⟨(a, b), hab⟩, _)⟩ =>
      ⟨(a, b, j'), by
        have h1 : i' + j' = n := Finset.mem_antidiagonal.mp hi'j'
        have h2 : a + b = i' := Finset.mem_antidiagonal.mp hab
        dsimp only; omega⟩
    | ⟨_, Sum.inr (e, _)⟩ => PEmpty.elim e
  invFun := fun ⟨(a, b, j'), h⟩ ↦
    ⟨⟨(a + b, j'), Finset.mem_antidiagonal.mpr (by dsimp only at h ⊢; omega)⟩,
     Sum.inl (⟨(a, b), Finset.mem_antidiagonal.mpr rfl⟩, PUnit.unit)⟩
  left_inv := by
    rintro ⟨⟨⟨i', _⟩, _⟩, ⟨⟨⟨a, b⟩, hab⟩, ⟨⟩⟩ | ⟨e, _⟩⟩
    · have h2 : a + b = i' := Finset.mem_antidiagonal.mp hab; subst h2; rfl
    · exact PEmpty.elim e
  right_inv := by rintro ⟨⟨_, _, _⟩, _⟩; rfl

/-- Core bijection `(i, j, k) ↦ (j, k, i - k)` between `{i + j = n ∧ k < i + 1}` and
`{a + b + j' = n}`. -/
def finMulGeomCoreEquiv (n : ℕ) :
    { t : ℕ × ℕ × ℕ // t.1 + t.2.1 = n ∧ t.2.2 < t.1 + 1 } ≃
      { t : ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2 = n } where
  toFun := fun ⟨(i, j, k), ⟨hij, hk⟩⟩ ↦
    ⟨(j, k, i - k), by dsimp only at hij hk ⊢; omega⟩
  invFun := fun ⟨(a, b, j'), h⟩ ↦
    ⟨(b + j', a, b), by dsimp only at h ⊢; exact ⟨by omega, by omega⟩⟩
  left_inv := by
    rintro ⟨⟨i, j, k⟩, ⟨hij, hk⟩⟩
    apply Subtype.ext; dsimp only at hij hk ⊢
    exact Prod.ext (by omega) (Prod.ext rfl rfl)
  right_inv := by
    rintro ⟨⟨a, b, j'⟩, _⟩
    exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (Nat.add_sub_cancel_left b j')))

/-- Cross-degree positive-part bijection `((finSeries * geomSeries) n)⁺ ≃
((antidiagSeries * geomSeries) n)⁺` sending `(i, j, k)` to `((j + k, i - k), (j, k))`. -/
def finMulGeomPosEquiv (n : ℕ) :
    ((finSeries * geomSeries) n).pos ≃ ((antidiagSeries * geomSeries) n).pos :=
  (finMulGeomDecode n).trans ((finMulGeomCoreEquiv n).trans (antidiagMulGeomDecode n).symm)

/-- Degreewise cobordism `(finSeries * geomSeries) n ⟶ (antidiagSeries * geomSeries) n` induced
by the cross-degree matching `finMulGeomPosEquiv n`. -/
noncomputable def finMulGeomCobordism (n : ℕ) :
    (finSeries * geomSeries) n ⟶ (antidiagSeries * geomSeries) n :=
  (Cobordism.unsignedEquiv
    (isUnsigned_mul isUnsigned_finSeries (fun _ ↦ SignedSet.isUnsigned_one) n)
    (isUnsigned_mul isUnsigned_antidiagSeries (fun _ ↦ SignedSet.isUnsigned_one) n)).symm
    (finMulGeomPosEquiv n)

/-- Witness that `finMulGeomPosEquiv (n + 1)` genuinely crosses Cauchy-product degrees: an element
in the top `(n + 1, 0)` summand of `(finSeries * geomSeries) (n + 1)` maps into the `(0, n + 1)`
summand of `(antidiagSeries * geomSeries) (n + 1)`. -/
theorem finMulGeomPosEquiv_crosses_degrees (n : ℕ) :
    (finMulGeomPosEquiv (n + 1)
      ⟨⟨(n + 1, 0), by simp⟩, Sum.inl ((0 : Fin (n + 2)), PUnit.unit)⟩).1.1 = (0, n + 1) :=
  by rfl

/-- Concrete instantiation of `reciprocalCancelEquiv` cancelling `geomSeries` via `oneMinusX` to
obtain a matching `(finSeries n).pos ≃ (antidiagSeries n).pos` (`Fin (n + 1) ≃
↥(Finset.antidiagonal n)`) in every degree `n`. -/
noncomputable def finAntidiagCancelEquiv (n : ℕ) :
    (finSeries n).pos ≃ (antidiagSeries n).pos :=
  reciprocalCancelEquiv finMulGeomCobordism geomMulOneMinusX n
    (isUnsigned_finSeries n) (isUnsigned_antidiagSeries n)

/-- Sanity check on cardinality: `(finSeries n).pos` and `(antidiagSeries n).pos` matched by
`finAntidiagCancelEquiv n` both have cardinality `n + 1`. -/
theorem card_finAntidiagCancelEquiv (n : ℕ) :
    Nat.card (finSeries n).pos = n + 1 ∧ Nat.card (antidiagSeries n).pos = n + 1 := by
  refine ⟨Nat.card_fin (n + 1), ?_⟩
  rw [← Nat.card_congr (finAntidiagCancelEquiv n)]
  exact Nat.card_fin (n + 1)

end Graded

end SignedSet

end Papers.arxiv_1907_09015

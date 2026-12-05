module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Pei, Yunhe Sheng, Rong Tang, Kaiming
   Zhao, "Actions of monoidal categories and representations of Cartan type Lie algebras",
   arXiv:1908.02549 (v3), https://arxiv.org/abs/1908.02549, DOI:
   https://doi.org/10.1017/S147474802200007X. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.CrossedHom
public import Papers.arxiv_1908_02549.WeakRepresentation

/-!
# Semidirect Lie–Rinehart Algebras, Scalar Extensions, and Flat Connection Crossed Homomorphisms

This module formalizes Example 2.3 (Section 2) and the second half of Section 3.1 of Y. Pei,
Y. Sheng, R. Tang, and K. Zhao, *Actions of monoidal categories and representations of Cartan type
Lie algebras* (`arXiv:1908.02549v3`), over arbitrary commutative rings `R` and `A`
(`[Algebra R A]`): actions of Lie–Rinehart algebras on Lie `A`-algebras, semidirect Lie–Rinehart
algebras `L ⋊_ρ G` and their fiber crossed homomorphisms, and scalar extension actions on
`A ⊗[R] g` (Def. 3.15, Prop. 3.16, Eq. (10)); Maurer–Cartan flat Lie-valued `1`-forms and flat
`(A, L)`-connections as crossed homomorphisms (Ex. 2.3); and `[Nontrivial R]` polynomial witnesses
(Note l. 595, Ex. 3.12, Def. 3.13, Def. 3.15, Eq. (10), Ex. 2.3). All declarations in this module
are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_02549.LieRinehartAlgebra.IsLieAction`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.LieAction`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.SemiDirect`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.SemiDirect.sndCrossedHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.scalarLieAction`
- `Papers.arxiv_1908_02549.LieRinehartAlgebra.IsFlatLieValuedForm`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.isFlatLieValuedForm_iff_isCrossedHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.flatLieValuedFormEquivCrossedHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.Connection.IsFlat.endLieAction`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.Connection.IsFlat.flatConnectionEquivCrossedHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.finsuppFlatConnectionEquivCrossedHom`
- `Papers.arxiv_1908_02549.LieRinehartAlgebra.anchor_polynomial_ne_zero`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.not_exists_weakHom_eq_zero_polynomial`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.not_isRep_adjoint_polynomial`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.exists_ne_zero_isFlatLieValuedForm_polynomial`

## Source correspondence

- Example 2.3 (ll. 422–434): `LieRinehartAlgebra.IsFlatLieValuedForm`,
  `LieRinehartAlgebra.isFlatLieValuedForm_iff_isCrossedHom`,
  `LieRinehartAlgebra.flatLieValuedFormEquivCrossedHom`,
  `LieRinehartAlgebra.Connection.IsFlat.endLieAction`,
  `LieRinehartAlgebra.Connection.IsFlat.isFlat_vadd_iff_isCrossedHom`,
  `LieRinehartAlgebra.Connection.IsFlat.flatConnectionEquivCrossedHom`,
  `LieRinehartAlgebra.finsuppFlatConnectionEquivCrossedHom`,
  `LieRinehartAlgebra.exists_crossedHom_not_isFlat_neg_vadd`.
- Definition 3.15, Proposition 3.16, Equation (10) (`\label{eq:actional}`,
  ll. 657–681, 707–715): `LieRinehartAlgebra.IsLieAction`, `LieRinehartAlgebra.LieAction`,
  `LieRinehartAlgebra.SemiDirect`, `LieRinehartAlgebra.SemiDirect.instLieRinehartAlgebra`,
  `LieRinehartAlgebra.SemiDirect.isCrossedHom_sndLinearR`,
  `LieRinehartAlgebra.SemiDirect.sndCrossedHom`, `LieRinehartAlgebra.scalarLieAction`.
- Note (l. 595), Example 3.12, Definition 3.13 polynomial witnesses (ll. 595, 636–646):
  `LieRinehartAlgebra.anchor_polynomial_ne_zero`,
  `LieRinehartAlgebra.not_exists_weakHom_eq_zero_polynomial`,
  `LieRinehartAlgebra.not_isRep_adjoint_polynomial`,
  `LieRinehartAlgebra.not_isLinearA_adjointWeakHom_polynomial`,
  `LieRinehartAlgebra.not_equivariant_smul_X_natural_polynomial`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02549

open scoped TensorProduct _root_.LieRinehartAlgebra

namespace LieRinehartAlgebra

/-! ### 1. Actions on Lie `A`-algebras, `SemiDirect`, and `scalarLieAction` -/

section LieActionAndSemiDirect
section LieActionDefs
variable (R A L G : Type*) [CommRing R] [CommRing A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRing G] [LieAlgebra R G] [LieAlgebra A G]
/-- Predicate for an **action of `(R, A, L)` on a Lie `A`-algebra `G`** by `R`-Lie derivations
satisfying left `A`-linearity and the anchor Leibniz rule. -/
def IsLieAction (ρ : L →ₗ⁅R⁆ LieDerivation R G G) : Prop :=
  (∀ (a : A) (x : L) (u : G), ρ (a • x) u = a • ρ x u) ∧
    ∀ (x : L) (a : A) (u : G), ρ x (a • u) = a • ρ x u + ⁅x, a⁆ • u
variable {R A L G} in
/-- Definitional unfolding of `LieRinehartAlgebra.IsLieAction`. -/
theorem isLieAction_def (ρ : L →ₗ⁅R⁆ LieDerivation R G G) :
    IsLieAction R A L G ρ ↔
      (∀ (a : A) (x : L) (u : G), ρ (a • x) u = a • ρ x u) ∧
        ∀ (x : L) (a : A) (u : G), ρ x (a • u) = a • ρ x u + ⁅x, a⁆ • u := Iff.rfl
/-- Bundled action of `(R, A, L)` on a Lie `A`-algebra `G` by `R`-Lie derivations. -/
structure LieAction extends toLieHom : L →ₗ⁅R⁆ LieDerivation R G G where
  /-- Left `A`-linearity `ρ (a • x) u = a • ρ x u`. -/
  map_smul_left' (a : A) (x : L) (u : G) : toLieHom (a • x) u = a • toLieHom x u
  /-- Anchor Leibniz rule `ρ x (a • u) = a • ρ x u + ⁅x, a⁆ • u`. -/
  leibniz_smul' (x : L) (a : A) (u : G) : toLieHom x (a • u) = a • toLieHom x u + ⁅x, a⁆ • u
end LieActionDefs

namespace LieAction
variable {R A L G : Type*} [CommRing R] [CommRing A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRing G] [LieAlgebra R G] [LieAlgebra A G]
instance instFunLike : FunLike (LieAction R A L G) L (LieDerivation R G G) where
  coe ρ := ρ.toLieHom
  coe_injective ρ₁ ρ₂ h := by cases ρ₁; cases ρ₂; congr; exact DFunLike.coe_injective h
instance instLinearMapClass : LinearMapClass (LieAction R A L G) R L (LieDerivation R G G) where
  map_add ρ := ρ.toLieHom.map_add'; map_smulₛₗ ρ := ρ.toLieHom.map_smul'
@[ext] theorem ext {ρ₁ ρ₂ : LieAction R A L G} (h : ∀ (x : L) (u : G), ρ₁ x u = ρ₂ x u) :
    ρ₁ = ρ₂ := DFunLike.ext ρ₁ ρ₂ fun x ↦ LieDerivation.ext (h x)
@[simp, grind =] theorem coe_toLieHom (ρ : LieAction R A L G) : ⇑ρ.toLieHom = ⇑ρ := rfl
@[simp, grind =] theorem map_lie (ρ : LieAction R A L G) (x y : L) : ρ ⁅x, y⁆ = ⁅ρ x, ρ y⁆ :=
  ρ.toLieHom.map_lie x y
@[simp, grind =] theorem map_smul_left (ρ : LieAction R A L G) (a : A) (x : L) (u : G) :
    ρ (a • x) u = a • ρ x u := ρ.map_smul_left' a x u
@[simp, grind =] theorem leibniz_smul (ρ : LieAction R A L G) (x : L) (a : A) (u : G) :
    ρ x (a • u) = a • ρ x u + ⁅x, a⁆ • u := ρ.leibniz_smul' x a u
/-- Every bundled `LieAction` satisfies `IsLieAction`. -/
theorem isLieAction (ρ : LieAction R A L G) : IsLieAction R A L G ρ.toLieHom :=
  ⟨ρ.map_smul_left', ρ.leibniz_smul'⟩
/-- Forget the Lie bracket on `G` to view `ρ : LieAction R A L G` as `WeakRep R A L G`. -/
def toWeakRep [Algebra R A] [LieRinehartRing A L] [LieRinehartAlgebra R A L]
    [IsScalarTower R A G] (ρ : LieAction R A L G) : WeakRep R A L G :=
  WeakRep.ofLinearEnd ⟨⟨fun x ↦ (ρ x).toLinearMap, fun _ _ ↦ by ext; simp⟩, fun _ _ ↦ by ext; simp⟩
    (fun x y u ↦ by change (ρ ⁅x, y⁆) u = (ρ x) ((ρ y) u) - (ρ y) ((ρ x) u); rw [ρ.map_lie]; rfl)
    ρ.leibniz_smul
@[simp, grind =] theorem toWeakRep_apply [Algebra R A] [LieRinehartRing A L]
    [LieRinehartAlgebra R A L] [IsScalarTower R A G] (ρ : LieAction R A L G) (x : L) (u : G) :
    ρ.toWeakRep x u = ρ x u := rfl
/-- `ρ.toWeakRep` is always a full `A`-linear representation of `(R, A, L)` on `G`. -/
theorem isRep_toWeakRep [Algebra R A] [LieRinehartRing A L] [LieRinehartAlgebra R A L]
    [IsScalarTower R A G] (ρ : LieAction R A L G) : ρ.toWeakRep.IsRep := ρ.map_smul_left
end LieAction

/-- Bundle `IsLieAction R A L G ρ` as `LieAction R A L G`. -/
def IsLieAction.toLieAction {R A L G : Type*} [CommRing R] [CommRing A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRing G] [LieAlgebra R G] [LieAlgebra A G] {ρ : L →ₗ⁅R⁆ LieDerivation R G G}
    (hρ : IsLieAction R A L G ρ) : LieAction R A L G := ⟨ρ, hρ.1, hρ.2⟩

/-- **Semidirect Lie–Rinehart algebra** `L ⋊_ρ G`, carried by pairs `⟨fst, snd⟩` in `L × G`. -/
@[ext] structure SemiDirect {R A L G : Type*} [CommRing R] [CommRing A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRing G] [LieAlgebra R G] [LieAlgebra A G] (ρ : LieAction R A L G) where
  /-- Component in `L`. -/
  fst : L
  /-- Component in `G`. -/
  snd : G

namespace SemiDirect
variable {R A L G : Type*} [CommRing R] [CommRing A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRing G] [LieAlgebra R G] [LieAlgebra A G] {ρ : LieAction R A L G}
/-- Plain equivalence `SemiDirect ρ ≃ G ⋊⁅ρ.toLieHom⁆ L` swapping `(x, u)` with `⟨u, x⟩`. -/
def toSemiDirectSumPlain (ρ : LieAction R A L G) : SemiDirect ρ ≃ (G ⋊⁅ρ.toLieHom⁆ L) :=
  ⟨fun z ↦ ⟨z.snd, z.fst⟩, fun z ↦ ⟨z.right, z.left⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instAddCommGroup : AddCommGroup (SemiDirect ρ) := (toSemiDirectSumPlain ρ).addCommGroup
instance instSMul {S : Type*} [SMul S L] [SMul S G] : SMul S (SemiDirect ρ) :=
  ⟨fun s z ↦ ⟨s • z.fst, s • z.snd⟩⟩
instance instModule {S : Type*} [Semiring S] [Module S L] [Module S G] : Module S (SemiDirect ρ) :=
  Function.Injective.module S ⟨⟨fun z ↦ (z.fst, z.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ SemiDirect.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) fun _ _ ↦ rfl
instance instIsScalarTower {S T : Type*} [SMul S T] [SMul S L] [SMul T L] [IsScalarTower S T L]
    [SMul S G] [SMul T G] [IsScalarTower S T G] : IsScalarTower S T (SemiDirect ρ) :=
  ⟨fun s t z ↦ SemiDirect.ext (smul_assoc s t z.fst) (smul_assoc s t z.snd)⟩
instance instBracket : Bracket (SemiDirect ρ) (SemiDirect ρ) where
  bracket z w := ⟨⁅z.fst, w.fst⁆, ρ z.fst w.snd - ρ w.fst z.snd + ⁅z.snd, w.snd⁆⟩
@[simp, grind =] theorem zero_eq_mk : (0 : SemiDirect ρ) = ⟨0, 0⟩ := rfl
@[simp, grind =] theorem add_eq_mk (z w : SemiDirect ρ) :
    z + w = ⟨z.fst + w.fst, z.snd + w.snd⟩ := rfl
@[simp, grind =] theorem sub_eq_mk (z w : SemiDirect ρ) :
    z - w = ⟨z.fst - w.fst, z.snd - w.snd⟩ := rfl
@[simp, grind =] theorem neg_eq_mk (z : SemiDirect ρ) : -z = ⟨-z.fst, -z.snd⟩ := rfl
@[simp, grind =] theorem smul_eq_mk {S : Type*} [SMul S L] [SMul S G] (s : S) (z : SemiDirect ρ) :
    s • z = ⟨s • z.fst, s • z.snd⟩ := rfl
@[simp, grind =] theorem lie_eq_mk (z w : SemiDirect ρ) :
    ⁅z, w⁆ = ⟨⁅z.fst, w.fst⁆, ρ z.fst w.snd - ρ w.fst z.snd + ⁅z.snd, w.snd⁆⟩ := rfl
/-- `toSemiDirectSumPlain` intertwines brackets with `LieAlgebra.SemiDirectSum`. -/
theorem toSemiDirectSumPlain_lie (z w : SemiDirect ρ) :
    toSemiDirectSumPlain ρ ⁅z, w⁆ = ⁅toSemiDirectSumPlain ρ z, toSemiDirectSumPlain ρ w⁆ := by
  ext
  · simp only [toSemiDirectSumPlain, Equiv.coe_fn_mk, lie_eq_mk,
      _root_.LieAlgebra.SemiDirectSum.lie_eq_mk, LieAction.coe_toLieHom]; abel
  · rfl
instance instLieRing : LieRing (SemiDirect ρ) where
  add_lie _ _ _ := SemiDirect.ext (by simp) (by simp; abel)
  lie_add _ _ _ := SemiDirect.ext (by simp) (by simp; abel)
  lie_self _ := (toSemiDirectSumPlain ρ).injective <| by
    rw [toSemiDirectSumPlain_lie, lie_self]; rfl
  leibniz_lie _ _ _ := (toSemiDirectSumPlain ρ).injective <| by
    have hadd (a b : SemiDirect ρ) :
        toSemiDirectSumPlain ρ (a + b) = toSemiDirectSumPlain ρ a + toSemiDirectSumPlain ρ b := rfl
    simp only [hadd, toSemiDirectSumPlain_lie]; exact leibniz_lie _ _ _
instance instLieAlgebra : LieAlgebra R (SemiDirect ρ) where
  lie_smul _ _ _ := by ext <;> simp [smul_sub, smul_add]
/-- Canonical Lie `R`-algebra equivalence `SemiDirect ρ ≃ₗ⁅R⁆ (G ⋊⁅ρ.toLieHom⁆ L)`. -/
def toSemiDirectSumLieEquiv (ρ : LieAction R A L G) : SemiDirect ρ ≃ₗ⁅R⁆ (G ⋊⁅ρ.toLieHom⁆ L) :=
  { toSemiDirectSumPlain ρ with
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    map_lie' := fun {z w} ↦ toSemiDirectSumPlain_lie z w }
@[simp, grind =] theorem toSemiDirectSumLieEquiv_apply (ρ : LieAction R A L G) (z : SemiDirect ρ) :
    toSemiDirectSumLieEquiv ρ z = ⟨z.snd, z.fst⟩ := rfl
@[simp, grind =] theorem toSemiDirectSumLieEquiv_symm_apply (ρ : LieAction R A L G)
    (z : G ⋊⁅ρ.toLieHom⁆ L) : (toSemiDirectSumLieEquiv ρ).symm z = ⟨z.right, z.left⟩ := rfl
instance instLieRingModule : LieRingModule (SemiDirect ρ) A where
  bracket z a := ⁅z.fst, a⁆; add_lie z w a := add_lie z.fst w.fst a
  lie_add z a b := lie_add z.fst a b; leibniz_lie z w a := leibniz_lie z.fst w.fst a
@[simp, grind =] theorem lie_base_apply (z : SemiDirect ρ) (a : A) : ⁅z, a⁆ = ⁅z.fst, a⁆ := rfl
instance instLieModule [Algebra R A] [LieModule R L A] : LieModule R (SemiDirect ρ) A where
  smul_lie r z a := smul_lie r z.fst a; lie_smul r z a := lie_smul r z.fst a
/-- **Semidirect Lie–Rinehart Ring**: `SemiDirect ρ` is a `LieRinehartRing` over `A`. -/
instance instLieRinehartRing [LieRinehartRing A L] : LieRinehartRing A (SemiDirect ρ) where
  lie_smul_eq_mul' a b z := _root_.LieRinehartRing.lie_smul_eq_mul a b z.fst
  leibniz_mul_right' z a b := _root_.LieRinehartRing.leibniz_mul_right z.fst a b
  leibniz_smul_right' z w a := SemiDirect.ext
    (_root_.LieRinehartRing.leibniz_smul_right z.fst w.fst a)
    (by simp only [smul_eq_mk, lie_eq_mk, ρ.leibniz_smul, ρ.map_smul_left, lie_smul, lie_base_apply,
          add_eq_mk, smul_add, smul_sub]; abel)
/-- **Semidirect Lie–Rinehart Algebra**: `SemiDirect ρ` is a `LieRinehartAlgebra R A` over
`(R, A)`. -/
instance instLieRinehartAlgebra [Algebra R A] [LieRinehartRing A L] [LieRinehartAlgebra R A L]
    [IsScalarTower R A G] : LieRinehartAlgebra R A (SemiDirect ρ) where
/-- Base-preserving Lie–Rinehart projection `SemiDirect ρ →ₗ⁅AlgHom.id R A⁆ L` (`⟨x, u⟩ ↦ x`). -/
def fstHom [Algebra R A] (ρ : LieAction R A L G) : SemiDirect ρ →ₗ⁅AlgHom.id R A⁆ L :=
  { toFun := fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    map_lie' := rfl, map_smul_apply' := fun _ _ ↦ rfl, apply_lie' := fun _ _ ↦ rfl }
@[simp, grind =] theorem fstHom_apply [Algebra R A] (ρ : LieAction R A L G) (z : SemiDirect ρ) :
    fstHom ρ z = z.fst := rfl
/-- Base-preserving Lie–Rinehart section `L →ₗ⁅AlgHom.id R A⁆ SemiDirect ρ` (`x ↦ ⟨x, 0⟩`). -/
def inlHom [Algebra R A] (ρ : LieAction R A L G) : L →ₗ⁅AlgHom.id R A⁆ SemiDirect ρ :=
  { toFun := fun x ↦ ⟨x, 0⟩, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp
    map_lie' := by simp, map_smul_apply' := fun _ _ ↦ by simp, apply_lie' := fun _ _ ↦ rfl }
@[simp, grind =] theorem inlHom_apply [Algebra R A] (ρ : LieAction R A L G) (x : L) :
    inlHom ρ x = ⟨x, 0⟩ := rfl
/-- Base-preserving Lie–Rinehart fiber inclusion `ZeroAnchor A G →ₗ⁅AlgHom.id R A⁆ SemiDirect ρ`. -/
def inrHom [Algebra R A] (ρ : LieAction R A L G) :
    ZeroAnchor A G →ₗ⁅AlgHom.id R A⁆ SemiDirect ρ :=
  { toFun := fun u ↦ ⟨0, u.ofLie⟩, map_add' := fun _ _ ↦ by simp
    map_smul' := fun _ _ ↦ SemiDirect.ext (smul_zero _).symm rfl, map_lie' := by simp
    map_smul_apply' := fun _ _ ↦ SemiDirect.ext (smul_zero _).symm rfl
    apply_lie' := fun _ _ ↦ by simp }
@[simp, grind =] theorem inrHom_apply [Algebra R A] (ρ : LieAction R A L G) (u : ZeroAnchor A G) :
    inrHom ρ u = ⟨0, u.ofLie⟩ := rfl
/-- `A`-linear fiber projection `SemiDirect ρ →ₗ[A] G` (`⟨x, u⟩ ↦ u`). -/
def sndLinear (ρ : LieAction R A L G) : SemiDirect ρ →ₗ[A] G :=
  ⟨⟨snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem sndLinear_apply (ρ : LieAction R A L G) (z : SemiDirect ρ) :
    sndLinear ρ z = z.snd := rfl
/-- `R`-linear fiber projection `SemiDirect ρ →ₗ[R] G` (`⟨x, u⟩ ↦ u`). -/
def sndLinearR (ρ : LieAction R A L G) : SemiDirect ρ →ₗ[R] G :=
  ⟨⟨snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem sndLinearR_apply (ρ : LieAction R A L G) (z : SemiDirect ρ) :
    sndLinearR ρ z = z.snd := rfl
/-- **Fiber Crossed Homomorphism**: `sndLinearR ρ : SemiDirect ρ →ₗ[R] G` is a crossed homomorphism
with respect to `ρ.toLieHom.comp (fstHom ρ).toLieHom`. -/
theorem isCrossedHom_sndLinearR [Algebra R A] (ρ : LieAction R A L G) :
    _root_.LieAlgebra.IsCrossedHom (ρ.toLieHom.comp (fstHom ρ).toLieHom) (sndLinearR ρ) :=
  _root_.LieAlgebra.isCrossedHom_def _ _ |>.mpr fun _ _ ↦ by simp
/-- `sndLinearR ρ` bundled as a `LieAlgebra.CrossedHom` on `SemiDirect ρ`. -/
def sndCrossedHom [Algebra R A] (ρ : LieAction R A L G) :
    _root_.LieAlgebra.CrossedHom (ρ.toLieHom.comp (fstHom ρ).toLieHom) :=
  (isCrossedHom_sndLinearR ρ).toCrossedHom
@[simp, grind =] theorem sndCrossedHom_apply [Algebra R A] (ρ : LieAction R A L G)
    (z : SemiDirect ρ) : sndCrossedHom ρ z = z.snd := rfl
end SemiDirect

section ScalarLieAction
variable (R A L g : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L] [LieRing g] [LieAlgebra R g]
/-- Lie derivation on `A ⊗[R] g` acting on scalars by `a ⊗ₜ u ↦ ⁅x, a⁆ ⊗ₜ u`. -/
def scalarLieDerivation (x : L) : LieDerivation R (A ⊗[R] g) (A ⊗[R] g) where
  __ := (LieModule.toEnd R L A x).rTensor g
  leibniz' {z₁ z₂} := by
    refine z₁.inductionOn (fun a u ↦ ?_) (fun _ _ ih₁ ih₂ ↦ ?_)
    · refine z₂.inductionOn (fun b v ↦ ?_) (fun _ _ ih₁ ih₂ ↦ ?_)
      · change ((LieModule.toEnd R L A x).rTensor g) ⁅a ⊗ₜ[R] u, b ⊗ₜ[R] v⁆ =
          ⁅a ⊗ₜ[R] u, ((LieModule.toEnd R L A x).rTensor g) (b ⊗ₜ[R] v)⁆ -
            ⁅b ⊗ₜ[R] v, ((LieModule.toEnd R L A x).rTensor g) (a ⊗ₜ[R] u)⁆
        simp only [_root_.LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.rTensor_tmul,
          LieModule.toEnd_apply_apply, _root_.LieRinehartRing.leibniz_mul_right, smul_eq_mul,
          TensorProduct.add_tmul]
        rw [← lie_skew u v, TensorProduct.tmul_neg, TensorProduct.tmul_neg, mul_comm b ⁅x, a⁆,
          sub_eq_add_neg]
      · simp only [lie_add, add_lie, map_add, ih₁, ih₂]; abel
    · simp only [add_lie, lie_add, map_add, ih₁, ih₂]; abel
@[simp, grind =] theorem scalarLieDerivation_tmul (x : L) (a : A) (u : g) :
    scalarLieDerivation R A L g x (a ⊗ₜ[R] u) = ⁅x, a⁆ ⊗ₜ[R] u := rfl
/-- Left `A`-linearity of `scalarLieDerivation`. -/
theorem scalarLieDerivation_smul_left (b : A) (x : L) (z : A ⊗[R] g) :
    scalarLieDerivation R A L g (b • x) z = b • scalarLieDerivation R A L g x z :=
  z.inductionOn
    (fun _ _ ↦ by
      simp [_root_.LieRinehartRing.lie_smul_eq_mul, TensorProduct.smul_tmul', smul_eq_mul])
    (fun _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, smul_add, ih₁, ih₂])
/-- Anchor Leibniz rule of `scalarLieDerivation` on `A ⊗[R] g`. -/
theorem scalarLieDerivation_leibniz_smul (x : L) (b : A) (z : A ⊗[R] g) :
    scalarLieDerivation R A L g x (b • z) =
      b • scalarLieDerivation R A L g x z + ⁅x, b⁆ • z :=
  z.inductionOn
    (fun a u ↦ by
      change scalarLieDerivation R A L g x ((b * a) ⊗ₜ[R] u) = _
      simp [_root_.LieRinehartRing.leibniz_mul_right, smul_eq_mul, TensorProduct.add_tmul,
        TensorProduct.smul_tmul'])
    (fun _ _ ih₁ ih₂ ↦ by rw [smul_add, map_add, map_add, smul_add, smul_add, ih₁, ih₂]; abel)
/-- **Scalar Extension Action**: canonical `LieAction R A L (A ⊗[R] g)` acting on pure tensors by
`scalarLieAction R A L g x (a ⊗ₜ u) = ⁅x, a⁆ ⊗ₜ u`. -/
def scalarLieAction : LieAction R A L (A ⊗[R] g) where
  toFun := scalarLieDerivation R A L g
  map_add' _ _ := LieDerivation.ext fun z ↦ z.inductionOn
    (fun _ _ ↦ by simp [add_lie, TensorProduct.add_tmul])
    (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂, LieDerivation.add_apply])
  map_smul' _ _ := LieDerivation.ext fun z ↦ z.inductionOn
    (fun _ _ ↦ by simp [smul_lie, TensorProduct.smul_tmul'])
    (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂, LieDerivation.smul_apply])
  map_lie' := LieDerivation.ext fun z ↦ z.inductionOn
    (fun _ _ ↦ by simp [lie_lie, TensorProduct.sub_tmul])
    (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂])
  map_smul_left' := scalarLieDerivation_smul_left R A L g
  leibniz_smul' := scalarLieDerivation_leibniz_smul R A L g
@[simp, grind =] theorem scalarLieAction_tmul (x : L) (a : A) (u : g) :
    scalarLieAction R A L g x (a ⊗ₜ[R] u) = ⁅x, a⁆ ⊗ₜ[R] u := rfl
end ScalarLieAction
end LieActionAndSemiDirect

/-! ### 2. Example 2.3: Flat Lie-valued `1`-forms, flat connections, and crossed homomorphisms -/

section FlatLieValuedForm
variable (R A L g : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L] [LieRing g] [LieAlgebra R g]
/-- Maurer–Cartan flatness predicate for an `R`-linear `(A ⊗[R] g)`-valued `1`-form
`ω : L →ₗ[R] A ⊗[R] g` on a Lie–Rinehart algebra `(R, A, L)`. -/
def IsFlatLieValuedForm (ω : L →ₗ[R] A ⊗[R] g) : Prop :=
  ∀ x y : L, scalarLieAction R A L g x (ω y) - scalarLieAction R A L g y (ω x) -
    ω ⁅x, y⁆ + ⁅ω x, ω y⁆ = 0
variable {R A L g}
/-- Definitional unfolding of `LieRinehartAlgebra.IsFlatLieValuedForm`. -/
theorem isFlatLieValuedForm_def (ω : L →ₗ[R] A ⊗[R] g) :
    IsFlatLieValuedForm R A L g ω ↔ ∀ x y : L,
      scalarLieAction R A L g x (ω y) - scalarLieAction R A L g y (ω x) -
        ω ⁅x, y⁆ + ⁅ω x, ω y⁆ = 0 := Iff.rfl
/-- The zero `1`-form `0 : L →ₗ[R] A ⊗[R] g` satisfies `IsFlatLieValuedForm`. -/
@[simp, grind .] theorem isFlatLieValuedForm_zero :
    IsFlatLieValuedForm R A L g (0 : L →ₗ[R] A ⊗[R] g) := fun _ _ ↦ by simp
/-- Maurer–Cartan flatness of `ω : L →ₗ[R] A ⊗[R] g` holds if and only if `ω` is a crossed
homomorphism with respect to `(scalarLieAction R A L g).toLieHom`. -/
theorem isFlatLieValuedForm_iff_isCrossedHom (ω : L →ₗ[R] A ⊗[R] g) :
    IsFlatLieValuedForm R A L g ω ↔
      _root_.LieAlgebra.IsCrossedHom (scalarLieAction R A L g).toLieHom ω := by
  rw [isFlatLieValuedForm_def, _root_.LieAlgebra.isCrossedHom_def]
  simp only [LieAction.coe_toLieHom]
  exact forall_congr' fun x ↦ forall_congr' fun y ↦
    ⟨fun h ↦ sub_eq_zero.mp (by rw [← neg_zero, ← h]; abel), fun h ↦ by rw [h]; abel⟩
variable (R A L g) in
/-- Equivalence between flat `(A ⊗[R] g)`-valued `1`-forms `ω : L →ₗ[R] A ⊗[R] g` and crossed
homomorphisms `LieAlgebra.CrossedHom (scalarLieAction R A L g).toLieHom`. -/
def flatLieValuedFormEquivCrossedHom :
    { ω : L →ₗ[R] A ⊗[R] g // IsFlatLieValuedForm R A L g ω } ≃
      _root_.LieAlgebra.CrossedHom (scalarLieAction R A L g).toLieHom :=
  ⟨fun ω ↦ ((isFlatLieValuedForm_iff_isCrossedHom ω.1).mp ω.2).toCrossedHom,
    fun H ↦ ⟨H.toLinearMap, (isFlatLieValuedForm_iff_isCrossedHom H.toLinearMap).mpr
      H.isCrossedHom⟩,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ _root_.LieAlgebra.CrossedHom.ext fun _ ↦ rfl⟩
@[simp, grind =] theorem flatLieValuedFormEquivCrossedHom_apply
    (ω : { ω : L →ₗ[R] A ⊗[R] g // IsFlatLieValuedForm R A L g ω }) (x : L) :
    flatLieValuedFormEquivCrossedHom R A L g ω x = ω.1 x := rfl
@[simp, grind =] theorem flatLieValuedFormEquivCrossedHom_symm_apply
    (H : _root_.LieAlgebra.CrossedHom (scalarLieAction R A L g).toLieHom) (x : L) :
    ((flatLieValuedFormEquivCrossedHom R A L g).symm H).1 x = H x := rfl
end FlatLieValuedForm

section FlatConnectionCrossedHom
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Connection
section EndLieAction
variable {R A L E : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
/-- Every `(A, L)`-connection `conn` on `E` acts on `Module.End A E` by `R`-Lie derivations. -/
def endLieDerivation (conn : _root_.LieRinehartAlgebra.Connection R A L E) (x : L) :
    LieDerivation R (Module.End A E) (Module.End A E) where
  __ := conn.endConnection x
  leibniz' {_ _} := by
    ext e; simp only [Ring.lie_def, Module.End.mul_eq_comp, LinearMap.sub_apply,
      LinearMap.comp_apply, _root_.LieRinehartAlgebra.Connection.endConnection_apply, map_sub]
    abel
@[simp, grind =] theorem endLieDerivation_apply
    (conn : _root_.LieRinehartAlgebra.Connection R A L E) (x : L)
    (T : Module.End A E) (e : E) : endLieDerivation conn x T e = conn x (T e) - T (conn x e) := rfl
/-- A flat `(A, L)`-connection `hconn : conn.IsFlat` induces `LieAction R A L (Module.End A E)`. -/
def IsFlat.endLieAction {conn : _root_.LieRinehartAlgebra.Connection R A L E}
    (hconn : conn.IsFlat) : LieAction R A L (Module.End A E) where
  toFun := endLieDerivation conn
  map_add' _ _ := LieDerivation.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [endLieDerivation_apply, LieDerivation.add_apply, LinearMap.add_apply, map_add]; abel
  map_smul' _ _ := LieDerivation.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [endLieDerivation_apply, LieDerivation.smul_apply, LinearMap.smul_apply,
      _root_.LieRinehartAlgebra.Connection.smul_apply, LinearMap.map_smul_of_tower, smul_sub,
      RingHom.id_apply]
  map_lie' {x y} := LieDerivation.ext fun T ↦
    (conn.endConnection.isFlat_iff_map_lie.mp hconn.endConnection) x y T
  map_smul_left' a x T := conn.endConnection.map_smul_left a x T
  leibniz_smul' x a T := (conn.endConnection.leibniz x a T).trans (add_comm _ _)
@[simp, grind =] theorem IsFlat.endLieAction_apply
    {conn : _root_.LieRinehartAlgebra.Connection R A L E} (hconn : conn.IsFlat)
    (x : L) (T : Module.End A E) (e : E) :
    IsFlat.endLieAction hconn x T e = conn x (T e) - T (conn x e) := rfl
end EndLieAction

section FlatCrossedHomEquiv
variable {R A L E : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
  [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
/-- Relative to `hconn : conn.IsFlat`, `Φ +ᵥ conn` (`Φ : L →ₗ[A] Module.End A E`) is flat iff
`Φ.restrictScalars R` is a crossed homomorphism for `IsFlat.endLieAction hconn`. -/
theorem IsFlat.isFlat_vadd_iff_isCrossedHom
    {conn : _root_.LieRinehartAlgebra.Connection R A L E} (hconn : conn.IsFlat)
    (Φ : L →ₗ[A] Module.End A E) :
    (Φ +ᵥ conn).IsFlat ↔
      _root_.LieAlgebra.IsCrossedHom (IsFlat.endLieAction hconn).toLieHom (Φ.restrictScalars R) :=
    by
  rw [_root_.LieRinehartAlgebra.Connection.isFlat_iff, _root_.LieAlgebra.isCrossedHom_def]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  rw [_root_.LieRinehartAlgebra.Connection.curvatureEnd_vadd, hconn x y, zero_add]
  change conn.endConnection x (Φ y) - conn.endConnection y (Φ x) - Φ ⁅x, y⁆ + ⁅Φ x, Φ y⁆ = 0 ↔
    Φ ⁅x, y⁆ = conn.endConnection x (Φ y) - conn.endConnection y (Φ x) + ⁅Φ x, Φ y⁆
  exact ⟨fun h ↦ sub_eq_zero.mp (by rw [← neg_zero, ← h]; abel), fun h ↦ by rw [h]; abel⟩
/-- **Flat Connections as Crossed Homomorphisms**: fixing `hconn : conn.IsFlat`, flat
`(A, L)`-connections on `E` correspond bijectively to `A`-linear crossed homomorphisms
`L →ₗ[A] Module.End A E`. -/
def IsFlat.flatConnectionEquivCrossedHom
    {conn : _root_.LieRinehartAlgebra.Connection R A L E} (hconn : conn.IsFlat) :
    { conn' : _root_.LieRinehartAlgebra.Connection R A L E // conn'.IsFlat } ≃
      { Φ : L →ₗ[A] Module.End A E //
        _root_.LieAlgebra.IsCrossedHom (IsFlat.endLieAction hconn).toLieHom
          (Φ.restrictScalars R) } :=
  ⟨fun conn' ↦ ⟨conn'.1 -ᵥ conn,
      (IsFlat.isFlat_vadd_iff_isCrossedHom hconn (conn'.1 -ᵥ conn)).mp <| by
        simpa only [_root_.LieRinehartAlgebra.Connection.vsub_vadd] using conn'.2⟩,
    fun Φ ↦ ⟨Φ.1 +ᵥ conn, (IsFlat.isFlat_vadd_iff_isCrossedHom hconn Φ.1).mpr Φ.2⟩,
    fun conn' ↦ Subtype.ext (_root_.LieRinehartAlgebra.Connection.vsub_vadd conn'.1 conn),
    fun Φ ↦ Subtype.ext (_root_.LieRinehartAlgebra.Connection.vadd_vsub Φ.1 conn)⟩
@[simp, grind =] theorem IsFlat.flatConnectionEquivCrossedHom_apply
    {conn : _root_.LieRinehartAlgebra.Connection R A L E} (hconn : conn.IsFlat)
    (conn' : { conn' : _root_.LieRinehartAlgebra.Connection R A L E // conn'.IsFlat })
    (x : L) (e : E) :
    (IsFlat.flatConnectionEquivCrossedHom hconn conn').1 x e = conn'.1 x e - conn x e := rfl
@[simp, grind =] theorem IsFlat.flatConnectionEquivCrossedHom_symm_apply
    {conn : _root_.LieRinehartAlgebra.Connection R A L E} (hconn : conn.IsFlat)
    (Φ : { Φ : L →ₗ[A] Module.End A E //
      _root_.LieAlgebra.IsCrossedHom (IsFlat.endLieAction hconn).toLieHom (Φ.restrictScalars R) })
    (x : L) (e : E) :
    ((IsFlat.flatConnectionEquivCrossedHom hconn).symm Φ).1 x e = Φ.1 x e + conn x e := rfl
end FlatCrossedHomEquiv
end Connection

/-- Specialization of `Connection.IsFlat.flatConnectionEquivCrossedHom` to free modules `ι →₀ A`. -/
noncomputable def finsuppFlatConnectionEquivCrossedHom (R A L ι : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] :
    { conn' : _root_.LieRinehartAlgebra.Connection R A L (ι →₀ A) // conn'.IsFlat } ≃
      { Φ : L →ₗ[A] Module.End A (ι →₀ A) //
        _root_.LieAlgebra.IsCrossedHom
          (Connection.IsFlat.endLieAction
            (_root_.LieRinehartAlgebra.Connection.isFlat_finsupp (R := R) (A := A) (L := L)
              ι)).toLieHom (Φ.restrictScalars R) } :=
  Connection.IsFlat.flatConnectionEquivCrossedHom
    (_root_.LieRinehartAlgebra.Connection.isFlat_finsupp ι)

/-- **Affine Connection Sign-Asymmetry Witness**: on `ZeroAnchor ℚ (Module.End ℚ (ℚ × ℚ))` and
`E = ℚ × ℚ` with trivial flat reference connection `conn₀ = 0`, `Φ ⟨T⟩ = T` is a crossed
homomorphism for `IsFlat.endLieAction h₀` so `(Φ +ᵥ conn₀).IsFlat`, whereas `((-Φ) +ᵥ conn₀)` is
**not** flat (separating `Φ +ᵥ conn₀` from `(-Φ) +ᵥ conn₀` on noncommutative endomorphism fibers).
-/
theorem exists_crossedHom_not_isFlat_neg_vadd :
    let conn₀ :
      _root_.LieRinehartAlgebra.Connection ℚ ℚ (ZeroAnchor ℚ (Module.End ℚ (ℚ × ℚ))) (ℚ × ℚ) :=
      ⟨0, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by rw [ZeroAnchor.lie_base_eq_zero]; simp⟩
    have h₀ : conn₀.IsFlat :=
      (_root_.LieRinehartAlgebra.Connection.isFlat_iff conn₀).mpr fun _ _ ↦
        LinearMap.ext fun _ ↦ by simp [conn₀]
    ∃ Φ : ZeroAnchor ℚ (Module.End ℚ (ℚ × ℚ)) →ₗ[ℚ] Module.End ℚ (ℚ × ℚ),
      _root_.LieAlgebra.IsCrossedHom (Connection.IsFlat.endLieAction h₀).toLieHom Φ ∧
        (Φ +ᵥ conn₀).IsFlat ∧ ¬ ((-Φ) +ᵥ conn₀).IsFlat := by
  intro conn₀ h₀
  let Φ : ZeroAnchor ℚ (Module.End ℚ (ℚ × ℚ)) →ₗ[ℚ] Module.End ℚ (ℚ × ℚ) :=
    (ZeroAnchor.lieEquiv (A := ℚ) (S := ℚ)).symm.toLinearMap
  have hcross : _root_.LieAlgebra.IsCrossedHom (Connection.IsFlat.endLieAction h₀).toLieHom Φ :=
    (_root_.LieAlgebra.isCrossedHom_def _ _).mpr fun _ _ ↦
      LinearMap.ext fun _ ↦ by simp [Φ, conn₀]
  refine ⟨Φ, hcross, (Connection.IsFlat.isFlat_vadd_iff_isCrossedHom h₀ Φ).mpr hcross,
    fun hneg ↦ ?_⟩
  let e₀₁ : ZeroAnchor ℚ (Module.End ℚ (ℚ × ℚ)) :=
    ⟨(LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)⟩
  let e₁₀ : ZeroAnchor ℚ (Module.End ℚ (ℚ × ℚ)) :=
    ⟨(LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)⟩
  have hcurv : (((-Φ) +ᵥ conn₀).curvatureEnd e₀₁ e₁₀ (1, 0)).1 = 0 :=
    congrArg (fun T : Module.End ℚ (ℚ × ℚ) ↦ (T (1, 0)).1)
      ((_root_.LieRinehartAlgebra.Connection.isFlat_iff ((-Φ) +ᵥ conn₀)).mp hneg e₀₁ e₁₀)
  have hcalc : (((-Φ) +ᵥ conn₀).curvatureEnd e₀₁ e₁₀ (1, 0)).1 = 2 := by
    simp [_root_.LieRinehartAlgebra.Connection.curvatureEnd_apply, Φ, conn₀, e₀₁, e₁₀,
      Ring.lie_def]
    norm_num
  exact absurd (hcurv.symm.trans hcalc) (by norm_num)
end FlatConnectionCrossedHom

/-! ### 3. `[Nontrivial R]` witnesses on `Polynomial R` -/

section PolynomialWitnesses
open scoped Polynomial
variable (R : Type*) [CommRing R] [Nontrivial R]
/-- Over `[Nontrivial R]`, the anchor of `Derivation R R[X] R[X]` is nonzero. -/
theorem anchor_polynomial_ne_zero :
    (_root_.LieRinehartAlgebra.anchor R R[X] (Derivation R R[X] R[X])).toLieHom ≠ 0 := by
  intro h0
  have hX := Derivation.congr_fun (LieHom.congr_fun h0 (Polynomial.derivative' (R := R))) .X
  simp only [_root_.LieRinehartAlgebra.anchor_apply, Derivation.bracket_eq_fun,
    Polynomial.derivative'_apply, Polynomial.derivative_X, zero_apply] at hX
  exact one_ne_zero hX
/-- Over `[Nontrivial R]`, `WeakHom R R[X] L L` for `L = Derivation R R[X] R[X]` contains no
identically-zero map. -/
theorem not_exists_weakHom_eq_zero_polynomial :
    ¬ ∃ f : WeakHom R R[X] (Derivation R R[X] R[X]) (Derivation R R[X] R[X]), ∀ D, f D = 0 :=
  not_exists_weakHom_eq_zero_of_anchor_ne_zero (anchor_polynomial_ne_zero R)
/-- For `A = R[X]` and `L = Derivation R R[X] R[X]`, `WeakRep.adjoint R A L` is not a full
(`A`-linear) representation. -/
theorem not_isRep_adjoint_polynomial : ¬ (WeakRep.adjoint R R[X] (Derivation R R[X] R[X])).IsRep :=
    fun hrep ↦ by
  let dX : Derivation R R[X] R[X] := Polynomial.derivative'
  have hval := Derivation.congr_fun (hrep .X dX dX) .X
  change (⁅(Polynomial.X : R[X]) • dX, dX⁆ : Derivation R R[X] R[X]) .X =
    ((Polynomial.X : R[X]) • ⁅dX, dX⁆ : Derivation R R[X] R[X]) .X at hval
  simp only [_root_.LieRinehartRing.smul_lie_left, lie_self, smul_zero, zero_sub, neg_apply,
    Derivation.bracket_eq_fun, dX, Polynomial.derivative'_apply, Polynomial.derivative_X,
    one_smul, zero_apply] at hval
  exact one_ne_zero (neg_eq_zero.mp hval)
/-- Over `[Nontrivial R]`, `(WeakRep.adjoint R R[X] (Derivation R R[X] R[X])).toWeakHom` is not
`R[X]`-linear. -/
theorem not_isLinearA_adjointWeakHom_polynomial :
    ¬ (WeakRep.adjoint R R[X] (Derivation R R[X] R[X])).toWeakHom.IsLinearA :=
  (WeakRep.isRep_iff_isLinearA _).not.mp (not_isRep_adjoint_polynomial R)
/-- Over `[Nontrivial R]`, scaling `LinearMap.id` on `WeakRep.natural` for `A = R[X]` by `X : R[X]`
breaks `L`-equivariance (`WRepCat` hom-sets are `R`-linear, not `A`-linear). -/
theorem not_equivariant_smul_X_natural_polynomial :
    ¬ ∀ (D : Derivation R R[X] R[X]) (p : R[X]),
      ((Polynomial.X : R[X]) • (LinearMap.id : Module.End R[X] R[X]))
        (WeakRep.natural R R[X] (Derivation R R[X] R[X]) D p) =
      WeakRep.natural R R[X] (Derivation R R[X] R[X]) D
        (((Polynomial.X : R[X]) • (LinearMap.id : Module.End R[X] R[X])) p) := fun heq ↦ by
  have h1 := heq Polynomial.derivative' 1
  change Polynomial.X * Polynomial.derivative 1 = Polynomial.derivative (Polynomial.X * 1) at h1
  simp only [Polynomial.derivative_one, mul_zero, mul_one, Polynomial.derivative_X] at h1
  exact zero_ne_one h1

section LieActionWitnesses
attribute [local instance 100] LieRing.ofAssociativeRing
/-- Over `[Nontrivial R]`, `scalarLieAction R R[X] (Derivation R R[X] R[X]) R` is nonzero. -/
theorem scalarLieAction_polynomial_ne_zero :
    (scalarLieAction R R[X] (Derivation R R[X] R[X]) R).toLieHom ≠ 0 := fun h0 ↦ by
  have hX := congrArg (fun D : LieDerivation R (R[X] ⊗[R] R) (R[X] ⊗[R] R) ↦
    TensorProduct.rid R R[X] (D (.X ⊗ₜ[R] (1 : R)))) (LieHom.congr_fun h0 Polynomial.derivative')
  simp only [LieAction.coe_toLieHom, scalarLieAction_tmul, Derivation.bracket_eq_fun,
    Polynomial.derivative'_apply, Polynomial.derivative_X, TensorProduct.rid_tmul, one_smul,
    zero_apply, LieDerivation.zero_apply, map_zero] at hX
  exact one_ne_zero hX
/-- Over `[Nontrivial R]`, `0 : L →ₗ⁅R⁆ LieDerivation R (R[X] ⊗[R] R) (R[X] ⊗[R] R)` on
`L = Derivation R R[X] R[X]` is **not** a `LieAction`. -/
theorem not_isLieAction_zero_polynomial :
    ¬ IsLieAction R R[X] (Derivation R R[X] R[X]) (R[X] ⊗[R] R) 0 := by
  rw [isLieAction_def]; rintro ⟨_, hleib⟩
  have hX := congrArg (TensorProduct.rid R R[X])
    (hleib Polynomial.derivative' .X (1 ⊗ₜ[R] (1 : R)))
  simp only [zero_apply, LieDerivation.zero_apply, smul_zero, zero_add, Derivation.bracket_eq_fun,
    Polynomial.derivative'_apply, Polynomial.derivative_X, one_smul, map_zero,
    TensorProduct.rid_tmul] at hX
  exact zero_ne_one hX
/-- Over `[Nontrivial R]`, `D ↦ D X ⊗ₜ 1` is a nonzero flat `(R[X] ⊗[R] R)`-valued `1`-form on
`Derivation R R[X] R[X]`. -/
theorem exists_ne_zero_isFlatLieValuedForm_polynomial :
    ∃ ω : Derivation R R[X] R[X] →ₗ[R] R[X] ⊗[R] R,
      ω ≠ 0 ∧ IsFlatLieValuedForm R R[X] (Derivation R R[X] R[X]) R ω := by
  let evX : Derivation R R[X] R[X] →ₗ[R] R[X] :=
    ⟨⟨fun D ↦ D .X, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  refine ⟨(TensorProduct.rid R R[X]).symm.toLinearMap.comp evX, fun h0 ↦ one_ne_zero (α := R) ?_,
    (isFlatLieValuedForm_iff_isCrossedHom _).mpr ((_root_.LieAlgebra.isCrossedHom_def _ _).mpr
      fun D₁ D₂ ↦ ?_)⟩
  · simpa [evX] using congrArg (fun p : R[X] ↦ p.coeff 0)
      (congrArg (TensorProduct.rid R R[X]) (LinearMap.congr_fun h0 Polynomial.derivative'))
  · simp [evX, Derivation.commutator_apply, TensorProduct.sub_tmul,
      _root_.LieAlgebra.ExtendScalars.bracket_tmul]
/-- Over `[Nontrivial R]`, `D ↦ C ((D X).coeff 0) ⊗ₜ 1` is a non-flat `(R[X] ⊗[R] R)`-valued
`1`-form on `Derivation R R[X] R[X]`. -/
theorem exists_not_isFlatLieValuedForm_polynomial :
    ∃ ω : Derivation R R[X] R[X] →ₗ[R] R[X] ⊗[R] R,
      ¬ IsFlatLieValuedForm R R[X] (Derivation R R[X] R[X]) R ω := by
  let evX : Derivation R R[X] R[X] →ₗ[R] R[X] := ⟨⟨fun D ↦ D .X, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let ω := (TensorProduct.rid R R[X]).symm.toLinearMap.comp
    ((Algebra.linearMap R R[X]).comp ((Polynomial.lcoeff R 0).comp evX))
  refine ⟨ω, fun hflat ↦ ?_⟩
  have h := congrArg (fun p : R[X] ↦ p.coeff 0) (congrArg (TensorProduct.rid R R[X])
    ((_root_.LieAlgebra.isCrossedHom_def _ _).mp ((isFlatLieValuedForm_iff_isCrossedHom ω).mp hflat)
      Polynomial.derivative' ((Polynomial.X : R[X]) • Polynomial.derivative')))
  simp [ω, evX, Polynomial.algebraMap_eq] at h
end LieActionWitnesses
end PolynomialWitnesses

end LieRinehartAlgebra
end Papers.arxiv_1908_02549

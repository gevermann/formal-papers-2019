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

public import Papers.arxiv_1908_02549.WeakRepresentation

/-!
# Leibniz Pairs, Admissible Representations, and Action Lie–Rinehart Equivalences

This module formalizes the first half of Section 3.3 of Y. Pei, Y. Sheng, R. Tang, and K. Zhao,
*Actions of monoidal categories and representations of Cartan type Lie algebras*
(`arXiv:1908.02549v3`), over arbitrary commutative rings `R` and `A` (`[Algebra R A]`): Leibniz
pairs `β : S →ₗ⁅R⁆ Derivation R A A`, admissible representations (`IsAdmissibleRep`,
`AdmissibleRep`, and the category `ARepCat`), the square-zero extension characterization
(`isAdmissibleRep_iff_trivSqZeroExt_leibnizPair`, `SemiDirectAbelian`,
`trivSqZeroExtLeibnizPair`), and the category equivalences `WRepCat ≌ ARepCat`
(`wRepCatEquivARepCat`) and `ARepCat ≌ RepCat (Action A β)` (`aRepCatEquivRepCatAction`). All
declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_02549.LeibnizPair.IsAdmissibleRep`,
  `Papers.arxiv_1908_02549.LeibnizPair.AdmissibleRep`,
  `Papers.arxiv_1908_02549.LeibnizPair.AdmissibleRep.natural`,
  `Papers.arxiv_1908_02549.LeibnizPair.AdmissibleRep.Hom`,
  `Papers.arxiv_1908_02549.LeibnizPair.AdmissibleRep.Equiv`,
  `Papers.arxiv_1908_02549.LeibnizPair.ARepCat`,
  `Papers.arxiv_1908_02549.LeibnizPair.ARepCat.forgetToModuleA`,
  `Papers.arxiv_1908_02549.LeibnizPair.ARepCat.forgetToLieMod`
- `Papers.arxiv_1908_02549.LeibnizPair.semiDirectAbelianBracket`,
  `Papers.arxiv_1908_02549.LeibnizPair.trivSqZeroExtAnchorLinear`,
  `Papers.arxiv_1908_02549.LeibnizPair.isAdmissibleRep_iff_trivSqZeroExt_leibnizPair`,
  `Papers.arxiv_1908_02549.LeibnizPair.SemiDirectAbelian`,
  `Papers.arxiv_1908_02549.LeibnizPair.AdmissibleRep.trivSqZeroExtLeibnizPair`
- `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.toAdmissibleRep`,
  `Papers.arxiv_1908_02549.LeibnizPair.AdmissibleRep.toWeakRep`,
  `Papers.arxiv_1908_02549.LeibnizPair.wRepCatToARepCat`,
  `Papers.arxiv_1908_02549.LeibnizPair.aRepCatToWRepCat`,
  `Papers.arxiv_1908_02549.LeibnizPair.wRepCatEquivARepCat`
- `Papers.arxiv_1908_02549.LeibnizPair.AdmissibleRep.toActionRep`,
  `Papers.arxiv_1908_02549.LeibnizPair.AdmissibleRep.isRep_toActionRep`,
  `Papers.arxiv_1908_02549.LeibnizPair.AdmissibleRep.ofActionRep`,
  `Papers.arxiv_1908_02549.LeibnizPair.AdmissibleRep.equivActionRep`,
  `Papers.arxiv_1908_02549.LeibnizPair.aRepCatToRepCatAction`,
  `Papers.arxiv_1908_02549.LeibnizPair.repCatActionToARepCat`,
  `Papers.arxiv_1908_02549.LeibnizPair.aRepCatEquivRepCatAction`

## Source correspondence

- Definitions 3.29–3.31, Equation (17) (`\label{eq:conanchor}`, ll. 971–985):
  `LeibnizPair.IsAdmissibleRep`, `LeibnizPair.AdmissibleRep`, `LeibnizPair.AdmissibleRep.Hom`,
  `LeibnizPair.AdmissibleRep.Equiv`, `LeibnizPair.ARepCat`.
- Lemma 3.32 (ll. 988–993): `LeibnizPair.isAdmissibleRep_iff_trivSqZeroExt_leibnizPair`,
  `LeibnizPair.SemiDirectAbelian`, `LeibnizPair.AdmissibleRep.trivSqZeroExtLeibnizPair`.
- `WRep(L) ≃ ARep(L)` (ll. 995–999): `LeibnizPair.wRepCatToARepCat`,
  `LeibnizPair.aRepCatToWRepCat`, `LeibnizPair.wRepCatEquivARepCat`.
- Proposition 3.33 (`\label{pro:constructionbarrho}`) & Remark 3.34 (`\label{rmk:equi}`,
  `ARep(S) ≃ Rep(S ⊗ A)`, ll. 1001–1041): `LeibnizPair.AdmissibleRep.toActionRep`,
  `LeibnizPair.AdmissibleRep.isRep_toActionRep`, `LeibnizPair.AdmissibleRep.ofActionRep`,
  `LeibnizPair.aRepCatEquivRepCatAction`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02549

universe w r u v

open CategoryTheory
open scoped TensorProduct _root_.LieRinehartAlgebra

/-! ### 1. Admissible representations of Leibniz pairs and `ARepCat` -/

namespace LeibnizPair
section AdmissibleRepPredicate
variable {R A S M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing S] [LieAlgebra R S] [AddCommGroup M] [Module R M] [Module A M]
/-- `ρ : S →ₗ[R] Module.End R M` defines an admissible representation of `β` iff it preserves Lie
brackets and satisfies `ρ x (a • m) = a • ρ x m + β x a • m`. -/
def IsAdmissibleRep (β : S →ₗ⁅R⁆ Derivation R A A) (ρ : S →ₗ[R] Module.End R M) : Prop :=
  (∀ (x y : S) (m : M), ρ ⁅x, y⁆ m = ρ x (ρ y m) - ρ y (ρ x m)) ∧
    ∀ (x : S) (a : A) (m : M), ρ x (a • m) = a • ρ x m + β x a • m
/-- Definitional unfolding of `LeibnizPair.IsAdmissibleRep`. -/
theorem isAdmissibleRep_def (β : S →ₗ⁅R⁆ Derivation R A A) (ρ : S →ₗ[R] Module.End R M) :
    IsAdmissibleRep β ρ ↔
      (∀ (x y : S) (m : M), ρ ⁅x, y⁆ m = ρ x (ρ y m) - ρ y (ρ x m)) ∧
        ∀ (x : S) (a : A) (m : M), ρ x (a • m) = a • ρ x m + β x a • m := Iff.rfl
end AdmissibleRepPredicate

section AdmissibleRepDefs
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing S] [LieAlgebra R S]
/-- An admissible representation of `β : S →ₗ⁅R⁆ Derivation R A A` on an `(R, A)`-module `M`. -/
structure AdmissibleRep (β : S →ₗ⁅R⁆ Derivation R A A) (M : Type*)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] where
  /-- Underlying Lie `R`-algebra homomorphism `S →ₗ⁅R⁆ Module.End R M`. -/
  toLieHom : S →ₗ⁅R⁆ Module.End R M
  /-- Leibniz rule `toLieHom x (a • m) = a • toLieHom x m + β x a • m`. -/
  leibniz' (x : S) (a : A) (m : M) : toLieHom x (a • m) = a • toLieHom x m + β x a • m
namespace AdmissibleRep
section Basic
variable {β : S →ₗ⁅R⁆ Derivation R A A} {M : Type*}
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
instance instCoeToLieHom : CoeOut (AdmissibleRep β M) (S →ₗ⁅R⁆ Module.End R M) := ⟨toLieHom⟩
instance instFunLike : FunLike (AdmissibleRep β M) S (Module.End R M) where
  coe ρ := ρ.toLieHom
  coe_injective ρ₁ ρ₂ h := by cases ρ₁; cases ρ₂; congr; exact DFunLike.coe_injective h
instance instLinearMapClass : LinearMapClass (AdmissibleRep β M) R S (Module.End R M) where
  map_add ρ := ρ.toLieHom.map_add'; map_smulₛₗ ρ := ρ.toLieHom.map_smul'
@[simp, grind =] theorem coe_mk (f : S →ₗ⁅R⁆ Module.End R M) (hf) :
    ⇑(⟨f, hf⟩ : AdmissibleRep β M) = ⇑f := rfl
@[simp, grind =] theorem coe_toLieHom (ρ : AdmissibleRep β M) : ⇑ρ.toLieHom = ⇑ρ := rfl
@[ext] theorem ext {ρ₁ ρ₂ : AdmissibleRep β M} (h : ∀ (x : S) (m : M), ρ₁ x m = ρ₂ x m) :
    ρ₁ = ρ₂ := DFunLike.ext ρ₁ ρ₂ fun x ↦ LinearMap.ext (h x)
@[simp, grind =] theorem map_lie (ρ : AdmissibleRep β M) (x y : S) : ρ ⁅x, y⁆ = ⁅ρ x, ρ y⁆ :=
  ρ.toLieHom.map_lie x y
/-- Commutator formula `ρ ⁅x, y⁆ m = ρ x (ρ y m) - ρ y (ρ x m)`. -/
@[grind =] theorem map_lie_apply (ρ : AdmissibleRep β M) (x y : S) (m : M) :
    ρ ⁅x, y⁆ m = ρ x (ρ y m) - ρ y (ρ x m) := by rw [ρ.map_lie]; rfl
@[simp, grind =] theorem leibniz (ρ : AdmissibleRep β M) (x : S) (a : A) (m : M) :
    ρ x (a • m) = a • ρ x m + β x a • m := ρ.leibniz' x a m
/-- Every bundled `AdmissibleRep β M` satisfies `IsAdmissibleRep β ρ.toLieHom.toLinearMap`. -/
theorem isAdmissibleRep (ρ : AdmissibleRep β M) :
    IsAdmissibleRep β ρ.toLieHom.toLinearMap := ⟨ρ.map_lie_apply, ρ.leibniz⟩
/-- Underlying `LieRingModule S M` induced by `ρ : AdmissibleRep β M`. -/
@[reducible] def toLieRingModule (ρ : AdmissibleRep β M) : LieRingModule S M where
  bracket x m := ρ x m; add_lie _ _ _ := by simp
  lie_add x m₁ m₂ := (ρ x).map_add m₁ m₂
  leibniz_lie x y m := by rw [ρ.map_lie_apply, sub_add_cancel]
/-- `LieModule R S M` compatibility for `ρ.toLieRingModule`. -/
theorem toLieModule (ρ : AdmissibleRep β M) : let _ := ρ.toLieRingModule; LieModule R S M :=
  let _ := ρ.toLieRingModule
  { smul_lie := fun r x m ↦ by change ρ (r • x) m = r • ρ x m; simp
    lie_smul := fun r x m ↦ (ρ x).map_smul r m }
/-- View `ρ : AdmissibleRep β M` as a Lie `R`-algebra hom into `AtiyahDerivation R A M`. -/
def toAtiyahLieHom (ρ : AdmissibleRep β M) : S →ₗ⁅R⁆ AtiyahDerivation R A M where
  toFun x := ⟨ρ x, β x, ρ.leibniz x⟩
  map_add' _ _ := AtiyahDerivation.ext (fun _ ↦ by simp) (fun _ ↦ by simp)
  map_smul' _ _ := AtiyahDerivation.ext (fun _ ↦ by simp) (fun _ ↦ by simp [Algebra.smul_def])
  map_lie' {x y} := AtiyahDerivation.ext (ρ.map_lie_apply x y)
    (fun a ↦ Derivation.congr_fun (β.map_lie x y) a)
@[simp, grind =] theorem toAtiyahLieHom_apply (ρ : AdmissibleRep β M) (x : S) (m : M) :
    ρ.toAtiyahLieHom x m = ρ x m := rfl
@[simp, grind =] theorem toAtiyahLieHom_symbol (ρ : AdmissibleRep β M) (x : S) :
    (ρ.toAtiyahLieHom x).symbol = β x := rfl
/-- Pull back `ρ : AdmissibleRep β' M` along `f : S →ₗ⁅R⁆ S'` satisfying `β'.comp f = β`. -/
def compLieHom {S' : Type*} [LieRing S'] [LieAlgebra R S'] {β' : S' →ₗ⁅R⁆ Derivation R A A}
    (ρ : AdmissibleRep β' M) (f : S →ₗ⁅R⁆ S') (hβ : β'.comp f = β) : AdmissibleRep β M where
  toLieHom := ρ.toLieHom.comp f
  leibniz' x a m := by
    change ρ (f x) (a • m) = a • ρ (f x) m + β x a • m; rw [← hβ]; exact ρ.leibniz (f x) a m
@[simp, grind =] theorem compLieHom_apply {S' : Type*} [LieRing S'] [LieAlgebra R S']
    {β' : S' →ₗ⁅R⁆ Derivation R A A} (ρ : AdmissibleRep β' M) (f : S →ₗ⁅R⁆ S')
    (hβ : β'.comp f = β) (x : S) (m : M) : ρ.compLieHom f hβ x m = ρ (f x) m := rfl
end Basic
/-- Natural admissible representation `(A; β)` of `β : S →ₗ⁅R⁆ Derivation R A A` on `A`. -/
def natural (β : S →ₗ⁅R⁆ Derivation R A A) : AdmissibleRep β A where
  toLieHom :=
    { toFun := fun x ↦ (β x).toLinearMap
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_lie' := fun {x y} ↦ LinearMap.ext fun a ↦ by
        change β ⁅x, y⁆ a = β x (β y a) - β y (β x a); rw [β.map_lie, Derivation.commutator_apply] }
  leibniz' x a b := by
    change β x (a * b) = a * β x b + β x a * b
    rw [(β x).leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
@[simp, grind =] theorem natural_apply (β : S →ₗ⁅R⁆ Derivation R A A) (x : S) (a : A) :
    natural β x a = β x a := rfl
end AdmissibleRep
/-- Bundle `hρ : IsAdmissibleRep β ρ` into `AdmissibleRep β M`. -/
def IsAdmissibleRep.toAdmissibleRep {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] {β : S →ₗ⁅R⁆ Derivation R A A} {ρ : S →ₗ[R] Module.End R M}
    (hρ : IsAdmissibleRep β ρ) : AdmissibleRep β M where
  toLieHom := { __ := ρ, map_lie' := fun {x y} ↦ LinearMap.ext (hρ.1 x y) }; leibniz' := hρ.2
@[simp, grind =] theorem IsAdmissibleRep.toAdmissibleRep_apply {M : Type*} [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M] {β : S →ₗ⁅R⁆ Derivation R A A}
    {ρ : S →ₗ[R] Module.End R M} (hρ : IsAdmissibleRep β ρ) (x : S) (m : M) :
    hρ.toAdmissibleRep x m = ρ x m := rfl
end AdmissibleRepDefs

namespace AdmissibleRep
section MorphismsAndEquivs
variable {R A S M M' M'' : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing S] [LieAlgebra R S] {β : S →ₗ⁅R⁆ Derivation R A A}
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  [AddCommGroup M''] [Module R M''] [Module A M''] [IsScalarTower R A M'']
/-- Bundled homomorphism `(M; ρ) → (M'; ρ')` of admissible representations of `(A, S, β)`. -/
structure Hom (ρ : AdmissibleRep β M) (ρ' : AdmissibleRep β M') extends
    toLinearMap : M →ₗ[A] M' where
  /-- Equivariance `toLinearMap (ρ x m) = ρ' x (toLinearMap m)`. -/
  map_rep' (x : S) (m : M) : toLinearMap (ρ x m) = ρ' x (toLinearMap m)
namespace Hom
variable {ρ : AdmissibleRep β M} {ρ' : AdmissibleRep β M'} {ρ'' : AdmissibleRep β M''}
instance instFunLike : FunLike (Hom ρ ρ') M M' where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
instance instLinearMapClass : LinearMapClass (Hom ρ ρ') A M M' where
  map_add f := f.toLinearMap.map_add'; map_smulₛₗ f := f.toLinearMap.map_smul'
@[ext] theorem ext {f g : Hom ρ ρ'} (h : ∀ m : M, f m = g m) : f = g := DFunLike.ext f g h
@[simp, grind =] theorem coe_mk (f : M →ₗ[A] M') (hf) : ⇑(⟨f, hf⟩ : Hom ρ ρ') = ⇑f := rfl
@[simp, grind =] theorem coe_toLinearMap (f : Hom ρ ρ') : ⇑f.toLinearMap = ⇑f := rfl
@[simp, grind =] theorem map_rep (f : Hom ρ ρ') (x : S) (m : M) : f (ρ x m) = ρ' x (f m) :=
  f.map_rep' x m
/-- Identity morphism on `ρ`. -/
protected def id (ρ : AdmissibleRep β M) : Hom ρ ρ := ⟨LinearMap.id, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem id_apply (ρ : AdmissibleRep β M) (m : M) : Hom.id ρ m = m := rfl
/-- Composition of morphisms of admissible representations. -/
protected def comp (g : Hom ρ' ρ'') (f : Hom ρ ρ') : Hom ρ ρ'' :=
  ⟨g.toLinearMap.comp f.toLinearMap, fun x m ↦ by
    change g (f (ρ x m)) = ρ'' x (g (f m)); rw [f.map_rep, g.map_rep]⟩
@[simp, grind =] theorem comp_apply (g : Hom ρ' ρ'') (f : Hom ρ ρ') (m : M) :
    (g.comp f) m = g (f m) := rfl
/-- `R`-submodule of `S`-equivariant `A`-linear maps in `M →ₗ[A] M'`. -/
def equivariantSubmodule (ρ : AdmissibleRep β M) (ρ' : AdmissibleRep β M') :
    Submodule R (M →ₗ[A] M') where
  carrier := { f | ∀ (x : S) (m : M), f (ρ x m) = ρ' x (f m) }; zero_mem' _ _ := by simp
  add_mem' {f g} hf hg x m := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hf, hg, (ρ' x).map_add]
  smul_mem' r {f} hf x m := by rw [LinearMap.smul_apply, LinearMap.smul_apply, hf, (ρ' x).map_smul]
/-- Plain equivalence `Hom ρ ρ' ≃ equivariantSubmodule ρ ρ'`. -/
def toSubmoduleEquiv (ρ : AdmissibleRep β M) (ρ' : AdmissibleRep β M') :
    Hom ρ ρ' ≃ equivariantSubmodule ρ ρ' :=
  ⟨fun f ↦ ⟨f.toLinearMap, f.map_rep'⟩, fun f ↦ ⟨f.1, f.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instAddCommGroup : AddCommGroup (Hom ρ ρ') := (toSubmoduleEquiv ρ ρ').addCommGroup
instance instModuleR : Module R (Hom ρ ρ') :=
  AddEquiv.module R ⟨toSubmoduleEquiv ρ ρ', fun _ _ ↦ rfl⟩
@[simp, grind =] theorem zero_apply (m : M) : (0 : Hom ρ ρ') m = 0 := rfl
@[simp, grind =] theorem add_apply (f g : Hom ρ ρ') (m : M) : (f + g) m = f m + g m := rfl
@[simp, grind =] theorem sub_apply (f g : Hom ρ ρ') (m : M) : (f - g) m = f m - g m := rfl
@[simp, grind =] theorem neg_apply (f : Hom ρ ρ') (m : M) : (-f) m = -f m := rfl
@[simp, grind =] theorem smul_apply (r : R) (f : Hom ρ ρ') (m : M) : (r • f) m = r • f m := rfl
end Hom
/-- Bundled equivariant `A`-linear equivalence `(M; ρ) ≃ (M'; ρ')` of admissible reps. -/
structure Equiv (ρ : AdmissibleRep β M) (ρ' : AdmissibleRep β M') extends
    toLinearEquiv : M ≃ₗ[A] M' where
  /-- Equivariance `toLinearEquiv (ρ x m) = ρ' x (toLinearEquiv m)`. -/
  map_rep' (x : S) (m : M) : toLinearEquiv (ρ x m) = ρ' x (toLinearEquiv m)
namespace Equiv
variable {ρ : AdmissibleRep β M} {ρ' : AdmissibleRep β M'} {ρ'' : AdmissibleRep β M''}
instance instEquivLike : EquivLike (Equiv ρ ρ') M M' where
  coe e := e.toLinearEquiv; inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv; right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h)
instance instLinearEquivClass : LinearEquivClass (Equiv ρ ρ') A M M' where
  map_add e := e.toLinearEquiv.map_add'; map_smulₛₗ e := e.toLinearEquiv.map_smul'
@[ext] theorem ext {e₁ e₂ : Equiv ρ ρ'} (h : ∀ m : M, e₁ m = e₂ m) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
@[simp, grind =] theorem map_rep (e : Equiv ρ ρ') (x : S) (m : M) : e (ρ x m) = ρ' x (e m) :=
  e.map_rep' x m
/-- Forgetful conversion from `AdmissibleRep.Equiv` to `AdmissibleRep.Hom`. -/
def toHom (e : Equiv ρ ρ') : Hom ρ ρ' := ⟨e.toLinearEquiv.toLinearMap, e.map_rep'⟩
@[simp, grind =] theorem toHom_apply (e : Equiv ρ ρ') (m : M) : e.toHom m = e m := rfl
/-- Reflexive equivalence on `ρ`. -/
def refl (ρ : AdmissibleRep β M) : Equiv ρ ρ := ⟨LinearEquiv.refl A M, fun _ _ ↦ rfl⟩
/-- Inverse equivalence of `e : Equiv ρ ρ'`. -/
@[symm] def symm (e : Equiv ρ ρ') : Equiv ρ' ρ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_rep' x m' := e.toLinearEquiv.injective <| by
    have h := e.map_rep x (e.toLinearEquiv.symm m')
    change e (e.toLinearEquiv.symm (ρ' x m')) = e (ρ x (e.toLinearEquiv.symm m'))
    rw [h]; exact (e.toLinearEquiv.apply_symm_apply _).trans
      (congrArg (ρ' x) (e.toLinearEquiv.apply_symm_apply m')).symm
@[simp, grind =] theorem symm_apply_apply (e : Equiv ρ ρ') (m : M) : e.symm (e m) = m :=
  e.toLinearEquiv.symm_apply_apply m
@[simp, grind =] theorem apply_symm_apply (e : Equiv ρ ρ') (m' : M') : e (e.symm m') = m' :=
  e.toLinearEquiv.apply_symm_apply m'
/-- Composition of equivalences of admissible representations. -/
@[trans] def trans (e₁ : Equiv ρ ρ') (e₂ : Equiv ρ' ρ'') : Equiv ρ ρ'' :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun x m ↦ by
    change e₂ (e₁ (ρ x m)) = ρ'' x (e₂ (e₁ m)); rw [e₁.map_rep, e₂.map_rep]⟩
/-- Upgrade a bijective `AdmissibleRep.Hom ρ ρ'` to `AdmissibleRep.Equiv ρ ρ'`. -/
noncomputable def ofBijective (f : Hom ρ ρ') (hf : Function.Bijective f) : Equiv ρ ρ' :=
  ⟨LinearEquiv.ofBijective f.toLinearMap hf, f.map_rep'⟩
@[simp, grind =] theorem ofBijective_apply (f : Hom ρ ρ') (hf : Function.Bijective f) (m : M) :
    ofBijective f hf m = f m := rfl
end Equiv
end MorphismsAndEquivs
end AdmissibleRep

/-- Bundled category `ARep_R(S)` of admissible representations of `β : S →ₗ⁅R⁆ Derivation R A A`. -/
structure ARepCat {R : Type r} {A : Type u} {S : Type v} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing S] [LieAlgebra R S] (β : S →ₗ⁅R⁆ Derivation R A A) : Type (max (w + 1) r u v) where
  /-- Underlying `Type w` module carrier. -/
  carrier : Type w
  [addCommGroup : AddCommGroup carrier]
  [moduleR : Module R carrier]
  [moduleA : Module A carrier]
  [isScalarTower : IsScalarTower R A carrier]
  /-- Admissible representation of `(A, S, β)` on `carrier`. -/
  rep : AdmissibleRep β carrier

namespace ARepCat
variable {R : Type r} {A : Type u} {S : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing S] [LieAlgebra R S] {β : S →ₗ⁅R⁆ Derivation R A A}
instance instAddCommGroup (M : ARepCat.{w} β) : AddCommGroup M.carrier := M.addCommGroup
instance instModuleR (M : ARepCat.{w} β) : Module R M.carrier := M.moduleR
instance instModuleA (M : ARepCat.{w} β) : Module A M.carrier := M.moduleA
instance instIsScalarTower (M : ARepCat.{w} β) : IsScalarTower R A M.carrier := M.isScalarTower
instance instCoeSort : CoeSort (ARepCat.{w} β) (Type w) := ⟨ARepCat.carrier⟩
/-- Bundle `ρ : AdmissibleRep β M` as an object of `ARepCat.{w} β`. -/
abbrev of {M : Type w} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ρ : AdmissibleRep β M) : ARepCat.{w} β := ⟨M, ρ⟩
/-- Morphism `M ⟶ M'` in `ARepCat.{w} β`, wrapping `AdmissibleRep.Hom M.rep M'.rep`. -/
@[ext] structure Hom (M M' : ARepCat.{w} β) where
  /-- Underlying homomorphism of admissible representations. -/
  hom' : AdmissibleRep.Hom M.rep M'.rep
instance instCategory : Category.{w} (ARepCat.{w} β) where
  Hom := Hom; id M := ⟨AdmissibleRep.Hom.id M.rep⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
instance instConcreteCategory :
    ConcreteCategory.{w} (ARepCat.{w} β) (fun M M' ↦ AdmissibleRep.Hom M.rep M'.rep) where
  hom := Hom.hom'; ofHom := Hom.mk
/-- Extract `AdmissibleRep.Hom M.rep M'.rep` from `f : Hom M M'`. -/
abbrev Hom.hom {M M' : ARepCat.{w} β} (f : Hom M M') : AdmissibleRep.Hom M.rep M'.rep :=
  ConcreteCategory.hom (C := ARepCat.{w} β) f
section OfHom
variable {M M' : Type w} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  {ρ : AdmissibleRep β M} {ρ' : AdmissibleRep β M'}
/-- View `φ : AdmissibleRep.Hom ρ ρ'` as `of ρ ⟶ of ρ'` in `ARepCat.{w} β`. -/
abbrev ofHom (φ : AdmissibleRep.Hom ρ ρ') : of ρ ⟶ of ρ' :=
  ConcreteCategory.ofHom (C := ARepCat.{w} β) φ
/-- Direct constructor for `of ρ ⟶ of ρ'` from `f : M →ₗ[A] M'` and `S`-equivariance. -/
def mkHom (f : M →ₗ[A] M') (hf : ∀ (x : S) (m : M), f (ρ x m) = ρ' x (f m)) : of ρ ⟶ of ρ' :=
  ⟨⟨f, hf⟩⟩
end OfHom
@[ext] theorem hom_ext {M M' : ARepCat.{w} β} {f g : M ⟶ M'} (h : f.hom = g.hom) : f = g :=
  Hom.ext h
/-- Elementwise extensionality for morphisms in `ARepCat.{w} β`. -/
theorem hom_ext_apply {M M' : ARepCat.{w} β} {f g : M ⟶ M'} (h : ∀ m : M, f.hom m = g.hom m) :
    f = g := hom_ext (AdmissibleRep.Hom.ext h)
@[simp, grind =] theorem hom_id (M : ARepCat.{w} β) :
    (𝟙 M : M ⟶ M).hom = AdmissibleRep.Hom.id M.rep := rfl
@[simp, grind =] theorem hom_comp {M M' M'' : ARepCat.{w} β} (f : M ⟶ M') (g : M' ⟶ M'') :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
instance instAddCommGroupHom (M M' : ARepCat.{w} β) : AddCommGroup (M ⟶ M') :=
  (ConcreteCategory.homEquiv (X := M) (Y := M')).addCommGroup
instance instModuleHom (M M' : ARepCat.{w} β) : Module R (M ⟶ M') :=
  AddEquiv.module R ⟨ConcreteCategory.homEquiv (X := M) (Y := M'), fun _ _ ↦ rfl⟩
@[simp, grind =] theorem hom_zero (M M' : ARepCat.{w} β) : (0 : M ⟶ M').hom = 0 := rfl
@[simp, grind =] theorem hom_add {M M' : ARepCat.{w} β} (f g : M ⟶ M') :
    (f + g).hom = f.hom + g.hom := rfl
@[simp, grind =] theorem hom_neg {M M' : ARepCat.{w} β} (f : M ⟶ M') : (-f).hom = -f.hom := rfl
@[simp, grind =] theorem hom_sub {M M' : ARepCat.{w} β} (f g : M ⟶ M') :
    (f - g).hom = f.hom - g.hom := rfl
@[simp, grind =] theorem hom_smul {M M' : ARepCat.{w} β} (c : R) (f : M ⟶ M') :
    (c • f).hom = c • f.hom := rfl
instance instPreadditive : Preadditive (ARepCat.{w} β) where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ f g h := hom_ext_apply fun m ↦ map_add h.hom (f.hom m) (g.hom m)
  comp_add _ _ _ _ _ _ := hom_ext_apply fun _ ↦ rfl
instance instLinear : CategoryTheory.Linear R (ARepCat.{w} β) where
  homModule := instModuleHom
  smul_comp _ _ _ c f g := hom_ext_apply fun m ↦ g.hom.toLinearMap.map_smul_of_tower c (f.hom m)
  comp_smul _ _ _ _ _ _ := hom_ext_apply fun _ ↦ rfl
/-- Convert `e : AdmissibleRep.Equiv M.rep M'.rep` into `M ≅ M'` in `ARepCat`. -/
def mkIso {M M' : ARepCat.{w} β} (e : AdmissibleRep.Equiv M.rep M'.rep) : M ≅ M' :=
  ⟨⟨e.toHom⟩, ⟨(AdmissibleRep.Equiv.symm e).toHom⟩, hom_ext_apply e.symm_apply_apply,
    hom_ext_apply e.apply_symm_apply⟩
@[simp, grind =] theorem mkIso_hom_hom {M M' : ARepCat.{w} β}
    (e : AdmissibleRep.Equiv M.rep M'.rep) : (mkIso e).hom.hom = e.toHom := rfl
@[simp, grind =] theorem mkIso_inv_hom {M M' : ARepCat.{w} β}
    (e : AdmissibleRep.Equiv M.rep M'.rep) :
    (mkIso e).inv.hom = (AdmissibleRep.Equiv.symm e).toHom := rfl
/-- Extract `AdmissibleRep.Equiv M.rep M'.rep` from `i : M ≅ M'` in `ARepCat`. -/
def isoToAdmissibleRepEquiv {M M' : ARepCat.{w} β} (i : M ≅ M') :
    AdmissibleRep.Equiv M.rep M'.rep :=
  ⟨LinearEquiv.ofLinearMap i.hom.hom.toLinearMap i.inv.hom.toLinearMap
      (LinearMap.ext fun m' ↦ congrArg (fun k : M' ⟶ M' ↦ k.hom m') i.inv_hom_id)
      (LinearMap.ext fun m ↦ congrArg (fun k : M ⟶ M ↦ k.hom m) i.hom_inv_id),
    i.hom.hom.map_rep'⟩
@[simp, grind =] theorem isoToAdmissibleRepEquiv_apply {M M' : ARepCat.{w} β} (i : M ≅ M')
    (m : M) : isoToAdmissibleRepEquiv i m = i.hom.hom m := rfl
instance instReflectsIsomorphismsForget : (forget (ARepCat.{w} β)).ReflectsIsomorphisms where
  reflects {_ _} f _ := by
    have hbij : Function.Bijective f.hom :=
      (isIso_iff_bijective ((forget (ARepCat.{w} β)).map f)).mp inferInstance
    let e := AdmissibleRep.Equiv.ofBijective f.hom hbij
    have hIso : IsIso (mkIso e).hom := inferInstance
    have heq : (mkIso e).hom = f := hom_ext_apply fun _ ↦ rfl; rwa [heq] at hIso
/-- A morphism in `ARepCat.{w} β` is an isomorphism iff its underlying map is bijective. -/
theorem isIso_iff_bijective {M M' : ARepCat.{w} β} (f : M ⟶ M') :
    IsIso f ↔ Function.Bijective f.hom := ConcreteCategory.isIso_iff_bijective f
variable (β) in
/-- Bundled natural admissible representation `(A; β)` in `ARepCat.{u} β`. -/
abbrev natural : ARepCat.{u} β := of (AdmissibleRep.natural β)
instance instInhabited : Inhabited (ARepCat.{u} β) := ⟨natural β⟩
variable (β) in
/-- Forgetful functor `ARepCat.{w} β ⥤ ModuleCat.{w} A` forgetting the `S`-action. -/
def forgetToModuleA : ARepCat.{w} β ⥤ ModuleCat.{w} A where
  obj M := ModuleCat.of A M.carrier; map f := ModuleCat.ofHom f.hom.toLinearMap
@[simp, grind =] theorem forgetToModuleA_map_hom {M M' : ARepCat.{w} β} (f : M ⟶ M') :
    ((forgetToModuleA β).map f).hom = f.hom.toLinearMap := rfl
instance instAdditiveForgetToModuleA : (forgetToModuleA.{w} β).Additive where
  map_add := ModuleCat.hom_ext rfl
variable (β) in
/-- Forgetful functor `ARepCat.{w} β ⥤ LieModCat.{w} R S` forgetting the `A`-action. -/
def forgetToLieMod : ARepCat.{w} β ⥤ LieModCat.{w} R S where
  obj M := @LieModCat.mk R _ S _ _ M.carrier M.addCommGroup M.moduleR
    M.rep.toLieRingModule M.rep.toLieModule
  map {M M'} f :=
    let _ := M.rep.toLieRingModule; let _ := M.rep.toLieModule
    let _ := M'.rep.toLieRingModule; let _ := M'.rep.toLieModule
    ⟨{ __ := f.hom.toLinearMap.restrictScalars R, map_lie' := fun {x m} ↦ f.hom.map_rep x m }⟩
@[simp, grind =] theorem forgetToLieMod_map_apply {M M' : ARepCat.{w} β} (f : M ⟶ M')
    (m : M.carrier) : (forgetToLieMod β).map f m = f.hom m := rfl
instance instAdditiveForgetToLieMod : (forgetToLieMod.{w} β).Additive where
  map_add := LieModCat.hom_ext_apply fun _ ↦ rfl
instance instLinearForgetToLieMod : Functor.Linear R (forgetToLieMod.{w} β) where
  map_smul _ _ := LieModCat.hom_ext_apply fun _ ↦ rfl
end ARepCat

/-! ### 2. Square-zero extension Leibniz-pair characterization -/

section TrivSqZeroExtCharacterization
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A S M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing S] [LieAlgebra R S] [AddCommGroup M] [Module R M]
/-- Candidate semidirect bracket `[(x, m), (y, n)] = (⁅x, y⁆, ρ x n - ρ y m)` on `S × M`. -/
def semiDirectAbelianBracket (ρ : S →ₗ[R] Module.End R M) (u v : S × M) : S × M :=
  (⁅u.1, v.1⁆, ρ u.1 v.2 - ρ v.1 u.2)
/-- Definitional unfolding of `semiDirectAbelianBracket`. -/
theorem semiDirectAbelianBracket_def (ρ : S →ₗ[R] Module.End R M) (u v : S × M) :
    semiDirectAbelianBracket ρ u v = (⁅u.1, v.1⁆, ρ u.1 v.2 - ρ v.1 u.2) := rfl
@[simp, grind =] theorem fst_semiDirectAbelianBracket (ρ : S →ₗ[R] Module.End R M) (u v : S × M) :
    (semiDirectAbelianBracket ρ u v).1 = ⁅u.1, v.1⁆ := rfl
@[simp, grind =] theorem snd_semiDirectAbelianBracket (ρ : S →ₗ[R] Module.End R M) (u v : S × M) :
    (semiDirectAbelianBracket ρ u v).2 = ρ u.1 v.2 - ρ v.1 u.2 := rfl
/-- `semiDirectAbelianBracket ρ` vanishes on the diagonal. -/
theorem semiDirectAbelianBracket_self (ρ : S →ₗ[R] Module.End R M) (u : S × M) :
    semiDirectAbelianBracket ρ u u = 0 := Prod.ext (lie_self u.1) (sub_self _)
/-- Candidate `R`-linear anchor map `(S × M) →ₗ[R] Module.End R (TrivSqZeroExt A M)`. -/
def trivSqZeroExtAnchorLinear (β : S →ₗ⁅R⁆ Derivation R A A) (ρ : S →ₗ[R] Module.End R M) :
    (S × M) →ₗ[R] Module.End R (TrivSqZeroExt A M) where
  toFun u := TrivSqZeroExt.atiyahLinear (β u.1).toLinearMap (ρ u.1)
  map_add' _ _ := TrivSqZeroExt.linearMap_ext (fun _ ↦ by ext <;> simp) (fun _ ↦ by ext <;> simp)
  map_smul' _ _ := TrivSqZeroExt.linearMap_ext
    (fun _ ↦ by ext <;> simp [TrivSqZeroExt.atiyahLinear_def])
    (fun _ ↦ by ext <;> simp [TrivSqZeroExt.atiyahLinear_def])
/-- Definitional unfolding of `trivSqZeroExtAnchorLinear`. -/
theorem trivSqZeroExtAnchorLinear_def (β : S →ₗ⁅R⁆ Derivation R A A) (ρ : S →ₗ[R] Module.End R M)
    (u : S × M) :
    trivSqZeroExtAnchorLinear β ρ u = TrivSqZeroExt.atiyahLinear (β u.1).toLinearMap (ρ u.1) := rfl
@[simp, grind =] theorem fst_trivSqZeroExtAnchorLinear (β : S →ₗ⁅R⁆ Derivation R A A)
    (ρ : S →ₗ[R] Module.End R M) (u : S × M) (p : TrivSqZeroExt A M) :
    (trivSqZeroExtAnchorLinear β ρ u p).fst = β u.1 p.fst := TrivSqZeroExt.fst_atiyahLinear _ _ p
@[simp, grind =] theorem snd_trivSqZeroExtAnchorLinear (β : S →ₗ⁅R⁆ Derivation R A A)
    (ρ : S →ₗ[R] Module.End R M) (u : S × M) (p : TrivSqZeroExt A M) :
    (trivSqZeroExtAnchorLinear β ρ u p).snd = ρ u.1 p.snd := TrivSqZeroExt.snd_atiyahLinear _ _ p
/-- **Square-Zero Extension Leibniz-Pair Characterization**: for a symmetric `A`-bimodule `M` and
`ρ : S →ₗ[R] Module.End R M`, `IsAdmissibleRep β ρ` holds iff `semiDirectAbelianBracket ρ`
satisfies the Lie ring axioms on `S × M` and `trivSqZeroExtAnchorLinear β ρ` defines a
bracket-preserving `R`-derivation map into `TrivSqZeroExt A M`. -/
theorem isAdmissibleRep_iff_trivSqZeroExt_leibnizPair
    [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
    (β : S →ₗ⁅R⁆ Derivation R A A) (ρ : S →ₗ[R] Module.End R M) :
    IsAdmissibleRep β ρ ↔
      (∀ u : S × M, semiDirectAbelianBracket ρ u u = 0) ∧
      (∀ u v w : S × M,
        semiDirectAbelianBracket ρ u (semiDirectAbelianBracket ρ v w) =
          semiDirectAbelianBracket ρ (semiDirectAbelianBracket ρ u v) w +
            semiDirectAbelianBracket ρ v (semiDirectAbelianBracket ρ u w)) ∧
      (∀ (u : S × M) (p q : TrivSqZeroExt A M),
        trivSqZeroExtAnchorLinear β ρ u (p * q) =
          p • trivSqZeroExtAnchorLinear β ρ u q + q • trivSqZeroExtAnchorLinear β ρ u p) ∧
      (∀ u v : S × M,
        trivSqZeroExtAnchorLinear β ρ (semiDirectAbelianBracket ρ u v) =
          ⁅trivSqZeroExtAnchorLinear β ρ u, trivSqZeroExtAnchorLinear β ρ v⁆) := by
  refine ⟨fun ⟨hlie, hleib⟩ ↦ ⟨semiDirectAbelianBracket_self ρ, fun u v w ↦ ?_, fun u ↦ ?_,
    fun u v ↦ ?_⟩, fun ⟨_, hjac, hder, _⟩ ↦ ⟨fun x y m ↦ ?_, fun x a m ↦ ?_⟩⟩
  · refine Prod.ext (leibniz_lie u.1 v.1 w.1) ?_
    change ρ u.1 (ρ v.1 w.2 - ρ w.1 v.2) - ρ ⁅v.1, w.1⁆ u.2 =
      (ρ ⁅u.1, v.1⁆ w.2 - ρ w.1 (ρ u.1 v.2 - ρ v.1 u.2)) +
        (ρ v.1 (ρ u.1 w.2 - ρ w.1 u.2) - ρ ⁅u.1, w.1⁆ v.2)
    simp only [map_sub, hlie]; abel
  · exact (TrivSqZeroExt.atiyahLinear_leibniz_iff (β u.1).toLinearMap (ρ u.1)).mpr
      ⟨fun a b ↦ (β u.1).leibniz a b, hleib u.1⟩
  · ext p
    · simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, _root_.TrivSqZeroExt.fst_sub,
        fst_trivSqZeroExtAnchorLinear, fst_semiDirectAbelianBracket, β.map_lie,
        Derivation.commutator_apply]
    · simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, _root_.TrivSqZeroExt.snd_sub,
        snd_trivSqZeroExtAnchorLinear, fst_semiDirectAbelianBracket, hlie]
  · have h := congrArg Prod.snd (hjac (x, 0) (y, 0) (0, m))
    simp only [snd_semiDirectAbelianBracket, fst_semiDirectAbelianBracket, Prod.snd_add, map_zero,
      sub_zero, lie_zero] at h
    exact eq_sub_of_add_eq h.symm
  · exact ((TrivSqZeroExt.atiyahLinear_leibniz_iff (β x).toLinearMap (ρ x)).mp (hder (x, 0))).2 a m

/-- Semidirect product Lie algebra `S ⋊_ρ M` with abelian fiber `M` for `ρ : AdmissibleRep β M`. -/
@[ext] structure SemiDirectAbelian [Module A M] [IsScalarTower R A M]
    {β : S →ₗ⁅R⁆ Derivation R A A} (ρ : AdmissibleRep β M) where
  /-- Component in `S`. -/
  fst : S
  /-- Component in the abelian ideal `M`. -/
  snd : M
namespace SemiDirectAbelian
variable [Module A M] [IsScalarTower R A M] {β : S →ₗ⁅R⁆ Derivation R A A} {ρ : AdmissibleRep β M}
/-- Plain equivalence `SemiDirectAbelian ρ ≃ S × M`. -/
def toProdEquiv (ρ : AdmissibleRep β M) : SemiDirectAbelian ρ ≃ S × M :=
  ⟨fun u ↦ (u.fst, u.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instAddCommGroup : AddCommGroup (SemiDirectAbelian ρ) := (toProdEquiv ρ).addCommGroup
instance instModule : Module R (SemiDirectAbelian ρ) :=
  AddEquiv.module R ⟨toProdEquiv ρ, fun _ _ ↦ rfl⟩
instance instBracket : Bracket (SemiDirectAbelian ρ) (SemiDirectAbelian ρ) where
  bracket u v := ⟨⁅u.fst, v.fst⁆, ρ u.fst v.snd - ρ v.fst u.snd⟩
@[simp, grind =] theorem zero_eq_mk : (0 : SemiDirectAbelian ρ) = ⟨0, 0⟩ := rfl
@[simp, grind =] theorem add_eq_mk (u v : SemiDirectAbelian ρ) :
    u + v = ⟨u.fst + v.fst, u.snd + v.snd⟩ := rfl
@[simp, grind =] theorem sub_eq_mk (u v : SemiDirectAbelian ρ) :
    u - v = ⟨u.fst - v.fst, u.snd - v.snd⟩ := rfl
@[simp, grind =] theorem neg_eq_mk (u : SemiDirectAbelian ρ) : -u = ⟨-u.fst, -u.snd⟩ := rfl
@[simp, grind =] theorem smul_eq_mk (r : R) (u : SemiDirectAbelian ρ) :
    r • u = ⟨r • u.fst, r • u.snd⟩ := rfl
@[simp, grind =] theorem lie_eq_mk (u v : SemiDirectAbelian ρ) :
    ⁅u, v⁆ = ⟨⁅u.fst, v.fst⁆, ρ u.fst v.snd - ρ v.fst u.snd⟩ := rfl
instance instLieRing : LieRing (SemiDirectAbelian ρ) where
  add_lie u₁ u₂ v := SemiDirectAbelian.ext (add_lie u₁.fst u₂.fst v.fst) (by
    change ρ (u₁.fst + u₂.fst) v.snd - ρ v.fst (u₁.snd + u₂.snd) = _; simp; abel)
  lie_add u v₁ v₂ := SemiDirectAbelian.ext (lie_add u.fst v₁.fst v₂.fst) (by
    change ρ u.fst (v₁.snd + v₂.snd) - ρ (v₁.fst + v₂.fst) u.snd = _; simp; abel)
  lie_self u := SemiDirectAbelian.ext (lie_self u.fst) (sub_self _)
  leibniz_lie u v w := SemiDirectAbelian.ext (leibniz_lie u.fst v.fst w.fst) (by
    change ρ u.fst (ρ v.fst w.snd - ρ w.fst v.snd) - ρ ⁅v.fst, w.fst⁆ u.snd = _
    simp only [map_sub, ρ.map_lie_apply, add_eq_mk, lie_eq_mk]; abel)
instance instLieAlgebra : LieAlgebra R (SemiDirectAbelian ρ) where
  lie_smul r u v := SemiDirectAbelian.ext (lie_smul r u.fst v.fst) (by
    change ρ u.fst (r • v.snd) - ρ (r • v.fst) u.snd = _; simp [smul_sub])
/-- Canonical Lie `R`-algebra projection `SemiDirectAbelian ρ →ₗ⁅R⁆ S` (`⟨x, m⟩ ↦ x`). -/
def fstLieHom (ρ : AdmissibleRep β M) : SemiDirectAbelian ρ →ₗ⁅R⁆ S where
  toFun := fst; map_add' _ _ := rfl; map_smul' _ _ := rfl; map_lie' := rfl
@[simp, grind =] theorem fstLieHom_apply (ρ : AdmissibleRep β M) (u : SemiDirectAbelian ρ) :
    fstLieHom ρ u = u.fst := rfl
end SemiDirectAbelian

section BundledTrivSqZeroExt
variable [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] {β : S →ₗ⁅R⁆ Derivation R A A}
/-- Bundled Leibniz pair on `TrivSqZeroExt A M` induced by `ρ : AdmissibleRep β M`. -/
def AdmissibleRep.trivSqZeroExtLeibnizPair (ρ : AdmissibleRep β M) :
    SemiDirectAbelian ρ →ₗ⁅R⁆ Derivation R (TrivSqZeroExt A M) (TrivSqZeroExt A M) :=
  AtiyahDerivation.toTrivSqZeroExtDerivation.comp
    (ρ.toAtiyahLieHom.comp (SemiDirectAbelian.fstLieHom ρ))
@[simp, grind =] theorem AdmissibleRep.fst_trivSqZeroExtLeibnizPair (ρ : AdmissibleRep β M)
    (u : SemiDirectAbelian ρ) (p : TrivSqZeroExt A M) :
    (ρ.trivSqZeroExtLeibnizPair u p).fst = β u.fst p.fst := by
  change (AtiyahDerivation.toTrivSqZeroExtDerivation (ρ.toAtiyahLieHom u.fst) p).fst = _; simp
@[simp, grind =] theorem AdmissibleRep.snd_trivSqZeroExtLeibnizPair (ρ : AdmissibleRep β M)
    (u : SemiDirectAbelian ρ) (p : TrivSqZeroExt A M) :
    (ρ.trivSqZeroExtLeibnizPair u p).snd = ρ u.fst p.snd := by
  change (AtiyahDerivation.toTrivSqZeroExtDerivation (ρ.toAtiyahLieHom u.fst) p).snd = _; simp
/-- Underlying linear map of `ρ.trivSqZeroExtLeibnizPair u` as `trivSqZeroExtAnchorLinear`. -/
theorem AdmissibleRep.trivSqZeroExtLeibnizPair_toLinearMap (ρ : AdmissibleRep β M)
    (u : SemiDirectAbelian ρ) :
    (ρ.trivSqZeroExtLeibnizPair u).toLinearMap =
      trivSqZeroExtAnchorLinear β ρ.toLieHom.toLinearMap (u.fst, u.snd) := by ext p <;> simp
end BundledTrivSqZeroExt
end TrivSqZeroExtCharacterization
end LeibnizPair

/-! ### 3. Category equivalence `WRepCat.{w} R A L ≌ ARepCat.{w} (anchor R A L).toLieHom` -/

section WRepEquivARep
variable {R : Type r} {A : Type u} {L : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
/-- View a weak representation of `(R, A, L)` as an admissible representation of its underlying
Leibniz pair `(LieRinehartAlgebra.anchor R A L).toLieHom`. -/
def LieRinehartAlgebra.WeakRep.toAdmissibleRep {M : Type*} [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M] (ρ : LieRinehartAlgebra.WeakRep R A L M) :
    LeibnizPair.AdmissibleRep (_root_.LieRinehartAlgebra.anchor R A L).toLieHom M where
  toLieHom := ρ.toEnd; leibniz' x a m := ρ.leibniz x a m
@[simp, grind =] theorem LieRinehartAlgebra.WeakRep.toAdmissibleRep_apply {M : Type*}
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ρ : LieRinehartAlgebra.WeakRep R A L M) (x : L) (m : M) : ρ.toAdmissibleRep x m = ρ x m := rfl
namespace LeibnizPair
section UnbundledWRep
variable {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
/-- View an admissible representation of `(anchor R A L).toLieHom` as a weak representation. -/
def AdmissibleRep.toWeakRep
    (ρ : AdmissibleRep (_root_.LieRinehartAlgebra.anchor R A L).toLieHom M) :
    LieRinehartAlgebra.WeakRep R A L M := LieRinehartAlgebra.WeakRep.ofEnd ρ.toLieHom ρ.leibniz
@[simp, grind =] theorem AdmissibleRep.toWeakRep_apply
    (ρ : AdmissibleRep (_root_.LieRinehartAlgebra.anchor R A L).toLieHom M) (x : L) (m : M) :
    ρ.toWeakRep x m = ρ x m := rfl
@[simp, grind =] theorem toWeakRep_toAdmissibleRep (ρ : LieRinehartAlgebra.WeakRep R A L M) :
    ρ.toAdmissibleRep.toWeakRep = ρ := by ext; rfl
@[simp, grind =] theorem toAdmissibleRep_toWeakRep
    (ρ : AdmissibleRep (_root_.LieRinehartAlgebra.anchor R A L).toLieHom M) :
    ρ.toWeakRep.toAdmissibleRep = ρ := by ext; rfl
end UnbundledWRep
variable (R A L) in
/-- Functor `WRepCat.{w} R A L ⥤ ARepCat.{w} (anchor R A L).toLieHom`. -/
def wRepCatToARepCat :
    LieRinehartAlgebra.WRepCat.{w} R A L ⥤
      ARepCat.{w} (_root_.LieRinehartAlgebra.anchor R A L).toLieHom where
  obj M := ARepCat.of M.rep.toAdmissibleRep
  map f := ARepCat.mkHom f.hom.toLinearMap f.hom.map_rep
@[simp, grind =] theorem wRepCatToARepCat_map_apply {M M' : LieRinehartAlgebra.WRepCat.{w} R A L}
    (f : M ⟶ M') (m : M) : ((wRepCatToARepCat R A L).map f).hom m = f.hom m := rfl
variable (R A L) in
/-- Functor `ARepCat.{w} (anchor R A L).toLieHom ⥤ WRepCat.{w} R A L`. -/
def aRepCatToWRepCat :
    ARepCat.{w} (_root_.LieRinehartAlgebra.anchor R A L).toLieHom ⥤
      LieRinehartAlgebra.WRepCat.{w} R A L where
  obj M := LieRinehartAlgebra.WRepCat.of M.rep.toWeakRep
  map f := LieRinehartAlgebra.WRepCat.mkHom f.hom.toLinearMap f.hom.map_rep
@[simp, grind =] theorem aRepCatToWRepCat_map_apply
    {M M' : ARepCat.{w} (_root_.LieRinehartAlgebra.anchor R A L).toLieHom} (f : M ⟶ M') (m : M) :
    ((aRepCatToWRepCat R A L).map f).hom m = f.hom m := rfl
variable (R A L) in
/-- Explicit category equivalence `WRepCat.{w} R A L ≌ ARepCat.{w} (anchor R A L).toLieHom`. -/
def wRepCatEquivARepCat :
    LieRinehartAlgebra.WRepCat.{w} R A L ≌
      ARepCat.{w} (_root_.LieRinehartAlgebra.anchor R A L).toLieHom where
  functor := wRepCatToARepCat R A L; inverse := aRepCatToWRepCat R A L
  unitIso := NatIso.ofComponents
    (fun M ↦ LieRinehartAlgebra.WRepCat.mkIso ⟨LinearEquiv.refl A M.carrier, fun _ _ ↦ rfl⟩)
    (fun _ ↦ LieRinehartAlgebra.WRepCat.hom_ext_apply fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun M ↦ ARepCat.mkIso ⟨LinearEquiv.refl A M.carrier, fun _ _ ↦ rfl⟩)
    (fun _ ↦ ARepCat.hom_ext_apply fun _ ↦ rfl)
  functor_unitIso_comp _ := ARepCat.hom_ext_apply fun _ ↦ rfl
end LeibnizPair
end WRepEquivARep

/-! ### 4. Action Lie–Rinehart representations and `ARepCat.{w} β ≌ RepCat.{w} R A (Action A β)` -/

namespace LeibnizPair
section ActionRepEquivalence
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Type r} {A : Type u} {S : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing S] [LieAlgebra R S] {β : S →ₗ⁅R⁆ Derivation R A A}
section Unbundled
variable {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
/-- Extend `ρ : AdmissibleRep β M` to a representation of `Action A β` (`a ⊗ x ↦ a • ρ x`). -/
def AdmissibleRep.toActionRep (ρ : AdmissibleRep β M) :
    LieRinehartAlgebra.WeakRep R A (_root_.LieRinehartAlgebra.Action A β) M :=
  (LieRinehartAlgebra.WeakRep.repEquivAtiyahHom.symm
    (_root_.LieRinehartAlgebra.Action.liftHom (α := β) ρ.toAtiyahLieHom fun _ _ ↦ rfl)).1
@[simp, grind =] theorem AdmissibleRep.toActionRep_tmul (ρ : AdmissibleRep β M) (a : A) (x : S)
    (m : M) : ρ.toActionRep (_root_.LieRinehartAlgebra.Action.tmul a x) m = a • ρ x m := rfl
/-- `ρ.toActionRep` is a full `A`-linear representation of `Action A β`. -/
theorem AdmissibleRep.isRep_toActionRep (ρ : AdmissibleRep β M) : ρ.toActionRep.IsRep :=
  (LieRinehartAlgebra.WeakRep.repEquivAtiyahHom.symm
    (_root_.LieRinehartAlgebra.Action.liftHom (α := β) ρ.toAtiyahLieHom fun _ _ ↦ rfl)).2
/-- Restrict a full representation `(σ, hσ)` of `Action A β` along `x ↦ Action.tmul 1 x`. -/
def AdmissibleRep.ofActionRep
    (σ : LieRinehartAlgebra.WeakRep R A (_root_.LieRinehartAlgebra.Action A β) M)
    (hσ : σ.IsRep) : AdmissibleRep β M :=
  let φ := _root_.LieRinehartAlgebra.Action.liftHomEquiv
    (LieRinehartAlgebra.WeakRep.repEquivAtiyahHom ⟨σ, hσ⟩)
  { toLieHom :=
      { toFun := fun x ↦ (φ.1 x).toLinearMap
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
        map_lie' := fun {x y} ↦ LinearMap.ext fun m ↦ by
          change (φ.1 ⁅x, y⁆) m = (φ.1 x) ((φ.1 y) m) - (φ.1 y) ((φ.1 x) m)
          rw [φ.1.map_lie, _root_.AtiyahDerivation.lie_apply] }
    leibniz' := fun x a m ↦ by
      change (φ.1 x) (a • m) = a • (φ.1 x) m + β x a • m
      rw [_root_.AtiyahDerivation.leibniz, ← φ.2 x a]; rfl }
@[simp, grind =] theorem AdmissibleRep.ofActionRep_apply
    (σ : LieRinehartAlgebra.WeakRep R A (_root_.LieRinehartAlgebra.Action A β) M) (hσ : σ.IsRep)
    (x : S) (m : M) :
    AdmissibleRep.ofActionRep σ hσ x m = σ (_root_.LieRinehartAlgebra.Action.tmul 1 x) m := rfl
@[simp, grind =] theorem AdmissibleRep.ofActionRep_toActionRep (ρ : AdmissibleRep β M) :
    AdmissibleRep.ofActionRep ρ.toActionRep ρ.isRep_toActionRep = ρ := by ext x m; simp
@[simp, grind =] theorem AdmissibleRep.toActionRep_ofActionRep
    (σ : LieRinehartAlgebra.WeakRep R A (_root_.LieRinehartAlgebra.Action A β) M) (hσ : σ.IsRep) :
    (AdmissibleRep.ofActionRep σ hσ).toActionRep = σ := by
  ext u m; induction u using _root_.LieRinehartAlgebra.Action.induction_on with
  | tmul_mem a x =>
    rw [AdmissibleRep.toActionRep_tmul, AdmissibleRep.ofActionRep_apply, ← hσ,
      _root_.LieRinehartAlgebra.Action.smul_tmul, mul_one]
  | add _ _ ih₁ ih₂ => simp only [map_add, _root_.AtiyahDerivation.add_apply, ih₁, ih₂]
/-- Bijection between `AdmissibleRep β M` and full representations of `Action A β` on `M`. -/
def AdmissibleRep.equivActionRep :
    AdmissibleRep β M ≃
      { σ : LieRinehartAlgebra.WeakRep R A (_root_.LieRinehartAlgebra.Action A β) M //
          σ.IsRep } where
  toFun ρ := ⟨ρ.toActionRep, ρ.isRep_toActionRep⟩; invFun σ := AdmissibleRep.ofActionRep σ.1 σ.2
  left_inv := AdmissibleRep.ofActionRep_toActionRep
  right_inv σ := Subtype.ext (AdmissibleRep.toActionRep_ofActionRep σ.1 σ.2)
@[simp, grind =] theorem AdmissibleRep.equivActionRep_apply_tmul (ρ : AdmissibleRep β M)
    (a : A) (x : S) (m : M) :
    (AdmissibleRep.equivActionRep ρ).1 (_root_.LieRinehartAlgebra.Action.tmul a x) m =
      a • ρ x m := rfl
@[simp, grind =] theorem AdmissibleRep.equivActionRep_symm_apply
    (σ : { σ : LieRinehartAlgebra.WeakRep R A (_root_.LieRinehartAlgebra.Action A β) M // σ.IsRep })
    (x : S) (m : M) :
    AdmissibleRep.equivActionRep.symm σ x m =
      σ.1 (_root_.LieRinehartAlgebra.Action.tmul 1 x) m := rfl
end Unbundled
variable (β) in
/-- Functor `ARepCat.{w} β ⥤ RepCat.{w} R A (Action A β)`. -/
def aRepCatToRepCatAction :
    ARepCat.{w} β ⥤ LieRinehartAlgebra.RepCat.{w} R A (_root_.LieRinehartAlgebra.Action A β) where
  obj M := LieRinehartAlgebra.RepCat.of M.rep.toActionRep M.rep.isRep_toActionRep
  map {M M'} f := LieRinehartAlgebra.RepCat.mkHom f.hom.toLinearMap fun u m ↦ by
    induction u using _root_.LieRinehartAlgebra.Action.induction_on with
    | tmul_mem a x =>
      simp only [AdmissibleRep.toActionRep_tmul, map_smul, AdmissibleRep.Hom.coe_toLinearMap,
        AdmissibleRep.Hom.map_rep]
    | add _ _ ih₁ ih₂ => simp only [map_add, _root_.AtiyahDerivation.add_apply, ih₁, ih₂]
@[simp, grind =] theorem aRepCatToRepCatAction_map_apply {M M' : ARepCat.{w} β} (f : M ⟶ M')
    (m : M) : ((aRepCatToRepCatAction β).map f).hom m = f.hom m := rfl
variable (β) in
/-- Functor `RepCat.{w} R A (Action A β) ⥤ ARepCat.{w} β`. -/
def repCatActionToARepCat :
    LieRinehartAlgebra.RepCat.{w} R A (_root_.LieRinehartAlgebra.Action A β) ⥤ ARepCat.{w} β where
  obj M := ARepCat.of (AdmissibleRep.ofActionRep M.rep M.isRep)
  map f := ARepCat.mkHom f.hom.toLinearMap fun x m ↦ f.hom.map_rep _ m
@[simp, grind =] theorem repCatActionToARepCat_map_apply
    {M M' : LieRinehartAlgebra.RepCat.{w} R A (_root_.LieRinehartAlgebra.Action A β)}
    (f : M ⟶ M') (m : M) : ((repCatActionToARepCat β).map f).hom m = f.hom m := rfl
variable (β) in
/-- Explicit category equivalence `ARepCat.{w} β ≌ RepCat.{w} R A (Action A β)`. -/
def aRepCatEquivRepCatAction :
    ARepCat.{w} β ≌ LieRinehartAlgebra.RepCat.{w} R A (_root_.LieRinehartAlgebra.Action A β) where
  functor := aRepCatToRepCatAction β; inverse := repCatActionToARepCat β
  unitIso := NatIso.ofComponents
    (fun M ↦ ARepCat.mkIso ⟨LinearEquiv.refl A M.carrier, fun x m ↦ by
      change M.rep x m = (AdmissibleRep.ofActionRep M.rep.toActionRep M.rep.isRep_toActionRep) x m
      rw [AdmissibleRep.ofActionRep_toActionRep]⟩)
    (fun _ ↦ ARepCat.hom_ext_apply fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun M ↦ LieRinehartAlgebra.RepCat.mkIso ⟨LinearEquiv.refl A M.carrier, fun u m ↦ by
      change (AdmissibleRep.ofActionRep M.rep M.isRep).toActionRep u m = M.rep u m
      rw [AdmissibleRep.toActionRep_ofActionRep]⟩)
    (fun _ ↦ LieRinehartAlgebra.RepCat.hom_ext <| LieRinehartAlgebra.WeakRep.Hom.ext fun _ ↦ rfl)
  functor_unitIso_comp _ :=
    LieRinehartAlgebra.RepCat.hom_ext <| LieRinehartAlgebra.WeakRep.Hom.ext fun _ ↦ rfl
end ActionRepEquivalence
end LeibnizPair

end Papers.arxiv_1908_02549

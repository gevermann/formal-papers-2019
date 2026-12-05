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
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Papers.arxiv_1908_02549.LeibnizPair

/-!
# Semidirect Leibniz Pairs and Generalized Shen–Larsson Functors

This module formalizes the second half of Section 3.3 of Y. Pei, Y. Sheng, R. Tang, and K. Zhao,
*Actions of monoidal categories and representations of Cartan type Lie algebras*
(`arXiv:1908.02549v3`), over arbitrary commutative rings `R` and `A` (`[Algebra R A]`): semidirect
Leibniz pairs (`scalarAction`, `SemiDirect`, `SemiDirect.anchor`, `graphLieHom`), the diamond-free
right-factor `A`-module carrier `LeibnizTensor`, undeformed semidirect representations
(`AdmissibleRep.boxplus`), crossed-homomorphism twists (`AdmissibleRep.twist`), the generalized
Shen–Larsson `MonoidalLeftAction`, bifunctor, twisting, adjoint-twisting, and natural functors on
`ARepCat`, and `[Nontrivial R]` polynomial and Heisenberg non-vacuity and separation witnesses. All
declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_02549.LeibnizPair.scalarAction`,
  `Papers.arxiv_1908_02549.LeibnizPair.SemiDirect`,
  `Papers.arxiv_1908_02549.LeibnizPair.SemiDirect.anchor`,
  `Papers.arxiv_1908_02549.LeibnizPair.graphLieHom`,
  `Papers.arxiv_1908_02549.LeibnizPair.LeibnizTensor`,
  `Papers.arxiv_1908_02549.LeibnizPair.AdmissibleRep.boxplus`,
  `Papers.arxiv_1908_02549.LeibnizPair.AdmissibleRep.twist`
- `Papers.arxiv_1908_02549.LeibnizPair.leibnizShenLarssonLeftAction`,
  `Papers.arxiv_1908_02549.LeibnizPair.leibnizShenLarssonBifunctor`,
  `Papers.arxiv_1908_02549.LeibnizPair.leibnizShenLarssonTwistingFunctor`,
  `Papers.arxiv_1908_02549.LeibnizPair.leibnizShenLarssonAdjointTwistingFunctor`,
  `Papers.arxiv_1908_02549.LeibnizPair.leibnizShenLarssonNaturalFunctor`
- `Papers.arxiv_1908_02549.LeibnizPair.polynomialDerivativeAction_ne_zero`,
  `Papers.arxiv_1908_02549.LeibnizPair.natural_polynomialDerivativeAction_ne_zero`,
  `Papers.arxiv_1908_02549.LeibnizPair.not_isAdmissibleRep_zero_polynomialDerivativeAction`,
  `Papers.arxiv_1908_02549.LeibnizPair.heisenbergPolyCrossedHom`,
  `Papers.arxiv_1908_02549.LeibnizPair.heisenbergPolyCrossedHom_ne_zero`,
  `Papers.arxiv_1908_02549.LeibnizPair.leibnizShenLarssonNaturalFunctor_heisenberg_ne_zero`,
  `Papers.arxiv_1908_02549.LeibnizPair.leibnizShenLarssonNaturalFunctor_heisenberg_ne_untwisted`

## Source correspondence

- Semidirect Leibniz pair & Lemma 3.35 (`\label{undeformed1}`, ll. 1043–1067):
  `LeibnizPair.scalarAction`, `LeibnizPair.SemiDirect`, `LeibnizPair.SemiDirect.anchor`,
  `LeibnizPair.LeibnizTensor`, `LeibnizPair.AdmissibleRep.boxplus`.
- Theorem 3.36 (`\label{bifunctor'}`, ll. 1069–1092): `LeibnizPair.graphLieHom`,
  `LeibnizPair.AdmissibleRep.twist`, `LeibnizPair.leibnizShenLarssonLeftAction`,
  `LeibnizPair.leibnizShenLarssonBifunctor`.
- Corollaries 3.37–3.38 (`\label{Shen-Larsson-functors'}`, `\label{twisting-functors'}`,
  ll. 1093–1113): `LeibnizPair.leibnizShenLarssonNaturalFunctor`,
  `LeibnizPair.leibnizShenLarssonTwistingFunctor`,
  `LeibnizPair.leibnizShenLarssonAdjointTwistingFunctor`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02549

universe r u v t

open CategoryTheory MonoidalCategory
open scoped TensorProduct _root_.LieRinehartAlgebra

namespace LeibnizPair

/-! ### 1. Semidirect Leibniz pairs, `LeibnizTensor`, `boxplus`, and Shen–Larsson functors -/

section SemiDirectLeibnizPair
variable {R : Type r} {A : Type u} {S : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing S] [LieAlgebra R S] (β : S →ₗ⁅R⁆ Derivation R A A)
  (h : Type t) [LieRing h] [LieAlgebra R h]
/-- Lie derivation on `A ⊗[R] h` induced by `β x`, sending `a ⊗ₜ u ↦ β x a ⊗ₜ u`. -/
def scalarActionDerivation (x : S) : LieDerivation R (A ⊗[R] h) (A ⊗[R] h) where
  __ := (β x).toLinearMap.rTensor h
  leibniz' {z₁ z₂} := z₁.inductionOn (fun a u ↦ z₂.inductionOn (fun b v ↦ by
    change ((β x).toLinearMap.rTensor h) ⁅a ⊗ₜ[R] u, b ⊗ₜ[R] v⁆ =
      ⁅a ⊗ₜ[R] u, ((β x).toLinearMap.rTensor h) (b ⊗ₜ[R] v)⁆ -
        ⁅b ⊗ₜ[R] v, ((β x).toLinearMap.rTensor h) (a ⊗ₜ[R] u)⁆
    simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.rTensor_tmul, Derivation.coeFn_coe,
      (β x).leibniz, smul_eq_mul, TensorProduct.add_tmul]
    rw [← lie_skew u v, TensorProduct.tmul_neg, TensorProduct.tmul_neg, mul_comm b (β x a),
      sub_eq_add_neg])
    (fun _ _ ih₁ ih₂ ↦ by simp only [lie_add, add_lie, map_add, ih₁, ih₂]; abel))
    (fun _ _ ih₁ ih₂ ↦ by simp only [add_lie, lie_add, map_add, ih₁, ih₂]; abel)
/-- Canonical Lie `R`-algebra action `S →ₗ⁅R⁆ LieDerivation R (A ⊗[R] h) (A ⊗[R] h)` sending
`x ↦ (a ⊗ₜ u ↦ β x a ⊗ₜ u)`. -/
def scalarAction : S →ₗ⁅R⁆ LieDerivation R (A ⊗[R] h) (A ⊗[R] h) where
  toFun := scalarActionDerivation β h
  map_add' x y := LieDerivation.ext fun z ↦ z.inductionOn
    (fun a u ↦ by
      change β (x + y) a ⊗ₜ[R] u = β x a ⊗ₜ[R] u + β y a ⊗ₜ[R] u
      rw [map_add, add_apply, TensorProduct.add_tmul])
    (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂, LieDerivation.add_apply])
  map_smul' c x := LieDerivation.ext fun z ↦ z.inductionOn
    (fun a u ↦ by
      change β (c • x) a ⊗ₜ[R] u = c • (β x a ⊗ₜ[R] u)
      rw [map_smul, smul_apply, TensorProduct.smul_tmul'])
    (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂, LieDerivation.smul_apply])
  map_lie' {x y} := LieDerivation.ext fun z ↦ z.inductionOn
    (fun a u ↦ by
      change β ⁅x, y⁆ a ⊗ₜ[R] u = β x (β y a) ⊗ₜ[R] u - β y (β x a) ⊗ₜ[R] u
      rw [β.map_lie, Derivation.commutator_apply, TensorProduct.sub_tmul])
    (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂])
@[simp, grind =] theorem scalarAction_tmul (x : S) (a : A) (u : h) :
    scalarAction β h x (a ⊗ₜ[R] u) = β x a ⊗ₜ[R] u := rfl
end SemiDirectLeibnizPair
/-- Semidirect Leibniz pair `S ⋊_β (A ⊗[R] h)` carried by `S × (A ⊗[R] h)`. -/
@[ext] structure SemiDirect {R : Type r} {A : Type u} {S : Type v} [CommRing R] [CommRing A]
    [Algebra R A] [LieRing S] [LieAlgebra R S] (β : S →ₗ⁅R⁆ Derivation R A A)
    (h : Type t) [LieRing h] [LieAlgebra R h] where
  /-- Component in `S`. -/
  fst : S
  /-- Component in `A ⊗[R] h`. -/
  snd : A ⊗[R] h
namespace SemiDirect
variable {R : Type r} {A : Type u} {S : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing S] [LieAlgebra R S] {β : S →ₗ⁅R⁆ Derivation R A A}
  {h : Type t} [LieRing h] [LieAlgebra R h]
variable (β h) in
/-- Plain equivalence `SemiDirect β h ≃ ((A ⊗[R] h) ⋊⁅scalarAction β h⁆ S)`. -/
def toSemiDirectSumPlain : SemiDirect β h ≃ ((A ⊗[R] h) ⋊⁅scalarAction β h⁆ S) :=
  ⟨fun z ↦ ⟨z.snd, z.fst⟩, fun z ↦ ⟨z.right, z.left⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instAddCommGroup : AddCommGroup (SemiDirect β h) := (toSemiDirectSumPlain β h).addCommGroup
instance instModule : Module R (SemiDirect β h) :=
  AddEquiv.module R ⟨toSemiDirectSumPlain β h, fun _ _ ↦ rfl⟩
instance instBracket : Bracket (SemiDirect β h) (SemiDirect β h) where
  bracket z w :=
    ⟨⁅z.fst, w.fst⁆, scalarAction β h z.fst w.snd - scalarAction β h w.fst z.snd + ⁅z.snd, w.snd⁆⟩
@[simp, grind =] theorem zero_eq_mk : (0 : SemiDirect β h) = ⟨0, 0⟩ := rfl
@[simp, grind =] theorem add_eq_mk (z w : SemiDirect β h) :
    z + w = ⟨z.fst + w.fst, z.snd + w.snd⟩ := rfl
@[simp, grind =] theorem sub_eq_mk (z w : SemiDirect β h) :
    z - w = ⟨z.fst - w.fst, z.snd - w.snd⟩ := rfl
@[simp, grind =] theorem neg_eq_mk (z : SemiDirect β h) : -z = ⟨-z.fst, -z.snd⟩ := rfl
@[simp, grind =] theorem smul_eq_mk (c : R) (z : SemiDirect β h) :
    c • z = ⟨c • z.fst, c • z.snd⟩ := rfl
@[simp, grind =] theorem lie_eq_mk (z w : SemiDirect β h) :
    ⁅z, w⁆ = ⟨⁅z.fst, w.fst⁆,
      scalarAction β h z.fst w.snd - scalarAction β h w.fst z.snd + ⁅z.snd, w.snd⁆⟩ := rfl
/-- `toSemiDirectSumPlain` intertwines brackets with `LieAlgebra.SemiDirectSum`. -/
theorem toSemiDirectSumPlain_lie (z w : SemiDirect β h) :
    toSemiDirectSumPlain β h ⁅z, w⁆ =
      ⁅toSemiDirectSumPlain β h z, toSemiDirectSumPlain β h w⁆ := by
  ext
  · simp only [toSemiDirectSumPlain, Equiv.coe_fn_mk, lie_eq_mk,
      LieAlgebra.SemiDirectSum.lie_eq_mk]; abel
  · rfl
instance instLieRing : LieRing (SemiDirect β h) where
  add_lie _ _ _ := SemiDirect.ext (by simp) (by simp; abel)
  lie_add _ _ _ := SemiDirect.ext (by simp) (by simp; abel)
  lie_self _ := (toSemiDirectSumPlain β h).injective <| by
    rw [toSemiDirectSumPlain_lie, lie_self]; rfl
  leibniz_lie _ _ _ := (toSemiDirectSumPlain β h).injective <| by
    have hadd (a b : SemiDirect β h) : toSemiDirectSumPlain β h (a + b) =
        toSemiDirectSumPlain β h a + toSemiDirectSumPlain β h b := rfl
    simp only [hadd, toSemiDirectSumPlain_lie]; exact leibniz_lie _ _ _
instance instLieAlgebra : LieAlgebra R (SemiDirect β h) where
  lie_smul _ _ _ := by ext <;> simp [smul_sub, smul_add]
variable (β h) in
/-- Canonical Lie `R`-algebra equivalence
`SemiDirect β h ≃ₗ⁅R⁆ ((A ⊗[R] h) ⋊⁅scalarAction β h⁆ S)`. -/
def toSemiDirectSumLieEquiv : SemiDirect β h ≃ₗ⁅R⁆ ((A ⊗[R] h) ⋊⁅scalarAction β h⁆ S) :=
  { toSemiDirectSumPlain β h with
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    map_lie' := fun {z w} ↦ toSemiDirectSumPlain_lie z w }
@[simp, grind =] theorem toSemiDirectSumLieEquiv_apply (z : SemiDirect β h) :
    toSemiDirectSumLieEquiv β h z = ⟨z.snd, z.fst⟩ := rfl
@[simp, grind =] theorem toSemiDirectSumLieEquiv_symm_apply
    (z : (A ⊗[R] h) ⋊⁅scalarAction β h⁆ S) :
    (toSemiDirectSumLieEquiv β h).symm z = ⟨z.right, z.left⟩ := rfl
variable (β h) in
/-- Canonical Lie `R`-algebra projection `SemiDirect β h →ₗ⁅R⁆ S` (`⟨x, t⟩ ↦ x`). -/
def fstLieHom : SemiDirect β h →ₗ⁅R⁆ S where
  toFun := fst; map_add' _ _ := rfl; map_smul' _ _ := rfl; map_lie' := rfl
@[simp, grind =] theorem fstLieHom_apply (z : SemiDirect β h) : fstLieHom β h z = z.fst := rfl
variable (β h) in
/-- Anchor Lie `R`-algebra homomorphism `SemiDirect β h →ₗ⁅R⁆ Derivation R A A` (`⟨x, t⟩ ↦ β x`). -/
def anchor : SemiDirect β h →ₗ⁅R⁆ Derivation R A A := β.comp (fstLieHom β h)
@[simp, grind =] theorem anchor_apply (z : SemiDirect β h) : anchor β h z = β z.fst := rfl
end SemiDirect
section GraphHom
variable {R : Type r} {A : Type u} {S : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing S] [LieAlgebra R S] {β : S →ₗ⁅R⁆ Derivation R A A}
  {h : Type t} [LieRing h] [LieAlgebra R h]
/-- Graph Lie `R`-algebra homomorphism `S →ₗ⁅R⁆ SemiDirect β h` (`x ↦ ⟨x, H x⟩`). -/
def graphLieHom (H : LieAlgebra.CrossedHom (scalarAction β h)) : S →ₗ⁅R⁆ SemiDirect β h :=
  (SemiDirect.toSemiDirectSumLieEquiv β h).symm.toLieHom.comp H.isCrossedHom.graphLieHom
@[simp, grind =] theorem graphLieHom_apply (H : LieAlgebra.CrossedHom (scalarAction β h)) (x : S) :
    graphLieHom H x = ⟨x, H x⟩ := by
  change (SemiDirect.toSemiDirectSumLieEquiv β h).symm (H.isCrossedHom.graphLieHom x) = _
  rw [H.isCrossedHom.graphLieHom_apply]; rfl
/-- Composing `SemiDirect.anchor β h` with `graphLieHom H` recovers `β`. -/
@[simp, grind =] theorem anchor_comp_graphLieHom (H : LieAlgebra.CrossedHom (scalarAction β h)) :
    (SemiDirect.anchor β h).comp (graphLieHom H) = β := by ext x a; simp
/-- `graphLieHom H` is injective. -/
theorem graphLieHom_injective (H : LieAlgebra.CrossedHom (scalarAction β h)) :
    Function.Injective (graphLieHom H) := fun _ _ hxy ↦ by
  simpa [graphLieHom_apply] using congrArg SemiDirect.fst hxy
end GraphHom

/-! #### Diamond-free right-factor `A`-module carrier `LeibnizTensor` -/

/-- Diamond-free wrapper around `V ⊗[R] M` carrying the right-factor `A`-module structure
`a • (v ⊗ m) = v ⊗ (a • m)` via a single `Module S` instance for `[CommRing S] [Algebra S A]`,
avoiding typeclass diamonds when `A = R`. -/
@[ext] structure LeibnizTensor (R A V M : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup M] [Module R M] where
  /-- Underlying tensor in `V ⊗[R] M`. -/
  toTensor : V ⊗[R] M
namespace LeibnizTensor
section AddStructure
variable {R A V M : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]
/-- Plain equivalence `LeibnizTensor R A V M ≃ (V ⊗[R] M)`. -/
def toTensorEquivPlain : LeibnizTensor R A V M ≃ (V ⊗[R] M) :=
  ⟨toTensor, LeibnizTensor.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instAddCommGroup : AddCommGroup (LeibnizTensor R A V M) := toTensorEquivPlain.addCommGroup
@[simp, grind =] theorem toTensor_zero : (0 : LeibnizTensor R A V M).toTensor = 0 := rfl
@[simp, grind =] theorem toTensor_add (u v : LeibnizTensor R A V M) :
    (u + v).toTensor = u.toTensor + v.toTensor := rfl
end AddStructure

section ModuleStructure
variable {R A V M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
/-- Ring homomorphism `A →+* Module.End R (V ⊗[R] M)` acting on the right tensor factor. -/
def rightSMulRingHom : A →+* Module.End R (V ⊗[R] M) where
  toFun a := ((LinearMap.lsmul A M a).restrictScalars R).lTensor V
  map_one' := TensorProduct.ext' fun _ _ ↦ by simp
  map_mul' a b := TensorProduct.ext' fun v m ↦ by
    simp only [LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply,
      mul_apply_eq_comp, mul_smul]
  map_zero' := TensorProduct.ext' fun _ _ ↦ by simp
  map_add' a b := TensorProduct.ext' fun v m ↦ by
    change v ⊗ₜ[R] ((a + b) • m) = v ⊗ₜ[R] (a • m) + v ⊗ₜ[R] (b • m)
    rw [add_smul, TensorProduct.tmul_add]
@[simp, grind =] theorem rightSMulRingHom_tmul (a : A) (v : V) (m : M) :
    rightSMulRingHom (R := R) (A := A) (V := V) (M := M) a (v ⊗ₜ[R] m) = v ⊗ₜ[R] (a • m) := rfl
/-- Compatibility of `rightSMulRingHom` with `algebraMap R A` and the `R`-module action. -/
theorem rightSMulRingHom_algebraMap (r : R) (t : V ⊗[R] M) :
    rightSMulRingHom (R := R) (A := A) (V := V) (M := M) (algebraMap R A r) t = r • t :=
  t.inductionOn (fun v m ↦ by rw [rightSMulRingHom_tmul, algebraMap_smul, TensorProduct.tmul_smul])
    (fun _ _ ih₁ ih₂ ↦ by rw [map_add, smul_add, ih₁, ih₂])
/-- Single-definition `Module S` structure on `LeibnizTensor R A V M` for `[CommRing S]` with
`[Algebra S A]`, covering both `S = R` and `S = A` with zero diamonds when `A = R`. -/
instance instModule {S : Type*} [CommRing S] [Algebra S A] : Module S (LeibnizTensor R A V M) :=
  let _ : Module S (V ⊗[R] M) :=
    Module.compHom (V ⊗[R] M)
      ((rightSMulRingHom (R := R) (A := A) (V := V) (M := M)).comp (algebraMap S A))
  AddEquiv.module S ⟨toTensorEquivPlain, fun _ _ ↦ rfl⟩
instance instIsScalarTower : IsScalarTower R A (LeibnizTensor R A V M) where
  smul_assoc r a u := LeibnizTensor.ext <| by
    change rightSMulRingHom (R := R) (A := A) (V := V) (M := M) (r • a) u.toTensor =
      rightSMulRingHom (R := R) (A := A) (V := V) (M := M) (algebraMap R A r)
        (rightSMulRingHom (R := R) (A := A) (V := V) (M := M) a u.toTensor)
    rw [Algebra.smul_def, map_mul]; rfl
@[simp, grind =] theorem toTensor_smul_R (r : R) (u : LeibnizTensor R A V M) :
    (r • u).toTensor = r • u.toTensor :=
  rightSMulRingHom_algebraMap (R := R) (A := A) (V := V) (M := M) r u.toTensor
/-- Canonical `R`-linear equivalence `LeibnizTensor R A V M ≃ₗ[R] (V ⊗[R] M)`. -/
def toTensorEquiv : LeibnizTensor R A V M ≃ₗ[R] (V ⊗[R] M) where
  toFun := toTensor; invFun := LeibnizTensor.mk; map_add' _ _ := rfl
  map_smul' r u := rightSMulRingHom_algebraMap (R := R) (A := A) (V := V) (M := M) r u.toTensor
  left_inv _ := rfl; right_inv _ := rfl
@[simp, grind =] theorem toTensorEquiv_apply (u : LeibnizTensor R A V M) :
    toTensorEquiv u = u.toTensor := rfl
@[simp, grind =] theorem toTensorEquiv_symm_apply (t : V ⊗[R] M) :
    (toTensorEquiv (R := R) (A := A) (V := V) (M := M)).symm t = ⟨t⟩ := rfl
variable (R A) in
/-- `R`-bilinear pure-tensor constructor `v ↦ m ↦ ⟨v ⊗ₜ m⟩` into `LeibnizTensor R A V M`. -/
def tmul : V →ₗ[R] M →ₗ[R] LeibnizTensor R A V M where
  toFun v :=
    { toFun := fun m ↦ ⟨v ⊗ₜ[R] m⟩
      map_add' := fun m₁ m₂ ↦ LeibnizTensor.ext (TensorProduct.tmul_add v m₁ m₂)
      map_smul' := fun r m ↦ LeibnizTensor.ext <| by
        change v ⊗ₜ[R] (r • m) = (r • (⟨v ⊗ₜ[R] m⟩ : LeibnizTensor R A V M)).toTensor
        rw [toTensor_smul_R, TensorProduct.tmul_smul] }
  map_add' v₁ v₂ := LinearMap.ext fun m ↦ LeibnizTensor.ext (TensorProduct.add_tmul v₁ v₂ m)
  map_smul' r v := LinearMap.ext fun m ↦ LeibnizTensor.ext <| by
    change (r • v) ⊗ₜ[R] m = (r • (⟨v ⊗ₜ[R] m⟩ : LeibnizTensor R A V M)).toTensor
    rw [toTensor_smul_R, TensorProduct.smul_tmul']
@[simp, grind =] theorem toTensor_tmul (v : V) (m : M) : (tmul R A v m).toTensor = v ⊗ₜ[R] m := rfl
@[simp, grind =] theorem smul_tmul (a : A) (v : V) (m : M) :
    a • tmul R A v m = tmul R A v (a • m) := rfl
/-- Induction principle for `LeibnizTensor R A V M` from pure tensors and addition. -/
@[induction_eliminator] theorem induction_on {motive : LeibnizTensor R A V M → Prop}
    (u : LeibnizTensor R A V M) (tmul_mem : ∀ (v : V) (m : M), motive (tmul R A v m))
    (add : ∀ u₁ u₂ : LeibnizTensor R A V M, motive u₁ → motive u₂ → motive (u₁ + u₂)) :
    motive u := by
  rcases u with ⟨t⟩; exact t.inductionOn tmul_mem (fun s₁ s₂ h₁ h₂ ↦ add ⟨s₁⟩ ⟨s₂⟩ h₁ h₂)
/-- Two `R`-linear maps out of `LeibnizTensor R A V M` agree iff they agree on pure tensors. -/
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : LeibnizTensor R A V M →ₗ[R] N}
    (h : ∀ (v : V) (m : M), f (tmul R A v m) = g (tmul R A v m)) : f = g := by
  refine LinearMap.ext fun u ↦ ?_
  induction u using induction_on with
  | tmul_mem v m => exact h v m
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
/-- Functorial `A`-linear map `LeibnizTensor R A V M →ₗ[A] LeibnizTensor R A V' M'`. -/
def map {V' M' : Type*} [AddCommGroup V'] [Module R V'] [AddCommGroup M'] [Module R M']
    [Module A M'] [IsScalarTower R A M'] (f : V →ₗ[R] V') (g : M →ₗ[A] M') :
    LeibnizTensor R A V M →ₗ[A] LeibnizTensor R A V' M' where
  toFun u := ⟨TensorProduct.map f (g.restrictScalars R) u.toTensor⟩
  map_add' _ _ := LeibnizTensor.ext (map_add _ _ _)
  map_smul' a u := by
    rcases u with ⟨t⟩
    exact LeibnizTensor.ext <| t.inductionOn
      (fun v m ↦ by change f v ⊗ₜ[R] g (a • m) = f v ⊗ₜ[R] (a • g m); rw [map_smul])
      (fun t₁ t₂ ih₁ ih₂ ↦ by
        change TensorProduct.map f (g.restrictScalars R) (rightSMulRingHom a (t₁ + t₂)) =
          rightSMulRingHom a (TensorProduct.map f (g.restrictScalars R) (t₁ + t₂))
        rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) ih₁ ih₂)
@[simp, grind =] theorem map_tmul {V' M' : Type*} [AddCommGroup V'] [Module R V']
    [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
    (f : V →ₗ[R] V') (g : M →ₗ[A] M') (v : V) (m : M) :
    map f g (tmul R A v m) = tmul R A (f v) (g m) := rfl
end ModuleStructure
section AssocAndLid
variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {V₁ V₂ M : Type*} [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
variable (V₁ V₂ M) in
/-- Associator `A`-linear equivalence
`LeibnizTensor R A (V₁ ⊗[R] V₂) M ≃ₗ[A] LeibnizTensor R A V₁ (LeibnizTensor R A V₂ M)`. -/
noncomputable def assoc :
    LeibnizTensor R A (V₁ ⊗[R] V₂) M ≃ₗ[A] LeibnizTensor R A V₁ (LeibnizTensor R A V₂ M) :=
  let eR := (toTensorEquiv (R := R) (A := A) (V := V₁ ⊗[R] V₂) (M := M)).trans
    ((TensorProduct.assoc R V₁ V₂ M).trans
      ((TensorProduct.congr (LinearEquiv.refl R V₁) toTensorEquiv.symm).trans toTensorEquiv.symm))
  { __ := eR
    map_smul' := fun a u ↦ by
      change eR (a • u) = a • eR u; induction u using induction_on with
      | tmul_mem w m =>
        refine w.inductionOn (fun _ _ ↦ rfl) (fun w₁ w₂ ih₁ ih₂ ↦ ?_)
        have hadd : tmul R A (w₁ + w₂) m = tmul R A w₁ m + tmul R A w₂ m := by simp
        rw [hadd, smul_add, map_add, map_add, smul_add, ih₁, ih₂]
      | add _ _ ih₁ ih₂ => rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂] }
@[simp, grind =] theorem assoc_tmul (v₁ : V₁) (v₂ : V₂) (m : M) :
    assoc R A V₁ V₂ M (tmul R A (v₁ ⊗ₜ[R] v₂) m) = tmul R A v₁ (tmul R A v₂ m) := rfl
@[simp, grind =] theorem assoc_symm_tmul (v₁ : V₁) (v₂ : V₂) (m : M) :
    (assoc R A V₁ V₂ M).symm (tmul R A v₁ (tmul R A v₂ m)) = tmul R A (v₁ ⊗ₜ[R] v₂) m := rfl
variable (M) in
/-- Left unitor `A`-linear equivalence `LeibnizTensor R A (TrivialLieModule R h R) M ≃ₗ[A] M`. -/
noncomputable def lidTrivial (h : Type*) : LeibnizTensor R A (TrivialLieModule R h R) M ≃ₗ[A] M :=
  let eR := (toTensorEquiv (R := R) (A := A) (V := TrivialLieModule R h R) (M := M)).trans
    ((TensorProduct.congr (TrivialLieModule.equiv R h R) (LinearEquiv.refl R M)).trans
      (TensorProduct.lid R M))
  { __ := eR
    map_smul' := fun a u ↦ by
      change eR (a • u) = a • eR u; induction u using induction_on with
      | tmul_mem c m =>
        change TrivialLieModule.equiv R h R c • (a • m) = a • (TrivialLieModule.equiv R h R c • m)
        exact smul_comm _ _ _
      | add _ _ ih₁ ih₂ => rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂] }
@[simp, grind =] theorem lidTrivial_tmul {h : Type*} (c : TrivialLieModule R h R) (m : M) :
    lidTrivial R A M h (tmul R A c m) = TrivialLieModule.equiv R h R c • m := rfl
@[simp, grind =] theorem lidTrivial_symm_apply {h : Type*} (m : M) :
    (lidTrivial R A M h).symm m = tmul R A ((TrivialLieModule.equiv R h R).symm 1) m := rfl
end AssocAndLid
end LeibnizTensor

/-! #### Undeformed representation `AdmissibleRep.boxplus` and twisted representations -/

section BoxplusRightDef
variable (R A h V M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing h] [LieAlgebra R h] [AddCommGroup V] [Module R V] [LieRingModule h V] [LieModule R h V]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
/-- Right `(A ⊗[R] h)`-action summand `a ⊗ₜ u ↦ (tmul v m ↦ tmul ⁅u, v⁆ (a • m))` of `boxplus`. -/
def boxplusRight : (A ⊗[R] h) →ₗ[R] Module.End R (LeibnizTensor R A V M) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a u ↦ (LeibnizTensor.toTensorEquiv (R := R) (A := A)).symm.toLinearMap.comp
      ((TensorProduct.map (LieModule.toEnd R h V u)
        ((LinearMap.lsmul A M a).restrictScalars R)).comp
        (LeibnizTensor.toTensorEquiv (R := R) (A := A)).toLinearMap))
    (fun a b u ↦ LeibnizTensor.linearMap_ext fun v m ↦ by
      change LeibnizTensor.tmul R A ⁅u, v⁆ ((a + b) • m) =
        LeibnizTensor.tmul R A ⁅u, v⁆ (a • m) + LeibnizTensor.tmul R A ⁅u, v⁆ (b • m)
      simp [add_smul])
    (fun c a u ↦ LeibnizTensor.linearMap_ext fun v m ↦ by
      change LeibnizTensor.tmul R A ⁅u, v⁆ ((c • a) • m) =
        c • LeibnizTensor.tmul R A ⁅u, v⁆ (a • m)
      rw [smul_assoc, map_smul])
    (fun a u₁ u₂ ↦ LeibnizTensor.linearMap_ext fun v m ↦ by
      change LeibnizTensor.tmul R A ⁅u₁ + u₂, v⁆ (a • m) =
        LeibnizTensor.tmul R A ⁅u₁, v⁆ (a • m) + LeibnizTensor.tmul R A ⁅u₂, v⁆ (a • m); simp)
    (fun c a u ↦ LeibnizTensor.linearMap_ext fun v m ↦ by
      change LeibnizTensor.tmul R A ⁅c • u, v⁆ (a • m) =
        c • LeibnizTensor.tmul R A ⁅u, v⁆ (a • m); simp)
@[simp, grind =] theorem boxplusRight_tmul (a : A) (u : h) (v : V) (m : M) :
    boxplusRight R A h V M (a ⊗ₜ[R] u) (LeibnizTensor.tmul R A v m) =
      LeibnizTensor.tmul R A ⁅u, v⁆ (a • m) := rfl
end BoxplusRightDef

section BoxplusAndTwist
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Type r} {A : Type u} {S : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing S] [LieAlgebra R S] {β : S →ₗ⁅R⁆ Derivation R A A}
  {h : Type t} [LieRing h] [LieAlgebra R h]
  {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

section SingleModule
variable {V : Type*} [AddCommGroup V] [Module R V]
variable (V) in
/-- Left `S`-action summand `x ↦ (tmul v m ↦ tmul v (ρ x m))` of `boxplus`. -/
def boxplusLeft (ρ : AdmissibleRep β M) : S →ₗ[R] Module.End R (LeibnizTensor R A V M) where
  toFun x := (LeibnizTensor.toTensorEquiv (R := R) (A := A)).symm.toLinearMap.comp
    (((ρ x).lTensor V).comp (LeibnizTensor.toTensorEquiv (R := R) (A := A)).toLinearMap)
  map_add' x y := LeibnizTensor.linearMap_ext fun v m ↦ by
    change LeibnizTensor.tmul R A v (ρ (x + y) m) =
      LeibnizTensor.tmul R A v (ρ x m) + LeibnizTensor.tmul R A v (ρ y m)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' r x := LeibnizTensor.linearMap_ext fun v m ↦ by
    change LeibnizTensor.tmul R A v (ρ (r • x) m) = r • LeibnizTensor.tmul R A v (ρ x m)
    rw [map_smul, LinearMap.smul_apply, map_smul]
@[simp, grind =] theorem boxplusLeft_tmul (ρ : AdmissibleRep β M) (x : S) (v : V) (m : M) :
    boxplusLeft V ρ x (LeibnizTensor.tmul R A v m) = LeibnizTensor.tmul R A v (ρ x m) := rfl
private lemma boxplusLeft_leibniz (ρ : AdmissibleRep β M) (x : S) (c : A)
    (p : LeibnizTensor R A V M) :
    boxplusLeft V ρ x (c • p) = c • boxplusLeft V ρ x p + β x c • p := by
  induction p using LeibnizTensor.induction_on with
  | tmul_mem v m => simp only [LeibnizTensor.smul_tmul, boxplusLeft_tmul, ρ.leibniz, map_add]
  | add _ _ ih₁ ih₂ => simp only [smul_add, map_add, ih₁, ih₂]; abel
private lemma boxplusLeft_lie (ρ : AdmissibleRep β M) (x y : S) :
    boxplusLeft V ρ ⁅x, y⁆ = ⁅boxplusLeft V ρ x, boxplusLeft V ρ y⁆ :=
  LeibnizTensor.linearMap_ext fun v m ↦ by
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, boxplusLeft_tmul,
      ρ.map_lie_apply, map_sub]
variable [LieRingModule h V] [LieModule R h V]
private lemma boxplusRight_smul (t : A ⊗[R] h) (c : A) (p : LeibnizTensor R A V M) :
    boxplusRight R A h V M t (c • p) = c • boxplusRight R A h V M t p := by
  refine t.inductionOn (fun a u ↦ ?_) (fun _ _ ih₁ ih₂ ↦ by
    simp only [map_add, LinearMap.add_apply, smul_add, ih₁, ih₂])
  induction p using LeibnizTensor.induction_on with
  | tmul_mem v m =>
    rw [LeibnizTensor.smul_tmul, boxplusRight_tmul, boxplusRight_tmul, LeibnizTensor.smul_tmul,
      smul_comm a c m]
  | add _ _ ih₁ ih₂ => simp only [smul_add, map_add, ih₁, ih₂]
private lemma boxplusLeft_boxplusRight_lie (ρ : AdmissibleRep β M) (x : S) (t : A ⊗[R] h) :
    boxplusRight R A h V M (scalarAction β h x t) =
      ⁅boxplusLeft V ρ x, boxplusRight R A h V M t⁆ :=
  t.inductionOn (fun a u ↦ LeibnizTensor.linearMap_ext fun v m ↦ by
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, scalarAction_tmul,
      boxplusRight_tmul, boxplusLeft_tmul, ρ.leibniz, map_add]; abel)
    (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, lie_add, ih₁, ih₂])
private lemma boxplusRight_lie (t₁ t₂ : A ⊗[R] h) :
    boxplusRight R A h V M ⁅t₁, t₂⁆ = ⁅boxplusRight R A h V M t₁, boxplusRight R A h V M t₂⁆ :=
  t₁.inductionOn (fun a u ↦ t₂.inductionOn (fun b w ↦ LeibnizTensor.linearMap_ext fun v m ↦ by
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
      LieAlgebra.ExtendScalars.bracket_tmul, boxplusRight_tmul, mul_smul]
    rw [leibniz_lie u w v, map_add, LinearMap.add_apply, smul_comm b a m]; abel)
    (fun _ _ ih₁ ih₂ ↦ by simp only [lie_add, map_add, ih₁, ih₂]))
    (fun _ _ ih₁ ih₂ ↦ by simp only [add_lie, map_add, ih₁, ih₂])
variable (V) in
/-- **Undeformed Semidirect Admissible Representation**: `(ρ.boxplus V)` is an admissible
representation of `SemiDirect.anchor β h` on `LeibnizTensor R A V M`. -/
def AdmissibleRep.boxplus (ρ : AdmissibleRep β M) :
    AdmissibleRep (SemiDirect.anchor β h) (LeibnizTensor R A V M) where
  toLieHom :=
    { toFun := fun z ↦ boxplusLeft V ρ z.fst + boxplusRight R A h V M z.snd
      map_add' := fun z w ↦ by
        change boxplusLeft V ρ (z.fst + w.fst) + boxplusRight R A h V M (z.snd + w.snd) = _
        simp only [map_add]; abel
      map_smul' := fun r z ↦ by
        change boxplusLeft V ρ (r • z.fst) + boxplusRight R A h V M (r • z.snd) = _
        simp only [map_smul, smul_add]; rfl
      map_lie' := fun {z w} ↦ by
        change boxplusLeft V ρ ⁅z.fst, w.fst⁆ + boxplusRight R A h V M
            (scalarAction β h z.fst w.snd - scalarAction β h w.fst z.snd + ⁅z.snd, w.snd⁆) =
          ⁅boxplusLeft V ρ z.fst + boxplusRight R A h V M z.snd,
            boxplusLeft V ρ w.fst + boxplusRight R A h V M w.snd⁆
        rw [map_add, map_sub, boxplusLeft_lie, boxplusLeft_boxplusRight_lie,
          boxplusLeft_boxplusRight_lie, boxplusRight_lie, add_lie, lie_add, lie_add,
          ← lie_skew (boxplusRight R A h V M z.snd) (boxplusLeft V ρ w.fst)]; abel }
  leibniz' z c p := by
    change boxplusLeft V ρ z.fst (c • p) + boxplusRight R A h V M z.snd (c • p) =
      c • (boxplusLeft V ρ z.fst p + boxplusRight R A h V M z.snd p) + β z.fst c • p
    rw [boxplusLeft_leibniz, boxplusRight_smul, smul_add]; abel
@[simp, grind =] theorem AdmissibleRep.boxplus_tmul (ρ : AdmissibleRep β M) (x : S) (a : A)
    (u : h) (v : V) (m : M) :
    ρ.boxplus V ⟨x, a ⊗ₜ[R] u⟩ (LeibnizTensor.tmul R A v m) =
      LeibnizTensor.tmul R A v (ρ x m) + LeibnizTensor.tmul R A ⁅u, v⁆ (a • m) := rfl
end SingleModule

/-- Twisted admissible representation `(ρ ⊞ V) ∘ ι_H` on `LeibnizTensor R A V M`. -/
def AdmissibleRep.twist (H : LieAlgebra.CrossedHom (scalarAction β h)) (V : Type*)
    [AddCommGroup V] [Module R V] [LieRingModule h V] [LieModule R h V] (ρ : AdmissibleRep β M) :
    AdmissibleRep β (LeibnizTensor R A V M) :=
  (ρ.boxplus V).compLieHom (graphLieHom H) (anchor_comp_graphLieHom H)

section TwistMapAndEquivs
variable {V V' V₁ V₂ M' : Type*}
  [AddCommGroup V] [Module R V] [LieRingModule h V] [LieModule R h V]
  [AddCommGroup V'] [Module R V'] [LieRingModule h V'] [LieModule R h V']
  [AddCommGroup V₁] [Module R V₁] [LieRingModule h V₁] [LieModule R h V₁]
  [AddCommGroup V₂] [Module R V₂] [LieRingModule h V₂] [LieModule R h V₂]
  [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
@[simp, grind =] theorem AdmissibleRep.twist_apply (H : LieAlgebra.CrossedHom (scalarAction β h))
    (ρ : AdmissibleRep β M) (x : S) (p : LeibnizTensor R A V M) :
    ρ.twist H V x p = (ρ.boxplus V) ⟨x, H x⟩ p := by
  change (ρ.boxplus V) (graphLieHom H x) p = _; rw [graphLieHom_apply]
/-- Pure-tensor decomposition of `ρ.twist H V x`. -/
theorem AdmissibleRep.twist_tmul (H : LieAlgebra.CrossedHom (scalarAction β h))
    (ρ : AdmissibleRep β M) (x : S) (v : V) (m : M) :
    ρ.twist H V x (LeibnizTensor.tmul R A v m) =
      LeibnizTensor.tmul R A v (ρ x m) +
        boxplusRight R A h V M (H x) (LeibnizTensor.tmul R A v m) := by
  rw [AdmissibleRep.twist_apply]; rfl
/-- Functorial morphism `ρ.twist H V → ρ'.twist H V'` from `f : V →ₗ⁅R,h⁆ V'` and `g`. -/
def AdmissibleRep.twistMap (H : LieAlgebra.CrossedHom (scalarAction β h))
    {ρ : AdmissibleRep β M} {ρ' : AdmissibleRep β M'}
    (f : V →ₗ⁅R,h⁆ V') (g : AdmissibleRep.Hom ρ ρ') :
    AdmissibleRep.Hom (ρ.twist H V) (ρ'.twist H V') where
  toLinearMap := LeibnizTensor.map f.toLinearMap g.toLinearMap
  map_rep' x p := by
    induction p using LeibnizTensor.induction_on with
    | tmul_mem v m =>
      rw [AdmissibleRep.twist_tmul, LeibnizTensor.map_tmul, AdmissibleRep.twist_tmul, map_add,
        LeibnizTensor.map_tmul, g.map_rep']; congr 1
      refine (H x).inductionOn (fun a u ↦ ?_) (fun _ _ ih₁ ih₂ ↦ by
        simp only [map_add, LinearMap.add_apply, ih₁, ih₂])
      simp only [boxplusRight_tmul, LeibnizTensor.map_tmul, LieModuleHom.coe_toLinearMap,
        LieModuleHom.map_lie, AdmissibleRep.Hom.coe_toLinearMap, map_smul]
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
@[simp, grind =] theorem AdmissibleRep.twistMap_tmul
    (H : LieAlgebra.CrossedHom (scalarAction β h)) {ρ : AdmissibleRep β M}
    {ρ' : AdmissibleRep β M'} (f : V →ₗ⁅R,h⁆ V') (g : AdmissibleRep.Hom ρ ρ') (v : V) (m : M) :
    AdmissibleRep.twistMap H f g (LeibnizTensor.tmul R A v m) =
      LeibnizTensor.tmul R A (f v) (g m) := rfl
variable (V₁ V₂) in
/-- Associator equivalence `ρ.twist H (V₁ ⊗[R] V₂) ≃ (ρ.twist H V₂).twist H V₁`. -/
noncomputable def AdmissibleRep.twistAssoc (H : LieAlgebra.CrossedHom (scalarAction β h))
    (ρ : AdmissibleRep β M) :
    AdmissibleRep.Equiv (ρ.twist H (V₁ ⊗[R] V₂)) ((ρ.twist H V₂).twist H V₁) where
  toLinearEquiv := LeibnizTensor.assoc R A V₁ V₂ M
  map_rep' x p := by
    induction p using LeibnizTensor.induction_on with
    | tmul_mem w m =>
      refine w.inductionOn (fun v₁ v₂ ↦ ?_) (fun w₁ w₂ ih₁ ih₂ ↦ ?_)
      · rw [AdmissibleRep.twist_tmul, LeibnizTensor.assoc_tmul, AdmissibleRep.twist_tmul,
          AdmissibleRep.twist_tmul, map_add, LeibnizTensor.assoc_tmul, map_add, add_assoc]
        congr 1
        refine (H x).inductionOn (fun a u ↦ ?_) (fun _ _ ih₁ ih₂ ↦ by
          simp only [map_add, LinearMap.add_apply, ih₁, ih₂]; abel)
        simp only [boxplusRight_tmul, TensorProduct.LieModule.lie_tmul_right, map_add,
          LinearMap.add_apply, LeibnizTensor.assoc_tmul, LeibnizTensor.smul_tmul]; abel
      · have hadd : LeibnizTensor.tmul R A (w₁ + w₂) m =
            LeibnizTensor.tmul R A w₁ m + LeibnizTensor.tmul R A w₂ m := by simp
        rw [hadd, map_add, map_add, map_add, map_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
@[simp, grind =] theorem AdmissibleRep.twistAssoc_tmul
    (H : LieAlgebra.CrossedHom (scalarAction β h)) (ρ : AdmissibleRep β M)
    (v₁ : V₁) (v₂ : V₂) (m : M) :
    AdmissibleRep.twistAssoc V₁ V₂ H ρ (LeibnizTensor.tmul R A (v₁ ⊗ₜ[R] v₂) m) =
      LeibnizTensor.tmul R A v₁ (LeibnizTensor.tmul R A v₂ m) := rfl
@[simp, grind =] theorem AdmissibleRep.twistAssoc_symm_tmul
    (H : LieAlgebra.CrossedHom (scalarAction β h)) (ρ : AdmissibleRep β M)
    (v₁ : V₁) (v₂ : V₂) (m : M) :
    (AdmissibleRep.twistAssoc V₁ V₂ H ρ).symm
        (LeibnizTensor.tmul R A v₁ (LeibnizTensor.tmul R A v₂ m)) =
      LeibnizTensor.tmul R A (v₁ ⊗ₜ[R] v₂) m := rfl
/-- Left unitor equivalence `ρ.twist H (TrivialLieModule R h R) ≃ ρ`. -/
noncomputable def AdmissibleRep.twistLid (H : LieAlgebra.CrossedHom (scalarAction β h))
    (ρ : AdmissibleRep β M) : AdmissibleRep.Equiv (ρ.twist H (TrivialLieModule R h R)) ρ where
  toLinearEquiv := LeibnizTensor.lidTrivial R A M h
  map_rep' x p := by
    induction p using LeibnizTensor.induction_on with
    | tmul_mem c m =>
      have hzero : boxplusRight R A h (TrivialLieModule R h R) M (H x)
          (LeibnizTensor.tmul R A c m) = 0 :=
        (H x).inductionOn
          (fun _ _ ↦ by simp only [boxplusRight_tmul, trivial_lie_zero, map_zero,
            LinearMap.zero_apply])
          (fun _ _ ih₁ ih₂ ↦ by rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero])
      rw [AdmissibleRep.twist_tmul, hzero, add_zero, LeibnizTensor.lidTrivial_tmul,
        LeibnizTensor.lidTrivial_tmul, (ρ x).map_smul]
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
@[simp, grind =] theorem AdmissibleRep.twistLid_tmul
    (H : LieAlgebra.CrossedHom (scalarAction β h)) (ρ : AdmissibleRep β M)
    (c : TrivialLieModule R h R) (m : M) :
    AdmissibleRep.twistLid H ρ (LeibnizTensor.tmul R A c m) =
      TrivialLieModule.equiv R h R c • m := rfl
@[simp, grind =] theorem AdmissibleRep.twistLid_symm_apply
    (H : LieAlgebra.CrossedHom (scalarAction β h)) (ρ : AdmissibleRep β M) (m : M) :
    (AdmissibleRep.twistLid H ρ).symm m =
      LeibnizTensor.tmul R A ((TrivialLieModule.equiv R h R).symm 1) m := rfl
end TwistMapAndEquivs
end BoxplusAndTwist

/-! #### Generalized Shen–Larsson left module category, bifunctor, and specialized functors -/

section ShenLarssonFunctors
variable {R : Type u} {A : Type r} {S : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing S] [LieAlgebra R S] {β : S →ₗ⁅R⁆ Derivation R A A}
  {h : Type t} [LieRing h] [LieAlgebra R h]
section TwistExt
variable {V V₁ V₂ V₃ : Type u}
  [AddCommGroup V] [Module R V] [LieRingModule h V] [LieModule R h V]
  [AddCommGroup V₁] [Module R V₁] [LieRingModule h V₁] [LieModule R h V₁]
  [AddCommGroup V₂] [Module R V₂] [LieRingModule h V₂] [LieModule R h V₂]
  [AddCommGroup V₃] [Module R V₃] [LieRingModule h V₃] [LieModule R h V₃]
  {M N : ARepCat.{u} β} {H : LieAlgebra.CrossedHom (scalarAction β h)}
/-- Morphisms out of `ARepCat.of (M.rep.twist H V)` are determined on pure tensors. -/
theorem hom_ext_twist {f g : ARepCat.of (M.rep.twist H V) ⟶ N}
    (hf : ∀ (v : V) (m : M),
      f.hom (LeibnizTensor.tmul R A v m) = g.hom (LeibnizTensor.tmul R A v m)) : f = g := by
  refine ARepCat.hom_ext_apply fun p ↦ ?_
  induction p using LeibnizTensor.induction_on with
  | tmul_mem v m => exact hf v m
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
/-- Morphisms out of `ARepCat.of (M.rep.twist H (V₁ ⊗[R] V₂))` are determined on pure tensors. -/
theorem hom_ext_twist₂ {f g : ARepCat.of (M.rep.twist H (V₁ ⊗[R] V₂)) ⟶ N}
    (hf : ∀ (v₁ : V₁) (v₂ : V₂) (m : M),
      f.hom (LeibnizTensor.tmul R A (v₁ ⊗ₜ[R] v₂) m) =
        g.hom (LeibnizTensor.tmul R A (v₁ ⊗ₜ[R] v₂) m)) : f = g :=
  hom_ext_twist fun w m ↦ w.inductionOn (fun v₁ v₂ ↦ hf v₁ v₂ m) (fun w₁ w₂ ih₁ ih₂ ↦ by
    have hadd : LeibnizTensor.tmul R A (w₁ + w₂) m =
        LeibnizTensor.tmul R A w₁ m + LeibnizTensor.tmul R A w₂ m := by simp
    rw [hadd, map_add, map_add, ih₁, ih₂])
/-- Morphisms out of `ARepCat.of (M.rep.twist H ((V₁ ⊗[R] V₂) ⊗[R] V₃))` are determined on pure
tensors. -/
theorem hom_ext_twist₃ {f g : ARepCat.of (M.rep.twist H ((V₁ ⊗[R] V₂) ⊗[R] V₃)) ⟶ N}
    (hf : ∀ (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) (m : M),
      f.hom (LeibnizTensor.tmul R A ((v₁ ⊗ₜ[R] v₂) ⊗ₜ[R] v₃) m) =
        g.hom (LeibnizTensor.tmul R A ((v₁ ⊗ₜ[R] v₂) ⊗ₜ[R] v₃) m)) : f = g :=
  hom_ext_twist₂ fun w₁₂ v₃ m ↦ w₁₂.inductionOn (fun v₁ v₂ ↦ hf v₁ v₂ v₃ m) (fun a b iha ihb ↦ by
    have hadd : LeibnizTensor.tmul R A ((a + b) ⊗ₜ[R] v₃) m =
        LeibnizTensor.tmul R A (a ⊗ₜ[R] v₃) m + LeibnizTensor.tmul R A (b ⊗ₜ[R] v₃) m := by
      simp [TensorProduct.add_tmul]
    rw [hadd, map_add, map_add, iha, ihb])
end TwistExt
/-- **Generalized Shen–Larsson Left Module Category**: any crossed homomorphism
`H : LieAlgebra.CrossedHom (scalarAction β h)` equips `ARepCat.{u} β` with a
`MonoidalLeftAction` of `LieModCat.{u} R h`. -/
@[instance_reducible] noncomputable def leibnizShenLarssonLeftAction
    (H : LieAlgebra.CrossedHom (scalarAction β h)) :
    CategoryTheory.MonoidalCategory.MonoidalLeftAction
      (LieModCat.{u} R h) (ARepCat.{u} β) where
  actionObj V M := ARepCat.of (M.rep.twist H V)
  actionHomLeft f M := ARepCat.ofHom (AdmissibleRep.twistMap H f.hom (AdmissibleRep.Hom.id M.rep))
  actionHomRight V {_ _} g := ARepCat.ofHom (AdmissibleRep.twistMap H (1 : V →ₗ⁅R,h⁆ V) g.hom)
  actionHom f g := ARepCat.ofHom (AdmissibleRep.twistMap H f.hom g.hom)
  actionAssocIso V₁ V₂ M := ARepCat.mkIso (AdmissibleRep.twistAssoc V₁ V₂ H M.rep)
  actionUnitIso M := ARepCat.mkIso (AdmissibleRep.twistLid H M.rep)
  actionHom_def _ _ := hom_ext_twist fun _ _ ↦ rfl
  actionHomRight_id _ _ := hom_ext_twist fun _ _ ↦ rfl
  id_actionHomLeft _ _ := hom_ext_twist fun _ _ ↦ rfl
  actionHom_comp _ _ _ _ := hom_ext_twist fun _ _ ↦ rfl
  actionAssocIso_hom_naturality _ _ _ := hom_ext_twist₂ fun _ _ _ ↦ rfl
  actionUnitIso_hom_naturality g := hom_ext_twist fun c m ↦
    g.hom.toLinearMap.map_smul_of_tower (TrivialLieModule.equiv R h R c) m
  whiskerLeft_actionHomLeft _ {_ _} _ _ := hom_ext_twist₂ fun _ _ _ ↦ rfl
  whiskerRight_actionHomLeft _ _ _ := hom_ext_twist₂ fun _ _ _ ↦ rfl
  associator_actionHom _ _ _ _ := hom_ext_twist₃ fun _ _ _ _ ↦ rfl
  leftUnitor_actionHom _ _ := hom_ext_twist₂ fun c v m ↦ by
    change LeibnizTensor.tmul R A (TrivialLieModule.equiv R h R c • v) m =
      TrivialLieModule.equiv R h R c • LeibnizTensor.tmul R A v m; simp
  rightUnitor_actionHom _ _ := hom_ext_twist₂ fun v c m ↦ by
    change LeibnizTensor.tmul R A (TrivialLieModule.equiv R h R c • v) m =
      LeibnizTensor.tmul R A v (TrivialLieModule.equiv R h R c • m); simp
/-- **Generalized Shen–Larsson Bifunctor** `LieModCat.{u} R h × ARepCat.{u} β ⥤
ARepCat.{u} β`. -/
noncomputable def leibnizShenLarssonBifunctor (H : LieAlgebra.CrossedHom (scalarAction β h)) :
    LieModCat.{u} R h × ARepCat.{u} β ⥤ ARepCat.{u} β :=
  let _ := leibnizShenLarssonLeftAction H
  Functor.uncurry.obj
    (MonoidalLeftAction.curriedAction (LieModCat.{u} R h) (ARepCat.{u} β))
@[simp, grind =] theorem leibnizShenLarssonBifunctor_obj
    (H : LieAlgebra.CrossedHom (scalarAction β h))
    (V : LieModCat.{u} R h) (M : ARepCat.{u} β) :
    (leibnizShenLarssonBifunctor H).obj (V, M) = ARepCat.of (M.rep.twist H V) := rfl
@[simp, grind =] theorem leibnizShenLarssonBifunctor_map_tmul
    (H : LieAlgebra.CrossedHom (scalarAction β h))
    {V V' : LieModCat.{u} R h} {M M' : ARepCat.{u} β}
    (f : V ⟶ V') (g : M ⟶ M') (v : V) (m : M) :
    ARepCat.Hom.hom (M := ARepCat.of (M.rep.twist H V)) (M' := ARepCat.of (M'.rep.twist H V'))
        ((leibnizShenLarssonBifunctor H).map ((f, g) : (V, M) ⟶ (V', M')))
        (LeibnizTensor.tmul R A v m) =
      LeibnizTensor.tmul R A (f.hom v) (g.hom m) := rfl
/-- **Twisting Endofunctor** `ARepCat.{u} β ⥤ ARepCat.{u} β` sending `M ↦ ℱ_H(V, M)`. -/
noncomputable def leibnizShenLarssonTwistingFunctor (H : LieAlgebra.CrossedHom (scalarAction β h))
    (V : LieModCat.{u} R h) : ARepCat.{u} β ⥤ ARepCat.{u} β :=
  let _ := leibnizShenLarssonLeftAction H
  MonoidalLeftAction.actionLeft (D := ARepCat.{u} β) V
@[simp, grind =] theorem leibnizShenLarssonTwistingFunctor_obj
    (H : LieAlgebra.CrossedHom (scalarAction β h)) (V : LieModCat.{u} R h)
    (M : ARepCat.{u} β) :
    (leibnizShenLarssonTwistingFunctor H V).obj M = ARepCat.of (M.rep.twist H V) := rfl
@[simp, grind =] theorem leibnizShenLarssonTwistingFunctor_map_tmul
    (H : LieAlgebra.CrossedHom (scalarAction β h)) (V : LieModCat.{u} R h)
    {M M' : ARepCat.{u} β} (g : M ⟶ M') (v : V) (m : M) :
    ARepCat.Hom.hom (M := ARepCat.of (M.rep.twist H V)) (M' := ARepCat.of (M'.rep.twist H V))
        ((leibnizShenLarssonTwistingFunctor H V).map g) (LeibnizTensor.tmul R A v m) =
      LeibnizTensor.tmul R A v (g.hom m) := rfl
end ShenLarssonFunctors
section AdjointTwisting
variable {R : Type u} {A : Type r} {S : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing S] [LieAlgebra R S] {β : S →ₗ⁅R⁆ Derivation R A A}
  {h : Type u} [LieRing h] [LieAlgebra R h]
/-- **Adjoint Twisting Endofunctor** specializing `leibnizShenLarssonTwistingFunctor H` to
`LieModCat.adjoint R h`. -/
noncomputable def leibnizShenLarssonAdjointTwistingFunctor
    (H : LieAlgebra.CrossedHom (scalarAction β h)) : ARepCat.{u} β ⥤ ARepCat.{u} β :=
  leibnizShenLarssonTwistingFunctor H (LieModCat.adjoint R h)
@[simp, grind =] theorem leibnizShenLarssonAdjointTwistingFunctor_obj
    (H : LieAlgebra.CrossedHom (scalarAction β h)) (M : ARepCat.{u} β) :
    (leibnizShenLarssonAdjointTwistingFunctor H).obj M = ARepCat.of (M.rep.twist H h) := rfl
end AdjointTwisting
section NaturalShenLarsson
variable {R A : Type u} {S : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing S] [LieAlgebra R S] {β : S →ₗ⁅R⁆ Derivation R A A}
  {h : Type t} [LieRing h] [LieAlgebra R h]
/-- **Natural Generalized Shen–Larsson Functor** `LieModCat.{u} R h ⥤ ARepCat.{u} β`
sending `V ↦ ℱ_H(V, ARepCat.natural β)`. -/
noncomputable def leibnizShenLarssonNaturalFunctor
    (H : LieAlgebra.CrossedHom (scalarAction β h)) :
    LieModCat.{u} R h ⥤ ARepCat.{u} β :=
  let _ := leibnizShenLarssonLeftAction H
  MonoidalLeftAction.actionRight (C := LieModCat.{u} R h) (ARepCat.natural β)
@[simp, grind =] theorem leibnizShenLarssonNaturalFunctor_obj
    (H : LieAlgebra.CrossedHom (scalarAction β h)) (V : LieModCat.{u} R h) :
    (leibnizShenLarssonNaturalFunctor H).obj V =
      ARepCat.of ((AdmissibleRep.natural β).twist H V) := rfl
@[simp, grind =] theorem leibnizShenLarssonNaturalFunctor_map_tmul
    (H : LieAlgebra.CrossedHom (scalarAction β h)) {V V' : LieModCat.{u} R h}
    (f : V ⟶ V') (v : V) (a : A) :
    ARepCat.Hom.hom (M := ARepCat.of ((AdmissibleRep.natural β).twist H V))
        (M' := ARepCat.of ((AdmissibleRep.natural β).twist H V'))
        ((leibnizShenLarssonNaturalFunctor H).map f) (LeibnizTensor.tmul R A v a) =
      LeibnizTensor.tmul R A (f.hom v) a := rfl
end NaturalShenLarsson

/-! ### 2. `[Nontrivial R]` non-vacuity and separation witnesses -/

section Witnesses
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Polynomial
variable (R : Type u) [CommRing R]
/-- Over `[Nontrivial R]`, `LieRinehartAlgebra.polynomialDerivativeAction R` is nonzero. -/
theorem polynomialDerivativeAction_ne_zero [Nontrivial R] :
    _root_.LieRinehartAlgebra.polynomialDerivativeAction R ≠ 0 := fun h0 ↦ by
  have hX := Derivation.congr_fun (LieHom.congr_fun h0 (1 : R)) Polynomial.X
  simp only [_root_.LieRinehartAlgebra.polynomialDerivativeAction_apply, one_smul,
    Polynomial.derivative_X, zero_apply] at hX
  exact one_ne_zero hX
/-- Over `[Nontrivial R]`, `AdmissibleRep.natural (polynomialDerivativeAction R)` acts nontrivially
on `R[X]`. -/
theorem natural_polynomialDerivativeAction_ne_zero [Nontrivial R] :
    AdmissibleRep.natural (_root_.LieRinehartAlgebra.polynomialDerivativeAction R) (1 : R)
      Polynomial.X ≠ 0 := by
  simp only [AdmissibleRep.natural_apply,
    _root_.LieRinehartAlgebra.polynomialDerivativeAction_apply,
    one_smul, Polynomial.derivative_X]; exact one_ne_zero
/-- Over `[Nontrivial R]`, `0 : R →ₗ[R] Module.End R R[X]` preserves Lie brackets yet fails
`IsAdmissibleRep` for `polynomialDerivativeAction R` (negative Leibniz witness). -/
theorem not_isAdmissibleRep_zero_polynomialDerivativeAction [Nontrivial R] :
    ¬ IsAdmissibleRep (_root_.LieRinehartAlgebra.polynomialDerivativeAction R)
      (0 : R →ₗ[R] Module.End R R[X]) := by
  rw [isAdmissibleRep_def]; rintro ⟨_, hleib⟩
  have h := hleib (1 : R) Polynomial.X (1 : R[X])
  simp only [LinearMap.zero_apply, _root_.LieRinehartAlgebra.polynomialDerivativeAction_apply,
    one_smul, Polynomial.derivative_X, smul_eq_mul, mul_zero, zero_add, mul_one] at h
  exact zero_ne_one h
/-- Explicit crossed homomorphism `R → R[X] ⊗[R] heisenberg R` sending `r ↦ r • (1 ⊗ₜ X)` for
`scalarAction (polynomialDerivativeAction R) (TauCeti.heisenberg R)`. -/
noncomputable def heisenbergPolyCrossedHom :
    LieAlgebra.CrossedHom
      (scalarAction (_root_.LieRinehartAlgebra.polynomialDerivativeAction R)
        (TauCeti.heisenberg R)) where
  toLinearMap := LinearMap.toSpanSingleton R (R[X] ⊗[R] TauCeti.heisenberg R)
    ((1 : R[X]) ⊗ₜ[R] TauCeti.heisenbergX R)
  map_lie_crossed' r s := by
    have hrs : ⁅r, s⁆ = 0 := by rw [Ring.lie_def, mul_comm, sub_self]
    simp only [hrs, map_zero, LinearMap.toSpanSingleton_apply, map_smul, scalarAction_tmul,
      _root_.LieRinehartAlgebra.polynomialDerivativeAction_apply, Polynomial.derivative_one,
      smul_zero, TensorProduct.zero_tmul, sub_self, smul_lie, lie_smul, lie_self, add_zero]
@[simp, grind =] theorem heisenbergPolyCrossedHom_apply (r : R) :
    heisenbergPolyCrossedHom R r = r • ((1 : R[X]) ⊗ₜ[R] TauCeti.heisenbergX R) := rfl
private noncomputable def evalPolyHeis (k : Fin 3) : (R[X] ⊗[R] TauCeti.heisenberg R) →ₗ[R] R :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun p A ↦ Polynomial.lcoeff R 0 p * TauCeti.heisenbergEquivFun R A k)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by rw [map_add, Pi.add_apply, mul_add])
    (fun _ _ _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm])
/-- Over `[Nontrivial R]`, `heisenbergPolyCrossedHom R` is nonzero. -/
theorem heisenbergPolyCrossedHom_ne_zero [Nontrivial R] :
    heisenbergPolyCrossedHom R ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun H ↦ evalPolyHeis R 0 (H (1 : R))) h0
  simp only [heisenbergPolyCrossedHom_apply, one_smul, LieAlgebra.CrossedHom.zero_apply,
    map_zero] at h1
  have hval : evalPolyHeis R 0 ((1 : R[X]) ⊗ₜ[R] TauCeti.heisenbergX R) = 1 := by
    change (1 : R[X]).coeff 0 * TauCeti.heisenbergEquivFun R (TauCeti.heisenbergX R) 0 =
      1; simp [TauCeti.coe_heisenbergX]
  exact one_ne_zero (hval.symm.trans h1)
/-- Over `[Nontrivial R]`, `leibnizShenLarssonNaturalFunctor (heisenbergPolyCrossedHom R)` applied
to `LieModCat.adjoint R (TauCeti.heisenberg R)` maps `tmul Y 1` to `tmul Z 1 ≠ 0`. -/
theorem leibnizShenLarssonNaturalFunctor_heisenberg_ne_zero [Nontrivial R] :
    ((leibnizShenLarssonNaturalFunctor (heisenbergPolyCrossedHom R)).obj
        (LieModCat.adjoint R (TauCeti.heisenberg R))).rep (1 : R)
      (LeibnizTensor.tmul R R[X] (TauCeti.heisenbergY R) (1 : R[X])) ≠ 0 := by
  have hact :
      ((AdmissibleRep.natural (_root_.LieRinehartAlgebra.polynomialDerivativeAction R)).twist
        (heisenbergPolyCrossedHom R) (TauCeti.heisenberg R)) (1 : R)
        (LeibnizTensor.tmul R R[X] (TauCeti.heisenbergY R) (1 : R[X])) =
      LeibnizTensor.tmul R R[X] (TauCeti.heisenbergZ R) (1 : R[X]) := by
    rw [AdmissibleRep.twist_tmul]
    simp only [AdmissibleRep.natural_apply,
      _root_.LieRinehartAlgebra.polynomialDerivativeAction_apply, one_smul,
      Polynomial.derivative_one, map_zero, zero_add, heisenbergPolyCrossedHom_apply,
      boxplusRight_tmul, TauCeti.lie_heisenbergX_heisenbergY, smul_eq_mul, mul_one]
  change ((AdmissibleRep.natural (_root_.LieRinehartAlgebra.polynomialDerivativeAction R)).twist
      (heisenbergPolyCrossedHom R) (TauCeti.heisenberg R)) (1 : R) _ ≠ 0
  rw [hact]; intro h0
  let ev : LeibnizTensor R R[X] (TauCeti.heisenberg R) R[X] →ₗ[R] R :=
    (evalPolyHeis R 2).comp ((TensorProduct.comm R (TauCeti.heisenberg R) R[X]).toLinearMap.comp
      LeibnizTensor.toTensorEquiv.toLinearMap)
  have hval : ev (LeibnizTensor.tmul R R[X] (TauCeti.heisenbergZ R) (1 : R[X])) = 1 := by
    change (1 : R[X]).coeff 0 * TauCeti.heisenbergEquivFun R (TauCeti.heisenbergZ R) 2 =
      1; simp [TauCeti.coe_heisenbergZ]
  exact one_ne_zero (hval.symm.trans ((congrArg ev h0).trans (map_zero ev)))
/-- Over `[Nontrivial R]`, the Heisenberg crossed-homomorphism twist yields an admissible
representation strictly distinct from the untwisted (`H = 0`) one on the same carrier. -/
theorem leibnizShenLarssonNaturalFunctor_heisenberg_ne_untwisted [Nontrivial R] :
    ((AdmissibleRep.natural (_root_.LieRinehartAlgebra.polynomialDerivativeAction R)).twist
        (heisenbergPolyCrossedHom R) (TauCeti.heisenberg R)) ≠
      ((AdmissibleRep.natural (_root_.LieRinehartAlgebra.polynomialDerivativeAction R)).twist
        (0 : LieAlgebra.CrossedHom
          (scalarAction (_root_.LieRinehartAlgebra.polynomialDerivativeAction R)
            (TauCeti.heisenberg R)))
        (TauCeti.heisenberg R)) := by
  intro heq
  have h1 := congrArg (fun ρ ↦ ρ (1 : R)
    (LeibnizTensor.tmul R R[X] (TauCeti.heisenbergY R) (1 : R[X]))) heq
  exact leibnizShenLarssonNaturalFunctor_heisenberg_ne_zero R <| h1.trans <|
    show _ = (0 : LeibnizTensor R R[X] (TauCeti.heisenberg R) R[X]) by
      rw [AdmissibleRep.twist_tmul]; simp
end Witnesses
end LeibnizPair

end Papers.arxiv_1908_02549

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

public import PaperLib.Algebra.Category.LieModCat
public import PaperLib.Algebra.HopfAlgebra.SmashProduct
public import PaperLib.Algebra.LieRinehartAlgebra.Bott
public import PaperLib.Algebra.LieRinehartAlgebra.EnvelopingAlgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.Bialgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module

/-!
# Weak Homomorphisms, Weak Representations, and Representation Categories

This module formalizes the first half of Section 3.1 of Y. Pei, Y. Sheng, R. Tang, and K. Zhao,
*Actions of monoidal categories and representations of Cartan type Lie algebras*
(`arXiv:1908.02549v3`), over arbitrary commutative rings `R` and `A` (`[Algebra R A]`):
zero-anchor Lie–Rinehart algebras and `TrivSqZeroExt` Atiyah derivations (Rmk. 3.2, Ex. 3.3–3.5,
Rmk. 3.6); weak homomorphisms and the weak endomorphism monoid (Def. 3.7, Note p. 11, Prop. 3.8);
weak representations, full (`A`-linear) representations, enveloping-algebra and smash-product
`A # U(L)` operator dictionaries, and the categories `WRepCat` and `RepCat` (Defs. 3.9 & 3.13,
Rmks. 3.10 & 3.11, Ex. 3.12, Prop. 3.14). All declarations in this module are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_02549.LieRinehartRing.iff_lie_smul_of_lie_eq_zero`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.ZeroAnchor`,
  `Papers.arxiv_1908_02549.TrivSqZeroExt.atiyahLinear_leibniz_iff`,
  `Papers.arxiv_1908_02549.AtiyahDerivation.toTrivSqZeroExtDerivation`,
  `Papers.arxiv_1908_02549.AtiyahDerivation.mem_range_toTrivSqZeroExtDerivation_iff`
- `Papers.arxiv_1908_02549.LieRinehartAlgebra.IsWeakHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakHom.instMonoid`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakHom.linearAEquivHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.not_exists_weakHom_eq_zero_of_anchor_ne_zero`
- `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.equivEnd`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.IsRep`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.repEquivFlatConnection`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.repEquivEnvelopingAlgHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.equivSmashAlgHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WRepCat`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.RepCat`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.RepCat.incl`

## Source correspondence

- Remark 3.2, Examples 3.3–3.5, Remark 3.6 (`\label{rmk:ca}`, ll. 552–583):
  `LieRinehartRing.iff_lie_smul_of_lie_eq_zero`, `LieRinehartAlgebra.ZeroAnchor`,
  `TrivSqZeroExt.atiyahLinear_leibniz_iff`,
  `AtiyahDerivation.mem_range_toTrivSqZeroExtDerivation_iff`.
- Definition 3.7, Note (l. 595), Proposition 3.8 (`\label{pro:composition}`, ll. 585–603):
  `LieRinehartAlgebra.IsWeakHom`, `LieRinehartAlgebra.WeakHom`,
  `LieRinehartAlgebra.WeakHom.instMonoid`, `LieRinehartAlgebra.WeakHom.linearAEquivHom`,
  `LieRinehartAlgebra.not_exists_weakHom_eq_zero_of_anchor_ne_zero`.
- Definition 3.9, Remarks 3.10 & 3.11, Example 3.12, Definition 3.13, Proposition 3.14
  (ll. 605–655): `LieRinehartAlgebra.WeakRep`, `LieRinehartAlgebra.WeakRep.equivEnd`,
  `LieRinehartAlgebra.WeakRep.IsRep`, `LieRinehartAlgebra.WeakRep.repEquivFlatConnection`,
  `LieRinehartAlgebra.WeakRep.repEquivEnvelopingAlgHom`,
  `LieRinehartAlgebra.WeakRep.equivSmashAlgHom`, `LieRinehartAlgebra.WeakRep.natural`,
  `LieRinehartAlgebra.WeakRep.adjoint`, `LieRinehartAlgebra.WRepCat`,
  `LieRinehartAlgebra.RepCat`, `LieRinehartAlgebra.RepCat.incl`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02549

universe w r u v

open CategoryTheory
open _root_.TrivSqZeroExt
open scoped TensorProduct LieRinehartAlgebra

/-! ### 1. Zero-anchor Lie–Rinehart algebras and `TrivSqZeroExt` Atiyah derivations -/

namespace LieRinehartRing
section ZeroAnchorIff
variable {A G : Type*} [CommRing A] [LieRing G] [Module A G] [LieRingModule G A]

/-- When `∀ x a, ⁅x, a⁆ = 0`, `LieRinehartRing A G` holds iff the Lie bracket on `G` is `A`-linear
in its right argument. -/
theorem iff_lie_smul_of_lie_eq_zero (h0 : ∀ (x : G) (a : A), ⁅x, a⁆ = 0) :
    LieRinehartRing A G ↔ ∀ (a : A) (x y : G), ⁅x, a • y⁆ = a • ⁅x, y⁆ := by
  refine ⟨fun h a x y ↦ by rw [h.leibniz_smul_right' x y a, h0, zero_smul, add_zero], fun h ↦
    { lie_smul_eq_mul' := fun a b x ↦ by rw [h0, h0, mul_zero]
      leibniz_mul_right' := fun x a b ↦ by rw [h0, h0, h0, smul_zero, zero_mul, add_zero]
      leibniz_smul_right' := fun x y a ↦ by rw [h a x y, h0, zero_smul, add_zero] }⟩

/-- Construct `LieAlgebra A G` from a zero-anchor `LieRinehartRing A G`. -/
@[reducible] def lieAlgebraOfZeroAnchor [LieRinehartRing A G]
    (h0 : ∀ (x : G) (a : A), ⁅x, a⁆ = 0) : LieAlgebra A G where
  lie_smul := (iff_lie_smul_of_lie_eq_zero h0).mp ‹_›
end ZeroAnchorIff
end LieRinehartRing

namespace LieRinehartAlgebra
/-- Zero-anchor Lie–Rinehart carrier equipping any Lie `A`-algebra `G` with `⁅u, a⁆ = 0` on `A`. -/
@[ext] structure ZeroAnchor (A G : Type*) where
  /-- Underlying element of `G`. -/
  ofLie : G

namespace ZeroAnchor
variable {A G : Type*}
/-- Underlying element of `G` extracted from `ZeroAnchor A G`. -/
def toLie (u : ZeroAnchor A G) : G := u.ofLie
/-- Definitional unfolding of `ZeroAnchor.toLie` as `ZeroAnchor.ofLie`. -/
theorem toLie_def (u : ZeroAnchor A G) : u.toLie = u.ofLie := rfl
@[simp, grind =] theorem toLie_mk (x : G) : (⟨x⟩ : ZeroAnchor A G).toLie = x := rfl
@[simp, grind =] theorem mk_toLie (u : ZeroAnchor A G) : (⟨u.toLie⟩ : ZeroAnchor A G) = u := rfl
/-- Plain equivalence `ZeroAnchor A G ≃ G`. -/
def toLieEquivPlain : ZeroAnchor A G ≃ G := ⟨toLie, ZeroAnchor.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instAddCommGroup [AddCommGroup G] : AddCommGroup (ZeroAnchor A G) :=
  toLieEquivPlain.addCommGroup
instance instSMul {S : Type*} [SMul S G] : SMul S (ZeroAnchor A G) := ⟨fun s u ↦ ⟨s • u.ofLie⟩⟩
@[simp, grind =] theorem ofLie_zero [AddCommGroup G] : (0 : ZeroAnchor A G).ofLie = 0 := rfl
@[simp, grind =] theorem ofLie_add [AddCommGroup G] (u v : ZeroAnchor A G) :
    (u + v).ofLie = u.ofLie + v.ofLie := rfl
@[simp, grind =] theorem ofLie_sub [AddCommGroup G] (u v : ZeroAnchor A G) :
    (u - v).ofLie = u.ofLie - v.ofLie := rfl
@[simp, grind =] theorem ofLie_neg [AddCommGroup G] (u : ZeroAnchor A G) :
    (-u).ofLie = -u.ofLie := rfl
@[simp, grind =] theorem ofLie_smul {S : Type*} [SMul S G] (s : S) (u : ZeroAnchor A G) :
    (s • u).ofLie = s • u.ofLie := rfl
instance instModule {S : Type*} [Semiring S] [AddCommGroup G] [Module S G] :
    Module S (ZeroAnchor A G) :=
  Function.Injective.module S ⟨⟨toLie, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ ZeroAnchor.ext h) fun _ _ ↦ rfl
instance instIsScalarTower {S T : Type*} [SMul S T] [SMul S G] [SMul T G] [IsScalarTower S T G] :
    IsScalarTower S T (ZeroAnchor A G) :=
  ⟨fun s t u ↦ ZeroAnchor.ext (smul_assoc s t u.ofLie)⟩
instance instLieRing [LieRing G] : LieRing (ZeroAnchor A G) where
  bracket u v := ⟨⁅u.ofLie, v.ofLie⁆⟩
  add_lie u v w := ZeroAnchor.ext (add_lie u.ofLie v.ofLie w.ofLie)
  lie_add u v w := ZeroAnchor.ext (lie_add u.ofLie v.ofLie w.ofLie)
  lie_self u := ZeroAnchor.ext (lie_self u.ofLie)
  leibniz_lie u v w := ZeroAnchor.ext (leibniz_lie u.ofLie v.ofLie w.ofLie)
@[simp, grind =] theorem ofLie_lie [LieRing G] (u v : ZeroAnchor A G) :
    ⁅u, v⁆.ofLie = ⁅u.ofLie, v.ofLie⁆ := rfl
instance instLieAlgebra {S : Type*} [CommRing S] [LieRing G] [LieAlgebra S G] :
    LieAlgebra S (ZeroAnchor A G) where
  lie_smul s u v := ZeroAnchor.ext (lie_smul s u.ofLie v.ofLie)
instance instLieRingModule [CommRing A] [LieRing G] : LieRingModule (ZeroAnchor A G) A where
  bracket _ _ := 0; add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm; leibniz_lie _ _ _ := (add_zero 0).symm
@[simp, grind =] theorem lie_base_eq_zero [CommRing A] [LieRing G] (u : ZeroAnchor A G) (a : A) :
    ⁅u, a⁆ = 0 := rfl
instance instLieModule {R : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing G] [LieAlgebra R G] : LieModule R (ZeroAnchor A G) A where
  smul_lie _ _ _ := (smul_zero _).symm; lie_smul _ _ _ := (smul_zero _).symm
instance instLieRinehartRing [CommRing A] [LieRing G] [LieAlgebra A G] :
    LieRinehartRing A (ZeroAnchor A G) :=
  (LieRinehartRing.iff_lie_smul_of_lie_eq_zero fun _ _ ↦ rfl).mpr fun a u v ↦
    ZeroAnchor.ext (lie_smul a u.ofLie v.ofLie)
instance instLieRinehartAlgebra {R : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing G] [LieAlgebra R G] [LieAlgebra A G] [IsScalarTower R A G] :
    LieRinehartAlgebra R A (ZeroAnchor A G) where
/-- Canonical Lie `S`-algebra equivalence `G ≃ₗ⁅S⁆ ZeroAnchor A G`. -/
def lieEquiv {S : Type*} [CommRing S] [LieRing G] [LieAlgebra S G] : G ≃ₗ⁅S⁆ ZeroAnchor A G :=
  { toFun := ZeroAnchor.mk, invFun := toLie, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    map_lie' := rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
/-- `ZeroAnchor.lieEquiv` sends `x : G` to `⟨x⟩`. -/
theorem lieEquiv_def {S : Type*} [CommRing S] [LieRing G] [LieAlgebra S G] (x : G) :
    (lieEquiv (A := A) (S := S) x).ofLie = x := rfl
@[simp, grind =] theorem lieEquiv_apply {S : Type*} [CommRing S] [LieRing G] [LieAlgebra S G]
    (x : G) : lieEquiv (A := A) (S := S) x = ⟨x⟩ := rfl
@[simp, grind =] theorem lieEquiv_symm_apply {S : Type*} [CommRing S] [LieRing G] [LieAlgebra S G]
    (u : ZeroAnchor A G) : (lieEquiv (A := A) (S := S)).symm u = u.ofLie := rfl
end ZeroAnchor

@[simp, grind =] theorem anchor_zeroAnchor_apply {R A G : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [LieRing G] [LieAlgebra R G] [LieAlgebra A G] [IsScalarTower R A G]
    (u : ZeroAnchor A G) : _root_.LieRinehartAlgebra.anchor R A (ZeroAnchor A G) u = 0 := by
  ext; rfl
end LieRinehartAlgebra

namespace AtiyahDerivation
section EndZeroAnchorBridge
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
/-- Base-preserving Lie–Rinehart inclusion of `LieRinehartAlgebra.ZeroAnchor A (Module.End A M)`
into `AtiyahDerivation R A M` as `ker(symbol)`. -/
def ofEndAHom :
    LieRinehartAlgebra.ZeroAnchor A (Module.End A M) →ₗ⁅AlgHom.id R A⁆ AtiyahDerivation R A M :=
  { toFun := fun u ↦ _root_.AtiyahDerivation.ofEndA u.ofLie
    map_add' := fun _ _ ↦ _root_.AtiyahDerivation.ext (fun _ ↦ rfl) (fun _ ↦ by simp)
    map_smul' := fun _ _ ↦ _root_.AtiyahDerivation.ext (fun _ ↦ rfl) (fun _ ↦ by simp)
    map_lie' := _root_.AtiyahDerivation.ext (fun _ ↦ rfl) (fun _ ↦ by simp)
    map_smul_apply' := fun _ _ ↦ _root_.AtiyahDerivation.ext (fun _ ↦ rfl) (fun _ ↦ by simp)
    apply_lie' := fun _ _ ↦ rfl }
@[simp, grind =] theorem ofEndAHom_apply
    (u : LieRinehartAlgebra.ZeroAnchor A (Module.End A M)) (m : M) :
    ofEndAHom (R := R) u m = u.ofLie m := rfl
end EndZeroAnchorBridge
end AtiyahDerivation

namespace TrivSqZeroExt
section LinearProjections
variable (R A M : Type*) [Semiring R] [AddCommMonoid A] [AddCommMonoid M] [Module R A] [Module R M]
/-- Canonical `R`-linear inclusion `A →ₗ[R] TrivSqZeroExt A M` (`a ↦ inl a`). -/
def inlLinear : A →ₗ[R] TrivSqZeroExt A M := { LinearMap.inl R A M with toFun := inl }
/-- Canonical `R`-linear inclusion `M →ₗ[R] TrivSqZeroExt A M` (`m ↦ inr m`). -/
def inrLinear : M →ₗ[R] TrivSqZeroExt A M := { LinearMap.inr R A M with toFun := inr }
/-- Canonical `R`-linear first-coordinate projection `TrivSqZeroExt A M →ₗ[R] A`. -/
def fstLinear : TrivSqZeroExt A M →ₗ[R] A := { LinearMap.fst R A M with toFun := fst }
/-- Canonical `R`-linear second-coordinate projection `TrivSqZeroExt A M →ₗ[R] M`. -/
def sndLinear : TrivSqZeroExt A M →ₗ[R] M := { LinearMap.snd R A M with toFun := snd }
variable {R A M}
@[simp, grind =] theorem inlLinear_apply (a : A) : inlLinear R A M a = inl a := rfl
@[simp, grind =] theorem inrLinear_apply (m : M) : inrLinear R A M m = inr m := rfl
@[simp, grind =] theorem fstLinear_apply (u : TrivSqZeroExt A M) : fstLinear R A M u = u.fst := rfl
@[simp, grind =] theorem sndLinear_apply (u : TrivSqZeroExt A M) : sndLinear R A M u = u.snd := rfl
end LinearProjections

section AtiyahLinear
variable {R A M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
section GroupBase
variable [AddCommGroup A] [Module R A]
/-- Diagonal `R`-linear operator `(a, m) ↦ (σ a, D m)` on `TrivSqZeroExt A M`. -/
def atiyahLinear (σ : Module.End R A) (D : Module.End R M) : Module.End R (TrivSqZeroExt A M) :=
  (inlLinear R A M).comp (σ.comp (fstLinear R A M)) +
    (inrLinear R A M).comp (D.comp (sndLinear R A M))
/-- Explicit sum decomposition of `TrivSqZeroExt.atiyahLinear`. -/
theorem atiyahLinear_def (σ : Module.End R A) (D : Module.End R M) (u : TrivSqZeroExt A M) :
    atiyahLinear σ D u = inl (σ u.fst) + inr (D u.snd) := rfl
@[simp, grind =] theorem fst_atiyahLinear (σ : Module.End R A) (D : Module.End R M)
    (u : TrivSqZeroExt A M) : (atiyahLinear σ D u).fst = σ u.fst := by simp [atiyahLinear_def]
@[simp, grind =] theorem snd_atiyahLinear (σ : Module.End R A) (D : Module.End R M)
    (u : TrivSqZeroExt A M) : (atiyahLinear σ D u).snd = D u.snd := by simp [atiyahLinear_def]
@[simp, grind =] theorem atiyahLinear_inl (σ : Module.End R A) (D : Module.End R M) (a : A) :
    atiyahLinear σ D (inl a) = inl (σ a) := by ext <;> simp
@[simp, grind =] theorem atiyahLinear_inr (σ : Module.End R A) (D : Module.End R M) (m : M) :
    atiyahLinear σ D (inr m) = inr (D m) := by ext <;> simp
end GroupBase

/-- **Square-Zero Extension Leibniz Criterion**: for a symmetric `A`-bimodule `M`, `atiyahLinear
σ D` satisfies the derivation Leibniz rule on `TrivSqZeroExt A M` iff `σ` is an `R`-derivation of
`A` and `D` satisfies the Atiyah Leibniz rule with symbol `σ`. -/
theorem atiyahLinear_leibniz_iff [CommRing A] [Algebra R A]
    [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
    (σ : Module.End R A) (D : Module.End R M) :
    (∀ u v : TrivSqZeroExt A M,
      atiyahLinear σ D (u * v) = u • atiyahLinear σ D v + v • atiyahLinear σ D u) ↔
      (∀ a b : A, σ (a * b) = a • σ b + b • σ a) ∧
        ∀ (a : A) (m : M), D (a • m) = a • D m + σ a • m := by
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_, fun a m ↦ ?_⟩, fun ⟨hσ, hD⟩ u v ↦ ?_⟩
  · simpa [smul_eq_mul] using congrArg fst (h (inl a) (inl b))
  · simpa [inl_mul_inr, smul_eq_mul, op_smul_eq_smul] using congrArg snd (h (inl a) (inr m))
  · ext
    · simpa [smul_eq_mul] using hσ u.fst v.fst
    · simp only [snd_atiyahLinear, fst_atiyahLinear, snd_mul, op_smul_eq_smul, map_add, hD,
        smul_eq_mul, snd_add]; abel
end AtiyahLinear
end TrivSqZeroExt

namespace AtiyahDerivation
section TrivSqZeroExtBridge
variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsCentralScalar A M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
/-- Underlying `TrivSqZeroExt A M` derivation associated to `D : AtiyahDerivation R A M`. -/
def toTrivSqZeroExtDerivationAux (D : AtiyahDerivation R A M) :
    Derivation R (TrivSqZeroExt A M) (TrivSqZeroExt A M) :=
  Derivation.mk' (TrivSqZeroExt.atiyahLinear D.symbol.toLinearMap D.toLinearMap) fun u v ↦
    (TrivSqZeroExt.atiyahLinear_leibniz_iff D.symbol.toLinearMap D.toLinearMap).mpr
      ⟨fun a b ↦ D.symbol.leibniz a b, fun a m ↦ D.leibniz a m⟩ u v
@[simp] theorem fst_toTrivSqZeroExtDerivationAux (D : AtiyahDerivation R A M)
    (u : TrivSqZeroExt A M) : (toTrivSqZeroExtDerivationAux D u).fst = D.symbol u.fst := by
  change (TrivSqZeroExt.atiyahLinear D.symbol.toLinearMap D.toLinearMap u).fst = _; simp
@[simp] theorem snd_toTrivSqZeroExtDerivationAux (D : AtiyahDerivation R A M)
    (u : TrivSqZeroExt A M) : (toTrivSqZeroExtDerivationAux D u).snd = D u.snd := by
  change (TrivSqZeroExt.atiyahLinear D.symbol.toLinearMap D.toLinearMap u).snd = _; simp
/-- Canonical Lie `R`-algebra embedding of `AtiyahDerivation R A M` into the `R`-derivations of
`TrivSqZeroExt A M`, sending `D` to `(a, m) ↦ (D.symbol a, D m)`. -/
def toTrivSqZeroExtDerivation :
    AtiyahDerivation R A M →ₗ⁅R⁆ Derivation R (TrivSqZeroExt A M) (TrivSqZeroExt A M) where
  toFun := toTrivSqZeroExtDerivationAux
  map_add' _ _ := by ext u <;> simp
  map_smul' r D := by
    ext u
    · change (toTrivSqZeroExtDerivationAux (r • D) u).fst =
        (r • toTrivSqZeroExtDerivationAux D u).fst
      rw [fst_toTrivSqZeroExtDerivationAux, _root_.AtiyahDerivation.smul_symbol,
        _root_.TrivSqZeroExt.fst_smul, fst_toTrivSqZeroExtDerivationAux, Algebra.smul_def]
    · simp
  map_lie' {_ _} := by ext u <;> simp [Derivation.commutator_apply]
/-- Underlying linear operator of `toTrivSqZeroExtDerivation D` as `TrivSqZeroExt.atiyahLinear`. -/
theorem toTrivSqZeroExtDerivation_toLinearMap (D : AtiyahDerivation R A M) :
    (toTrivSqZeroExtDerivation D).toLinearMap =
      TrivSqZeroExt.atiyahLinear D.symbol.toLinearMap D.toLinearMap := rfl
@[simp, grind =] theorem fst_toTrivSqZeroExtDerivation (D : AtiyahDerivation R A M)
    (u : TrivSqZeroExt A M) : (toTrivSqZeroExtDerivation D u).fst = D.symbol u.fst :=
  fst_toTrivSqZeroExtDerivationAux D u
@[simp, grind =] theorem snd_toTrivSqZeroExtDerivation (D : AtiyahDerivation R A M)
    (u : TrivSqZeroExt A M) : (toTrivSqZeroExtDerivation D u).snd = D u.snd :=
  snd_toTrivSqZeroExtDerivationAux D u
@[simp, grind =] theorem toTrivSqZeroExtDerivation_inl (D : AtiyahDerivation R A M) (a : A) :
    toTrivSqZeroExtDerivation D (.inl a) = .inl (D.symbol a) := by ext <;> simp
@[simp, grind =] theorem toTrivSqZeroExtDerivation_inr (D : AtiyahDerivation R A M) (m : M) :
    toTrivSqZeroExtDerivation D (.inr m) = .inr (D m) := by ext <;> simp
/-- `toTrivSqZeroExtDerivation` is unconditionally injective for every `(R, A)`-module `M`. -/
theorem toTrivSqZeroExtDerivation_injective :
    Function.Injective (toTrivSqZeroExtDerivation (R := R) (A := A) (M := M)) := fun _ _ h ↦
  _root_.AtiyahDerivation.ext
    (fun m ↦ by simpa using congrArg _root_.TrivSqZeroExt.snd (Derivation.congr_fun h (.inr m)))
    (fun a ↦ by simpa using congrArg _root_.TrivSqZeroExt.fst (Derivation.congr_fun h (.inl a)))
/-- **Image of `toTrivSqZeroExtDerivation`**: an `R`-derivation `δ` of `TrivSqZeroExt A M` comes
from an `AtiyahDerivation R A M` if and only if `δ` preserves `A × {0}` and `{0} × M`. -/
theorem mem_range_toTrivSqZeroExtDerivation_iff
    (δ : Derivation R (TrivSqZeroExt A M) (TrivSqZeroExt A M)) :
    δ ∈ Set.range (toTrivSqZeroExtDerivation (R := R) (A := A) (M := M)) ↔
      (∀ a : A, (δ (_root_.TrivSqZeroExt.inl a)).snd = 0) ∧
        ∀ m : M, (δ (_root_.TrivSqZeroExt.inr m)).fst = 0 := by
  refine ⟨?_, fun ⟨hinl, hinr⟩ ↦ ?_⟩
  · rintro ⟨D, rfl⟩; exact ⟨fun a ↦ by simp, fun m ↦ by simp⟩
  · let σLin : Module.End R A :=
      (TrivSqZeroExt.fstLinear R A M).comp (δ.toLinearMap.comp (TrivSqZeroExt.inlLinear R A M))
    let DLin : Module.End R M :=
      (TrivSqZeroExt.sndLinear R A M).comp (δ.toLinearMap.comp (TrivSqZeroExt.inrLinear R A M))
    have hdiag : δ.toLinearMap = TrivSqZeroExt.atiyahLinear σLin DLin := by
      apply _root_.TrivSqZeroExt.linearMap_ext
      · intro a; ext <;> simp [σLin, hinl a]
      · intro m; ext <;> simp [DLin, hinr m]
    have hleib : ∀ u v : TrivSqZeroExt A M, TrivSqZeroExt.atiyahLinear σLin DLin (u * v) =
        u • TrivSqZeroExt.atiyahLinear σLin DLin v + v • TrivSqZeroExt.atiyahLinear σLin DLin u :=
      fun u v ↦ by rw [← hdiag]; exact δ.leibniz u v
    obtain ⟨hσ, hD⟩ := (TrivSqZeroExt.atiyahLinear_leibniz_iff σLin DLin).mp hleib
    exact ⟨⟨DLin, Derivation.mk' σLin hσ, hD⟩,
      Derivation.ext fun u ↦ LinearMap.congr_fun hdiag.symm u⟩
/-- Subspace-invariance form of `mem_range_toTrivSqZeroExtDerivation_iff` via `Set.MapsTo`. -/
theorem mapsTo_inl_and_inr_iff_mem_range
    (δ : Derivation R (TrivSqZeroExt A M) (TrivSqZeroExt A M)) :
    (Set.MapsTo δ (Set.range _root_.TrivSqZeroExt.inl) (Set.range _root_.TrivSqZeroExt.inl) ∧
      Set.MapsTo δ (Set.range _root_.TrivSqZeroExt.inr) (Set.range _root_.TrivSqZeroExt.inr)) ↔
      δ ∈ Set.range (toTrivSqZeroExtDerivation (R := R) (A := A) (M := M)) := by
  rw [mem_range_toTrivSqZeroExtDerivation_iff]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun a ↦ ?_, fun m ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩⟩
  · rcases h₁ ⟨a, rfl⟩ with ⟨b, hb⟩; simp [← hb]
  · rcases h₂ ⟨m, rfl⟩ with ⟨n, hn⟩; simp [← hn]
  · rintro _ ⟨a, rfl⟩; exact ⟨(δ (.inl a)).fst, by ext <;> simp [h₁ a]⟩
  · rintro _ ⟨m, rfl⟩; exact ⟨(δ (.inr m)).snd, by ext <;> simp [h₂ m]⟩
end TrivSqZeroExtBridge
end AtiyahDerivation

/-! ### 2. Weak homomorphisms of Lie–Rinehart algebras and the weak endomorphism monoid -/

namespace LieRinehartAlgebra
/-- A Lie `R`-algebra homomorphism `f : L →ₗ⁅R⁆ L'` between carriers acting on `A` is a **weak
homomorphism** if it preserves the anchor action on `A`: `∀ x a, ⁅f x, a⁆ = ⁅x, a⁆`. -/
def IsWeakHom (R A L L' : Type*) [CommRing R] [CommRing A]
    [LieRing L] [LieAlgebra R L] [LieRingModule L A]
    [LieRing L'] [LieAlgebra R L'] [LieRingModule L' A] (f : L →ₗ⁅R⁆ L') : Prop :=
  ∀ (x : L) (a : A), ⁅f x, a⁆ = ⁅x, a⁆
/-- Definitional unfolding of `LieRinehartAlgebra.IsWeakHom`. -/
theorem isWeakHom_def {R A L L' : Type*} [CommRing R] [CommRing A]
    [LieRing L] [LieAlgebra R L] [LieRingModule L A]
    [LieRing L'] [LieAlgebra R L'] [LieRingModule L' A] (f : L →ₗ⁅R⁆ L') :
    IsWeakHom R A L L' f ↔ ∀ (x : L) (a : A), ⁅f x, a⁆ = ⁅x, a⁆ := Iff.rfl

section IsWeakHomAnchor
variable {R A L L' : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
  [LieRinehartAlgebra R A L] [LieRing L'] [LieAlgebra R L'] [Module A L'] [LieRingModule L' A]
  [LieRinehartRing A L'] [LieRinehartAlgebra R A L']
/-- Anchor-composition characterization of `IsWeakHom`. -/
theorem isWeakHom_iff_anchor (f : L →ₗ⁅R⁆ L') : IsWeakHom R A L L' f ↔
    (_root_.LieRinehartAlgebra.anchor R A L').toLieHom.comp f =
      (_root_.LieRinehartAlgebra.anchor R A L).toLieHom :=
  ⟨fun hf ↦ by ext x a; exact hf x a, fun hf x a ↦ Derivation.congr_fun (LieHom.congr_fun hf x) a⟩
/-- `R`-linear anchor-composition form of `isWeakHom_iff_anchor`. -/
theorem isWeakHom_iff_anchor_comp_toLinearMap (f : L →ₗ⁅R⁆ L') : IsWeakHom R A L L' f ↔
    (_root_.LieRinehartAlgebra.anchor R A L').toLinearMap.comp f.toLinearMap =
      (_root_.LieRinehartAlgebra.anchor R A L).toLinearMap := by
  rw [isWeakHom_iff_anchor]
  exact ⟨fun h ↦ by ext x a; exact Derivation.congr_fun (LieHom.congr_fun h x) a,
    fun h ↦ by ext x a; exact Derivation.congr_fun (LinearMap.congr_fun h x) a⟩
end IsWeakHomAnchor

/-- Bundled weak homomorphism of Lie–Rinehart algebras preserving Lie brackets and the anchor. -/
structure WeakHom (R A L L' : Type*) [CommRing R] [CommRing A]
    [LieRing L] [LieAlgebra R L] [LieRingModule L A]
    [LieRing L'] [LieAlgebra R L'] [LieRingModule L' A] extends toLieHom : L →ₗ⁅R⁆ L' where
  /-- Anchor compatibility `⁅toLieHom x, a⁆ = ⁅x, a⁆`. -/
  apply_lie' (x : L) (a : A) : ⁅toLieHom x, a⁆ = ⁅x, a⁆

namespace WeakHom
section Basic
variable {R A L L' L'' L''' : Type*} [CommRing R] [CommRing A]
  [LieRing L] [LieAlgebra R L] [LieRingModule L A]
  [LieRing L'] [LieAlgebra R L'] [LieRingModule L' A]
  [LieRing L''] [LieAlgebra R L''] [LieRingModule L'' A]
  [LieRing L'''] [LieAlgebra R L'''] [LieRingModule L''' A]
instance instCoeToLieHom : CoeOut (WeakHom R A L L') (L →ₗ⁅R⁆ L') := ⟨WeakHom.toLieHom⟩
instance instFunLike : FunLike (WeakHom R A L L') L L' where
  coe f := f.toLieHom
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
instance instLinearMapClass : LinearMapClass (WeakHom R A L L') R L L' where
  map_add f := f.toLieHom.map_add'; map_smulₛₗ f := f.toLieHom.map_smul'
@[ext] theorem ext {f g : WeakHom R A L L'} (h : ∀ x : L, f x = g x) : f = g := DFunLike.ext f g h
@[simp, grind =] theorem coe_mk (f : L →ₗ⁅R⁆ L') (hf) : ⇑(⟨f, hf⟩ : WeakHom R A L L') = ⇑f := rfl
@[simp, grind =] theorem coe_toLieHom (f : WeakHom R A L L') : ⇑f.toLieHom = ⇑f := rfl
@[simp, grind =] theorem map_lie (f : WeakHom R A L L') (x y : L) : f ⁅x, y⁆ = ⁅f x, f y⁆ :=
  f.toLieHom.map_lie x y
@[simp, grind =] theorem apply_lie (f : WeakHom R A L L') (x : L) (a : A) : ⁅f x, a⁆ = ⁅x, a⁆ :=
  f.apply_lie' x a
/-- Every bundled `WeakHom` satisfies `IsWeakHom`. -/
theorem isWeakHom (f : WeakHom R A L L') : IsWeakHom R A L L' f.toLieHom := f.apply_lie'
@[simp, grind =] theorem anchor_apply [Algebra R A] [Module A L] [LieRinehartRing A L]
    [LieRinehartAlgebra R A L] [Module A L'] [LieRinehartRing A L'] [LieRinehartAlgebra R A L']
    (f : WeakHom R A L L') (x : L) : _root_.LieRinehartAlgebra.anchor R A L' (f x) =
      _root_.LieRinehartAlgebra.anchor R A L x := by ext a; exact f.apply_lie x a
/-- Identity weak homomorphism on `L`. -/
protected def id : WeakHom R A L L := ⟨LieHom.id, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem id_apply (x : L) : (WeakHom.id : WeakHom R A L L) x = x := rfl
/-- Composition `g.comp f` of weak homomorphisms. -/
protected def comp (g : WeakHom R A L' L'') (f : WeakHom R A L L') : WeakHom R A L L'' :=
  ⟨g.toLieHom.comp f.toLieHom, fun x a ↦ (g.apply_lie (f x) a).trans (f.apply_lie x a)⟩
@[simp, grind =] theorem comp_apply (g : WeakHom R A L' L'') (f : WeakHom R A L L') (x : L) :
    (g.comp f) x = g (f x) := rfl
@[simp, grind =] theorem id_comp (f : WeakHom R A L L') : WeakHom.id.comp f = f := rfl
@[simp, grind =] theorem comp_id (f : WeakHom R A L L') : f.comp WeakHom.id = f := rfl
@[simp, grind =] theorem comp_assoc (h : WeakHom R A L'' L''') (g : WeakHom R A L' L'')
    (f : WeakHom R A L L') : (h.comp g).comp f = h.comp (g.comp f) := rfl
instance instOne : One (WeakHom R A L L) := ⟨WeakHom.id⟩
instance instMul : Mul (WeakHom R A L L) := ⟨WeakHom.comp⟩
/-- **Weak Endomorphism Monoid**: `WeakHom R A L L` is a monoid under composition with identity
`WeakHom.id`. -/
instance instMonoid : Monoid (WeakHom R A L L) where
  mul_assoc _ _ _ := rfl; one_mul _ := rfl; mul_one _ := rfl
instance instIsOneApplyEqSelf : IsOneApplyEqSelf (WeakHom R A L L) where
instance instInhabited : Inhabited (WeakHom R A L L) := ⟨1⟩
/-- Unfolded multiplication `f * g = f.comp g` in `WeakHom R A L L`. -/
theorem mul_def (f g : WeakHom R A L L) : f * g = f.comp g := rfl
/-- Unfolded unit `(1 : WeakHom R A L L) = WeakHom.id`. -/
theorem one_def : (1 : WeakHom R A L L) = WeakHom.id := rfl
@[simp, grind =] theorem mul_apply (f g : WeakHom R A L L) (x : L) : (f * g) x = f (g x) := rfl
/-- A weak homomorphism `f : WeakHom R A L L'` is `A`-linear if `∀ a x, f (a • x) = a • f x`. -/
def IsLinearA [Module A L] [Module A L'] (f : WeakHom R A L L') : Prop :=
  ∀ (a : A) (x : L), f (a • x) = a • f x
/-- Definitional unfolding of `WeakHom.IsLinearA`. -/
theorem isLinearA_def [Module A L] [Module A L'] (f : WeakHom R A L L') :
    f.IsLinearA ↔ ∀ (a : A) (x : L), f (a • x) = a • f x := Iff.rfl
/-- Upgrade an `A`-linear weak homomorphism to `L →ₗ⁅AlgHom.id R A⁆ L'`. -/
def IsLinearA.toHom [Algebra R A] [Module A L] [Module A L'] {f : WeakHom R A L L'}
    (hf : f.IsLinearA) : L →ₗ⁅AlgHom.id R A⁆ L' :=
  ⟨f.toLieHom, hf, fun a x ↦ (f.apply_lie x a).symm⟩
@[simp, grind =] theorem IsLinearA.toHom_apply [Algebra R A] [Module A L] [Module A L']
    {f : WeakHom R A L L'} (hf : f.IsLinearA) (x : L) : hf.toHom x = f x := rfl
end Basic
end WeakHom

section WeakHomBridges
variable {R A L L' : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRing L'] [LieAlgebra R L'] [Module A L'] [LieRingModule L' A]
/-- Forgetful conversion from `L →ₗ⁅AlgHom.id R A⁆ L'` to `WeakHom R A L L'`. -/
def Hom.toWeakHom (f : L →ₗ⁅AlgHom.id R A⁆ L') : WeakHom R A L L' :=
  ⟨f.toLieHom, fun x a ↦ f.apply_lie_id a x⟩
@[simp, grind =] theorem Hom.toWeakHom_apply (f : L →ₗ⁅AlgHom.id R A⁆ L') (x : L) :
    Hom.toWeakHom f x = f x := rfl
/-- Every base-preserving `LieRinehartAlgebra.Hom` gives an `A`-linear `WeakHom`. -/
theorem Hom.isLinearA_toWeakHom (f : L →ₗ⁅AlgHom.id R A⁆ L') : (Hom.toWeakHom f).IsLinearA :=
  f.map_smul_id
/-- Canonical equivalence between `A`-linear weak homomorphisms and `L →ₗ⁅AlgHom.id R A⁆ L'`. -/
def WeakHom.linearAEquivHom :
    { f : WeakHom R A L L' // f.IsLinearA } ≃ (L →ₗ⁅AlgHom.id R A⁆ L') :=
  ⟨fun f ↦ f.2.toHom, fun f ↦ ⟨Hom.toWeakHom f, Hom.isLinearA_toWeakHom f⟩,
    fun _ ↦ by ext; rfl, fun _ ↦ _root_.LieRinehartAlgebra.Hom.ext fun _ ↦ rfl⟩
@[simp, grind =] theorem WeakHom.linearAEquivHom_apply
    (f : { f : WeakHom R A L L' // f.IsLinearA }) (x : L) : linearAEquivHom f x = f.1 x := rfl
@[simp, grind =] theorem WeakHom.linearAEquivHom_symm_apply (f : L →ₗ⁅AlgHom.id R A⁆ L') (x : L) :
    (linearAEquivHom.symm f).1 x = f x := rfl
end WeakHomBridges

section NoZeroWeakHom
variable {R A L L' : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
  [LieRinehartAlgebra R A L] [LieRing L'] [LieAlgebra R L'] [LieRingModule L' A]
/-- Whenever `(anchor R A L).toLieHom ≠ 0`, `0 : L →ₗ⁅R⁆ L'` is not a weak homomorphism. -/
theorem not_isWeakHom_zero_of_anchor_ne_zero
    (h : (_root_.LieRinehartAlgebra.anchor R A L).toLieHom ≠ 0) :
    ¬ IsWeakHom R A L L' 0 := fun h0 ↦ h <| by ext x a; simpa using (h0 x a).symm
/-- Whenever `(anchor R A L).toLieHom ≠ 0`, there is no identically-zero `WeakHom R A L L'`. -/
theorem not_exists_weakHom_eq_zero_of_anchor_ne_zero
    (h : (_root_.LieRinehartAlgebra.anchor R A L).toLieHom ≠ 0) :
    ¬ ∃ f : WeakHom R A L L', ∀ x : L, f x = 0 := by
  rintro ⟨f, hf⟩
  exact not_isWeakHom_zero_of_anchor_ne_zero (L' := L') h fun x a ↦ by
    simpa [hf x] using f.apply_lie x a
end NoZeroWeakHom

/-! ### 3. Weak representations, enveloping & smash dictionaries, and `WRepCat` / `RepCat` -/

section SmashBaseAction
variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- Scoped `UniversalEnvelopingAlgebra R L`-module structure on `A` induced by the anchor. -/
noncomputable scoped instance instModuleUniversalEnvelopingBase :
    Module (UniversalEnvelopingAlgebra R L) A :=
  TauCeti.UniversalEnvelopingAlgebra.asModule R L A

/-- Scoped scalar tower `IsScalarTower R (UniversalEnvelopingAlgebra R L) A`. -/
scoped instance instIsScalarTowerUniversalEnvelopingBase :
    IsScalarTower R (UniversalEnvelopingAlgebra R L) A :=
  TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule R L A

private theorem actMul_comul_mul_aux {u : UniversalEnvelopingAlgebra R L}
    (hu : ∀ x y : A, u • (x * y) = Bialgebra.actMulLinearMap R _ A (Coalgebra.comul u) x y)
    (z : UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) (a b : A) :
    u • Bialgebra.actMulLinearMap R _ A z a b =
      Bialgebra.actMulLinearMap R _ A (Coalgebra.comul u * z) a b := by
  refine z.inductionOn (fun v₁ v₂ ↦ ?_) (fun _ _ ih₁ ih₂ ↦ ?_)
  · rw [Bialgebra.actMulLinearMap_tmul, hu]
    refine (Coalgebra.comul (R := R) u).inductionOn (fun u₁ u₂ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
    · rw [Algebra.TensorProduct.tmul_mul_tmul, Bialgebra.actMulLinearMap_tmul,
        Bialgebra.actMulLinearMap_tmul, mul_smul, mul_smul]
    · rw [map_add, LinearMap.add_apply, LinearMap.add_apply, add_mul, map_add, LinearMap.add_apply,
        LinearMap.add_apply, h₁, h₂]
  · rw [map_add, LinearMap.add_apply, LinearMap.add_apply, smul_add, mul_add, map_add,
      LinearMap.add_apply, LinearMap.add_apply, ih₁, ih₂]

/-- The base algebra `A` of any Lie–Rinehart algebra `(R, A, L)` is a left
`UniversalEnvelopingAlgebra R L`-module algebra via the anchor derivation action. -/
scoped instance instLeftModuleAlgebraUniversalEnvelopingBase :
    Bialgebra.LeftModuleAlgebra R (UniversalEnvelopingAlgebra R L) A where
  smul_mul_eq u a b := by
    revert a b
    refine TauCeti.UniversalEnvelopingAlgebra.induction_ι R L ?_ ?_ ?_ ?_ u
    · intro x a b
      rw [TauCeti.UniversalEnvelopingAlgebra.comul_ι, map_add, LinearMap.add_apply,
        LinearMap.add_apply, Bialgebra.actMulLinearMap_tmul, Bialgebra.actMulLinearMap_tmul]
      simp only [TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul, one_smul,
        _root_.LieRinehartRing.leibniz_mul_right, smul_eq_mul, add_comm]
    · intro r a b
      rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul, map_smul, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        Bialgebra.actMulLinearMap_tmul, one_smul, one_smul]
    · intro u₁ u₂ ih₁ ih₂ a b
      rw [add_smul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ih₁, ih₂]
    · intro u₁ u₂ ih₁ ih₂ a b
      rw [mul_smul, ih₂, Bialgebra.comul_mul, actMul_comul_mul_aux ih₁]
  smul_one_eq u := by
    refine TauCeti.UniversalEnvelopingAlgebra.induction_ι R L ?_ ?_ ?_ ?_ u
    · intro x
      rw [TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul,
        TauCeti.UniversalEnvelopingAlgebra.counit_ι, zero_smul]
      exact (_root_.LieRinehartAlgebra.anchor R A L x).map_one_eq_zero
    · intro r
      rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul, map_smul, Bialgebra.counit_one,
        smul_eq_mul, mul_one]
    · intro u₁ u₂ ih₁ ih₂; rw [add_smul, map_add, add_smul, ih₁, ih₂]
    · intro u₁ u₂ ih₁ ih₂
      rw [mul_smul, ih₂, smul_comm, ih₁, Bialgebra.counit_mul, mul_comm, mul_smul]
end SmashBaseAction

/-- A **weak representation** of `(R, A, L)` on an `(R, A)`-module `M` is a weak homomorphism from
`L` into `AtiyahDerivation R A M`. -/
structure WeakRep (R A L M : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [LieRingModule L A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] where
  /-- Underlying weak homomorphism `L → AtiyahDerivation R A M`. -/
  toWeakHom : WeakHom R A L (AtiyahDerivation R A M)

namespace WeakRep
section Basic
variable {R A L L' M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [LieRingModule L A]
  [LieRing L'] [LieAlgebra R L'] [LieRingModule L' A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
instance instFunLike : FunLike (WeakRep R A L M) L (AtiyahDerivation R A M) where
  coe ρ := ρ.toWeakHom
  coe_injective ρ₁ ρ₂ h := by cases ρ₁; cases ρ₂; congr; exact DFunLike.coe_injective h
instance instLinearMapClass : LinearMapClass (WeakRep R A L M) R L (AtiyahDerivation R A M) where
  map_add ρ := map_add ρ.toWeakHom; map_smulₛₗ ρ := map_smul ρ.toWeakHom
@[simp, grind =] theorem coe_mk (f : WeakHom R A L (AtiyahDerivation R A M)) :
    ⇑(⟨f⟩ : WeakRep R A L M) = ⇑f := rfl
@[simp, grind =] theorem coe_toWeakHom (ρ : WeakRep R A L M) : ⇑ρ.toWeakHom = ⇑ρ := rfl
@[simp, grind =] theorem symbol_apply (ρ : WeakRep R A L M) (x : L) (a : A) :
    (ρ x).symbol a = ⁅x, a⁆ := ρ.toWeakHom.apply_lie x a
/-- Unconditional pointwise extensionality for weak representations. -/
@[ext] theorem ext {ρ₁ ρ₂ : WeakRep R A L M} (h : ∀ (x : L) (m : M), ρ₁ x m = ρ₂ x m) : ρ₁ = ρ₂ :=
  DFunLike.ext ρ₁ ρ₂ fun x ↦ _root_.AtiyahDerivation.ext (h x)
    (fun a ↦ (ρ₁.symbol_apply x a).trans (ρ₂.symbol_apply x a).symm)
@[simp, grind =] theorem map_lie (ρ : WeakRep R A L M) (x y : L) : ρ ⁅x, y⁆ = ⁅ρ x, ρ y⁆ :=
  ρ.toWeakHom.map_lie x y
/-- Commutator formula `ρ ⁅x, y⁆ m = ρ x (ρ y m) - ρ y (ρ x m)` for a weak representation. -/
@[grind =] theorem map_lie_apply (ρ : WeakRep R A L M) (x y : L) (m : M) :
    ρ ⁅x, y⁆ m = ρ x (ρ y m) - ρ y (ρ x m) := by rw [ρ.map_lie, _root_.AtiyahDerivation.lie_apply]
/-- Anchor Leibniz rule `ρ x (a • m) = a • ρ x m + ⁅x, a⁆ • m` for a weak representation. -/
@[grind =] theorem leibniz (ρ : WeakRep R A L M) (x : L) (a : A) (m : M) :
    ρ x (a • m) = a • ρ x m + ⁅x, a⁆ • m := by
  rw [_root_.AtiyahDerivation.leibniz, ρ.symbol_apply]
/-- Pull back a weak representation `ρ : WeakRep R A L' M` along `f : WeakHom R A L L'`. -/
def compWeakHom (ρ : WeakRep R A L' M) (f : WeakHom R A L L') : WeakRep R A L M :=
  ⟨ρ.toWeakHom.comp f⟩
@[simp, grind =] theorem compWeakHom_apply (ρ : WeakRep R A L' M) (f : WeakHom R A L L') (x : L)
    (m : M) : ρ.compWeakHom f x m = ρ (f x) m := rfl
/-- Underlying `LieRingModule L M` induced by `ρ : WeakRep R A L M`. -/
@[reducible] def toLieRingModule (ρ : WeakRep R A L M) : LieRingModule L M where
  bracket x m := ρ x m; add_lie _ _ _ := by simp
  lie_add x m₁ m₂ := (ρ x).toLinearMap.map_add m₁ m₂
  leibniz_lie x y m := by rw [ρ.map_lie_apply, sub_add_cancel]
/-- Underlying `LieModule R L M` proof for `ρ.toLieRingModule`. -/
theorem toLieModule (ρ : WeakRep R A L M) : let _ := ρ.toLieRingModule; LieModule R L M :=
  let _ := ρ.toLieRingModule
  { smul_lie := fun r x m ↦ by change ρ (r • x) m = r • ρ x m; simp
    lie_smul := fun r x m ↦ (ρ x).toLinearMap.map_smul r m }
end Basic

section ToEnd
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [LieRingModule L A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
/-- Forget the symbol to view `ρ : WeakRep R A L M` as `L →ₗ⁅R⁆ Module.End R M`. -/
def toEnd (ρ : WeakRep R A L M) : L →ₗ⁅R⁆ Module.End R M :=
  { toFun := fun x ↦ (ρ x).toLinearMap, map_add' := fun _ _ ↦ by ext; simp
    map_smul' := fun _ _ ↦ by ext; simp
    map_lie' := fun {x y} ↦ by ext m; exact ρ.map_lie_apply x y m }
@[simp, grind =] theorem toEnd_apply (ρ : WeakRep R A L M) (x : L) (m : M) :
    ρ.toEnd x m = ρ x m := rfl
end ToEnd

section OperatorAndSmashDictionary
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
/-- Construct `WeakRep R A L M` from `f : L →ₗ[R] Module.End R M` via commutator and Leibniz. -/
def ofLinearEnd (f : L →ₗ[R] Module.End R M)
    (hlie : ∀ (x y : L) (m : M), f ⁅x, y⁆ m = f x (f y m) - f y (f x m))
    (hleib : ∀ (x : L) (a : A) (m : M), f x (a • m) = a • f x m + ⁅x, a⁆ • m) :
    WeakRep R A L M :=
  ⟨{ toFun := fun x ↦ ⟨f x, _root_.LieRinehartAlgebra.anchor R A L x, hleib x⟩
     map_add' := fun _ _ ↦ _root_.AtiyahDerivation.ext (fun _ ↦ by simp) (fun _ ↦ by simp)
     map_smul' := fun _ _ ↦
       _root_.AtiyahDerivation.ext (fun _ ↦ by simp) (fun _ ↦ by simp [Algebra.smul_def])
     map_lie' := fun {x y} ↦ _root_.AtiyahDerivation.ext (hlie x y) (fun a ↦
       Derivation.congr_fun ((_root_.LieRinehartAlgebra.anchor R A L).toLieHom.map_lie x y) a)
     apply_lie' := fun _ _ ↦ rfl }⟩
@[simp, grind =] theorem ofLinearEnd_apply (f : L →ₗ[R] Module.End R M)
    (hlie : ∀ (x y : L) (m : M), f ⁅x, y⁆ m = f x (f y m) - f y (f x m))
    (hleib : ∀ (x : L) (a : A) (m : M), f x (a • m) = a • f x m + ⁅x, a⁆ • m) (x : L) (m : M) :
    ofLinearEnd f hlie hleib x m = f x m := rfl
/-- Construct `WeakRep R A L M` from `f : L →ₗ⁅R⁆ Module.End R M` satisfying anchor Leibniz. -/
def ofEnd (f : L →ₗ⁅R⁆ Module.End R M)
    (hleib : ∀ (x : L) (a : A) (m : M), f x (a • m) = a • f x m + ⁅x, a⁆ • m) :
    WeakRep R A L M :=
  ofLinearEnd f.toLinearMap (fun x y m ↦ LinearMap.congr_fun (f.map_lie x y) m) hleib
@[simp, grind =] theorem ofEnd_apply (f : L →ₗ⁅R⁆ Module.End R M)
    (hleib : ∀ (x : L) (a : A) (m : M), f x (a • m) = a • f x m + ⁅x, a⁆ • m) (x : L) (m : M) :
    ofEnd f hleib x m = f x m := rfl
/-- **Operator Dictionary**: `WeakRep R A L M` corresponds bijectively to Lie `R`-algebra
homomorphisms `L →ₗ⁅R⁆ Module.End R M` satisfying the anchor Leibniz rule. -/
def equivEnd : WeakRep R A L M ≃ { f : L →ₗ⁅R⁆ Module.End R M //
    ∀ (x : L) (a : A) (m : M), f x (a • m) = a • f x m + ⁅x, a⁆ • m } :=
  ⟨fun ρ ↦ ⟨ρ.toEnd, ρ.leibniz⟩, fun f ↦ ofEnd f.1 f.2, fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
@[simp, grind =] theorem equivEnd_apply (ρ : WeakRep R A L M) (x : L) (m : M) :
    (equivEnd ρ).1 x m = ρ x m := rfl
@[simp, grind =] theorem equivEnd_symm_apply
    (f : { f : L →ₗ⁅R⁆ Module.End R M //
      ∀ (x : L) (a : A) (m : M), f x (a • m) = a • f x m + ⁅x, a⁆ • m }) (x : L) (m : M) :
    equivEnd.symm f x m = f.1 x m := rfl

private noncomputable def smashCovRhs (f : A →ₐ[R] Module.End R M)
    (g : UniversalEnvelopingAlgebra R L →ₐ[R] Module.End R M) (a : A) :
    UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L →ₗ[R] Module.End R M :=
  TensorProduct.lift <| LinearMap.mk₂ R (fun u₁ u₂ ↦ f (u₁ • a) * g u₂)
    (fun _ _ _ ↦ by rw [add_smul, map_add, add_mul])
    (fun _ _ _ ↦ by rw [smul_assoc, map_smul, Algebra.smul_mul_assoc])
    (fun _ _ _ ↦ by rw [map_add, mul_add])
    (fun c _ u₂ ↦ by rw [AlgHom.map_smul_of_tower g c u₂, Algebra.mul_smul_comm])

omit [Module A M] [IsScalarTower R A M] in
private theorem smashCovRhs_mul_aux {f : A →ₐ[R] Module.End R M}
    {g : UniversalEnvelopingAlgebra R L →ₐ[R] Module.End R M} {u : UniversalEnvelopingAlgebra R L}
    (hu : ∀ b : A, g u * f b = smashCovRhs f g b (Coalgebra.comul u))
    (z : UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) (a : A) :
    g u * smashCovRhs f g a z = smashCovRhs f g a (Coalgebra.comul u * z) := by
  refine z.inductionOn (fun v₁ v₂ ↦ ?_) (fun _ _ ih₁ ih₂ ↦ ?_)
  · change g u * (f (v₁ • a) * g v₂) = _
    rw [← mul_assoc, hu (v₁ • a)]
    refine (Coalgebra.comul (R := R) u).inductionOn (fun u₁ u₂ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
    · change (f (u₁ • (v₁ • a)) * g u₂) * g v₂ =
        smashCovRhs f g a ((u₁ ⊗ₜ[R] u₂) * (v₁ ⊗ₜ[R] v₂))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, ← map_mul, ← mul_smul]; rfl
    · rw [map_add, add_mul, add_mul, map_add, h₁, h₂]
  · rw [map_add, mul_add, mul_add, map_add, ih₁, ih₂]

private theorem isCovariantPair_lsmul_lift (ρ : WeakRep R A L M) :
    Bialgebra.SmashProduct.IsCovariantPair (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
      (UniversalEnvelopingAlgebra.lift R ρ.toEnd) := by
  let f : A →ₐ[R] Module.End R M := Algebra.lsmul R R M
  let g : UniversalEnvelopingAlgebra R L →ₐ[R] Module.End R M :=
    UniversalEnvelopingAlgebra.lift R ρ.toEnd
  have hmain : ∀ (u : UniversalEnvelopingAlgebra R L) (a : A),
      g u * f a = smashCovRhs f g a (Coalgebra.comul u) := by
    intro u
    refine TauCeti.UniversalEnvelopingAlgebra.induction_ι R L ?_ ?_ ?_ ?_ u
    · intro x a
      rw [TauCeti.UniversalEnvelopingAlgebra.comul_ι, map_add]
      ext m
      change g (UniversalEnvelopingAlgebra.ι R x) (a • m) =
        (f ((UniversalEnvelopingAlgebra.ι R x) • a) * g 1) m +
          (f ((1 : UniversalEnvelopingAlgebra R L) • a) * g (UniversalEnvelopingAlgebra.ι R x)) m
      rw [TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul, one_smul, map_one, mul_one,
        mul_apply_eq_comp, UniversalEnvelopingAlgebra.lift_ι_apply, toEnd_apply]
      exact (ρ.leibniz x a m).trans (add_comm _ _)
    · intro r a
      rw [Algebra.algebraMap_eq_smul_one, AlgHom.map_smul_of_tower g r 1, map_one,
        Algebra.smul_mul_assoc, one_mul, map_smul, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def, map_smul]
      change r • f a = r • (f ((1 : UniversalEnvelopingAlgebra R L) • a) * g 1)
      rw [one_smul, map_one, mul_one]
    · intro u₁ u₂ ih₁ ih₂ a; rw [map_add, add_mul, map_add, map_add, ih₁, ih₂]
    · intro u₁ u₂ ih₁ ih₂ a
      rw [map_mul, mul_assoc, ih₂, Bialgebra.comul_mul, smashCovRhs_mul_aux ih₁]
  intro u a
  rw [hmain u a, ← (Coalgebra.Repr.arbitrary R u).eq, map_sum]; rfl

private theorem leibniz_of_smashAlgHom
    (Φ : Bialgebra.SmashProduct R A (UniversalEnvelopingAlgebra R L) →ₐ[R] Module.End R M)
    (hΦ : Φ.comp Bialgebra.SmashProduct.includeLeft = Algebra.lsmul R R M)
    (x : L) (a : A) (m : M) :
    Φ (Bialgebra.SmashProduct.includeRight (UniversalEnvelopingAlgebra.ι R x)) (a • m) =
      a • Φ (Bialgebra.SmashProduct.includeRight (UniversalEnvelopingAlgebra.ι R x)) m +
        ⁅x, a⁆ • m := by
  have ha (b : A) (n : M) : Φ (Bialgebra.SmashProduct.includeLeft b) n = b • n :=
    LinearMap.congr_fun (AlgHom.congr_fun hΦ b) n
  let r : Coalgebra.Repr R (UniversalEnvelopingAlgebra.ι R x) Bool :=
    { index := {false, true}
      left := fun b ↦ if b then UniversalEnvelopingAlgebra.ι R x else 1
      right := fun b ↦ if b then 1 else UniversalEnvelopingAlgebra.ι R x
      eq := by
        rw [Finset.sum_pair Bool.false_ne_true, TauCeti.UniversalEnvelopingAlgebra.comul_ι]
        simp [add_comm] }
  have hm := LinearMap.congr_fun ((Bialgebra.SmashProduct.isCovariantPair_comp Φ).mul_eq_sum r a) m
  simp only [AlgHom.comp_apply, mul_apply_eq_comp, ha, r, Finset.sum_pair Bool.false_ne_true,
    Bool.false_eq_true, ↓reduceIte, one_smul, map_one, one_apply_eq_self, LinearMap.add_apply,
    TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul] at hm
  exact hm

private noncomputable def toSmashAlgHom (ρ : WeakRep R A L M) :
    Bialgebra.SmashProduct R A (UniversalEnvelopingAlgebra R L) →ₐ[R] Module.End R M :=
  Bialgebra.SmashProduct.liftEquiv.symm
    ⟨(Algebra.lsmul R R M, UniversalEnvelopingAlgebra.lift R ρ.toEnd), isCovariantPair_lsmul_lift ρ⟩

private theorem toSmashAlgHom_smash (ρ : WeakRep R A L M) (a : A)
    (u : UniversalEnvelopingAlgebra R L) (m : M) :
    toSmashAlgHom ρ (Bialgebra.SmashProduct.smash R a u) m =
      a • UniversalEnvelopingAlgebra.lift R ρ.toEnd u m := by
  rw [toSmashAlgHom, Bialgebra.SmashProduct.liftEquiv_symm_apply, Bialgebra.SmashProduct.lift_smash]
  rfl

private theorem toSmashAlgHom_comp_includeLeft (ρ : WeakRep R A L M) :
    (toSmashAlgHom ρ).comp Bialgebra.SmashProduct.includeLeft = Algebra.lsmul R R M := by
  rw [toSmashAlgHom, Bialgebra.SmashProduct.liftEquiv_symm_apply,
    Bialgebra.SmashProduct.lift_comp_includeLeft]

private theorem toSmashAlgHom_includeRight_ι (ρ : WeakRep R A L M) (x : L) :
    toSmashAlgHom ρ (Bialgebra.SmashProduct.includeRight (UniversalEnvelopingAlgebra.ι R x)) =
      ρ.toEnd x := by
  rw [toSmashAlgHom, Bialgebra.SmashProduct.liftEquiv_symm_apply,
    Bialgebra.SmashProduct.lift_includeRight, UniversalEnvelopingAlgebra.lift_ι_apply]

/-- **Smash Product Weak Representation Dictionary**: weak representations of `(R, A, L)` on `M`
correspond bijectively to `A`-extending `R`-algebra homomorphisms from the smash product
`Bialgebra.SmashProduct R A (UniversalEnvelopingAlgebra R L)` to `Module.End R M`. -/
@[no_expose] noncomputable def equivSmashAlgHom :
    WeakRep R A L M ≃
      { Φ : Bialgebra.SmashProduct R A (UniversalEnvelopingAlgebra R L) →ₐ[R] Module.End R M //
        Φ.comp Bialgebra.SmashProduct.includeLeft = Algebra.lsmul R R M } where
  toFun ρ := ⟨toSmashAlgHom ρ, toSmashAlgHom_comp_includeLeft ρ⟩
  invFun Φ := ofEnd
    (((Bialgebra.SmashProduct.liftEquiv Φ.1).1.2).toLieHom.comp (UniversalEnvelopingAlgebra.ι R))
    fun x a m ↦ leibniz_of_smashAlgHom Φ.1 Φ.2 x a m
  left_inv ρ := ext fun x m ↦ by
    change toSmashAlgHom ρ
      (Bialgebra.SmashProduct.includeRight (UniversalEnvelopingAlgebra.ι R x)) m = ρ x m
    rw [toSmashAlgHom_includeRight_ι, toEnd_apply]
  right_inv Φ := Subtype.ext <| Bialgebra.SmashProduct.algHom_ext
    ((toSmashAlgHom_comp_includeLeft _).trans Φ.2.symm)
    (by
      apply UniversalEnvelopingAlgebra.hom_ext; ext x m
      change (toSmashAlgHom (ofEnd (((Bialgebra.SmashProduct.liftEquiv Φ.1).1.2).toLieHom.comp
          (UniversalEnvelopingAlgebra.ι R)) _)
        (Bialgebra.SmashProduct.includeRight (UniversalEnvelopingAlgebra.ι R x))) m =
        Φ.1 (Bialgebra.SmashProduct.includeRight (UniversalEnvelopingAlgebra.ι R x)) m
      rw [toSmashAlgHom_includeRight_ι]; simp [Bialgebra.SmashProduct.coe_liftEquiv_apply])

@[simp, grind =] theorem equivSmashAlgHom_apply_smash (ρ : WeakRep R A L M) (a : A)
    (u : UniversalEnvelopingAlgebra R L) (m : M) :
    (equivSmashAlgHom ρ).1 (Bialgebra.SmashProduct.smash R a u) m =
      a • UniversalEnvelopingAlgebra.lift R ρ.toEnd u m :=
  toSmashAlgHom_smash ρ a u m

@[grind =] theorem equivSmashAlgHom_apply_includeLeft (ρ : WeakRep R A L M) (a : A) (m : M) :
    (equivSmashAlgHom ρ).1 (Bialgebra.SmashProduct.includeLeft a) m = a • m :=
  LinearMap.congr_fun (AlgHom.congr_fun (equivSmashAlgHom ρ).2 a) m

@[grind =] theorem equivSmashAlgHom_apply_includeRight_ι (ρ : WeakRep R A L M) (x : L) (m : M) :
    (equivSmashAlgHom ρ).1
      (Bialgebra.SmashProduct.includeRight (UniversalEnvelopingAlgebra.ι R x)) m = ρ x m := by
  change (equivSmashAlgHom ρ).1 (Bialgebra.SmashProduct.smash R 1
    (UniversalEnvelopingAlgebra.ι R x)) m = ρ x m
  rw [equivSmashAlgHom_apply_smash, one_smul, UniversalEnvelopingAlgebra.lift_ι_apply, toEnd_apply]

@[simp, grind =] theorem equivSmashAlgHom_symm_apply
    (Φ : { Φ : Bialgebra.SmashProduct R A (UniversalEnvelopingAlgebra R L) →ₐ[R] Module.End R M //
      Φ.comp Bialgebra.SmashProduct.includeLeft = Algebra.lsmul R R M }) (x : L) (m : M) :
    equivSmashAlgHom.symm Φ x m =
      Φ.1 (Bialgebra.SmashProduct.smash R 1
        (UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x))) m := by
  change ((Bialgebra.SmashProduct.liftEquiv Φ.1).1.2 (UniversalEnvelopingAlgebra.ι R x)) m = _
  simp [Bialgebra.SmashProduct.coe_liftEquiv_apply, UniversalEnvelopingAlgebra.ι_apply]
end OperatorAndSmashDictionary

section IsRepAndExamples
variable {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
/-- A weak representation `ρ : WeakRep R A L M` is a (full) **representation** of `(R, A, L)` if
`∀ a x m, ρ (a • x) m = a • ρ x m`. -/
def IsRep (ρ : WeakRep R A L M) : Prop := ∀ (a : A) (x : L) (m : M), ρ (a • x) m = a • ρ x m
/-- Definitional unfolding of `WeakRep.IsRep`. -/
theorem isRep_def (ρ : WeakRep R A L M) :
    ρ.IsRep ↔ ∀ (a : A) (x : L) (m : M), ρ (a • x) m = a • ρ x m := Iff.rfl
/-- `LieRinehartModule A L M` proof induced by a full representation `hρ : ρ.IsRep`. -/
theorem IsRep.toLieRinehartModule {ρ : WeakRep R A L M} (hρ : ρ.IsRep) :
    let _ := ρ.toLieRingModule; LieRinehartModule A L M :=
  let _ := ρ.toLieRingModule
  { smul_lie_eq_smul' := hρ, leibniz_smul' := fun x a m ↦ (ρ.leibniz x a m).trans (add_comm _ _) }

section OverLieRinehartRing
variable [LieRinehartRing A L]
/-- `ρ.IsRep` is equivalent to `A`-linearity of `ρ.toWeakHom`. -/
theorem isRep_iff_isLinearA (ρ : WeakRep R A L M) : ρ.IsRep ↔ ρ.toWeakHom.IsLinearA :=
  ⟨fun hρ a x ↦ _root_.AtiyahDerivation.ext (hρ a x) (fun _ ↦ by simp),
    fun hlin a x m ↦ congrArg (fun D : AtiyahDerivation R A M ↦ D m) (hlin a x)⟩
/-- Equivalence between representations and `L →ₗ⁅AlgHom.id R A⁆ AtiyahDerivation R A M`. -/
def repEquivAtiyahHom :
    { ρ : WeakRep R A L M // ρ.IsRep } ≃ (L →ₗ⁅AlgHom.id R A⁆ AtiyahDerivation R A M) where
  toFun ρ := ((ρ.1.isRep_iff_isLinearA).mp ρ.2).toHom
  invFun f := ⟨⟨Hom.toWeakHom f⟩, fun a x m ↦ congrArg (fun D : AtiyahDerivation R A M ↦ D m)
    (f.map_smul_id a x)⟩
  left_inv _ := by ext; rfl
  right_inv _ := _root_.LieRinehartAlgebra.Hom.ext fun _ ↦ rfl
@[simp, grind =] theorem repEquivAtiyahHom_apply (ρ : { ρ : WeakRep R A L M // ρ.IsRep }) (x : L)
    (m : M) : repEquivAtiyahHom ρ x m = ρ.1 x m := rfl
@[simp, grind =] theorem repEquivAtiyahHom_symm_apply
    (f : L →ₗ⁅AlgHom.id R A⁆ AtiyahDerivation R A M) (x : L) (m : M) :
    (repEquivAtiyahHom.symm f).1 x m = f x m := rfl

section OverLieRinehartAlgebra
variable [LieRinehartAlgebra R A L]
/-- Computable equivalence between `{ρ : WeakRep R A L M // ρ.IsRep}` and flat `(A, L)`-connections
`{conn : Connection R A L M // conn.IsFlat}`. -/
def repEquivFlatConnection :
    { ρ : WeakRep R A L M // ρ.IsRep } ≃
      { conn : _root_.LieRinehartAlgebra.Connection R A L M // conn.IsFlat } where
  toFun ρ := ⟨{ toFun := fun x ↦ (ρ.1 x).toLinearMap, map_add' := fun _ _ ↦ by ext; simp
                map_smul' := fun _ _ ↦ by ext; simp, map_smul_left' := ρ.2
                leibniz' := fun x a m ↦ (ρ.1.leibniz x a m).trans (add_comm _ _) },
    (_root_.LieRinehartAlgebra.Connection.isFlat_iff_map_lie _).mpr ρ.1.map_lie_apply⟩
  invFun conn := ⟨ofLinearEnd conn.1.toLinearMap (conn.1.isFlat_iff_map_lie.mp conn.2)
    (fun x a m ↦ (conn.1.leibniz x a m).trans (add_comm _ _)), conn.1.map_smul_left⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
@[simp, grind =] theorem repEquivFlatConnection_apply (ρ : { ρ : WeakRep R A L M // ρ.IsRep })
    (x : L) (m : M) : (repEquivFlatConnection ρ).1 x m = ρ.1 x m := rfl
@[simp, grind =] theorem repEquivFlatConnection_symm_apply
    (conn : { conn : _root_.LieRinehartAlgebra.Connection R A L M // conn.IsFlat }) (x : L)
    (m : M) : (repEquivFlatConnection.symm conn).1 x m = conn.1 x m := rfl

/-- **Rinehart Enveloping Module Dictionary**: full (`A`-linear) representations of `(R, A, L)` on
`M` correspond bijectively to `A`-extending `R`-algebra homomorphisms from
`EnvelopingAlgebra R A L` to `Module.End R M`. -/
def repEquivEnvelopingAlgHom :
    { ρ : WeakRep R A L M // ρ.IsRep } ≃
      { Φ : _root_.LieRinehartAlgebra.EnvelopingAlgebra R A L →ₐ[R] Module.End R M //
        ∀ (a : A) (m : M),
          Φ (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R A L a) m = a • m } :=
  repEquivFlatConnection.trans _root_.LieRinehartAlgebra.EnvelopingAlgebra.flatConnectionEquivAlgHom

/-- Definitional composition of `repEquivEnvelopingAlgHom` via `repEquivFlatConnection`. -/
theorem repEquivEnvelopingAlgHom_def :
    repEquivEnvelopingAlgHom (R := R) (A := A) (L := L) (M := M) =
      repEquivFlatConnection.trans
        _root_.LieRinehartAlgebra.EnvelopingAlgebra.flatConnectionEquivAlgHom := rfl

@[simp, grind =] theorem repEquivEnvelopingAlgHom_apply_ιA
    (ρ : { ρ : WeakRep R A L M // ρ.IsRep }) (a : A) (m : M) :
    (repEquivEnvelopingAlgHom ρ).1 (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R A L a) m =
      a • m := by simp [repEquivEnvelopingAlgHom_def]

@[simp, grind =] theorem repEquivEnvelopingAlgHom_apply_ιL
    (ρ : { ρ : WeakRep R A L M // ρ.IsRep }) (x : L) (m : M) :
    (repEquivEnvelopingAlgHom ρ).1 (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιL R A L x) m =
      ρ.1 x m := by simp [repEquivEnvelopingAlgHom_def]

@[simp, grind =] theorem repEquivEnvelopingAlgHom_symm_apply
    (Φ : { Φ : _root_.LieRinehartAlgebra.EnvelopingAlgebra R A L →ₐ[R] Module.End R M //
      ∀ (a : A) (m : M),
        Φ (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R A L a) m = a • m })
    (x : L) (m : M) :
    (repEquivEnvelopingAlgHom.symm Φ).1 x m =
      Φ.1 (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιL R A L x) m := by
  simp [repEquivEnvelopingAlgHom_def]

/-- Canonical representation `WeakRep R A L M` associated to `[LieRinehartModule A L M]`. -/
def ofLieRinehartModule [LieRingModule L M] [LieModule R L M] [LieRinehartModule A L M] :
    WeakRep R A L M :=
  (repEquivFlatConnection.symm
    ⟨.ofLieRinehartModule, _root_.LieRinehartAlgebra.Connection.isFlat_ofLieRinehartModule⟩).1
@[simp, grind =] theorem ofLieRinehartModule_apply [LieRingModule L M] [LieModule R L M]
    [LieRinehartModule A L M] (x : L) (m : M) :
    ofLieRinehartModule (R := R) (A := A) (L := L) (M := M) x m = ⁅x, m⁆ := rfl
/-- `WeakRep.ofLieRinehartModule` is always an `A`-linear representation. -/
theorem isRep_ofLieRinehartModule [LieRingModule L M] [LieModule R L M] [LieRinehartModule A L M] :
    (ofLieRinehartModule (R := R) (A := A) (L := L) (M := M)).IsRep := LieRinehartModule.smul_lie
variable (R A L) in
/-- **Natural representation** `(A; α)` of `(R, A, L)` on `A` (`x ↦ a ↦ ⁅x, a⁆`). -/
def natural : WeakRep R A L A := ofLieRinehartModule
@[simp, grind =] theorem natural_apply (x : L) (a : A) : natural R A L x a = ⁅x, a⁆ := rfl
/-- The natural representation `(A; α)` is a full `A`-linear representation. -/
theorem isRep_natural : (natural R A L).IsRep := isRep_ofLieRinehartModule
variable (R A L) in
/-- **Adjoint weak representation** `(L; ad)` of `(R, A, L)` on `L` itself (`x ↦ y ↦ ⁅x, y⁆`). -/
def adjoint : WeakRep R A L L :=
  ofLinearEnd
    { toFun := fun x ↦ ⟨⟨fun y ↦ ⁅x, y⁆, lie_add x⟩, fun r y ↦ lie_smul r x y⟩
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ add_lie x y z
      map_smul' := fun r x ↦ LinearMap.ext fun z ↦ smul_lie r x z }
    (fun x y z ↦ lie_lie x y z) (fun x a y ↦ _root_.LieRinehartRing.leibniz_smul_right x y a)
@[simp, grind =] theorem adjoint_apply (x y : L) : adjoint R A L x y = ⁅x, y⁆ := rfl
end OverLieRinehartAlgebra
end OverLieRinehartRing
end IsRepAndExamples

section MorphismsAndEquivs
variable {R A L M M' M'' : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [LieRingModule L A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  [AddCommGroup M''] [Module R M''] [Module A M''] [IsScalarTower R A M'']
/-- Bundled equivariant `A`-linear homomorphism `(M; ρ) → (M'; ρ')` of weak representations. -/
structure Hom (ρ : WeakRep R A L M) (ρ' : WeakRep R A L M') extends toLinearMap : M →ₗ[A] M' where
  /-- Equivariance `toLinearMap (ρ x m) = ρ' x (toLinearMap m)`. -/
  map_rep' (x : L) (m : M) : toLinearMap (ρ x m) = ρ' x (toLinearMap m)

namespace Hom
variable {ρ : WeakRep R A L M} {ρ' : WeakRep R A L M'} {ρ'' : WeakRep R A L M''}
instance instFunLike : FunLike (Hom ρ ρ') M M' where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
instance instLinearMapClass : LinearMapClass (Hom ρ ρ') A M M' where
  map_add f := f.toLinearMap.map_add'; map_smulₛₗ f := f.toLinearMap.map_smul'
@[ext] theorem ext {f g : Hom ρ ρ'} (h : ∀ m : M, f m = g m) : f = g := DFunLike.ext f g h
@[simp, grind =] theorem coe_mk (f : M →ₗ[A] M') (hf) : ⇑(⟨f, hf⟩ : Hom ρ ρ') = ⇑f := rfl
@[simp, grind =] theorem coe_toLinearMap (f : Hom ρ ρ') : ⇑f.toLinearMap = ⇑f := rfl
@[simp, grind =] theorem map_rep (f : Hom ρ ρ') (x : L) (m : M) : f (ρ x m) = ρ' x (f m) :=
  f.map_rep' x m
/-- Identity morphism on `ρ`. -/
protected def id (ρ : WeakRep R A L M) : Hom ρ ρ := ⟨LinearMap.id, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem id_apply (ρ : WeakRep R A L M) (m : M) : Hom.id ρ m = m := rfl
/-- Composition of morphisms of weak representations. -/
protected def comp (g : Hom ρ' ρ'') (f : Hom ρ ρ') : Hom ρ ρ'' :=
  ⟨g.toLinearMap.comp f.toLinearMap, fun x m ↦ by
    change g (f (ρ x m)) = ρ'' x (g (f m)); rw [f.map_rep, g.map_rep]⟩
@[simp, grind =] theorem comp_apply (g : Hom ρ' ρ'') (f : Hom ρ ρ') (m : M) :
    (g.comp f) m = g (f m) := rfl
/-- `R`-submodule of `L`-equivariant `A`-linear maps in `M →ₗ[A] M'`. -/
def equivariantSubmodule (ρ : WeakRep R A L M) (ρ' : WeakRep R A L M') : Submodule R (M →ₗ[A] M')
    where
  carrier := { f | ∀ (x : L) (m : M), f (ρ x m) = ρ' x (f m) }
  zero_mem' _ _ := by simp
  add_mem' {f g} hf hg x m := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hf, hg, (ρ' x).toLinearMap.map_add]
  smul_mem' r {f} hf x m := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hf, (ρ' x).toLinearMap.map_smul]
/-- Plain equivalence `Hom ρ ρ' ≃ equivariantSubmodule ρ ρ'`. -/
def toSubmoduleEquiv (ρ : WeakRep R A L M) (ρ' : WeakRep R A L M') :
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

/-- Bundled equivariant `A`-linear equivalence `(M; ρ) ≃ (M'; ρ')` of weak representations. -/
structure Equiv (ρ : WeakRep R A L M) (ρ' : WeakRep R A L M') extends toLinearEquiv : M ≃ₗ[A] M'
    where
  /-- Equivariance `toLinearEquiv (ρ x m) = ρ' x (toLinearEquiv m)`. -/
  map_rep' (x : L) (m : M) : toLinearEquiv (ρ x m) = ρ' x (toLinearEquiv m)

namespace Equiv
variable {ρ : WeakRep R A L M} {ρ' : WeakRep R A L M'} {ρ'' : WeakRep R A L M''}
instance instEquivLike : EquivLike (Equiv ρ ρ') M M' where
  coe e := e.toLinearEquiv; inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv; right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h)
instance instLinearEquivClass : LinearEquivClass (Equiv ρ ρ') A M M' where
  map_add e := e.toLinearEquiv.map_add'; map_smulₛₗ e := e.toLinearEquiv.map_smul'
@[ext] theorem ext {e₁ e₂ : Equiv ρ ρ'} (h : ∀ m : M, e₁ m = e₂ m) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
@[simp, grind =] theorem map_rep (e : Equiv ρ ρ') (x : L) (m : M) : e (ρ x m) = ρ' x (e m) :=
  e.map_rep' x m
/-- Forgetful conversion from `WeakRep.Equiv ρ ρ'` to `WeakRep.Hom ρ ρ'`. -/
def toHom (e : Equiv ρ ρ') : Hom ρ ρ' := ⟨e.toLinearEquiv.toLinearMap, e.map_rep'⟩
@[simp, grind =] theorem toHom_apply (e : Equiv ρ ρ') (m : M) : e.toHom m = e m := rfl
/-- Identity equivalence on `ρ`. -/
def refl (ρ : WeakRep R A L M) : Equiv ρ ρ := ⟨LinearEquiv.refl A M, fun _ _ ↦ rfl⟩
/-- Inverse of an equivalence of weak representations. -/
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
/-- Composition of equivalences of weak representations. -/
@[trans] def trans (e₁ : Equiv ρ ρ') (e₂ : Equiv ρ' ρ'') : Equiv ρ ρ'' :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun x m ↦ by
    change e₂ (e₁ (ρ x m)) = ρ'' x (e₂ (e₁ m)); rw [e₁.map_rep, e₂.map_rep]⟩
/-- Upgrade a bijective `WeakRep.Hom ρ ρ'` to `WeakRep.Equiv ρ ρ'`. -/
noncomputable def ofBijective (f : Hom ρ ρ') (hf : Function.Bijective f) : Equiv ρ ρ' :=
  ⟨LinearEquiv.ofBijective f.toLinearMap hf, f.map_rep'⟩
@[simp, grind =] theorem ofBijective_apply (f : Hom ρ ρ') (hf : Function.Bijective f) (m : M) :
    ofBijective f hf m = f m := rfl
end Equiv
end MorphismsAndEquivs
end WeakRep

/-- Bundled category `WRep_R(L)` of weak representations of `(R, A, L)` on `Type w`
`(R, A)`-modules. -/
structure WRepCat (R : Type r) (A : Type u) (L : Type v) [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] : Type (max (w + 1) r u v) where
  /-- Underlying `Type w` module carrier. -/
  carrier : Type w
  [addCommGroup : AddCommGroup carrier]
  [moduleR : Module R carrier]
  [moduleA : Module A carrier]
  [isScalarTower : IsScalarTower R A carrier]
  /-- Weak representation of `(R, A, L)` on `carrier`. -/
  rep : WeakRep R A L carrier

namespace WRepCat
variable {R : Type r} {A : Type u} {L : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
instance instAddCommGroup (M : WRepCat.{w} R A L) : AddCommGroup M.carrier := M.addCommGroup
instance instModuleR (M : WRepCat.{w} R A L) : Module R M.carrier := M.moduleR
instance instModuleA (M : WRepCat.{w} R A L) : Module A M.carrier := M.moduleA
instance instIsScalarTower (M : WRepCat.{w} R A L) : IsScalarTower R A M.carrier := M.isScalarTower
instance instCoeSort : CoeSort (WRepCat.{w} R A L) (Type w) := ⟨WRepCat.carrier⟩
/-- Bundle `ρ : WeakRep R A L M` as an object of `WRepCat.{w} R A L`. -/
abbrev of {M : Type w} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ρ : WeakRep R A L M) : WRepCat.{w} R A L := ⟨M, ρ⟩
/-- Morphism `M ⟶ M'` in `WRepCat.{w} R A L`. -/
@[ext] structure Hom (M M' : WRepCat.{w} R A L) where
  /-- Underlying `A`-linear map `M.carrier →ₗ[A] M'.carrier`. -/
  hom' : M.carrier →ₗ[A] M'.carrier
  /-- Equivariance `hom' (M.rep x m) = M'.rep x (hom' m)`. -/
  comm' : ∀ (x : L) (m : M.carrier), hom' (M.rep x m) = M'.rep x (hom' m)
instance instCategory : Category.{w} (WRepCat.{w} R A L) where
  Hom := Hom; id _ := ⟨LinearMap.id, fun _ _ ↦ rfl⟩
  comp f g := ⟨g.hom'.comp f.hom', fun x m ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, f.comm', g.comm']⟩
instance instConcreteCategory :
    ConcreteCategory.{w} (WRepCat.{w} R A L) (fun M M' ↦ WeakRep.Hom M.rep M'.rep) where
  hom f := ⟨Hom.hom' f, Hom.comm' f⟩; ofHom φ := ⟨φ.toLinearMap, φ.map_rep'⟩
/-- Extract `WeakRep.Hom M.rep M'.rep` from `f : Hom M M'`. -/
abbrev Hom.hom {M M' : WRepCat.{w} R A L} (f : Hom M M') : WeakRep.Hom M.rep M'.rep :=
  ConcreteCategory.hom (C := WRepCat.{w} R A L) f

section OfHom
variable {M M' : Type w} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  {ρ : WeakRep R A L M} {ρ' : WeakRep R A L M'}
/-- View `φ : WeakRep.Hom ρ ρ'` as `of ρ ⟶ of ρ'` in `WRepCat.{w} R A L`. -/
abbrev ofHom (φ : WeakRep.Hom ρ ρ') : of ρ ⟶ of ρ' :=
  ConcreteCategory.ofHom (C := WRepCat.{w} R A L) φ
/-- Direct constructor for `of ρ ⟶ of ρ'` from `f : M →ₗ[A] M'` and `L`-equivariance. -/
def mkHom (f : M →ₗ[A] M') (hf : ∀ (x : L) (m : M), f (ρ x m) = ρ' x (f m)) : of ρ ⟶ of ρ' :=
  ⟨f, hf⟩
end OfHom

@[ext] theorem hom_ext {M M' : WRepCat.{w} R A L} {f g : M ⟶ M'} (h : f.hom = g.hom) : f = g :=
  Hom.ext (congrArg WeakRep.Hom.toLinearMap h)
/-- Elementwise extensionality for morphisms in `WRepCat`. -/
theorem hom_ext_apply {M M' : WRepCat.{w} R A L} {f g : M ⟶ M'} (h : ∀ m : M, f.hom m = g.hom m) :
    f = g := hom_ext (WeakRep.Hom.ext h)
@[simp, grind =] theorem hom_id (M : WRepCat.{w} R A L) :
    (𝟙 M : M ⟶ M).hom = WeakRep.Hom.id M.rep := rfl
@[simp, grind =] theorem hom_comp {M M' M'' : WRepCat.{w} R A L} (f : M ⟶ M') (g : M' ⟶ M'') :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
instance instAddCommGroupHom (M M' : WRepCat.{w} R A L) : AddCommGroup (M ⟶ M') :=
  (ConcreteCategory.homEquiv (X := M) (Y := M')).addCommGroup
instance instModuleHom (M M' : WRepCat.{w} R A L) : Module R (M ⟶ M') :=
  AddEquiv.module R ⟨ConcreteCategory.homEquiv (X := M) (Y := M'), fun _ _ ↦ rfl⟩
@[simp, grind =] theorem hom_zero (M M' : WRepCat.{w} R A L) : (0 : M ⟶ M').hom = 0 := rfl
@[simp, grind =] theorem hom_add {M M' : WRepCat.{w} R A L} (f g : M ⟶ M') :
    (f + g).hom = f.hom + g.hom := rfl
@[simp, grind =] theorem hom_neg {M M' : WRepCat.{w} R A L} (f : M ⟶ M') : (-f).hom = -f.hom := rfl
@[simp, grind =] theorem hom_sub {M M' : WRepCat.{w} R A L} (f g : M ⟶ M') :
    (f - g).hom = f.hom - g.hom := rfl
@[simp, grind =] theorem hom_smul {M M' : WRepCat.{w} R A L} (c : R) (f : M ⟶ M') :
    (c • f).hom = c • f.hom := rfl
instance instPreadditive : Preadditive (WRepCat.{w} R A L) where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ f g h := hom_ext_apply fun m ↦ map_add h.hom (f.hom m) (g.hom m)
  comp_add _ _ _ _ _ _ := hom_ext_apply fun _ ↦ rfl
instance instLinear : CategoryTheory.Linear R (WRepCat.{w} R A L) where
  homModule := instModuleHom
  smul_comp _ _ _ c f g := hom_ext_apply fun m ↦ g.hom.toLinearMap.map_smul_of_tower c (f.hom m)
  comp_smul _ _ _ _ _ _ := hom_ext_apply fun _ ↦ rfl
/-- Convert `e : WeakRep.Equiv M.rep M'.rep` into an isomorphism `M ≅ M'` in `WRepCat`. -/
def mkIso {M M' : WRepCat.{w} R A L} (e : WeakRep.Equiv M.rep M'.rep) : M ≅ M' :=
  ⟨ConcreteCategory.ofHom e.toHom, ConcreteCategory.ofHom (WeakRep.Equiv.symm e).toHom,
    hom_ext_apply e.symm_apply_apply, hom_ext_apply e.apply_symm_apply⟩
@[simp, grind =] theorem mkIso_hom_hom {M M' : WRepCat.{w} R A L}
    (e : WeakRep.Equiv M.rep M'.rep) : (mkIso e).hom.hom = e.toHom := rfl
@[simp, grind =] theorem mkIso_inv_hom {M M' : WRepCat.{w} R A L}
    (e : WeakRep.Equiv M.rep M'.rep) : (mkIso e).inv.hom = (WeakRep.Equiv.symm e).toHom := rfl
/-- Extract `WeakRep.Equiv M.rep M'.rep` from an isomorphism `i : M ≅ M'` in `WRepCat`. -/
def isoToWeakRepEquiv {M M' : WRepCat.{w} R A L} (i : M ≅ M') : WeakRep.Equiv M.rep M'.rep :=
  ⟨LinearEquiv.ofLinearMap i.hom.hom.toLinearMap i.inv.hom.toLinearMap
      (LinearMap.ext fun m' ↦ congrArg (fun k : M' ⟶ M' ↦ k.hom m') i.inv_hom_id)
      (LinearMap.ext fun m ↦ congrArg (fun k : M ⟶ M ↦ k.hom m) i.hom_inv_id),
    i.hom.hom.map_rep'⟩
@[simp, grind =] theorem isoToWeakRepEquiv_apply {M M' : WRepCat.{w} R A L} (i : M ≅ M') (m : M) :
    isoToWeakRepEquiv i m = i.hom.hom m := rfl
instance instReflectsIsomorphismsForget :
    (forget (WRepCat.{w} R A L)).ReflectsIsomorphisms where
  reflects {_ _} f _ := by
    have hbij : Function.Bijective f.hom :=
      (isIso_iff_bijective ((forget (WRepCat.{w} R A L)).map f)).mp inferInstance
    let e := WeakRep.Equiv.ofBijective f.hom hbij
    have hIso : IsIso (mkIso e).hom := inferInstance
    have heq : (mkIso e).hom = f := hom_ext_apply fun _ ↦ rfl
    rwa [heq] at hIso
/-- A morphism in `WRepCat.{w} R A L` is an isomorphism iff its underlying map is bijective. -/
theorem isIso_iff_bijective {M M' : WRepCat.{w} R A L} (f : M ⟶ M') :
    IsIso f ↔ Function.Bijective f.hom := ConcreteCategory.isIso_iff_bijective f
variable (R A L) in
/-- Bundled natural weak representation `(A; α)` in `WRepCat.{u} R A L`. -/
def natural : WRepCat.{u} R A L := of (WeakRep.natural R A L)
variable (R A L) in
/-- Bundled adjoint weak representation `(L; ad)` in `WRepCat.{v} R A L`. -/
def adjoint : WRepCat.{v} R A L := of (WeakRep.adjoint R A L)
instance instInhabited : Inhabited (WRepCat.{u} R A L) := ⟨natural R A L⟩
variable (R A L) in
/-- Forgetful functor `WRepCat.{w} R A L ⥤ ModuleCat.{w} A` forgetting the `L`-action. -/
def forgetToModuleA : WRepCat.{w} R A L ⥤ ModuleCat.{w} A where
  obj M := ModuleCat.of A M.carrier; map f := ModuleCat.ofHom f.hom.toLinearMap
@[simp, grind =] theorem forgetToModuleA_obj_coe (M : WRepCat.{w} R A L) :
    ((forgetToModuleA R A L).obj M : Type w) = M.carrier := rfl
@[simp, grind =] theorem forgetToModuleA_map_hom {M M' : WRepCat.{w} R A L} (f : M ⟶ M') :
    ((forgetToModuleA R A L).map f).hom = f.hom.toLinearMap := rfl
instance instAdditiveForgetToModuleA : (forgetToModuleA.{w} R A L).Additive where
  map_add := ModuleCat.hom_ext rfl
variable (R A L) in
/-- Forgetful functor `WRepCat.{w} R A L ⥤ LieModCat.{w} R L`. -/
def forgetToLieMod : WRepCat.{w} R A L ⥤ LieModCat.{w} R L where
  obj M := @LieModCat.mk R _ L _ _ M.carrier M.addCommGroup M.moduleR
    M.rep.toLieRingModule M.rep.toLieModule
  map {M M'} f :=
    let _ := M.rep.toLieRingModule; let _ := M.rep.toLieModule
    let _ := M'.rep.toLieRingModule; let _ := M'.rep.toLieModule
    ⟨{ __ := f.hom.toLinearMap.restrictScalars R, map_lie' := fun {x m} ↦ f.hom.map_rep x m }⟩
/-- Underlying carrier of `(forgetToLieMod R A L).obj M`. -/
@[grind =] theorem forgetToLieMod_obj_coe (M : WRepCat.{w} R A L) :
    ((forgetToLieMod R A L).obj M : Type w) = M.carrier := rfl
@[simp, grind =] theorem forgetToLieMod_map_toLinearMap {M M' : WRepCat.{w} R A L} (f : M ⟶ M') :
    ((forgetToLieMod R A L).map f).hom.toLinearMap = f.hom.toLinearMap.restrictScalars R := rfl
@[simp, grind =] theorem forgetToLieMod_map_apply {M M' : WRepCat.{w} R A L} (f : M ⟶ M')
    (m : M.carrier) : (forgetToLieMod R A L).map f m = f.hom m := rfl
instance instAdditiveForgetToLieMod : (forgetToLieMod.{w} R A L).Additive where
  map_add := LieModCat.hom_ext_apply fun _ ↦ rfl
instance instLinearForgetToLieMod : Functor.Linear R (forgetToLieMod.{w} R A L) where
  map_smul _ _ := LieModCat.hom_ext_apply fun _ ↦ rfl
end WRepCat

/-- Bundled category `Rep(L)` of full (`A`-linear) representations of `(R, A, L)` on `Type w`
`(R, A)`-modules. -/
structure RepCat (R : Type r) (A : Type u) (L : Type v) [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] extends toWRepCat : WRepCat.{w} R A L where
  /-- Left `A`-linearity `∀ a x m, rep (a • x) m = a • rep x m`. -/
  isRep : toWRepCat.rep.IsRep

namespace RepCat
variable {R : Type r} {A : Type u} {L : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
instance instCoeSort : CoeSort (RepCat.{w} R A L) (Type w) := ⟨fun M ↦ M.toWRepCat.carrier⟩
/-- Bundle `ρ : WeakRep R A L M` and `hρ : ρ.IsRep` as an object of `RepCat.{w} R A L`. -/
abbrev of {M : Type w} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ρ : WeakRep R A L M) (hρ : ρ.IsRep) : RepCat.{w} R A L := ⟨WRepCat.of ρ, hρ⟩
/-- Morphism `M ⟶ M'` in `RepCat.{w} R A L`. -/
@[ext] structure Hom (M M' : RepCat.{w} R A L) where
  /-- Underlying `WRepCat` morphism `M.toWRepCat ⟶ M'.toWRepCat`. -/
  toWRepHom : M.toWRepCat ⟶ M'.toWRepCat
instance instCategory : Category.{w} (RepCat.{w} R A L) where
  Hom := Hom; id M := ⟨𝟙 M.toWRepCat⟩; comp f g := ⟨f.toWRepHom ≫ g.toWRepHom⟩
instance instConcreteCategory :
    ConcreteCategory.{w} (RepCat.{w} R A L) (fun M M' ↦ WeakRep.Hom M.rep M'.rep) where
  hom f := (Hom.toWRepHom f).hom; ofHom φ := ⟨ConcreteCategory.ofHom φ⟩
/-- Extract `WeakRep.Hom M.rep M'.rep` from `f : Hom M M'`. -/
abbrev Hom.hom {M M' : RepCat.{w} R A L} (f : Hom M M') : WeakRep.Hom M.rep M'.rep :=
  ConcreteCategory.hom (C := RepCat.{w} R A L) f

section OfHom
variable {M M' : Type w} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  {ρ : WeakRep R A L M} {ρ' : WeakRep R A L M'} {hρ : ρ.IsRep} {hρ' : ρ'.IsRep}
/-- View `φ : WeakRep.Hom ρ ρ'` as `of ρ hρ ⟶ of ρ' hρ'` in `RepCat.{w} R A L`. -/
abbrev ofHom (φ : WeakRep.Hom ρ ρ') : of ρ hρ ⟶ of ρ' hρ' :=
  ConcreteCategory.ofHom (C := RepCat.{w} R A L) φ
/-- Direct constructor for morphisms in `RepCat` from `f : M →ₗ[A] M'` and `L`-equivariance. -/
def mkHom (f : M →ₗ[A] M') (hf : ∀ (x : L) (m : M), f (ρ x m) = ρ' x (f m)) :
    of ρ hρ ⟶ of ρ' hρ' := ⟨WRepCat.mkHom f hf⟩
end OfHom

@[ext] theorem hom_ext {M M' : RepCat.{w} R A L} {f g : M ⟶ M'} (h : f.hom = g.hom) : f = g :=
  Hom.ext (WRepCat.hom_ext h)
instance instAddCommGroupHom (M M' : RepCat.{w} R A L) : AddCommGroup (M ⟶ M') :=
  (ConcreteCategory.homEquiv (X := M) (Y := M')).addCommGroup
instance instModuleHom (M M' : RepCat.{w} R A L) : Module R (M ⟶ M') :=
  AddEquiv.module R ⟨ConcreteCategory.homEquiv (X := M) (Y := M'), fun _ _ ↦ rfl⟩
instance instPreadditive : Preadditive (RepCat.{w} R A L) where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ f g h := hom_ext (WeakRep.Hom.ext fun m ↦ map_add h.hom (f.hom m) (g.hom m))
  comp_add _ _ _ _ _ _ := hom_ext (WeakRep.Hom.ext fun _ ↦ rfl)
instance instLinear : CategoryTheory.Linear R (RepCat.{w} R A L) where
  homModule := instModuleHom
  smul_comp _ _ _ c f g := hom_ext (WeakRep.Hom.ext fun m ↦
    g.hom.toLinearMap.map_smul_of_tower c (f.hom m))
  comp_smul _ _ _ _ _ _ := hom_ext (WeakRep.Hom.ext fun _ ↦ rfl)
variable (R A L) in
/-- **Subcategory Inclusion**: full and faithful embedding `RepCat.{w} R A L ⥤ WRepCat.{w} R A L`
sending `(M; ρ)` to `(M; ρ)`. -/
def incl : RepCat.{w} R A L ⥤ WRepCat.{w} R A L where
  obj M := M.toWRepCat; map f := f.toWRepHom
@[simp, grind =] theorem incl_obj (M : RepCat.{w} R A L) : (incl R A L).obj M = M.toWRepCat := rfl
@[simp, grind =] theorem incl_map {M M' : RepCat.{w} R A L} (f : M ⟶ M') :
    (incl R A L).map f = f.toWRepHom := rfl
instance instFaithfulIncl : (incl.{w} R A L).Faithful where map_injective h := Hom.ext h
instance instFullIncl : (incl.{w} R A L).Full where map_surjective f := ⟨⟨f⟩, rfl⟩
instance instAdditiveIncl : (incl.{w} R A L).Additive where
  map_add := WRepCat.hom_ext_apply fun _ ↦ rfl
instance instLinearIncl : Functor.Linear R (incl.{w} R A L) where
  map_smul _ _ := WRepCat.hom_ext_apply fun _ ↦ rfl
/-- Convert `e : WeakRep.Equiv M.rep M'.rep` into an isomorphism `M ≅ M'` in `RepCat`. -/
def mkIso {M M' : RepCat.{w} R A L} (e : WeakRep.Equiv M.rep M'.rep) : M ≅ M' :=
  ⟨⟨(WRepCat.mkIso e).hom⟩, ⟨(WRepCat.mkIso e).inv⟩,
    Hom.ext (WRepCat.mkIso e).hom_inv_id, Hom.ext (WRepCat.mkIso e).inv_hom_id⟩
/-- A morphism in `RepCat.{w} R A L` is an isomorphism iff its underlying map is bijective. -/
theorem isIso_iff_bijective {M M' : RepCat.{w} R A L} (f : M ⟶ M') :
    IsIso f ↔ Function.Bijective f.hom := by
  change IsIso f ↔ Function.Bijective ((incl R A L).map f).hom
  rw [← WRepCat.isIso_iff_bijective]
  exact ⟨fun _ ↦ (incl R A L).map_isIso f, fun _ ↦ isIso_of_fully_faithful (incl R A L) f⟩
variable (R A L) in
/-- Bundled natural representation `(A; α)` in `RepCat.{u} R A L`. -/
def natural : RepCat.{u} R A L := of (WeakRep.natural R A L) WeakRep.isRep_natural
instance instInhabited : Inhabited (RepCat.{u} R A L) := ⟨natural R A L⟩
end RepCat

end LieRinehartAlgebra
end Papers.arxiv_1908_02549

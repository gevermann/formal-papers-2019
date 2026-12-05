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

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Papers.arxiv_1908_02549.BoxplusTensor

/-!
# Generalized Shen–Larsson Bifunctors and Left Module Categories

This module formalizes the second half of Section 3.2 of Y. Pei, Y. Sheng, R. Tang, and K. Zhao,
*Actions of monoidal categories and representations of Cartan type Lie algebras*
(`arXiv:1908.02549v3`), over arbitrary commutative rings `R` and `A` (`[Algebra R A]`):
the generalized Shen–Larsson weak representation (`WeakRep.shenLarsson`), its functorial morphisms
and equivariant associator/left-unitor equivalences (`WeakRep.shenLarssonMap`,
`WeakRep.shenLarssonAssocEquiv`, `WeakRep.shenLarssonLidEquiv`), the canonical left module category
action (`shenLarssonLeftAction`) and uncurried bifunctor (`shenLarssonBifunctor`) (Thm. 3.26); the
Shen–Larsson natural functor (`shenLarssonNaturalFunctor`) (Cor. 3.27); the twisting and adjoint
twisting endofunctors (`shenLarssonTwistingFunctor`, `shenLarssonAdjointTwistingFunctor`)
(Cor. 3.28); and `[Nontrivial R]` polynomial witnesses including sharpness of
`WeakRep.isRep_boxplus` (Cor. 3.20, Cor. 3.27). All declarations in this module are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.shenLarsson`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.isRep_shenLarsson`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.shenLarssonMap`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.shenLarssonAssocEquiv`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.shenLarssonLidEquiv`
- `Papers.arxiv_1908_02549.LieRinehartAlgebra.shenLarssonLeftAction`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.shenLarssonBifunctor`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.shenLarssonNaturalFunctor`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.shenLarssonTwistingFunctor`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.shenLarssonAdjointTwistingFunctor`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.shenLarssonTwistingFunctor_eq_actionLeft`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.shenLarssonNaturalFunctor_eq_actionRight`
- `Papers.arxiv_1908_02549.LieRinehartAlgebra.ScalarWeightModule`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.polyDerivCrossedHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.shenLarssonNaturalFunctor_polyDeriv_ne_zero_action`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.not_isRep_boxplus_adjoint_polynomial`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.not_isRep_boxplus_adjoint_polynomial_scalarWeight`

## Source correspondence

- Theorem 3.26 (`\label{bifunctor}`, ll. 868–944): `LieRinehartAlgebra.WeakRep.shenLarsson`,
  `LieRinehartAlgebra.WeakRep.shenLarssonMap`, `LieRinehartAlgebra.WeakRep.shenLarssonAssocEquiv`,
  `LieRinehartAlgebra.WeakRep.shenLarssonLidEquiv`, `LieRinehartAlgebra.shenLarssonLeftAction`,
  `LieRinehartAlgebra.shenLarssonBifunctor`.
- Corollary 3.27 (`\label{Shen-Larsson -functors}`, ll. 948–952):
  `LieRinehartAlgebra.shenLarssonNaturalFunctor`,
  `LieRinehartAlgebra.shenLarssonNaturalFunctor_eq_actionRight`,
  `LieRinehartAlgebra.shenLarssonNaturalFunctor_polyDeriv_ne_zero_action`.
- Corollary 3.28 (`\label{twisting-functors}`, ll. 957–964):
  `LieRinehartAlgebra.shenLarssonTwistingFunctor`,
  `LieRinehartAlgebra.shenLarssonAdjointTwistingFunctor`,
  `LieRinehartAlgebra.shenLarssonTwistingFunctor_eq_actionLeft`.
- Corollary 3.20 (`\label{iterated}`, ll. 755–767) polynomial sharpness witnesses:
  `LieRinehartAlgebra.not_isRep_boxplus_adjoint_polynomial`,
  `LieRinehartAlgebra.not_isRep_boxplus_adjoint_polynomial_scalarWeight`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02549

universe r u v t w w₁ w₂
open CategoryTheory MonoidalCategory
open scoped TensorProduct _root_.LieRinehartAlgebra MonoidalLeftAction

namespace LieRinehartAlgebra

/-! ### 1. Object/morphism/structure maps for the generalized Shen–Larsson bifunctor -/

namespace WeakRep
section ShenLarssonData
variable {R A L g : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L] [LieRing g] [LieAlgebra R g]

/-- Generalized Shen–Larsson weak representation `(V ⊗ M; (ρ ⊞ V) ∘ ι_H)` for a crossed
homomorphism `H : LieAlgebra.CrossedHom (scalarLieAction R A L g).toLieHom`. -/
def shenLarsson {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (H : _root_.LieAlgebra.CrossedHom (scalarLieAction R A L g).toLieHom) (V : Type*)
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
    (ρ : WeakRep R A L M) : WeakRep R A L (RightBaseTensor R A V M) :=
  (ρ.boxplus g V).pullbackGraph (scalarLieAction R A L g) H

section ObjectsAndMaps
variable {V V' M M' : Type*}
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup V'] [Module R V'] [LieRingModule g V'] [LieModule R g V']
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']

section WithH
variable (H : _root_.LieAlgebra.CrossedHom (scalarLieAction R A L g).toLieHom)
/-- Definitional unfolding of `WeakRep.shenLarsson`. -/
theorem shenLarsson_def (ρ : WeakRep R A L M) :
    ρ.shenLarsson H V = (ρ.boxplus g V).pullbackGraph (scalarLieAction R A L g) H := rfl
@[simp, grind =] theorem shenLarsson_apply (ρ : WeakRep R A L M) (x : L)
    (t : RightBaseTensor R A V M) :
    ρ.shenLarsson H V x t = boxplusBase ρ V x t + boxplusFiber R A g V M (H x) t := by
  rw [shenLarsson_def, pullbackGraph_apply, boxplus_def]
theorem shenLarsson_tmul (ρ : WeakRep R A L M) (x : L) (v : V) (m : M) :
    ρ.shenLarsson H V x (RightBaseTensor.tmul v m) =
      RightBaseTensor.tmul v (ρ x m) + boxplusFiber R A g V M (H x) (RightBaseTensor.tmul v m) :=
  by rw [shenLarsson_apply, boxplusBase_tmul]
/-- When `ρ.IsRep` and `H` is `A`-linear, `ρ.shenLarsson H V` is a full `A`-linear
representation. -/
theorem isRep_shenLarsson {ρ : WeakRep R A L M} (hρ : ρ.IsRep)
    (hH : ∀ (a : A) (x : L), H (a • x) = a • H x) : (ρ.shenLarsson H V).IsRep := fun a x t ↦ by
  have hgraph : graphWeakHom (scalarLieAction R A L g) H (a • x) =
      a • graphWeakHom (scalarLieAction R A L g) H x := by ext <;> simp [hH]
  simpa only [shenLarsson_def, pullbackGraph_def, compWeakHom_apply, hgraph] using
    isRep_boxplus (g := g) (V := V) hρ a (graphWeakHom (scalarLieAction R A L g) H x) t
end WithH

theorem shenLarsson_zero_tmul (ρ : WeakRep R A L M) (x : L) (v : V) (m : M) :
    ρ.shenLarsson (0 : _root_.LieAlgebra.CrossedHom (scalarLieAction R A L g).toLieHom) V x
      (RightBaseTensor.tmul v m) = RightBaseTensor.tmul v (ρ x m) := by simp

private lemma map_boxplusFiber (ψ : V →ₗ⁅R,g⁆ V') (φ : M →ₗ[A] M') (z : A ⊗[R] g)
    (t : RightBaseTensor R A V M) :
    RightBaseTensor.map ψ.toLinearMap φ (boxplusFiber R A g V M z t) =
      boxplusFiber R A g V' M' z (RightBaseTensor.map ψ.toLinearMap φ t) := by
  refine z.inductionOn (fun a u ↦ ?_) fun _ _ ih₁ ih₂ ↦ by
    simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  induction t using RightBaseTensor.induction_on with
  | tmul_mem v m =>
    simp only [boxplusFiber_tmul_tmul, RightBaseTensor.map_tmul, LinearMap.map_smul,
      LieModuleHom.coe_toLinearMap, LieModuleHom.map_lie]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

/-- Functorial morphism `ψ ⊗ φ : WeakRep.Hom (ρ.shenLarsson H V) (ρ'.shenLarsson H V')`. -/
def shenLarssonMap (H : _root_.LieAlgebra.CrossedHom (scalarLieAction R A L g).toLieHom)
    {ρ : WeakRep R A L M} {ρ' : WeakRep R A L M'}
    (ψ : V →ₗ⁅R,g⁆ V') (φ : WeakRep.Hom ρ ρ') :
    WeakRep.Hom (ρ.shenLarsson H V) (ρ'.shenLarsson H V') where
  toLinearMap := RightBaseTensor.map ψ.toLinearMap φ.toLinearMap
  map_rep' x t := by
    simp only [shenLarsson_apply, map_add, map_boxplusFiber]; congr 1
    induction t using RightBaseTensor.induction_on with
    | tmul_mem v m =>
      simp only [boxplusBase_tmul, RightBaseTensor.map_tmul, WeakRep.Hom.coe_toLinearMap,
        WeakRep.Hom.map_rep]
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
@[simp, grind =] theorem shenLarssonMap_tmul
    (H : _root_.LieAlgebra.CrossedHom (scalarLieAction R A L g).toLieHom)
    {ρ : WeakRep R A L M} {ρ' : WeakRep R A L M'} (ψ : V →ₗ⁅R,g⁆ V') (φ : WeakRep.Hom ρ ρ')
    (v : V) (m : M) :
    shenLarssonMap H ψ φ (RightBaseTensor.tmul v m) = RightBaseTensor.tmul (ψ v) (φ m) := rfl
end ObjectsAndMaps

section StructureEquivs
variable {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

private lemma assocEquiv_boxplusFiber {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module R V₁] [LieRingModule g V₁] [LieModule R g V₁]
    [AddCommGroup V₂] [Module R V₂] [LieRingModule g V₂] [LieModule R g V₂] (z : A ⊗[R] g)
    (t : RightBaseTensor R A (V₁ ⊗[R] V₂) M) :
    RightBaseTensor.assocEquiv R A V₁ V₂ M (boxplusFiber R A g (V₁ ⊗[R] V₂) M z t) =
      RightBaseTensor.mapRightR (A := A) V₁ ((boxplusFiber R A g V₂ M z).restrictScalars R)
        (RightBaseTensor.assocEquiv R A V₁ V₂ M t) +
        boxplusFiber R A g V₁ (RightBaseTensor R A V₂ M) z
          (RightBaseTensor.assocEquiv R A V₁ V₂ M t) := by
  refine z.inductionOn (fun a u ↦ ?_) fun _ _ ih₁ ih₂ ↦ by
    simp only [map_add, LinearMap.add_apply, ih₁, ih₂, LinearMap.restrictScalars_add,
      RightBaseTensor.mapRightR_add]; abel
  induction t using RightBaseTensor.induction_on with
  | tmul_mem w m =>
    refine w.inductionOn (fun v₁ v₂ ↦ ?_) fun _ _ ih₁ ih₂ ↦ by
      rw [RightBaseTensor.add_tmul]; simp only [map_add, ih₁, ih₂]; abel
    simp only [boxplusFiber_tmul_tmul, TensorProduct.LieModule.lie_tmul_right,
      RightBaseTensor.assocEquiv_tmul, RightBaseTensor.mapRightR_tmul,
      LinearMap.restrictScalars_apply, RightBaseTensor.smul_tmul]
    rw [RightBaseTensor.add_tmul, map_add, RightBaseTensor.assocEquiv_tmul,
      RightBaseTensor.assocEquiv_tmul, add_comm]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; abel

private lemma boxplusFiber_trivial_eq_zero (z : A ⊗[R] g)
    (t : RightBaseTensor R A (TrivialLieModule R g R) M) :
    boxplusFiber R A g (TrivialLieModule R g R) M z t = 0 := by
  refine z.inductionOn (fun a u ↦ ?_) fun _ _ ih₁ ih₂ ↦ by
    simp only [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
  induction t using RightBaseTensor.induction_on with
  | tmul_mem r m => simp only [boxplusFiber_tmul_tmul, trivial_lie_zero, RightBaseTensor.zero_tmul]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]

section WithH
variable (H : _root_.LieAlgebra.CrossedHom (scalarLieAction R A L g).toLieHom)

/-- Equivariant associator `WeakRep.Equiv` identifying `ρ.shenLarsson H (V₁ ⊗[R] V₂)` with
`(ρ.shenLarsson H V₂).shenLarsson H V₁`. -/
def shenLarssonAssocEquiv (V₁ V₂ : Type*)
    [AddCommGroup V₁] [Module R V₁] [LieRingModule g V₁] [LieModule R g V₁]
    [AddCommGroup V₂] [Module R V₂] [LieRingModule g V₂] [LieModule R g V₂]
    (ρ : WeakRep R A L M) :
    WeakRep.Equiv (ρ.shenLarsson H (V₁ ⊗[R] V₂)) ((ρ.shenLarsson H V₂).shenLarsson H V₁) where
  toLinearEquiv := RightBaseTensor.assocEquiv R A V₁ V₂ M
  map_rep' x t := by
    simp only [shenLarsson_apply, map_add, assocEquiv_boxplusFiber]
    have hbase : RightBaseTensor.assocEquiv R A V₁ V₂ M (boxplusBase ρ (V₁ ⊗[R] V₂) x t) +
        RightBaseTensor.mapRightR (A := A) V₁ ((boxplusFiber R A g V₂ M (H x)).restrictScalars R)
          (RightBaseTensor.assocEquiv R A V₁ V₂ M t) =
      boxplusBase (ρ.shenLarsson H V₂) V₁ x (RightBaseTensor.assocEquiv R A V₁ V₂ M t) := by
      induction t using RightBaseTensor.induction_on with
      | tmul_mem w m =>
        refine w.inductionOn (fun v₁ v₂ ↦ ?_) fun _ _ ih₁ ih₂ ↦ by
          rw [RightBaseTensor.add_tmul]; simp only [map_add, ← ih₁, ← ih₂]; abel
        simp only [boxplusBase_tmul, RightBaseTensor.assocEquiv_tmul,
          RightBaseTensor.mapRightR_tmul, LinearMap.restrictScalars_apply, shenLarsson_tmul,
          RightBaseTensor.tmul_add]
      | add _ _ ih₁ ih₂ => simp only [map_add, ← ih₁, ← ih₂]; abel
    rw [← add_assoc, hbase]

section AssocAPI
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁] [LieRingModule g V₁] [LieModule R g V₁]
  [AddCommGroup V₂] [Module R V₂] [LieRingModule g V₂] [LieModule R g V₂]
@[simp, grind =] theorem shenLarssonAssocEquiv_tmul (ρ : WeakRep R A L M) (v₁ : V₁) (v₂ : V₂)
    (m : M) : shenLarssonAssocEquiv H V₁ V₂ ρ (RightBaseTensor.tmul (v₁ ⊗ₜ[R] v₂) m) =
      RightBaseTensor.tmul v₁ (RightBaseTensor.tmul v₂ m) := rfl
@[simp, grind =] theorem shenLarssonAssocEquiv_symm_tmul (ρ : WeakRep R A L M) (v₁ : V₁) (v₂ : V₂)
    (m : M) : (shenLarssonAssocEquiv H V₁ V₂ ρ).symm
        (RightBaseTensor.tmul v₁ (RightBaseTensor.tmul v₂ m)) =
      RightBaseTensor.tmul (v₁ ⊗ₜ[R] v₂) m := rfl
end AssocAPI

/-- Equivariant left-unitor `WeakRep.Equiv` identifying `ρ.shenLarsson H (TrivialLieModule R g R)`
with `ρ`. -/
def shenLarssonLidEquiv (ρ : WeakRep R A L M) :
    WeakRep.Equiv (ρ.shenLarsson H (TrivialLieModule R g R)) ρ where
  toLinearEquiv := RightBaseTensor.lidTrivialEquiv R A M g
  map_rep' x t := by
    simp only [shenLarsson_apply, boxplusFiber_trivial_eq_zero, add_zero]
    induction t using RightBaseTensor.induction_on with
    | tmul_mem r m =>
      simp only [boxplusBase_tmul, RightBaseTensor.lidTrivialEquiv_tmul]
      exact ((ρ x).toLinearMap.map_smul (TrivialLieModule.equiv R g R r) m).symm
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
@[simp, grind =] theorem shenLarssonLidEquiv_tmul (ρ : WeakRep R A L M)
    (r : TrivialLieModule R g R) (m : M) :
    shenLarssonLidEquiv H ρ (RightBaseTensor.tmul r m) = TrivialLieModule.equiv R g R r • m := rfl
@[simp, grind =] theorem shenLarssonLidEquiv_symm_apply (ρ : WeakRep R A L M) (m : M) :
    (shenLarssonLidEquiv H ρ).symm m =
      RightBaseTensor.tmul ((TrivialLieModule.equiv R g R).symm 1) m := rfl
end WithH
end StructureEquivs
end ShenLarssonData
end WeakRep

/-! ### 2. Left module category `MonoidalLeftAction`, bifunctor, and induced functors -/

section MonoidalActionAndBifunctor
variable {R : Type r} {A : Type u} {L : Type v} {g : Type t}
  [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L] [LieRing g] [LieAlgebra R g]

/-- Morphisms in `WRepCat` out of `RightBaseTensor R A V M` agree on pure tensors. -/
theorem WRepCat.rightBaseTensor_hom_ext {V M : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {ρ : WeakRep R A L (RightBaseTensor R A V M)} {N : WRepCat.{_} R A L}
    {f g' : WRepCat.of ρ ⟶ N}
    (h : ∀ (v : V) (m : M), f.hom (RightBaseTensor.tmul v m) = g'.hom (RightBaseTensor.tmul v m)) :
    f = g' :=
  WRepCat.hom_ext <| WeakRep.Hom.ext <| LinearMap.congr_fun <| RightBaseTensor.linearMap_ext h
/-- Morphisms in `WRepCat` out of `RightBaseTensor R A (V₁ ⊗[R] V₂) M` agree on pure tensors. -/
theorem WRepCat.rightBaseTensor_tensor_hom_ext {V₁ V₂ M : Type*} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] {ρ : WeakRep R A L (RightBaseTensor R A (V₁ ⊗[R] V₂) M)}
    {N : WRepCat.{_} R A L} {f g' : WRepCat.of ρ ⟶ N}
    (h : ∀ (v₁ : V₁) (v₂ : V₂) (m : M),
      f.hom (RightBaseTensor.tmul (v₁ ⊗ₜ[R] v₂) m) =
        g'.hom (RightBaseTensor.tmul (v₁ ⊗ₜ[R] v₂) m)) : f = g' :=
  WRepCat.hom_ext <| WeakRep.Hom.ext <| LinearMap.congr_fun <|
    RightBaseTensor.linearMap_ext_tensor h

section WithCrossedHom
variable (H : _root_.LieAlgebra.CrossedHom (scalarLieAction R A L g).toLieHom)

/-- **Generalized Shen–Larsson Left Module Category**: `H` equips `WRepCat.{max r w} R A L` with a
canonical `MonoidalCategory.MonoidalLeftAction` of `LieModCat.{r} R g`. -/
@[instance_reducible] noncomputable def shenLarssonLeftAction :
    MonoidalCategory.MonoidalLeftAction
      (LieModCat.{r} R g) (WRepCat.{max r w} R A L) where
  actionObj V M := WRepCat.of (M.rep.shenLarsson H V)
  actionHomLeft ψ M := WRepCat.ofHom (WeakRep.shenLarssonMap H ψ.hom (WeakRep.Hom.id M.rep))
  actionHomRight V _ _ φ := WRepCat.ofHom (WeakRep.shenLarssonMap H (1 : V →ₗ⁅R,g⁆ V) φ.hom)
  actionHom ψ φ := WRepCat.ofHom (WeakRep.shenLarssonMap H ψ.hom φ.hom)
  actionAssocIso V₁ V₂ M := WRepCat.mkIso (WeakRep.shenLarssonAssocEquiv H V₁ V₂ M.rep)
  actionUnitIso M := WRepCat.mkIso (WeakRep.shenLarssonLidEquiv H M.rep)
  actionHom_def _ _ := WRepCat.rightBaseTensor_hom_ext fun _ _ ↦ rfl
  actionHomRight_id _ _ := WRepCat.rightBaseTensor_hom_ext fun _ _ ↦ rfl
  id_actionHomLeft _ _ := WRepCat.rightBaseTensor_hom_ext fun _ _ ↦ rfl
  actionHom_comp _ _ _ _ := WRepCat.rightBaseTensor_hom_ext fun _ _ ↦ rfl
  actionAssocIso_hom_naturality _ _ _ := WRepCat.rightBaseTensor_tensor_hom_ext fun _ _ _ ↦ rfl
  actionUnitIso_hom_naturality φ := WRepCat.rightBaseTensor_hom_ext fun r m ↦
    φ.hom.toLinearMap.map_smul_of_tower (TrivialLieModule.equiv R g R r) m
  whiskerLeft_actionHomLeft _ _ _ _ _ := WRepCat.rightBaseTensor_tensor_hom_ext fun _ _ _ ↦ rfl
  whiskerRight_actionHomLeft _ _ _ := WRepCat.rightBaseTensor_tensor_hom_ext fun _ _ _ ↦ rfl
  associator_actionHom _ _ _ _ := WRepCat.hom_ext <| WeakRep.Hom.ext <| LinearMap.congr_fun <|
    RightBaseTensor.linearMap_ext_tensor_tensor fun _ _ _ _ ↦ rfl
  leftUnitor_actionHom _ _ := WRepCat.rightBaseTensor_tensor_hom_ext fun r v m ↦
    (RightBaseTensor.smul_tmul_R (TrivialLieModule.equiv R g R r) v m).symm
  rightUnitor_actionHom _ _ := WRepCat.rightBaseTensor_tensor_hom_ext fun v r m ↦
    RightBaseTensor.tmul_smul_R (TrivialLieModule.equiv R g R r) v m

/-- Uncurried generalized Shen–Larsson bifunctor on `LieModCat × WRepCat`. -/
def shenLarssonBifunctor :
    LieModCat.{w₁} R g × WRepCat.{max w₁ w₂} R A L ⥤ WRepCat.{max w₁ w₂} R A L where
  obj p := WRepCat.of (p.2.rep.shenLarsson H p.1)
  map f := WRepCat.ofHom (WeakRep.shenLarssonMap H f.1.hom f.2.hom)
  map_id _ := WRepCat.rightBaseTensor_hom_ext fun _ _ ↦ rfl
  map_comp _ _ := WRepCat.rightBaseTensor_hom_ext fun _ _ ↦ rfl
@[simp, grind =] theorem shenLarssonBifunctor_obj (V : LieModCat.{w₁} R g)
    (M : WRepCat.{max w₁ w₂} R A L) :
    (shenLarssonBifunctor.{r, u, v, t, w₁, w₂} H).obj (V, M) =
      WRepCat.of (M.rep.shenLarsson H V) := rfl
@[grind =] theorem shenLarssonBifunctor_map_tmul {V V' : LieModCat.{w₁} R g}
    {M M' : WRepCat.{max w₁ w₂} R A L} (ψ : V ⟶ V') (φ : M ⟶ M') (v : V) (m : M) :
    ((shenLarssonBifunctor.{r, u, v, t, w₁, w₂} H).map (X := (V, M)) (Y := (V', M')) (ψ, φ)).hom
      (RightBaseTensor.tmul v m) = RightBaseTensor.tmul (ψ.hom v) (φ.hom m) := rfl
/-- Shen–Larsson functor fixing `WRepCat.natural R A L` in the second argument. -/
def shenLarssonNaturalFunctor : LieModCat.{w} R g ⥤ WRepCat.{max w u} R A L where
  obj V := WRepCat.of ((WeakRep.natural R A L).shenLarsson H V)
  map ψ := WRepCat.ofHom (WeakRep.shenLarssonMap H ψ.hom (WeakRep.Hom.id _))
  map_id _ := WRepCat.rightBaseTensor_hom_ext fun _ _ ↦ rfl
  map_comp _ _ := WRepCat.rightBaseTensor_hom_ext fun _ _ ↦ rfl
@[simp, grind =] theorem shenLarssonNaturalFunctor_obj (V : LieModCat.{w} R g) :
    (shenLarssonNaturalFunctor.{r, u, v, t, w} H).obj V =
      WRepCat.of ((WeakRep.natural R A L).shenLarsson H V) := rfl
@[grind =] theorem shenLarssonNaturalFunctor_map_tmul {V V' : LieModCat.{w} R g}
    (ψ : V ⟶ V') (v : V) (a : A) :
    ((shenLarssonNaturalFunctor.{r, u, v, t, w} H).map ψ).hom (RightBaseTensor.tmul v a) =
      RightBaseTensor.tmul (ψ.hom v) a := rfl
/-- `shenLarssonNaturalFunctor H` is an additive functor. -/
instance instAdditiveShenLarssonNaturalFunctor :
    (shenLarssonNaturalFunctor.{r, u, v, t, w} H).Additive where
  map_add := WRepCat.rightBaseTensor_hom_ext fun _ _ ↦ RightBaseTensor.add_tmul _ _ _
/-- `shenLarssonNaturalFunctor H` is an `R`-linear functor. -/
instance instLinearShenLarssonNaturalFunctor :
    Functor.Linear R (shenLarssonNaturalFunctor.{r, u, v, t, w} H) where
  map_smul ψ r := WRepCat.rightBaseTensor_hom_ext fun v a ↦
    (RightBaseTensor.smul_tmul_R r (ψ.hom v) a).symm

/-- Shen–Larsson twisting endofunctor
`WRepCat.{max w₁ w₂} R A L ⥤ WRepCat.{max w₁ w₂} R A L` for a fixed `V : LieModCat R g`. -/
def shenLarssonTwistingFunctor (V : LieModCat.{w₁} R g) :
    WRepCat.{max w₁ w₂} R A L ⥤ WRepCat.{max w₁ w₂} R A L where
  obj M := WRepCat.of (M.rep.shenLarsson H V)
  map φ := WRepCat.ofHom (WeakRep.shenLarssonMap H (1 : V →ₗ⁅R,g⁆ V) φ.hom)
  map_id _ := WRepCat.rightBaseTensor_hom_ext fun _ _ ↦ rfl
  map_comp _ _ := WRepCat.rightBaseTensor_hom_ext fun _ _ ↦ rfl
@[simp, grind =] theorem shenLarssonTwistingFunctor_obj (V : LieModCat.{w₁} R g)
    (M : WRepCat.{max w₁ w₂} R A L) :
    (shenLarssonTwistingFunctor.{r, u, v, t, w₁, w₂} H V).obj M =
      WRepCat.of (M.rep.shenLarsson H V) := rfl
@[grind =] theorem shenLarssonTwistingFunctor_map_tmul (V : LieModCat.{w₁} R g)
    {M M' : WRepCat.{max w₁ w₂} R A L} (φ : M ⟶ M') (v : V) (m : M) :
    ((shenLarssonTwistingFunctor.{r, u, v, t, w₁, w₂} H V).map φ).hom (RightBaseTensor.tmul v m) =
      RightBaseTensor.tmul v (φ.hom m) := rfl
/-- `shenLarssonTwistingFunctor H V` is an additive functor. -/
instance instAdditiveShenLarssonTwistingFunctor (V : LieModCat.{w₁} R g) :
    (shenLarssonTwistingFunctor.{r, u, v, t, w₁, w₂} H V).Additive where
  map_add := WRepCat.rightBaseTensor_hom_ext fun _ _ ↦ RightBaseTensor.tmul_add _ _ _
/-- `shenLarssonTwistingFunctor H V` is an `R`-linear functor. -/
instance instLinearShenLarssonTwistingFunctor (V : LieModCat.{w₁} R g) :
    Functor.Linear R (shenLarssonTwistingFunctor.{r, u, v, t, w₁, w₂} H V) where
  map_smul φ r := WRepCat.rightBaseTensor_hom_ext fun v m ↦
    RightBaseTensor.ext (TensorProduct.smul_tmul' r (φ.hom m) v)

/-- Adjoint twisting endofunctor specializing `shenLarssonTwistingFunctor H` to
`LieModCat.adjoint R g`. -/
def shenLarssonAdjointTwistingFunctor : WRepCat.{max t w} R A L ⥤ WRepCat.{max t w} R A L :=
  shenLarssonTwistingFunctor.{r, u, v, t, t, w} H (LieModCat.adjoint R g)
/-- Definitional unfolding of `shenLarssonAdjointTwistingFunctor`. -/
theorem shenLarssonAdjointTwistingFunctor_def :
    shenLarssonAdjointTwistingFunctor.{r, u, v, t, w} H =
      shenLarssonTwistingFunctor.{r, u, v, t, t, w} H (LieModCat.adjoint R g) := rfl
@[simp, grind =] theorem shenLarssonAdjointTwistingFunctor_obj (M : WRepCat.{max t w} R A L) :
    (shenLarssonAdjointTwistingFunctor.{r, u, v, t, w} H).obj M =
      WRepCat.of (M.rep.shenLarsson H (LieModCat.adjoint R g)) := rfl
@[grind =] theorem shenLarssonAdjointTwistingFunctor_map_tmul
    {M M' : WRepCat.{max t w} R A L} (φ : M ⟶ M') (u : g) (m : M) :
    ((shenLarssonAdjointTwistingFunctor.{r, u, v, t, w} H).map φ).hom
        (RightBaseTensor.tmul (V := LieModCat.adjoint R g) u m) =
      RightBaseTensor.tmul (V := LieModCat.adjoint R g) u (φ.hom m) := rfl
/-- `shenLarssonTwistingFunctor H V` equals `MonoidalLeftAction.actionLeft` from
`shenLarssonLeftAction H`. -/
theorem shenLarssonTwistingFunctor_eq_actionLeft (V : LieModCat.{r} R g) :
    shenLarssonTwistingFunctor.{r, u, v, t, r, w} H V =
      let _ := shenLarssonLeftAction.{r, u, v, t, w} H
      MonoidalLeftAction.actionLeft (WRepCat.{max r w} R A L) V :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    let _ := shenLarssonLeftAction.{r, u, v, t, w} H; rfl
end WithCrossedHom
end MonoidalActionAndBifunctor

section SameUniverseActionRight
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {L : Type v} [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L] {g : Type t} [LieRing g] [LieAlgebra R g]
/-- When `R` and `A` live in `Type u`, `shenLarssonNaturalFunctor H` equals
`MonoidalLeftAction.actionRight (WRepCat.natural R A L)` from `shenLarssonLeftAction H`. -/
theorem shenLarssonNaturalFunctor_eq_actionRight
    (H : _root_.LieAlgebra.CrossedHom (scalarLieAction R A L g).toLieHom) :
    shenLarssonNaturalFunctor.{u, u, v, t, u} H =
      let _ := shenLarssonLeftAction.{u, u, v, t, u} H
      MonoidalLeftAction.actionRight (C := LieModCat.{u} R g) (WRepCat.natural R A L) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    let _ := shenLarssonLeftAction.{u, u, v, t, u} H; rfl
end SameUniverseActionRight

/-! ### 3. `[Nontrivial R]` witnesses on `Polynomial R` -/

section PolynomialWitnesses
open scoped Polynomial

/-- Rank-`1` carrier over a commutative ring `R` equipped with the multiplication Lie action
`⁅r, ⟨s⟩⁆ = ⟨r * s⟩` of the abelian Lie algebra `R`. -/
@[ext] structure ScalarWeightModule (R : Type u) [CommRing R] where
  /-- Underlying scalar in `R`. -/
  val : R

namespace ScalarWeightModule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Type u} [CommRing R]
/-- Plain equivalence `ScalarWeightModule R ≃ R`. -/
def toRingEquivPlain : ScalarWeightModule R ≃ R :=
  ⟨val, ScalarWeightModule.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Additive commutative group structure on `ScalarWeightModule R`. -/
instance instAddCommGroup : AddCommGroup (ScalarWeightModule R) := toRingEquivPlain.addCommGroup
/-- `R`-module structure on `ScalarWeightModule R`. -/
instance instModule : Module R (ScalarWeightModule R) :=
  AddEquiv.module R ⟨toRingEquivPlain, fun _ _ ↦ rfl⟩
/-- Weight-`1` multiplication Lie action `⁅r, ⟨s⟩⁆ = ⟨r * s⟩` on `ScalarWeightModule R`. -/
instance instLieRingModule : LieRingModule R (ScalarWeightModule R) where
  bracket r v := ⟨r * v.val⟩
  add_lie r₁ r₂ v := ScalarWeightModule.ext (add_mul r₁ r₂ v.val)
  lie_add r v₁ v₂ := ScalarWeightModule.ext (mul_add r v₁.val v₂.val)
  leibniz_lie r₁ r₂ v := ScalarWeightModule.ext <| by
    have hcomm : ⁅r₁, r₂⁆ = (0 : R) := by rw [Ring.lie_def, mul_comm, sub_self]
    change r₁ * (r₂ * v.val) = ⁅r₁, r₂⁆ * v.val + r₂ * (r₁ * v.val)
    rw [hcomm, zero_mul, zero_add, mul_left_comm]
/-- `LieModule R R (ScalarWeightModule R)` structure for the weight-`1` multiplication action. -/
instance instLieModule : LieModule R R (ScalarWeightModule R) where
  smul_lie c r v := ScalarWeightModule.ext (smul_mul_assoc c r v.val)
  lie_smul c r v := ScalarWeightModule.ext (mul_smul_comm c r v.val)
@[simp, grind =] theorem val_lie (r : R) (v : ScalarWeightModule R) :
    (⁅r, v⁆ : ScalarWeightModule R).val = r * v.val := rfl
variable (R) in
/-- Canonical `R`-linear equivalence `ScalarWeightModule R ≃ₗ[R] R`. -/
def linearEquiv : ScalarWeightModule R ≃ₗ[R] R where
  toFun := val; invFun := ScalarWeightModule.mk; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl
@[simp, grind =] theorem linearEquiv_apply (v : ScalarWeightModule R) :
    linearEquiv R v = v.val := rfl
variable (R) in
/-- `ScalarWeightModule R` bundled as an object of `LieModCat.{u} R R`. -/
def obj : LieModCat.{u} R R := LieModCat.of R R (ScalarWeightModule R)
end ScalarWeightModule

section ConcretePolynomialWitnesses
attribute [local instance 100] LieRing.ofAssociativeRing
variable (R : Type u) [CommRing R]

/-- Explicit crossed homomorphism `Derivation R R[X] R[X] → R[X] ⊗[R] R` sending `D ↦ D X ⊗ₜ 1`. -/
noncomputable def polyDerivCrossedHom :
    _root_.LieAlgebra.CrossedHom (scalarLieAction R R[X] (Derivation R R[X] R[X]) R).toLieHom :=
  let evX : Derivation R R[X] R[X] →ₗ[R] R[X] := ⟨⟨fun D ↦ D .X, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  { toLinearMap := (TensorProduct.rid R R[X]).symm.toLinearMap.comp evX
    map_lie_crossed' := fun D₁ D₂ ↦ by
      change (⁅D₁, D₂⁆ : Derivation R R[X] R[X]) .X ⊗ₜ[R] (1 : R) =
        scalarLieAction R R[X] (Derivation R R[X] R[X]) R D₁ (D₂ .X ⊗ₜ[R] (1 : R)) -
          scalarLieAction R R[X] (Derivation R R[X] R[X]) R D₂ (D₁ .X ⊗ₜ[R] (1 : R)) +
          ⁅D₁ .X ⊗ₜ[R] (1 : R), D₂ .X ⊗ₜ[R] (1 : R)⁆
      simp [Derivation.commutator_apply, TensorProduct.sub_tmul,
        _root_.LieAlgebra.ExtendScalars.bracket_tmul] }
@[simp, grind =] theorem polyDerivCrossedHom_apply (D : Derivation R R[X] R[X]) :
    polyDerivCrossedHom R D = D .X ⊗ₜ[R] (1 : R) := rfl
/-- Over `[Nontrivial R]`, `polyDerivCrossedHom R` is a nonzero crossed homomorphism. -/
theorem polyDerivCrossedHom_ne_zero [Nontrivial R] : polyDerivCrossedHom R ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (TensorProduct.rid R R[X])
    (congrArg (fun H : _root_.LieAlgebra.CrossedHom _ ↦ H Polynomial.derivative') h0)
  simp only [polyDerivCrossedHom_apply, Polynomial.derivative'_apply, Polynomial.derivative_X,
    TensorProduct.rid_tmul, one_smul, _root_.LieAlgebra.CrossedHom.zero_apply, map_zero] at h1
  exact one_ne_zero h1

/-- Over `[Nontrivial R]`, `shenLarssonNaturalFunctor (polyDerivCrossedHom R)` applied to
`ScalarWeightModule.obj R` is nontrivial and its `Polynomial.derivative'` action differs strictly
from the untwisted `H = 0` action. -/
theorem shenLarssonNaturalFunctor_polyDeriv_ne_zero_action [Nontrivial R] :
    let M₁ := (shenLarssonNaturalFunctor (polyDerivCrossedHom R)).obj (ScalarWeightModule.obj R)
    let M₀ := (shenLarssonNaturalFunctor (0 : _root_.LieAlgebra.CrossedHom
      (scalarLieAction R R[X] (Derivation R R[X] R[X]) R).toLieHom)).obj
      (ScalarWeightModule.obj R)
    Nontrivial M₁ ∧
      M₁.rep Polynomial.derivative'
          (RightBaseTensor.tmul (R := R) (A := R[X]) (⟨1⟩ : ScalarWeightModule R) (1 : R[X])) ≠
      M₀.rep Polynomial.derivative'
          (RightBaseTensor.tmul (R := R) (A := R[X]) (⟨1⟩ : ScalarWeightModule R) (1 : R[X])) := by
  let π : RightBaseTensor R R[X] (ScalarWeightModule R) R[X] →ₗ[R[X]] R[X] :=
    (RightBaseTensor.lidEquiv R R[X] R[X]).toLinearMap.comp
      (RightBaseTensor.map (ScalarWeightModule.linearEquiv R).toLinearMap LinearMap.id)
  let t₀ := RightBaseTensor.tmul (R := R) (A := R[X]) (⟨1⟩ : ScalarWeightModule R) (1 : R[X])
  have h1 : π t₀ = (1 : R[X]) := by simp [π, t₀]
  refine ⟨⟨t₀, 0, fun heq ↦ one_ne_zero <| by
      change t₀ = (0 : RightBaseTensor R R[X] (ScalarWeightModule R) R[X]) at heq
      have h0 := congrArg π heq; rw [h1, map_zero] at h0; exact h0⟩, fun hact ↦ ?_⟩
  have hval := congrArg π hact
  change π ((WeakRep.natural R R[X] (Derivation R R[X] R[X])).shenLarsson (g := R)
      (polyDerivCrossedHom R) (ScalarWeightModule R) Polynomial.derivative' t₀) =
    π ((WeakRep.natural R R[X] (Derivation R R[X] R[X])).shenLarsson (g := R) 0
      (ScalarWeightModule R) Polynomial.derivative' t₀) at hval
  simp only [t₀, WeakRep.shenLarsson_tmul, WeakRep.natural_apply, Derivation.bracket_eq_fun,
    Polynomial.derivative'_apply, Polynomial.derivative_one, zero_add, polyDerivCrossedHom_apply,
    Polynomial.derivative_X, WeakRep.boxplusFiber_tmul_tmul, one_smul, map_zero,
    _root_.LieAlgebra.CrossedHom.zero_apply, LinearMap.zero_apply] at hval
  have hmul : (⁅(1 : R), (⟨1⟩ : ScalarWeightModule R)⁆ : ScalarWeightModule R) = ⟨1⟩ := by
    ext; simp
  rw [hmul, h1] at hval; exact one_ne_zero hval
/-- Over `[Nontrivial R]`, the `H = polyDerivCrossedHom R` and `H = 0` Shen–Larsson weak
representations on `ScalarWeightModule R` are distinct. -/
theorem shenLarsson_natural_polyDeriv_ne_zero [Nontrivial R] :
    (WeakRep.natural R R[X] (Derivation R R[X] R[X])).shenLarsson (g := R)
      (polyDerivCrossedHom R) (ScalarWeightModule R) ≠
    (WeakRep.natural R R[X] (Derivation R R[X] R[X])).shenLarsson (g := R)
      0 (ScalarWeightModule R) := fun heq ↦
  (shenLarssonNaturalFunctor_polyDeriv_ne_zero_action R).2 <|
    congrArg (fun ρ ↦ ρ Polynomial.derivative' (RightBaseTensor.tmul ⟨1⟩ 1)) heq
/-- **Sharpness of `WeakRep.isRep_boxplus`**: over `[Nontrivial R]`, `WeakRep.boxplus` on
`WeakRep.adjoint R R[X] (Derivation R R[X] R[X])` with the nontrivial Lie module
`TrivialLieModule R g R` fails `WeakRep.IsRep`. -/
theorem not_isRep_boxplus_adjoint_polynomial [Nontrivial R] (g : Type t)
    [LieRing g] [LieAlgebra R g] :
    Nontrivial (TrivialLieModule R g R) ∧
      ¬ ((WeakRep.adjoint R R[X] (Derivation R R[X] R[X])).boxplus g
          (TrivialLieModule R g R)).IsRep :=
  ⟨LieModCat.nontrivial_ofTrivial_self R g,
    (WeakRep.isRep_boxplus_trivialUnit_iff _).not.mpr (not_isRep_adjoint_polynomial R)⟩
/-- Over `[Nontrivial R]`, `WeakRep.boxplus` on `WeakRep.adjoint` with the non-trivial-action
module `ScalarWeightModule R` also fails `WeakRep.IsRep`. -/
theorem not_isRep_boxplus_adjoint_polynomial_scalarWeight [Nontrivial R] :
    Nontrivial (ScalarWeightModule R) ∧
      ¬ ((WeakRep.adjoint R R[X] (Derivation R R[X] R[X])).boxplus R
          (ScalarWeightModule R)).IsRep :=
  ⟨(ScalarWeightModule.linearEquiv R).toEquiv.nontrivial, fun h ↦
    not_isRep_adjoint_polynomial R <|
      WeakRep.isRep_of_isRep_boxplus_of_exists_dual
        ⟨(ScalarWeightModule.linearEquiv R).toLinearMap, ⟨1⟩, rfl⟩ h⟩
end ConcretePolynomialWitnesses
end PolynomialWitnesses

end LieRinehartAlgebra
end Papers.arxiv_1908_02549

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

public import Papers.arxiv_1908_02549.LieRinehartSemiDirect

/-!
# Graph Weak Homomorphisms, Right-Base Tensors, and Semidirect Weak Representations

This module formalizes the first half of Section 3.2 of Y. Pei, Y. Sheng, R. Tang, and K. Zhao,
*Actions of monoidal categories and representations of Cartan type Lie algebras*
(`arXiv:1908.02549v3`), over arbitrary commutative rings `R` and `A` (`[Algebra R A]`):
graph weak homomorphisms into semidirect Lie–Rinehart algebras and pullback weak representations
(Prop. 3.17, Cor. 3.18); the diamond-free right-base tensor carrier `RightBaseTensor R A V M`; and
the undeformed semidirect weak representation `WeakRep.boxplus` together with its `WeakRep.IsRep`
preservation and converse criteria (Lem. 3.19, Cor. 3.20). All declarations in this module are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_02549.LieRinehartAlgebra.graphWeakHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.graphWeakHom_apply`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.graphWeakHom_injective`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.fstHom_comp_graphWeakHom`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.pullbackGraph`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WRepCat.pullbackGraphFunctor`
- `Papers.arxiv_1908_02549.LieRinehartAlgebra.RightBaseTensor`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.RightBaseTensor.toTensorEquiv`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.RightBaseTensor.tmul`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.RightBaseTensor.map`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.RightBaseTensor.assocEquiv`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.RightBaseTensor.lidEquiv`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.RightBaseTensor.lidTrivialEquiv`
- `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.boxplusBase`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.boxplusFiber`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.boxplus`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.boxplus_tmul`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.isRep_boxplus`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.isRep_of_isRep_boxplus_of_exists_dual`,
  `Papers.arxiv_1908_02549.LieRinehartAlgebra.WeakRep.isRep_boxplus_trivialUnit_iff`

## Source correspondence

- Proposition 3.17 (`\label{important-twist}`, ll. 684–697): `LieRinehartAlgebra.graphWeakHom`,
  `LieRinehartAlgebra.graphWeakHom_apply`, `LieRinehartAlgebra.graphWeakHom_injective`,
  `LieRinehartAlgebra.fstHom_comp_graphWeakHom`.
- Corollary 3.18 (`\label{Pullback}`, ll. 699–705): `LieRinehartAlgebra.WeakRep.pullbackGraph`,
  `LieRinehartAlgebra.WRepCat.pullbackGraphFunctor`.
- Lemma 3.19 (`\label{undeformed}`, ll. 717–753): `LieRinehartAlgebra.RightBaseTensor`,
  `LieRinehartAlgebra.WeakRep.boxplus`, `LieRinehartAlgebra.WeakRep.boxplus_tmul`.
- Corollary 3.20 (`\label{iterated}`, ll. 755–767): `LieRinehartAlgebra.WeakRep.isRep_boxplus`,
  `LieRinehartAlgebra.WeakRep.isRep_of_isRep_boxplus_of_exists_dual`,
  `LieRinehartAlgebra.WeakRep.isRep_boxplus_trivialUnit_iff`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02549

universe r u v t w
open CategoryTheory
open scoped TensorProduct _root_.LieRinehartAlgebra

namespace LieRinehartAlgebra

/-! ### 1. Graph weak homomorphisms and pullback weak representations -/

section GraphWeakHom
variable {R A L G : Type*} [CommRing R] [CommRing A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRing G] [LieAlgebra R G] [LieAlgebra A G] (ρ : LieAction R A L G)

section WithH
variable (H : _root_.LieAlgebra.CrossedHom ρ.toLieHom)
/-- Graph weak homomorphism `L → SemiDirect ρ` (`x ↦ ⟨x, H x⟩`) for a crossed homomorphism `H`. -/
def graphWeakHom : WeakHom R A L (SemiDirect ρ) where
  toLieHom := (SemiDirect.toSemiDirectSumLieEquiv ρ).symm.toLieHom.comp H.isCrossedHom.graphLieHom
  apply_lie' x a := by
    change ⁅((SemiDirect.toSemiDirectSumLieEquiv ρ).symm (H.isCrossedHom.graphLieHom x)).fst, a⁆ =
      ⁅x, a⁆; simp
/-- Underlying Lie homomorphism decomposition of `graphWeakHom`. -/
theorem graphWeakHom_def : (graphWeakHom ρ H).toLieHom =
    (SemiDirect.toSemiDirectSumLieEquiv ρ).symm.toLieHom.comp H.isCrossedHom.graphLieHom := rfl
@[simp, grind =] theorem graphWeakHom_apply (x : L) : graphWeakHom ρ H x = ⟨x, H x⟩ := by
  change (SemiDirect.toSemiDirectSumLieEquiv ρ).symm (H.isCrossedHom.graphLieHom x) = ⟨x, H x⟩; simp
/-- The graph weak homomorphism `graphWeakHom ρ H` is injective. -/
theorem graphWeakHom_injective : Function.Injective (graphWeakHom ρ H) :=
  (SemiDirect.toSemiDirectSumLieEquiv ρ).symm.injective.comp H.isCrossedHom.graphLieHom_injective
@[simp, grind =] theorem fstHom_comp_graphWeakHom [Algebra R A] :
    (Hom.toWeakHom (SemiDirect.fstHom ρ)).comp (graphWeakHom ρ H) = WeakHom.id := by ext x; simp
end WithH

@[simp, grind =] theorem graphWeakHom_zero [Algebra R A] :
    graphWeakHom ρ 0 = Hom.toWeakHom (SemiDirect.inlHom ρ) := by ext x <;> simp
end GraphWeakHom

section PullbackWeakRep
variable {R A L G M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRing G] [LieAlgebra R G] [LieAlgebra A G]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  (ρ : LieAction R A L G) (H : _root_.LieAlgebra.CrossedHom ρ.toLieHom)

/-- Pull back a weak representation `σ` of `SemiDirect ρ` to `L` along `graphWeakHom ρ H`. -/
def WeakRep.pullbackGraph (σ : WeakRep R A (SemiDirect ρ) M) : WeakRep R A L M :=
  σ.compWeakHom (graphWeakHom ρ H)
/-- Definitional unfolding of `WeakRep.pullbackGraph`. -/
theorem WeakRep.pullbackGraph_def (σ : WeakRep R A (SemiDirect ρ) M) :
    σ.pullbackGraph ρ H = σ.compWeakHom (graphWeakHom ρ H) := rfl
@[simp, grind =] theorem WeakRep.pullbackGraph_apply (σ : WeakRep R A (SemiDirect ρ) M) (x : L)
    (m : M) : σ.pullbackGraph ρ H x m = σ ⟨x, H x⟩ m := by
  rw [WeakRep.pullbackGraph_def, WeakRep.compWeakHom_apply, graphWeakHom_apply]
end PullbackWeakRep

namespace WRepCat
section PullbackFunctor
variable {R : Type r} {A : Type u} {L : Type v} {G : Type t} [CommRing R] [CommRing A]
  [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
  [LieRing G] [LieAlgebra R G] [LieAlgebra A G] [IsScalarTower R A G]
  (ρ : LieAction R A L G) (H : _root_.LieAlgebra.CrossedHom ρ.toLieHom)

/-- Pullback functor `WRepCat.{w} R A (SemiDirect ρ) ⥤ WRepCat.{w} R A L`. -/
def pullbackGraphFunctor : WRepCat.{w} R A (SemiDirect ρ) ⥤ WRepCat.{w} R A L where
  obj M := WRepCat.of (M.rep.pullbackGraph ρ H)
  map {M M'} φ := WRepCat.mkHom φ.hom.toLinearMap fun x m ↦ by simp
  map_id _ := hom_ext_apply fun _ ↦ rfl
  map_comp _ _ := hom_ext_apply fun _ ↦ rfl
@[simp, grind =] theorem pullbackGraphFunctor_obj (M : WRepCat.{w} R A (SemiDirect ρ)) :
    (pullbackGraphFunctor.{r, u, v, t, w} ρ H).obj M = WRepCat.of (M.rep.pullbackGraph ρ H) := rfl
@[grind =] theorem pullbackGraphFunctor_map_apply {M M' : WRepCat.{w} R A (SemiDirect ρ)}
    (φ : M ⟶ M') (m : M) :
    ((pullbackGraphFunctor.{r, u, v, t, w} ρ H).map φ).hom m = φ.hom m := rfl
/-- `WRepCat.pullbackGraphFunctor` preserves underlying `A`-modules definitionally. -/
@[simp, grind =] theorem pullbackGraphFunctor_comp_forgetToModuleA :
    pullbackGraphFunctor.{r, u, v, t, w} ρ H ⋙ forgetToModuleA R A L =
      forgetToModuleA R A (SemiDirect ρ) := rfl
/-- `WRepCat.pullbackGraphFunctor` is an additive functor. -/
instance instAdditivePullbackGraphFunctor :
    (pullbackGraphFunctor.{r, u, v, t, w} ρ H).Additive where
  map_add := hom_ext_apply fun _ ↦ rfl
/-- `WRepCat.pullbackGraphFunctor` is an `R`-linear functor. -/
instance instLinearPullbackGraphFunctor :
    Functor.Linear R (pullbackGraphFunctor.{r, u, v, t, w} ρ H) where
  map_smul _ _ := hom_ext_apply fun _ ↦ rfl
end PullbackFunctor
end WRepCat

/-! ### 2. Diamond-free right-base tensor carrier `RightBaseTensor R A V M` -/

/-- Diamond-free carrier for `V ⊗[R] M` with right-base `A`-module structure
`a • (v ⊗ m) = v ⊗ (a • m)`. Stores `toSwap : M ⊗[R] V` so `Module S` acts uniformly via
`TensorProduct.leftModule` with zero instance diamonds when `A = R`. -/
@[ext] structure RightBaseTensor (R A V M : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] where
  /-- Underlying swapped tensor in `M ⊗[R] V` carrying the left `A`-module structure from `M`. -/
  toSwap : M ⊗[R] V

namespace RightBaseTensor
section Carrier
variable {R A V M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [Module A M]
  [IsScalarTower R A M]

/-- Plain equivalence `RightBaseTensor R A V M ≃ (M ⊗[R] V)`. -/
def toSwapEquivPlain : RightBaseTensor R A V M ≃ (M ⊗[R] V) :=
  ⟨toSwap, RightBaseTensor.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Additive commutative group structure on `RightBaseTensor R A V M`. -/
instance instAddCommGroup : AddCommGroup (RightBaseTensor R A V M) := toSwapEquivPlain.addCommGroup
/-- Uniform `Module S` structure on `RightBaseTensor R A V M` acting on the `M`-factor for every
commutative ring `S` acting compatibly on `M` (zero instance diamonds when `A = R`). -/
instance instModule {S : Type*} [CommRing S] [Module S M] [SMulCommClass R S M] :
    Module S (RightBaseTensor R A V M) := AddEquiv.module S ⟨toSwapEquivPlain, fun _ _ ↦ rfl⟩
/-- Scalar tower `IsScalarTower R A (RightBaseTensor R A V M)` inherited from `M`. -/
instance instIsScalarTower : IsScalarTower R A (RightBaseTensor R A V M) :=
  ⟨fun r a u ↦ RightBaseTensor.ext (smul_assoc r a u.toSwap)⟩
/-- Scalar commutativity `SMulCommClass R A (RightBaseTensor R A V M)` inherited from `M`. -/
instance instSMulCommClass : SMulCommClass R A (RightBaseTensor R A V M) :=
  ⟨fun r a u ↦ RightBaseTensor.ext (smul_comm r a u.toSwap)⟩

@[simp, grind =] theorem toSwap_zero : (0 : RightBaseTensor R A V M).toSwap = 0 := rfl
@[simp, grind =] theorem toSwap_add (u w : RightBaseTensor R A V M) :
    (u + w).toSwap = u.toSwap + w.toSwap := rfl
@[simp, grind =] theorem toSwap_sub (u w : RightBaseTensor R A V M) :
    (u - w).toSwap = u.toSwap - w.toSwap := rfl
@[simp, grind =] theorem toSwap_neg (u : RightBaseTensor R A V M) : (-u).toSwap = -u.toSwap := rfl
@[simp, grind =] theorem toSwap_smul {S : Type*} [CommRing S] [Module S M]
    [SMulCommClass R S M] (s : S) (u : RightBaseTensor R A V M) :
    (s • u).toSwap = s • u.toSwap := rfl

/-- Canonical `A`-linear equivalence `RightBaseTensor R A V M ≃ₗ[A] (M ⊗[R] V)`. -/
def toSwapEquivA : RightBaseTensor R A V M ≃ₗ[A] (M ⊗[R] V) where
  toFun := toSwap; invFun := RightBaseTensor.mk; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl
/-- Canonical `R`-linear equivalence `RightBaseTensor R A V M ≃ₗ[R] (V ⊗[R] M)`. -/
def toTensorEquiv : RightBaseTensor R A V M ≃ₗ[R] (V ⊗[R] M) :=
  (toSwapEquivA.restrictScalars R).trans (TensorProduct.comm R M V)
/-- Definitional unfolding of `RightBaseTensor.toTensorEquiv`. -/
theorem toTensorEquiv_def :
    (toTensorEquiv (R := R) (A := A) (V := V) (M := M)) =
      (toSwapEquivA.restrictScalars R).trans (TensorProduct.comm R M V) := rfl
/-- Pure-tensor constructor `v ↦ m ↦ v ⊗ m` into `RightBaseTensor R A V M`. -/
def tmul : V →ₗ[R] M →ₗ[R] RightBaseTensor R A V M where
  toFun v :=
    { toFun := fun m ↦ ⟨m ⊗ₜ[R] v⟩
      map_add' := fun m₁ m₂ ↦ RightBaseTensor.ext (TensorProduct.add_tmul m₁ m₂ v)
      map_smul' := fun r m ↦ RightBaseTensor.ext (TensorProduct.smul_tmul' r m v) }
  map_add' v₁ v₂ := LinearMap.ext fun m ↦ RightBaseTensor.ext (TensorProduct.tmul_add m v₁ v₂)
  map_smul' r v := LinearMap.ext fun m ↦ RightBaseTensor.ext (TensorProduct.tmul_smul r m v)
/-- Definitional unfolding of `RightBaseTensor.tmul`. -/
theorem tmul_def (v : V) (m : M) : tmul (R := R) (A := A) v m = ⟨m ⊗ₜ[R] v⟩ := rfl
@[simp, grind =] theorem toSwap_tmul (v : V) (m : M) :
    (tmul (R := R) (A := A) v m).toSwap = m ⊗ₜ[R] v := rfl
@[simp, grind =] theorem toTensorEquiv_tmul (v : V) (m : M) :
    toTensorEquiv (R := R) (A := A) (tmul v m) = v ⊗ₜ[R] m := rfl
@[simp, grind =] theorem toTensorEquiv_symm_tmul (v : V) (m : M) :
    (toTensorEquiv (R := R) (A := A)).symm (v ⊗ₜ[R] m) = tmul v m := rfl
@[simp, grind =] theorem tmul_zero (v : V) : tmul (R := R) (A := A) v (0 : M) = 0 :=
  RightBaseTensor.ext (TensorProduct.zero_tmul (R := R) M v)
theorem zero_tmul (m : M) : tmul (R := R) (A := A) (0 : V) m = 0 :=
  RightBaseTensor.ext (TensorProduct.tmul_zero (R := R) V m)
theorem add_tmul (v₁ v₂ : V) (m : M) :
    tmul (R := R) (A := A) (v₁ + v₂) m = tmul v₁ m + tmul v₂ m :=
  RightBaseTensor.ext (TensorProduct.tmul_add m v₁ v₂)
theorem tmul_add (v : V) (m₁ m₂ : M) :
    tmul (R := R) (A := A) v (m₁ + m₂) = tmul v m₁ + tmul v m₂ :=
  RightBaseTensor.ext (TensorProduct.add_tmul m₁ m₂ v)
theorem sub_tmul (v₁ v₂ : V) (m : M) :
    tmul (R := R) (A := A) (v₁ - v₂) m = tmul v₁ m - tmul v₂ m :=
  RightBaseTensor.ext (TensorProduct.tmul_sub m v₁ v₂)
theorem tmul_sub (v : V) (m₁ m₂ : M) :
    tmul (R := R) (A := A) v (m₁ - m₂) = tmul v m₁ - tmul v m₂ :=
  RightBaseTensor.ext (TensorProduct.sub_tmul m₁ m₂ v)
@[simp, grind =] theorem smul_tmul (a : A) (v : V) (m : M) :
    a • tmul (R := R) (A := A) v m = tmul v (a • m) := rfl
theorem smul_tmul_R (r : R) (v : V) (m : M) : r • tmul (R := R) (A := A) v m = tmul (r • v) m :=
  RightBaseTensor.ext (TensorProduct.tmul_smul r m v).symm
theorem tmul_smul_R (r : R) (v : V) (m : M) : tmul (R := R) (A := A) (r • v) m = tmul v (r • m) :=
  (smul_tmul_R r v m).symm

/-- Induction principle for `RightBaseTensor R A V M` from pure tensors and addition. -/
@[induction_eliminator] theorem induction_on {motive : RightBaseTensor R A V M → Prop}
    (u : RightBaseTensor R A V M)
    (tmul_mem : ∀ (v : V) (m : M), motive (tmul (R := R) (A := A) v m))
    (add : ∀ u w : RightBaseTensor R A V M, motive u → motive w → motive (u + w)) : motive u := by
  rcases u with ⟨s⟩
  exact TensorProduct.inductionOn s (fun m v ↦ tmul_mem v m) fun _ _ h₁ h₂ ↦ add ⟨_⟩ ⟨_⟩ h₁ h₂
/-- Two `R`-linear maps out of `RightBaseTensor R A V M` agree if they agree on pure tensors. -/
theorem linearMap_ext_R {N : Type*} [AddCommGroup N] [Module R N]
    {f g : RightBaseTensor R A V M →ₗ[R] N}
    (h : ∀ (v : V) (m : M), f (tmul v m) = g (tmul v m)) : f = g := by
  refine LinearMap.ext fun u ↦ ?_
  induction u using induction_on with
  | tmul_mem v m => exact h v m
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
/-- Two `A`-linear maps out of `RightBaseTensor R A V M` agree if they agree on pure tensors. -/
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module A N]
    {f g : RightBaseTensor R A V M →ₗ[A] N}
    (h : ∀ (v : V) (m : M), f (tmul v m) = g (tmul v m)) : f = g := by
  refine LinearMap.ext fun u ↦ ?_
  induction u using induction_on with
  | tmul_mem v m => exact h v m
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
end Carrier

section Functoriality
variable {R A V V' V₁ V₂ M M' : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']

/-- `A`-linear functorial map on `RightBaseTensor` from `f : V →ₗ[R] V'` and `g : M →ₗ[A] M'`. -/
def map (f : V →ₗ[R] V') (g : M →ₗ[A] M') :
    RightBaseTensor R A V M →ₗ[A] RightBaseTensor R A V' M' :=
  (toSwapEquivA.symm.toLinearMap.comp (TensorProduct.AlgebraTensorModule.map g f)).comp
    toSwapEquivA.toLinearMap
/-- Definitional unfolding of `RightBaseTensor.map`. -/
theorem map_def (f : V →ₗ[R] V') (g : M →ₗ[A] M') :
    map f g = (toSwapEquivA.symm.toLinearMap.comp
      (TensorProduct.AlgebraTensorModule.map g f)).comp toSwapEquivA.toLinearMap := rfl
@[simp, grind =] theorem map_tmul (f : V →ₗ[R] V') (g : M →ₗ[A] M') (v : V) (m : M) :
    map f g (tmul v m) = tmul (f v) (g m) := rfl
@[simp, grind =] theorem map_id :
    map (LinearMap.id : V →ₗ[R] V) (LinearMap.id : M →ₗ[A] M) = LinearMap.id :=
  linearMap_ext fun _ _ ↦ rfl
theorem map_comp {V'' M'' : Type*} [AddCommGroup V''] [Module R V'']
    [AddCommGroup M''] [Module R M''] [Module A M''] [IsScalarTower R A M'']
    (f₂ : V' →ₗ[R] V'') (f₁ : V →ₗ[R] V') (g₂ : M' →ₗ[A] M'') (g₁ : M →ₗ[A] M') :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) := linearMap_ext fun _ _ ↦ rfl
theorem map_add_left (f₁ f₂ : V →ₗ[R] V') (g : M →ₗ[A] M') :
    map (f₁ + f₂) g = map f₁ g + map f₂ g := linearMap_ext fun _ _ ↦ add_tmul _ _ _
theorem map_add_right (f : V →ₗ[R] V') (g₁ g₂ : M →ₗ[A] M') :
    map f (g₁ + g₂) = map f g₁ + map f g₂ := linearMap_ext fun _ _ ↦ tmul_add _ _ _
theorem map_smul_left (r : R) (f : V →ₗ[R] V') (g : M →ₗ[A] M') : map (r • f) g = r • map f g :=
  linearMap_ext fun v m ↦ RightBaseTensor.ext (TensorProduct.tmul_smul r (g m) (f v))
theorem map_smul_right (a : A) (f : V →ₗ[R] V') (g : M →ₗ[A] M') : map f (a • g) = a • map f g :=
  linearMap_ext fun _ _ ↦ rfl
variable (V) in
/-- `R`-linear action on the `M`-factor (`v ⊗ m ↦ v ⊗ (g m)`) for any `g : M →ₗ[R] M'`. -/
def mapRightR (g : M →ₗ[R] M') : RightBaseTensor R A V M →ₗ[R] RightBaseTensor R A V M' :=
  ((toSwapEquivA.symm.restrictScalars R).toLinearMap.comp (g.rTensor V)).comp
    (toSwapEquivA.restrictScalars R).toLinearMap
@[simp, grind =] theorem mapRightR_tmul (g : M →ₗ[R] M') (v : V) (m : M) :
    mapRightR (A := A) V g (tmul v m) = tmul v (g m) := rfl
theorem mapRightR_add (g₁ g₂ : M →ₗ[R] M') :
    mapRightR (A := A) V (g₁ + g₂) = mapRightR V g₁ + mapRightR V g₂ :=
  linearMap_ext_R fun _ _ ↦ tmul_add _ _ _

variable (R A V₁ V₂ M) in
/-- Canonical `A`-linear associator
`RightBaseTensor R A (V₁ ⊗[R] V₂) M ≃ₗ[A] RightBaseTensor R A V₁ (RightBaseTensor R A V₂ M)`. -/
def assocEquiv :
    RightBaseTensor R A (V₁ ⊗[R] V₂) M ≃ₗ[A] RightBaseTensor R A V₁ (RightBaseTensor R A V₂ M) :=
  ((toSwapEquivA.trans (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A M)
      (TensorProduct.comm R V₁ V₂))).trans
    (TensorProduct.AlgebraTensorModule.assoc R R A M V₂ V₁).symm).trans
    ((TensorProduct.AlgebraTensorModule.congr toSwapEquivA.symm (LinearEquiv.refl R V₁)).trans
      toSwapEquivA.symm)
@[simp, grind =] theorem assocEquiv_tmul (v₁ : V₁) (v₂ : V₂) (m : M) :
    assocEquiv R A V₁ V₂ M (tmul (v₁ ⊗ₜ[R] v₂) m) = tmul v₁ (tmul v₂ m) := rfl
@[simp, grind =] theorem assocEquiv_symm_tmul (v₁ : V₁) (v₂ : V₂) (m : M) :
    (assocEquiv R A V₁ V₂ M).symm (tmul v₁ (tmul v₂ m)) = tmul (v₁ ⊗ₜ[R] v₂) m := rfl
variable (R A M) in
/-- Canonical `A`-linear left-unitor equivalence `RightBaseTensor R A R M ≃ₗ[A] M`. -/
def lidEquiv : RightBaseTensor R A R M ≃ₗ[A] M :=
  toSwapEquivA.trans (TensorProduct.AlgebraTensorModule.rid R A M)
@[simp, grind =] theorem lidEquiv_tmul (r : R) (m : M) : lidEquiv R A M (tmul r m) = r • m := rfl
@[simp, grind =] theorem lidEquiv_symm_apply (m : M) :
    (lidEquiv R A M).symm m = tmul (1 : R) m := rfl
variable (R A M) in
/-- Canonical `A`-linear left-unitor `RightBaseTensor R A (TrivialLieModule R g R) M ≃ₗ[A] M`. -/
def lidTrivialEquiv (g : Type*) :
    RightBaseTensor R A (TrivialLieModule R g R) M ≃ₗ[A] M :=
  (toSwapEquivA.trans (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A M)
    (TrivialLieModule.equiv R g R))).trans (TensorProduct.AlgebraTensorModule.rid R A M)
@[simp, grind =] theorem lidTrivialEquiv_tmul {g : Type*}
    (r : TrivialLieModule R g R) (m : M) :
    lidTrivialEquiv R A M g (tmul r m) = TrivialLieModule.equiv R g R r • m := rfl
@[simp, grind =] theorem lidTrivialEquiv_symm_apply {g : Type*}
    (m : M) :
    (lidTrivialEquiv R A M g).symm m = tmul ((TrivialLieModule.equiv R g R).symm 1) m := rfl
/-- `A`-linear maps out of `RightBaseTensor R A (V₁ ⊗[R] V₂) M` are determined on
`tmul (v₁ ⊗ₜ v₂) m`. -/
theorem linearMap_ext_tensor {N : Type*} [AddCommGroup N] [Module A N]
    {f g : RightBaseTensor R A (V₁ ⊗[R] V₂) M →ₗ[A] N}
    (h : ∀ (v₁ : V₁) (v₂ : V₂) (m : M), f (tmul (v₁ ⊗ₜ[R] v₂) m) = g (tmul (v₁ ⊗ₜ[R] v₂) m)) :
    f = g :=
  linearMap_ext fun v m ↦ v.inductionOn (fun v₁ v₂ ↦ h v₁ v₂ m) fun _ _ ih₁ ih₂ ↦ by
    rw [add_tmul, map_add, map_add, ih₁, ih₂]
/-- `A`-linear maps out of `RightBaseTensor R A ((V₁ ⊗[R] V₂) ⊗[R] V₃) M` are determined on
`tmul ((v₁ ⊗ₜ v₂) ⊗ₜ v₃) m`. -/
theorem linearMap_ext_tensor_tensor {V₃ N : Type*} [AddCommGroup V₃] [Module R V₃]
    [AddCommGroup N] [Module A N]
    {f g : RightBaseTensor R A ((V₁ ⊗[R] V₂) ⊗[R] V₃) M →ₗ[A] N}
    (h : ∀ (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) (m : M),
      f (tmul ((v₁ ⊗ₜ[R] v₂) ⊗ₜ[R] v₃) m) = g (tmul ((v₁ ⊗ₜ[R] v₂) ⊗ₜ[R] v₃) m)) : f = g :=
  linearMap_ext_tensor fun w v₃ m ↦ w.inductionOn (fun v₁ v₂ ↦ h v₁ v₂ v₃ m) fun _ _ ih₁ ih₂ ↦ by
    rw [TensorProduct.add_tmul, add_tmul, map_add, map_add, ih₁, ih₂]
end Functoriality
end RightBaseTensor

/-! ### 3. Undeformed semidirect weak representation `WeakRep.boxplus` and `IsRep` criterion -/

namespace WeakRep
section BoxplusBase
variable {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [LieRingModule L A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Base-factor action `L →ₗ[R] Module.End R (RightBaseTensor R A V M)` sending `x` to
`tmul v m ↦ tmul v (ρ x m)`. -/
def boxplusBase (ρ : WeakRep R A L M) (V : Type*) [AddCommGroup V] [Module R V] :
    L →ₗ[R] Module.End R (RightBaseTensor R A V M) where
  toFun x := RightBaseTensor.mapRightR (A := A) V (ρ x).toLinearMap
  map_add' _ _ := RightBaseTensor.linearMap_ext_R fun _ _ ↦ RightBaseTensor.ext <| by simp
  map_smul' _ _ := RightBaseTensor.linearMap_ext_R fun _ _ ↦
    RightBaseTensor.ext <| by simp [TensorProduct.smul_tmul']
section Lemmas
variable {V : Type*} [AddCommGroup V] [Module R V]
@[simp, grind =] theorem boxplusBase_tmul (ρ : WeakRep R A L M) (x : L) (v : V) (m : M) :
    boxplusBase ρ V x (RightBaseTensor.tmul v m) = RightBaseTensor.tmul v (ρ x m) := rfl
private lemma boxplusBase_comm (ρ : WeakRep R A L M) (x y : L) (t : RightBaseTensor R A V M) :
    boxplusBase ρ V ⁅x, y⁆ t =
      boxplusBase ρ V x (boxplusBase ρ V y t) - boxplusBase ρ V y (boxplusBase ρ V x t) := by
  induction t using RightBaseTensor.induction_on with
  | tmul_mem v m => simp only [boxplusBase_tmul, ρ.map_lie_apply, RightBaseTensor.tmul_sub]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; abel
end Lemmas
end BoxplusBase

section BoxplusFiber
variable (R A g V M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Fiber action `(A ⊗[R] g) →ₗ[A] Module.End A (RightBaseTensor R A V M)` sending `a ⊗ₜ u` to
`tmul v m ↦ tmul ⁅u, v⁆ (a • m)`. -/
def boxplusFiber : (A ⊗[R] g) →ₗ[A] Module.End A (RightBaseTensor R A V M) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a ↦
        { toFun := fun u ↦ RightBaseTensor.map (LieModule.toEnd R g V u) (LinearMap.lsmul A M a)
          map_add' := fun _ _ ↦ by rw [map_add, RightBaseTensor.map_add_left]
          map_smul' := fun _ _ ↦ by rw [map_smul, RightBaseTensor.map_smul_left]; rfl }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun u ↦ by
        change RightBaseTensor.map (LieModule.toEnd R g V u) (LinearMap.lsmul A M (a₁ + a₂)) =
          RightBaseTensor.map (LieModule.toEnd R g V u) (LinearMap.lsmul A M a₁) +
            RightBaseTensor.map (LieModule.toEnd R g V u) (LinearMap.lsmul A M a₂)
        rw [map_add, RightBaseTensor.map_add_right]
      map_smul' := fun b a ↦ LinearMap.ext fun u ↦ by
        change RightBaseTensor.map (LieModule.toEnd R g V u) (LinearMap.lsmul A M (b • a)) =
          b • RightBaseTensor.map (LieModule.toEnd R g V u) (LinearMap.lsmul A M a)
        rw [map_smul, RightBaseTensor.map_smul_right] }
end BoxplusFiber

section Boxplus
variable {R A L g M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L] [LieRing g] [LieAlgebra R g]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

section FiberLemmas
variable {V : Type*} [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
@[simp, grind =] theorem boxplusFiber_tmul_tmul (a : A) (u : g) (v : V) (m : M) :
    boxplusFiber R A g V M (a ⊗ₜ[R] u) (RightBaseTensor.tmul v m) =
      RightBaseTensor.tmul ⁅u, v⁆ (a • m) := rfl
private lemma boxplusBase_boxplusFiber_comm (ρ : WeakRep R A L M) (x : L) (z : A ⊗[R] g)
    (t : RightBaseTensor R A V M) :
    boxplusBase ρ V x (boxplusFiber R A g V M z t) -
        boxplusFiber R A g V M z (boxplusBase ρ V x t) =
      boxplusFiber R A g V M (scalarLieAction R A L g x z) t := by
  refine z.inductionOn (fun b u ↦ ?_) fun _ _ ih₁ ih₂ ↦ by
    simp only [map_add, LinearMap.add_apply, ← ih₁, ← ih₂]; abel
  induction t using RightBaseTensor.induction_on with
  | tmul_mem v m =>
    simp only [boxplusFiber_tmul_tmul, boxplusBase_tmul, scalarLieAction_tmul, ρ.leibniz,
      RightBaseTensor.tmul_add, add_sub_cancel_left]
  | add _ _ ih₁ ih₂ => simp only [map_add, ← ih₁, ← ih₂]; abel
private lemma boxplusFiber_comm (z₁ z₂ : A ⊗[R] g) (t : RightBaseTensor R A V M) :
    boxplusFiber R A g V M z₁ (boxplusFiber R A g V M z₂ t) -
        boxplusFiber R A g V M z₂ (boxplusFiber R A g V M z₁ t) =
      boxplusFiber R A g V M ⁅z₁, z₂⁆ t := by
  refine z₁.inductionOn (fun a u₁ ↦ ?_) fun _ _ ih₁ ih₂ ↦ by
    simp only [map_add, add_lie, LinearMap.add_apply, ← ih₁, ← ih₂]; abel
  refine z₂.inductionOn (fun b u₂ ↦ ?_) fun _ _ ih₁ ih₂ ↦ by
    simp only [map_add, lie_add, LinearMap.add_apply, ← ih₁, ← ih₂]; abel
  induction t using RightBaseTensor.induction_on with
  | tmul_mem v m =>
    simp only [boxplusFiber_tmul_tmul, _root_.LieAlgebra.ExtendScalars.bracket_tmul,
      smul_smul, mul_comm b a, ← RightBaseTensor.sub_tmul, lie_lie]
  | add _ _ ih₁ ih₂ => simp only [map_add, ← ih₁, ← ih₂]; abel
end FiberLemmas

/-- Underlying `R`-linear operator map for `WeakRep.boxplus`. -/
def boxplusLinear (ρ : WeakRep R A L M) (V : Type*) [AddCommGroup V] [Module R V]
    [LieRingModule g V] [LieModule R g V] :
    SemiDirect (scalarLieAction R A L g) →ₗ[R] Module.End R (RightBaseTensor R A V M) where
  toFun z := boxplusBase ρ V z.fst + (boxplusFiber R A g V M z.snd).restrictScalars R
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp; abel
  map_smul' r z := LinearMap.ext fun t ↦ by
    change boxplusBase ρ V (r • z.fst) t + boxplusFiber R A g V M (r • z.snd) t =
      r • (boxplusBase ρ V z.fst t + boxplusFiber R A g V M z.snd t)
    rw [map_smul, LinearMap.smul_apply, (boxplusFiber R A g V M).map_smul_of_tower,
      LinearMap.smul_apply, smul_add]
@[simp, grind =] theorem boxplusLinear_apply {V : Type*} [AddCommGroup V] [Module R V]
    [LieRingModule g V] [LieModule R g V] (ρ : WeakRep R A L M)
    (z : SemiDirect (scalarLieAction R A L g)) (t : RightBaseTensor R A V M) :
    boxplusLinear (g := g) ρ V z t =
      boxplusBase ρ V z.fst t + boxplusFiber R A g V M z.snd t := rfl
variable (g) in
/-- Undeformed semidirect weak representation `ρ ⊞ V` of `SemiDirect (scalarLieAction R A L g)`
on `RightBaseTensor R A V M`, sending `⟨x, a ⊗ₜ u⟩` to `v ⊗ m ↦ v ⊗ ρ x m + ⁅u, v⁆ ⊗ a • m`. -/
def boxplus (ρ : WeakRep R A L M) (V : Type*) [AddCommGroup V] [Module R V]
    [LieRingModule g V] [LieModule R g V] :
    WeakRep R A (SemiDirect (scalarLieAction R A L g)) (RightBaseTensor R A V M) :=
  ofLinearEnd (boxplusLinear (g := g) ρ V)
    (fun z w t ↦ by
      simp only [boxplusLinear_apply, SemiDirect.lie_eq_mk, map_add, map_sub,
        LinearMap.add_apply, LinearMap.sub_apply]
      rw [boxplusBase_comm, ← boxplusBase_boxplusFiber_comm ρ z.fst w.snd t,
        ← boxplusBase_boxplusFiber_comm ρ w.fst z.snd t, ← boxplusFiber_comm z.snd w.snd t]; abel)
    (fun z a t ↦ by
      simp only [boxplusLinear_apply, SemiDirect.lie_base_apply, map_smul, smul_add]
      have hbase : boxplusBase ρ V z.fst (a • t) =
          a • boxplusBase ρ V z.fst t + ⁅z.fst, a⁆ • t := by
        induction t using RightBaseTensor.induction_on with
        | tmul_mem v m =>
          simp only [RightBaseTensor.smul_tmul, boxplusBase_tmul, ρ.leibniz,
            RightBaseTensor.tmul_add]
        | add _ _ ih₁ ih₂ => simp only [smul_add, map_add, ih₁, ih₂]; abel
      rw [hbase]; abel)

section BoxplusAPI
variable {V : Type*} [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
/-- Additive decomposition of `WeakRep.boxplus` into `boxplusBase` and `boxplusFiber`. -/
theorem boxplus_def (ρ : WeakRep R A L M) (z : SemiDirect (scalarLieAction R A L g))
    (t : RightBaseTensor R A V M) :
    ρ.boxplus g V z t = boxplusBase ρ V z.fst t + boxplusFiber R A g V M z.snd t := rfl
@[simp, grind =] theorem boxplus_tmul (ρ : WeakRep R A L M) (x : L) (a : A) (u : g) (v : V)
    (m : M) : ρ.boxplus g V ⟨x, a ⊗ₜ[R] u⟩ (RightBaseTensor.tmul v m) =
      RightBaseTensor.tmul v (ρ x m) + RightBaseTensor.tmul ⁅u, v⁆ (a • m) := rfl
@[simp, grind =] theorem boxplus_zero_snd_tmul (ρ : WeakRep R A L M) (x : L) (v : V) (m : M) :
    ρ.boxplus g V ⟨x, 0⟩ (RightBaseTensor.tmul v m) = RightBaseTensor.tmul v (ρ x m) := by
  simp [boxplus_def]
/-- If `ρ` is a full `A`-linear representation, then so is `ρ.boxplus g V`. -/
theorem isRep_boxplus {ρ : WeakRep R A L M} (hρ : ρ.IsRep) : (ρ.boxplus g V).IsRep := by
  intro b z t
  simp only [boxplus_def, SemiDirect.smul_eq_mk, map_smul, LinearMap.smul_apply, smul_add]
  have hbase : boxplusBase ρ V (b • z.fst) t = b • boxplusBase ρ V z.fst t := by
    induction t using RightBaseTensor.induction_on with
    | tmul_mem v m => simp only [boxplusBase_tmul, hρ b z.fst m, RightBaseTensor.smul_tmul]
    | add _ _ ih₁ ih₂ => simp only [map_add, smul_add, ih₁, ih₂]
  rw [hbase]
/-- If `V` admits an `R`-linear functional `f : V →ₗ[R] R` with `f v₀ = 1`, then
`(ρ.boxplus g V).IsRep` implies `ρ.IsRep`. -/
theorem isRep_of_isRep_boxplus_of_exists_dual {ρ : WeakRep R A L M}
    (hv : ∃ (f : V →ₗ[R] R) (v₀ : V), f v₀ = 1) (h : (ρ.boxplus g V).IsRep) : ρ.IsRep := by
  rcases hv with ⟨f, v₀, hv₀⟩
  let π : RightBaseTensor R A V M →ₗ[A] M :=
    (RightBaseTensor.lidEquiv R A M).toLinearMap.comp (RightBaseTensor.map f LinearMap.id)
  intro a x m
  have h0 := congrArg π (h a ⟨x, 0⟩ (RightBaseTensor.tmul v₀ m))
  have hsmul : a • (⟨x, 0⟩ : SemiDirect (scalarLieAction R A L g)) = ⟨a • x, 0⟩ := by ext <;> simp
  rw [hsmul, boxplus_zero_snd_tmul, boxplus_zero_snd_tmul, π.map_smul] at h0
  simpa [π, hv₀] using h0
end BoxplusAPI

/-- On `TrivialLieModule R g R`, `(ρ.boxplus g (TrivialLieModule R g R)).IsRep` holds iff
`ρ.IsRep`. -/
theorem isRep_boxplus_trivialUnit_iff (ρ : WeakRep R A L M) :
    (ρ.boxplus g (TrivialLieModule R g R)).IsRep ↔ ρ.IsRep :=
  ⟨isRep_of_isRep_boxplus_of_exists_dual
    ⟨(TrivialLieModule.equiv R g R).toLinearMap, (TrivialLieModule.equiv R g R).symm 1, by simp⟩,
    isRep_boxplus⟩
end Boxplus
end WeakRep

end LieRinehartAlgebra
end Papers.arxiv_1908_02549

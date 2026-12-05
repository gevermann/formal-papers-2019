module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Burghelea, "Comparison between
   \"Parametrized homology via zigzag persistence\" and \"Refined homology in the presence of a
   real-valued continuous function\"", arXiv:1904.02626 (v2), https://arxiv.org/abs/1904.02626.
   Original paper copyright (c) 2019 Dan Burghelea, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

/-!
# Integer-graded singular homology and uniform Mayer–Vietoris exactness

This file packages singular homology with coefficients in a ring `k` as a `ℤ`-graded family of
`k`-modules `zSingularHomology k Y r`, agreeing with native singular homology in
nonnegative degrees `r = n` (`n : ℕ`) and vanishing (`⊥ : Submodule k k`) in negative degrees
`r < 0`. Extending singular homology to all integer degrees `r : ℤ` allows degree shifts `r - 1`
in Mayer–Vietoris connecting homomorphisms and barcode degree shifts to be stated uniformly across
positive, zero, and negative degrees without natural-number subtraction truncation.

## Main declarations

* `zSingularHomology`: `ℤ`-graded singular homology of a topological space `Y`
  with coefficients in a ring `k`, valued in `ModuleCat.{u} k`.
* `zSingularHomologyMap`, `zSingularLinearMap`: functorial
  morphisms in `ModuleCat.{u} k` and `k`-linear maps induced by a continuous map `g : C(Y, Z)`.
* `zSingularInclusion`, `zSingularSubtype`: `k`-linear maps on
  `ℤ`-graded singular homology induced by subspace inclusions `A ⊆ B` and `A ⊆ X`.
* `zSingularLinearMap_eq_of_homotopy`,
  `zSingularLinearEquivOfHomotopyEquiv`,
  `zSingularLinearEquivOfHomeomorph`: homotopy invariance and induced linear
  equivalences for homotopy equivalences and homeomorphisms.
* `subsingleton_zSingularHomology_of_isEmpty`,
  `finrank_zSingularHomology_of_isEmpty`,
  `subsingleton_zSingularHomology_of_contractibleSpace`,
  `finrank_zSingularHomology_of_contractibleSpace`,
  `moduleFinite_zSingularHomology_of_contractibleSpace`: vanishing, finiteness,
  and dimension formulas for empty and contractible spaces across all integer degrees.
* `zMayerVietorisDelta`, `zMayerVietoris_eq_iff_exists_inter`,
  `zMayerVietoris_ker_delta_eq_sup_range`,
  `zMayerVietoris_range_delta_eq_inf_ker`: uniform `ℤ`-graded Mayer–Vietoris
  connecting linear map and exactness for two open sets covering `X`.
* `zMayerVietorisSubspaceDelta`,
  `zMayerVietorisSubspace_eq_iff_exists_inter`,
  `zMayerVietorisSubspace_ker_delta_eq_sup_range`,
  `zMayerVietorisSubspace_range_delta_eq_inf_ker`: uniform `ℤ`-graded
  Mayer–Vietoris exactness for two open sets of `X` whose union is a subspace `W`.
* `zSingularDisjointUnionLinearEquiv`: additivity isomorphism
  `(H_r(U; k) × H_r(V; k)) ≃ₗ[k] H_r(W; k)` when `W = U ∪ V` is a disjoint union of open sets.

## Source correspondence

* `arXiv:1904.02626v2`, Section 2.2 (`BH-definitions`): provides the genuine `ℤ`-graded singular
  homology functor `H_r(-; k)` (including degree `r - 1` shifts) and subspace inclusion maps
  underlying the vector spaces `\mathbb{I}_a(r)`, `\mathbb{I}^a(r)`, `\mathbb{F}_r(a, b)`, and
  `\mathbb{T}_r(a, b)` together with their Mayer–Vietoris exactness properties.
-/

public section

noncomputable section

open CategoryTheory Limits Topology

universe u

namespace Papers.arxiv_1904_02626

/-! ### `ℤ`-graded singular homology carrier and functorial maps -/

/-- The `ℤ`-graded singular homology of a topological space `Y` with coefficients in a ring `k`.
In nonnegative degrees `Int.ofNat n`, this is the `n`-th singular homology `k`-module of `Y`; in
negative degrees `Int.negSucc _`, this is the trivial submodule `⊥ : Submodule k k`. -/
@[expose]
def zSingularHomology (k : Type u) [Ring k] (Y : Type u) [TopologicalSpace Y] :
    ℤ → ModuleCat.{u} k
  | Int.ofNat n =>
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
        (ModuleCat.of k k)).obj (TopCat.of Y)
  | Int.negSucc _ => ModuleCat.of k ↥(⊥ : Submodule k k)

/-- Unfolding characterization of `zSingularHomology` by cases on integer degree. -/
theorem zSingularHomology_def (k : Type u) [Ring k] (Y : Type u) [TopologicalSpace Y] (r : ℤ) :
    zSingularHomology k Y r =
      match r with
      | Int.ofNat n =>
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
            (ModuleCat.of k k)).obj (TopCat.of Y)
      | Int.negSucc _ => ModuleCat.of k ↥(⊥ : Submodule k k) := by
  cases r <;> rfl

@[simp]
theorem zSingularHomology_natCast (k : Type u) [Ring k] (Y : Type u) [TopologicalSpace Y]
    (n : ℕ) :
    zSingularHomology k Y (n : ℤ) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
        (ModuleCat.of k k)).obj (TopCat.of Y) := by
  rfl

@[simp]
theorem zSingularHomology_zero (k : Type u) [Ring k] (Y : Type u) [TopologicalSpace Y] :
    zSingularHomology k Y 0 =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) 0).obj
        (ModuleCat.of k k)).obj (TopCat.of Y) := by
  rfl

@[simp]
theorem zSingularHomology_negSucc (k : Type u) [Ring k] (Y : Type u) [TopologicalSpace Y]
    (n : ℕ) :
    zSingularHomology k Y (Int.negSucc n) = ModuleCat.of k ↥(⊥ : Submodule k k) := by
  rfl

/-- The morphism in `ModuleCat.{u} k` induced on degree-`r` singular homology by a continuous map
`g : C(Y, Z)`. -/
@[expose]
def zSingularHomologyMap (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z)) :
    ∀ r : ℤ, zSingularHomology k Y r ⟶ zSingularHomology k Z r
  | Int.ofNat n =>
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
        (ModuleCat.of k k)).map (TopCat.ofHom g)
  | Int.negSucc _ => 0

/-- Unfolding characterization of `zSingularHomologyMap` in nonnegative degrees. -/
theorem zSingularHomologyMap_def (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z)) (n : ℕ) :
    zSingularHomologyMap k g (n : ℤ) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
        (ModuleCat.of k k)).map (TopCat.ofHom g) := by
  rfl

/-- The `k`-linear map induced on degree-`r` singular homology by a continuous map `g : C(Y, Z)`. -/
@[expose]
def zSingularLinearMap (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z)) (r : ℤ) :
    (zSingularHomology k Y r : Type u) →ₗ[k] (zSingularHomology k Z r : Type u) :=
  (zSingularHomologyMap k g r).hom

/-- `zSingularLinearMap` is the underlying `k`-linear map of `zSingularHomologyMap`. -/
theorem zSingularLinearMap_def (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z)) (r : ℤ) :
    zSingularLinearMap k g r = (zSingularHomologyMap k g r).hom := by
  rfl

/-- In negative degrees `r < 0`, `zSingularHomology k Y r` is a subsingleton. -/
theorem subsingleton_zSingularHomology_of_lt_zero (k : Type u) [Ring k]
    (Y : Type u) [TopologicalSpace Y] {r : ℤ} (hr : r < 0) :
    Subsingleton (zSingularHomology k Y r) := by
  cases r with
  | ofNat n => lia
  | negSucc n => exact inferInstanceAs (Subsingleton ↥(⊥ : Submodule k k))

/-- In negative degrees `r < 0`, `zSingularHomology k Y r` is a zero object of `ModuleCat.{u} k`. -/
theorem isZero_zSingularHomology_of_lt_zero (k : Type u) [Ring k]
    (Y : Type u) [TopologicalSpace Y] {r : ℤ} (hr : r < 0) :
    IsZero (zSingularHomology k Y r) :=
  ModuleCat.isZero_iff_subsingleton.mpr (subsingleton_zSingularHomology_of_lt_zero k Y hr)

/-- In negative degrees `r < 0`, `zSingularHomology k Y r` is finitely generated over `k`. -/
theorem moduleFinite_zSingularHomology_of_lt_zero (k : Type u) [Ring k]
    (Y : Type u) [TopologicalSpace Y] {r : ℤ} (hr : r < 0) :
    Module.Finite k (zSingularHomology k Y r) := by
  have := subsingleton_zSingularHomology_of_lt_zero k Y hr
  infer_instance

/-- Over a division ring `k`, `zSingularHomology k Y r` has `finrank` zero in negative degrees. -/
theorem finrank_zSingularHomology_of_lt_zero (k : Type u) [DivisionRing k]
    (Y : Type u) [TopologicalSpace Y] {r : ℤ} (hr : r < 0) :
    Module.finrank k (zSingularHomology k Y r) = 0 := by
  have := subsingleton_zSingularHomology_of_lt_zero k Y hr
  exact Module.finrank_zero_of_subsingleton

@[simp]
theorem zSingularHomologyMap_id (k : Type u) [Ring k] {Y : Type u} [TopologicalSpace Y] (r : ℤ) :
    zSingularHomologyMap k (ContinuousMap.id Y) r = 𝟙 (zSingularHomology k Y r) := by
  cases r with
  | ofNat n =>
    change ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
      (ModuleCat.of k k)).map (TopCat.ofHom (ContinuousMap.id Y)) = _
    rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id]
    rfl
  | negSucc n =>
    exact (isZero_zSingularHomology_of_lt_zero k Y (Int.negSucc_lt_zero n)).eq_of_src _ _

@[simp]
theorem zSingularHomologyMap_comp (k : Type u) [Ring k] {Y Z W : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    (g' : C(Z, W)) (g : C(Y, Z)) (r : ℤ) :
    zSingularHomologyMap k (g'.comp g) r =
      zSingularHomologyMap k g r ≫ zSingularHomologyMap k g' r := by
  cases r with
  | ofNat n =>
    change ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
      (ModuleCat.of k k)).map (TopCat.ofHom (g'.comp g)) = _
    rw [TopCat.ofHom_comp, CategoryTheory.Functor.map_comp]
    rfl
  | negSucc n =>
    exact (isZero_zSingularHomology_of_lt_zero k W (Int.negSucc_lt_zero n)).eq_of_tgt _ _

@[simp]
theorem zSingularLinearMap_id (k : Type u) [Ring k] {Y : Type u} [TopologicalSpace Y] (r : ℤ) :
    zSingularLinearMap k (ContinuousMap.id Y) r = LinearMap.id := by
  rw [zSingularLinearMap_def, zSingularHomologyMap_id, ModuleCat.hom_id]

@[simp]
theorem zSingularLinearMap_comp (k : Type u) [Ring k] {Y Z W : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    (g' : C(Z, W)) (g : C(Y, Z)) (r : ℤ) :
    zSingularLinearMap k (g'.comp g) r =
      (zSingularLinearMap k g' r).comp (zSingularLinearMap k g r) := by
  rw [zSingularLinearMap_def, zSingularHomologyMap_comp, ModuleCat.hom_comp]
  rfl

/-- Applying `zSingularLinearMap` of a composite continuous map evaluates sequentially. -/
theorem zSingularLinearMap_comp_apply (k : Type u) [Ring k] {Y Z W : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    (g' : C(Z, W)) (g : C(Y, Z)) (r : ℤ) (x : zSingularHomology k Y r) :
    zSingularLinearMap k (g'.comp g) r x =
      zSingularLinearMap k g' r (zSingularLinearMap k g r x) := by
  rw [zSingularLinearMap_comp, LinearMap.comp_apply]

/-! ### Subspace inclusion linear maps -/

section Subspace

variable (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]

/-- The `k`-linear map on degree-`r` singular homology induced by an inclusion `A ⊆ B` of subsets
of `X`. -/
@[expose]
def zSingularInclusion {A B : Set X} (h : A ⊆ B) (r : ℤ) :
    (zSingularHomology k ↥A r : Type u) →ₗ[k] (zSingularHomology k ↥B r : Type u) :=
  zSingularLinearMap k ⟨Set.inclusion h, continuous_inclusion h⟩ r

/-- Unfolding characterization of `zSingularInclusion`. -/
theorem zSingularInclusion_def {A B : Set X} (h : A ⊆ B) (r : ℤ) :
    zSingularInclusion k h r =
      zSingularLinearMap k ⟨Set.inclusion h, continuous_inclusion h⟩ r := by
  rfl

/-- The `k`-linear map on degree-`r` singular homology induced by the ambient inclusion
`↥A → X` of a subset `A : Set X`. -/
@[expose]
def zSingularSubtype (A : Set X) (r : ℤ) :
    (zSingularHomology k ↥A r : Type u) →ₗ[k] (zSingularHomology k X r : Type u) :=
  zSingularLinearMap k (ContinuousMap.subtypeVal A) r

/-- Unfolding characterization of `zSingularSubtype`. -/
theorem zSingularSubtype_def (A : Set X) (r : ℤ) :
    zSingularSubtype k A r = zSingularLinearMap k (ContinuousMap.subtypeVal A) r := by
  rfl

@[simp]
theorem zSingularInclusion_refl {A : Set X} (h : A ⊆ A) (r : ℤ) :
    zSingularInclusion k h r = LinearMap.id := by
  have hid : (⟨Set.inclusion h, continuous_inclusion h⟩ : C(↥A, ↥A)) = ContinuousMap.id ↥A := by
    ext x
    rfl
  rw [zSingularInclusion_def, hid, zSingularLinearMap_id]

/-- Functoriality of `zSingularInclusion` under composition of subset inclusions `A ⊆ B ⊆ C`. -/
@[simp]
theorem zSingularInclusion_trans {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (r : ℤ) :
    (zSingularInclusion k hBC r).comp (zSingularInclusion k hAB r) =
      zSingularInclusion k (hAB.trans hBC) r := by
  rw [zSingularInclusion_def, zSingularInclusion_def, zSingularInclusion_def,
    ← zSingularLinearMap_comp]
  rfl

@[simp]
theorem zSingularInclusion_trans_apply {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (r : ℤ)
    (x : zSingularHomology k ↥A r) :
    zSingularInclusion k hBC r (zSingularInclusion k hAB r x) =
      zSingularInclusion k (hAB.trans hBC) r x := by
  rw [← LinearMap.comp_apply, zSingularInclusion_trans]

/-- Composing the ambient inclusion `↥B → X` with `↥A → ↥B` yields the ambient inclusion
`↥A → X`. -/
@[simp]
theorem zSingularSubtype_comp_inclusion {A B : Set X} (h : A ⊆ B) (r : ℤ) :
    (zSingularSubtype k B r).comp (zSingularInclusion k h r) = zSingularSubtype k A r := by
  rw [zSingularSubtype_def, zSingularInclusion_def, zSingularSubtype_def,
    ← zSingularLinearMap_comp]
  rfl

@[simp]
theorem zSingularSubtype_inclusion_apply {A B : Set X} (h : A ⊆ B) (r : ℤ)
    (x : zSingularHomology k ↥A r) :
    zSingularSubtype k B r (zSingularInclusion k h r x) = zSingularSubtype k A r x := by
  rw [← LinearMap.comp_apply, zSingularSubtype_comp_inclusion]

/-- An equality of subsets `A = B` induces a bijection on `ℤ`-graded singular homology. -/
theorem bijective_zSingularInclusion_of_eq {A B : Set X} (h : A = B) (r : ℤ) :
    Function.Bijective (zSingularInclusion k h.subset r) := by
  subst h
  rw [zSingularInclusion_refl]
  exact Function.bijective_id

end Subspace

/-! ### Homotopy invariance, empty spaces, and contractible spaces -/

/-- Homotopic continuous maps induce the same morphism in `ModuleCat.{u} k` on `ℤ`-graded singular
homology in every degree `r : ℤ`. -/
theorem zSingularHomologyMap_eq_of_homotopy (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] {g₁ g₂ : C(Y, Z)}
    (H : ContinuousMap.Homotopy g₁ g₂) (r : ℤ) :
    zSingularHomologyMap k g₁ r = zSingularHomologyMap k g₂ r := by
  cases r with
  | ofNat n =>
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom g₁) (g := TopCat.ofHom g₂) H (ModuleCat.of k k) n
  | negSucc _ => rfl

/-- Homotopic continuous maps induce the same `k`-linear map on `ℤ`-graded singular homology in
every degree `r : ℤ`. -/
theorem zSingularLinearMap_eq_of_homotopy (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] {g₁ g₂ : C(Y, Z)}
    (H : ContinuousMap.Homotopy g₁ g₂) (r : ℤ) :
    zSingularLinearMap k g₁ r = zSingularLinearMap k g₂ r :=
  congrArg ModuleCat.Hom.hom (zSingularHomologyMap_eq_of_homotopy k H r)

/-- Continuous maps related by `ContinuousMap.Homotopic` induce the same `k`-linear map on
`ℤ`-graded singular homology. -/
theorem zSingularLinearMap_eq_of_homotopic (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] {g₁ g₂ : C(Y, Z)}
    (H : g₁.Homotopic g₂) (r : ℤ) :
    zSingularLinearMap k g₁ r = zSingularLinearMap k g₂ r :=
  H.elim fun h ↦ zSingularLinearMap_eq_of_homotopy k h r

/-- A homotopy equivalence `e : ContinuousMap.HomotopyEquiv Y Z` induces a `k`-linear equivalence
on `ℤ`-graded singular homology in every degree `r : ℤ`. -/
def zSingularLinearEquivOfHomotopyEquiv (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (e : ContinuousMap.HomotopyEquiv Y Z) (r : ℤ) :
    (zSingularHomology k Y r : Type u) ≃ₗ[k] (zSingularHomology k Z r : Type u) :=
  LinearEquiv.ofLinearMap
    (zSingularLinearMap k e.toFun r)
    (zSingularLinearMap k e.invFun r)
    (by
      rw [← zSingularLinearMap_comp, zSingularLinearMap_eq_of_homotopic k e.right_inv r,
        zSingularLinearMap_id])
    (by
      rw [← zSingularLinearMap_comp, zSingularLinearMap_eq_of_homotopic k e.left_inv r,
        zSingularLinearMap_id])

@[simp]
theorem zSingularLinearEquivOfHomotopyEquiv_toLinearMap (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (e : ContinuousMap.HomotopyEquiv Y Z) (r : ℤ) :
    (zSingularLinearEquivOfHomotopyEquiv k e r).toLinearMap = zSingularLinearMap k e.toFun r := by
  rfl

@[simp]
theorem zSingularLinearEquivOfHomotopyEquiv_symm_toLinearMap (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (e : ContinuousMap.HomotopyEquiv Y Z) (r : ℤ) :
    (zSingularLinearEquivOfHomotopyEquiv k e r).symm.toLinearMap =
      zSingularLinearMap k e.invFun r := by
  rfl

@[simp]
theorem zSingularLinearEquivOfHomotopyEquiv_apply (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (e : ContinuousMap.HomotopyEquiv Y Z) (r : ℤ)
    (x : zSingularHomology k Y r) :
    zSingularLinearEquivOfHomotopyEquiv k e r x = zSingularLinearMap k e.toFun r x := by
  rfl

@[simp]
theorem zSingularLinearEquivOfHomotopyEquiv_symm_apply (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (e : ContinuousMap.HomotopyEquiv Y Z) (r : ℤ)
    (y : zSingularHomology k Z r) :
    (zSingularLinearEquivOfHomotopyEquiv k e r).symm y = zSingularLinearMap k e.invFun r y := by
  rfl

/-- A homeomorphism `e : Y ≃ₜ Z` induces a `k`-linear equivalence on `ℤ`-graded singular homology
in every degree `r : ℤ`. -/
def zSingularLinearEquivOfHomeomorph (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) (r : ℤ) :
    (zSingularHomology k Y r : Type u) ≃ₗ[k] (zSingularHomology k Z r : Type u) :=
  LinearEquiv.ofLinearMap
    (zSingularLinearMap k (e : C(Y, Z)) r)
    (zSingularLinearMap k (e.symm : C(Z, Y)) r)
    (by
      rw [← zSingularLinearMap_comp]
      have h : (e : C(Y, Z)).comp (e.symm : C(Z, Y)) = ContinuousMap.id Z := by
        ext z
        exact e.apply_symm_apply z
      rw [h, zSingularLinearMap_id])
    (by
      rw [← zSingularLinearMap_comp]
      have h : (e.symm : C(Z, Y)).comp (e : C(Y, Z)) = ContinuousMap.id Y := by
        ext y
        exact e.symm_apply_apply y
      rw [h, zSingularLinearMap_id])

@[simp]
theorem zSingularLinearEquivOfHomeomorph_toLinearMap (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) (r : ℤ) :
    (zSingularLinearEquivOfHomeomorph k e r).toLinearMap =
      zSingularLinearMap k (e : C(Y, Z)) r := by
  rfl

@[simp]
theorem zSingularLinearEquivOfHomeomorph_symm (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) (r : ℤ) :
    (zSingularLinearEquivOfHomeomorph k e r).symm =
      zSingularLinearEquivOfHomeomorph k e.symm r := by
  rfl

@[simp]
theorem zSingularLinearEquivOfHomeomorph_apply (k : Type u) [Ring k] {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) (r : ℤ)
    (x : zSingularHomology k Y r) :
    zSingularLinearEquivOfHomeomorph k e r x = zSingularLinearMap k (e : C(Y, Z)) r x := by
  rfl

/-- For an empty space `Y`, `zSingularHomology k Y r` is a zero object of `ModuleCat.{u} k` in
every integer degree `r : ℤ`. -/
theorem isZero_zSingularHomology_of_isEmpty (k : Type u) [Ring k]
    (Y : Type u) [TopologicalSpace Y] [IsEmpty Y] (r : ℤ) :
    IsZero (zSingularHomology k Y r) := by
  cases r with
  | negSucc n => exact isZero_zSingularHomology_of_lt_zero k Y (Int.negSucc_lt_zero n)
  | ofNat n =>
    cases n with
    | zero =>
      exact TauCeti.isZero_singularHomologyFunctor_zero_of_isEmpty (ModuleCat.of k k) (TopCat.of Y)
    | succ m =>
      have : Subsingleton (TopCat.of Y) := inferInstanceAs (Subsingleton Y)
      exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{u} k) (m + 1) (ModuleCat.of k k) (TopCat.of Y) m.succ_ne_zero

/-- For an empty space `Y`, `zSingularHomology k Y r` is a subsingleton in every integer degree
`r : ℤ`. -/
theorem subsingleton_zSingularHomology_of_isEmpty (k : Type u) [Ring k]
    (Y : Type u) [TopologicalSpace Y] [IsEmpty Y] (r : ℤ) :
    Subsingleton (zSingularHomology k Y r) :=
  ModuleCat.isZero_iff_subsingleton.mp (isZero_zSingularHomology_of_isEmpty k Y r)

/-- For an empty space `Y`, `zSingularHomology k Y r` is finitely generated over `k` in every
integer degree `r : ℤ`. -/
theorem moduleFinite_zSingularHomology_of_isEmpty (k : Type u) [Ring k]
    (Y : Type u) [TopologicalSpace Y] [IsEmpty Y] (r : ℤ) :
    Module.Finite k (zSingularHomology k Y r) := by
  have := subsingleton_zSingularHomology_of_isEmpty k Y r
  infer_instance

/-- Over a division ring `k`, the `ℤ`-graded singular homology of an empty space has `finrank` zero
in every integer degree `r : ℤ`. -/
@[simp]
theorem finrank_zSingularHomology_of_isEmpty (k : Type u) [DivisionRing k]
    (Y : Type u) [TopologicalSpace Y] [IsEmpty Y] (r : ℤ) :
    Module.finrank k (zSingularHomology k Y r) = 0 := by
  have := subsingleton_zSingularHomology_of_isEmpty k Y r
  exact Module.finrank_zero_of_subsingleton

/-- For a contractible space `Y`, `zSingularHomology k Y r` is a subsingleton in every nonzero
integer degree `r ≠ 0`. -/
theorem subsingleton_zSingularHomology_of_contractibleSpace (k : Type u) [Ring k]
    (Y : Type u) [TopologicalSpace Y] [ContractibleSpace Y] {r : ℤ} (hr : r ≠ 0) :
    Subsingleton (zSingularHomology k Y r) := by
  cases r with
  | negSucc n => exact subsingleton_zSingularHomology_of_lt_zero k Y (Int.negSucc_lt_zero n)
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl hr
    | succ m =>
      have : ContractibleSpace (TopCat.of Y) := ‹ContractibleSpace Y›
      exact ModuleCat.subsingleton_singularHomology_of_contractibleSpace
        (ModuleCat.of k k) (TopCat.of Y) m

/-- For a contractible space `Y`, `zSingularHomology k Y r` is finitely generated over `k` in
every integer degree `r : ℤ`. -/
theorem moduleFinite_zSingularHomology_of_contractibleSpace (k : Type u) [Ring k]
    (Y : Type u) [TopologicalSpace Y] [ContractibleSpace Y] (r : ℤ) :
    Module.Finite k (zSingularHomology k Y r) := by
  cases r with
  | negSucc n => exact moduleFinite_zSingularHomology_of_lt_zero k Y (Int.negSucc_lt_zero n)
  | ofNat n =>
    have : ContractibleSpace (TopCat.of Y) := ‹ContractibleSpace Y›
    have : Module.Finite k (ModuleCat.of k k) := inferInstanceAs (Module.Finite k k)
    exact ModuleCat.finite_singularHomology_of_contractibleSpace (ModuleCat.of k k) (TopCat.of Y) n

/-- Over a division ring `k`, the `ℤ`-graded singular homology of a contractible space `Y` has
`finrank` equal to `1` in degree `0` and `0` in all other integer degrees. -/
theorem finrank_zSingularHomology_of_contractibleSpace (k : Type u) [DivisionRing k]
    (Y : Type u) [TopologicalSpace Y] [ContractibleSpace Y] (r : ℤ) :
    Module.finrank k (zSingularHomology k Y r) = if r = 0 then 1 else 0 := by
  by_cases hr : r = 0
  · subst hr
    rw [ite_eq_left rfl]
    have : ContractibleSpace (TopCat.of Y) := ‹ContractibleSpace Y›
    change Module.finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) 0).obj
      (ModuleCat.of k k)).obj (TopCat.of Y)) = 1
    rw [ModuleCat.finrank_singularHomology_of_contractibleSpace, ite_eq_left rfl]
    exact ModuleCat.finrank_of_self k
  · rw [ite_eq_right hr]
    have := subsingleton_zSingularHomology_of_contractibleSpace k Y hr
    exact Module.finrank_zero_of_subsingleton

/-- Over a division ring `k`, the degree-`0` singular homology of a contractible space `Y` has
`finrank` equal to `1`. -/
@[simp]
theorem finrank_zSingularHomology_zero_of_contractibleSpace (k : Type u) [DivisionRing k]
    (Y : Type u) [TopologicalSpace Y] [ContractibleSpace Y] :
    Module.finrank k (zSingularHomology k Y 0) = 1 := by
  rw [finrank_zSingularHomology_of_contractibleSpace, ite_eq_left rfl]

/-! ### Uniform `ℤ`-graded Mayer–Vietoris exactness on open covers -/

section MayerVietoris

private lemma eq_of_subsingleton_submodule {k M : Type u} [Ring k] [AddCommGroup M] [Module k M]
    [Subsingleton M] (S₁ S₂ : Submodule k M) : S₁ = S₂ := by
  ext x
  obtain rfl : x = 0 := Subsingleton.elim x 0
  simp

private def mvFromBiprod (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (zSingularHomology k ↥U (Int.ofNat n) ⊞ zSingularHomology k ↥V (Int.ofNat n)) ⟶
      zSingularHomology k X (Int.ofNat n) :=
  SSet.mayerVietorisFromBiprod (ModuleCat.of k k)
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) n

private def mvToBiprod (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (m : ℕ) :
    zSingularHomology k ↥(U ∩ V) (Int.ofNat m) ⟶
      (zSingularHomology k ↥U (Int.ofNat m) ⊞ zSingularHomology k ↥V (Int.ofNat m)) :=
  SSet.mayerVietorisToBiprod (ModuleCat.of k k)
    (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
    (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))) m

private lemma inl_mvFromBiprod (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    ((biprod.inl : zSingularHomology k ↥U (Int.ofNat n) ⟶
        zSingularHomology k ↥U (Int.ofNat n) ⊞ zSingularHomology k ↥V (Int.ofNat n)) ≫
      mvFromBiprod k U V n).hom = zSingularSubtype k U (Int.ofNat n) :=
  congrArg ModuleCat.Hom.hom (SSet.inl_mayerVietorisFromBiprod (ModuleCat.of k k)
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) n)

private lemma inr_mvFromBiprod (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    ((biprod.inr : zSingularHomology k ↥V (Int.ofNat n) ⟶
        zSingularHomology k ↥U (Int.ofNat n) ⊞ zSingularHomology k ↥V (Int.ofNat n)) ≫
      mvFromBiprod k U V n).hom = zSingularSubtype k V (Int.ofNat n) :=
  congrArg ModuleCat.Hom.hom (SSet.inr_mayerVietorisFromBiprod (ModuleCat.of k k)
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) n)

private lemma mvToBiprod_fst (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (m : ℕ) :
    (mvToBiprod k U V m ≫
      (biprod.fst : zSingularHomology k ↥U (Int.ofNat m) ⊞ zSingularHomology k ↥V (Int.ofNat m) ⟶
        zSingularHomology k ↥U (Int.ofNat m))).hom =
      zSingularInclusion k (Set.inter_subset_left (s := U) (t := V)) (Int.ofNat m) :=
  congrArg ModuleCat.Hom.hom (SSet.mayerVietorisToBiprod_fst (ModuleCat.of k k)
    (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
    (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))) m)

private lemma mvToBiprod_snd (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (m : ℕ) :
    (mvToBiprod k U V m ≫
      (biprod.snd : zSingularHomology k ↥U (Int.ofNat m) ⊞ zSingularHomology k ↥V (Int.ofNat m) ⟶
        zSingularHomology k ↥V (Int.ofNat m))).hom =
      -zSingularInclusion k (Set.inter_subset_right (s := U) (t := V)) (Int.ofNat m) :=
  congrArg ModuleCat.Hom.hom (SSet.mayerVietorisToBiprod_snd (ModuleCat.of k k)
    (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
    (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))) m)

private lemma mv_exact₂ (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (z : (zSingularHomology k ↥U (Int.ofNat n) ⊞ zSingularHomology k ↥V (Int.ofNat n) :
      ModuleCat.{u} k))
    (hz : (mvFromBiprod k U V n).hom z = 0) :
    ∃ w : zSingularHomology k ↥(U ∩ V) (Int.ofNat n), (mvToBiprod k U V n).hom w = z :=
  (ShortComplex.moduleCat_exact_iff _).1
    (TopCat.mayerVietoris_exact₂ (ModuleCat.of k k) (X := TopCat.of X) hU hV hUV n) z hz

private def mvPosDelta (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (m : ℕ) :
    zSingularHomology k X (Int.ofNat (m + 1)) ⟶ zSingularHomology k ↥(U ∩ V) (Int.ofNat m) :=
  TopCat.mayerVietorisδ (R := ModuleCat.of k k) (X := TopCat.of X) hU hV hUV (m + 1) m rfl

private def zMayerVietorisDeltaHom (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∀ r : ℤ, zSingularHomology k X r ⟶ zSingularHomology k ↥(U ∩ V) (r - 1)
  | Int.ofNat 0 => 0
  | Int.ofNat (m + 1) =>
      mvPosDelta k hU hV hUV m ≫ eqToHom (congrArg (zSingularHomology k ↥(U ∩ V)) (by lia))
  | Int.negSucc _ => 0

/-- The `ℤ`-graded Mayer–Vietoris connecting `k`-linear map
`H_r(X; k) →ₗ[k] H_{r - 1}(U ∩ V; k)` associated to an open cover `U ∪ V = Set.univ` of `X`.
In positive degrees `r = m + 1`, this is the singular Mayer–Vietoris connecting homomorphism; in
degrees `r ≤ 0`, its codomain is trivial and the map is `0`. -/
def zMayerVietorisDelta (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (r : ℤ) :
    (zSingularHomology k X r : Type u) →ₗ[k] (zSingularHomology k ↥(U ∩ V) (r - 1) : Type u) :=
  (zMayerVietorisDeltaHom k hU hV hUV r).hom

/-- Unfolding characterization of `zMayerVietorisDelta` in nonpositive degrees `r ≤ 0`. -/
theorem zMayerVietorisDelta_of_nonpos (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {r : ℤ}
    (hr : r ≤ 0) : zMayerVietorisDelta k hU hV hUV r = 0 := by
  have := subsingleton_zSingularHomology_of_lt_zero k ↥(U ∩ V) (r := r - 1) (by lia)
  exact Subsingleton.elim _ _

private lemma biprod_decomp {k : Type u} [Ring k] (A B : ModuleCat.{u} k)
    (z : (A ⊞ B : ModuleCat.{u} k)) :
    (biprod.inl : A ⟶ A ⊞ B).hom ((biprod.fst : A ⊞ B ⟶ A).hom z) +
      (biprod.inr : B ⟶ A ⊞ B).hom ((biprod.snd : A ⊞ B ⟶ B).hom z) = z := by
  simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.id_apply] using
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (biprod.total (X := A) (Y := B))) z

private lemma range_mvFromBiprod_eq_sup (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    LinearMap.range (mvFromBiprod k U V n).hom =
      LinearMap.range (zSingularSubtype k U (Int.ofNat n)) ⊔
        LinearMap.range (zSingularSubtype k V (Int.ofNat n)) := by
  let AU := zSingularHomology k ↥U (Int.ofNat n)
  let AV := zSingularHomology k ↥V (Int.ofNat n)
  let iU : AU ⟶ AU ⊞ AV := biprod.inl
  let iV : AV ⟶ AU ⊞ AV := biprod.inr
  let pU : AU ⊞ AV ⟶ AU := biprod.fst
  let pV : AU ⊞ AV ⟶ AV := biprod.snd
  let G := mvFromBiprod k U V n
  have hinl := inl_mvFromBiprod k U V n
  have hinr := inr_mvFromBiprod k U V n
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    have hGz : G.hom z =
        zSingularSubtype k U (Int.ofNat n) (pU.hom z) +
          zSingularSubtype k V (Int.ofNat n) (pV.hom z) := by
      calc G.hom z = G.hom (iU.hom (pU.hom z) + iV.hom (pV.hom z)) :=
            congrArg G.hom (biprod_decomp AU AV z).symm
        _ = (iU ≫ G).hom (pU.hom z) + (iV ≫ G).hom (pV.hom z) := by
            rw [map_add, ModuleCat.hom_comp, ModuleCat.hom_comp]; rfl
        _ = _ := by rw [hinl, hinr]
    rw [hGz]
    exact Submodule.add_mem_sup ⟨pU.hom z, rfl⟩ ⟨pV.hom z, rfl⟩
  · rw [sup_le_iff]
    exact ⟨by rintro _ ⟨u, rfl⟩; exact ⟨iU.hom u, by rw [← hinl, ModuleCat.hom_comp]; rfl⟩,
      by rintro _ ⟨v, rfl⟩; exact ⟨iV.hom v, by rw [← hinr, ModuleCat.hom_comp]; rfl⟩⟩

private lemma ker_mvToBiprod_eq_inf (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] (U V : Set X) (m : ℕ) :
    LinearMap.ker (mvToBiprod k U V m).hom =
      LinearMap.ker (zSingularInclusion k (Set.inter_subset_left (s := U) (t := V)) (Int.ofNat m)) ⊓
        LinearMap.ker
          (zSingularInclusion k (Set.inter_subset_right (s := U) (t := V)) (Int.ofNat m)) := by
  let AU := zSingularHomology k ↥U (Int.ofNat m)
  let AV := zSingularHomology k ↥V (Int.ofNat m)
  let pU : AU ⊞ AV ⟶ AU := biprod.fst
  let pV : AU ⊞ AV ⟶ AV := biprod.snd
  let F := mvToBiprod k U V m
  have hfst := mvToBiprod_fst k U V m
  have hsnd := mvToBiprod_snd k U V m
  ext w
  simp only [LinearMap.mem_ker, Submodule.mem_inf]
  refine ⟨fun hw ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h1 : (F ≫ pU).hom w = 0 := by rw [ModuleCat.hom_comp, LinearMap.comp_apply, hw, map_zero]
    have h2 : (F ≫ pV).hom w = 0 := by rw [ModuleCat.hom_comp, LinearMap.comp_apply, hw, map_zero]
    rw [hfst] at h1
    rw [hsnd, LinearMap.neg_apply, neg_eq_zero] at h2
    exact ⟨h1, h2⟩
  · have h1' : pU.hom (F.hom w) = 0 := by change (F ≫ pU).hom w = 0; rwa [hfst]
    have h2' : pV.hom (F.hom w) = 0 := by
      change (F ≫ pV).hom w = 0; rw [hsnd, LinearMap.neg_apply, neg_eq_zero]; exact h2
    rw [← biprod_decomp AU AV (F.hom w), h1', h2', map_zero, map_zero, add_zero]

/-- **Mayer–Vietoris exactness at `H_r(U) ⊕ H_r(V)`** across all integer degrees `r : ℤ`: for an
open cover `U ∪ V = Set.univ` of `X`, classes `u ∈ H_r(U; k)` and `v ∈ H_r(V; k)` have the same
image in `H_r(X; k)` if and only if they come from a common class `w ∈ H_r(U ∩ V; k)`. -/
theorem zMayerVietoris_eq_iff_exists_inter (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (r : ℤ)
    (u : zSingularHomology k ↥U r) (v : zSingularHomology k ↥V r) :
    zSingularSubtype k U r u = zSingularSubtype k V r v ↔
      ∃ w : zSingularHomology k ↥(U ∩ V) r,
        zSingularInclusion k Set.inter_subset_left r w = u ∧
          zSingularInclusion k Set.inter_subset_right r w = v := by
  refine ⟨fun huv ↦ ?_, fun ⟨w, hwU, hwV⟩ ↦ ?_⟩
  · cases r with
    | negSucc n =>
      have := subsingleton_zSingularHomology_of_lt_zero k ↥U (Int.negSucc_lt_zero n)
      have := subsingleton_zSingularHomology_of_lt_zero k ↥V (Int.negSucc_lt_zero n)
      exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    | ofNat n =>
      let AU := zSingularHomology k ↥U (Int.ofNat n)
      let AV := zSingularHomology k ↥V (Int.ofNat n)
      let iU : AU ⟶ AU ⊞ AV := biprod.inl
      let iV : AV ⟶ AU ⊞ AV := biprod.inr
      let pU : AU ⊞ AV ⟶ AU := biprod.fst
      let pV : AU ⊞ AV ⟶ AV := biprod.snd
      let z := iU.hom u - iV.hom v
      have hz : (mvFromBiprod k U V n).hom z = 0 := by
        have hinl := LinearMap.congr_fun (inl_mvFromBiprod k U V n) u
        have hinr := LinearMap.congr_fun (inr_mvFromBiprod k U V n) v
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hinl hinr
        change (mvFromBiprod k U V n).hom (iU.hom u - iV.hom v) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr (hinl.trans (huv.trans hinr.symm))
      obtain ⟨w, hw⟩ := mv_exact₂ k hU hV hUV n z hz
      refine ⟨w, ?_, ?_⟩
      · have hfst := LinearMap.congr_fun (mvToBiprod_fst k U V n) w
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hfst
        have h11 := LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom (biprod.inl_fst (X := AU) (Y := AV))) u
        have h12 := LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom (biprod.inr_fst (X := AU) (Y := AV))) v
        simp only [ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_zero,
          LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at h11 h12
        exact hfst.symm.trans ((congrArg pU.hom hw).trans
          (by rw [map_sub, h11, h12, sub_zero]))
      · have hsnd := LinearMap.congr_fun (mvToBiprod_snd k U V n) w
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.neg_apply] at hsnd
        have h21 := LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom (biprod.inl_snd (X := AU) (Y := AV))) u
        have h22 := LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom (biprod.inr_snd (X := AU) (Y := AV))) v
        simp only [ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_zero,
          LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at h21 h22
        exact neg_inj.mp (hsnd.symm.trans ((congrArg pV.hom hw).trans
          (by rw [map_sub, h21, h22, zero_sub])))
  · subst hwU hwV
    rw [zSingularSubtype_inclusion_apply, zSingularSubtype_inclusion_apply]

/-- **Mayer–Vietoris exactness at `H_r(X)`** across all integer degrees `r : ℤ`: the kernel of
`zMayerVietorisDelta` equals the sum of the images of `H_r(U; k)` and `H_r(V; k)` in `H_r(X; k)`. -/
theorem zMayerVietoris_ker_delta_eq_sup_range (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (r : ℤ) :
    LinearMap.ker (zMayerVietorisDelta k hU hV hUV r) =
      LinearMap.range (zSingularSubtype k U r) ⊔ LinearMap.range (zSingularSubtype k V r) := by
  cases r with
  | negSucc n =>
    have := subsingleton_zSingularHomology_of_lt_zero k X (Int.negSucc_lt_zero n)
    exact eq_of_subsingleton_submodule _ _
  | ofNat n =>
    cases n with
    | zero =>
      have h0 : zMayerVietorisDelta k hU hV hUV (Int.ofNat 0) = 0 :=
        zMayerVietorisDelta_of_nonpos k hU hV hUV le_rfl
      rw [h0, LinearMap.ker_zero, ← range_mvFromBiprod_eq_sup k U V 0]
      have hsurj : Function.Surjective (mvFromBiprod k U V 0).hom :=
        (ModuleCat.epi_iff_surjective _).1
          (TopCat.epi_mayerVietorisFromBiprod_zero (ModuleCat.of k k) (X := TopCat.of X) hUV)
      exact (LinearMap.range_eq_top.2 hsurj).symm
    | succ m =>
      let δ := mvPosDelta k hU hV hUV m
      let e := eqToIso
        (congrArg (zSingularHomology k ↥(U ∩ V)) (by lia : Int.ofNat m = Int.ofNat (m + 1) - 1))
      have hker : LinearMap.ker (zMayerVietorisDelta k hU hV hUV (Int.ofNat (m + 1))) =
          LinearMap.ker δ.hom := by
        change LinearMap.ker (δ ≫ e.hom).hom = LinearMap.ker δ.hom
        rw [ModuleCat.hom_comp]
        ext x
        simp only [LinearMap.mem_ker, LinearMap.comp_apply]
        exact ⟨fun hx ↦ e.toLinearEquiv.injective (hx.trans (map_zero _).symm),
          fun hx ↦ by rw [hx, map_zero]⟩
      have hex : LinearMap.range (mvFromBiprod k U V (m + 1)).hom = LinearMap.ker δ.hom :=
        (TopCat.mayerVietoris_exact₃ (ModuleCat.of k k) (X := TopCat.of X) hU hV hUV (m + 1) m
          rfl).moduleCat_range_eq_ker
      rw [hker, ← hex, range_mvFromBiprod_eq_sup k U V (m + 1)]

private lemma range_mvPosDelta_comp_eqToHom_eq_inf_ker (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (m : ℕ) (s : ℤ) (hs : Int.ofNat m = s) :
    LinearMap.range
        (mvPosDelta k hU hV hUV m ≫ eqToHom (congrArg (zSingularHomology k ↥(U ∩ V)) hs)).hom =
      LinearMap.ker (zSingularInclusion k (Set.inter_subset_left (s := U) (t := V)) s) ⊓
        LinearMap.ker (zSingularInclusion k (Set.inter_subset_right (s := U) (t := V)) s) := by
  subst hs
  simp only [eqToHom_refl, Category.comp_id]
  have hex : LinearMap.range (mvPosDelta k hU hV hUV m).hom =
      LinearMap.ker (mvToBiprod k U V m).hom :=
    (TopCat.mayerVietoris_exact₁ (ModuleCat.of k k) (X := TopCat.of X) hU hV hUV
      (m + 1) m rfl).moduleCat_range_eq_ker
  rw [hex, ker_mvToBiprod_eq_inf k U V m]

/-- **Mayer–Vietoris exactness at `H_{r - 1}(U ∩ V)`** across all integer degrees `r : ℤ`: the
image of `zMayerVietorisDelta` equals the intersection of the kernels of the inclusion maps into
`H_{r - 1}(U; k)` and `H_{r - 1}(V; k)`. -/
theorem zMayerVietoris_range_delta_eq_inf_ker (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (r : ℤ) :
    LinearMap.range (zMayerVietorisDelta k hU hV hUV r) =
      LinearMap.ker (zSingularInclusion k (Set.inter_subset_left (s := U) (t := V)) (r - 1)) ⊓
        LinearMap.ker
          (zSingularInclusion k (Set.inter_subset_right (s := U) (t := V)) (r - 1)) := by
  cases r with
  | negSucc n =>
    have := subsingleton_zSingularHomology_of_lt_zero k ↥(U ∩ V)
      (r := Int.negSucc n - 1) (by lia)
    exact eq_of_subsingleton_submodule _ _
  | ofNat n =>
    cases n with
    | zero =>
      have := subsingleton_zSingularHomology_of_lt_zero k ↥(U ∩ V)
        (r := Int.ofNat 0 - 1) (by lia)
      exact eq_of_subsingleton_submodule _ _
    | succ m =>
      exact range_mvPosDelta_comp_eqToHom_eq_inf_ker k hU hV hUV m
        (Int.ofNat (m + 1) - 1) (by lia)

/-! ### Subspace open covers and disjoint open unions -/

private def subtypePreimageHomeomorph {X : Type u} [TopologicalSpace X] {W A : Set X}
    {A' : Set ↥W} (hA : ∀ x : ↥W, x ∈ A' ↔ x.1 ∈ A) (hAW : A ⊆ W) : ↥A' ≃ₜ ↥A where
  toFun x := ⟨x.1.1, (hA x.1).mp x.2⟩
  invFun y := ⟨⟨y.1, hAW y.2⟩, (hA ⟨y.1, hAW y.2⟩).mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x ↦ (hA x.1).mp x.2
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk fun y ↦ hAW y.2).subtype_mk fun y ↦
      (hA ⟨y.1, hAW y.2⟩).mpr y.2

private lemma zSingularInclusion_comp_subtypePreimageHomeomorph (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {W A : Set X} {A' : Set ↥W}
    (hA : ∀ x : ↥W, x ∈ A' ↔ x.1 ∈ A) (hAW : A ⊆ W) (r : ℤ) :
    (zSingularInclusion k hAW r).comp
        (zSingularLinearEquivOfHomeomorph k (subtypePreimageHomeomorph hA hAW) r).toLinearMap =
      zSingularSubtype k A' r := by
  rw [zSingularInclusion_def, zSingularSubtype_def,
    zSingularLinearEquivOfHomeomorph_toLinearMap, ← zSingularLinearMap_comp]
  rfl

private lemma subtypePreimageHomeomorph_comp_inclusion (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {W A B : Set X} {A' B' : Set ↥W}
    (hA : ∀ x : ↥W, x ∈ A' ↔ x.1 ∈ A) (hB : ∀ x : ↥W, x ∈ B' ↔ x.1 ∈ B)
    (hAB' : A' ⊆ B') (hAB : A ⊆ B) (hAW : A ⊆ W) (hBW : B ⊆ W) (r : ℤ) :
    (zSingularLinearEquivOfHomeomorph k (subtypePreimageHomeomorph hB hBW) r).toLinearMap.comp
        (zSingularInclusion k hAB' r) =
      (zSingularInclusion k hAB r).comp
        (zSingularLinearEquivOfHomeomorph k (subtypePreimageHomeomorph hA hAW) r).toLinearMap := by
  rw [zSingularInclusion_def, zSingularInclusion_def,
    zSingularLinearEquivOfHomeomorph_toLinearMap, zSingularLinearEquivOfHomeomorph_toLinearMap,
    ← zSingularLinearMap_comp, ← zSingularLinearMap_comp]
  rfl

private lemma subtypePreimageHomeomorph_inclusion_apply (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {W A B : Set X} {A' B' : Set ↥W}
    (hA : ∀ x : ↥W, x ∈ A' ↔ x.1 ∈ A) (hB : ∀ x : ↥W, x ∈ B' ↔ x.1 ∈ B)
    (hAB' : A' ⊆ B') (hAB : A ⊆ B) (hAW : A ⊆ W) (hBW : B ⊆ W) (r : ℤ)
    (x : zSingularHomology k ↥A' r) :
    zSingularLinearEquivOfHomeomorph k (subtypePreimageHomeomorph hB hBW) r
        (zSingularInclusion k hAB' r x) =
      zSingularInclusion k hAB r
        (zSingularLinearEquivOfHomeomorph k (subtypePreimageHomeomorph hA hAW) r x) := by
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
    LinearMap.congr_fun (subtypePreimageHomeomorph_comp_inclusion k hA hB hAB' hAB hAW hBW r) x

private lemma preimage_union_eq_univ {X : Type u} {U V W : Set X} (hUVW : U ∪ V = W) :
    (Subtype.val : ↥W → X) ⁻¹' U ∪ (Subtype.val : ↥W → X) ⁻¹' V = Set.univ := by
  ext ⟨x, hx⟩
  simp [← hUVW] at hx
  simpa using hx

/-- The `ℤ`-graded Mayer–Vietoris connecting `k`-linear map
`H_r(W; k) →ₗ[k] H_{r - 1}(U ∩ V; k)` for two open subsets `U, V` of `X` with `U ∪ V = W`. -/
def zMayerVietorisSubspaceDelta (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    {U V W : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUVW : U ∪ V = W) (r : ℤ) :
    (zSingularHomology k ↥W r : Type u) →ₗ[k] (zSingularHomology k ↥(U ∩ V) (r - 1) : Type u) :=
  (zSingularLinearEquivOfHomeomorph k
      (subtypePreimageHomeomorph
        (A' := (Subtype.val : ↥W → X) ⁻¹' U ∩ (Subtype.val : ↥W → X) ⁻¹' V)
        (fun _ ↦ Iff.rfl)
        ((Set.inter_subset_left (s := U) (t := V)).trans
          (Set.subset_union_left.trans hUVW.subset)))
      (r - 1)).toLinearMap.comp
    (zMayerVietorisDelta k (hU.preimage continuous_subtype_val)
      (hV.preimage continuous_subtype_val) (preimage_union_eq_univ hUVW) r)

/-- **Subspace Mayer–Vietoris exactness at `H_r(U) ⊕ H_r(V)`**: for open subsets `U, V` of `X`
with `U ∪ V = W`, classes `u ∈ H_r(U; k)` and `v ∈ H_r(V; k)` agree in `H_r(W; k)` if and only if
they lift to a common class in `H_r(U ∩ V; k)`. -/
theorem zMayerVietorisSubspace_eq_iff_exists_inter (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {U V W : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUVW : U ∪ V = W) (r : ℤ)
    (u : zSingularHomology k ↥U r) (v : zSingularHomology k ↥V r) :
    zSingularInclusion k (Set.subset_union_left.trans hUVW.subset) r u =
        zSingularInclusion k (Set.subset_union_right.trans hUVW.subset) r v ↔
      ∃ w : zSingularHomology k ↥(U ∩ V) r,
        zSingularInclusion k Set.inter_subset_left r w = u ∧
          zSingularInclusion k Set.inter_subset_right r w = v := by
  let hUW : U ⊆ W := Set.subset_union_left.trans hUVW.subset
  let hVW : V ⊆ W := Set.subset_union_right.trans hUVW.subset
  let hIW : U ∩ V ⊆ W := (Set.inter_subset_left (s := U) (t := V)).trans hUW
  let U' : Set ↥W := (Subtype.val : ↥W → X) ⁻¹' U
  let V' : Set ↥W := (Subtype.val : ↥W → X) ⁻¹' V
  let eU := zSingularLinearEquivOfHomeomorph k
    (subtypePreimageHomeomorph (A' := U') (fun _ ↦ Iff.rfl) hUW) r
  let eV := zSingularLinearEquivOfHomeomorph k
    (subtypePreimageHomeomorph (A' := V') (fun _ ↦ Iff.rfl) hVW) r
  let eI := zSingularLinearEquivOfHomeomorph k
    (subtypePreimageHomeomorph (A' := U' ∩ V') (fun _ ↦ Iff.rfl) hIW) r
  have hu : zSingularInclusion k hUW r u = zSingularSubtype k U' r (eU.symm u) := by
    rw [← zSingularInclusion_comp_subtypePreimageHomeomorph k (fun _ ↦ Iff.rfl) hUW r,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eU.apply_symm_apply]
  have hv : zSingularInclusion k hVW r v = zSingularSubtype k V' r (eV.symm v) := by
    rw [← zSingularInclusion_comp_subtypePreimageHomeomorph k (fun _ ↦ Iff.rfl) hVW r,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eV.apply_symm_apply]
  rw [hu, hv, zMayerVietoris_eq_iff_exists_inter k (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) (preimage_union_eq_univ hUVW) r]
  refine ⟨?_, ?_⟩
  · rintro ⟨w', hwU', hwV'⟩
    exact ⟨eI w',
      (subtypePreimageHomeomorph_inclusion_apply k (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
        (Set.inter_subset_left (s := U') (t := V')) (Set.inter_subset_left (s := U) (t := V))
        hIW hUW r w').symm.trans ((congrArg eU hwU').trans (eU.apply_symm_apply u)),
      (subtypePreimageHomeomorph_inclusion_apply k (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
        (Set.inter_subset_right (s := U') (t := V')) (Set.inter_subset_right (s := U) (t := V))
        hIW hVW r w').symm.trans ((congrArg eV hwV').trans (eV.apply_symm_apply v))⟩
  · rintro ⟨w, rfl, rfl⟩
    refine ⟨eI.symm w, eU.injective ?_, eV.injective ?_⟩
    · rw [eU.apply_symm_apply]
      exact (subtypePreimageHomeomorph_inclusion_apply k (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
        (Set.inter_subset_left (s := U') (t := V')) (Set.inter_subset_left (s := U) (t := V))
        hIW hUW r (eI.symm w)).trans (congrArg _ (eI.apply_symm_apply w))
    · rw [eV.apply_symm_apply]
      exact (subtypePreimageHomeomorph_inclusion_apply k (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
        (Set.inter_subset_right (s := U') (t := V')) (Set.inter_subset_right (s := U) (t := V))
        hIW hVW r (eI.symm w)).trans (congrArg _ (eI.apply_symm_apply w))

/-- **Subspace Mayer–Vietoris exactness at `H_r(W)`**: for open subsets `U, V` of `X` with
`U ∪ V = W`, the kernel of `zMayerVietorisSubspaceDelta` equals the sum of the images of
`H_r(U; k)` and `H_r(V; k)` in `H_r(W; k)`. -/
theorem zMayerVietorisSubspace_ker_delta_eq_sup_range (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {U V W : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUVW : U ∪ V = W) (r : ℤ) :
    LinearMap.ker (zMayerVietorisSubspaceDelta k hU hV hUVW r) =
      LinearMap.range (zSingularInclusion k (Set.subset_union_left.trans hUVW.subset) r) ⊔
        LinearMap.range (zSingularInclusion k (Set.subset_union_right.trans hUVW.subset) r) := by
  let hUW : U ⊆ W := Set.subset_union_left.trans hUVW.subset
  let hVW : V ⊆ W := Set.subset_union_right.trans hUVW.subset
  let U' : Set ↥W := (Subtype.val : ↥W → X) ⁻¹' U
  let V' : Set ↥W := (Subtype.val : ↥W → X) ⁻¹' V
  let eI := zSingularLinearEquivOfHomeomorph k
    (subtypePreimageHomeomorph (A' := U' ∩ V') (fun _ ↦ Iff.rfl)
      ((Set.inter_subset_left (s := U) (t := V)).trans hUW)) (r - 1)
  have hker : LinearMap.ker (zMayerVietorisSubspaceDelta k hU hV hUVW r) =
      LinearMap.ker (zMayerVietorisDelta k (hU.preimage continuous_subtype_val)
        (hV.preimage continuous_subtype_val) (preimage_union_eq_univ hUVW) r) := by
    ext x
    simp only [zMayerVietorisSubspaceDelta, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    exact ⟨fun hx ↦ eI.injective (hx.trans (map_zero _).symm), fun hx ↦ by rw [hx, map_zero]⟩
  have hrU : LinearMap.range (zSingularSubtype k U' r) =
      LinearMap.range (zSingularInclusion k hUW r) := by
    rw [← zSingularInclusion_comp_subtypePreimageHomeomorph k (fun _ ↦ Iff.rfl) hUW r]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
  have hrV : LinearMap.range (zSingularSubtype k V' r) =
      LinearMap.range (zSingularInclusion k hVW r) := by
    rw [← zSingularInclusion_comp_subtypePreimageHomeomorph k (fun _ ↦ Iff.rfl) hVW r]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
  rw [hker, zMayerVietoris_ker_delta_eq_sup_range, hrU, hrV]

/-- **Subspace Mayer–Vietoris exactness at `H_{r - 1}(U ∩ V)`**: for open subsets `U, V` of `X`
with `U ∪ V = W`, the image of `zMayerVietorisSubspaceDelta` equals the intersection of the
kernels of the inclusion maps into `H_{r - 1}(U; k)` and `H_{r - 1}(V; k)`. -/
theorem zMayerVietorisSubspace_range_delta_eq_inf_ker (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {U V W : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUVW : U ∪ V = W) (r : ℤ) :
    LinearMap.range (zMayerVietorisSubspaceDelta k hU hV hUVW r) =
      LinearMap.ker (zSingularInclusion k (Set.inter_subset_left (s := U) (t := V)) (r - 1)) ⊓
        LinearMap.ker
          (zSingularInclusion k (Set.inter_subset_right (s := U) (t := V)) (r - 1)) := by
  let hUW : U ⊆ W := Set.subset_union_left.trans hUVW.subset
  let hVW : V ⊆ W := Set.subset_union_right.trans hUVW.subset
  let hIW : U ∩ V ⊆ W := (Set.inter_subset_left (s := U) (t := V)).trans hUW
  let U' : Set ↥W := (Subtype.val : ↥W → X) ⁻¹' U
  let V' : Set ↥W := (Subtype.val : ↥W → X) ⁻¹' V
  let eU := zSingularLinearEquivOfHomeomorph k
    (subtypePreimageHomeomorph (A' := U') (fun _ ↦ Iff.rfl) hUW) (r - 1)
  let eV := zSingularLinearEquivOfHomeomorph k
    (subtypePreimageHomeomorph (A' := V') (fun _ ↦ Iff.rfl) hVW) (r - 1)
  let eI := zSingularLinearEquivOfHomeomorph k
    (subtypePreimageHomeomorph (A' := U' ∩ V') (fun _ ↦ Iff.rfl) hIW) (r - 1)
  let δ := zMayerVietorisDelta k (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) (preimage_union_eq_univ hUVW) r
  change LinearMap.range (eI.toLinearMap.comp δ) = _
  rw [LinearMap.range_comp, zMayerVietoris_range_delta_eq_inf_ker]
  ext w
  simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap]
  refine ⟨?_, fun ⟨hwU, hwV⟩ ↦ ⟨eI.symm w, ⟨eU.injective ?_, eV.injective ?_⟩,
    eI.apply_symm_apply w⟩⟩
  · rintro ⟨w', ⟨hwU', hwV'⟩, rfl⟩
    exact ⟨(subtypePreimageHomeomorph_inclusion_apply k (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
        (Set.inter_subset_left (s := U') (t := V')) (Set.inter_subset_left (s := U) (t := V))
        hIW hUW (r - 1) w').symm.trans (by rw [hwU', map_zero]),
      (subtypePreimageHomeomorph_inclusion_apply k (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
        (Set.inter_subset_right (s := U') (t := V')) (Set.inter_subset_right (s := U) (t := V))
        hIW hVW (r - 1) w').symm.trans (by rw [hwV', map_zero])⟩
  · rw [map_zero]
    exact (subtypePreimageHomeomorph_inclusion_apply k (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (Set.inter_subset_left (s := U') (t := V')) (Set.inter_subset_left (s := U) (t := V))
      hIW hUW (r - 1) (eI.symm w)).trans ((congrArg _ (eI.apply_symm_apply w)).trans hwU)
  · rw [map_zero]
    exact (subtypePreimageHomeomorph_inclusion_apply k (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (Set.inter_subset_right (s := U') (t := V')) (Set.inter_subset_right (s := U) (t := V))
      hIW hVW (r - 1) (eI.symm w)).trans ((congrArg _ (eI.apply_symm_apply w)).trans hwV)

/-- **Additivity on disjoint open unions**: if `W = U ∪ V` is the union of two disjoint open
subsets `U, V` of `X`, the sum of the inclusion maps gives a `k`-linear equivalence
`(H_r(U; k) × H_r(V; k)) ≃ₗ[k] H_r(W; k)` in every integer degree `r : ℤ`. -/
def zSingularDisjointUnionLinearEquiv (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    {U V W : Set X} (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V) (hUVW : U ∪ V = W)
    (r : ℤ) :
    ((zSingularHomology k ↥U r : Type u) × (zSingularHomology k ↥V r : Type u)) ≃ₗ[k]
      (zSingularHomology k ↥W r : Type u) :=
  LinearEquiv.ofBijective
    ((zSingularInclusion k (Set.subset_union_left.trans hUVW.subset) r).coprod
      (zSingularInclusion k (Set.subset_union_right.trans hUVW.subset) r))
    (by
      have hEmpty : IsEmpty ↥(U ∩ V) :=
        Set.isEmpty_coe_sort.mpr (Set.disjoint_iff_inter_eq_empty.mp hdisj)
      have hsub_r := subsingleton_zSingularHomology_of_isEmpty k ↥(U ∩ V) r
      have hsub_rm1 := subsingleton_zSingularHomology_of_isEmpty k ↥(U ∩ V) (r - 1)
      refine ⟨?_, ?_⟩
      · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨u, v⟩ huv
        rw [LinearMap.mem_ker, LinearMap.coprod_apply, add_eq_zero_iff_eq_neg,
          ← map_neg] at huv
        obtain ⟨w, hwU, hwV⟩ :=
          (zMayerVietorisSubspace_eq_iff_exists_inter k hU hV hUVW r u (-v)).mp huv
        obtain rfl : w = 0 := Subsingleton.elim w 0
        rw [map_zero] at hwU hwV
        exact Prod.ext hwU.symm (neg_eq_zero.mp hwV.symm)
      · rw [← LinearMap.range_eq_top, LinearMap.range_coprod,
          ← zMayerVietorisSubspace_ker_delta_eq_sup_range k hU hV hUVW r,
          LinearMap.ker_eq_top]
        ext x
        exact Subsingleton.elim _ _)

@[simp]
theorem zSingularDisjointUnionLinearEquiv_toLinearMap (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {U V W : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V) (hUVW : U ∪ V = W) (r : ℤ) :
    (zSingularDisjointUnionLinearEquiv k hU hV hdisj hUVW r).toLinearMap =
      (zSingularInclusion k (Set.subset_union_left.trans hUVW.subset) r).coprod
        (zSingularInclusion k (Set.subset_union_right.trans hUVW.subset) r) := by
  exact LinearMap.ext fun p ↦ LinearEquiv.ofBijective_apply _ p

@[simp]
theorem zSingularDisjointUnionLinearEquiv_apply (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {U V W : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V) (hUVW : U ∪ V = W) (r : ℤ)
    (p : (zSingularHomology k ↥U r : Type u) × (zSingularHomology k ↥V r : Type u)) :
    zSingularDisjointUnionLinearEquiv k hU hV hdisj hUVW r p =
      zSingularInclusion k (Set.subset_union_left.trans hUVW.subset) r p.1 +
        zSingularInclusion k (Set.subset_union_right.trans hUVW.subset) r p.2 := by
  change (zSingularDisjointUnionLinearEquiv k hU hV hdisj hUVW r).toLinearMap p = _
  rw [zSingularDisjointUnionLinearEquiv_toLinearMap, LinearMap.coprod_apply]

@[simp]
theorem zSingularDisjointUnionLinearEquiv_symm_inclusion_left (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {U V W : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V) (hUVW : U ∪ V = W) (r : ℤ)
    (u : zSingularHomology k ↥U r) :
    (zSingularDisjointUnionLinearEquiv k hU hV hdisj hUVW r).symm
        (zSingularInclusion k (Set.subset_union_left.trans hUVW.subset) r u) = (u, 0) := by
  apply (zSingularDisjointUnionLinearEquiv k hU hV hdisj hUVW r).injective
  simp

@[simp]
theorem zSingularDisjointUnionLinearEquiv_symm_inclusion_right (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {U V W : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V) (hUVW : U ∪ V = W) (r : ℤ)
    (v : zSingularHomology k ↥V r) :
    (zSingularDisjointUnionLinearEquiv k hU hV hdisj hUVW r).symm
        (zSingularInclusion k (Set.subset_union_right.trans hUVW.subset) r v) = (0, v) := by
  apply (zSingularDisjointUnionLinearEquiv k hU hV hdisj hUVW r).injective
  simp

end MayerVietoris

end Papers.arxiv_1904_02626

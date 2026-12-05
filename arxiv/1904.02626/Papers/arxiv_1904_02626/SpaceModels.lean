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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1904_02626.BurgheleaHaller

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Sphere.Equator
import TauCeti.AlgebraicTopology.Sphere.Puncture

/-!
# Concrete Real-Valued Space Models for Barcode Realization

This module builds four families of concrete real-valued continuous spaces
$(Y, f : Y \to \mathbb{R})$ and establishes contractibility, homology inclusion bijectivity,
finiteness, and exact Betti dimensions for their sublevels, superlevels, and open level bands:

1. **Contractible-inclusion criteria**: `bijective_zSingularInclusion_of_contractibleSpace` and
   `bijective_zSingularInclusion_of_disjoint_contractible_branches` (plus finiteness and `finrank`).
2. **Closed interval model** (`IccSpace p q`, `iccHeight p q`): compact interval $[p, q] \subset
   \mathbb{R}$ modeling a closed bar.
3. **Unit sphere models** (`SphereSpace n`, `sphereHeight n`): Euclidean unit sphere $S^n \subset
   \mathbb{R}^{n + 1}$ with first-coordinate height (`SphereSpace 1` and `SphereSpace 2`), modeling
   open bars and higher-degree classes.
4. **Pitchfork merge and split graphs** (`PitchforkSpace`, `pitchforkHeight`, `splitHeight`): the
   Y-shaped planar graph with upward height (closed-open bar) and downward height (open-closed bar).

## Main declarations

* `bijective_zSingularInclusion_of_contractibleSpace`,
  `bijective_zSingularInclusion_of_disjoint_contractible_branches`,
  `moduleFinite_zSingularHomology_of_disjoint_contractible_branches`,
  `finrank_zSingularHomology_of_disjoint_contractible_branches`
* `IccSpace`, `iccHeight`,
  `bijective_sublevel_iccHeight`,
  `bijective_superlevel_iccHeight`
* `SphereSpace`, `sphereHeight`,
  `northPole`, `southPole`,
  `sphereEquatorBand`, `bijective_sublevel_sphereHeight`,
  `bijective_superlevel_sphereHeight`,
  `finrank_zSingularHomology_sphereSpace_one`,
  `finrank_zSingularHomology_sphereSpace_two`,
  `finrank_zSingularHomology_sphereEquatorBand_one`,
  `finrank_zSingularHomology_sphereEquatorBand_two`
* `pitchforkSet`, `PitchforkSpace`,
  `pitchforkHeight`, `splitHeight`,
  `bijective_sublevel_pitchforkHeight_low`,
  `bijective_sublevel_pitchforkHeight_high`,
  `bijective_superlevel_pitchforkHeight_low`,
  `bijective_superlevel_pitchforkHeight_high`,
  `bijective_sublevel_splitHeight_low`,
  `bijective_sublevel_splitHeight_high`,
  `bijective_superlevel_splitHeight_low`,
  `bijective_superlevel_splitHeight_high`

## Source correspondence

* `arXiv:1904.02626v2`, Sections 2.1–2.2: concrete topological realizations of closed, open,
  closed-open, and open-closed barcode types over genuine singular homology.
-/

public noncomputable section

open Metric Set Topology
open scoped RealInnerProductSpace

universe u

namespace Papers.arxiv_1904_02626

/-! ### 1. Contractible inclusions and two-branch decompositions -/

section ContractibleHelpers

private lemma const_homotopic_id_of_contractible {Y : Type u} [TopologicalSpace Y]
    [ContractibleSpace Y] (y₀ : Y) :
    ContinuousMap.Homotopic (ContinuousMap.const Y y₀) (ContinuousMap.id Y) := by
  obtain ⟨y₁, hy₁⟩ := id_nullhomotopic Y
  exact (hy₁.comp (ContinuousMap.Homotopic.refl (ContinuousMap.const Y y₀))).trans hy₁.symm

private def homotopyEquivOfContractible {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    [ContractibleSpace Y] [ContractibleSpace Z] (g : C(Y, Z)) :
    ContinuousMap.HomotopyEquiv Y Z := by
  classical
  have : Nonempty Y := by obtain ⟨y, _⟩ := id_nullhomotopic Y; exact ⟨y⟩
  let y₀ : Y := Classical.arbitrary Y
  exact
    { toFun := g
      invFun := ContinuousMap.const Z y₀
      left_inv := const_homotopic_id_of_contractible y₀
      right_inv := const_homotopic_id_of_contractible (g y₀) }

/-- Any subset inclusion `A ⊆ B` between contractible subspaces induces a bijection on `ℤ`-graded
singular homology in every integer degree `r : ℤ`. -/
theorem bijective_zSingularInclusion_of_contractibleSpace (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B) (r : ℤ)
    [ContractibleSpace ↥A] [ContractibleSpace ↥B] :
    Function.Bijective (zSingularInclusion k h r) := by
  let g : C(↥A, ↥B) := ⟨Set.inclusion h, continuous_inclusion h⟩
  have hEq : zSingularInclusion k h r =
      (zSingularLinearEquivOfHomotopyEquiv k (homotopyEquivOfContractible g) r).toLinearMap := by
    rw [zSingularInclusion_def, zSingularLinearEquivOfHomotopyEquiv_toLinearMap]
    rfl
  rw [hEq]
  exact (zSingularLinearEquivOfHomotopyEquiv k (homotopyEquivOfContractible g) r).bijective

private def subtypePreimageInterHomeomorph {X : Type*} [TopologicalSpace X]
    (B O : Set X) : ↥((Subtype.val : ↥B → X) ⁻¹' O) ≃ₜ ↥(B ∩ O) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x ↦ ⟨x.1.2, x.2⟩
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk fun y ↦ y.2.1).subtype_mk fun y ↦ y.2.2

private def branchDisjointEquiv (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    {B O₁ O₂ : Set X} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hdisj : Disjoint O₁ O₂)
    (hB : B ⊆ O₁ ∪ O₂) (r : ℤ) :
    ((zSingularHomology k ↥(B ∩ O₁) r : Type u) ×
        (zSingularHomology k ↥(B ∩ O₂) r : Type u)) ≃ₗ[k]
      (zSingularHomology k ↥B r : Type u) := by
  let U₁ : Set ↥B := (Subtype.val : ↥B → X) ⁻¹' O₁
  let U₂ : Set ↥B := (Subtype.val : ↥B → X) ⁻¹' O₂
  have hdisjU : Disjoint U₁ U₂ :=
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ Set.disjoint_left.mp hdisj h1 h2
  have huniv : U₁ ∪ U₂ = Set.univ := by ext ⟨x, hx⟩; simpa [U₁, U₂] using hB hx
  let e₁ := zSingularLinearEquivOfHomeomorph k (subtypePreimageInterHomeomorph B O₁) r
  let e₂ := zSingularLinearEquivOfHomeomorph k (subtypePreimageInterHomeomorph B O₂) r
  let eUniv := zSingularLinearEquivOfHomeomorph k (Homeomorph.Set.univ ↥B) r
  let eSum := zSingularDisjointUnionLinearEquiv k
    (hO₁.preimage continuous_subtype_val) (hO₂.preimage continuous_subtype_val) hdisjU huniv r
  exact (e₁.symm.prodCongr e₂.symm).trans (eSum.trans eUniv)

private lemma branchDisjointEquiv_apply (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    {B O₁ O₂ : Set X} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hdisj : Disjoint O₁ O₂)
    (hB : B ⊆ O₁ ∪ O₂) (r : ℤ)
    (p : (zSingularHomology k ↥(B ∩ O₁) r : Type u) ×
      (zSingularHomology k ↥(B ∩ O₂) r : Type u)) :
    branchDisjointEquiv k hO₁ hO₂ hdisj hB r p =
      zSingularInclusion k Set.inter_subset_left r p.1 +
        zSingularInclusion k Set.inter_subset_left r p.2 := by
  let U₁ : Set ↥B := (Subtype.val : ↥B → X) ⁻¹' O₁
  let U₂ : Set ↥B := (Subtype.val : ↥B → X) ⁻¹' O₂
  have hdisjU : Disjoint U₁ U₂ :=
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ Set.disjoint_left.mp hdisj h1 h2
  have huniv : U₁ ∪ U₂ = Set.univ := by ext ⟨x, hx⟩; simpa [U₁, U₂] using hB hx
  let e₁ := zSingularLinearEquivOfHomeomorph k (subtypePreimageInterHomeomorph B O₁) r
  let e₂ := zSingularLinearEquivOfHomeomorph k (subtypePreimageInterHomeomorph B O₂) r
  let eUniv := zSingularLinearEquivOfHomeomorph k (Homeomorph.Set.univ ↥B) r
  have h1 : eUniv (zSingularInclusion k (Set.subset_union_left.trans huniv.subset) r
      (e₁.symm p.1)) = zSingularInclusion k Set.inter_subset_left r p.1 := by
    simp only [eUniv, e₁, zSingularLinearEquivOfHomeomorph_symm,
      zSingularLinearEquivOfHomeomorph_apply, zSingularInclusion_def,
      ← zSingularLinearMap_comp_apply]
    rfl
  have h2 : eUniv (zSingularInclusion k (Set.subset_union_right.trans huniv.subset) r
      (e₂.symm p.2)) = zSingularInclusion k Set.inter_subset_left r p.2 := by
    simp only [eUniv, e₂, zSingularLinearEquivOfHomeomorph_symm,
      zSingularLinearEquivOfHomeomorph_apply, zSingularInclusion_def,
      ← zSingularLinearMap_comp_apply]
    rfl
  change eUniv (zSingularDisjointUnionLinearEquiv k
    (hO₁.preimage continuous_subtype_val) (hO₂.preimage continuous_subtype_val) hdisjU huniv r
    (e₁.symm p.1, e₂.symm p.2)) = _
  rw [zSingularDisjointUnionLinearEquiv_apply, map_add, h1, h2]

/-- If `A ⊆ B` and `B` is covered by two disjoint open sets `O₁, O₂` such that both `A ∩ Oᵢ` and
`B ∩ Oᵢ` are contractible (`i = 1, 2`), then the inclusion `A ⊆ B` induces a bijection on
`ℤ`-graded singular homology in every integer degree `r : ℤ`. -/
theorem bijective_zSingularInclusion_of_disjoint_contractible_branches (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {A B O₁ O₂ : Set X} (h : A ⊆ B)
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hdisj : Disjoint O₁ O₂) (hB : B ⊆ O₁ ∪ O₂) (r : ℤ)
    [ContractibleSpace ↥(A ∩ O₁)] [ContractibleSpace ↥(B ∩ O₁)]
    [ContractibleSpace ↥(A ∩ O₂)] [ContractibleSpace ↥(B ∩ O₂)] :
    Function.Bijective (zSingularInclusion k h r) := by
  let eA := branchDisjointEquiv k hO₁ hO₂ hdisj (h.trans hB) r
  let eB := branchDisjointEquiv k hO₁ hO₂ hdisj hB r
  let f₁ := zSingularInclusion k (Set.inter_subset_inter_left O₁ h) r
  let f₂ := zSingularInclusion k (Set.inter_subset_inter_left O₂ h) r
  have hf₁ : Function.Bijective f₁ := bijective_zSingularInclusion_of_contractibleSpace k _ r
  have hf₂ : Function.Bijective f₂ := bijective_zSingularInclusion_of_contractibleSpace k _ r
  have hcomm : ⇑(zSingularInclusion k h r) ∘ ⇑eA = ⇑eB ∘ ⇑(f₁.prodMap f₂) := by
    funext p
    change zSingularInclusion k h r (eA p) = eB (f₁ p.1, f₂ p.2)
    rw [branchDisjointEquiv_apply, branchDisjointEquiv_apply, map_add]
    simp only [f₁, f₂, zSingularInclusion_trans_apply]
  have hcomp : Function.Bijective (⇑(zSingularInclusion k h r) ∘ ⇑eA) := by
    rw [hcomm]
    exact eB.bijective.comp (hf₁.prodMap hf₂)
  exact (Function.Bijective.of_comp_iff _ eA.bijective).mp hcomp

/-- If `B` is covered by two disjoint open sets `O₁, O₂` with contractible branches `B ∩ O₁` and
`B ∩ O₂`, then `zSingularHomology k ↥B r` is finitely generated over `k` in every degree `r : ℤ`. -/
theorem moduleFinite_zSingularHomology_of_disjoint_contractible_branches (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {B O₁ O₂ : Set X}
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hdisj : Disjoint O₁ O₂) (hB : B ⊆ O₁ ∪ O₂) (r : ℤ)
    [ContractibleSpace ↥(B ∩ O₁)] [ContractibleSpace ↥(B ∩ O₂)] :
    Module.Finite k (zSingularHomology k ↥B r) := by
  have := moduleFinite_zSingularHomology_of_contractibleSpace k ↥(B ∩ O₁) r
  have := moduleFinite_zSingularHomology_of_contractibleSpace k ↥(B ∩ O₂) r
  exact Module.Finite.equiv (branchDisjointEquiv k hO₁ hO₂ hdisj hB r)

/-- Over a division ring `k`, if `B` is covered by two disjoint open sets `O₁, O₂` with
contractible branches `B ∩ O₁` and `B ∩ O₂`, then `dim_k H_r(B; k)` equals `2` in degree `0` and
`0` in all nonzero integer degrees. -/
theorem finrank_zSingularHomology_of_disjoint_contractible_branches (k : Type u) [DivisionRing k]
    {X : Type u} [TopologicalSpace X] {B O₁ O₂ : Set X}
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hdisj : Disjoint O₁ O₂) (hB : B ⊆ O₁ ∪ O₂) (r : ℤ)
    [ContractibleSpace ↥(B ∩ O₁)] [ContractibleSpace ↥(B ∩ O₂)] :
    Module.finrank k (zSingularHomology k ↥B r) = if r = 0 then 2 else 0 := by
  have := moduleFinite_zSingularHomology_of_contractibleSpace k ↥(B ∩ O₁) r
  have := moduleFinite_zSingularHomology_of_contractibleSpace k ↥(B ∩ O₂) r
  rw [← (branchDisjointEquiv k hO₁ hO₂ hdisj hB r).finrank_eq, Module.finrank_prod,
    finrank_zSingularHomology_of_contractibleSpace,
    finrank_zSingularHomology_of_contractibleSpace]
  split_ifs <;> rfl

end ContractibleHelpers

/-! ### 2. Model 1: Closed interval `IccSpace p q` -/

section IntervalModel

/-- The compact interval `[p, q] ⊆ ℝ` as a topological space. -/
abbrev IccSpace (p q : ℝ) : Type := ↥(Set.Icc p q)

/-- The canonical coordinate height function on `IccSpace p q`. -/
@[expose]
def iccHeight (p q : ℝ) (x : IccSpace p q) : ℝ :=
  x.1

/-- Unfolding identity for `iccHeight`. -/
theorem iccHeight_def (p q : ℝ) (x : IccSpace p q) : iccHeight p q x = x.1 := by rfl

/-- `iccHeight p q` is continuous. -/
theorem continuous_iccHeight (p q : ℝ) : Continuous (iccHeight p q) := continuous_subtype_val

/-- Every point of `IccSpace p q` has height in `[p, q]`. -/
theorem iccHeight_bounds (p q : ℝ) (x : IccSpace p q) :
    p ≤ iccHeight p q x ∧ iccHeight p q x ≤ q := x.2

private lemma contractibleSpace_iccPreimage {p q : ℝ} {T : Set ℝ}
    (hconv : Convex ℝ (Set.Icc p q ∩ T)) (hne : (Set.Icc p q ∩ T).Nonempty) :
    ContractibleSpace ↥(iccHeight p q ⁻¹' T) :=
  let _ := hconv.contractibleSpace hne
  (subtypePreimageInterHomeomorph (Set.Icc p q) T).contractibleSpace

/-- For `p < q`, the closed interval `IccSpace p q` is contractible. -/
theorem contractibleSpace_iccSpace {p q : ℝ} (hpq : p < q) : ContractibleSpace (IccSpace p q) :=
  (convex_Icc p q).contractibleSpace ⟨p, Set.left_mem_Icc.mpr hpq.le⟩

/-- For `a ∈ [p, q)`, the closed sublevel set of `iccHeight p q` at `a` is contractible. -/
theorem contractibleSpace_sublevel_iccHeight {p q a : ℝ} (ha : a ∈ Set.Ico p q) :
    ContractibleSpace ↥(sublevelSet (iccHeight p q) a) := by
  rw [sublevelSet_def]
  exact contractibleSpace_iccPreimage ((convex_Icc p q).inter (convex_Iic a))
    ⟨p, ⟨Set.left_mem_Icc.mpr (ha.1.trans ha.2.le), ha.1⟩⟩

/-- For `p < q`, the open sublevel `iccHeight p q ⁻¹' Iio q` is contractible. -/
theorem contractibleSpace_iio_iccHeight {p q : ℝ} (hpq : p < q) :
    ContractibleSpace ↥(iccHeight p q ⁻¹' Set.Iio q) :=
  contractibleSpace_iccPreimage ((convex_Icc p q).inter (convex_Iio q))
    ⟨p, ⟨Set.left_mem_Icc.mpr hpq.le, hpq⟩⟩

/-- For `a ∈ (p, q]`, the closed superlevel set of `iccHeight p q` at `a` is contractible. -/
theorem contractibleSpace_superlevel_iccHeight {p q a : ℝ} (ha : a ∈ Set.Ioc p q) :
    ContractibleSpace ↥(superlevelSet (iccHeight p q) a) := by
  rw [superlevelSet_def]
  exact contractibleSpace_iccPreimage ((convex_Icc p q).inter (convex_Ici a))
    ⟨q, ⟨Set.right_mem_Icc.mpr (ha.1.le.trans ha.2), ha.2⟩⟩

/-- For `p < q`, the open superlevel `iccHeight p q ⁻¹' Ioi p` is contractible. -/
theorem contractibleSpace_ioi_iccHeight {p q : ℝ} (hpq : p < q) :
    ContractibleSpace ↥(iccHeight p q ⁻¹' Set.Ioi p) :=
  contractibleSpace_iccPreimage ((convex_Icc p q).inter (convex_Ioi p))
    ⟨q, ⟨Set.right_mem_Icc.mpr hpq.le, hpq⟩⟩

/-- For `p < q`, the open band `iccHeight p q ⁻¹' Ioo p q` is contractible. -/
theorem contractibleSpace_ioo_iccHeight {p q : ℝ} (hpq : p < q) :
    ContractibleSpace ↥(iccHeight p q ⁻¹' Set.Ioo p q) :=
  contractibleSpace_iccPreimage ((convex_Icc p q).inter (convex_Ioo p q))
    ⟨(p + q) / 2, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- For `a ∈ [p, q)`, the inclusion of `sublevelSet (iccHeight p q) a` into
`iccHeight p q ⁻¹' Set.Iio q` induces a bijection on `ℤ`-graded singular homology. -/
theorem bijective_sublevel_iccHeight (k : Type) [DivisionRing k] {p q a : ℝ}
    (ha : a ∈ Set.Ico p q) (r : ℤ) :
    Function.Bijective
      (zSingularInclusion k
        (Set.preimage_mono (Set.Iic_subset_Iio.mpr ha.2) :
          sublevelSet (iccHeight p q) a ⊆ iccHeight p q ⁻¹' Set.Iio q) r) :=
  let _ := contractibleSpace_sublevel_iccHeight ha
  let _ := contractibleSpace_iio_iccHeight (lt_of_le_of_lt ha.1 ha.2)
  bijective_zSingularInclusion_of_contractibleSpace k
    (A := sublevelSet (iccHeight p q) a) (B := iccHeight p q ⁻¹' Set.Iio q) _ r

/-- For `a ∈ (p, q]`, the inclusion of `superlevelSet (iccHeight p q) a` into
`iccHeight p q ⁻¹' Set.Ioi p` induces a bijection on `ℤ`-graded singular homology. -/
theorem bijective_superlevel_iccHeight (k : Type) [DivisionRing k] {p q a : ℝ}
    (ha : a ∈ Set.Ioc p q) (r : ℤ) :
    Function.Bijective
      (zSingularInclusion k
        (Set.preimage_mono (Set.Ici_subset_Ioi.mpr ha.1) :
          superlevelSet (iccHeight p q) a ⊆ iccHeight p q ⁻¹' Set.Ioi p) r) :=
  let _ := contractibleSpace_superlevel_iccHeight ha
  let _ := contractibleSpace_ioi_iccHeight (lt_of_lt_of_le ha.1 ha.2)
  bijective_zSingularInclusion_of_contractibleSpace k
    (A := superlevelSet (iccHeight p q) a) (B := iccHeight p q ⁻¹' Set.Ioi p) _ r

/-- The open sublevel `iccHeight p q ⁻¹' Iio q` has finite-dimensional singular homology. -/
theorem moduleFinite_iio_iccHeight (k : Type) [DivisionRing k] {p q : ℝ} (hpq : p < q) (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(iccHeight p q ⁻¹' Set.Iio q) r) :=
  let _ := contractibleSpace_iio_iccHeight hpq
  moduleFinite_zSingularHomology_of_contractibleSpace k _ r

/-- The open superlevel `iccHeight p q ⁻¹' Ioi p` has finite-dimensional singular homology. -/
theorem moduleFinite_ioi_iccHeight (k : Type) [DivisionRing k] {p q : ℝ} (hpq : p < q) (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(iccHeight p q ⁻¹' Set.Ioi p) r) :=
  let _ := contractibleSpace_ioi_iccHeight hpq
  moduleFinite_zSingularHomology_of_contractibleSpace k _ r

/-- The open band `iccHeight p q ⁻¹' Ioo p q` has finite-dimensional singular homology. -/
theorem moduleFinite_ioo_iccHeight (k : Type) [DivisionRing k] {p q : ℝ} (hpq : p < q) (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(iccHeight p q ⁻¹' Set.Ioo p q) r) :=
  let _ := contractibleSpace_ioo_iccHeight hpq
  moduleFinite_zSingularHomology_of_contractibleSpace k _ r

end IntervalModel

/-! ### 3. Model 2: Unit spheres `SphereSpace n` -/

section SphereModel

/-- The unit `n`-sphere in `EuclideanSpace ℝ (Fin (n + 1))`. -/
abbrev SphereSpace (n : ℕ) : Type :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- The first-coordinate height function on `SphereSpace n`. -/
@[expose]
def sphereHeight (n : ℕ) (x : SphereSpace n) : ℝ :=
  (x : EuclideanSpace ℝ (Fin (n + 1))) 0

/-- Unfolding identity for `sphereHeight`. -/
theorem sphereHeight_def (n : ℕ) (x : SphereSpace n) :
    sphereHeight n x = (x : EuclideanSpace ℝ (Fin (n + 1))) 0 := by rfl

/-- `sphereHeight n` is continuous. -/
theorem continuous_sphereHeight (n : ℕ) : Continuous (sphereHeight n) :=
  (EuclideanSpace.proj (0 : Fin (n + 1))).continuous.comp continuous_subtype_val

/-- Every point of `SphereSpace n` has height in `[-1, 1]`. -/
theorem sphereHeight_bounds (n : ℕ) (x : SphereSpace n) :
    -1 ≤ sphereHeight n x ∧ sphereHeight n x ≤ 1 := by
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have habs : |sphereHeight n x| ≤ 1 := by
    simpa [sphereHeight_def, Real.norm_eq_abs, hnorm] using PiLp.norm_apply_le x.1 (0 : Fin (n + 1))
  exact abs_le.mp habs

/-- The north pole `e₀ = (1, 0, ..., 0)` of `SphereSpace n`. -/
def northPole (n : ℕ) : SphereSpace n :=
  ⟨EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]⟩

/-- The south pole `-e₀ = (-1, 0, ..., 0)` of `SphereSpace n`. -/
def southPole (n : ℕ) : SphereSpace n :=
  ⟨-(northPole n : EuclideanSpace ℝ (Fin (n + 1))), by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp (northPole n).2⟩

private lemma inner_northPole (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪(northPole n : EuclideanSpace ℝ (Fin (n + 1))), x⟫ = x 0 := by
  change ⟪EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), x⟫ = x 0
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]

@[simp]
theorem sphereHeight_northPole (n : ℕ) : sphereHeight n (northPole n) = 1 := by
  simp [sphereHeight_def, northPole]

@[simp]
theorem sphereHeight_southPole (n : ℕ) : sphereHeight n (southPole n) = -1 := by
  simp [sphereHeight_def, southPole, northPole]

private lemma southPole_eq_neg_northPole (n : ℕ) : southPole n = -northPole n := by ext i; rfl

/-- A point of `SphereSpace n` has height `1` if and only if it is the north pole. -/
theorem sphereHeight_eq_one_iff (n : ℕ) (x : SphereSpace n) :
    sphereHeight n x = 1 ↔ x = northPole n := by
  have hnx : ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hnp : ‖(northPole n : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (northPole n).2
  rw [sphereHeight_def, ← inner_northPole n x.1, inner_eq_one_iff_of_norm_eq_one hnp hnx,
    eq_comm, Subtype.ext_iff]

/-- A point of `SphereSpace n` has height `-1` if and only if it is the south pole. -/
theorem sphereHeight_eq_neg_one_iff (n : ℕ) (x : SphereSpace n) :
    sphereHeight n x = -1 ↔ x = southPole n := by
  have h := sphereHeight_eq_one_iff n (-x)
  have hneg : sphereHeight n (-x) = -sphereHeight n x := by simp [sphereHeight_def]
  rw [hneg, neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, ← southPole_eq_neg_northPole] at h
  exact h

/-- The open equatorial band `{x ∈ SphereSpace n | -1 < sphereHeight n x < 1}`. -/
@[expose]
def sphereEquatorBand (n : ℕ) : Set (SphereSpace n) :=
  sphereHeight n ⁻¹' Set.Ioo (-1) 1

/-- Unfolding identity for `sphereEquatorBand`. -/
theorem sphereEquatorBand_def (n : ℕ) :
    sphereEquatorBand n = sphereHeight n ⁻¹' Set.Ioo (-1) 1 := by rfl

private lemma sphereHeight_iio_one_eq_compl (n : ℕ) :
    sphereHeight n ⁻¹' Set.Iio 1 = ({northPole n}ᶜ : Set (SphereSpace n)) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun hlt heq ↦ by rw [heq, sphereHeight_northPole] at hlt; exact lt_irrefl _ hlt,
    fun hne ↦ lt_of_le_of_ne (sphereHeight_bounds n x).2 fun h ↦
      hne ((sphereHeight_eq_one_iff n x).mp h)⟩

private lemma sphereHeight_ioi_neg_one_eq_compl (n : ℕ) :
    sphereHeight n ⁻¹' Set.Ioi (-1) = ({southPole n}ᶜ : Set (SphereSpace n)) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun hlt heq ↦ by rw [heq, sphereHeight_southPole] at hlt; exact lt_irrefl _ hlt,
    fun hne ↦ lt_of_le_of_ne (sphereHeight_bounds n x).1 fun h ↦
      hne ((sphereHeight_eq_neg_one_iff n x).mp h.symm)⟩

private lemma sphereEquatorBand_eq_compl_inter (n : ℕ) :
    sphereEquatorBand n = ({northPole n}ᶜ ∩ {-northPole n}ᶜ : Set (SphereSpace n)) := by
  ext x
  change (-1 < sphereHeight n x ∧ sphereHeight n x < 1) ↔
    x ∈ ({northPole n}ᶜ : Set (SphereSpace n)) ∧ x ∈ ({-northPole n}ᶜ : Set (SphereSpace n))
  rw [← southPole_eq_neg_northPole, ← sphereHeight_iio_one_eq_compl n,
    ← sphereHeight_ioi_neg_one_eq_compl n]
  exact and_comm

/-- The sphere minus its north pole `sphereHeight (d + 1) ⁻¹' Iio 1` is contractible. -/
theorem contractibleSpace_iio_sphereHeight (d : ℕ) :
    ContractibleSpace ↥(sphereHeight (d + 1) ⁻¹' Set.Iio 1) :=
  let _ := TauCeti.contractibleSpace_sphere_compl_singleton (northPole (d + 1))
  (Homeomorph.setCongr (sphereHeight_iio_one_eq_compl (d + 1))).contractibleSpace

/-- The sphere minus its south pole `sphereHeight (d + 1) ⁻¹' Ioi (-1)` is contractible. -/
theorem contractibleSpace_ioi_sphereHeight (d : ℕ) :
    ContractibleSpace ↥(sphereHeight (d + 1) ⁻¹' Set.Ioi (-1)) :=
  let _ := TauCeti.contractibleSpace_sphere_compl_singleton (southPole (d + 1))
  (Homeomorph.setCongr (sphereHeight_ioi_neg_one_eq_compl (d + 1))).contractibleSpace

private lemma stereoInvFun_height (n : ℕ)
    (w : (ℝ ∙ (northPole n : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) :
    sphereHeight n (stereoInvFun (mem_sphere_zero_iff_norm.mp (northPole n).2) w) =
      (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) := by
  have hw0 : (w : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 := by
    rw [← inner_northPole n w.1]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  rw [sphereHeight_def, stereoInvFun_apply]
  simp [hw0, northPole, div_eq_inv_mul]

/-- For `a ∈ [-1, 1)`, the closed sublevel set `sublevelSet (sphereHeight (d + 1)) a` is
contractible, being homeomorphic via stereographic projection from the north pole to a nonempty
closed Euclidean ball. -/
theorem contractibleSpace_sublevel_sphereHeight (d : ℕ) {a : ℝ} (ha : a ∈ Set.Ico (-1) 1) :
    ContractibleSpace ↥(sublevelSet (sphereHeight (d + 1)) a) := by
  let v : EuclideanSpace ℝ (Fin (d + 2)) := northPole (d + 1)
  have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (northPole (d + 1)).2
  let r : ℝ := Real.sqrt (4 * (1 + a) / (1 - a))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have h1ma : 0 < 1 - a := sub_pos.mpr ha.2
  have h1pa : 0 ≤ 1 + a := by linarith [ha.1]
  have hr_sq : r ^ 2 = 4 * (1 + a) / (1 - a) := Real.sq_sqrt (by positivity)
  have hmem_iff (w : (ℝ ∙ v)ᗮ) :
      stereoInvFun hv w ∈ sublevelSet (sphereHeight (d + 1)) a ↔
        w ∈ Metric.closedBall (0 : (ℝ ∙ v)ᗮ) r := by
    rw [mem_sublevelSet_iff, stereoInvFun_height (d + 1) w, Metric.mem_closedBall, dist_zero_right,
      div_le_iff₀ (by positivity : 0 < ‖w‖ ^ 2 + 4)]
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · have hsq : ‖w‖ ^ 2 ≤ r ^ 2 := by rw [hr_sq, le_div_iff₀ h1ma]; nlinarith
      nlinarith [norm_nonneg w]
    · have hsq : ‖w‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg w]
      rw [hr_sq, le_div_iff₀ h1ma] at hsq
      nlinarith
  have hne_v (x : ↥(sublevelSet (sphereHeight (d + 1)) a)) :
      (x.1 : EuclideanSpace ℝ (Fin (d + 2))) ≠ v := fun heq ↦ by
    have hx1 : sphereHeight (d + 1) x.1 = 1 :=
      (sphereHeight_eq_one_iff (d + 1) x.1).mpr (Subtype.ext heq)
    linarith [mem_sublevelSet_iff.mp x.2, ha.2]
  have hsub : sublevelSet (sphereHeight (d + 1)) a ⊆ (stereographic hv).source := fun x hx ↦ by
    rw [stereographic_source]
    change x ∈ ({northPole (d + 1)}ᶜ : Set (SphereSpace (d + 1)))
    rw [← sphereHeight_iio_one_eq_compl]
    exact lt_of_le_of_lt (mem_sublevelSet_iff.mp hx) ha.2
  have hmap (x : ↥(sublevelSet (sphereHeight (d + 1)) a)) :
      stereographic hv x.1 ∈ Metric.closedBall (0 : (ℝ ∙ v)ᗮ) r := by
    rw [← hmem_iff]
    have hinv : stereoInvFun hv (stereographic hv x.1) = x.1 := stereo_left_inv hv (hne_v x)
    rw [hinv]
    exact x.2
  let e : ↥(sublevelSet (sphereHeight (d + 1)) a) ≃ₜ ↥(Metric.closedBall (0 : (ℝ ∙ v)ᗮ) r) :=
    { toFun x := ⟨stereographic hv x.1, hmap x⟩
      invFun w := ⟨stereoInvFun hv w.1, (hmem_iff w.1).mpr w.2⟩
      left_inv x := Subtype.ext (stereo_left_inv hv (hne_v x))
      right_inv w := Subtype.ext (stereo_right_inv hv w.1)
      continuous_toFun :=
        ((stereographic hv).continuousOn.comp_continuous continuous_subtype_val
          (fun x ↦ hsub x.2)).subtype_mk hmap
      continuous_invFun :=
        ((continuous_stereoInvFun hv).comp continuous_subtype_val).subtype_mk
          (fun w ↦ (hmem_iff w.1).mpr w.2) }
  have := (convex_closedBall (0 : (ℝ ∙ v)ᗮ) r).contractibleSpace
    ⟨0, Metric.mem_closedBall_self hr_nonneg⟩
  exact e.contractibleSpace

/-- For `a ∈ (-1, 1]`, the closed superlevel set `superlevelSet (sphereHeight (d + 1)) a` is
contractible, by antipodal homeomorphism with `sublevelSet (sphereHeight (d + 1)) (-a)`. -/
theorem contractibleSpace_superlevel_sphereHeight (d : ℕ) {a : ℝ} (ha : a ∈ Set.Ioc (-1) 1) :
    ContractibleSpace ↥(superlevelSet (sphereHeight (d + 1)) a) := by
  have hneg (x : SphereSpace (d + 1)) : sphereHeight (d + 1) (-x) = -sphereHeight (d + 1) x := by
    simp [sphereHeight_def]
  have hto (x : ↥(superlevelSet (sphereHeight (d + 1)) a)) :
      -x.1 ∈ sublevelSet (sphereHeight (d + 1)) (-a) := by
    rw [mem_sublevelSet_iff, hneg]; linarith [mem_superlevelSet_iff.mp x.2]
  have hinv (y : ↥(sublevelSet (sphereHeight (d + 1)) (-a))) :
      -y.1 ∈ superlevelSet (sphereHeight (d + 1)) a := by
    rw [mem_superlevelSet_iff, hneg]; linarith [mem_sublevelSet_iff.mp y.2]
  let e : ↥(superlevelSet (sphereHeight (d + 1)) a) ≃ₜ
      ↥(sublevelSet (sphereHeight (d + 1)) (-a)) :=
    { toFun x := ⟨-x.1, hto x⟩
      invFun y := ⟨-y.1, hinv y⟩
      left_inv x := Subtype.ext (neg_neg x.1)
      right_inv y := Subtype.ext (neg_neg y.1)
      continuous_toFun := (continuous_neg.comp continuous_subtype_val).subtype_mk hto
      continuous_invFun := (continuous_neg.comp continuous_subtype_val).subtype_mk hinv }
  have := contractibleSpace_sublevel_sphereHeight d (a := -a)
    ⟨by linarith [ha.2], by linarith [ha.1]⟩
  exact e.contractibleSpace

/-- For `a ∈ [-1, 1)`, the inclusion of `sublevelSet (sphereHeight (d + 1)) a` into
`sphereHeight (d + 1) ⁻¹' Set.Iio 1` induces a bijection on `ℤ`-graded singular homology. -/
theorem bijective_sublevel_sphereHeight (k : Type) [Ring k] (d : ℕ) {a : ℝ}
    (ha : a ∈ Set.Ico (-1) 1) (r : ℤ) :
    Function.Bijective
      (zSingularInclusion k
        (Set.preimage_mono (Set.Iic_subset_Iio.mpr ha.2) :
          sublevelSet (sphereHeight (d + 1)) a ⊆ sphereHeight (d + 1) ⁻¹' Set.Iio 1) r) :=
  let _ := contractibleSpace_sublevel_sphereHeight d ha
  let _ := contractibleSpace_iio_sphereHeight d
  bijective_zSingularInclusion_of_contractibleSpace k
    (A := sublevelSet (sphereHeight (d + 1)) a) (B := sphereHeight (d + 1) ⁻¹' Set.Iio 1) _ r

/-- For `a ∈ (-1, 1]`, the inclusion of `superlevelSet (sphereHeight (d + 1)) a` into
`sphereHeight (d + 1) ⁻¹' Set.Ioi (-1)` induces a bijection on `ℤ`-graded singular homology. -/
theorem bijective_superlevel_sphereHeight (k : Type) [Ring k] (d : ℕ) {a : ℝ}
    (ha : a ∈ Set.Ioc (-1) 1) (r : ℤ) :
    Function.Bijective
      (zSingularInclusion k
        (Set.preimage_mono (Set.Ici_subset_Ioi.mpr ha.1) :
          superlevelSet (sphereHeight (d + 1)) a ⊆ sphereHeight (d + 1) ⁻¹' Set.Ioi (-1)) r) :=
  let _ := contractibleSpace_superlevel_sphereHeight d ha
  let _ := contractibleSpace_ioi_sphereHeight d
  bijective_zSingularInclusion_of_contractibleSpace k
    (A := superlevelSet (sphereHeight (d + 1)) a) (B := sphereHeight (d + 1) ⁻¹' Set.Ioi (-1)) _ r

private theorem moduleFinite_zSingularHomology_unitSphere (k : Type) [Ring k]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (hE : Module.finrank ℝ E = d + 1) (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(Metric.sphere (0 : E) 1) r) := by
  cases r with
  | negSucc n => exact moduleFinite_zSingularHomology_of_lt_zero k _ (Int.negSucc_lt_zero n)
  | ofNat q =>
    let eHomeo : ↥(Metric.sphere (0 : E) 1) ≃ₜ TopCat.sphere.{0} d :=
      (TauCeti.sphereHomeomorphOfFinrankEq
        (hE.trans (TauCeti.finrank_euclideanSpace_ulift_fin.{0} (d + 1)).symm)).trans
        (TauCeti.diskBoundaryHomeomorph.{0} (d + 1)).symm
    have : Module.Finite k (zSingularHomology k (TopCat.sphere.{0} d) (Int.ofNat q)) :=
      let _ : Module.Finite k (ModuleCat.of k k) := inferInstanceAs (Module.Finite k k)
      ModuleCat.finite_singularHomology_sphere (ModuleCat.of k k) d q
    exact Module.Finite.equiv (zSingularLinearEquivOfHomeomorph k eHomeo (Int.ofNat q)).symm

private theorem finrank_zSingularHomology_unitSphere (k : Type) [Field k]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (hE : Module.finrank ℝ E = d + 1) (r : ℤ) :
    Module.finrank k (zSingularHomology k ↥(Metric.sphere (0 : E) 1) r) =
      (if r = (d : ℤ) then 1 else 0) + (if r = 0 then 1 else 0) := by
  cases r with
  | negSucc n =>
    rw [finrank_zSingularHomology_of_lt_zero k _ (Int.negSucc_lt_zero n),
      ite_eq_right (by lia), ite_eq_right (by lia)]
  | ofNat q =>
    have : Module.Free k (ModuleCat.of k k) := inferInstanceAs (Module.Free k k)
    have : Module.Finite k (ModuleCat.of k k) := inferInstanceAs (Module.Finite k k)
    have h := ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
      (ModuleCat.of k k) hE q
    rw [ModuleCat.finrank_of_self k] at h
    change Module.finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of ↥(Metric.sphere (0 : E) 1))) = _
    rw [h]
    have hcast : (Int.ofNat q = (d : ℤ)) ↔ q = d := Int.ofNat_inj
    have hcast0 : (Int.ofNat q = (0 : ℤ)) ↔ q = 0 := Int.ofNat_eq_zero
    simp only [hcast, hcast0]

/-- For every `n : ℕ` and `r : ℤ`, `zSingularHomology k (SphereSpace n) r` is finite-dimensional. -/
theorem moduleFinite_zSingularHomology_sphereSpace (k : Type) [Ring k] (n : ℕ) (r : ℤ) :
    Module.Finite k (zSingularHomology k (SphereSpace n) r) :=
  moduleFinite_zSingularHomology_unitSphere k (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)) r

/-- Over a field `k`, the unit circle `SphereSpace 1` has `dim_k H_r(S¹; k) = 1` for `r ∈ {0, 1}`
and `0` otherwise. -/
theorem finrank_zSingularHomology_sphereSpace_one (k : Type) [Field k] (r : ℤ) :
    Module.finrank k (zSingularHomology k (SphereSpace 1) r) =
      if r = 0 ∨ r = 1 then 1 else 0 := by
  rw [finrank_zSingularHomology_unitSphere k (d := 1)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) r]
  by_cases h0 : r = 0 <;> by_cases h1 : r = 1 <;> simp [h0, h1]

/-- Over a field `k`, the unit `2`-sphere `SphereSpace 2` has `dim_k H_r(S²; k) = 1` for
`r ∈ {0, 2}` and `0` otherwise. -/
theorem finrank_zSingularHomology_sphereSpace_two (k : Type) [Field k] (r : ℤ) :
    Module.finrank k (zSingularHomology k (SphereSpace 2) r) =
      if r = 0 ∨ r = 2 then 1 else 0 := by
  rw [finrank_zSingularHomology_unitSphere k (d := 2)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) r]
  by_cases h0 : r = 0 <;> by_cases h2 : r = 2 <;> simp [h0, h2]

private def sphereEquatorBandHomotopyEquiv (d : ℕ) :
    ContinuousMap.HomotopyEquiv ↥(sphereEquatorBand (d + 1))
      ↥(Metric.sphere (0 : (ℝ ∙ (northPole (d + 1) : EuclideanSpace ℝ (Fin (d + 2))))ᗮ) 1) :=
  (Homeomorph.setCongr (sphereEquatorBand_eq_compl_inter (d + 1))).toHomotopyEquiv.trans
    (TauCeti.equatorHomotopyEquiv (northPole (d + 1)))

private lemma finrank_orth_northPole (d : ℕ) :
    Module.finrank ℝ (ℝ ∙ (northPole (d + 1) : EuclideanSpace ℝ (Fin (d + 2))))ᗮ = d + 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = (d + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d + 2)⟩
  have hne : (northPole (d + 1) : EuclideanSpace ℝ (Fin (d + 2))) ≠ 0 := fun h0 ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp (northPole (d + 1)).2
    rw [h0, norm_zero] at h1
    norm_num at h1
  exact Submodule.finrank_orthogonal_span_singleton hne

/-- The open equatorial band of `S¹` has finite-dimensional singular homology in every degree. -/
theorem moduleFinite_zSingularHomology_sphereEquatorBand_one (k : Type) [Field k] (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(sphereEquatorBand 1) r) :=
  let _ := moduleFinite_zSingularHomology_unitSphere k (finrank_orth_northPole 0) r
  Module.Finite.equiv
    (zSingularLinearEquivOfHomotopyEquiv k (sphereEquatorBandHomotopyEquiv 0) r).symm

/-- Over a field `k`, the open equatorial band of `S¹` has `dim_k H_r = 2` for `r = 0` and `0`
otherwise. -/
theorem finrank_zSingularHomology_sphereEquatorBand_one (k : Type) [Field k] (r : ℤ) :
    Module.finrank k (zSingularHomology k ↥(sphereEquatorBand 1) r) =
      if r = 0 then 2 else 0 := by
  rw [(zSingularLinearEquivOfHomotopyEquiv k (sphereEquatorBandHomotopyEquiv 0) r).finrank_eq,
    finrank_zSingularHomology_unitSphere k (d := 0) (finrank_orth_northPole 0) r]
  by_cases h0 : r = 0 <;> simp [h0]

/-- The open equatorial band of `S²` has finite-dimensional singular homology in every degree. -/
theorem moduleFinite_zSingularHomology_sphereEquatorBand_two (k : Type) [Field k] (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(sphereEquatorBand 2) r) :=
  let _ := moduleFinite_zSingularHomology_unitSphere k (finrank_orth_northPole 1) r
  Module.Finite.equiv
    (zSingularLinearEquivOfHomotopyEquiv k (sphereEquatorBandHomotopyEquiv 1) r).symm

/-- Over a field `k`, the open equatorial band of `S²` has `dim_k H_r = 1` for `r ∈ {0, 1}` and
`0` otherwise. -/
theorem finrank_zSingularHomology_sphereEquatorBand_two (k : Type) [Field k] (r : ℤ) :
    Module.finrank k (zSingularHomology k ↥(sphereEquatorBand 2) r) =
      if r = 0 ∨ r = 1 then 1 else 0 := by
  rw [(zSingularLinearEquivOfHomotopyEquiv k (sphereEquatorBandHomotopyEquiv 1) r).finrank_eq,
    finrank_zSingularHomology_unitSphere k (d := 1) (finrank_orth_northPole 1) r]
  by_cases h0 : r = 0 <;> by_cases h1 : r = 1 <;> simp [h0, h1]

end SphereModel

/-! ### 4. Models 3 & 4: Pitchfork merge graph and split graph -/

section PitchforkModel

/-- The planar merge-graph subset consisting of the vertical segment `{0} × [-1, 1]` and the
diagonal branch `{(1 - y, y) | y ∈ [0, 1]}` meeting at `(0, 1)`. -/
@[expose]
def pitchforkSet : Set (ℝ × ℝ) :=
  {p | (p.1 = 0 ∧ p.2 ∈ Set.Icc (-1) 1) ∨ (p.2 ∈ Set.Icc 0 1 ∧ p.1 + p.2 = 1)}

/-- Unfolding identity for `pitchforkSet`. -/
theorem pitchforkSet_def :
    pitchforkSet =
      {p : ℝ × ℝ | (p.1 = 0 ∧ p.2 ∈ Set.Icc (-1) 1) ∨ (p.2 ∈ Set.Icc 0 1 ∧ p.1 + p.2 = 1)} := by
  rfl

/-- The pitchfork topological space `↥pitchforkSet`. -/
abbrev PitchforkSpace : Type := ↥pitchforkSet

/-- The upward height function `p ↦ p.2` on `PitchforkSpace` (merge model). -/
@[expose]
def pitchforkHeight (p : PitchforkSpace) : ℝ := p.1.2

/-- Unfolding identity for `pitchforkHeight`. -/
theorem pitchforkHeight_def (p : PitchforkSpace) : pitchforkHeight p = p.1.2 := by rfl

/-- The downward height function `p ↦ -p.2` on `PitchforkSpace` (split model). -/
@[expose]
def splitHeight (p : PitchforkSpace) : ℝ := -p.1.2

/-- Unfolding identity for `splitHeight`. -/
theorem splitHeight_def (p : PitchforkSpace) : splitHeight p = -p.1.2 := by rfl

/-- `pitchforkHeight` is continuous. -/
theorem continuous_pitchforkHeight : Continuous pitchforkHeight :=
  continuous_snd.comp continuous_subtype_val

/-- `splitHeight` is continuous. -/
theorem continuous_splitHeight : Continuous splitHeight := continuous_pitchforkHeight.neg

/-- Every point of `PitchforkSpace` has upward height in `[-1, 1]`. -/
theorem pitchforkHeight_bounds (p : PitchforkSpace) :
    -1 ≤ pitchforkHeight p ∧ pitchforkHeight p ≤ 1 := by
  rw [pitchforkHeight_def]
  rcases p.2 with ⟨_, h1, h2⟩ | ⟨⟨h1, h2⟩, _⟩
  · exact ⟨h1, h2⟩
  · exact ⟨by linarith, h2⟩

/-- Every point of `PitchforkSpace` has downward height in `[-1, 1]`. -/
theorem splitHeight_bounds (p : PitchforkSpace) : -1 ≤ splitHeight p ∧ splitHeight p ≤ 1 := by
  have h := pitchforkHeight_bounds p
  rw [splitHeight_def]
  rw [pitchforkHeight_def] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma starConvex_pitchfork_apex {T : Set ℝ} (hT : Convex ℝ T) (h1 : (1 : ℝ) ∈ T) :
    StarConvex ℝ ((0 : ℝ), (1 : ℝ)) (pitchforkSet ∩ {p : ℝ × ℝ | p.2 ∈ T}) := by
  rintro ⟨x, y⟩ ⟨hp, hyT⟩ a b ha hb hab
  have hcomb : a • ((0 : ℝ), (1 : ℝ)) + b • (x, y) = (b * x, a * 1 + b * y) := by
    ext <;> simp [smul_eq_mul]
  rw [hcomb]
  refine ⟨?_, hT h1 hyT ha hb hab⟩
  rcases hp with ⟨rfl, hy1, hy2⟩ | ⟨⟨hy0, hy1⟩, hxy⟩
  · exact Or.inl ⟨by simp, by nlinarith, by nlinarith⟩
  · exact Or.inr ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

private lemma contractibleSpace_pitchfork_of_apex {T : Set ℝ}
    (hT : Convex ℝ T) (h1 : (1 : ℝ) ∈ T) :
    ContractibleSpace ↥(pitchforkHeight ⁻¹' T) :=
  let _ := (starConvex_pitchfork_apex hT h1).contractibleSpace
    ⟨((0 : ℝ), (1 : ℝ)), Or.inl ⟨rfl, by norm_num, le_rfl⟩, h1⟩
  (subtypePreimageInterHomeomorph pitchforkSet {p : ℝ × ℝ | p.2 ∈ T}).contractibleSpace

/-- `PitchforkSpace` itself is contractible (star-convex about `(0, 1)`). -/
theorem contractibleSpace_pitchforkSpace : ContractibleSpace PitchforkSpace := by
  have := contractibleSpace_pitchfork_of_apex convex_univ (Set.mem_univ (1 : ℝ))
  exact (Homeomorph.Set.univ PitchforkSpace).contractibleSpace_iff.mp this

/-- For `a ≤ 1`, the closed superlevel set `superlevelSet pitchforkHeight a` is contractible. -/
theorem contractibleSpace_superlevel_pitchforkHeight {a : ℝ} (ha : a ≤ 1) :
    ContractibleSpace ↥(superlevelSet pitchforkHeight a) := by
  rw [superlevelSet_def]
  exact contractibleSpace_pitchfork_of_apex (convex_Ici a) ha

/-- For `c < 1`, the open superlevel `pitchforkHeight ⁻¹' Set.Ioi c` is contractible. -/
theorem contractibleSpace_ioi_pitchforkHeight {c : ℝ} (hc : c < 1) :
    ContractibleSpace ↥(pitchforkHeight ⁻¹' Set.Ioi c) :=
  contractibleSpace_pitchfork_of_apex (convex_Ioi c) hc

private lemma contractibleSpace_pitchfork_neg_band {T : Set ℝ} (hT : T ⊆ Set.Iio 0)
    (hconv : Convex ℝ (Set.Ico (-1) 0 ∩ T)) (hne : (Set.Ico (-1) 0 ∩ T).Nonempty) :
    ContractibleSpace ↥(pitchforkHeight ⁻¹' T) := by
  let e : ↥(pitchforkHeight ⁻¹' T) ≃ₜ ↥(Set.Ico (-1) 0 ∩ T) :=
    { toFun p := ⟨p.1.1.2, ⟨(pitchforkHeight_bounds p.1).1, hT p.2⟩, p.2⟩
      invFun y := ⟨⟨(0, y.1), Or.inl ⟨rfl, y.2.1.1, by linarith [y.2.1.2]⟩⟩, y.2.2⟩
      left_inv p := by
        apply Subtype.ext; apply Subtype.ext
        rcases p.1.2 with ⟨hx, _⟩ | ⟨⟨hy0, _⟩, _⟩
        · exact Prod.ext hx.symm rfl
        · have hlt : p.1.1.2 < 0 := hT p.2; linarith
      right_inv _ := rfl
      continuous_toFun := (continuous_pitchforkHeight.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have := hconv.contractibleSpace hne
  exact e.contractibleSpace

/-- For `a ∈ [-1, 0)`, the closed sublevel set `sublevelSet pitchforkHeight a` is contractible. -/
theorem contractibleSpace_sublevel_pitchforkHeight_low {a : ℝ} (ha : a ∈ Set.Ico (-1) 0) :
    ContractibleSpace ↥(sublevelSet pitchforkHeight a) := by
  rw [sublevelSet_def]
  exact contractibleSpace_pitchfork_neg_band (Set.Iic_subset_Iio.mpr ha.2)
    ((convex_Ico (-1) 0).inter (convex_Iic a)) ⟨-1, ⟨⟨le_rfl, by norm_num⟩, ha.1⟩⟩

/-- The open sublevel `pitchforkHeight ⁻¹' Set.Iio 0` is contractible. -/
theorem contractibleSpace_iio_zero_pitchforkHeight :
    ContractibleSpace ↥(pitchforkHeight ⁻¹' Set.Iio 0) :=
  contractibleSpace_pitchfork_neg_band Subset.rfl
    ((convex_Ico (-1) 0).inter (convex_Iio 0)) ⟨-1, ⟨⟨le_rfl, by norm_num⟩, by norm_num⟩⟩

/-- The open band `pitchforkHeight ⁻¹' Set.Ioo (-1) 0` is contractible. -/
theorem contractibleSpace_ioo_neg_one_zero_pitchforkHeight :
    ContractibleSpace ↥(pitchforkHeight ⁻¹' Set.Ioo (-1) 0) :=
  contractibleSpace_pitchfork_neg_band (fun _ hx ↦ hx.2)
    ((convex_Ico (-1) 0).inter (convex_Ioo (-1) 0))
    ⟨-(1 / 2 : ℝ), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩

private def pitchforkOpenLeft : Set PitchforkSpace := {p | p.1.1 < 1 - p.1.2}
private def pitchforkOpenRight : Set PitchforkSpace := {p | 0 < p.1.1}

private lemma isOpen_pitchforkOpenLeft : IsOpen pitchforkOpenLeft :=
  isOpen_lt (continuous_fst.comp continuous_subtype_val)
    (continuous_const.sub (continuous_snd.comp continuous_subtype_val))

private lemma isOpen_pitchforkOpenRight : IsOpen pitchforkOpenRight :=
  isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)

private lemma disjoint_pitchforkOpen : Disjoint pitchforkOpenLeft pitchforkOpenRight := by
  rw [Set.disjoint_left]
  intro p hL hR
  rcases p.2 with ⟨hx, _⟩ | ⟨_, hxy⟩
  · linarith [show (0 : ℝ) < p.1.1 from hR]
  · linarith [show p.1.1 < 1 - p.1.2 from hL]

private lemma pitchfork_iio_one_subset_union :
    pitchforkHeight ⁻¹' Set.Iio 1 ⊆ pitchforkOpenLeft ∪ pitchforkOpenRight := by
  intro p hp
  rcases p.2 with ⟨hx, _⟩ | ⟨_, hxy⟩
  · exact Or.inl (by change p.1.1 < 1 - p.1.2; linarith [show p.1.2 < 1 from hp])
  · exact Or.inr (by change 0 < p.1.1; linarith [show p.1.2 < 1 from hp])

private lemma contractibleSpace_pitchfork_inter_left {T : Set ℝ} (hT : T ⊆ Set.Iio 1)
    (hconv : Convex ℝ (Set.Ico (-1) 1 ∩ T)) (hne : (Set.Ico (-1) 1 ∩ T).Nonempty) :
    ContractibleSpace ↥((pitchforkHeight ⁻¹' T) ∩ pitchforkOpenLeft) := by
  let e : ↥((pitchforkHeight ⁻¹' T) ∩ pitchforkOpenLeft) ≃ₜ ↥(Set.Ico (-1) 1 ∩ T) :=
    { toFun p := ⟨p.1.1.2, ⟨(pitchforkHeight_bounds p.1).1, hT p.2.1⟩, p.2.1⟩
      invFun y := ⟨⟨(0, y.1), Or.inl ⟨rfl, y.2.1.1, y.2.1.2.le⟩⟩, y.2.2,
        by change (0 : ℝ) < 1 - y.1; linarith [y.2.1.2]⟩
      left_inv p := by
        apply Subtype.ext; apply Subtype.ext
        rcases p.1.2 with ⟨hx, _⟩ | ⟨_, hxy⟩
        · exact Prod.ext hx.symm rfl
        · linarith [show p.1.1.1 < 1 - p.1.1.2 from p.2.2]
      right_inv _ := rfl
      continuous_toFun := (continuous_pitchforkHeight.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have := hconv.contractibleSpace hne
  exact e.contractibleSpace

private lemma contractibleSpace_pitchfork_inter_right {T : Set ℝ} (hT : T ⊆ Set.Iio 1)
    (hconv : Convex ℝ (Set.Ico 0 1 ∩ T)) (hne : (Set.Ico 0 1 ∩ T).Nonempty) :
    ContractibleSpace ↥((pitchforkHeight ⁻¹' T) ∩ pitchforkOpenRight) := by
  let e : ↥((pitchforkHeight ⁻¹' T) ∩ pitchforkOpenRight) ≃ₜ ↥(Set.Ico 0 1 ∩ T) :=
    { toFun p := ⟨p.1.1.2, ⟨by
          rcases p.1.2 with ⟨hx, _⟩ | ⟨⟨hy0, _⟩, _⟩
          · linarith [show (0 : ℝ) < p.1.1.1 from p.2.2]
          · exact hy0,
        hT p.2.1⟩, p.2.1⟩
      invFun y := ⟨⟨(1 - y.1, y.1), Or.inr ⟨⟨y.2.1.1, y.2.1.2.le⟩, by ring⟩⟩, y.2.2,
        by change (0 : ℝ) < 1 - y.1; linarith [y.2.1.2]⟩
      left_inv p := by
        apply Subtype.ext; apply Subtype.ext
        rcases p.1.2 with ⟨hx, _⟩ | ⟨_, hxy⟩
        · linarith [show (0 : ℝ) < p.1.1.1 from p.2.2]
        · exact Prod.ext (by linarith) rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_pitchforkHeight.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (((continuous_const.sub continuous_subtype_val).prodMk
          continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have := hconv.contractibleSpace hne
  exact e.contractibleSpace

/-- For `a ∈ [-1, 0)`, the inclusion of `sublevelSet pitchforkHeight a` into
`pitchforkHeight ⁻¹' Set.Iio 0` induces a bijection on `ℤ`-graded singular homology. -/
theorem bijective_sublevel_pitchforkHeight_low (k : Type) [Ring k] {a : ℝ}
    (ha : a ∈ Set.Ico (-1) 0) (r : ℤ) :
    Function.Bijective
      (zSingularInclusion k
        (Set.preimage_mono (Set.Iic_subset_Iio.mpr ha.2) :
          sublevelSet pitchforkHeight a ⊆ pitchforkHeight ⁻¹' Set.Iio 0) r) :=
  let _ := contractibleSpace_sublevel_pitchforkHeight_low ha
  let _ := contractibleSpace_iio_zero_pitchforkHeight
  bijective_zSingularInclusion_of_contractibleSpace k
    (A := sublevelSet pitchforkHeight a) (B := pitchforkHeight ⁻¹' Set.Iio 0) _ r

/-- For `a ∈ [0, 1)`, the inclusion of `sublevelSet pitchforkHeight a` into
`pitchforkHeight ⁻¹' Set.Iio 1` induces a bijection on `ℤ`-graded singular homology. -/
theorem bijective_sublevel_pitchforkHeight_high (k : Type) [Ring k] {a : ℝ}
    (ha : a ∈ Set.Ico 0 1) (r : ℤ) :
    Function.Bijective
      (zSingularInclusion k
        (Set.preimage_mono (Set.Iic_subset_Iio.mpr ha.2) :
          sublevelSet pitchforkHeight a ⊆ pitchforkHeight ⁻¹' Set.Iio 1) r) := by
  let _ : ContractibleSpace ↥(sublevelSet pitchforkHeight a ∩ pitchforkOpenLeft) := by
    rw [sublevelSet_def]
    exact contractibleSpace_pitchfork_inter_left (Set.Iic_subset_Iio.mpr ha.2)
      ((convex_Ico (-1) 1).inter (convex_Iic a)) ⟨0, ⟨⟨by norm_num, by norm_num⟩, ha.1⟩⟩
  let _ : ContractibleSpace ↥((pitchforkHeight ⁻¹' Set.Iio 1) ∩ pitchforkOpenLeft) :=
    contractibleSpace_pitchfork_inter_left Subset.rfl
      ((convex_Ico (-1) 1).inter (convex_Iio 1)) ⟨0, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩⟩
  let _ : ContractibleSpace ↥(sublevelSet pitchforkHeight a ∩ pitchforkOpenRight) := by
    rw [sublevelSet_def]
    exact contractibleSpace_pitchfork_inter_right (Set.Iic_subset_Iio.mpr ha.2)
      ((convex_Ico 0 1).inter (convex_Iic a)) ⟨0, ⟨⟨le_rfl, by norm_num⟩, ha.1⟩⟩
  let _ : ContractibleSpace ↥((pitchforkHeight ⁻¹' Set.Iio 1) ∩ pitchforkOpenRight) :=
    contractibleSpace_pitchfork_inter_right Subset.rfl
      ((convex_Ico 0 1).inter (convex_Iio 1)) ⟨0, ⟨⟨le_rfl, by norm_num⟩, by norm_num⟩⟩
  exact bijective_zSingularInclusion_of_disjoint_contractible_branches k
    (A := sublevelSet pitchforkHeight a) (B := pitchforkHeight ⁻¹' Set.Iio 1)
    (Set.preimage_mono (Set.Iic_subset_Iio.mpr ha.2))
    isOpen_pitchforkOpenLeft isOpen_pitchforkOpenRight disjoint_pitchforkOpen
    pitchfork_iio_one_subset_union r

/-- For `a ∈ (-1, 0]`, the inclusion of `superlevelSet pitchforkHeight a` into
`pitchforkHeight ⁻¹' Set.Ioi (-1)` induces a bijection on `ℤ`-graded singular homology. -/
theorem bijective_superlevel_pitchforkHeight_low (k : Type) [Ring k] {a : ℝ}
    (ha : a ∈ Set.Ioc (-1) 0) (r : ℤ) :
    Function.Bijective
      (zSingularInclusion k
        (Set.preimage_mono (Set.Ici_subset_Ioi.mpr ha.1) :
          superlevelSet pitchforkHeight a ⊆ pitchforkHeight ⁻¹' Set.Ioi (-1)) r) :=
  let _ := contractibleSpace_superlevel_pitchforkHeight (by linarith [ha.2])
  let _ := contractibleSpace_ioi_pitchforkHeight (c := -1) (by norm_num)
  bijective_zSingularInclusion_of_contractibleSpace k
    (A := superlevelSet pitchforkHeight a) (B := pitchforkHeight ⁻¹' Set.Ioi (-1)) _ r

/-- For `a ∈ (0, 1]`, the inclusion of `superlevelSet pitchforkHeight a` into
`pitchforkHeight ⁻¹' Set.Ioi 0` induces a bijection on `ℤ`-graded singular homology. -/
theorem bijective_superlevel_pitchforkHeight_high (k : Type) [Ring k] {a : ℝ}
    (ha : a ∈ Set.Ioc 0 1) (r : ℤ) :
    Function.Bijective
      (zSingularInclusion k
        (Set.preimage_mono (Set.Ici_subset_Ioi.mpr ha.1) :
          superlevelSet pitchforkHeight a ⊆ pitchforkHeight ⁻¹' Set.Ioi 0) r) :=
  let _ := contractibleSpace_superlevel_pitchforkHeight ha.2
  let _ := contractibleSpace_ioi_pitchforkHeight (c := 0) (by norm_num)
  bijective_zSingularInclusion_of_contractibleSpace k
    (A := superlevelSet pitchforkHeight a) (B := pitchforkHeight ⁻¹' Set.Ioi 0) _ r

private lemma moduleFinite_pitchfork_two_branch (k : Type) [Ring k] {T : Set ℝ}
    (hT : T ⊆ Set.Iio 1) (hconvL : Convex ℝ (Set.Ico (-1) 1 ∩ T))
    (hneL : (Set.Ico (-1) 1 ∩ T).Nonempty) (hconvR : Convex ℝ (Set.Ico 0 1 ∩ T))
    (hneR : (Set.Ico 0 1 ∩ T).Nonempty) (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(pitchforkHeight ⁻¹' T) r) :=
  let _ := contractibleSpace_pitchfork_inter_left hT hconvL hneL
  let _ := contractibleSpace_pitchfork_inter_right hT hconvR hneR
  moduleFinite_zSingularHomology_of_disjoint_contractible_branches k
    isOpen_pitchforkOpenLeft isOpen_pitchforkOpenRight disjoint_pitchforkOpen
    ((Set.preimage_mono hT).trans pitchfork_iio_one_subset_union) r

private lemma finrank_pitchfork_two_branch (k : Type) [DivisionRing k] {T : Set ℝ}
    (hT : T ⊆ Set.Iio 1) (hconvL : Convex ℝ (Set.Ico (-1) 1 ∩ T))
    (hneL : (Set.Ico (-1) 1 ∩ T).Nonempty) (hconvR : Convex ℝ (Set.Ico 0 1 ∩ T))
    (hneR : (Set.Ico 0 1 ∩ T).Nonempty) (r : ℤ) :
    Module.finrank k (zSingularHomology k ↥(pitchforkHeight ⁻¹' T) r) =
      if r = 0 then 2 else 0 :=
  let _ := contractibleSpace_pitchfork_inter_left hT hconvL hneL
  let _ := contractibleSpace_pitchfork_inter_right hT hconvR hneR
  finrank_zSingularHomology_of_disjoint_contractible_branches k
    isOpen_pitchforkOpenLeft isOpen_pitchforkOpenRight disjoint_pitchforkOpen
    ((Set.preimage_mono hT).trans pitchfork_iio_one_subset_union) r

/-- Every open sublevel `pitchforkHeight ⁻¹' Iio c` with `c ∈ (0, 1]` has finite-dimensional
singular homology; for `c = 0` use `contractibleSpace_iio_zero_pitchforkHeight`. -/
theorem moduleFinite_iio_pitchforkHeight (k : Type) [Ring k] {c : ℝ}
    (hc : c = 0 ∨ c = 1) (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(pitchforkHeight ⁻¹' Set.Iio c) r) := by
  rcases hc with rfl | rfl
  · let _ := contractibleSpace_iio_zero_pitchforkHeight
    exact moduleFinite_zSingularHomology_of_contractibleSpace k _ r
  · exact moduleFinite_pitchfork_two_branch k Subset.rfl
      ((convex_Ico (-1) 1).inter (convex_Iio 1)) ⟨0, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩⟩
      ((convex_Ico 0 1).inter (convex_Iio 1)) ⟨0, ⟨⟨le_rfl, by norm_num⟩, by norm_num⟩⟩ r

/-- Over a division ring `k`, `dim_k H_r(pitchforkHeight ⁻¹' Iio c; k)` is `1` at `r = 0` for
`c = 0` and `2` at `r = 0` for `c = 1` (and `0` in all nonzero degrees). -/
theorem finrank_iio_pitchforkHeight (k : Type) [DivisionRing k] {c : ℝ}
    (hc : c = 0 ∨ c = 1) (r : ℤ) :
    Module.finrank k (zSingularHomology k ↥(pitchforkHeight ⁻¹' Set.Iio c) r) =
      if r = 0 then (if c = 0 then 1 else 2) else 0 := by
  rcases hc with rfl | rfl
  · let _ := contractibleSpace_iio_zero_pitchforkHeight
    simpa using finrank_zSingularHomology_of_contractibleSpace k
      ↥(pitchforkHeight ⁻¹' Set.Iio 0) r
  · simpa using finrank_pitchfork_two_branch k Subset.rfl
      ((convex_Ico (-1) 1).inter (convex_Iio 1)) ⟨0, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩⟩
      ((convex_Ico 0 1).inter (convex_Iio 1)) ⟨0, ⟨⟨le_rfl, by norm_num⟩, by norm_num⟩⟩ r

/-- For every `c < 1`, the open superlevel `pitchforkHeight ⁻¹' Ioi c` has finite-dimensional
homology with `dim_k H_r = if r = 0 then 1 else 0`. -/
theorem moduleFinite_ioi_pitchforkHeight (k : Type) [Ring k] {c : ℝ} (hc : c < 1) (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(pitchforkHeight ⁻¹' Set.Ioi c) r) :=
  let _ := contractibleSpace_ioi_pitchforkHeight hc
  moduleFinite_zSingularHomology_of_contractibleSpace k _ r

/-- Over a division ring `k`, `dim_k H_r(pitchforkHeight ⁻¹' Ioi c; k) = if r = 0 then 1 else 0`
for every `c < 1`. -/
theorem finrank_ioi_pitchforkHeight (k : Type) [DivisionRing k] {c : ℝ} (hc : c < 1) (r : ℤ) :
    Module.finrank k (zSingularHomology k ↥(pitchforkHeight ⁻¹' Set.Ioi c) r) =
      if r = 0 then 1 else 0 :=
  let _ := contractibleSpace_ioi_pitchforkHeight hc
  finrank_zSingularHomology_of_contractibleSpace k _ r

/-- Every critical open band `pitchforkHeight ⁻¹' Ioo c d` for `(c, d) ∈ {(-1, 0), (0, 1), (-1, 1)}`
has finite-dimensional singular homology over `k`. -/
theorem moduleFinite_ioo_pitchforkHeight (k : Type) [Ring k] {c d : ℝ}
    (hcd : (c = -1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = -1 ∧ d = 1)) (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(pitchforkHeight ⁻¹' Set.Ioo c d) r) := by
  rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let _ := contractibleSpace_ioo_neg_one_zero_pitchforkHeight
    exact moduleFinite_zSingularHomology_of_contractibleSpace k _ r
  · exact moduleFinite_pitchfork_two_branch k (T := Set.Ioo 0 1) (fun _ hx ↦ hx.2)
      ((convex_Ico (-1) 1).inter (convex_Ioo 0 1))
      ⟨1 / 2, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
      ((convex_Ico 0 1).inter (convex_Ioo 0 1))
      ⟨1 / 2, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩ r
  · exact moduleFinite_pitchfork_two_branch k (T := Set.Ioo (-1) 1) (fun _ hx ↦ hx.2)
      ((convex_Ico (-1) 1).inter (convex_Ioo (-1) 1))
      ⟨0, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
      ((convex_Ico 0 1).inter (convex_Ioo (-1) 1))
      ⟨0, ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩ r

/-- Over a division ring `k`, the open bands `(-1, 0)`, `(0, 1)`, and `(-1, 1)` of
`pitchforkHeight` have `dim_k H_r` equal to `1`, `2`, and `2` respectively at `r = 0` and `0` in
all nonzero degrees. -/
theorem finrank_ioo_pitchforkHeight (k : Type) [DivisionRing k] {c d : ℝ}
    (hcd : (c = -1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = -1 ∧ d = 1)) (r : ℤ) :
    Module.finrank k (zSingularHomology k ↥(pitchforkHeight ⁻¹' Set.Ioo c d) r) =
      if r = 0 then (if d = 0 then 1 else 2) else 0 := by
  rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let _ := contractibleSpace_ioo_neg_one_zero_pitchforkHeight
    simpa using finrank_zSingularHomology_of_contractibleSpace k
      ↥(pitchforkHeight ⁻¹' Set.Ioo (-1) 0) r
  · simpa using finrank_pitchfork_two_branch k (T := Set.Ioo 0 1) (fun _ hx ↦ hx.2)
      ((convex_Ico (-1) 1).inter (convex_Ioo 0 1))
      ⟨1 / 2, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
      ((convex_Ico 0 1).inter (convex_Ioo 0 1))
      ⟨1 / 2, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩ r
  · simpa using finrank_pitchfork_two_branch k (T := Set.Ioo (-1) 1) (fun _ hx ↦ hx.2)
      ((convex_Ico (-1) 1).inter (convex_Ioo (-1) 1))
      ⟨0, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
      ((convex_Ico 0 1).inter (convex_Ioo (-1) 1))
      ⟨0, ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩ r

/-! #### Dual results for `splitHeight = -pitchforkHeight` -/

private lemma sublevelSet_splitHeight_eq (a : ℝ) :
    sublevelSet splitHeight a = superlevelSet pitchforkHeight (-a) := by
  ext p; simp only [mem_sublevelSet_iff, mem_superlevelSet_iff, splitHeight_def,
    pitchforkHeight_def]; exact neg_le

private lemma superlevelSet_splitHeight_eq (a : ℝ) :
    superlevelSet splitHeight a = sublevelSet pitchforkHeight (-a) := by
  ext p; simp only [mem_superlevelSet_iff, mem_sublevelSet_iff, splitHeight_def,
    pitchforkHeight_def]; exact le_neg

private lemma preimage_iio_splitHeight_eq (c : ℝ) :
    splitHeight ⁻¹' Set.Iio c = pitchforkHeight ⁻¹' Set.Ioi (-c) := by
  ext p; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, splitHeight_def,
    pitchforkHeight_def]; exact neg_lt

private lemma preimage_ioi_splitHeight_eq (c : ℝ) :
    splitHeight ⁻¹' Set.Ioi c = pitchforkHeight ⁻¹' Set.Iio (-c) := by
  ext p; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, splitHeight_def,
    pitchforkHeight_def]; exact lt_neg

private lemma preimage_ioo_splitHeight_eq (c d : ℝ) :
    splitHeight ⁻¹' Set.Ioo c d = pitchforkHeight ⁻¹' Set.Ioo (-d) (-c) := by
  ext p; simp only [Set.mem_preimage, Set.mem_Ioo, splitHeight_def, pitchforkHeight_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma bijective_zSingularInclusion_of_set_eq (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {A A' B B' : Set X}
    (hA : A = A') (hB : B = B') (h : A ⊆ B) (h' : A' ⊆ B') (r : ℤ)
    (hb : Function.Bijective (zSingularInclusion k h' r)) :
    Function.Bijective (zSingularInclusion k h r) := by
  subst hA hB; exact hb

/-- For `a ∈ [-1, 0)`, the inclusion of `sublevelSet splitHeight a` into
`splitHeight ⁻¹' Set.Iio 0` induces a bijection on `ℤ`-graded singular homology. -/
theorem bijective_sublevel_splitHeight_low (k : Type) [Ring k] {a : ℝ}
    (ha : a ∈ Set.Ico (-1) 0) (r : ℤ) :
    Function.Bijective
      (zSingularInclusion k
        (Set.preimage_mono (Set.Iic_subset_Iio.mpr ha.2) :
          sublevelSet splitHeight a ⊆ splitHeight ⁻¹' Set.Iio 0) r) :=
  bijective_zSingularInclusion_of_set_eq k
    (sublevelSet_splitHeight_eq a) (by rw [preimage_iio_splitHeight_eq, neg_zero]) _ _ r
    (bijective_superlevel_pitchforkHeight_high k ⟨by linarith [ha.2], by linarith [ha.1]⟩ r)

/-- For `a ∈ [0, 1)`, the inclusion of `sublevelSet splitHeight a` into
`splitHeight ⁻¹' Set.Iio 1` induces a bijection on `ℤ`-graded singular homology. -/
theorem bijective_sublevel_splitHeight_high (k : Type) [Ring k] {a : ℝ}
    (ha : a ∈ Set.Ico 0 1) (r : ℤ) :
    Function.Bijective
      (zSingularInclusion k
        (Set.preimage_mono (Set.Iic_subset_Iio.mpr ha.2) :
          sublevelSet splitHeight a ⊆ splitHeight ⁻¹' Set.Iio 1) r) :=
  bijective_zSingularInclusion_of_set_eq k
    (sublevelSet_splitHeight_eq a) (preimage_iio_splitHeight_eq 1) _ _ r
    (bijective_superlevel_pitchforkHeight_low k ⟨by linarith [ha.2], by linarith [ha.1]⟩ r)

/-- For `a ∈ (-1, 0]`, the inclusion of `superlevelSet splitHeight a` into
`splitHeight ⁻¹' Set.Ioi (-1)` induces a bijection on `ℤ`-graded singular homology. -/
theorem bijective_superlevel_splitHeight_low (k : Type) [Ring k] {a : ℝ}
    (ha : a ∈ Set.Ioc (-1) 0) (r : ℤ) :
    Function.Bijective
      (zSingularInclusion k
        (Set.preimage_mono (Set.Ici_subset_Ioi.mpr ha.1) :
          superlevelSet splitHeight a ⊆ splitHeight ⁻¹' Set.Ioi (-1)) r) :=
  bijective_zSingularInclusion_of_set_eq k
    (superlevelSet_splitHeight_eq a) (by rw [preimage_ioi_splitHeight_eq, neg_neg]) _ _ r
    (bijective_sublevel_pitchforkHeight_high k ⟨by linarith [ha.2], by linarith [ha.1]⟩ r)

/-- For `a ∈ (0, 1]`, the inclusion of `superlevelSet splitHeight a` into
`splitHeight ⁻¹' Set.Ioi 0` induces a bijection on `ℤ`-graded singular homology. -/
theorem bijective_superlevel_splitHeight_high (k : Type) [Ring k] {a : ℝ}
    (ha : a ∈ Set.Ioc 0 1) (r : ℤ) :
    Function.Bijective
      (zSingularInclusion k
        (Set.preimage_mono (Set.Ici_subset_Ioi.mpr ha.1) :
          superlevelSet splitHeight a ⊆ splitHeight ⁻¹' Set.Ioi 0) r) :=
  bijective_zSingularInclusion_of_set_eq k
    (superlevelSet_splitHeight_eq a) (by rw [preimage_ioi_splitHeight_eq, neg_zero]) _ _ r
    (bijective_sublevel_pitchforkHeight_low k ⟨by linarith [ha.2], by linarith [ha.1]⟩ r)

/-- The open sublevel `splitHeight ⁻¹' Iio c` (`-1 < c`) has finite-dimensional homology. -/
theorem moduleFinite_iio_splitHeight (k : Type) [Ring k] {c : ℝ} (hc : -1 < c) (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(splitHeight ⁻¹' Set.Iio c) r) := by
  rw [preimage_iio_splitHeight_eq]; exact moduleFinite_ioi_pitchforkHeight k (by linarith) r

/-- Over a division ring `k`, `dim_k H_r(splitHeight ⁻¹' Iio c; k) = if r = 0 then 1 else 0`
for every `-1 < c`. -/
theorem finrank_iio_splitHeight (k : Type) [DivisionRing k] {c : ℝ} (hc : -1 < c) (r : ℤ) :
    Module.finrank k (zSingularHomology k ↥(splitHeight ⁻¹' Set.Iio c) r) =
      if r = 0 then 1 else 0 := by
  rw [preimage_iio_splitHeight_eq]; exact finrank_ioi_pitchforkHeight k (by linarith) r

/-- The open superlevel `splitHeight ⁻¹' Ioi c` (`c ∈ {0, -1}`) has finite-dimensional homology. -/
theorem moduleFinite_ioi_splitHeight (k : Type) [Ring k] {c : ℝ}
    (hc : c = 0 ∨ c = -1) (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(splitHeight ⁻¹' Set.Ioi c) r) := by
  rw [preimage_ioi_splitHeight_eq]
  rcases hc with rfl | rfl
  · rw [neg_zero]; exact moduleFinite_iio_pitchforkHeight k (Or.inl rfl) r
  · rw [neg_neg]; exact moduleFinite_iio_pitchforkHeight k (Or.inr rfl) r

/-- Over a division ring `k`, `dim_k H_r(splitHeight ⁻¹' Ioi c; k)` is `1` at `r = 0` for `c = 0`
and `2` at `r = 0` for `c = -1` (and `0` in all nonzero degrees). -/
theorem finrank_ioi_splitHeight (k : Type) [DivisionRing k] {c : ℝ}
    (hc : c = 0 ∨ c = -1) (r : ℤ) :
    Module.finrank k (zSingularHomology k ↥(splitHeight ⁻¹' Set.Ioi c) r) =
      if r = 0 then (if c = 0 then 1 else 2) else 0 := by
  rw [preimage_ioi_splitHeight_eq]
  rcases hc with rfl | rfl
  · rw [neg_zero]; exact finrank_iio_pitchforkHeight k (Or.inl rfl) r
  · rw [neg_neg]; simpa using finrank_iio_pitchforkHeight k (Or.inr rfl) r

/-- Every critical open band `splitHeight ⁻¹' Ioo c d` for `(c, d) ∈ {(-1, 0), (0, 1), (-1, 1)}`
has finite-dimensional singular homology over `k`. -/
theorem moduleFinite_ioo_splitHeight (k : Type) [Ring k] {c d : ℝ}
    (hcd : (c = -1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = -1 ∧ d = 1)) (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(splitHeight ⁻¹' Set.Ioo c d) r) := by
  rw [preimage_ioo_splitHeight_eq]
  rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [neg_zero, neg_neg]
    exact moduleFinite_ioo_pitchforkHeight k (Or.inr (Or.inl ⟨rfl, rfl⟩)) r
  · rw [neg_zero]
    exact moduleFinite_ioo_pitchforkHeight k (Or.inl ⟨rfl, rfl⟩) r
  · rw [neg_neg]
    exact moduleFinite_ioo_pitchforkHeight k (Or.inr (Or.inr ⟨rfl, rfl⟩)) r

/-- Over a division ring `k`, the open bands `(-1, 0)`, `(0, 1)`, and `(-1, 1)` of `splitHeight`
have `dim_k H_r` equal to `2`, `1`, and `2` respectively at `r = 0` and `0` in all nonzero
degrees. -/
theorem finrank_ioo_splitHeight (k : Type) [DivisionRing k] {c d : ℝ}
    (hcd : (c = -1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = -1 ∧ d = 1)) (r : ℤ) :
    Module.finrank k (zSingularHomology k ↥(splitHeight ⁻¹' Set.Ioo c d) r) =
      if r = 0 then (if c = 0 then 1 else 2) else 0 := by
  rw [preimage_ioo_splitHeight_eq]
  rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [neg_zero, neg_neg]
    simpa using finrank_ioo_pitchforkHeight k (Or.inr (Or.inl ⟨rfl, rfl⟩)) r
  · rw [neg_zero]
    simpa using finrank_ioo_pitchforkHeight k (Or.inl ⟨rfl, rfl⟩) r
  · rw [neg_neg]
    simpa using finrank_ioo_pitchforkHeight k (Or.inr (Or.inr ⟨rfl, rfl⟩)) r

end PitchforkModel

end Papers.arxiv_1904_02626

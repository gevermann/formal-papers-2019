module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Dubrovin, "Topological linear
   spaces of formal linear sums and continuous linear operators", arXiv:1907.00404 (v1),
   https://arxiv.org/abs/1907.00404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Papers.arxiv_1907_00404.Spaces

import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Direct Sum Decompositions and Pairing

Formalization of Section 3 complements (`Example \ref{top}` parts 2 and 4), Section 4
("Direct sum decompositions": `Proposition \ref{induced}`, `Proposition \ref{dec}`), and the
Section 5 pairing and dual-pair diagram (`Proposition \ref{hh}`) from Nikolay Dubrovin,
"Topological linear spaces of formal linear sums and continuous linear operators"
(`arXiv:1907.00404v1`). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1907_00404

open Filter TopologicalSpace
open scoped Topology

/-! ### Section 3 complements (`Example \ref{top}` parts 2 and 4) -/

section Section3Complements

/-- `Example \ref{top}` (2): for finite discrete `K`, `FunctSpace G K ⊥` is compact. -/
theorem compactSpace_functSpace_bot_of_finite (G K : Type*) [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] [Finite K] : CompactSpace (FunctSpace G K ⊥) :=
  (homeomorph_functSpace_bot G K).symm.compactSpace

/-- Characterization of `uSubspace (Set.Ioi m)` as functions vanishing on `{n : ℤ | n ≤ m}`. -/
theorem mem_uSubspace_Ioi_iff {K : Type*} [Ring K] {𝔊 : Filter ℤ} {m : ℤ}
    {f : FunctSpace ℤ K 𝔊} :
    f ∈ uSubspace (K := K) (𝔊 := 𝔊) (Set.Ioi m) ↔ ∀ n : ℤ, n ≤ m → f n = 0 := by
  simp only [mem_uSubspace_iff, Set.subset_def, Set.mem_compl_iff, Set.mem_Ioi, not_lt,
    mem_zeroSet_iff]

/-- `Example \ref{top}` (4): on `FunctSpace ℤ K (coDcc ℤ)`, `uSubspace (Set.Ioi m)` (`m ∈ ℤ`)
forms a neighborhood basis of `0` (the `t`-adic topology). -/
theorem nhds_zero_hasBasis_coDcc_int (K : Type*) [Ring K] :
    (𝓝 (0 : FunctSpace ℤ K (coDcc ℤ))).HasBasis (fun _ : ℤ ↦ True)
      (fun m ↦ (uSubspace (K := K) (𝔊 := coDcc ℤ) (Set.Ioi m) :
        Set (FunctSpace ℤ K (coDcc ℤ)))) := by
  refine nhds_zero_hasBasis_functSpace.to_hasBasis (fun A hA ↦ ?_) fun m _ ↦ ⟨Set.Ioi m,
    by rw [filterPerp_coDcc, coAcc_int_mem_iff]; exact ⟨m, Set.Subset.rfl⟩, Set.Subset.rfl⟩
  rw [filterPerp_coDcc, coAcc_int_mem_iff] at hA; rcases hA with ⟨m, hm⟩
  exact ⟨m, trivial, fun f hf ↦ SetLike.mem_coe.mpr (mem_uSubspace_iff.mpr
    ((Set.compl_subset_compl.mpr hm).trans (mem_uSubspace_iff.mp hf)))⟩

end Section3Complements

/-! ### Induced filters, zero-extension, and direct sum decompositions (Section 4) -/

section DirectSumDecompositions

/-- Transport equivalence of `FunctSpace` along an equality of filters. -/
def functSpaceFilterEquiv {C K : Type*} [Ring K] {𝔊₁ 𝔊₂ : Filter C} (h : 𝔊₁ = 𝔊₂) :
    FunctSpace C K 𝔊₁ ≃L[K] FunctSpace C K 𝔊₂ :=
  { toFun := fun f ↦ ⟨f, h ▸ f.zeroSet_mem⟩, invFun := fun f ↦ ⟨f, h.symm ▸ f.zeroSet_mem⟩
    left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl
    map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl
    continuous_toFun := by subst h; exact continuous_id
    continuous_invFun := by subst h; exact continuous_id }
/-- Pointwise evaluation of `functSpaceFilterEquiv`. -/
@[simp] theorem functSpaceFilterEquiv_apply {C K : Type*} [Ring K] {𝔊₁ 𝔊₂ : Filter C}
    (h : 𝔊₁ = 𝔊₂) (f : FunctSpace C K 𝔊₁) (x : C) : functSpaceFilterEquiv h f x = f x := by rfl
/-- Pointwise evaluation of `(functSpaceFilterEquiv h).symm`. -/
@[simp] theorem functSpaceFilterEquiv_symm_apply {C K : Type*} [Ring K] {𝔊₁ 𝔊₂ : Filter C}
    (h : 𝔊₁ = 𝔊₂) (f : FunctSpace C K 𝔊₂) (x : C) :
    (functSpaceFilterEquiv h).symm f x = f x := by rfl

variable {G K : Type*}

/-- The filter `𝔊_C` induced on `C : Set G` from a filter `𝔊` on `G`. -/
def inducedFilter (C : Set G) (𝔊 : Filter G) : Filter C :=
  Filter.comap (Subtype.val : C → G) 𝔊
/-- Function-level unfolding of `inducedFilter`. -/
theorem inducedFilter_def (C : Set G) :
    (inducedFilter C : Filter G → Filter C) = Filter.comap Subtype.val := by rfl
/-- Membership in `inducedFilter C 𝔊`. -/
@[simp] theorem mem_inducedFilter_iff {C : Set G} {𝔊 : Filter G} {s : Set C} :
    s ∈ inducedFilter C 𝔊 ↔ ∃ A ∈ 𝔊, Subtype.val ⁻¹' A ⊆ s := by
  rw [inducedFilter_def, Filter.mem_comap]
/-- Every member of `inducedFilter C 𝔊` is an exact preimage of a member of `𝔊`. -/
theorem mem_inducedFilter_iff_eq_preimage {C : Set G} {𝔊 : Filter G} {s : Set C} :
    s ∈ inducedFilter C 𝔊 ↔ ∃ A ∈ 𝔊, Subtype.val ⁻¹' A = s := by
  rw [mem_inducedFilter_iff]
  refine ⟨fun ⟨A, hA, hsub⟩ ↦ ⟨A ∪ Subtype.val '' s,
    Filter.mem_of_superset hA Set.subset_union_left, ?_⟩, fun ⟨A, hA, heq⟩ ↦ ⟨A, hA, heq.subset⟩⟩
  ext x; simp only [Set.preimage_union, Subtype.coe_injective.preimage_image, Set.mem_union,
    Set.mem_preimage]; exact ⟨fun h ↦ h.elim (fun hx ↦ hsub hx) id, Or.inr⟩
/-- `inducedFilter` is monotone in the ambient filter. -/
theorem inducedFilter_mono (C : Set G) {𝔊₁ 𝔊₂ : Filter G} (h : 𝔊₁ ≤ 𝔊₂) :
    inducedFilter C 𝔊₁ ≤ inducedFilter C 𝔊₂ := by
  rw [inducedFilter_def]; exact Filter.comap_mono h
/-- Inducing `⊥` on any subset yields `⊥`. -/
@[simp] theorem inducedFilter_bot (C : Set G) :
    inducedFilter C (⊥ : Filter G) = ⊥ := by rw [inducedFilter_def, Filter.comap_bot]
/-- Inducing the cofinite filter on any subset yields the cofinite filter on that subset. -/
@[simp] theorem inducedFilter_cofinite (C : Set G) :
    inducedFilter C (Filter.cofinite : Filter G) = Filter.cofinite := by
  ext s; rw [mem_inducedFilter_iff_eq_preimage, Filter.mem_cofinite]
  refine ⟨?_, fun hs ↦ ⟨(Subtype.val '' sᶜ)ᶜ,
    by rw [Filter.mem_cofinite, _root_.compl_compl]; exact hs.image Subtype.val,
    by rw [Set.preimage_compl, Subtype.coe_injective.preimage_image, _root_.compl_compl]⟩⟩
  rintro ⟨A, hA, rfl⟩; rw [Filter.mem_cofinite] at hA; rw [← Set.preimage_compl]
  exact hA.preimage Subtype.coe_injective.injOn

/-- Extension of `f : C → K` by `0` outside `C : Set G`. -/
noncomputable def extendByZero [Zero K] (C : Set G) (f : C → K) : G → K :=
  Function.extend (Subtype.val : C → G) f 0
/-- Function-level unfolding of `extendByZero`. -/
theorem extendByZero_def [Zero K] (C : Set G) (f : C → K) :
    extendByZero C f = Function.extend (Subtype.val : C → G) f 0 := by rfl
/-- Evaluation of `extendByZero C f` on `g ∈ C`. -/
@[simp] theorem extendByZero_apply_mem [Zero K] {C : Set G} (f : C → K) {g : G} (hg : g ∈ C) :
    extendByZero C f g = f ⟨g, hg⟩ := by
  rw [extendByZero_def]; exact Subtype.coe_injective.extend_apply f 0 ⟨g, hg⟩
/-- Evaluation of `extendByZero C f` on `g ∉ C`. -/
@[simp] theorem extendByZero_apply_notMem [Zero K] {C : Set G} (f : C → K) {g : G} (hg : g ∉ C) :
    extendByZero C f g = 0 := by
  rw [extendByZero_def]; exact Function.extend_apply' f (0 : G → K) g fun ⟨x, hx⟩ ↦ hg (hx ▸ x.2)
/-- `extendByZero C` is injective. -/
theorem extendByZero_injective [Zero K] (C : Set G) :
    Function.Injective (extendByZero (K := K) C) :=
  fun _ _ h ↦ funext fun x ↦ by simpa using congrFun h x.1
/-- `extendByZero C` preserves addition. -/
theorem extendByZero_add [AddZeroClass K] (C : Set G) (f₁ f₂ : C → K) :
    extendByZero C (f₁ + f₂) = extendByZero C f₁ + extendByZero C f₂ := by
  ext g; by_cases hg : g ∈ C <;> simp [hg]
/-- `extendByZero C` preserves left scalar multiplication. -/
theorem extendByZero_smul [Ring K] (C : Set G) (k : K) (f : C → K) :
    extendByZero C (k • f) = k • extendByZero C f := by
  ext g; by_cases hg : g ∈ C <;> simp [hg]
/-- `extendByZero C` preserves right scalar multiplication (`Kᵐᵒᵖ`). -/
theorem extendByZero_op_smul [Ring K] (C : Set G) (k : Kᵐᵒᵖ) (f : C → K) :
    extendByZero C (k • f) = k • extendByZero C f := by
  ext g; by_cases hg : g ∈ C <;> simp [hg]
/-- The zero set of `extendByZero C f` is `(Subtype.val '' zeroSet f) ∪ Cᶜ`. -/
theorem zeroSet_extendByZero [Zero K] (C : Set G) (f : C → K) :
    zeroSet (extendByZero C f) = (Subtype.val '' zeroSet f) ∪ Cᶜ := by
  ext g; simp only [mem_zeroSet_iff, Set.mem_union, Set.mem_image, Set.mem_compl_iff,
    Subtype.exists]; by_cases hg : g ∈ C <;> simp [hg]
/-- `extendByZero C f` vanishes outside `C` and has `zeroSet` in `𝔊` iff `zeroSet f ∈ 𝔊_C`. -/
theorem zeroSet_extendByZero_mem_iff [Zero K] {𝔊 : Filter G} (C : Set G) (f : C → K) :
    zeroSet (extendByZero C f) ∈ 𝔊 ↔ zeroSet f ∈ inducedFilter C 𝔊 := by
  rw [mem_inducedFilter_iff]
  refine ⟨fun hf ↦ ⟨zeroSet (extendByZero C f), hf, fun ⟨g, hg⟩ h ↦
    mem_zeroSet_iff.mpr (by simpa [hg] using mem_zeroSet_iff.mp h)⟩,
    fun ⟨A, hA, hsub⟩ ↦ Filter.mem_of_superset hA fun g hg ↦ mem_zeroSet_iff.mpr ?_⟩
  by_cases hgC : g ∈ C
  · rw [extendByZero_apply_mem _ hgC]; exact mem_zeroSet_iff.mp (hsub (by exact hg))
  · exact extendByZero_apply_notMem _ hgC

private theorem compl_subset_zeroSet_extendByZero [Zero K] (C : Set G) (f : C → K) :
    Cᶜ ⊆ zeroSet (extendByZero C f) :=
  fun _ hg ↦ mem_zeroSet_iff.mpr (extendByZero_apply_notMem f hg)

/-- Left `K`-linear zero-extension `FunctSpace C K (inducedFilter C 𝔊) →ₗ[K] FunctSpace G K 𝔊`. -/
noncomputable def extendFunctSpace [Ring K] {𝔊 : Filter G} (C : Set G) :
    FunctSpace C K (inducedFilter C 𝔊) →ₗ[K] FunctSpace G K 𝔊 :=
  { toFun := fun f ↦ ⟨extendByZero C f, (zeroSet_extendByZero_mem_iff C f).mpr f.zeroSet_mem⟩
    map_add' := fun _ _ ↦ by ext g; exact congrFun (extendByZero_add C _ _) g
    map_smul' := fun _ _ ↦ by ext g; exact congrFun (extendByZero_smul C _ _) g }
/-- Evaluation of `extendFunctSpace C f` on `g ∈ C`. -/
@[simp] theorem extendFunctSpace_apply_mem [Ring K] {𝔊 : Filter G} {C : Set G}
    (f : FunctSpace C K (inducedFilter C 𝔊)) {g : G} (hg : g ∈ C) :
    extendFunctSpace C f g = f ⟨g, hg⟩ := extendByZero_apply_mem f hg
/-- Evaluation of `extendFunctSpace C f` on `g ∉ C`. -/
@[simp] theorem extendFunctSpace_apply_notMem [Ring K] {𝔊 : Filter G} {C : Set G}
    (f : FunctSpace C K (inducedFilter C 𝔊)) {g : G} (hg : g ∉ C) :
    extendFunctSpace C f g = 0 := extendByZero_apply_notMem f hg
/-- `extendFunctSpace C` is injective. -/
theorem extendFunctSpace_injective [Ring K] {𝔊 : Filter G} (C : Set G) :
    Function.Injective (extendFunctSpace (G := G) (K := K) (𝔊 := 𝔊) C) := fun _ _ h ↦
  FunctSpace.ext fun x ↦ by
    simpa [extendFunctSpace_apply_mem _ x.2] using DFunLike.congr_fun h x.1

/-- Right `K`-linear zero-extension map (`Kᵐᵒᵖ`-linear). -/
noncomputable def extendFunctSpaceRight [Ring K] {𝔊 : Filter G} (C : Set G) :
    FunctSpace C K (inducedFilter C 𝔊) →ₗ[Kᵐᵒᵖ] FunctSpace G K 𝔊 :=
  { toFun := fun f ↦ ⟨extendByZero C f, (zeroSet_extendByZero_mem_iff C f).mpr f.zeroSet_mem⟩
    map_add' := fun _ _ ↦ by ext g; exact congrFun (extendByZero_add C _ _) g
    map_smul' := fun _ _ ↦ by ext g; exact congrFun (extendByZero_op_smul C _ _) g }
/-- Evaluation of `extendFunctSpaceRight C f` on `g ∈ C`. -/
@[simp] theorem extendFunctSpaceRight_apply_mem [Ring K] {𝔊 : Filter G} {C : Set G}
    (f : FunctSpace C K (inducedFilter C 𝔊)) {g : G} (hg : g ∈ C) :
    extendFunctSpaceRight C f g = f ⟨g, hg⟩ := extendByZero_apply_mem f hg
/-- Evaluation of `extendFunctSpaceRight C f` on `g ∉ C`. -/
@[simp] theorem extendFunctSpaceRight_apply_notMem [Ring K] {𝔊 : Filter G} {C : Set G}
    (f : FunctSpace C K (inducedFilter C 𝔊)) {g : G} (hg : g ∉ C) :
    extendFunctSpaceRight C f g = 0 := extendByZero_apply_notMem f hg
/-- `extendFunctSpaceRight C` is injective. -/
theorem extendFunctSpaceRight_injective [Ring K] {𝔊 : Filter G} (C : Set G) :
    Function.Injective (extendFunctSpaceRight (G := G) (K := K) (𝔊 := 𝔊) C) :=
  extendFunctSpace_injective C

/-- If `A ∈ filterPerp 𝔊`, then `Subtype.val ⁻¹' A ∈ filterPerp (inducedFilter C 𝔊)`. -/
theorem filterPerp_inducedFilter_mem {C : Set G} {𝔊 : Filter G} {A : Set G}
    (hA : A ∈ filterPerp 𝔊) : Subtype.val ⁻¹' A ∈ filterPerp (inducedFilter C 𝔊) := by
  rw [mem_filterPerp_iff] at hA ⊢; intro s hs
  rcases mem_inducedFilter_iff_eq_preimage.mp hs with ⟨A', hA', rfl⟩
  rw [← Set.preimage_union, ← Set.preimage_compl]
  exact (hA A' hA').preimage Subtype.coe_injective.injOn

/-- Conversely, if `A₁ ∈ filterPerp (inducedFilter C 𝔊)`, then
`Subtype.val '' A₁ ∪ Cᶜ ∈ filterPerp 𝔊`. -/
theorem inducedFilter_filterPerp_preimage {C : Set G} {𝔊 : Filter G} {A₁ : Set C}
    (hA₁ : A₁ ∈ filterPerp (inducedFilter C 𝔊)) : (Subtype.val '' A₁ ∪ Cᶜ) ∈ filterPerp 𝔊 := by
  rw [mem_filterPerp_iff] at hA₁ ⊢; intro A' hA'
  refine ((hA₁ (Subtype.val ⁻¹' A') (mem_inducedFilter_iff.mpr
    ⟨A', hA', Set.Subset.rfl⟩)).image Subtype.val).subset fun g hg ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, not_not] at hg
  refine ⟨⟨g, hg.1.2⟩, ?_, rfl⟩
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or]
  exact ⟨fun hx ↦ hg.1.1 (Set.mem_image_of_mem _ hx), hg.2⟩

private theorem preimage_extendFunctSpace_uSubspace [Ring K] {𝔊 : Filter G} (C B : Set G) :
    (extendFunctSpace (G := G) (K := K) (𝔊 := 𝔊) C) ⁻¹'
        (uSubspace (K := K) (𝔊 := 𝔊) B : Set (FunctSpace G K 𝔊)) =
      (uSubspace (K := K) (𝔊 := inducedFilter C 𝔊) (Subtype.val ⁻¹' B) :
        Set (FunctSpace C K (inducedFilter C 𝔊))) := by
  ext f; simp only [Set.mem_preimage, SetLike.mem_coe, mem_uSubspace_iff, Set.subset_def,
    Set.mem_compl_iff, mem_zeroSet_iff]
  refine ⟨fun h x hx ↦ by simpa [extendFunctSpace_apply_mem _ x.2] using h x.1 hx,
    fun h g hg ↦ ?_⟩
  by_cases hgC : g ∈ C
  · simpa [extendFunctSpace_apply_mem _ hgC] using h ⟨g, hgC⟩ hg
  · simp [extendFunctSpace_apply_notMem _ hgC]

/-- `Proposition \ref{induced}`: `extendFunctSpace C` is a topological inducing map. -/
theorem isInducing_extendFunctSpace [Ring K] {𝔊 : Filter G} (C : Set G) :
    Topology.IsInducing (extendFunctSpace (G := G) (K := K) (𝔊 := 𝔊) C) := by
  let φ := (extendFunctSpace (G := G) (K := K) (𝔊 := 𝔊) C).toAddMonoidHom
  refine (IsTopologicalAddGroup.isInducing_iff_nhds_zero (f := φ)).mpr
    (nhds_zero_hasBasis_functSpace.eq_of_same_basis
      ((nhds_zero_hasBasis_functSpace.comap φ).to_hasBasis
        (fun B hB ↦ ⟨_, filterPerp_inducedFilter_mem hB,
          (preimage_extendFunctSpace_uSubspace C B).ge⟩) fun A₁ hA₁ ↦ ?_))
  have heq := preimage_extendFunctSpace_uSubspace (K := K) (𝔊 := 𝔊) C (Subtype.val '' A₁ ∪ Cᶜ)
  rw [show (Subtype.val : C → G) ⁻¹' (Subtype.val '' A₁ ∪ Cᶜ) = A₁ by ext x; simp] at heq
  exact ⟨_, inducedFilter_filterPerp_preimage hA₁, heq.le⟩

/-- `Proposition \ref{induced}`: `extendFunctSpace C` is a topological embedding. -/
theorem isEmbedding_extendFunctSpace [Ring K] {𝔊 : Filter G} (C : Set G) :
    Topology.IsEmbedding (extendFunctSpace (G := G) (K := K) (𝔊 := 𝔊) C) :=
  ⟨isInducing_extendFunctSpace C, extendFunctSpace_injective C⟩

/-- Restriction map `FunctSpace G K 𝔊 →ₗ[K] FunctSpace C K (inducedFilter C 𝔊)`. -/
def restrictFunctSpace [Ring K] {𝔊 : Filter G} (C : Set G) :
    FunctSpace G K 𝔊 →ₗ[K] FunctSpace C K (inducedFilter C 𝔊) where
  toFun f := ⟨fun x ↦ f x.1, mem_inducedFilter_iff.mpr ⟨zeroSet (f : G → K), f.zeroSet_mem,
    fun _ hx ↦ mem_zeroSet_iff.mpr (mem_zeroSet_iff.mp hx)⟩⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
/-- Evaluation of `restrictFunctSpace C`. -/
@[simp] theorem restrictFunctSpace_apply [Ring K] {𝔊 : Filter G} (C : Set G)
    (f : FunctSpace G K 𝔊) (x : C) : restrictFunctSpace C f x = f x.1 := by rfl

/-- `restrictFunctSpace C` is continuous for `T(𝔊)` and `T(𝔊_C)`. -/
theorem continuous_restrictFunctSpace [Ring K] {𝔊 : Filter G} (C : Set G) :
    Continuous (restrictFunctSpace (G := G) (K := K) (𝔊 := 𝔊) C) := by
  refine continuous_of_tendsto_nhds_zero
    (restrictFunctSpace (G := G) (K := K) (𝔊 := 𝔊) C).toAddMonoidHom ?_
  rw [nhds_zero_hasBasis_functSpace.tendsto_iff nhds_zero_hasBasis_functSpace]
  intro A₁ hA₁
  refine ⟨Subtype.val '' A₁ ∪ Cᶜ, inducedFilter_filterPerp_preimage hA₁, fun f hf ↦
    SetLike.mem_coe.mpr (mem_uSubspace_iff.mpr fun x hx ↦ ?_)⟩
  rw [mem_zeroSet_iff]; change f x.1 = 0
  exact mem_zeroSet_iff.mp (mem_uSubspace_iff.mp (SetLike.mem_coe.mp hf) fun hm ↦
    hm.elim (fun ⟨_, hy, hyx⟩ ↦ hx (Subtype.ext hyx ▸ hy)) (fun hxc ↦ hxc x.2))

/-- `extendFunctSpace C` followed by `restrictFunctSpace C` is the identity. -/
@[simp] theorem restrictFunctSpace_extendFunctSpace [Ring K] {𝔊 : Filter G} (C : Set G)
    (f : FunctSpace C K (inducedFilter C 𝔊)) :
    restrictFunctSpace C (extendFunctSpace C f) = f := by ext x; simp [x.2]

/-- Topological direct sum equivalence for any subset `A : Set G`. -/
noncomputable def decContinuousEquiv [Ring K] (𝔊 : Filter G) (A : Set G) :
    FunctSpace G K 𝔊 ≃L[K]
      FunctSpace A K (inducedFilter A 𝔊) × FunctSpace ↥(Aᶜ) K (inducedFilter Aᶜ 𝔊) :=
  { toFun := fun f ↦ (restrictFunctSpace A f, restrictFunctSpace Aᶜ f)
    invFun := fun p ↦ extendFunctSpace A p.1 + extendFunctSpace Aᶜ p.2
    left_inv := fun f ↦ by
      ext g; simp only [FunctSpace.add_apply]; by_cases hg : g ∈ A <;> simp [hg]
    right_inv := fun p ↦ by
      ext x
      · simp [extendFunctSpace_apply_notMem _ (Set.notMem_compl_iff.mpr x.2)]
      · simp [extendFunctSpace_apply_notMem _ x.2]
    map_add' := fun _ _ ↦ by ext <;> rfl, map_smul' := fun _ _ ↦ by ext <;> rfl
    continuous_toFun :=
      (continuous_restrictFunctSpace A).prodMk (continuous_restrictFunctSpace Aᶜ)
    continuous_invFun := ((isInducing_extendFunctSpace A).continuous.comp continuous_fst).add
      ((isInducing_extendFunctSpace Aᶜ).continuous.comp continuous_snd) }
/-- Forward evaluation of `decContinuousEquiv`. -/
@[simp] theorem decContinuousEquiv_apply [Ring K] (𝔊 : Filter G) (A : Set G)
    (f : FunctSpace G K 𝔊) :
    decContinuousEquiv 𝔊 A f = (restrictFunctSpace A f, restrictFunctSpace Aᶜ f) := by rfl
/-- Inverse evaluation of `decContinuousEquiv`. -/
@[simp] theorem decContinuousEquiv_symm_apply [Ring K] (𝔊 : Filter G) (A : Set G)
    (p : FunctSpace A K (inducedFilter A 𝔊) × FunctSpace ↥(Aᶜ) K (inducedFilter Aᶜ 𝔊)) :
    (decContinuousEquiv 𝔊 A).symm p = extendFunctSpace A p.1 + extendFunctSpace Aᶜ p.2 := by rfl

/-- General direct sum linear equivalence across `A` and `Aᶜ`. -/
noncomputable def decEquiv [Ring K] (𝔊 : Filter G) (A : Set G) :
    FunctSpace G K 𝔊 ≃ₗ[K]
      FunctSpace A K (inducedFilter A 𝔊) × FunctSpace ↥(Aᶜ) K (inducedFilter Aᶜ 𝔊) :=
  (decContinuousEquiv 𝔊 A).toLinearEquiv
/-- Forward evaluation of `decEquiv`. -/
@[simp] theorem decEquiv_apply [Ring K] (𝔊 : Filter G) (A : Set G) (f : FunctSpace G K 𝔊) :
    decEquiv 𝔊 A f = (restrictFunctSpace A f, restrictFunctSpace Aᶜ f) := by rfl
/-- Inverse evaluation of `decEquiv`. -/
@[simp] theorem decEquiv_symm_apply [Ring K] (𝔊 : Filter G) (A : Set G)
    (p : FunctSpace A K (inducedFilter A 𝔊) × FunctSpace ↥(Aᶜ) K (inducedFilter Aᶜ 𝔊)) :
    (decEquiv 𝔊 A).symm p = extendFunctSpace A p.1 + extendFunctSpace Aᶜ p.2 := by rfl

/-- If `A ∈ 𝔊`, then the induced filter on `Aᶜ` is `⊥`. -/
theorem inducedFilter_compl_eq_bot_of_mem {𝔊 : Filter G} {A : Set G} (hA : A ∈ 𝔊) :
    inducedFilter Aᶜ 𝔊 = ⊥ := by
  rw [Filter.empty_mem_iff_bot.symm, mem_inducedFilter_iff]; exact ⟨A, hA, fun x hx ↦ x.2 hx⟩

/-- Zero-extension linear map `(↥(Aᶜ) → K) →ₗ[K] FunctSpace G K 𝔊` when `A ∈ 𝔊`. -/
noncomputable def extendByZeroPiOfMem [Ring K] {𝔊 : Filter G} {A : Set G} (hA : A ∈ 𝔊) :
    (↥(Aᶜ) → K) →ₗ[K] FunctSpace G K 𝔊 :=
  { toFun := fun f ↦ ⟨extendByZero Aᶜ f, Filter.mem_of_superset hA fun _ hg ↦
      mem_zeroSet_iff.mpr (extendByZero_apply_notMem f (Set.notMem_compl_iff.mpr hg))⟩
    map_add' := fun _ _ ↦ by ext g; exact congrFun (extendByZero_add Aᶜ _ _) g
    map_smul' := fun _ _ ↦ by ext g; exact congrFun (extendByZero_smul Aᶜ _ _) g }
/-- Evaluation of `extendByZeroPiOfMem hA` on `g ∈ Aᶜ`. -/
@[simp] theorem extendByZeroPiOfMem_apply_compl [Ring K] {𝔊 : Filter G} {A : Set G} (hA : A ∈ 𝔊)
    (f : ↥(Aᶜ) → K) {g : G} (hg : g ∈ Aᶜ) :
    extendByZeroPiOfMem hA f g = f ⟨g, hg⟩ := extendByZero_apply_mem f hg
/-- Evaluation of `extendByZeroPiOfMem hA` on `g ∈ A`. -/
@[simp] theorem extendByZeroPiOfMem_apply_mem [Ring K] {𝔊 : Filter G} {A : Set G} (hA : A ∈ 𝔊)
    (f : ↥(Aᶜ) → K) {g : G} (hg : g ∈ A) :
    extendByZeroPiOfMem hA f g = 0 := extendByZero_apply_notMem f (Set.notMem_compl_iff.mpr hg)

/-- `Proposition \ref{dec}` (1): if `A ∈ 𝔊`, left `K`-linear decomposition with `↥(Aᶜ) → K`. -/
noncomputable def decMemLinearEquiv [Ring K] {𝔊 : Filter G} {A : Set G} (hA : A ∈ 𝔊) :
    FunctSpace G K 𝔊 ≃ₗ[K] FunctSpace A K (inducedFilter A 𝔊) × (↥(Aᶜ) → K) :=
  { toFun := fun f ↦ (restrictFunctSpace A f, fun x ↦ f x.1)
    invFun := fun p ↦ extendFunctSpace A p.1 + extendByZeroPiOfMem hA p.2
    left_inv := fun f ↦ by
      ext g; simp only [FunctSpace.add_apply]; by_cases hg : g ∈ A <;> simp [hg]
    right_inv := fun p ↦ by
      ext x
      · simp [x.2]
      · simp [extendFunctSpace_apply_notMem _ x.2, x.2]
    map_add' := fun _ _ ↦ by ext <;> rfl, map_smul' := fun _ _ ↦ by ext <;> rfl }
/-- Forward evaluation of `decMemLinearEquiv`. -/
@[simp] theorem decMemLinearEquiv_apply [Ring K] {𝔊 : Filter G} {A : Set G} (hA : A ∈ 𝔊)
    (f : FunctSpace G K 𝔊) :
    decMemLinearEquiv hA f = (restrictFunctSpace A f, fun x : ↥(Aᶜ) ↦ f x.1) := by rfl

/-- Right `K`-linear decomposition for `A ∈ 𝔊`. -/
noncomputable def decMemRightLinearEquiv [Ring K] {𝔊 : Filter G} {A : Set G} (hA : A ∈ 𝔊) :
    FunctSpace G K 𝔊 ≃ₗ[Kᵐᵒᵖ] FunctSpace A K (inducedFilter A 𝔊) × (↥(Aᶜ) → K) :=
  { toFun := decMemLinearEquiv hA, invFun := (decMemLinearEquiv hA).symm
    left_inv := (decMemLinearEquiv hA).left_inv, right_inv := (decMemLinearEquiv hA).right_inv
    map_add' := (decMemLinearEquiv hA).map_add, map_smul' := fun _ _ ↦ by ext <;> rfl }

/-- `Proposition \ref{dec}` (1): topological direct sum equivalence when `K` is discrete. -/
noncomputable def decMemContinuousEquiv [Ring K] [TopologicalSpace K] [DiscreteTopology K]
    {𝔊 : Filter G} {A : Set G} (hA : A ∈ 𝔊) :
    FunctSpace G K 𝔊 ≃L[K] FunctSpace A K (inducedFilter A 𝔊) × (↥(Aᶜ) → K) :=
  have h_ind : Topology.IsInducing (fun f : FunctSpace ↥(Aᶜ) K ⊥ ↦ (f : ↥(Aᶜ) → K)) := by
    have h := isInducing_coe_functSpace (G := ↥(Aᶜ)) (K := K) (𝔊 := ⊥)
    rwa [filterMapTopology_bot_eq_pi] at h
  let eBot : FunctSpace ↥(Aᶜ) K ⊥ ≃L[K] (↥(Aᶜ) → K) :=
    { toFun := fun f ↦ f, invFun := fun f ↦ ⟨f, Filter.mem_bot⟩
      left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      continuous_toFun := h_ind.continuous
      continuous_invFun := h_ind.continuous_iff.mpr continuous_id }
  (decContinuousEquiv 𝔊 A).trans
    ((ContinuousLinearEquiv.refl K (FunctSpace A K (inducedFilter A 𝔊))).prodCongr
      ((functSpaceFilterEquiv (inducedFilter_compl_eq_bot_of_mem hA)).trans eBot))
/-- Forward evaluation of `decMemContinuousEquiv`. -/
@[simp] theorem decMemContinuousEquiv_apply [Ring K] [TopologicalSpace K] [DiscreteTopology K]
    {𝔊 : Filter G} {A : Set G} (hA : A ∈ 𝔊) (f : FunctSpace G K 𝔊) :
    decMemContinuousEquiv hA f = (restrictFunctSpace A f, fun x : ↥(Aᶜ) ↦ f x.1) := by rfl

/-- `Proposition \ref{dec}` (1): for `A ∈ 𝔊` and discrete `K`, `T(𝔊)` induces the Tychonoff
product topology on `(↥(Aᶜ) → K)` via `extendByZeroPiOfMem`. -/
theorem isInducing_extendByZero_pi_of_mem [Ring K] [TopologicalSpace K] [DiscreteTopology K]
    {𝔊 : Filter G} {A : Set G} (hA : A ∈ 𝔊) :
    Topology.IsInducing (extendByZeroPiOfMem (K := K) hA) := by
  have hcomp : (extendByZeroPiOfMem (K := K) hA : (↥(Aᶜ) → K) → FunctSpace G K 𝔊) =
      (decMemContinuousEquiv hA).symm ∘ (fun f ↦ (0, f)) := funext fun f ↦ by
    rw [← (decMemContinuousEquiv hA).symm_apply_apply (extendByZeroPiOfMem hA f)]
    congr 1; ext x <;> simp
  rw [hcomp]; exact (decMemContinuousEquiv hA).symm.toHomeomorph.isInducing.comp
    (Topology.IsInducing.of_comp (continuous_const.prodMk continuous_id)
      continuous_snd Topology.IsInducing.id)

/-- `Proposition \ref{dec}` (1): `extendByZeroPiOfMem hA` is a topological embedding. -/
theorem isEmbedding_extendByZero_pi_of_mem [Ring K] [TopologicalSpace K] [DiscreteTopology K]
    {𝔊 : Filter G} {A : Set G} (hA : A ∈ 𝔊) :
    Topology.IsEmbedding (extendByZeroPiOfMem (K := K) hA) :=
  ⟨isInducing_extendByZero_pi_of_mem hA, fun _ _ h ↦
    extendByZero_injective Aᶜ (congrArg (fun φ : FunctSpace G K 𝔊 ↦ (φ : G → K)) h)⟩

/-- `Proposition \ref{dec}` (2): if `𝔊 ≤ Filter.cofinite` and `A ∈ filterPerp 𝔊`, then
`inducedFilter Aᶜ 𝔊 = Filter.cofinite`. -/
theorem inducedFilter_compl_eq_cofinite_of_mem_filterPerp {𝔊 : Filter G} {A : Set G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (hA : A ∈ filterPerp 𝔊) :
    inducedFilter Aᶜ 𝔊 = Filter.cofinite := by
  refine le_antisymm ((inducedFilter_mono Aᶜ h𝔊).trans (inducedFilter_cofinite Aᶜ).le) ?_
  intro s hs; rcases mem_inducedFilter_iff.mp hs with ⟨B, hB, hsub⟩; rw [Filter.mem_cofinite]
  exact ((mem_filterPerp_iff_inter_compl_finite.mp hA B hB).preimage
    Subtype.coe_injective.injOn).subset fun x hx ↦ ⟨x.2, fun hxB ↦ hx (hsub hxB)⟩

/-- The range of `extendFunctSpace A` is `uSubspace A`. -/
theorem extendFunctSpace_range_eq_uSubspace [Ring K] {𝔊 : Filter G} (A : Set G) :
    LinearMap.range (extendFunctSpace (G := G) (K := K) (𝔊 := 𝔊) A) =
      uSubspace (K := K) (𝔊 := 𝔊) A := by
  ext f; simp only [LinearMap.mem_range, mem_uSubspace_iff]
  refine ⟨by rintro ⟨g, rfl⟩; exact compl_subset_zeroSet_extendByZero A g,
    fun hf ↦ ⟨restrictFunctSpace A f, by
      ext g; by_cases hg : g ∈ A
      · simp [hg]
      · simp only [extendFunctSpace_apply_notMem _ hg]; exact (mem_zeroSet_iff.mp (hf hg)).symm⟩⟩

/-- Topological linear equivalence between `FunctSpace A K (inducedFilter A 𝔊)` and
`uSubspace A` inside `FunctSpace G K 𝔊`. -/
noncomputable def extendFunctSpaceContinuousEquivUSubspace [Ring K] {𝔊 : Filter G} (A : Set G) :
    FunctSpace A K (inducedFilter A 𝔊) ≃L[K] uSubspace (K := K) (𝔊 := 𝔊) A :=
  { toFun := fun f ↦
      ⟨extendFunctSpace A f, mem_uSubspace_iff.mpr (compl_subset_zeroSet_extendByZero A f)⟩
    invFun := fun f ↦ restrictFunctSpace A f.1, left_inv := restrictFunctSpace_extendFunctSpace A
    right_inv := fun f ↦ by
      ext g; by_cases hg : g ∈ A
      · simp [hg]
      · simp only [extendFunctSpace_apply_notMem _ hg]
        exact (mem_zeroSet_iff.mp (mem_uSubspace_iff.mp f.2 hg)).symm
    map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp
    continuous_toFun := Continuous.subtype_mk (isInducing_extendFunctSpace A).continuous _
    continuous_invFun := (continuous_restrictFunctSpace A).comp continuous_subtype_val }
/-- Evaluation of `extendFunctSpaceContinuousEquivUSubspace`. -/
@[simp] theorem extendFunctSpaceContinuousEquivUSubspace_apply [Ring K] {𝔊 : Filter G}
    (A : Set G) (f : FunctSpace A K (inducedFilter A 𝔊)) :
    (extendFunctSpaceContinuousEquivUSubspace A f : FunctSpace G K 𝔊) =
      extendFunctSpace A f := by rfl

/-- `Proposition \ref{dec}` (2): topological direct sum equivalence onto
`uSubspace A × FunctSpace ↥(Aᶜ) K Filter.cofinite`. -/
noncomputable def decPerpContinuousEquiv [Ring K] {𝔊 : Filter G} {A : Set G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (hA : A ∈ filterPerp 𝔊) :
    FunctSpace G K 𝔊 ≃L[K]
      (uSubspace (K := K) (𝔊 := 𝔊) A) × FunctSpace ↥(Aᶜ) K Filter.cofinite :=
  (decContinuousEquiv 𝔊 A).trans ((extendFunctSpaceContinuousEquivUSubspace A).prodCongr
    (functSpaceFilterEquiv (inducedFilter_compl_eq_cofinite_of_mem_filterPerp h𝔊 hA)))
/-- Inverse evaluation of `decPerpContinuousEquiv`. -/
@[simp] theorem decPerpContinuousEquiv_symm_apply [Ring K] {𝔊 : Filter G} {A : Set G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (hA : A ∈ filterPerp 𝔊)
    (p : (uSubspace (K := K) (𝔊 := 𝔊) A) × FunctSpace ↥(Aᶜ) K Filter.cofinite) :
    (decPerpContinuousEquiv h𝔊 hA).symm p = p.1.1 + extendFunctSpace Aᶜ ((functSpaceFilterEquiv
      (inducedFilter_compl_eq_cofinite_of_mem_filterPerp h𝔊 hA)).symm p.2) := by
  change (decContinuousEquiv 𝔊 A).symm ((extendFunctSpaceContinuousEquivUSubspace A).symm p.1,
    _) = _
  rw [decContinuousEquiv_symm_apply]; congr 1
  exact congrArg Subtype.val ((extendFunctSpaceContinuousEquivUSubspace A).apply_symm_apply p.1)

/-- `Proposition \ref{dec}` (2): when `𝔊 ≤ Filter.cofinite` and `A ∈ filterPerp 𝔊`,
`FunctSpace G K 𝔊 ≃ₗ[K] uSubspace A × FunctSpace ↥(Aᶜ) K Filter.cofinite`. -/
noncomputable def decPerpLinearEquiv [Ring K] {𝔊 : Filter G} {A : Set G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (hA : A ∈ filterPerp 𝔊) :
    FunctSpace G K 𝔊 ≃ₗ[K]
      (uSubspace (K := K) (𝔊 := 𝔊) A) × FunctSpace ↥(Aᶜ) K Filter.cofinite :=
  (decPerpContinuousEquiv h𝔊 hA).toLinearEquiv

/-- `Proposition \ref{dec}` (2): zero-extension from `FunctSpace ↥(Aᶜ) K Filter.cofinite` into
`FunctSpace G K 𝔊` is a topological embedding (from a discrete space). -/
theorem isEmbedding_extendCofinite_of_mem_filterPerp [Ring K] {𝔊 : Filter G} {A : Set G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (hA : A ∈ filterPerp 𝔊) :
    Topology.IsEmbedding (fun f : FunctSpace ↥(Aᶜ) K Filter.cofinite ↦
      extendFunctSpace (G := G) (K := K) (𝔊 := 𝔊) Aᶜ ((functSpaceFilterEquiv
        (inducedFilter_compl_eq_cofinite_of_mem_filterPerp h𝔊 hA)).symm f)) :=
  (isEmbedding_extendFunctSpace Aᶜ).comp (functSpaceFilterEquiv
    (inducedFilter_compl_eq_cofinite_of_mem_filterPerp h𝔊 hA)).symm.toHomeomorph.isEmbedding

/-- `Proposition \ref{dec}` (2): `T(𝔊)` induces the discrete topology on `uSubspace Aᶜ`. -/
theorem discreteTopology_uSubspace_compl_of_mem_filterPerp [Ring K] {𝔊 : Filter G} {A : Set G}
    (hA : A ∈ filterPerp 𝔊) :
    DiscreteTopology (uSubspace (K := K) (𝔊 := 𝔊) Aᶜ) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have heq : ({0} : Set (uSubspace (K := K) (𝔊 := 𝔊) Aᶜ)) =
      (Subtype.val : uSubspace (K := K) (𝔊 := 𝔊) Aᶜ → FunctSpace G K 𝔊) ⁻¹'
        (uSubspace (K := K) (𝔊 := 𝔊) A : Set (FunctSpace G K 𝔊)) := by
    ext ⟨f, hf⟩; simp only [Set.mem_singleton_iff, Set.mem_preimage, SetLike.mem_coe,
      mem_uSubspace_iff, _root_.compl_compl, Subtype.ext_iff, Submodule.coe_zero] at hf ⊢
    refine ⟨fun h0 g _ ↦ by rw [h0]; simp, fun hfa ↦ ?_⟩
    ext g; by_cases hg : g ∈ A
    · exact mem_zeroSet_iff.mp (hf hg)
    · exact mem_zeroSet_iff.mp (hfa hg)
  rw [heq]; exact (isOpen_uSubspace_of_mem_filterPerp hA).preimage continuous_subtype_val

end DirectSumDecompositions

/-! ### Involution pairing and dual pairs (Section 5) -/

section Pairing

/-- `functSubmodule G K ⊥` equals `⊤` (all maps `G → K`). -/
@[simp] theorem functSubmodule_bot_eq_top (G K : Type*) [Ring K] :
    functSubmodule G K ⊥ = ⊤ := by ext f; simp
/-- `filterAdjoint ⊥ = Filter.cofinite`. -/
@[simp] theorem filterAdjoint_bot {G : Type*} [InvolutiveStar G] :
    filterAdjoint (⊥ : Filter G) = Filter.cofinite := by
  rw [filterAdjoint_apply, filterPerp_bot, filterStar_cofinite]
/-- `filterAdjoint Filter.cofinite = ⊥`. -/
@[simp] theorem filterAdjoint_cofinite {G : Type*} [InvolutiveStar G] :
    filterAdjoint (Filter.cofinite : Filter G) = ⊥ := by
  rw [filterAdjoint_apply, filterPerp_cofinite, filterStar_bot]

variable {G K : Type*}

/-- Finiteness condition for the pairing `⟨f, h⟩` on `G → K`. -/
def HasFinitePairing [Star G] [Zero K] (f h : G → K) : Prop :=
  (Function.support f ∩ (Star.star '' Function.support h)).Finite
/-- Function-level unfolding of `HasFinitePairing`. -/
theorem hasFinitePairing_def [Star G] [Zero K] :
    (HasFinitePairing : (G → K) → (G → K) → Prop) =
      fun f h ↦ (Function.support f ∩ (Star.star '' Function.support h)).Finite := by rfl
/-- Characterization of `HasFinitePairing`. -/
@[simp] theorem hasFinitePairing_iff [Star G] [Zero K] {f h : G → K} :
    HasFinitePairing f h ↔ (Function.support f ∩ (Star.star '' Function.support h)).Finite :=
  Iff.rfl
/-- Under `InvolutiveStar G`, `HasFinitePairing f h` via `zeroSet`s. -/
theorem hasFinitePairing_iff_compl_zeroSet [InvolutiveStar G] [Zero K] {f h : G → K} :
    HasFinitePairing f h ↔ (zeroSet f ∪ Star.star '' zeroSet h)ᶜ.Finite := by
  have himg : Star.star '' zeroSet h = (Star.star '' Function.support h)ᶜ := by
    rw [← star_preimage_eq_image, ← star_preimage_eq_image, ← Set.preimage_compl,
      ← zeroSet_compl_eq_support h, _root_.compl_compl]
  rw [hasFinitePairing_iff, ← zeroSet_compl_eq_support f, himg, Set.compl_union,
    _root_.compl_compl]
/-- Symmetry of `HasFinitePairing` under an involutive star. -/
theorem HasFinitePairing.symm [InvolutiveStar G] [Zero K] {f h : G → K}
    (hfh : HasFinitePairing f h) : HasFinitePairing h f := by
  rw [hasFinitePairing_iff] at hfh ⊢
  exact (hfh.image Star.star).subset fun x ⟨hx, y, hy, hyx⟩ ↦
    ⟨Star.star x, ⟨by simpa [← hyx] using hy, x, hx, rfl⟩, star_star x⟩
/-- `HasFinitePairing` is closed under addition in the left argument. -/
theorem hasFinitePairing_add_left [Star G] [AddZeroClass K] {f₁ f₂ h : G → K}
    (h₁ : HasFinitePairing f₁ h) (h₂ : HasFinitePairing f₂ h) : HasFinitePairing (f₁ + f₂) h :=
  (h₁.union h₂).subset ((Set.union_inter_distrib_right _ _ _).symm ▸
    Set.inter_subset_inter_left _ (Function.support_add f₁ f₂))
/-- `HasFinitePairing` is closed under addition in the right argument. -/
theorem hasFinitePairing_add_right [Star G] [AddZeroClass K] {f h₁ h₂ : G → K}
    (h1 : HasFinitePairing f h₁) (h2 : HasFinitePairing f h₂) : HasFinitePairing f (h₁ + h₂) := by
  refine (h1.union h2).subset ?_; rw [← Set.inter_union_distrib_left, ← Set.image_union]
  exact Set.inter_subset_inter_right _ (Set.image_mono (Function.support_add h₁ h₂))
/-- `HasFinitePairing` is preserved by left scalar multiplication in the left argument. -/
theorem hasFinitePairing_smul_left [Star G] [Ring K] {f h : G → K} (k : K)
    (hfh : HasFinitePairing f h) : HasFinitePairing (k • f) h :=
  hfh.subset (Set.inter_subset_inter_left _ fun _ hx ↦ right_ne_zero_of_mul hx)
/-- `HasFinitePairing` is preserved by right scalar multiplication in the right argument. -/
theorem hasFinitePairing_smul_right [Star G] [Ring K] {f h : G → K} (k : Kᵐᵒᵖ)
    (hfh : HasFinitePairing f h) : HasFinitePairing f (k • h) :=
  hfh.subset (Set.inter_subset_inter_right _ (Set.image_mono fun _ hx ↦
    left_ne_zero_of_mul (by simpa [MulOpposite.smul_eq_mul_unop] using hx)))

private theorem finSupp_mul_star [InvolutiveStar G] [MulZeroClass K] {f h : G → K}
    (hfh : HasFinitePairing f h) : Function.HasFiniteSupport (fun x ↦ f x * h (Star.star x)) :=
  hfh.subset fun x hx ↦
    ⟨left_ne_zero_of_mul hx, Star.star x, right_ne_zero_of_mul hx, star_star x⟩

/-- The formal pairing `⟨f, h⟩ = ∑ᶠ x : G, f x * h (Star.star x)` on `G → K`. -/
noncomputable def pairing [Star G] [AddCommMonoid K] [Mul K] (f h : G → K) : K :=
  ∑ᶠ x : G, f x * h (Star.star x)
/-- Function-level unfolding of `pairing`. -/
theorem pairing_def [Star G] [AddCommMonoid K] [Mul K] :
    (pairing : (G → K) → (G → K) → K) = fun f h ↦ ∑ᶠ x : G, f x * h (Star.star x) := by rfl
/-- Applied unfolding of `pairing`. -/
theorem pairing_apply [Star G] [AddCommMonoid K] [Mul K] (f h : G → K) :
    pairing f h = ∑ᶠ x : G, f x * h (Star.star x) := by rfl
/-- Evaluation of `pairing` at `(0, h)`. -/
@[simp] theorem pairing_zero_left [Star G] [NonUnitalNonAssocSemiring K] (h : G → K) :
    pairing (0 : G → K) h = 0 := by rw [pairing_apply]; simp
/-- Evaluation of `pairing` at `(f, 0)`. -/
@[simp] theorem pairing_zero_right [Star G] [NonUnitalNonAssocSemiring K] (f : G → K) :
    pairing f (0 : G → K) = 0 := by rw [pairing_apply]; simp
/-- Reindexing `pairing` by moving `star` to the first argument under `InvolutiveStar G`. -/
theorem pairing_eq_star_left [InvolutiveStar G] [AddCommMonoid K] [Mul K] (f h : G → K) :
    pairing f h = ∑ᶠ x : G, f (Star.star x) * h x := by
  rw [pairing_apply, ← finsum_comp_equiv (Equiv.Perm.star : G ≃ G)]
  exact finsum_congr fun x ↦ by simp
/-- Additivity of `pairing` in the left argument under finite pairing. -/
theorem pairing_add_left [InvolutiveStar G] [NonUnitalNonAssocSemiring K] {f₁ f₂ h : G → K}
    (h₁ : HasFinitePairing f₁ h) (h₂ : HasFinitePairing f₂ h) :
    pairing (f₁ + f₂) h = pairing f₁ h + pairing f₂ h := by
  simp only [pairing_apply, Pi.add_apply, add_mul]
  exact finsum_add_distrib (finSupp_mul_star h₁) (finSupp_mul_star h₂)
/-- Additivity of `pairing` in the right argument under finite pairing. -/
theorem pairing_add_right [InvolutiveStar G] [NonUnitalNonAssocSemiring K] {f h₁ h₂ : G → K}
    (h1 : HasFinitePairing f h₁) (h2 : HasFinitePairing f h₂) :
    pairing f (h₁ + h₂) = pairing f h₁ + pairing f h₂ := by
  simp only [pairing_apply, Pi.add_apply, mul_add]
  exact finsum_add_distrib (finSupp_mul_star h1) (finSupp_mul_star h2)
/-- Left `K`-linearity of `pairing` in the first argument under `HasFinitePairing`. -/
theorem pairing_smul_left [InvolutiveStar G] [Ring K] {f h : G → K} (hfh : HasFinitePairing f h)
    (k : K) : pairing (k • f) h = k * pairing f h := by
  simp only [pairing_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact (mul_finsum' _ k (finSupp_mul_star hfh)).symm
/-- Right `K`-linearity of `pairing` in the second argument under `HasFinitePairing`. -/
theorem pairing_smul_right [InvolutiveStar G] [Ring K] {f h : G → K} (hfh : HasFinitePairing f h)
    (k : Kᵐᵒᵖ) : pairing f (k • h) = pairing f h * k.unop := by
  simp only [pairing_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, ← mul_assoc]
  exact (finsum_mul' _ k.unop (finSupp_mul_star hfh)).symm
/-- Symmetry of `pairing` when `K` is commutative. -/
theorem pairing_symm [InvolutiveStar G] [CommSemiring K] (f h : G → K) :
    pairing f h = pairing h f := by
  rw [pairing_eq_star_left, pairing_apply]; exact finsum_congr fun x ↦ mul_comm _ _

/-- Any `f` with `zeroSet f ∈ 𝔊` and `h` with `zeroSet h ∈ filterAdjoint 𝔊` have finite
pairing. -/
theorem hasFinitePairing_of_mem_funct [InvolutiveStar G] [Zero K] {𝔊 : Filter G} {f h : G → K}
    (hf : zeroSet f ∈ 𝔊) (hh : zeroSet h ∈ filterAdjoint 𝔊) : HasFinitePairing f h := by
  rw [hasFinitePairing_iff_compl_zeroSet]
  simpa only [Set.union_comm] using (mem_filterAdjoint_iff.mp hh) (zeroSet f) hf
/-- Swapped version of `hasFinitePairing_of_mem_funct`. -/
theorem hasFinitePairing_of_mem_funct_adjoint [InvolutiveStar G] [Zero K] {𝔊 : Filter G}
    {f h : G → K} (hf : zeroSet f ∈ filterAdjoint 𝔊) (hh : zeroSet h ∈ 𝔊) :
    HasFinitePairing f h := (hasFinitePairing_of_mem_funct hh hf).symm

/-- Two subspaces `L₁, L₂ ⊆ (G → K)` form a dual pair (`main.tex:735-744`). -/
def IsDualPair [Star G] [Zero K] (L₁ L₂ : Set (G → K)) : Prop :=
  (∀ f ∈ L₁, ∀ h ∈ L₂, HasFinitePairing f h) ∧
    (∀ f : G → K, (∀ h ∈ L₂, HasFinitePairing f h) → f ∈ L₁) ∧
    (∀ h : G → K, (∀ f ∈ L₁, HasFinitePairing f h) → h ∈ L₂)
/-- Function-level unfolding of `IsDualPair`. -/
theorem isDualPair_def [Star G] [Zero K] :
    (IsDualPair : Set (G → K) → Set (G → K) → Prop) = fun L₁ L₂ ↦
      (∀ f ∈ L₁, ∀ h ∈ L₂, HasFinitePairing f h) ∧
      (∀ f : G → K, (∀ h ∈ L₂, HasFinitePairing f h) → f ∈ L₁) ∧
      (∀ h : G → K, (∀ f ∈ L₁, HasFinitePairing f h) → h ∈ L₂) := by rfl
/-- Characterization of `IsDualPair`. -/
theorem isDualPair_iff [Star G] [Zero K] {L₁ L₂ : Set (G → K)} :
    IsDualPair L₁ L₂ ↔ (∀ f ∈ L₁, ∀ h ∈ L₂, HasFinitePairing f h) ∧
      (∀ f : G → K, (∀ h ∈ L₂, HasFinitePairing f h) → f ∈ L₁) ∧
      (∀ h : G → K, (∀ f ∈ L₁, HasFinitePairing f h) → h ∈ L₂) := Iff.rfl
/-- Symmetry of `IsDualPair` under an involutive star. -/
theorem IsDualPair.symm [InvolutiveStar G] [Zero K] {L₁ L₂ : Set (G → K)}
    (h : IsDualPair L₁ L₂) : IsDualPair L₂ L₁ :=
  ⟨fun h' hh' f hf ↦ (h.1 f hf h' hh').symm, fun g hg ↦ h.2.2 g fun f hf ↦ (hg f hf).symm,
    fun f hf ↦ h.2.1 f fun g hg ↦ (hf g hg).symm⟩

private theorem hasFinitePairing_of_compl_indicator [InvolutiveStar G] [Ring K] [Nontrivial K]
    {𝔊 : Filter G} {f : G → K} (hf : ∀ h ∈ functSubmodule G K 𝔊, HasFinitePairing f h)
    {B : Set G} (hB : B ∈ 𝔊) : (Star.star '' zeroSet f ∪ B)ᶜ.Finite := by
  classical
  let hB_fun : G → K := fun g ↦ if g ∈ B then 0 else 1
  have hhB_mem : hB_fun ∈ functSubmodule G K 𝔊 :=
    mem_functSubmodule_iff.mpr (Filter.mem_of_superset hB fun g hg ↦ by simp [hB_fun, hg])
  have hzero : zeroSet hB_fun = B := by ext g; simp [hB_fun]
  simpa only [hzero, Set.union_comm] using
    hasFinitePairing_iff_compl_zeroSet.mp (hf _ hhB_mem).symm

/-- `Proposition \ref{hh}`: for any balanced filter `𝔊`,
`(functSubmodule G K (filterAdjoint 𝔊), functSubmodule G K 𝔊)` is a dual pair. -/
theorem isDualPair_filterAdjoint [InvolutiveStar G] [Ring K] [Nontrivial K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) :
    IsDualPair (functSubmodule G K (filterAdjoint 𝔊) : Set (G → K))
      (functSubmodule G K 𝔊 : Set (G → K)) := by
  refine ⟨fun f hf h hh ↦ hasFinitePairing_of_mem_funct_adjoint
    (mem_functSubmodule_iff.mp hf) (mem_functSubmodule_iff.mp hh), fun f hf ↦ ?_, fun h hh ↦ ?_⟩
  · rw [SetLike.mem_coe, mem_functSubmodule_iff, mem_filterAdjoint_iff]
    exact fun B hB ↦ hasFinitePairing_of_compl_indicator hf hB
  · rw [SetLike.mem_coe, mem_functSubmodule_iff, ← isBalanced_iff.mp h𝔊,
      ← filterAdjoint_filterAdjoint_eq_filterPerp_filterPerp, mem_filterAdjoint_iff]
    exact fun B hB ↦ hasFinitePairing_of_compl_indicator (fun f hf ↦ (hh f hf).symm) hB

/-- `Proposition \ref{hh}`, swapped order. -/
theorem isDualPair_filterAdjoint_symm [InvolutiveStar G] [Ring K] [Nontrivial K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) :
    IsDualPair (functSubmodule G K 𝔊 : Set (G → K))
      (functSubmodule G K (filterAdjoint 𝔊) : Set (G → K)) := (isDualPair_filterAdjoint h𝔊).symm

private theorem single_star_mem_functSubmodule [Star G] [Ring K] {𝔊 : Filter G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) [DecidableEq G] (g : G) :
    (Pi.single (Star.star g) (1 : K) : G → K) ∈ functSubmodule G K 𝔊 := by
  refine mem_functSubmodule_iff.mpr (h𝔊 ?_); rw [Filter.mem_cofinite, zeroSet_compl_eq_support]
  exact (Set.finite_singleton (Star.star g)).subset fun x hx ↦
    by_contra fun hne ↦ hx (Pi.single_eq_of_ne hne _)

/-- Left non-degeneracy of pairing against `functSubmodule G K 𝔊` when `𝔊 ≤ Filter.cofinite`. -/
theorem pairing_eq_zero_iff_left [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (f : G → K) :
    (∀ h ∈ functSubmodule G K 𝔊, pairing f h = 0) ↔ f = 0 := by
  classical
  refine ⟨fun hzero ↦ funext fun g ↦ ?_, fun hf h _ ↦ by rw [hf, pairing_zero_left]⟩
  have hpair := hzero _ (single_star_mem_functSubmodule h𝔊 g)
  rw [pairing_apply, finsum_eq_single _ g] at hpair
  · simpa using hpair
  · intro x hx; simp [show Star.star x ≠ Star.star g from fun heq ↦ hx (star_injective heq)]

/-- Right non-degeneracy of pairing against `functSubmodule G K 𝔊` when `𝔊 ≤ Filter.cofinite`. -/
theorem pairing_eq_zero_iff_right [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (h : G → K) :
    (∀ f ∈ functSubmodule G K 𝔊, pairing f h = 0) ↔ h = 0 := by
  classical
  refine ⟨fun hzero ↦ funext fun g ↦ ?_, fun hh f _ ↦ by rw [hh, pairing_zero_right]⟩
  have hpair := hzero _ (single_star_mem_functSubmodule h𝔊 g)
  rw [pairing_apply, finsum_eq_single _ (Star.star g)] at hpair
  · simpa using hpair
  · intro x hx; simp [hx]

/-- Endpoint dual pairs `(K{Cof G}, Map(G, K))` and `(Map(G, K), K{Cof G})` in the Section 5
pairing diagram. -/
theorem isDualPair_cofinite_univ [InvolutiveStar G] [Ring K] [Nontrivial K] :
    IsDualPair (functSubmodule G K Filter.cofinite : Set (G → K)) Set.univ ∧
      IsDualPair Set.univ (functSubmodule G K Filter.cofinite : Set (G → K)) := by
  have h1 := isDualPair_filterAdjoint (G := G) (K := K) isBalanced_bot
  rw [filterAdjoint_bot, functSubmodule_bot_eq_top] at h1
  change IsDualPair (functSubmodule G K Filter.cofinite : Set (G → K)) Set.univ at h1
  exact ⟨h1, h1.symm⟩

/-- Monotonic submodule chains in the Section 5 pairing diagram (`main.tex:779-786`) for
balanced filters `𝔊₂ ≤ 𝔊₁` (i.e. `𝔊₁ ⊆ 𝔊₂`). -/
theorem functSubmodule_mono_chain [InvolutiveStar G] [Ring K] {𝔊₁ 𝔊₂ : Filter G}
    (h₁ : IsBalanced 𝔊₁) (h12 : 𝔊₂ ≤ 𝔊₁) :
    (functSubmodule G K Filter.cofinite ≤ functSubmodule G K 𝔊₁ ∧
      functSubmodule G K 𝔊₁ ≤ functSubmodule G K 𝔊₂ ∧ functSubmodule G K 𝔊₂ ≤ ⊤) ∧
    (functSubmodule G K Filter.cofinite ≤ functSubmodule G K (filterAdjoint 𝔊₂) ∧
      functSubmodule G K (filterAdjoint 𝔊₂) ≤ functSubmodule G K (filterAdjoint 𝔊₁) ∧
      functSubmodule G K (filterAdjoint 𝔊₁) ≤ ⊤) :=
  ⟨⟨functSubmodule_anti h₁.le_cofinite, functSubmodule_anti h12, le_top⟩,
    ⟨functSubmodule_anti (by
        rw [filterAdjoint_eq_filterPerp_filterStar]; exact filterPerp_le_cofinite _),
      functSubmodule_anti (filterAdjoint_anti h12), le_top⟩⟩

/-- Commuting Section 5 pairing diagram (`main.tex:779-786`): packages all four vertical dual
pairs, horizontal inclusion chains, and pairing compatibility across inclusions. -/
theorem pairing_diagram_compatible [InvolutiveStar G] [Ring K] [Nontrivial K] {𝔊₁ 𝔊₂ : Filter G}
    (h₁ : IsBalanced 𝔊₁) (h₂ : IsBalanced 𝔊₂) (h12 : 𝔊₂ ≤ 𝔊₁) :
    IsDualPair (functSubmodule G K Filter.cofinite : Set (G → K)) Set.univ ∧
    IsDualPair (functSubmodule G K 𝔊₁ : Set (G → K))
      (functSubmodule G K (filterAdjoint 𝔊₁) : Set (G → K)) ∧
    IsDualPair (functSubmodule G K 𝔊₂ : Set (G → K))
      (functSubmodule G K (filterAdjoint 𝔊₂) : Set (G → K)) ∧
    IsDualPair Set.univ (functSubmodule G K Filter.cofinite : Set (G → K)) ∧
    (functSubmodule G K Filter.cofinite ≤ functSubmodule G K 𝔊₁ ∧
      functSubmodule G K 𝔊₁ ≤ functSubmodule G K 𝔊₂ ∧ functSubmodule G K 𝔊₂ ≤ ⊤) ∧
    (functSubmodule G K Filter.cofinite ≤ functSubmodule G K (filterAdjoint 𝔊₂) ∧
      functSubmodule G K (filterAdjoint 𝔊₂) ≤ functSubmodule G K (filterAdjoint 𝔊₁) ∧
      functSubmodule G K (filterAdjoint 𝔊₁) ≤ ⊤) ∧
    (∀ (f : G → K) (hf : f ∈ functSubmodule G K 𝔊₁)
        (h : G → K) (hh : h ∈ functSubmodule G K (filterAdjoint 𝔊₂)),
      HasFinitePairing f h ∧
      pairing (Submodule.inclusion (functSubmodule_anti h12) ⟨f, hf⟩ : G → K) h =
        pairing f (Submodule.inclusion (functSubmodule_anti (filterAdjoint_anti h12))
          ⟨h, hh⟩ : G → K)) := by
  obtain ⟨hd_left, hd_right⟩ := isDualPair_cofinite_univ (G := G) (K := K)
  obtain ⟨htop, hbot⟩ := functSubmodule_mono_chain (G := G) (K := K) h₁ h12
  exact ⟨hd_left, isDualPair_filterAdjoint_symm h₁, isDualPair_filterAdjoint_symm h₂, hd_right,
    htop, hbot, fun f hf h hh ↦
      ⟨(isDualPair_filterAdjoint_symm (G := G) (K := K) h₁).1 f hf h (hbot.2.1 hh), rfl⟩⟩

end Pairing

end Papers.arxiv_1907_00404

end

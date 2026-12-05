module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   S. Ramkumar, C. Ganesa Moorthy, "Urysohn Lemmas in Topological Vector Spaces",
   arXiv:1902.08591v1, https://arxiv.org/abs/1902.08591. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Preliminaries for Urysohn Lemmas in Topological Vector Spaces

This module formalizes the foundational definitions and basic structural properties for convex
separation and Urysohn-type lemmas on subsets of real topological vector spaces, using the subspace
topology on `A : Set X`, `C(A, ℝ)` for continuous real-valued functions on `A`, and zero-extension
`subspaceExtend A f : X → ℝ` to bridge to Mathlib's `ConvexOn` and `QuasiconvexOn`.

## Main declarations

* Subspace extension and convex/quasiconvex function bridges:
  * `Papers.arxiv_1902_08591.subspaceExtend`, `Papers.arxiv_1902_08591.subspaceExtend_def`,
    `Papers.arxiv_1902_08591.subspaceExtend_apply`,
    `Papers.arxiv_1902_08591.subspaceExtend_apply_coe`,
    `Papers.arxiv_1902_08591.subspaceExtend_of_notMem`
  * `Papers.arxiv_1902_08591.convexOn_subspaceExtend_congr`,
    `Papers.arxiv_1902_08591.quasiconvexOn_subspaceExtend_congr`
  * `Papers.arxiv_1902_08591.convexOn_subspaceExtend_iff`,
    `Papers.arxiv_1902_08591.quasiconvexOn_iff_convex_lt`,
    `Papers.arxiv_1902_08591.quasiconvexOn_subspaceExtend_iff`,
    `Papers.arxiv_1902_08591.quasiconvexOn_subspaceExtend_iff_lt`
* Locally convex subsets and neighborhood bases:
  * `Papers.arxiv_1902_08591.IsLocallyConvexSubset`,
    `Papers.arxiv_1902_08591.isLocallyConvexSubset_def`,
    `Papers.arxiv_1902_08591.isLocallyConvexSubset_iff`,
    `Papers.arxiv_1902_08591.isLocallyConvexSubset_univ_iff`,
    `Papers.arxiv_1902_08591.isLocallyConvexSubset_of_convex`,
    `Papers.arxiv_1902_08591.hasBasis_isOpen_convex_of_convex`,
    `Papers.arxiv_1902_08591.exists_symmetric_convex_open_nhds_zero`
* Convex regularity, convex normality, and (quasi)convex complete regularity:
  * `Papers.arxiv_1902_08591.IsConvexRegular`, `Papers.arxiv_1902_08591.isConvexRegular_def`,
    `Papers.arxiv_1902_08591.isConvexRegular_iff`,
    `Papers.arxiv_1902_08591.IsConvexRegular.isLocallyConvexSubset`,
    `Papers.arxiv_1902_08591.isConvexRegular_of_convex`
  * `Papers.arxiv_1902_08591.IsConvexNormal`, `Papers.arxiv_1902_08591.isConvexNormal_def`,
    `Papers.arxiv_1902_08591.isConvexNormal_iff`,
    `Papers.arxiv_1902_08591.IsConvexNormal.isLocallyConvexSubset`,
    `Papers.arxiv_1902_08591.IsConvexNormal.isConvexRegular`
  * `Papers.arxiv_1902_08591.IsConvexCompletelyRegular`,
    `Papers.arxiv_1902_08591.isConvexCompletelyRegular_def`,
    `Papers.arxiv_1902_08591.isConvexCompletelyRegular_iff`,
    `Papers.arxiv_1902_08591.IsConvexCompletelyRegular.convex`,
    `Papers.arxiv_1902_08591.IsConvexCompletelyRegular.isQuasiconvexCompletelyRegular`
  * `Papers.arxiv_1902_08591.IsQuasiconvexCompletelyRegular`,
    `Papers.arxiv_1902_08591.isQuasiconvexCompletelyRegular_def`,
    `Papers.arxiv_1902_08591.isQuasiconvexCompletelyRegular_iff`,
    `Papers.arxiv_1902_08591.IsQuasiconvexCompletelyRegular.convex`,
    `Papers.arxiv_1902_08591.IsQuasiconvexCompletelyRegular.isConvexRegular`
* Benchmark witnesses on `EuclideanSpace ℝ (Fin 2)`:
  * `Papers.arxiv_1902_08591.isConvexRegular_unitSquare`,
    `Papers.arxiv_1902_08591.not_isLocallyConvexSubset_axes`

## Source correspondence

Formalizes Definitions 1–3, 5, and 6 of `main.tex` (`arXiv:1902.08591v1`, `lines 26–55`):
* Definition 1 (`lines 26–29`): `Papers.arxiv_1902_08591.IsLocallyConvexSubset`,
  `Papers.arxiv_1902_08591.isLocallyConvexSubset_univ_iff`,
  `Papers.arxiv_1902_08591.isLocallyConvexSubset_of_convex`.
* Definition 2 (`lines 30–33`): `Papers.arxiv_1902_08591.IsConvexRegular`,
  `Papers.arxiv_1902_08591.isConvexRegular_of_convex`.
* Definition 3 (`lines 34–37`): `Papers.arxiv_1902_08591.IsConvexNormal`,
  `Papers.arxiv_1902_08591.IsConvexNormal.isConvexRegular`.
* Definition 5 (`lines 46–52`): `Papers.arxiv_1902_08591.convexOn_subspaceExtend_iff`,
  `Papers.arxiv_1902_08591.quasiconvexOn_iff_convex_lt`,
  `Papers.arxiv_1902_08591.quasiconvexOn_subspaceExtend_iff`,
  `Papers.arxiv_1902_08591.quasiconvexOn_subspaceExtend_iff_lt`.
* Definition 6 (`lines 53–55`): `Papers.arxiv_1902_08591.IsConvexCompletelyRegular`,
  `Papers.arxiv_1902_08591.IsQuasiconvexCompletelyRegular`,
  `Papers.arxiv_1902_08591.IsConvexCompletelyRegular.isQuasiconvexCompletelyRegular`,
  `Papers.arxiv_1902_08591.IsQuasiconvexCompletelyRegular.isConvexRegular`.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_1902_08591

section SubspaceExtend

variable {X : Type*}

/-- Extension of a real-valued function on `A : Set X` to `X`, taking `0` outside `A`. -/
noncomputable def subspaceExtend (A : Set X) (f : A → ℝ) : X → ℝ :=
  Function.extend Subtype.val f 0

/-- Definitional unfolding of `Papers.arxiv_1902_08591.subspaceExtend`. -/
theorem subspaceExtend_def (A : Set X) (f : A → ℝ) :
    subspaceExtend A f = Function.extend Subtype.val f 0 := by
  rfl

/-- Evaluation of `subspaceExtend A f` at a point `x ∈ A`. -/
@[simp, grind =]
theorem subspaceExtend_apply {A : Set X} (f : A → ℝ) {x : X} (hx : x ∈ A) :
    subspaceExtend A f x = f ⟨x, hx⟩ := by
  exact Subtype.val_injective.extend_apply f 0 ⟨x, hx⟩

/-- Evaluation of `subspaceExtend A f` on a subtype element `x : A`. -/
theorem subspaceExtend_apply_coe {A : Set X} (f : A → ℝ) (x : A) :
    subspaceExtend A f x.1 = f x := by
  exact Subtype.val_injective.extend_apply f 0 x

/-- `subspaceExtend A f` vanishes outside `A`. -/
@[simp]
theorem subspaceExtend_of_notMem {A : Set X} (f : A → ℝ) {x : X} (hx : x ∉ A) :
    subspaceExtend A f x = 0 := by
  exact Function.extend_apply' (f := Subtype.val) f (0 : X → ℝ) x (by simpa using hx)

private lemma sep_subspaceExtend_le_eq_image {A : Set X} (f : A → ℝ) (r : ℝ) :
    {x ∈ A | subspaceExtend A f x ≤ r} = Subtype.val '' {x : A | f x ≤ r} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨hx, hfx⟩ ↦ ⟨hx, by simpa [subspaceExtend_apply f hx] using hfx⟩,
    fun ⟨hx, hfx⟩ ↦ ⟨hx, by simpa [subspaceExtend_apply f hx] using hfx⟩⟩

private lemma sep_subspaceExtend_lt_eq_image {A : Set X} (f : A → ℝ) (r : ℝ) :
    {x ∈ A | subspaceExtend A f x < r} = Subtype.val '' {x : A | f x < r} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨hx, hfx⟩ ↦ ⟨hx, by simpa [subspaceExtend_apply f hx] using hfx⟩,
    fun ⟨hx, hfx⟩ ↦ ⟨hx, by simpa [subspaceExtend_apply f hx] using hfx⟩⟩

end SubspaceExtend

section ConvexBridges

variable {X : Type*} [AddCommMonoid X] [Module ℝ X]

/-- Congruence for `ConvexOn` of `subspaceExtend A f` against an ambient function `g : X → ℝ`
agreeing with `f` on `A`. -/
theorem convexOn_subspaceExtend_congr {A : Set X} {f : A → ℝ} {g : X → ℝ}
    (h : ∀ x : A, f x = g x.1) :
    ConvexOn ℝ A (subspaceExtend A f) ↔ ConvexOn ℝ A g := by
  have heq : Set.EqOn (subspaceExtend A f) g A := fun x hx ↦ by
    rw [subspaceExtend_apply f hx, h ⟨x, hx⟩]
  exact ⟨fun hf ↦ hf.congr heq, fun hg ↦ hg.congr heq.symm⟩

/-- Congruence for `QuasiconvexOn` of `subspaceExtend A f` against an ambient function
`g : X → ℝ` agreeing with `f` on `A`. -/
theorem quasiconvexOn_subspaceExtend_congr {A : Set X} {f : A → ℝ} {g : X → ℝ}
    (h : ∀ x : A, f x = g x.1) :
    QuasiconvexOn ℝ A (subspaceExtend A f) ↔ QuasiconvexOn ℝ A g := by
  have hset : ∀ r : ℝ, {x ∈ A | subspaceExtend A f x ≤ r} = {x ∈ A | g x ≤ r} := fun r ↦ by
    ext x
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro hx
    rw [subspaceExtend_apply f hx, h ⟨x, hx⟩]
  exact ⟨fun hf r ↦ hset r ▸ hf r, fun hg r ↦ hset r ▸ hg r⟩

/-- Characterization of `ConvexOn` for `subspaceExtend A f` in terms of the single-parameter
convexity inequality on `A`. -/
theorem convexOn_subspaceExtend_iff {A : Set X} (f : A → ℝ) :
    ConvexOn ℝ A (subspaceExtend A f) ↔
      Convex ℝ A ∧
        ∀ (x y : A) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
          ∀ hxy : t • x.1 + (1 - t) • y.1 ∈ A,
            f ⟨t • x.1 + (1 - t) • y.1, hxy⟩ ≤ t * f x + (1 - t) * f y := by
  refine ⟨fun hf ↦ ⟨hf.1, fun x y t ht hxy ↦ ?_⟩,
    fun ⟨hA, h⟩ ↦ ⟨hA, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · have hineq := hf.2 x.2 y.2 ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
    simpa only [subspaceExtend_apply f hxy, subspaceExtend_apply_coe, smul_eq_mul] using hineq
  · have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    subst hb_eq
    have ha_le : a ≤ 1 := by linarith
    have hxy : a • x + (1 - a) • y ∈ A := hA hx hy ha hb hab
    simpa only [subspaceExtend_apply f hxy, subspaceExtend_apply f hx, subspaceExtend_apply f hy,
      smul_eq_mul] using h ⟨x, hx⟩ ⟨y, hy⟩ ⟨ha, ha_le⟩ hxy

/-- A real-valued function on `A : Set X` is quasiconvex iff every strict sublevel set
`{x ∈ A | g x < r}` is convex. -/
theorem quasiconvexOn_iff_convex_lt {A : Set X} {g : X → ℝ} :
    QuasiconvexOn ℝ A g ↔ ∀ r : ℝ, Convex ℝ {x ∈ A | g x < r} := by
  refine ⟨fun hg r ↦ hg.convex_lt r, fun h r ↦ ?_⟩
  have hsub : {x ∈ A | g x ≤ r} = ⋂ n : ℕ, {x ∈ A | g x < r + 1 / (n + 1 : ℝ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun ⟨hxA, hgx⟩ n ↦ ⟨hxA, hgx.trans_lt (lt_add_of_pos_right r (by positivity))⟩,
      fun hn ↦ ⟨(hn 0).1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩⟩
    obtain ⟨n, hn_lt⟩ := exists_nat_one_div_lt hε
    exact ((hn n).2.trans (add_lt_add_right hn_lt r)).le
  rw [hsub]
  exact convex_iInter fun n ↦ h (r + 1 / (n + 1 : ℝ))

/-- Characterization of quasiconvexity for `subspaceExtend A f` via sublevel sets in `A`. -/
theorem quasiconvexOn_subspaceExtend_iff {A : Set X} (f : A → ℝ) :
    QuasiconvexOn ℝ A (subspaceExtend A f) ↔
      ∀ r : ℝ, Convex ℝ (Subtype.val '' {x : A | f x ≤ r}) := by
  refine forall_congr' fun r ↦ ?_
  rw [sep_subspaceExtend_le_eq_image]

/-- Characterization of quasiconvexity for `subspaceExtend A f` via strict sublevel sets
in `A`. -/
theorem quasiconvexOn_subspaceExtend_iff_lt {A : Set X} (f : A → ℝ) :
    QuasiconvexOn ℝ A (subspaceExtend A f) ↔
      ∀ r : ℝ, Convex ℝ (Subtype.val '' {x : A | f x < r}) := by
  rw [quasiconvexOn_iff_convex_lt]
  refine forall_congr' fun r ↦ ?_
  rw [sep_subspaceExtend_lt_eq_image]

end ConvexBridges

section LocallyConvexSubset

variable {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]

/-- A subset `A` of a real topological module is *locally convex* if every point `x : A` admits a
neighborhood basis in `A` consisting of subsets whose images in `X` are convex. -/
def IsLocallyConvexSubset (A : Set X) : Prop :=
  ∀ x : A, (𝓝 x).HasBasis (fun U : Set A ↦ U ∈ 𝓝 x ∧ Convex ℝ (Subtype.val '' U)) id

/-- Definitional unfolding of `Papers.arxiv_1902_08591.IsLocallyConvexSubset`. -/
theorem isLocallyConvexSubset_def (A : Set X) :
    IsLocallyConvexSubset A =
      (∀ x : A, (𝓝 x).HasBasis (fun U : Set A ↦ U ∈ 𝓝 x ∧ Convex ℝ (Subtype.val '' U)) id) := by
  rfl

/-- Neighborhood characterization of `Papers.arxiv_1902_08591.IsLocallyConvexSubset`. -/
theorem isLocallyConvexSubset_iff {A : Set X} :
    IsLocallyConvexSubset A ↔
      ∀ (x : A) (U : Set A), U ∈ 𝓝 x →
        ∃ V : Set A, V ∈ 𝓝 x ∧ Convex ℝ (Subtype.val '' V) ∧ V ⊆ U := by
  rw [isLocallyConvexSubset_def]
  exact forall_congr' fun _ ↦ Filter.hasBasis_self

end LocallyConvexSubset

section ConvexLocallyConvex

/-- Every convex subset of a real `LocallyConvexSpace` is a locally convex subset. -/
theorem isLocallyConvexSubset_of_convex {X : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] [LocallyConvexSpace ℝ X] {A : Set X} (hA : Convex ℝ A) :
    IsLocallyConvexSubset A := by
  rw [isLocallyConvexSubset_iff]
  intro x U hU
  obtain ⟨t, ht_nhds, ht_sub⟩ := (mem_nhds_subtype A x U).mp hU
  obtain ⟨t', ⟨ht'_nhds, ht'_conv⟩, ht'_sub⟩ :=
    (LocallyConvexSpace.convex_basis (𝕜 := ℝ) x.1).mem_iff.mp ht_nhds
  refine ⟨(↑) ⁻¹' t', continuousAt_subtype_val.preimage_mem_nhds ht'_nhds, ?_,
    (Set.preimage_mono ht'_sub).trans ht_sub⟩
  rw [Subtype.image_preimage_coe]
  exact hA.inter ht'_conv

/-- In a locally convex real topological vector space, every point of a convex subset `A` has a
neighborhood basis in `A` consisting of open convex subsets of `A`. -/
theorem hasBasis_isOpen_convex_of_convex {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousConstSMul ℝ X]
    [LocallyConvexSpace ℝ X] {A : Set X} (hA : Convex ℝ A) (x : A) :
    (𝓝 x).HasBasis (fun U : Set A ↦ IsOpen U ∧ Convex ℝ (Subtype.val '' U) ∧ x ∈ U) id := by
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨V, ⟨hV_open, _, hxV⟩, hVU⟩ ↦
    mem_of_superset (hV_open.mem_nhds hxV) hVU⟩⟩
  obtain ⟨t, ht_nhds, ht_sub⟩ := (mem_nhds_subtype A x U).mp hU
  obtain ⟨t', ⟨ht'_nhds, ht'_conv⟩, ht'_sub⟩ :=
    (LocallyConvexSpace.convex_basis (𝕜 := ℝ) x.1).mem_iff.mp ht_nhds
  refine ⟨(↑) ⁻¹' interior t', ⟨isOpen_interior.preimage continuous_subtype_val, ?_,
    mem_interior_iff_mem_nhds.mpr ht'_nhds⟩,
    (Set.preimage_mono (interior_subset.trans ht'_sub)).trans ht_sub⟩
  rw [Subtype.image_preimage_coe]
  exact hA.inter ht'_conv.interior

end ConvexLocallyConvex

/-- `Set.univ` is a locally convex subset iff the ambient space is a `LocallyConvexSpace`. -/
theorem isLocallyConvexSubset_univ_iff {X : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] :
    IsLocallyConvexSubset (Set.univ : Set X) ↔ LocallyConvexSpace ℝ X := by
  refine ⟨fun h ↦ (locallyConvexSpace_iff_exists_convex_subset ℝ X).mpr fun x U hU ↦ ?_,
    fun _ ↦ isLocallyConvexSubset_of_convex convex_univ⟩
  let x' : (Set.univ : Set X) := ⟨x, Set.mem_univ x⟩
  have hpre : (↑) ⁻¹' U ∈ 𝓝 x' := continuousAt_subtype_val.preimage_mem_nhds hU
  obtain ⟨V, hV_nhds, hV_conv, hVU⟩ := isLocallyConvexSubset_iff.mp h x' ((↑) ⁻¹' U) hpre
  obtain ⟨t, ht_nhds, ht_sub⟩ := (mem_nhds_subtype (Set.univ : Set X) x' V).mp hV_nhds
  refine ⟨(↑) '' V, Filter.mem_of_superset ht_nhds ?_, hV_conv, Set.image_subset_iff.mpr hVU⟩
  simpa [Subtype.image_preimage_coe] using Set.image_mono (f := Subtype.val) ht_sub

/-- In a locally convex real topological vector space, every neighborhood `U` of `0` contains a
symmetric, convex, open neighborhood `V` of `0` satisfying `V + V + V ⊆ U`. -/
theorem exists_symmetric_convex_open_nhds_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousConstSMul ℝ X]
    [LocallyConvexSpace ℝ X] {U : Set X} (hU : U ∈ 𝓝 (0 : X)) :
    ∃ V : Set X, IsOpen V ∧ Convex ℝ V ∧ -V = V ∧ (0 : X) ∈ V ∧ V + V + V ⊆ U := by
  have hadd : ∀ W ∈ 𝓝 (0 : X), ∃ W' ∈ 𝓝 (0 : X), W' + W' ⊆ W := by
    intro W hW
    have hmem : (fun p : X × X ↦ p.1 + p.2) ⁻¹' W ∈ 𝓝 ((0 : X), (0 : X)) :=
      (continuous_add.continuousAt (x := (0, 0))).preimage_mem_nhds (by simpa using hW)
    rw [nhds_prod_eq] at hmem
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hmem
    refine ⟨A ∩ B, Filter.inter_mem hA hB, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hAB (Set.mk_mem_prod ha.1 hb.2)
  obtain ⟨W₁, hW₁_nhds, hW₁_sub⟩ := hadd U hU
  obtain ⟨W₂, hW₂_nhds, hW₂_sub⟩ := hadd W₁ hW₁_nhds
  obtain ⟨V₀, ⟨hV₀_zero, hV₀_open, hV₀_conv⟩, hV₀_sub⟩ :=
    (LocallyConvexSpace.convex_open_basis_zero ℝ X).mem_iff.mp
      (Filter.inter_mem hW₁_nhds hW₂_nhds)
  refine ⟨V₀ ∩ -V₀, hV₀_open.inter hV₀_open.neg, hV₀_conv.inter hV₀_conv.neg, ?_,
    ⟨hV₀_zero, by simpa using hV₀_zero⟩, ?_⟩
  · ext z
    simp [Set.mem_neg, and_comm]
  · have hV₁ : V₀ ∩ -V₀ ⊆ W₁ := Set.inter_subset_left.trans (hV₀_sub.trans Set.inter_subset_left)
    have hV₂ : V₀ ∩ -V₀ ⊆ W₂ := Set.inter_subset_left.trans (hV₀_sub.trans Set.inter_subset_right)
    exact (Set.add_subset_add (Set.add_subset_add hV₂ hV₂) hV₁).trans
      ((Set.add_subset_add hW₂_sub Subset.rfl).trans hW₁_sub)

section ConvexRegular

variable {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]

/-- A subset `A` of a real topological module is *convex regular* if it is locally convex and
every point `x : A` and open convex neighborhood `B` of `x` in `A` admit an open convex
neighborhood `C` of `x` in `A` with `closure C ⊆ B`. -/
def IsConvexRegular (A : Set X) : Prop :=
  IsLocallyConvexSubset A ∧
    ∀ (x : A) (B : Set A), IsOpen B → Convex ℝ (Subtype.val '' B) → x ∈ B →
      ∃ C : Set A, IsOpen C ∧ Convex ℝ (Subtype.val '' C) ∧ x ∈ C ∧ closure C ⊆ B

/-- Definitional unfolding of `Papers.arxiv_1902_08591.IsConvexRegular`. -/
theorem isConvexRegular_def (A : Set X) :
    IsConvexRegular A =
      (IsLocallyConvexSubset A ∧
        ∀ (x : A) (B : Set A), IsOpen B → Convex ℝ (Subtype.val '' B) → x ∈ B →
          ∃ C : Set A, IsOpen C ∧ Convex ℝ (Subtype.val '' C) ∧ x ∈ C ∧ closure C ⊆ B) := by
  rfl

/-- Characterization of `Papers.arxiv_1902_08591.IsConvexRegular`. -/
theorem isConvexRegular_iff {A : Set X} :
    IsConvexRegular A ↔
      IsLocallyConvexSubset A ∧
        ∀ (x : A) (B : Set A), IsOpen B → Convex ℝ (Subtype.val '' B) → x ∈ B →
          ∃ C : Set A, IsOpen C ∧ Convex ℝ (Subtype.val '' C) ∧ x ∈ C ∧ closure C ⊆ B := by
  rfl

/-- Every convex regular subset is a locally convex subset. -/
theorem IsConvexRegular.isLocallyConvexSubset {A : Set X} (hA : IsConvexRegular A) :
    IsLocallyConvexSubset A := by
  exact hA.1

end ConvexRegular

/-- Every convex subset of a locally convex real topological vector space is convex regular. -/
theorem isConvexRegular_of_convex {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousConstSMul ℝ X]
    [LocallyConvexSpace ℝ X] {A : Set X} (hA : Convex ℝ A) :
    IsConvexRegular A := by
  refine ⟨isLocallyConvexSubset_of_convex hA, fun x B hB_open _ hxB ↦ ?_⟩
  obtain ⟨W, hW_nhds, hWB⟩ := (mem_nhds_subtype A x B).mp (hB_open.mem_nhds hxB)
  have hW₀ : (fun y : X ↦ x.1 + y) ⁻¹' W ∈ 𝓝 (0 : X) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hW_nhds)
  obtain ⟨V, hV_open, hV_conv, hV_symm, hV_zero, hVVV⟩ :=
    exists_symmetric_convex_open_nhds_zero hW₀
  let S : Set X := (x.1 + ·) '' V
  have hS_open : IsOpen S := (isOpenMap_add_left x.1) V hV_open
  refine ⟨(↑) ⁻¹' S, hS_open.preimage continuous_subtype_val, ?_, ⟨0, hV_zero, by simp⟩, ?_⟩
  · rw [Subtype.image_preimage_coe]
    exact hA.inter (hV_conv.translate x.1)
  · intro y hy_cl
    apply hWB
    have hyS : y.1 ∈ closure S :=
      (closure_mono (Set.image_preimage_subset Subtype.val S))
        (image_closure_subset_closure_image continuous_subtype_val ⟨y, hy_cl, rfl⟩)
    obtain ⟨z, hz_nhds, hzS⟩ := mem_closure_iff.mp hyS ((y.1 + ·) '' V)
      ((isOpenMap_add_left y.1) V hV_open) ⟨0, hV_zero, by simp⟩
    obtain ⟨v, hv, hzv⟩ := hz_nhds
    obtain ⟨v', hv', hzv'⟩ := hzS
    have hneg_v : -v ∈ V := by
      have hmem : -v ∈ -V := Set.neg_mem_neg.mpr hv
      rwa [hV_symm] at hmem
    have hsum : v' + -v + 0 ∈ V + V + V :=
      Set.add_mem_add (Set.add_mem_add hv' hneg_v) hV_zero
    have hy_eq : x.1 + (v' + -v + 0) = y.1 := by
      have hzz : y.1 + v = x.1 + v' := hzv.trans hzv'.symm
      calc
        x.1 + (v' + -v + 0) = x.1 + v' - v := by simp [add_assoc, sub_eq_add_neg]
        _ = (y.1 + v) - v := by rw [← hzz]
        _ = y.1 := add_sub_cancel_right y.1 v
    change y.1 ∈ W
    rw [← hy_eq]
    exact hVVV hsum

section ConvexNormal

variable {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]

/-- A subset `A` of a real topological module is *convex normal* if it is locally convex and
every nonempty closed subset `A₀` of `A` and open convex superset `B` of `A₀` in `A` admit an open
convex subset `C` of `A` with `A₀ ⊆ C` and `closure C ⊆ B`. -/
def IsConvexNormal (A : Set X) : Prop :=
  IsLocallyConvexSubset A ∧
    ∀ (A₀ B : Set A), A₀.Nonempty → IsClosed A₀ → IsOpen B → Convex ℝ (Subtype.val '' B) →
      A₀ ⊆ B → ∃ C : Set A, IsOpen C ∧ Convex ℝ (Subtype.val '' C) ∧ A₀ ⊆ C ∧ closure C ⊆ B

/-- Definitional unfolding of `Papers.arxiv_1902_08591.IsConvexNormal`. -/
theorem isConvexNormal_def (A : Set X) :
    IsConvexNormal A =
      (IsLocallyConvexSubset A ∧
        ∀ (A₀ B : Set A), A₀.Nonempty → IsClosed A₀ → IsOpen B → Convex ℝ (Subtype.val '' B) →
          A₀ ⊆ B →
            ∃ C : Set A, IsOpen C ∧ Convex ℝ (Subtype.val '' C) ∧ A₀ ⊆ C ∧ closure C ⊆ B) := by
  rfl

/-- Characterization of `Papers.arxiv_1902_08591.IsConvexNormal`. -/
theorem isConvexNormal_iff {A : Set X} :
    IsConvexNormal A ↔
      IsLocallyConvexSubset A ∧
        ∀ (A₀ B : Set A), A₀.Nonempty → IsClosed A₀ → IsOpen B → Convex ℝ (Subtype.val '' B) →
          A₀ ⊆ B →
            ∃ C : Set A, IsOpen C ∧ Convex ℝ (Subtype.val '' C) ∧ A₀ ⊆ C ∧ closure C ⊆ B := by
  rfl

/-- Every convex normal subset is a locally convex subset. -/
theorem IsConvexNormal.isLocallyConvexSubset {A : Set X} (hA : IsConvexNormal A) :
    IsLocallyConvexSubset A := by
  exact hA.1

/-- Every $T_1$ convex normal subset is convex regular. -/
theorem IsConvexNormal.isConvexRegular {A : Set X} [T1Space A] (hA : IsConvexNormal A) :
    IsConvexRegular A := by
  refine ⟨hA.isLocallyConvexSubset, fun x B hB_open hB_conv hxB ↦ ?_⟩
  obtain ⟨C, hC_open, hC_conv, hxC, hC_cl⟩ := hA.2 {x} B (Set.singleton_nonempty x)
    isClosed_singleton hB_open hB_conv (Set.singleton_subset_iff.mpr hxB)
  exact ⟨C, hC_open, hC_conv, Set.singleton_subset_iff.mp hxC, hC_cl⟩

end ConvexNormal

section ConvexCompletelyRegular

variable {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]

/-- A convex subset `A` of a real topological module is *convex completely regular* if every
point `x : A` and open convex neighborhood `B` of `x` in `A` can be separated from `Bᶜ` by a
continuous function `f : C(A, ℝ)` valued in `[0, 1]` whose extension `subspaceExtend A f` is
convex on `A`. -/
def IsConvexCompletelyRegular (A : Set X) : Prop :=
  Convex ℝ A ∧
    ∀ (x : A) (B : Set A), IsOpen B → Convex ℝ (Subtype.val '' B) → x ∈ B →
      ∃ f : C(A, ℝ), f x = 0 ∧ Set.EqOn f 1 Bᶜ ∧
        (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) ∧ ConvexOn ℝ A (subspaceExtend A f)

/-- Definitional unfolding of `Papers.arxiv_1902_08591.IsConvexCompletelyRegular`. -/
theorem isConvexCompletelyRegular_def (A : Set X) :
    IsConvexCompletelyRegular A =
      (Convex ℝ A ∧
        ∀ (x : A) (B : Set A), IsOpen B → Convex ℝ (Subtype.val '' B) → x ∈ B →
          ∃ f : C(A, ℝ), f x = 0 ∧ Set.EqOn f 1 Bᶜ ∧
            (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) ∧ ConvexOn ℝ A (subspaceExtend A f)) := by
  rfl

/-- Characterization of `Papers.arxiv_1902_08591.IsConvexCompletelyRegular`. -/
theorem isConvexCompletelyRegular_iff {A : Set X} :
    IsConvexCompletelyRegular A ↔
      Convex ℝ A ∧
        ∀ (x : A) (B : Set A), IsOpen B → Convex ℝ (Subtype.val '' B) → x ∈ B →
          ∃ f : C(A, ℝ), f x = 0 ∧ Set.EqOn f 1 Bᶜ ∧
            (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) ∧ ConvexOn ℝ A (subspaceExtend A f) := by
  rfl

/-- Every convex completely regular subset is convex. -/
theorem IsConvexCompletelyRegular.convex {A : Set X} (hA : IsConvexCompletelyRegular A) :
    Convex ℝ A := by
  exact hA.1

/-- A convex subset `A` of a real topological module is *quasiconvex completely regular* if every
point `x : A` and open convex neighborhood `B` of `x` in `A` can be separated from `Bᶜ` by a
continuous function `f : C(A, ℝ)` valued in `[0, 1]` whose extension `subspaceExtend A f` is
quasiconvex on `A`. -/
def IsQuasiconvexCompletelyRegular (A : Set X) : Prop :=
  Convex ℝ A ∧
    ∀ (x : A) (B : Set A), IsOpen B → Convex ℝ (Subtype.val '' B) → x ∈ B →
      ∃ f : C(A, ℝ), f x = 0 ∧ Set.EqOn f 1 Bᶜ ∧
        (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) ∧ QuasiconvexOn ℝ A (subspaceExtend A f)

/-- Definitional unfolding of `Papers.arxiv_1902_08591.IsQuasiconvexCompletelyRegular`. -/
theorem isQuasiconvexCompletelyRegular_def (A : Set X) :
    IsQuasiconvexCompletelyRegular A =
      (Convex ℝ A ∧
        ∀ (x : A) (B : Set A), IsOpen B → Convex ℝ (Subtype.val '' B) → x ∈ B →
          ∃ f : C(A, ℝ), f x = 0 ∧ Set.EqOn f 1 Bᶜ ∧
            (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) ∧ QuasiconvexOn ℝ A (subspaceExtend A f)) := by
  rfl

/-- Characterization of `Papers.arxiv_1902_08591.IsQuasiconvexCompletelyRegular`. -/
theorem isQuasiconvexCompletelyRegular_iff {A : Set X} :
    IsQuasiconvexCompletelyRegular A ↔
      Convex ℝ A ∧
        ∀ (x : A) (B : Set A), IsOpen B → Convex ℝ (Subtype.val '' B) → x ∈ B →
          ∃ f : C(A, ℝ), f x = 0 ∧ Set.EqOn f 1 Bᶜ ∧
            (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) ∧ QuasiconvexOn ℝ A (subspaceExtend A f) := by
  rfl

/-- Every quasiconvex completely regular subset is convex. -/
theorem IsQuasiconvexCompletelyRegular.convex {A : Set X} (hA : IsQuasiconvexCompletelyRegular A) :
    Convex ℝ A := by
  exact hA.1

/-- Every convex completely regular subset is quasiconvex completely regular. -/
theorem IsConvexCompletelyRegular.isQuasiconvexCompletelyRegular {A : Set X}
    (hA : IsConvexCompletelyRegular A) :
    IsQuasiconvexCompletelyRegular A := by
  refine ⟨hA.1, fun x B hB_open hB_conv hxB ↦ ?_⟩
  obtain ⟨f, hfx, hfc, hf_icc, hf_conv⟩ := hA.2 x B hB_open hB_conv hxB
  exact ⟨f, hfx, hfc, hf_icc, hf_conv.quasiconvexOn⟩

/-- Every locally convex, quasiconvex completely regular subset is convex regular. -/
theorem IsQuasiconvexCompletelyRegular.isConvexRegular {A : Set X}
    (hA : IsQuasiconvexCompletelyRegular A) (hA_loc : IsLocallyConvexSubset A) :
    IsConvexRegular A := by
  refine ⟨hA_loc, fun x B hB_open hB_conv hxB ↦ ?_⟩
  obtain ⟨f, hfx, hfc, _, hf_qc⟩ := hA.2 x B hB_open hB_conv hxB
  let C : Set A := {y : A | f y < 1 / 2}
  refine ⟨C, isOpen_Iio.preimage f.continuous,
    (quasiconvexOn_subspaceExtend_iff_lt f).mp hf_qc (1 / 2), ?_, ?_⟩
  · change f x < 1 / 2
    rw [hfx]
    norm_num
  · have hD_closed : IsClosed {y : A | f y ≤ 1 / 2} := isClosed_Iic.preimage f.continuous
    have hCD : C ⊆ {y : A | f y ≤ 1 / 2} := fun _ hy ↦ le_of_lt (show f _ < 1 / 2 from hy)
    refine (closure_minimal hCD hD_closed).trans fun y hy ↦ ?_
    by_contra hyB
    have hy1 : f y = 1 := hfc hyB
    have hy_le : f y ≤ 1 / 2 := hy
    linarith

end ConvexCompletelyRegular

section Witnesses

/-- The closed square `[-1, 1]^2` in `ℝ^2` is convex regular (and hence locally convex). -/
theorem isConvexRegular_unitSquare :
    IsConvexRegular {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} := by
    intro x hx y hy a b ha hb hab i
    simpa using (convex_Icc (-1 : ℝ) 1) (hx i) (hy i) ha hb hab
  exact isConvexRegular_of_convex hconv

/-- The union of the coordinate axes in `ℝ^2` is not a locally convex subset. -/
theorem not_isLocallyConvexSubset_axes :
    ¬ IsLocallyConvexSubset {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∨ x 1 = 0} := by
  intro hloc
  let axes : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0 ∨ x 1 = 0}
  let x₀ : axes := ⟨0, Or.inl rfl⟩
  obtain ⟨V, hV_nhds, hV_conv, _⟩ := isLocallyConvexSubset_iff.mp hloc x₀ Set.univ Filter.univ_mem
  obtain ⟨W, hW_nhds, hWV⟩ := (mem_nhds_subtype axes x₀ V).mp hV_nhds
  obtain ⟨r, hr, hballW⟩ := Metric.mem_nhds_iff.mp hW_nhds
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  let p : EuclideanSpace ℝ (Fin 2) := !₂[δ, 0]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[0, δ]
  have hp_mem : p ∈ axes := Or.inr (by simp [p])
  have hq_mem : q ∈ axes := Or.inl (by simp [q])
  have hp_ball : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [EuclideanSpace.ball_zero_eq r hr.le]
    change ∑ i : Fin 2, p i ^ 2 < r ^ 2
    simp only [Fin.sum_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one, δ]
    nlinarith
  have hq_ball : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [EuclideanSpace.ball_zero_eq r hr.le]
    change ∑ i : Fin 2, q i ^ 2 < r ^ 2
    simp only [Fin.sum_univ_two, q, Matrix.cons_val_zero, Matrix.cons_val_one, δ]
    nlinarith
  have hpV : p ∈ Subtype.val '' V := ⟨⟨p, hp_mem⟩, hWV (hballW hp_ball), rfl⟩
  have hqV : q ∈ Subtype.val '' V := ⟨⟨q, hq_mem⟩, hWV (hballW hq_ball), rfl⟩
  have hmV : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ Subtype.val '' V :=
    hV_conv hpV hqV (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨⟨m, hm_axes⟩, _, hm_eq⟩ := hmV
  change m = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q at hm_eq
  rw [hm_eq] at hm_axes
  rcases hm_axes with hm0 | hm1
  · simp [p, q] at hm0
    linarith
  · simp [p, q] at hm1
    linarith

end Witnesses

end Papers.arxiv_1902_08591

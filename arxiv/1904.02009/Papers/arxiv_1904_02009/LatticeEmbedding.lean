module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ramkumar, C. Ganesa Moorthy,
   "Hausdorffness of General Compactifications", arXiv:1904.02009,
   https://arxiv.org/abs/1904.02009, DOI: https://doi.org/10.28924/APJM/6-7. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactification.Poset
public import PaperLib.Topology.Compactification.StoneCechChar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1904_02009.HausdorffPartitions

/-!
# Embedding Compactification Semilattices into Complete Lattices

This module formalizes Section 4 (*Embedding into Lattices*) of S. Ramkumar and C. Ganesa Moorthy,
*Hausdorffness of General Compactifications* (`arXiv:1904.02009`), under standard Lean axioms.

For any topological space $X$, we define the subset `locallyCompactPoints X` of points admitting a
compact neighborhood in $X$, show that `locallyCompactPoints X` is open in $X$ and locally compact
when $X$ is regular, and deduce that when `locallyCompactPoints X` is dense in $X$, its image in
any Hausdorff compactification (and in particular in $\beta X$) is dense and open. Restricting
Hausdorff compactifications along any dense subspace $Y \subseteq X$ yields an order-embedding
`compactificationClassRestrict` from `CompactificationClass X` into `CompactificationClass Y` that
preserves arbitrary nonempty least upper bounds (and hence `sSup` and binary joins `⊔` when
$Y = \mathrm{locallyCompactPoints}\ X$), yielding `theorem_4_1`. We also formalize the partition
intersection formula `partitionJoin` for binary joins of Stone--Čech quotient compactifications
and the Euclidean unit-disk example.

## Main declarations

- `locallyCompactPoints`, `locallyCompactPoints_def`, `mem_locallyCompactPoints_iff`,
  `isOpen_locallyCompactPoints`, `locallyCompactSpace_locallyCompactPoints`,
  `dense_image_locallyCompactPoints`, `dense_stoneCechUnit_image_locallyCompactPoints`,
  `isOpen_image_locallyCompactPoints`, `isOpen_stoneCechUnit_image_locallyCompactPoints`: locally
  compact points of a space, openness, local compactness, and open dense images in Hausdorff
  compactifications.
- `isHausdorffCompactification_restrictDense`, `restrictHausdorffCompactification`,
  `restrictHausdorffCompactification_emb`, `restrictHausdorffCompactification_le_iff`,
  `compactificationClassRestrict`, `compactificationClassRestrict_mk`: restriction of Hausdorff
  compactifications along a dense subspace and order-embedding of compactification posets.
- `isLUB_compactificationClassRestrict`, `compactificationClassRestrict_sSup`,
  `compactificationClassRestrict_sup`: preservation of arbitrary nonempty suprema and binary joins.
- `partitionJoin`, `partitionJoin_def`, `mem_partitionJoin_iff`, `isPartition_partitionJoin`,
  `partitionSetoid_partitionJoin_iff`, `isHausdorffCompactification_partitionJoin`: partition
  intersection characterization of binary joins of Stone--Čech quotient compactifications.
- `theorem_4_1`: order- and join-preserving embedding of $\mathcal{K}(X)$ into the complete
  lattice $\mathcal{K}(Y)$ when $Y = \mathrm{locallyCompactPoints}\ X$ is dense in $X$.
- `PuncturedUnitDisk`, `mem_locallyCompactPoints_puncturedUnitDisk_iff`,
  `dense_locallyCompactPoints_puncturedUnitDisk`, `nonempty_puncturedUnitDisk`,
  `not_locallyCompactSpace_puncturedUnitDisk`, `nonempty_embedding_puncturedUnitDisk`:
  Euclidean unit-disk example with dense locally compact interior.

## Source correspondence

- `main.tex`, Section 4 (*Embedding into Lattices*):
  - Locally compact points and openness in $\beta X$: `locallyCompactPoints`,
    `isOpen_locallyCompactPoints`, `locallyCompactSpace_locallyCompactPoints`,
    `dense_image_locallyCompactPoints`, `dense_stoneCechUnit_image_locallyCompactPoints`,
    `isOpen_image_locallyCompactPoints`, `isOpen_stoneCechUnit_image_locallyCompactPoints`.
  - Restriction and join preservation: `isHausdorffCompactification_restrictDense`,
    `restrictHausdorffCompactification`, `restrictHausdorffCompactification_le_iff`,
    `compactificationClassRestrict`, `isLUB_compactificationClassRestrict`,
    `compactificationClassRestrict_sSup`, `compactificationClassRestrict_sup`.
  - Partition intersection join formula: `partitionJoin`, `isPartition_partitionJoin`,
    `partitionSetoid_partitionJoin_iff`, `isHausdorffCompactification_partitionJoin`.
  - Theorem 4.1: `theorem_4_1`.
  - Unit-disk example: `PuncturedUnitDisk`, `mem_locallyCompactPoints_puncturedUnitDisk_iff`,
    `dense_locallyCompactPoints_puncturedUnitDisk`, `nonempty_puncturedUnitDisk`,
    `not_locallyCompactSpace_puncturedUnitDisk`, `nonempty_embedding_puncturedUnitDisk`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1904_02009

open Filter Function Set Topology

universe u v

/-! ### 1. Locally compact points of a topological space -/

section LocallyCompactPoints

/-- The set of locally compact points of a topological space $X$, consisting of all points that
admit a compact neighborhood in $X$. -/
def locallyCompactPoints (X : Type u) [TopologicalSpace X] : Set X :=
  {x : X | ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x}

/-- Definitional equality for `locallyCompactPoints`. -/
theorem locallyCompactPoints_def (X : Type u) [TopologicalSpace X] :
    locallyCompactPoints X = {x : X | ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x} :=
  rfl

/-- Characterization of membership in `locallyCompactPoints X`. -/
@[simp, grind =]
theorem mem_locallyCompactPoints_iff {X : Type u} [TopologicalSpace X] {x : X} :
    x ∈ locallyCompactPoints X ↔ ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x :=
  Iff.rfl

/-- The subset `locallyCompactPoints X` is open in $X$. -/
theorem isOpen_locallyCompactPoints {X : Type u} [TopologicalSpace X] :
    IsOpen (locallyCompactPoints X) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨K, hK_compact, hK_nhds⟩
  obtain ⟨U, hUK, hU_open, hxU⟩ := mem_nhds_iff.mp hK_nhds
  exact mem_of_superset (hU_open.mem_nhds hxU) fun z hzU ↦
    ⟨K, hK_compact, mem_of_superset (hU_open.mem_nhds hzU) hUK⟩

/-- In a regular space $X$, the subspace `locallyCompactPoints X` is locally compact. -/
instance locallyCompactSpace_locallyCompactPoints {X : Type u} [TopologicalSpace X]
    [RegularSpace X] : LocallyCompactSpace (locallyCompactPoints X) := by
  refine LocallyCompactSpace.mk fun x n hn ↦ ?_
  obtain ⟨K, hK_compact, hK_nhds⟩ := x.2
  rw [nhds_induced, mem_comap] at hn
  obtain ⟨W, hW_nhds, hW_sub⟩ := hn
  have hKWY : K ∩ W ∩ locallyCompactPoints X ∈ 𝓝 x.1 :=
    Filter.inter_mem (Filter.inter_mem hK_nhds hW_nhds) (isOpen_locallyCompactPoints.mem_nhds x.2)
  obtain ⟨F, ⟨hF_nhds, hF_closed⟩, hF_sub⟩ := (closed_nhds_basis x.1).mem_iff.mp hKWY
  have hFK : F ⊆ K := fun z hz ↦ (hF_sub hz).1.1
  have hFW : F ⊆ W := fun z hz ↦ (hF_sub hz).1.2
  have hFY : F ⊆ locallyCompactPoints X := fun z hz ↦ (hF_sub hz).2
  have hF_compact : IsCompact F := hK_compact.of_isClosed_subset hF_closed hFK
  have hF_nhds' : Subtype.val ⁻¹' F ∈ 𝓝 x := by
    rw [nhds_induced]
    exact preimage_mem_comap hF_nhds
  refine ⟨Subtype.val ⁻¹' F, hF_nhds',
    fun z hz ↦ hW_sub (hFW hz), IsInducing.subtypeVal.isCompact_iff.mpr ?_⟩
  have himg : (Subtype.val : locallyCompactPoints X → X) '' (Subtype.val ⁻¹' F) = F :=
    Subtype.coe_image_of_subset hFY
  rwa [himg]

/-- If `locallyCompactPoints X` is dense in $X$ and $\iota : X \to Z$ is a Hausdorff
compactification, then $\iota(\mathrm{locallyCompactPoints}\ X)$ is dense in $Z$. -/
theorem dense_image_locallyCompactPoints {X : Type u} {Z : Type v}
    [TopologicalSpace X] [TopologicalSpace Z] {ι : X → Z}
    (hι : TopologicalSpace.IsHausdorffCompactification ι)
    (hY : Dense (locallyCompactPoints X)) :
    Dense (ι '' locallyCompactPoints X) := by
  rw [dense_iff_closure_eq, ← closure_image_closure hι.continuous,
    hY.closure_eq, Set.image_univ, hι.denseRange.closure_range]

/-- If `locallyCompactPoints X` is dense in a Tychonoff space $X$, then its image under
`stoneCechUnit` is dense in `StoneCech X`. -/
theorem dense_stoneCechUnit_image_locallyCompactPoints {X : Type u} [TopologicalSpace X]
    [T35Space X] (hY : Dense (locallyCompactPoints X)) :
    Dense (stoneCechUnit '' locallyCompactPoints X) :=
  dense_image_locallyCompactPoints TopologicalSpace.isHausdorffCompactification_stoneCechUnit hY

/-- If `locallyCompactPoints X` is dense in $X$ and $\iota : X \to Z$ is a Hausdorff
compactification, then $\iota(\mathrm{locallyCompactPoints}\ X)$ is open in $Z$. -/
theorem isOpen_image_locallyCompactPoints {X : Type u} {Z : Type v}
    [TopologicalSpace X] [TopologicalSpace Z] {ι : X → Z}
    (hι : TopologicalSpace.IsHausdorffCompactification ι)
    (hY : Dense (locallyCompactPoints X)) :
    IsOpen (ι '' locallyCompactPoints X) := by
  have := hι.t2Space
  have := hι.t35Space
  let e : locallyCompactPoints X ≃ₜ (ι '' locallyCompactPoints X) :=
    hι.isEmbedding.homeomorphImage (locallyCompactPoints X)
  have : WeaklyLocallyCompactSpace (ι '' locallyCompactPoints X) :=
    e.symm.isClosedEmbedding.weaklyLocallyCompactSpace
  exact TopologicalSpace.isOpen_of_dense_of_weaklyLocallyCompactSpace
    (dense_image_locallyCompactPoints hι hY)

/-- If `locallyCompactPoints X` is dense in a Tychonoff space $X$, then its image under
`stoneCechUnit` is open in `StoneCech X`. -/
theorem isOpen_stoneCechUnit_image_locallyCompactPoints {X : Type u} [TopologicalSpace X]
    [T35Space X] (hY : Dense (locallyCompactPoints X)) :
    IsOpen (stoneCechUnit '' locallyCompactPoints X) :=
  isOpen_image_locallyCompactPoints TopologicalSpace.isHausdorffCompactification_stoneCechUnit hY

end LocallyCompactPoints

/-! ### 2. Restriction of compactifications along a dense subspace -/

section DenseRestriction

/-- Restricting a Hausdorff compactification $\iota : X \to Z$ along a dense subspace
$Y \subseteq X$ produces a Hausdorff compactification of $Y$. -/
theorem isHausdorffCompactification_restrictDense {X : Type u} {Z : Type v}
    [TopologicalSpace X] [TopologicalSpace Z] {ι : X → Z}
    (hι : TopologicalSpace.IsHausdorffCompactification ι) {Y : Set X} (hY : Dense Y) :
    TopologicalSpace.IsHausdorffCompactification (ι ∘ (Subtype.val : Y → X)) := by
  have := hι.compactSpace
  have := hι.t2Space
  have hval : DenseRange (Subtype.val : Y → X) := fun x ↦ by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    exact hY x
  exact ⟨inferInstance, inferInstance,
    { toIsInducing := hι.isEmbedding.isInducing.comp IsEmbedding.subtypeVal.isInducing
      dense := hι.denseRange.comp hval hι.continuous
      injective := hι.injective.comp Subtype.val_injective }⟩

/-- Restriction of a bundled Hausdorff compactification of $X$ along a dense subspace
$Y \subseteq X$. -/
def restrictHausdorffCompactification {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : Dense Y)
    (C : TopologicalSpace.HausdorffCompactification X) :
    TopologicalSpace.HausdorffCompactification Y :=
  ⟨C, C.emb ∘ Subtype.val,
    (isHausdorffCompactification_restrictDense
      C.isHausdorffCompactification_emb hY).isDenseEmbedding⟩

/-- The canonical embedding of `restrictHausdorffCompactification hY C` is `C.emb ∘ Subtype.val`. -/
@[simp]
theorem restrictHausdorffCompactification_emb {X : Type u} [TopologicalSpace X] {Y : Set X}
    (hY : Dense Y) (C : TopologicalSpace.HausdorffCompactification X) :
    (restrictHausdorffCompactification hY C).emb = C.emb ∘ Subtype.val :=
  rfl

/-- Evaluation of `(restrictHausdorffCompactification hY C).emb` at a point of `Y`. -/
@[simp, grind =]
theorem restrictHausdorffCompactification_emb_apply {X : Type u} [TopologicalSpace X] {Y : Set X}
    (hY : Dense Y) (C : TopologicalSpace.HausdorffCompactification X) (y : Y) :
    (restrictHausdorffCompactification hY C).emb y = C.emb y.1 :=
  rfl

/-- Restriction of Hausdorff compactifications along a dense subspace $Y \subseteq X$ preserves
and reflects the dominance preorder. -/
theorem restrictHausdorffCompactification_le_iff {X : Type u} [TopologicalSpace X] {Y : Set X}
    (hY : Dense Y) {C₁ C₂ : TopologicalSpace.HausdorffCompactification X} :
    restrictHausdorffCompactification hY C₁ ≤
      restrictHausdorffCompactification hY C₂ ↔ C₁ ≤ C₂ := by
  refine ⟨fun ⟨f⟩ ↦ ⟨⟨⟨f, f.continuous⟩, fun x ↦ ?_⟩⟩,
    fun ⟨f⟩ ↦ ⟨⟨⟨f, f.continuous⟩, fun y ↦ f.map_emb y.1⟩⟩⟩
  have := C₁.t2Space
  have hfun : (fun z : X ↦ f (C₂.emb z)) = C₁.emb :=
    (f.continuous.comp C₂.continuous_emb).ext_on hY C₁.continuous_emb
      fun z hzY ↦ f.map_emb ⟨z, hzY⟩
  exact congrFun hfun x

/-- Order-embedding `CompactificationClass X ↪o CompactificationClass Y` induced by restricting
Hausdorff compactifications along a dense subspace $Y \subseteq X$. -/
noncomputable def compactificationClassRestrict {X : Type u} [TopologicalSpace X] {Y : Set X}
    (hY : Dense Y) :
    TopologicalSpace.CompactificationClass X ↪o TopologicalSpace.CompactificationClass Y where
  toFun c := TopologicalSpace.CompactificationClass.mk
    (restrictHausdorffCompactification hY c.out)
  inj' c₁ c₂ h := by
    have hle : ∀ {a b : TopologicalSpace.CompactificationClass X},
        TopologicalSpace.CompactificationClass.mk (restrictHausdorffCompactification hY a.out) ≤
          TopologicalSpace.CompactificationClass.mk
            (restrictHausdorffCompactification hY b.out) →
        a ≤ b := fun {a b} hab ↦ by
      rw [TopologicalSpace.CompactificationClass.mk_le_mk_iff,
        ← TopologicalSpace.HausdorffCompactification.le_iff_nonempty_hom,
        restrictHausdorffCompactification_le_iff hY,
        TopologicalSpace.CompactificationClass.out_le_out_iff] at hab
      exact hab
    exact le_antisymm (hle h.le) (hle h.symm.le)
  map_rel_iff' {c₁ c₂} := by
    change TopologicalSpace.CompactificationClass.mk
        (restrictHausdorffCompactification hY c₁.out) ≤
      TopologicalSpace.CompactificationClass.mk
        (restrictHausdorffCompactification hY c₂.out) ↔ c₁ ≤ c₂
    rw [TopologicalSpace.CompactificationClass.mk_le_mk_iff,
      ← TopologicalSpace.HausdorffCompactification.le_iff_nonempty_hom,
      restrictHausdorffCompactification_le_iff hY,
      TopologicalSpace.CompactificationClass.out_le_out_iff]

/-- Action of `compactificationClassRestrict hY` on equivalence classes `mk C`. -/
@[simp]
theorem compactificationClassRestrict_mk {X : Type u} [TopologicalSpace X] {Y : Set X}
    (hY : Dense Y) (C : TopologicalSpace.HausdorffCompactification X) :
    compactificationClassRestrict hY (TopologicalSpace.CompactificationClass.mk C) =
      TopologicalSpace.CompactificationClass.mk (restrictHausdorffCompactification hY C) := by
  change TopologicalSpace.CompactificationClass.mk
      (restrictHausdorffCompactification hY (TopologicalSpace.CompactificationClass.mk C).out) =
    TopologicalSpace.CompactificationClass.mk (restrictHausdorffCompactification hY C)
  rw [TopologicalSpace.CompactificationClass.mk_eq_mk_iff,
    ← TopologicalSpace.HausdorffCompactification.le_antisymm_iff_nonempty_equiv,
    restrictHausdorffCompactification_le_iff hY,
    restrictHausdorffCompactification_le_iff hY,
    TopologicalSpace.HausdorffCompactification.le_antisymm_iff_nonempty_equiv]
  exact TopologicalSpace.CompactificationClass.nonempty_equiv_out C

end DenseRestriction

/-! ### 3. Preservation of arbitrary nonempty suprema and binary joins -/

section JoinPreservation

private lemma nonempty_equiv_restrict_piSup {X : Type u} [TopologicalSpace X] {Y : Set X}
    (hY : Dense Y) {ι : Type u} [Nonempty ι]
    (F : ι → TopologicalSpace.HausdorffCompactification X) :
    Nonempty ((restrictHausdorffCompactification hY (.piSup F)).Equiv
      (.piSup fun i ↦ restrictHausdorffCompactification hY (F i))) := by
  let G : ι → TopologicalSpace.HausdorffCompactification Y :=
    fun i ↦ restrictHausdorffCompactification hY (F i)
  have hrangeG : (Set.range (TopologicalSpace.HausdorffCompactification.piDiagonal G) :
      Set (∀ i, F i)) =
      TopologicalSpace.HausdorffCompactification.piDiagonal F '' Y := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.1, y.2, rfl⟩
    · rintro ⟨x, hxY, rfl⟩
      exact ⟨⟨x, hxY⟩, rfl⟩
  have hcl : closure (Set.range (TopologicalSpace.HausdorffCompactification.piDiagonal F)) =
      (closure (Set.range (TopologicalSpace.HausdorffCompactification.piDiagonal G)) :
        Set (∀ i, F i)) := by
    rw [hrangeG,
      ← closure_image_closure (TopologicalSpace.HausdorffCompactification.continuous_piDiagonal F),
      hY.closure_eq, Set.image_univ]
  exact ⟨⟨Homeomorph.setCongr hcl, fun _ ↦ Subtype.ext rfl⟩⟩

/-- Restricting along a dense subspace $Y \subseteq X$ preserves least upper bounds of all
nonempty subsets of `CompactificationClass X`. -/
theorem isLUB_compactificationClassRestrict {X : Type u} [TopologicalSpace X] {Y : Set X}
    (hY : Dense Y) {S : Set (TopologicalSpace.CompactificationClass X)} (hS : S.Nonempty)
    {c : TopologicalSpace.CompactificationClass X} (hc : IsLUB S c) :
    IsLUB (compactificationClassRestrict hY '' S) (compactificationClassRestrict hY c) := by
  have : Nonempty S := hS.to_subtype
  have : Nonempty (Shrink.{u} S) := ⟨equivShrink S ⟨hS.some, hS.some_mem⟩⟩
  let F : Shrink.{u} S → TopologicalSpace.HausdorffCompactification X :=
    fun j ↦ ((equivShrink S).symm j).1.out
  have hrange : (Set.range fun j : Shrink.{u} S ↦
      TopologicalSpace.CompactificationClass.mk (F j)) = S := by
    ext d
    simp only [F, mem_range, TopologicalSpace.CompactificationClass.mk_out]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ ((equivShrink S).symm j).2,
      fun hd ↦ ⟨equivShrink S ⟨d, hd⟩, by simp⟩⟩
  have hsup : IsLUB S (TopologicalSpace.CompactificationClass.mk (.piSup F)) := by
    simpa only [hrange] using TopologicalSpace.CompactificationClass.isLUB_range_mk_piSup F
  obtain rfl : c = TopologicalSpace.CompactificationClass.mk (.piSup F) := hc.unique hsup
  let G : Shrink.{u} S → TopologicalSpace.HausdorffCompactification Y :=
    fun j ↦ restrictHausdorffCompactification hY (F j)
  have hrangeG : (Set.range fun j : Shrink.{u} S ↦
      TopologicalSpace.CompactificationClass.mk (G j)) = compactificationClassRestrict hY '' S := by
    ext d
    simp only [G, mem_range, mem_image]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨TopologicalSpace.CompactificationClass.mk (F j),
        hrange ▸ ⟨j, rfl⟩, compactificationClassRestrict_mk hY (F j)⟩
    · rintro ⟨c', hc', rfl⟩
      obtain ⟨j, rfl⟩ := hrange ▸ hc'
      exact ⟨j, (compactificationClassRestrict_mk hY (F j)).symm⟩
  have hsupG : IsLUB (compactificationClassRestrict hY '' S)
      (TopologicalSpace.CompactificationClass.mk (.piSup G)) := by
    simpa only [hrangeG] using TopologicalSpace.CompactificationClass.isLUB_range_mk_piSup G
  have heq : compactificationClassRestrict hY
      (TopologicalSpace.CompactificationClass.mk (.piSup F)) =
      TopologicalSpace.CompactificationClass.mk (.piSup G) := by
    rw [compactificationClassRestrict_mk, TopologicalSpace.CompactificationClass.mk_eq_mk_iff]
    exact nonempty_equiv_restrict_piSup hY F
  rwa [heq]

/-- On a Tychonoff space $X$ whose locally compact points are dense,
`compactificationClassRestrict` preserves `sSup` of every nonempty set. -/
theorem compactificationClassRestrict_sSup {X : Type u} [TopologicalSpace X] [T35Space X]
    (hY : Dense (locallyCompactPoints X))
    {S : Set (TopologicalSpace.CompactificationClass X)} (hS : S.Nonempty)
    {c : TopologicalSpace.CompactificationClass X} (hc : IsLUB S c) :
    compactificationClassRestrict hY c = sSup (compactificationClassRestrict hY '' S) :=
  (isLUB_compactificationClassRestrict hY hS hc).sSup_eq.symm

/-- On a Tychonoff space $X$ whose locally compact points are dense,
`compactificationClassRestrict` preserves binary least upper bounds as `⊔`. -/
theorem compactificationClassRestrict_sup {X : Type u} [TopologicalSpace X] [T35Space X]
    (hY : Dense (locallyCompactPoints X))
    {a b c : TopologicalSpace.CompactificationClass X} (hc : IsLUB {a, b} c) :
    compactificationClassRestrict hY c =
      compactificationClassRestrict hY a ⊔ compactificationClassRestrict hY b := by
  have hlub := isLUB_compactificationClassRestrict hY ⟨a, Set.mem_insert a {b}⟩ hc
  rw [Set.image_pair] at hlub
  exact hlub.unique isLUB_pair

end JoinPreservation

/-! ### 4. Partition intersection formula and Theorem 4.1 -/

section PartitionJoinAndMainTheorem

/-- The common refinement `{A ∩ B | A ∈ π₁, B ∈ π₂} \ {∅}` of two set partitions `π₁` and `π₂`
of `Y`. -/
def partitionJoin {Y : Type v} (π₁ π₂ : Set (Set Y)) : Set (Set Y) :=
  {S : Set Y | ∃ A ∈ π₁, ∃ B ∈ π₂, S = A ∩ B} \ {∅}

/-- Definitional equality for `partitionJoin`. -/
theorem partitionJoin_def {Y : Type v} (π₁ π₂ : Set (Set Y)) :
    partitionJoin π₁ π₂ = {S : Set Y | ∃ A ∈ π₁, ∃ B ∈ π₂, S = A ∩ B} \ {∅} :=
  rfl

/-- Characterization of membership in `partitionJoin π₁ π₂`. -/
@[simp, grind =]
theorem mem_partitionJoin_iff {Y : Type v} {π₁ π₂ : Set (Set Y)} {S : Set Y} :
    S ∈ partitionJoin π₁ π₂ ↔ (∃ A ∈ π₁, ∃ B ∈ π₂, S = A ∩ B) ∧ S ≠ ∅ :=
  Iff.rfl

/-- The common refinement `partitionJoin π₁ π₂` of two partitions is a partition. -/
theorem isPartition_partitionJoin {Y : Type v} {π₁ π₂ : Set (Set Y)}
    (hπ₁ : Setoid.IsPartition π₁) (hπ₂ : Setoid.IsPartition π₂) :
    Setoid.IsPartition (partitionJoin π₁ π₂) := by
  refine ⟨fun h ↦ (mem_partitionJoin_iff.mp h).2 rfl, fun y ↦ ?_⟩
  obtain ⟨A, ⟨hA, hyA⟩, hA_uniq⟩ := hπ₁.2 y
  obtain ⟨B, ⟨hB, hyB⟩, hB_uniq⟩ := hπ₂.2 y
  refine ExistsUnique.intro (A ∩ B)
    ⟨mem_partitionJoin_iff.mpr
      ⟨⟨A, hA, B, hB, rfl⟩, Set.nonempty_iff_ne_empty.mp ⟨y, hyA, hyB⟩⟩, hyA, hyB⟩
    fun S ⟨hS, hyS⟩ ↦ ?_
  obtain ⟨⟨A', hA', B', hB', rfl⟩, _⟩ := mem_partitionJoin_iff.mp hS
  rw [hA_uniq A' ⟨hA', hyS.1⟩, hB_uniq B' ⟨hB', hyS.2⟩]

/-- Equivalence under `partitionJoin π₁ π₂` holds if and only if equivalence holds under both
`π₁` and `π₂`. -/
theorem partitionSetoid_partitionJoin_iff {Y : Type v} {π₁ π₂ : Set (Set Y)}
    (hπ₁ : Setoid.IsPartition π₁) (hπ₂ : Setoid.IsPartition π₂) {y₁ y₂ : Y} :
    partitionSetoid (partitionJoin π₁ π₂) (isPartition_partitionJoin hπ₁ hπ₂) y₁ y₂ ↔
      partitionSetoid π₁ hπ₁ y₁ y₂ ∧ partitionSetoid π₂ hπ₂ y₁ y₂ := by
  have hπ₁₂ := isPartition_partitionJoin hπ₁ hπ₂
  rw [partitionSetoid_iff (partitionJoin π₁ π₂) hπ₁₂,
    partitionSetoid_iff π₁ hπ₁, partitionSetoid_iff π₂ hπ₂]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, hy₁S, hy₂S⟩
    obtain ⟨⟨A, hA, B, hB, rfl⟩, _⟩ := mem_partitionJoin_iff.mp hS
    exact ⟨⟨A, hA, hy₁S.1, hy₂S.1⟩, ⟨B, hB, hy₁S.2, hy₂S.2⟩⟩
  · rintro ⟨⟨A, hA, hy₁A, hy₂A⟩, ⟨B, hB, hy₁B, hy₂B⟩⟩
    exact ⟨A ∩ B, mem_partitionJoin_iff.mpr
      ⟨⟨A, hA, B, hB, rfl⟩, Set.nonempty_iff_ne_empty.mp ⟨y₁, hy₁A, hy₁B⟩⟩,
      ⟨hy₁A, hy₁B⟩, ⟨hy₂A, hy₂B⟩⟩

private lemma isHausdorffCompactification_partitionJoin_aux {X : Type u} [TopologicalSpace X]
    [T35Space X] {π₁ π₂ : Set (Set (StoneCech X))}
    (hπ₁ : Setoid.IsPartition π₁) (hπ₂ : Setoid.IsPartition π₂)
    (h₁ : TopologicalSpace.IsHausdorffCompactification
      (partitionQuotientMk π₁ hπ₁ ∘ stoneCechUnit))
    (h₂ : TopologicalSpace.IsHausdorffCompactification
      (partitionQuotientMk π₂ hπ₂ ∘ stoneCechUnit)) :
    TopologicalSpace.IsHausdorffCompactification
      (partitionQuotientMk (partitionJoin π₁ π₂) (isPartition_partitionJoin hπ₁ hπ₂) ∘
        stoneCechUnit) := by
  have hπ₁₂ := isPartition_partitionJoin hπ₁ hπ₂
  obtain ⟨hcomp₁, hsing₁, _⟩ :=
    (isHausdorffCompactification_partitionQuotient_iff π₁ hπ₁).mp h₁
  obtain ⟨hcomp₂, hsing₂, _⟩ :=
    (isHausdorffCompactification_partitionQuotient_iff π₂ hπ₂).mp h₂
  have := h₁.t2Space
  have := h₂.t2Space
  let q₁ := partitionQuotientMk π₁ hπ₁
  let q₂ := partitionQuotientMk π₂ hπ₂
  let φ : PartitionQuotient (partitionJoin π₁ π₂) hπ₁₂ →
      PartitionQuotient π₁ hπ₁ × PartitionQuotient π₂ hπ₂ :=
    Quotient.lift (fun z ↦ (q₁ z, q₂ z)) fun _ _ h ↦ by
      have h12 := (partitionSetoid_partitionJoin_iff hπ₁ hπ₂).mp h
      exact Prod.ext (Quotient.sound h12.1) (Quotient.sound h12.2)
  have hφ_cont : Continuous φ :=
    (continuous_quotient_mk'.prodMk continuous_quotient_mk').quotient_lift _
  have hφ_inj : Function.Injective φ := by
    refine Quotient.ind₂ fun z₁ z₂ h ↦ Quotient.sound ?_
    exact (partitionSetoid_partitionJoin_iff hπ₁ hπ₂).mpr
      ⟨Quotient.eq.mp (congrArg Prod.fst h), Quotient.eq.mp (congrArg Prod.snd h)⟩
  have ht2 : T2Space (PartitionQuotient (partitionJoin π₁ π₂) hπ₁₂) :=
    ⟨fun a b hab ↦
      let ⟨U, V, hU, hV, haU, hbV, hd⟩ := t2_separation (hφ_inj.ne hab)
      ⟨φ ⁻¹' U, φ ⁻¹' V, hU.preimage hφ_cont, hV.preimage hφ_cont, haU, hbV, hd.preimage φ⟩⟩
  have husc₁₂ : IsUpperSemicontinuousPartition (partitionJoin π₁ π₂) :=
    (t2Space_partitionQuotient_iff_isUpperSemicontinuousPartition
      (partitionJoin π₁ π₂) hπ₁₂).mp ht2
  have hcomp₁₂ : ∀ S ∈ partitionJoin π₁ π₂, IsCompact S := by
    intro S hS
    obtain ⟨⟨A, hA, B, hB, rfl⟩, _⟩ := mem_partitionJoin_iff.mp hS
    exact ((hcomp₁ A hA).isClosed.inter (hcomp₂ B hB).isClosed).isCompact
  have hsing₁₂ : ∀ x : X, {stoneCechUnit x} ∈ partitionJoin π₁ π₂ := fun x ↦
    mem_partitionJoin_iff.mpr
      ⟨⟨{stoneCechUnit x}, hsing₁ x, {stoneCechUnit x}, hsing₂ x, (Set.inter_self _).symm⟩,
        Set.singleton_ne_empty _⟩
  exact (isHausdorffCompactification_partitionQuotient_iff
    (partitionJoin π₁ π₂) hπ₁₂).mpr ⟨hcomp₁₂, hsing₁₂, husc₁₂⟩

private def homPartitionJoinLeft {X : Type u} [TopologicalSpace X]
    {π₁ π₂ : Set (Set (StoneCech X))}
    (hπ₁ : Setoid.IsPartition π₁) (hπ₂ : Setoid.IsPartition π₂)
    (h₁ : TopologicalSpace.IsHausdorffCompactification
      (partitionQuotientMk π₁ hπ₁ ∘ stoneCechUnit))
    (h₁₂ : TopologicalSpace.IsHausdorffCompactification
      (partitionQuotientMk (partitionJoin π₁ π₂) (isPartition_partitionJoin hπ₁ hπ₂) ∘
        stoneCechUnit)) :
    (TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification h₁₂).Hom
      (TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification h₁) :=
  let hπ₁₂ := isPartition_partitionJoin hπ₁ hπ₂
  let p : PartitionQuotient (partitionJoin π₁ π₂) hπ₁₂ → PartitionQuotient π₁ hπ₁ :=
    Quotient.lift (partitionQuotientMk π₁ hπ₁) fun _ _ h ↦
      Quotient.sound ((partitionSetoid_partitionJoin_iff hπ₁ hπ₂).mp h).1
  ⟨⟨p, continuous_quotient_mk'.quotient_lift _⟩, fun _ ↦ rfl⟩

private def homPartitionJoinRight {X : Type u} [TopologicalSpace X]
    {π₁ π₂ : Set (Set (StoneCech X))}
    (hπ₁ : Setoid.IsPartition π₁) (hπ₂ : Setoid.IsPartition π₂)
    (h₂ : TopologicalSpace.IsHausdorffCompactification
      (partitionQuotientMk π₂ hπ₂ ∘ stoneCechUnit))
    (h₁₂ : TopologicalSpace.IsHausdorffCompactification
      (partitionQuotientMk (partitionJoin π₁ π₂) (isPartition_partitionJoin hπ₁ hπ₂) ∘
        stoneCechUnit)) :
    (TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification h₁₂).Hom
      (TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification h₂) :=
  let hπ₁₂ := isPartition_partitionJoin hπ₁ hπ₂
  let p : PartitionQuotient (partitionJoin π₁ π₂) hπ₁₂ → PartitionQuotient π₂ hπ₂ :=
    Quotient.lift (partitionQuotientMk π₂ hπ₂) fun _ _ h ↦
      Quotient.sound ((partitionSetoid_partitionJoin_iff hπ₁ hπ₂).mp h).2
  ⟨⟨p, continuous_quotient_mk'.quotient_lift _⟩, fun _ ↦ rfl⟩

/-- **Partition intersection formula for binary joins**: if two partitions $\pi_1, \pi_2$ of
$\beta X$ define Hausdorff compactifications $C_1, C_2$ of a Tychonoff space $X$, then their
common refinement `partitionJoin π₁ π₂` defines a Hausdorff compactification $C_{12}$ of $X$
whose class in `CompactificationClass X` is the least upper bound of $\{[C_1], [C_2]\}$. -/
theorem isHausdorffCompactification_partitionJoin {X : Type u} [TopologicalSpace X] [T35Space X]
    {π₁ π₂ : Set (Set (StoneCech X))}
    (hπ₁ : Setoid.IsPartition π₁) (hπ₂ : Setoid.IsPartition π₂)
    (h₁ : TopologicalSpace.IsHausdorffCompactification
      (partitionQuotientMk π₁ hπ₁ ∘ stoneCechUnit))
    (h₂ : TopologicalSpace.IsHausdorffCompactification
      (partitionQuotientMk π₂ hπ₂ ∘ stoneCechUnit)) :
    ∃ h₁₂ : TopologicalSpace.IsHausdorffCompactification
      (partitionQuotientMk (partitionJoin π₁ π₂) (isPartition_partitionJoin hπ₁ hπ₂) ∘
        stoneCechUnit),
      IsLUB
        {TopologicalSpace.CompactificationClass.mk
            (TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification h₁),
          TopologicalSpace.CompactificationClass.mk
            (TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification h₂)}
        (TopologicalSpace.CompactificationClass.mk
          (TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification h₁₂)) := by
  have hπ₁₂ := isPartition_partitionJoin hπ₁ hπ₂
  have h₁₂ := isHausdorffCompactification_partitionJoin_aux hπ₁ hπ₂ h₁ h₂
  refine ⟨h₁₂, ⟨?_, ?_⟩⟩
  · rintro c (rfl | rfl)
    · exact ⟨homPartitionJoinLeft hπ₁ hπ₂ h₁ h₁₂⟩
    · exact ⟨homPartitionJoinRight hπ₁ hπ₂ h₂ h₁₂⟩
  · intro c hc
    induction c with
    | h W =>
      obtain ⟨f₁⟩ : (TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification h₁) ≤
          W := hc (Set.mem_insert _ _)
      obtain ⟨f₂⟩ : (TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification h₂) ≤
          W := hc (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      let g := W.fromStoneCechHom
      have hqW : Topology.IsQuotientMap g := g.isQuotientMap
      have hfg₁ : (f₁ : W → PartitionQuotient π₁ hπ₁) ∘ g = partitionQuotientMk π₁ hπ₁ :=
        TopologicalSpace.isHausdorffCompactification_stoneCechUnit.eq_of_continuous_comp_eq h₁
          (f₁.continuous.comp g.continuous) continuous_quotient_mk'
          (funext fun x ↦ by
            change f₁ (W.fromStoneCechHom (stoneCechUnit x)) =
              (TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification h₁).emb x
            rw [W.fromStoneCechHom_stoneCechUnit, f₁.map_emb])
          rfl
      have hfg₂ : (f₂ : W → PartitionQuotient π₂ hπ₂) ∘ g = partitionQuotientMk π₂ hπ₂ :=
        TopologicalSpace.isHausdorffCompactification_stoneCechUnit.eq_of_continuous_comp_eq h₂
          (f₂.continuous.comp g.continuous) continuous_quotient_mk'
          (funext fun x ↦ by
            change f₂ (W.fromStoneCechHom (stoneCechUnit x)) =
              (TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification h₂).emb x
            rw [W.fromStoneCechHom_stoneCechUnit, f₂.map_emb])
          rfl
      have hrel : Function.FactorsThrough
          (partitionQuotientMk (partitionJoin π₁ π₂) hπ₁₂) g := by
        intro z₁ z₂ hz
        have hq₁ : partitionQuotientMk π₁ hπ₁ z₁ = partitionQuotientMk π₁ hπ₁ z₂ := by
          rw [← hfg₁]; exact congrArg f₁ hz
        have hq₂ : partitionQuotientMk π₂ hπ₂ z₁ = partitionQuotientMk π₂ hπ₂ z₂ := by
          rw [← hfg₂]; exact congrArg f₂ hz
        exact Quotient.sound ((partitionSetoid_partitionJoin_iff hπ₁ hπ₂).mpr
          ⟨Quotient.eq.mp hq₁, Quotient.eq.mp hq₂⟩)
      let f₁₂ : C(W, PartitionQuotient (partitionJoin π₁ π₂) hπ₁₂) :=
        hqW.lift ⟨partitionQuotientMk (partitionJoin π₁ π₂) hπ₁₂, continuous_quotient_mk'⟩ hrel
      refine ⟨⟨f₁₂, fun x ↦ ?_⟩⟩
      have hgx : (g : StoneCech X → W) (stoneCechUnit x) = W.emb x :=
        W.fromStoneCechHom_stoneCechUnit x
      change f₁₂ (W.emb x) = partitionQuotientMk (partitionJoin π₁ π₂) hπ₁₂ (stoneCechUnit x)
      rw [← hgx]
      exact ContinuousMap.congr_fun
        (hqW.lift_comp ⟨partitionQuotientMk (partitionJoin π₁ π₂) hπ₁₂, continuous_quotient_mk'⟩
          hrel)
        (stoneCechUnit x)

/-- **Embedding of $\mathcal{K}(X)$ into $\mathcal{K}(Y)$**: if the set
$Y = \mathrm{locallyCompactPoints}\ X$ of locally compact points of a Tychonoff space $X$ is
dense in $X$, then `CompactificationClass X` embeds into the complete lattice
`CompactificationClass Y` via an order-embedding that preserves all nonempty least upper bounds
(hence `sSup` and binary joins `⊔`). -/
theorem theorem_4_1 {X : Type u} [TopologicalSpace X] [T35Space X]
    (hY : Dense (locallyCompactPoints X)) :
    ∃ e : TopologicalSpace.CompactificationClass X ↪o
      TopologicalSpace.CompactificationClass (locallyCompactPoints X),
      (∀ S : Set (TopologicalSpace.CompactificationClass X), S.Nonempty →
        ∀ c, IsLUB S c → e c = sSup (e '' S)) ∧
      (∀ a b c : TopologicalSpace.CompactificationClass X,
        IsLUB {a, b} c → e c = e a ⊔ e b) :=
  ⟨compactificationClassRestrict hY,
    fun _ hS _ hc ↦ compactificationClassRestrict_sSup hY hS hc,
    fun _ _ _ hc ↦ compactificationClassRestrict_sup hY hc⟩

end PartitionJoinAndMainTheorem

/-! ### 5. Euclidean unit-disk example -/

section UnitDiskExample

/-- The closed Euclidean unit disk in $\mathbb{R}^2$ punctured at the unit-circle points with
rational first coordinate. -/
abbrev PuncturedUnitDisk : Type :=
  {p : EuclideanSpace ℝ (Fin 2) // ‖p‖ ≤ 1 ∧ ¬ (‖p‖ = 1 ∧ ∃ q : ℚ, p 0 = q)}

private lemma puncturedUnitDisk_norm_sq (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma mem_puncturedUnitDisk_of_norm_lt_one {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ < 1) :
    ‖p‖ ≤ 1 ∧ ¬ (‖p‖ = 1 ∧ ∃ q : ℚ, p 0 = q) :=
  ⟨le_of_lt hp, fun ⟨h1, _⟩ ↦ ne_of_lt hp h1⟩

private noncomputable def circleArc (s : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[t, s * Real.sqrt (1 - t ^ 2)]

private lemma continuous_circleArc (s : ℝ) : Continuous (circleArc s) := by
  have hpi : Continuous (fun t : ℝ ↦ (![t, s * Real.sqrt (1 - t ^ 2)] : Fin 2 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp hpi

private lemma norm_circleArc {s t : ℝ} (hs : s ^ 2 = 1) (ht : -1 < t ∧ t < 1) :
    ‖circleArc s t‖ = 1 := by
  have hnonneg : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hsq : ‖circleArc s t‖ ^ 2 = 1 := by
    rw [puncturedUnitDisk_norm_sq]
    change t ^ 2 + (s * Real.sqrt (1 - t ^ 2)) ^ 2 = 1
    rw [mul_pow, hs, one_mul, Real.sq_sqrt hnonneg]
    ring
  nlinarith [norm_nonneg (circleArc s t)]

/-- A point of `PuncturedUnitDisk` is locally compact if and only if it lies in the open unit
disk `‖x.1‖ < 1`. -/
@[grind =]
theorem mem_locallyCompactPoints_puncturedUnitDisk_iff (x : PuncturedUnitDisk) :
    x ∈ locallyCompactPoints PuncturedUnitDisk ↔ ‖x.1‖ < 1 := by
  constructor
  · rintro ⟨K, hK_comp, hK_nhds⟩
    by_contra h_not_lt
    have hx_norm : ‖x.1‖ = 1 := le_antisymm x.2.1 (not_lt.mp h_not_lt)
    have hx_not_rat : ¬ ∃ q : ℚ, x.1 0 = q := fun hq ↦ x.2.2 ⟨hx_norm, hq⟩
    have hx_sq_sum : (x.1 0) ^ 2 + (x.1 1) ^ 2 = 1 := by
      rw [← puncturedUnitDisk_norm_sq, hx_norm, one_pow]
    have hx0_ne_one : (x.1 0) ^ 2 ≠ 1 := by
      intro hsq
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · exact hx_not_rat ⟨1, by simpa using h1⟩
      · exact hx_not_rat ⟨-1, by simpa using h1⟩
    have hx0_lt : -1 < x.1 0 ∧ x.1 0 < 1 := by
      have hle : (x.1 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x.1 1)]
      have hlt : (x.1 0) ^ 2 < 1 := lt_of_le_of_ne hle hx0_ne_one
      exact ⟨by nlinarith, by nlinarith⟩
    let s : ℝ := if 0 ≤ x.1 1 then 1 else -1
    have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    have harc_eq : circleArc s (x.1 0) = x.1 := by
      ext i
      fin_cases i
      · rfl
      · change s * Real.sqrt (1 - (x.1 0) ^ 2) = x.1 1
        have h1 : 1 - (x.1 0) ^ 2 = (x.1 1) ^ 2 := by linarith
        rw [h1, Real.sqrt_sq_eq_abs]
        dsimp [s]
        split_ifs with h0
        · rw [abs_of_nonneg h0, one_mul]
        · rw [abs_of_neg (not_le.mp h0)]; ring
    rw [nhds_induced, mem_comap] at hK_nhds
    obtain ⟨W, hW_nhds, hW_sub⟩ := hK_nhds
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hW_nhds
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.continuousAt_iff.mp (continuous_circleArc s).continuousAt r hr_pos
    let a : ℝ := max (-1) (x.1 0 - δ)
    let b : ℝ := min 1 (x.1 0 + δ)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      refine ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
    let z : EuclideanSpace ℝ (Fin 2) := circleArc s q
    have hq_range : -1 < (q : ℝ) ∧ (q : ℝ) < 1 :=
      ⟨lt_of_le_of_lt (le_max_left _ _) haq, lt_of_lt_of_le hqb (min_le_left _ _)⟩
    have hz_norm : ‖z‖ = 1 := norm_circleArc hs_sq hq_range
    have hz_not_mem : z ∉ (Subtype.val : PuncturedUnitDisk → EuclideanSpace ℝ (Fin 2)) '' K := by
      rintro ⟨y, _, hyz⟩
      have hy0 : y.1 0 = q := by rw [hyz]; rfl
      exact y.2.2 ⟨hyz ▸ hz_norm, ⟨q, hy0⟩⟩
    have hz_cl :
        z ∈ closure ((Subtype.val : PuncturedUnitDisk → EuclideanSpace ℝ (Fin 2)) '' K) := by
      rw [Metric.mem_closure_iff]
      intro ε hε_pos
      obtain ⟨η, hη_pos, hη_ball⟩ :=
        Metric.continuousAt_iff.mp (continuous_circleArc s).continuousAt ε hε_pos
      let a' : ℝ := max a ((q : ℝ) - η)
      let b' : ℝ := min b ((q : ℝ) + η)
      have hab' : a' < b' := by
        simp only [a', b', lt_min_iff, max_lt_iff]
        refine ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      obtain ⟨t, ht_irr, hat, htb⟩ := exists_irrational_btwn hab'
      have ht_ab : a < t ∧ t < b :=
        ⟨lt_of_le_of_lt (le_max_left _ _) hat, lt_of_lt_of_le htb (min_le_left _ _)⟩
      have ht_range : -1 < t ∧ t < 1 :=
        ⟨lt_of_le_of_lt (le_max_left _ _) ht_ab.1, lt_of_lt_of_le ht_ab.2 (min_le_left _ _)⟩
      have ht_dist_x0 : dist t (x.1 0) < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (-1) (x.1 0 - δ), ht_ab.1],
          by linarith [min_le_right 1 (x.1 0 + δ), ht_ab.2]⟩
      have ht_dist_q : dist t (q : ℝ) < η := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right a ((q : ℝ) - η), hat],
          by linarith [min_le_right b ((q : ℝ) + η), htb]⟩
      have hyt_norm : ‖circleArc s t‖ = 1 := norm_circleArc hs_sq ht_range
      have hyt_not_rat : ¬ ∃ q' : ℚ, circleArc s t 0 = q' := by
        rintro ⟨q', hq'⟩
        exact ht_irr ⟨q', hq'.symm⟩
      let y : PuncturedUnitDisk :=
        ⟨circleArc s t, ⟨le_of_eq hyt_norm, fun ⟨_, hq'⟩ ↦ hyt_not_rat hq'⟩⟩
      have hyK : y ∈ K := hW_sub (hr_ball (harc_eq ▸ hδ_ball ht_dist_x0))
      refine ⟨circleArc s t, ⟨y, hyK, rfl⟩, ?_⟩
      rw [dist_comm]
      exact hη_ball ht_dist_q
    have hcl_K : IsClosed ((Subtype.val : PuncturedUnitDisk → EuclideanSpace ℝ (Fin 2)) '' K) :=
      (hK_comp.image continuous_subtype_val).isClosed
    exact hz_not_mem (hcl_K.closure_eq ▸ hz_cl)
  · intro hx
    let r : ℝ := (1 - ‖x.1‖) / 2
    have hr_pos : 0 < r := half_pos (sub_pos.mpr hx)
    let K₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall x.1 r
    have hK₀_comp : IsCompact K₀ := isCompact_closedBall x.1 r
    have hK₀_sub : K₀ ⊆ {p : EuclideanSpace ℝ (Fin 2) |
        ‖p‖ ≤ 1 ∧ ¬ (‖p‖ = 1 ∧ ∃ q : ℚ, p 0 = q)} := by
      intro p hp
      rw [Metric.mem_closedBall, dist_eq_norm] at hp
      have hp_lt : ‖p‖ < 1 := by
        calc
          ‖p‖ = ‖(p - x.1) + x.1‖ := by rw [sub_add_cancel]
          _ ≤ ‖p - x.1‖ + ‖x.1‖ := norm_add_le _ _
          _ ≤ r + ‖x.1‖ := by linarith
          _ < 1 := by dsimp [r]; linarith
      exact mem_puncturedUnitDisk_of_norm_lt_one hp_lt
    let K : Set PuncturedUnitDisk := Subtype.val ⁻¹' K₀
    have hK_nhds : K ∈ 𝓝 x := by
      rw [nhds_induced]
      exact preimage_mem_comap (Metric.closedBall_mem_nhds x.1 hr_pos)
    have hK_comp : IsCompact K := IsInducing.subtypeVal.isCompact_iff.mpr (by
      rw [Subtype.coe_image_of_subset hK₀_sub]
      exact hK₀_comp)
    exact ⟨K, hK_comp, hK_nhds⟩

/-- The open unit disk `locallyCompactPoints PuncturedUnitDisk` is dense in `PuncturedUnitDisk`. -/
theorem dense_locallyCompactPoints_puncturedUnitDisk :
    Dense (locallyCompactPoints PuncturedUnitDisk) := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε_pos
  by_cases hx : ‖x.1‖ < 1
  · exact ⟨x, (mem_locallyCompactPoints_puncturedUnitDisk_iff x).mpr hx, dist_self x ▸ hε_pos⟩
  · have hx_norm : ‖x.1‖ = 1 := le_antisymm x.2.1 (not_lt.mp hx)
    let δ : ℝ := min (1 / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε_pos)
    have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let p : EuclideanSpace ℝ (Fin 2) := (1 - δ) • x.1
    have hp_norm : ‖p‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hδ_lt_one.le), hx_norm, mul_one]
      linarith
    let y : PuncturedUnitDisk := ⟨p, mem_puncturedUnitDisk_of_norm_lt_one hp_norm⟩
    have hy_dist : dist x y < ε := by
      change dist x.1 p < ε
      rw [dist_eq_norm]
      have hsub : x.1 - p = δ • x.1 := by dsimp [p]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg hδ_pos.le, hx_norm, mul_one]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos)
    exact ⟨y, (mem_locallyCompactPoints_puncturedUnitDisk_iff y).mpr hp_norm, hy_dist⟩

/-- `PuncturedUnitDisk` is nonempty (containing the origin $0$). -/
theorem nonempty_puncturedUnitDisk : Nonempty PuncturedUnitDisk :=
  ⟨⟨0, mem_puncturedUnitDisk_of_norm_lt_one (by simp)⟩⟩

/-- `PuncturedUnitDisk` is not locally compact, as it retains irrational points on the unit
circle. -/
theorem not_locallyCompactSpace_puncturedUnitDisk :
    ¬ LocallyCompactSpace PuncturedUnitDisk := by
  intro hlc
  obtain ⟨t, ht_irr, ht_lo, ht_hi⟩ := exists_irrational_btwn (by norm_num : (-1 : ℝ) < 1)
  have hnorm : ‖circleArc 1 t‖ = 1 := norm_circleArc (by norm_num) ⟨ht_lo, ht_hi⟩
  have hnot_rat : ¬ ∃ q : ℚ, circleArc 1 t 0 = q := by
    rintro ⟨q, hq⟩
    exact ht_irr ⟨q, hq.symm⟩
  let x : PuncturedUnitDisk := ⟨circleArc 1 t, ⟨le_of_eq hnorm, fun ⟨_, hq⟩ ↦ hnot_rat hq⟩⟩
  obtain ⟨K, _, hK_nhds⟩ := exists_compact_mem_nhds x
  have hK_mem : ∃ K' : Set PuncturedUnitDisk, IsCompact K' ∧ K' ∈ 𝓝 x := ⟨K, ‹_›, hK_nhds⟩
  have hlt : ‖x.1‖ < 1 := (mem_locallyCompactPoints_puncturedUnitDisk_iff x).mp hK_mem
  exact absurd hnorm (ne_of_lt hlt)

/-- The compactification poset of `PuncturedUnitDisk` embeds into the complete lattice of
compactifications of its locally compact interior. -/
theorem nonempty_embedding_puncturedUnitDisk :
    Nonempty (TopologicalSpace.CompactificationClass PuncturedUnitDisk ↪o
      TopologicalSpace.CompactificationClass (locallyCompactPoints PuncturedUnitDisk)) :=
  ⟨compactificationClassRestrict dense_locallyCompactPoints_puncturedUnitDisk⟩

end UnitDiskExample

end Papers.arxiv_1904_02009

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
public import Mathlib.Order.Setoid.Partition

import Mathlib.Topology.Separation.Regular

/-!
# Magill's Construction for Hausdorff Compactifications

This module formalizes Sections 1 and 2 of S. Ramkumar and C. Ganesa Moorthy,
*Hausdorffness of General Compactifications* (`arXiv:1904.02009`), developing the fiber partition
of $\beta X$ induced by the Čech map and Magill's quotient construction collapsing a locally
finite family of pairwise disjoint compact subsets in the remainder of a Hausdorff compactification.

## Main declarations

- `Papers.arxiv_1904_02009.cechMap`, `Papers.arxiv_1904_02009.cechFiberPartition`,
  `Papers.arxiv_1904_02009.isPartition_cechFiberPartition`,
  `Papers.arxiv_1904_02009.isCompact_of_mem_cechFiberPartition`,
  `Papers.arxiv_1904_02009.singleton_stoneCechUnit_mem_cechFiberPartition`: the canonical Čech
  map $\beta X \to \alpha X$ and its partition of $\beta X$ into compact fibers fixing each
  singleton $\{x\}$ for $x \in X$.
- `Papers.arxiv_1904_02009.lemma_2_1`, `Papers.arxiv_1904_02009.lemma_2_1_unbundled`:
  interior fiber singleton rigidity $f^{-1}(\{x\}) = \{x\}$ for morphisms of Hausdorff
  compactifications.
- `Papers.arxiv_1904_02009.lemma_2_2`: open neighborhood separation of a member $K_m$ from all
  other members $K_j$ ($j \ne m$) in a locally finite pairwise disjoint family of compact subsets
  of a Hausdorff space.
- `Papers.arxiv_1904_02009.FamilyCollapse`, `Papers.arxiv_1904_02009.familyCollapsePoint`,
  `Papers.arxiv_1904_02009.familyCollapseMap`,
  `Papers.arxiv_1904_02009.instTopologicalSpaceFamilyCollapse`: quotient carrier
  $(Y \setminus \bigcup_{i \in I} K_i) \oplus I$, collapsing map, and quotient topology.
- `Papers.arxiv_1904_02009.remark_2_4`,
  `Papers.arxiv_1904_02009.remark_2_4_not_compactification`: the quotient space of any compact
  Hausdorff space by a locally finite pairwise disjoint family of nonempty compact subsets is
  compact Hausdorff, together with a concrete one-point counterexample on `Bool` showing that
  without the remainder hypothesis the quotient need not be a compactification.
- `Papers.arxiv_1904_02009.theorem_2_3`,
  `Papers.arxiv_1904_02009.familyCollapseCompactification`,
  `Papers.arxiv_1904_02009.theorem_2_3_bundled`: Magill's construction producing a dominated
  Hausdorff compactification by collapsing a locally finite pairwise disjoint family of nonempty
  compact subsets in the remainder $\alpha X \setminus X$.

## Source correspondence

- `main.tex`:
  - Section 1 & Section 2 (Čech map and fiber partition): `cechMap`, `cechMap_def`,
    `cechMap_stoneCechUnit`, `continuous_cechMap`, `surjective_cechMap`, `cechFiberPartition`,
    `cechFiberPartition_def`, `isPartition_cechFiberPartition`,
    `isCompact_of_mem_cechFiberPartition`, `singleton_stoneCechUnit_mem_cechFiberPartition`.
  - Lemma 2.1: `lemma_2_1`, `lemma_2_1_unbundled`.
  - Lemma 2.2: `lemma_2_2`.
  - Theorem 2.3: `FamilyCollapse`, `familyCollapsePoint`, `familyCollapsePoint_def`,
    `familyCollapseOut`, `familyCollapseOut_def`, `familyCollapseMap`, `familyCollapseMap_def`,
    `instTopologicalSpaceFamilyCollapse`, `familyCollapsePoint_injective`,
    `disjoint_range_inl_range_familyCollapsePoint`, `familyCollapseMap_of_notMem`,
    `familyCollapseMap_of_mem`, `continuous_familyCollapseMap`,
    `surjective_familyCollapseMap`, `isQuotientMap_familyCollapseMap`,
    `compactSpace_familyCollapse`, `theorem_2_3`, `familyCollapseCompactification`,
    `familyCollapseCompactification_def`, `emb_familyCollapseCompactification`,
    `familyCollapseCompactification_le`, `theorem_2_3_bundled`.
  - Remark 2.4: `remark_2_4`, `remark_2_4_not_compactification`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1904_02009

open Filter Function Set Topology TopologicalSpace

universe u v w

/-! ### 1. Čech map, fiber partition, and interior fiber rigidity -/

section CechFiberPartition

variable {X : Type u} [TopologicalSpace X] [T35Space X]

/-- The canonical Čech map $\beta X \to C$ from the Stone--Čech compactification of a Tychonoff
space $X$ to any bundled Hausdorff compactification $C$ of $X$, extending the canonical unit
$\eta_X : X \to \beta X$ along $C.\mathrm{emb}$. -/
noncomputable def cechMap (C : TopologicalSpace.HausdorffCompactification X) :
    StoneCech X → C :=
  C.fromStoneCechHom

/-- Definitional equality for `cechMap`. -/
theorem cechMap_def (C : TopologicalSpace.HausdorffCompactification X) :
    cechMap C = C.fromStoneCechHom := rfl

/-- The Čech map sends `stoneCechUnit x` to `C.emb x` for every $x \in X$. -/
@[simp, grind =]
theorem cechMap_stoneCechUnit (C : TopologicalSpace.HausdorffCompactification X) (x : X) :
    cechMap C (stoneCechUnit x) = C.emb x :=
  C.fromStoneCechHom_stoneCechUnit x

/-- The Čech map `cechMap C` is continuous. -/
@[continuity, fun_prop]
theorem continuous_cechMap (C : TopologicalSpace.HausdorffCompactification X) :
    Continuous (cechMap C) :=
  C.fromStoneCechHom.continuous

/-- The Čech map `cechMap C` is surjective. -/
theorem surjective_cechMap (C : TopologicalSpace.HausdorffCompactification X) :
    Function.Surjective (cechMap C) :=
  C.fromStoneCechHom.surjective

/-- The fiber partition $\{f_\alpha^{-1}(y) : y \in \alpha X\}$ of $\beta X$ induced by the kernel
equivalence relation of `cechMap C`. -/
noncomputable def cechFiberPartition (C : TopologicalSpace.HausdorffCompactification X) :
    Set (Set (StoneCech X)) :=
  Setoid.classes (Setoid.ker (cechMap C))

/-- Definitional equality for `cechFiberPartition`. -/
theorem cechFiberPartition_def (C : TopologicalSpace.HausdorffCompactification X) :
    cechFiberPartition C = Setoid.classes (Setoid.ker (cechMap C)) := rfl

/-- The collection `cechFiberPartition C` forms a partition of `StoneCech X`. -/
theorem isPartition_cechFiberPartition (C : TopologicalSpace.HausdorffCompactification X) :
    Setoid.IsPartition (cechFiberPartition C) :=
  Setoid.isPartition_classes (Setoid.ker (cechMap C))

/-- Every member of `cechFiberPartition C` is a compact subset of `StoneCech X`. -/
theorem isCompact_of_mem_cechFiberPartition (C : TopologicalSpace.HausdorffCompactification X) :
    ∀ S ∈ cechFiberPartition C, IsCompact S := by
  rintro S ⟨z, rfl⟩
  have hcl : IsClosed {w : StoneCech X | Setoid.ker (cechMap C) w z} :=
    isClosed_singleton.preimage (continuous_cechMap C)
  exact hcl.isCompact

/-- For every $x \in X$, the singleton $\{\eta_X(x)\}$ is a member of `cechFiberPartition C`. -/
theorem singleton_stoneCechUnit_mem_cechFiberPartition
    (C : TopologicalSpace.HausdorffCompactification X) (x : X) :
    {stoneCechUnit x} ∈ cechFiberPartition C := by
  have hpre :=
    TopologicalSpace.isHausdorffCompactification_stoneCechUnit.preimage_singleton_apply_eq
      C.isHausdorffCompactification_emb (continuous_cechMap C)
      (funext (cechMap_stoneCechUnit C)) x
  refine ⟨stoneCechUnit x, ?_⟩
  ext w
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Setoid.ker_def, cechMap_stoneCechUnit]
  rw [← Set.mem_singleton_iff, ← hpre]
  rfl

end CechFiberPartition

/-- **Interior fiber singleton rigidity (bundled)**: for any morphism $f : C_1 \to C_2$ of
Hausdorff compactifications of $X$ and any $x \in X$, the fiber $f^{-1}(\{C_2.\mathrm{emb}(x)\})$
equals the singleton $\{C_1.\mathrm{emb}(x)\}$. -/
theorem lemma_2_1 {X : Type u} [TopologicalSpace X]
    {C₁ C₂ : TopologicalSpace.HausdorffCompactification X} (f : C₁.Hom C₂) (x : X) :
    f ⁻¹' {C₂.emb x} = {C₁.emb x} :=
  f.preimage_singleton_emb x

/-- **Interior fiber singleton rigidity (unbundled)**: for any continuous map $f : Y_1 \to Y_2$
between Hausdorff compactifications $\iota_1 : X \to Y_1$ and $\iota_2 : X \to Y_2$ satisfying
$f \circ \iota_1 = \iota_2$, the fiber $f^{-1}(\{\iota_2(x)\})$ equals $\{\iota_1(x)\}$ for every
$x \in X$. -/
theorem lemma_2_1_unbundled {X : Type u} {Y₁ : Type v} {Y₂ : Type w}
    [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {ι₁ : X → Y₁} {ι₂ : X → Y₂}
    (hι₁ : TopologicalSpace.IsHausdorffCompactification ι₁)
    (hι₂ : TopologicalSpace.IsHausdorffCompactification ι₂)
    {f : Y₁ → Y₂} (hf : Continuous f) (hcomm : f ∘ ι₁ = ι₂) (x : X) :
    f ⁻¹' {ι₂ x} = {ι₁ x} :=
  hι₁.preimage_singleton_apply_eq hι₂ hf hcomm x

/-! ### 2. Open separation of locally finite compact families -/

/-- **Open neighborhood separation for locally finite compact families**: in a Hausdorff space $X$,
given a pairwise disjoint, locally finite family $\{K_i\}_{i \in I}$ of compact subsets and an
index $m \in I$, there exists an open neighborhood $U$ of $K_m$ disjoint from $K_j$ for every
$j \ne m$. -/
theorem lemma_2_2 {X : Type u} {I : Type v} [TopologicalSpace X] [T2Space X]
    (K : I → Set X) (hdisj : Pairwise (Disjoint on K))
    (hcomp : ∀ i, IsCompact (K i)) (hlf : LocallyFinite K) (m : I) :
    ∃ U : Set X, IsOpen U ∧ K m ⊆ U ∧ ∀ j : I, j ≠ m → Disjoint U (K j) := by
  have hpt : ∀ x : K m, ∃ U_x : Set X,
      IsOpen U_x ∧ (x : X) ∈ U_x ∧ ∀ j : I, j ≠ m → Disjoint U_x (K j) := by
    rintro ⟨x, hx⟩
    obtain ⟨t, ht_nhds, ht_fin⟩ := hlf x
    obtain ⟨V, hVt, hVo, hxV⟩ := mem_nhds_iff.mp ht_nhds
    let F : Set I := {i : I | i ≠ m ∧ (K i ∩ t).Nonempty}
    have hF : F.Finite := ht_fin.subset fun _ hi ↦ hi.2
    have hC : IsClosed (⋃ i ∈ F, K i) :=
      hF.isClosed_biUnion fun i _ ↦ (hcomp i).isClosed
    refine ⟨V \ ⋃ i ∈ F, K i, hVo.sdiff hC, ⟨hxV, ?_⟩, fun j hj ↦ ?_⟩
    · simp only [Set.mem_iUnion, not_exists]
      intro i hi hxi
      exact Set.disjoint_left.mp (hdisj hi.1.symm) hx hxi
    · rw [Set.disjoint_left]
      rintro y ⟨hyV, hyC⟩ hyKj
      apply hyC
      exact Set.mem_biUnion ⟨hj, ⟨y, hyKj, hVt hyV⟩⟩ hyKj
  choose U_x hUo hxU hUdisj using hpt
  refine ⟨⋃ x : K m, U_x x, isOpen_iUnion hUo, fun x hx ↦ ?_, fun j hj ↦ ?_⟩
  · exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  · exact Set.disjoint_iUnion_left.mpr fun x ↦ hUdisj x j hj

/-! ### 3. Magill's family-collapse quotient and Hausdorff compactifications -/

section FamilyCollapse

/-- Carrier type $(Y \setminus \bigcup_{i \in I} K_i) \oplus I$ obtained by collapsing each
member $K_i$ of an indexed family $K : I \to \mathrm{Set}\, Y$ to a single point. -/
def FamilyCollapse {Y : Type v} {I : Type w} (K : I → Set Y) : Type (max v w) :=
  ↥((⋃ i : I, K i)ᶜ) ⊕ I

/-- The collapsed point in `FamilyCollapse K` corresponding to the index $i \in I$. -/
def familyCollapsePoint {Y : Type v} {I : Type w} (K : I → Set Y) (i : I) :
    FamilyCollapse K :=
  Sum.inr i

/-- Definitional equality for `familyCollapsePoint`. -/
theorem familyCollapsePoint_def {Y : Type v} {I : Type w} (K : I → Set Y) (i : I) :
    familyCollapsePoint K i = Sum.inr i := rfl

/-- The uncollapsed point in `FamilyCollapse K` corresponding to
$y \notin \bigcup_{i \in I} K_i$. -/
def familyCollapseOut {Y : Type v} {I : Type w} (K : I → Set Y)
    (y : ↥((⋃ i : I, K i)ᶜ)) : FamilyCollapse K :=
  Sum.inl y

/-- Definitional equality for `familyCollapseOut`. -/
theorem familyCollapseOut_def {Y : Type v} {I : Type w} (K : I → Set Y)
    (y : ↥((⋃ i : I, K i)ᶜ)) :
    familyCollapseOut K y = Sum.inl y := rfl

/-- The collapsing map $Y \to \mathrm{FamilyCollapse}\, K$, acting as the identity on
$Y \setminus \bigcup_{i \in I} K_i$ and sending each $K_i$ to `familyCollapsePoint K i`. -/
noncomputable def familyCollapseMap {Y : Type v} {I : Type w} (K : I → Set Y) (y : Y) :
    FamilyCollapse K := by
  classical
  exact if hy : y ∈ ⋃ i : I, K i then
    familyCollapsePoint K (Classical.choose (Set.mem_iUnion.mp hy))
  else
    familyCollapseOut K ⟨y, hy⟩

/-- Definitional equality for `familyCollapseMap`. -/
theorem familyCollapseMap_def {Y : Type v} {I : Type w} (K : I → Set Y) (y : Y) :
    familyCollapseMap K y = by
      classical
      exact if hy : y ∈ ⋃ i : I, K i then
        familyCollapsePoint K (Classical.choose (Set.mem_iUnion.mp hy))
      else
        familyCollapseOut K ⟨y, hy⟩ := rfl

/-- The quotient topology on `FamilyCollapse K` coinduced by `familyCollapseMap K`. -/
@[instance_reducible]
noncomputable instance instTopologicalSpaceFamilyCollapse {Y : Type v} {I : Type w}
    [TopologicalSpace Y] (K : I → Set Y) : TopologicalSpace (FamilyCollapse K) :=
  TopologicalSpace.coinduced (familyCollapseMap K) inferInstance

/-- Distinct indices $i \ne j$ map to distinct collapsed points `familyCollapsePoint K i`. -/
theorem familyCollapsePoint_injective {Y : Type v} {I : Type w} (K : I → Set Y) :
    Function.Injective (familyCollapsePoint K) :=
  Sum.inr_injective

/-- The uncollapsed locus `Set.range Sum.inl` and the collapsed locus
`Set.range (familyCollapsePoint K)` are disjoint in `FamilyCollapse K`. -/
theorem disjoint_range_inl_range_familyCollapsePoint {Y : Type v} {I : Type w} (K : I → Set Y) :
    Disjoint (Set.range (Sum.inl : ↥((⋃ i : I, K i)ᶜ) → FamilyCollapse K))
      (Set.range (familyCollapsePoint K)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ ⟨i, hi⟩
  exact Sum.inr_ne_inl hi

/-- Outside $\bigcup_{i \in I} K_i$, `familyCollapseMap K` acts as `Sum.inl`. -/
theorem familyCollapseMap_of_notMem {Y : Type v} {I : Type w} {K : I → Set Y}
    {y : Y} (hy : y ∉ ⋃ i, K i) :
    familyCollapseMap K y = Sum.inl ⟨y, hy⟩ := by
  classical
  rw [familyCollapseMap_def]
  split_ifs
  rfl

/-- When the sets $\{K_i\}_{i \in I}$ are pairwise disjoint, `familyCollapseMap K` sends every
$y \in K_i$ to `familyCollapsePoint K i`. -/
theorem familyCollapseMap_of_mem {Y : Type v} {I : Type w} {K : I → Set Y}
    (hdisj : Pairwise (Disjoint on K)) {i : I} {y : Y} (hy : y ∈ K i) :
    familyCollapseMap K y = familyCollapsePoint K i := by
  classical
  have hyU : y ∈ ⋃ j : I, K j := Set.mem_iUnion.mpr ⟨i, hy⟩
  rw [familyCollapseMap_def]
  split_ifs
  congr 1
  by_contra hne
  exact Set.disjoint_left.mp (hdisj hne) (Classical.choose_spec (Set.mem_iUnion.mp hyU)) hy

/-- The collapsing map `familyCollapseMap K` is continuous with respect to the quotient
topology on `FamilyCollapse K`. -/
@[continuity, fun_prop]
theorem continuous_familyCollapseMap {Y : Type v} {I : Type w} [TopologicalSpace Y]
    (K : I → Set Y) : Continuous (familyCollapseMap K) :=
  continuous_coinduced_rng

/-- When $\{K_i\}_{i \in I}$ are pairwise disjoint and nonempty, `familyCollapseMap K` is
surjective onto `FamilyCollapse K`. -/
theorem surjective_familyCollapseMap {Y : Type v} {I : Type w} {K : I → Set Y}
    (hdisj : Pairwise (Disjoint on K)) (hne : ∀ i, (K i).Nonempty) :
    Function.Surjective (familyCollapseMap K) := by
  rintro (⟨y, hy⟩ | i)
  · exact ⟨y, familyCollapseMap_of_notMem hy⟩
  · obtain ⟨y, hy⟩ := hne i
    exact ⟨y, familyCollapseMap_of_mem hdisj hy⟩

/-- When $\{K_i\}_{i \in I}$ are pairwise disjoint and nonempty, `familyCollapseMap K` is a
topological quotient map. -/
theorem isQuotientMap_familyCollapseMap {Y : Type v} {I : Type w} [TopologicalSpace Y]
    {K : I → Set Y} (hdisj : Pairwise (Disjoint on K)) (hne : ∀ i, (K i).Nonempty) :
    Topology.IsQuotientMap (familyCollapseMap K) :=
  ⟨⟨rfl⟩, surjective_familyCollapseMap hdisj hne⟩

/-- When $Y$ is compact and $\{K_i\}_{i \in I}$ are pairwise disjoint and nonempty,
`FamilyCollapse K` is compact. -/
theorem compactSpace_familyCollapse {Y : Type v} {I : Type w} [TopologicalSpace Y]
    [CompactSpace Y] {K : I → Set Y} (hdisj : Pairwise (Disjoint on K))
    (hne : ∀ i, (K i).Nonempty) : CompactSpace (FamilyCollapse K) :=
  isCompact_univ_iff.mp
    ((surjective_familyCollapseMap hdisj hne).range_eq ▸
      isCompact_range (continuous_familyCollapseMap K))

private lemma familyCollapseMap_eq_iff_of_notMem {Y : Type v} {I : Type w} {K : I → Set Y}
    {y z : Y} (hy : y ∉ ⋃ i, K i) (heq : familyCollapseMap K z = familyCollapseMap K y) :
    z = y := by
  classical
  rw [familyCollapseMap_of_notMem hy] at heq
  by_cases hz : z ∈ ⋃ i, K i
  · rw [familyCollapseMap_def] at heq
    split_ifs at heq
    exact False.elim (Sum.inr_ne_inl heq)
  · rw [familyCollapseMap_of_notMem hz] at heq
    exact congrArg Subtype.val (Sum.inl.inj heq)

private lemma familyCollapseMap_eq_point_iff {Y : Type v} {I : Type w} {K : I → Set Y}
    (hdisj : Pairwise (Disjoint on K)) {i : I} {z : Y} :
    familyCollapseMap K z = familyCollapsePoint K i ↔ z ∈ K i := by
  refine ⟨fun heq ↦ ?_, familyCollapseMap_of_mem hdisj⟩
  by_cases hz : z ∈ ⋃ j, K j
  · obtain ⟨j, hzj⟩ := Set.mem_iUnion.mp hz
    rw [familyCollapseMap_of_mem hdisj hzj] at heq
    rw [familyCollapsePoint_injective K heq] at hzj
    exact hzj
  · rw [familyCollapseMap_of_notMem hz] at heq
    exact False.elim (Sum.inl_ne_inr heq)

private def IsKerSaturated {α : Type*} {β : Type*} (f : α → β) (s : Set α) : Prop :=
  ∀ ⦃x y : α⦄, f x = f y → x ∈ s → y ∈ s

private lemma isKerSaturated_preimage_image {α β : Type*} {f : α → β} {s : Set α}
    (hs : IsKerSaturated f s) : f ⁻¹' (f '' s) = s := by
  ext z
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ hs hwz hw, fun hz ↦ ⟨z, hz, rfl⟩⟩

private lemma isKerSaturated_isOpen_image_iff {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hq : Topology.IsQuotientMap f) {s : Set α}
    (hs : IsKerSaturated f s) : IsOpen (f '' s) ↔ IsOpen s := by
  rw [← hq.isOpen_preimage, isKerSaturated_preimage_image hs]

private lemma isKerSaturated_disjoint_image {α β : Type*} {f : α → β} {s t : Set α}
    (hs : IsKerSaturated f s) (hd : Disjoint s t) : Disjoint (f '' s) (f '' t) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  exact Set.disjoint_left.mp hd (hs hyx.symm hx) hy

private lemma isSaturated_of_disjoint_iUnion {Y : Type v} {I : Type w} {K : I → Set Y}
    {U : Set Y} (hdisj : ∀ i : I, Disjoint U (K i)) :
    IsKerSaturated (familyCollapseMap K) U := by
  intro x z hxz hxU
  have hx : x ∉ ⋃ i, K i := by
    simp only [Set.mem_iUnion, not_exists]
    intro i hxi
    exact Set.disjoint_left.mp (hdisj i) hxU hxi
  exact (familyCollapseMap_eq_iff_of_notMem hx hxz.symm).symm ▸ hxU

private lemma isSaturated_of_subset_of_pairwise_disjoint {Y : Type v} {I : Type w}
    {K : I → Set Y} (hdisj : Pairwise (Disjoint on K)) {m : I} {U : Set Y}
    (hm : K m ⊆ U) (hrest : ∀ j : I, j ≠ m → Disjoint U (K j)) :
    IsKerSaturated (familyCollapseMap K) U := by
  intro x z hxz hxU
  by_cases hx : x ∈ ⋃ i, K i
  · obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
    by_cases hjm : j = m
    · subst hjm
      have heq : familyCollapseMap K z = familyCollapsePoint K j :=
        hxz.symm.trans (familyCollapseMap_of_mem hdisj hxj)
      exact hm ((familyCollapseMap_eq_point_iff hdisj).mp heq)
    · exact False.elim (Set.disjoint_left.mp (hrest j hjm) hxU hxj)
  · exact (familyCollapseMap_eq_iff_of_notMem hx hxz.symm).symm ▸ hxU

private lemma exists_open_disjoint_of_notMem_iUnion {Y : Type v} {I : Type w}
    [TopologicalSpace Y] [T2Space Y] (K : I → Set Y) (hcomp : ∀ i, IsCompact (K i))
    (hlf : LocallyFinite K) {x : Y} (hx : x ∉ ⋃ i, K i) :
    ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ ∀ i : I, Disjoint W (K i) := by
  obtain ⟨t, ht_nhds, ht_fin⟩ := hlf x
  obtain ⟨V, hVt, hVo, hxV⟩ := mem_nhds_iff.mp ht_nhds
  let F : Set I := {i : I | (K i ∩ t).Nonempty}
  have hC : IsClosed (⋃ i ∈ F, K i) :=
    ht_fin.isClosed_biUnion fun i _ ↦ (hcomp i).isClosed
  refine ⟨V \ ⋃ i ∈ F, K i, hVo.sdiff hC, ⟨hxV, ?_⟩, fun i ↦ ?_⟩
  · simp only [Set.mem_iUnion, not_exists]
    intro i _ hxi
    exact hx (Set.mem_iUnion.mpr ⟨i, hxi⟩)
  · rw [Set.disjoint_left]
    rintro y ⟨hyV, hyC⟩ hyKi
    exact hyC (Set.mem_biUnion ⟨y, hyKi, hVt hyV⟩ hyKi)

private lemma exists_disjoint_open_inl_inr {Y : Type v} {I : Type w}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (K : I → Set Y)
    (hdisj : Pairwise (Disjoint on K)) (hne : ∀ i, (K i).Nonempty)
    (hcomp : ∀ i, IsCompact (K i)) (hlf : LocallyFinite K)
    {x : Y} (hx : x ∉ ⋃ i, K i) (j : I) :
    ∃ W₁ W₂ : Set (FamilyCollapse K),
      IsOpen W₁ ∧ IsOpen W₂ ∧ Sum.inl ⟨x, hx⟩ ∈ W₁ ∧ Sum.inr j ∈ W₂ ∧ Disjoint W₁ W₂ := by
  have : NormalSpace Y := inferInstance
  have hq := isQuotientMap_familyCollapseMap hdisj hne
  have hdisj_xj : Disjoint ({x} : Set Y) (K j) :=
    Set.disjoint_singleton_left.mpr fun hxj ↦ hx (Set.mem_iUnion.mpr ⟨j, hxj⟩)
  obtain ⟨U₁, V₁, hU₁, hV₁, hxU₁, hjV₁, hUV₁⟩ :=
    normal_separation isClosed_singleton (hcomp j).isClosed hdisj_xj
  obtain ⟨U₂, hU₂, hxU₂, hU₂disj⟩ := exists_open_disjoint_of_notMem_iUnion K hcomp hlf hx
  obtain ⟨V₂, hV₂, hjV₂, hV₂disj⟩ := lemma_2_2 K hdisj hcomp hlf j
  have hUsat : IsKerSaturated (familyCollapseMap K) (U₁ ∩ U₂) :=
    isSaturated_of_disjoint_iUnion fun i ↦ (hU₂disj i).mono_left Set.inter_subset_right
  have hVsat : IsKerSaturated (familyCollapseMap K) (V₁ ∩ V₂) :=
    isSaturated_of_subset_of_pairwise_disjoint hdisj (Set.subset_inter hjV₁ hjV₂)
      fun k hk ↦ (hV₂disj k hk).mono_left Set.inter_subset_right
  obtain ⟨y₀, hy₀⟩ := hne j
  exact ⟨familyCollapseMap K '' (U₁ ∩ U₂), familyCollapseMap K '' (V₁ ∩ V₂),
    (isKerSaturated_isOpen_image_iff hq hUsat).mpr (hU₁.inter hU₂),
    (isKerSaturated_isOpen_image_iff hq hVsat).mpr (hV₁.inter hV₂),
    ⟨x, ⟨hxU₁ (Set.mem_singleton x), hxU₂⟩, familyCollapseMap_of_notMem hx⟩,
    ⟨y₀, ⟨hjV₁ hy₀, hjV₂ hy₀⟩, familyCollapseMap_of_mem hdisj hy₀⟩,
    isKerSaturated_disjoint_image hUsat (hUV₁.mono Set.inter_subset_left Set.inter_subset_left)⟩

/-- **Compact Hausdorffness of general family-collapse quotients**: for any compact Hausdorff
space $Y$ and any locally finite, pairwise disjoint family $\{K_i\}_{i \in I}$ of nonempty
compact subsets of $Y$, the quotient space `FamilyCollapse K` is compact and Hausdorff ($T_2$). -/
theorem remark_2_4 {Y : Type v} {I : Type w} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (K : I → Set Y) (hdisj : Pairwise (Disjoint on K)) (hne : ∀ i, (K i).Nonempty)
    (hcomp : ∀ i, IsCompact (K i)) (hlf : LocallyFinite K) :
    T2Space (FamilyCollapse K) ∧ CompactSpace (FamilyCollapse K) := by
  refine ⟨⟨?_⟩, compactSpace_familyCollapse hdisj hne⟩
  have : NormalSpace Y := inferInstance
  have hq := isQuotientMap_familyCollapseMap hdisj hne
  rintro (⟨x, hx⟩ | i) (⟨y, hy⟩ | j) hpq
  · have hxy : x ≠ y := fun hEq ↦ hpq (by subst hEq; rfl)
    obtain ⟨U₁, V₁, hU₁, hV₁, hxU₁, hyV₁, hUV₁⟩ := t2_separation hxy
    obtain ⟨U₂, hU₂, hxU₂, hU₂disj⟩ := exists_open_disjoint_of_notMem_iUnion K hcomp hlf hx
    obtain ⟨V₂, hV₂, hyV₂, hV₂disj⟩ := exists_open_disjoint_of_notMem_iUnion K hcomp hlf hy
    have hUsat : IsKerSaturated (familyCollapseMap K) (U₁ ∩ U₂) :=
      isSaturated_of_disjoint_iUnion fun i ↦ (hU₂disj i).mono_left Set.inter_subset_right
    have hVsat : IsKerSaturated (familyCollapseMap K) (V₁ ∩ V₂) :=
      isSaturated_of_disjoint_iUnion fun i ↦ (hV₂disj i).mono_left Set.inter_subset_right
    exact ⟨familyCollapseMap K '' (U₁ ∩ U₂), familyCollapseMap K '' (V₁ ∩ V₂),
      (isKerSaturated_isOpen_image_iff hq hUsat).mpr (hU₁.inter hU₂),
      (isKerSaturated_isOpen_image_iff hq hVsat).mpr (hV₁.inter hV₂),
      ⟨x, ⟨hxU₁, hxU₂⟩, familyCollapseMap_of_notMem hx⟩,
      ⟨y, ⟨hyV₁, hyV₂⟩, familyCollapseMap_of_notMem hy⟩,
      isKerSaturated_disjoint_image hUsat (hUV₁.mono Set.inter_subset_left Set.inter_subset_left)⟩
  · exact exists_disjoint_open_inl_inr K hdisj hne hcomp hlf hx j
  · obtain ⟨W₁, W₂, hW₁, hW₂, hyW₁, hiW₂, hW⟩ :=
      exists_disjoint_open_inl_inr K hdisj hne hcomp hlf hy i
    exact ⟨W₂, W₁, hW₂, hW₁, hiW₂, hyW₁, hW.symm⟩
  · have hij : i ≠ j := fun hEq ↦ hpq (congrArg Sum.inr hEq)
    obtain ⟨U₁, V₁, hU₁, hV₁, hiU₁, hjV₁, hUV₁⟩ :=
      normal_separation (hcomp i).isClosed (hcomp j).isClosed (hdisj hij)
    obtain ⟨U₂, hU₂, hiU₂, hU₂disj⟩ := lemma_2_2 K hdisj hcomp hlf i
    obtain ⟨V₂, hV₂, hjV₂, hV₂disj⟩ := lemma_2_2 K hdisj hcomp hlf j
    have hUsat : IsKerSaturated (familyCollapseMap K) (U₁ ∩ U₂) :=
      isSaturated_of_subset_of_pairwise_disjoint hdisj (Set.subset_inter hiU₁ hiU₂)
        fun k hk ↦ (hU₂disj k hk).mono_left Set.inter_subset_right
    have hVsat : IsKerSaturated (familyCollapseMap K) (V₁ ∩ V₂) :=
      isSaturated_of_subset_of_pairwise_disjoint hdisj (Set.subset_inter hjV₁ hjV₂)
        fun k hk ↦ (hV₂disj k hk).mono_left Set.inter_subset_right
    obtain ⟨x₀, hx₀⟩ := hne i
    obtain ⟨y₀, hy₀⟩ := hne j
    exact ⟨familyCollapseMap K '' (U₁ ∩ U₂), familyCollapseMap K '' (V₁ ∩ V₂),
      (isKerSaturated_isOpen_image_iff hq hUsat).mpr (hU₁.inter hU₂),
      (isKerSaturated_isOpen_image_iff hq hVsat).mpr (hV₁.inter hV₂),
      ⟨x₀, ⟨hiU₁ hx₀, hiU₂ hx₀⟩, familyCollapseMap_of_mem hdisj hx₀⟩,
      ⟨y₀, ⟨hjV₁ hy₀, hjV₂ hy₀⟩, familyCollapseMap_of_mem hdisj hy₀⟩,
      isKerSaturated_disjoint_image hUsat (hUV₁.mono Set.inter_subset_left Set.inter_subset_left)⟩

/-- **Counterexample when the family meets the embedded space**: on `Bool` with the single-member
family `K () = Set.univ`, all hypotheses of `remark_2_4` hold and `FamilyCollapse K` is a
one-point compact Hausdorff space, yet `familyCollapseMap K` is not a compactification of
`Bool` (nor does `FamilyCollapse K` admit any embedding from `Bool`). -/
theorem remark_2_4_not_compactification :
    let K : Unit → Set Bool := fun _ ↦ Set.univ
    CompactSpace (FamilyCollapse K) ∧ T2Space (FamilyCollapse K) ∧
      Subsingleton (FamilyCollapse K) ∧
      ¬ TopologicalSpace.IsHausdorffCompactification (familyCollapseMap K) ∧
      ∀ ι : Bool → FamilyCollapse K, ¬ TopologicalSpace.IsHausdorffCompactification ι := by
  intro K
  have hdisj : Pairwise (Disjoint on K) := fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))
  have hne : ∀ i : Unit, (K i).Nonempty := fun _ ↦ ⟨true, Set.mem_univ true⟩
  have hcomp : ∀ i : Unit, IsCompact (K i) := fun _ ↦ isCompact_univ
  have hlf : LocallyFinite K := locallyFinite_of_finite K
  obtain ⟨ht2, hcompact⟩ := remark_2_4 K hdisj hne hcomp hlf
  have hsub : Subsingleton (FamilyCollapse K) := by
    refine ⟨fun a b ↦ ?_⟩
    rcases a with ⟨x, hx⟩ | u₁
    · exact False.elim (hx (Set.mem_iUnion.mpr ⟨(), Set.mem_univ x⟩))
    · rcases b with ⟨y, hy⟩ | u₂
      · exact False.elim (hy (Set.mem_iUnion.mpr ⟨(), Set.mem_univ y⟩))
      · exact congrArg Sum.inr (Subsingleton.elim u₁ u₂)
  have hnot_comp : ∀ ι : Bool → FamilyCollapse K,
      ¬ TopologicalSpace.IsHausdorffCompactification ι := by
    intro ι hι
    have htf : true = false := hι.injective (Subsingleton.elim (ι true) (ι false))
    exact Bool.noConfusion htf
  exact ⟨hcompact, ht2, hsub, hnot_comp (familyCollapseMap K), hnot_comp⟩

/-- **Magill's collapse construction (unbundled)**: for any Hausdorff compactification $C$ of a
Tychonoff space $X$ and any locally finite, pairwise disjoint family $\{K_i\}_{i \in I}$ of
nonempty compact subsets contained in the remainder $C.\mathrm{remainder}$, the composite
`familyCollapseMap K ∘ C.emb : X → FamilyCollapse K` is a Hausdorff compactification of $X$. -/
theorem theorem_2_3 {X : Type u} {I : Type v} [TopologicalSpace X]
    (C : TopologicalSpace.HausdorffCompactification X) (K : I → Set C)
    (hdisj : Pairwise (Disjoint on K)) (hne : ∀ i, (K i).Nonempty)
    (hcomp : ∀ i, IsCompact (K i)) (hrem : ∀ i, K i ⊆ C.remainder)
    (hlf : LocallyFinite K) :
    TopologicalSpace.IsHausdorffCompactification (familyCollapseMap K ∘ C.emb) := by
  obtain ⟨ht2, hcompact⟩ := remark_2_4 K hdisj hne hcomp hlf
  have hq := isQuotientMap_familyCollapseMap hdisj hne
  have hcont : Continuous (familyCollapseMap K ∘ C.emb) :=
    (continuous_familyCollapseMap K).comp C.continuous_emb
  have hnotMem : ∀ x : X, C.emb x ∉ ⋃ i, K i := by
    intro x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact C.emb_notMem_remainder x (hrem i hxi)
  have hinj : Function.Injective (familyCollapseMap K ∘ C.emb) := by
    intro x₁ x₂ heq
    change familyCollapseMap K (C.emb x₁) = familyCollapseMap K (C.emb x₂) at heq
    rw [familyCollapseMap_of_notMem (hnotMem x₁), familyCollapseMap_of_notMem (hnotMem x₂)] at heq
    exact C.injective_emb (congrArg Subtype.val (Sum.inl.inj heq))
  have hdense : DenseRange (familyCollapseMap K ∘ C.emb) :=
    (surjective_familyCollapseMap hdisj hne).denseRange.comp
      C.denseRange_emb (continuous_familyCollapseMap K)
  have hind : IsInducing (familyCollapseMap K ∘ C.emb) := by
    rw [isInducing_iff_nhds]
    intro x
    refine le_antisymm (Filter.map_le_iff_le_comap.mp hcont.continuousAt) fun U hU ↦ ?_
    obtain ⟨U₀, hU₀U, hU₀, hxU₀⟩ := mem_nhds_iff.mp hU
    obtain ⟨V₁, hV₁, hV₁pre⟩ :=
      C.isDenseEmbedding_emb.isEmbedding.isInducing.isOpen_iff.mp hU₀
    have hxV₁ : C.emb x ∈ V₁ := by rw [← Set.mem_preimage, hV₁pre]; exact hxU₀
    obtain ⟨V₂, hV₂, hxV₂, hV₂disj⟩ :=
      exists_open_disjoint_of_notMem_iUnion K hcomp hlf (hnotMem x)
    have hVsat : IsKerSaturated (familyCollapseMap K) (V₁ ∩ V₂) :=
      isSaturated_of_disjoint_iUnion fun i ↦ (hV₂disj i).mono_left Set.inter_subset_right
    have hWo : IsOpen (familyCollapseMap K '' (V₁ ∩ V₂)) :=
      (isKerSaturated_isOpen_image_iff hq hVsat).mpr (hV₁.inter hV₂)
    refine mem_comap.mpr ⟨familyCollapseMap K '' (V₁ ∩ V₂),
      hWo.mem_nhds ⟨C.emb x, ⟨hxV₁, hxV₂⟩, rfl⟩, fun z hz ↦ ?_⟩
    rw [Set.mem_preimage, Function.comp_apply] at hz
    have hzV : C.emb z ∈ V₁ ∩ V₂ := isKerSaturated_preimage_image hVsat ▸ hz
    exact hU₀U (hV₁pre ▸ hzV.1)
  exact ⟨hcompact, ht2, { toIsInducing := hind, dense := hdense, injective := hinj }⟩

/-- Bundled same-universe Hausdorff compactification `FamilyCollapse K` obtained by collapsing a
locally finite, pairwise disjoint family of nonempty compact subsets in `C.remainder`. -/
noncomputable def familyCollapseCompactification {X : Type u} {I : Type u}
    [TopologicalSpace X]
    (C : TopologicalSpace.HausdorffCompactification X) (K : I → Set C)
    (hdisj : Pairwise (Disjoint on K)) (hne : ∀ i, (K i).Nonempty)
    (hcomp : ∀ i, IsCompact (K i)) (hrem : ∀ i, K i ⊆ C.remainder)
    (hlf : LocallyFinite K) :
    TopologicalSpace.HausdorffCompactification X :=
  TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification
    (theorem_2_3 C K hdisj hne hcomp hrem hlf)

/-- Definitional equality for `familyCollapseCompactification`. -/
theorem familyCollapseCompactification_def {X : Type u} {I : Type u}
    [TopologicalSpace X]
    (C : TopologicalSpace.HausdorffCompactification X) (K : I → Set C)
    (hdisj : Pairwise (Disjoint on K)) (hne : ∀ i, (K i).Nonempty)
    (hcomp : ∀ i, IsCompact (K i)) (hrem : ∀ i, K i ⊆ C.remainder)
    (hlf : LocallyFinite K) :
    familyCollapseCompactification C K hdisj hne hcomp hrem hlf =
      TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification
        (theorem_2_3 C K hdisj hne hcomp hrem hlf) := rfl

/-- The canonical embedding of `familyCollapseCompactification` is
`familyCollapseMap K ∘ C.emb`. -/
@[simp]
theorem emb_familyCollapseCompactification {X : Type u} {I : Type u}
    [TopologicalSpace X]
    (C : TopologicalSpace.HausdorffCompactification X) (K : I → Set C)
    (hdisj : Pairwise (Disjoint on K)) (hne : ∀ i, (K i).Nonempty)
    (hcomp : ∀ i, IsCompact (K i)) (hrem : ∀ i, K i ⊆ C.remainder)
    (hlf : LocallyFinite K) :
    (familyCollapseCompactification C K hdisj hne hcomp hrem hlf).emb =
      familyCollapseMap K ∘ C.emb := rfl

/-- The bundled collapse compactification `familyCollapseCompactification` is dominated by $C$. -/
theorem familyCollapseCompactification_le {X : Type u} {I : Type u}
    [TopologicalSpace X]
    (C : TopologicalSpace.HausdorffCompactification X) (K : I → Set C)
    (hdisj : Pairwise (Disjoint on K)) (hne : ∀ i, (K i).Nonempty)
    (hcomp : ∀ i, IsCompact (K i)) (hrem : ∀ i, K i ⊆ C.remainder)
    (hlf : LocallyFinite K) :
    familyCollapseCompactification C K hdisj hne hcomp hrem hlf ≤ C :=
  ⟨⟨⟨familyCollapseMap K, continuous_familyCollapseMap K⟩, fun _ ↦ rfl⟩⟩

/-- **Magill's collapse construction (bundled)**: when $I : \mathrm{Type}\ u$, there exists a
bundled Hausdorff compactification $C'$ of $X$ with carrier `FamilyCollapse K` dominated by $C$
along the continuous collapsing map `familyCollapseMap K`. -/
theorem theorem_2_3_bundled {X : Type u} {I : Type u} [TopologicalSpace X]
    (C : TopologicalSpace.HausdorffCompactification X) (K : I → Set C)
    (hdisj : Pairwise (Disjoint on K)) (hne : ∀ i, (K i).Nonempty)
    (hcomp : ∀ i, IsCompact (K i)) (hrem : ∀ i, K i ⊆ C.remainder)
    (hlf : LocallyFinite K) :
    ∃ C' : TopologicalSpace.HausdorffCompactification X,
      C'.carrier = FamilyCollapse K ∧ C' ≤ C ∧ Continuous (familyCollapseMap K) ∧
        (∀ {y : C} (hy : y ∉ ⋃ i, K i), familyCollapseMap K y = Sum.inl ⟨y, hy⟩) ∧
        (∀ {i : I} {y : C}, y ∈ K i → familyCollapseMap K y = familyCollapsePoint K i) :=
  ⟨familyCollapseCompactification C K hdisj hne hcomp hrem hlf, rfl,
    familyCollapseCompactification_le C K hdisj hne hcomp hrem hlf,
    continuous_familyCollapseMap K,
    fun {_} hy ↦ familyCollapseMap_of_notMem hy,
    fun {_ _} hy ↦ familyCollapseMap_of_mem hdisj hy⟩

end FamilyCollapse

end Papers.arxiv_1904_02009

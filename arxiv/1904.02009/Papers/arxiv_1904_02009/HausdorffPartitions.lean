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

import Mathlib.Data.Rat.Init

/-!
# Hausdorff Partitions and Quotient Compactifications

This module formalizes Section 3 (*Hausdorff partitions*) of S. Ramkumar and C. Ganesa Moorthy,
"Hausdorffness of General Compactifications" (`arXiv:1904.02009`), under standard Lean axioms.

Given a partition $\pi$ of a topological space $Y$, we construct the induced equivalence relation
`partitionSetoid`, the quotient space `PartitionQuotient`, and the canonical projection
`partitionQuotientMk`, proving that `Setoid.IsSaturated` coincides with being a union of members of
$\pi$. We define upper-semicontinuous (Hausdorff) partitions `IsUpperSemicontinuousPartition`,
prove that on any $\mathrm{T}_1$ space every member of an upper-semicontinuous partition is closed
(and hence compact when $Y$ is compact Hausdorff), and establish the necessary and sufficient
condition for a partition quotient of any Hausdorff compactification $\alpha X$—and in particular
the Stone--Čech compactification $\beta X$—to form a Hausdorff compactification of $X$, together
with sharpness witnesses when singleton interior fibers or compact classes fail.

## Main declarations

- `partitionSetoid`, `PartitionQuotient`, `partitionQuotientMk`, `isSaturated_partitionSetoid_iff`,
  `equivClass_partitionSetoid_eq`: quotient setoid, projection, and saturation equivalence for set
  partitions.
- `IsUpperSemicontinuousPartition`, `isUpperSemicontinuousPartition_def`,
  `isUpperSemicontinuousPartition_iff`: upper-semicontinuous partition predicate.
- `isClosed_of_mem_of_isUpperSemicontinuousPartition`,
  `isCompact_of_mem_of_isUpperSemicontinuousPartition`,
  `t2Space_partitionQuotient_iff_isUpperSemicontinuousPartition`: closedness/compactness of classes
  and Hausdorff quotient characterization on compact Hausdorff spaces.
- `isHausdorffCompactification_partitionQuotient_iff_of_compact_of_singleton`: general
  compactification quotient characterization (Section 3, extending from $\beta X$ to arbitrary
  Hausdorff compactifications $\alpha X$).
- `theorem_3_1`: Stone--Čech quotient characterization (Theorem 3.1 of `arXiv:1904.02009`).
- `isHausdorffCompactification_partitionQuotient_iff`,
  `not_isHausdorffCompactification_of_not_singleton_fiber`,
  `not_isHausdorffCompactification_of_noncompact_class`: unrestricted characterization and sharpness
  witnesses.

## Source correspondence

- `main.tex`, Section 3 (*Hausdorff partitions*):
  - Upper-semicontinuous / Hausdorff partition condition: `IsUpperSemicontinuousPartition`,
    `isSaturated_partitionSetoid_iff`.
  - Theorem 3.1: `theorem_3_1` (specialized to `StoneCech X`), derived from the general
    compactification characterization
    `isHausdorffCompactification_partitionQuotient_iff_of_compact_of_singleton` (Section 3 remark
    replacing $\beta X$ with an arbitrary compactification $\alpha X$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1904_02009

open Filter Function Set Topology

universe u v

/-! ### 1. Partition quotients and saturation bridge -/

section PartitionQuotient

/-- A subset `s` of `Y` is saturated with respect to a setoid `r` if it is closed under `r`. -/
def _root_.Setoid.IsSaturated {Y : Type*} (r : Setoid Y) (s : Set Y) : Prop :=
  ∀ ⦃x y : Y⦄, r x y → x ∈ s → y ∈ s

private lemma isSaturated_preimage_quotientMk {Y : Type*} (r : Setoid Y)
    (s : Set (Quotient r)) : r.IsSaturated (Quotient.mk r ⁻¹' s) := by
  intro x y hxy hx
  change Quotient.mk r y ∈ s
  rw [← (Quotient.sound hxy : Quotient.mk r x = Quotient.mk r y)]
  exact hx

private lemma t2Space_quotient_iff_hasSaturatedOpenSeparation {Y : Type*} [TopologicalSpace Y]
    {r : Setoid Y} :
    T2Space (Quotient r) ↔
      ∀ ⦃y₁ y₂ : Y⦄, ¬ r y₁ y₂ →
        ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ r.IsSaturated U ∧ r.IsSaturated V ∧
          y₁ ∈ U ∧ y₂ ∈ V ∧ Disjoint U V := by
  constructor
  · intro ht2 y₁ y₂ hny
    have hne : Quotient.mk r y₁ ≠ Quotient.mk r y₂ := fun h ↦ hny (Quotient.eq.mp h)
    obtain ⟨U, V, hUo, hVo, h1U, h2V, hUV⟩ := t2_separation hne
    refine ⟨Quotient.mk r ⁻¹' U, Quotient.mk r ⁻¹' V,
      hUo.preimage continuous_quotient_mk', hVo.preimage continuous_quotient_mk',
      isSaturated_preimage_quotientMk r U, isSaturated_preimage_quotientMk r V,
      h1U, h2V, hUV.preimage (Quotient.mk r)⟩
  · intro hsep
    refine ⟨fun x y ↦ Quotient.ind₂ (fun y₁ y₂ hne ↦ ?_) x y⟩
    have hny : ¬ r y₁ y₂ := fun h ↦ hne (Quotient.sound h)
    obtain ⟨U, V, hUo, hVo, hUsat, hVsat, hy₁, hy₂, hUV⟩ := hsep hny
    have hU_pre : Quotient.mk r ⁻¹' (Quotient.mk r '' U) = U := by
      ext z
      exact ⟨fun ⟨w, hw, hwz⟩ ↦ hUsat (Quotient.eq.mp hwz) hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
    have hV_pre : Quotient.mk r ⁻¹' (Quotient.mk r '' V) = V := by
      ext z
      exact ⟨fun ⟨w, hw, hwz⟩ ↦ hVsat (Quotient.eq.mp hwz) hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
    have hUo' : IsOpen (Quotient.mk r '' U) := by
      rw [isOpen_coinduced]
      change IsOpen (Quotient.mk r ⁻¹' (Quotient.mk r '' U))
      rw [hU_pre]
      exact hUo
    have hVo' : IsOpen (Quotient.mk r '' V) := by
      rw [isOpen_coinduced]
      change IsOpen (Quotient.mk r ⁻¹' (Quotient.mk r '' V))
      rw [hV_pre]
      exact hVo
    have hUV' : Disjoint (Quotient.mk r '' U) (Quotient.mk r '' V) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hxU, rfl⟩ ⟨y, hyV, hyx⟩
      exact Set.disjoint_left.mp hUV hxU (hVsat (Quotient.eq.mp hyx) hyV)
    exact ⟨Quotient.mk r '' U, Quotient.mk r '' V, hUo', hVo',
      ⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, rfl⟩, hUV'⟩

/-- The equivalence relation on `Y` induced by a set partition `π : Set (Set Y)`. -/
abbrev partitionSetoid {Y : Type v} (π : Set (Set Y)) (hπ : Setoid.IsPartition π) : Setoid Y :=
  Setoid.mkClasses π hπ.2

/-- The quotient space `Y / π` associated with a set partition `π : Set (Set Y)`. -/
abbrev PartitionQuotient {Y : Type v} (π : Set (Set Y)) (hπ : Setoid.IsPartition π) : Type v :=
  Quotient (partitionSetoid π hπ)

/-- The canonical quotient projection `Y → PartitionQuotient π hπ`. -/
def partitionQuotientMk {Y : Type v} (π : Set (Set Y)) (hπ : Setoid.IsPartition π) :
    Y → PartitionQuotient π hπ :=
  Quotient.mk (partitionSetoid π hπ)

/-- Definitional equality for `partitionQuotientMk`. -/
theorem partitionQuotientMk_def {Y : Type v} (π : Set (Set Y)) (hπ : Setoid.IsPartition π) :
    partitionQuotientMk π hπ = Quotient.mk (partitionSetoid π hπ) :=
  rfl

/-- The quotient projection `partitionQuotientMk π hπ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_partitionQuotientMk {Y : Type v} [TopologicalSpace Y]
    (π : Set (Set Y)) (hπ : Setoid.IsPartition π) :
    Continuous (partitionQuotientMk π hπ) :=
  continuous_quotient_mk'

/-- The quotient projection `partitionQuotientMk π hπ` is surjective. -/
theorem surjective_partitionQuotientMk {Y : Type v} (π : Set (Set Y))
    (hπ : Setoid.IsPartition π) :
    Function.Surjective (partitionQuotientMk π hπ) :=
  Quotient.mk_surjective

/-- Equality of images under `partitionQuotientMk π hπ` is equivalent to `partitionSetoid π hπ`. -/
@[simp, grind =]
theorem partitionQuotientMk_eq_iff {Y : Type v} (π : Set (Set Y)) (hπ : Setoid.IsPartition π)
    {y₁ y₂ : Y} :
    partitionQuotientMk π hπ y₁ = partitionQuotientMk π hπ y₂ ↔ partitionSetoid π hπ y₁ y₂ :=
  Quotient.eq

/-- Two elements of `Y` are related by `partitionSetoid π hπ` if and only if they belong to a
common member of `π`. -/
theorem partitionSetoid_iff {Y : Type v} (π : Set (Set Y)) (hπ : Setoid.IsPartition π)
    {x y : Y} :
    partitionSetoid π hπ x y ↔ ∃ A ∈ π, x ∈ A ∧ y ∈ A := by
  refine ⟨fun h ↦ ?_, fun ⟨A, hA, hx, hy⟩ B hB hxB ↦ ?_⟩
  · obtain ⟨A, ⟨hA, hx⟩, -⟩ := hπ.2 x
    exact ⟨A, hA, hx, h A hA hx⟩
  · rwa [Setoid.eq_of_mem_eqv_class hπ.2 hB hxB hA hx]

/-- Every equivalence class of `partitionSetoid π hπ` is a member of `π`. -/
theorem equivClass_partitionSetoid_mem {Y : Type v} (π : Set (Set Y))
    (hπ : Setoid.IsPartition π) (y : Y) :
    {x : Y | partitionSetoid π hπ x y} ∈ π :=
  Setoid.eqv_class_mem hπ.2

/-- A member `A ∈ π` containing `y` coincides with the equivalence class of `y` under
`partitionSetoid π hπ`. -/
theorem eq_equivClass_partitionSetoid_of_mem {Y : Type v} (π : Set (Set Y))
    (hπ : Setoid.IsPartition π) {A : Set Y} (hA : A ∈ π) {y : Y} (hy : y ∈ A) :
    A = {x : Y | partitionSetoid π hπ x y} :=
  Setoid.eq_eqv_class_of_mem hπ.2 hA hy

/-- Correspondence between members of `π` and equivalence classes of `partitionSetoid π hπ`. -/
theorem equivClass_partitionSetoid_eq {Y : Type v} (π : Set (Set Y))
    (hπ : Setoid.IsPartition π) :
    (∀ y : Y, {x : Y | partitionSetoid π hπ x y} ∈ π) ∧
      (∀ A ∈ π, ∃ y : Y, A = {x : Y | partitionSetoid π hπ x y}) :=
  ⟨fun _ ↦ Setoid.eqv_class_mem hπ.2, fun _ hA ↦ Setoid.exists_of_mem_partition hπ hA⟩

/-- A subset `V ⊆ Y` is saturated with respect to `partitionSetoid π hπ` if and only if `V` is a
union of members of `π`. -/
theorem isSaturated_partitionSetoid_iff {Y : Type v} (π : Set (Set Y))
    (hπ : Setoid.IsPartition π) {V : Set Y} :
    (partitionSetoid π hπ).IsSaturated V ↔ ∃ F ⊆ π, V = ⋃₀ F := by
  refine ⟨fun hV ↦ ⟨{A ∈ π | A ⊆ V}, fun _ hA ↦ hA.1, Set.ext fun x ↦ ?_⟩, ?_⟩
  · refine ⟨fun hxV ↦ ?_, fun ⟨A, ⟨_, hAV⟩, hxA⟩ ↦ hAV hxA⟩
    obtain ⟨A, ⟨hA, hxA⟩, -⟩ := hπ.2 x
    refine ⟨A, ⟨hA, fun z hzA ↦ hV ?_ hxV⟩, hxA⟩
    exact (partitionSetoid_iff π hπ).mpr ⟨A, hA, hxA, hzA⟩
  · rintro ⟨F, hFπ, rfl⟩ x y hxy ⟨A, hAF, hxA⟩
    exact ⟨A, hAF, hxy A (hFπ hAF) hxA⟩

end PartitionQuotient

/-! ### 2. Upper-semicontinuous partitions and Hausdorff quotients -/

section UpperSemicontinuous

/-- A family `π` of subsets of a topological space `Y` is an *upper-semicontinuous partition* if
every open neighborhood `U` of any `A ∈ π` contains an open neighborhood `V` of `A` that is a union
of members of `π`. -/
def IsUpperSemicontinuousPartition {Y : Type v} [TopologicalSpace Y] (π : Set (Set Y)) : Prop :=
  ∀ A ∈ π, ∀ U : Set Y, IsOpen U → A ⊆ U →
    ∃ V : Set Y, IsOpen V ∧ A ⊆ V ∧ V ⊆ U ∧ ∃ F ⊆ π, V = ⋃₀ F

/-- Definitional equality for `IsUpperSemicontinuousPartition`. -/
theorem isUpperSemicontinuousPartition_def {Y : Type v} [TopologicalSpace Y] (π : Set (Set Y)) :
    IsUpperSemicontinuousPartition π =
      (∀ A ∈ π, ∀ U : Set Y, IsOpen U → A ⊆ U →
        ∃ V : Set Y, IsOpen V ∧ A ⊆ V ∧ V ⊆ U ∧ ∃ F ⊆ π, V = ⋃₀ F) :=
  rfl

/-- Unfolding equivalence for `IsUpperSemicontinuousPartition`. -/
@[simp, grind =]
theorem isUpperSemicontinuousPartition_iff {Y : Type v} [TopologicalSpace Y] (π : Set (Set Y)) :
    IsUpperSemicontinuousPartition π ↔
      ∀ A ∈ π, ∀ U : Set Y, IsOpen U → A ⊆ U →
        ∃ V : Set Y, IsOpen V ∧ A ⊆ V ∧ V ⊆ U ∧ ∃ F ⊆ π, V = ⋃₀ F :=
  Iff.rfl

/-- Characterization of `IsUpperSemicontinuousPartition` in terms of `partitionSetoid`-saturated
open neighborhoods. -/
theorem isUpperSemicontinuousPartition_iff_isSaturated {Y : Type v} [TopologicalSpace Y]
    (π : Set (Set Y)) (hπ : Setoid.IsPartition π) :
    IsUpperSemicontinuousPartition π ↔
      ∀ A ∈ π, ∀ U : Set Y, IsOpen U → A ⊆ U →
        ∃ V : Set Y, IsOpen V ∧ A ⊆ V ∧ V ⊆ U ∧ (partitionSetoid π hπ).IsSaturated V := by
  simp only [isUpperSemicontinuousPartition_iff, isSaturated_partitionSetoid_iff]

/-- On any $\mathrm{T}_1$ space $Y$, every member of an upper-semicontinuous partition $\pi$ is
closed in $Y$. -/
theorem isClosed_of_mem_of_isUpperSemicontinuousPartition {Y : Type v} [TopologicalSpace Y]
    [T1Space Y] {π : Set (Set Y)} (hπ : Setoid.IsPartition π)
    (husc : IsUpperSemicontinuousPartition π) {A : Set Y} (hA : A ∈ π) :
    IsClosed A := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  by_contra hyA
  obtain ⟨B, ⟨hB, hyB⟩, -⟩ := hπ.2 y
  obtain ⟨a, haA⟩ := Setoid.nonempty_of_mem_partition hπ hA
  have haB : a ∉ B := fun haB' ↦
    hyA (Setoid.eq_of_mem_eqv_class hπ.2 hA haA hB haB' ▸ hyB)
  have hBa : B ⊆ ({a} : Set Y)ᶜ := fun z hz hza ↦ haB (hza ▸ hz)
  obtain ⟨V, hVo, hBV, hVa, F, hFπ, hVF⟩ :=
    husc B hB ({a} : Set Y)ᶜ isOpen_compl_singleton hBa
  obtain ⟨z, hzV, hzA⟩ := mem_closure_iff.mp hy V hVo (hBV hyB)
  obtain ⟨C, hCF, hzC⟩ := hVF ▸ hzV
  have hAC : A = C := Setoid.eq_of_mem_eqv_class hπ.2 hA hzA (hFπ hCF) hzC
  exact hVa (hVF ▸ ⟨C, hCF, hAC ▸ haA⟩) rfl

/-- On any compact Hausdorff space $Y$, every member of an upper-semicontinuous partition $\pi$ is
compact. -/
theorem isCompact_of_mem_of_isUpperSemicontinuousPartition {Y : Type v} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {π : Set (Set Y)} (hπ : Setoid.IsPartition π)
    (husc : IsUpperSemicontinuousPartition π) {A : Set Y} (hA : A ∈ π) :
    IsCompact A :=
  (isClosed_of_mem_of_isUpperSemicontinuousPartition hπ husc hA).isCompact

private lemma t2Space_partitionQuotient_of_isCompact {Y : Type v} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (π : Set (Set Y)) (hπ : Setoid.IsPartition π)
    (hcomp : ∀ A ∈ π, IsCompact A) (husc : IsUpperSemicontinuousPartition π) :
    T2Space (PartitionQuotient π hπ) := by
  rw [t2Space_quotient_iff_hasSaturatedOpenSeparation]
  intro y₁ y₂ hny
  let A₁ : Set Y := {z : Y | partitionSetoid π hπ z y₁}
  let A₂ : Set Y := {z : Y | partitionSetoid π hπ z y₂}
  have hA₁ : A₁ ∈ π := equivClass_partitionSetoid_mem π hπ y₁
  have hA₂ : A₂ ∈ π := equivClass_partitionSetoid_mem π hπ y₂
  have hdA : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
    hny ((partitionSetoid π hπ).trans ((partitionSetoid π hπ).symm hz₁) hz₂)
  obtain ⟨U₁, U₂, hU₁, hU₂, hA₁U₁, hA₂U₂, hdU⟩ :=
    normal_separation (hcomp A₁ hA₁).isClosed (hcomp A₂ hA₂).isClosed hdA
  obtain ⟨V₁, hV₁o, hA₁V₁, hV₁U₁, hV₁sat⟩ :=
    (isUpperSemicontinuousPartition_iff_isSaturated π hπ).mp husc A₁ hA₁ U₁ hU₁ hA₁U₁
  obtain ⟨V₂, hV₂o, hA₂V₂, hV₂U₂, hV₂sat⟩ :=
    (isUpperSemicontinuousPartition_iff_isSaturated π hπ).mp husc A₂ hA₂ U₂ hU₂ hA₂U₂
  exact ⟨V₁, V₂, hV₁o, hV₂o, hV₁sat, hV₂sat,
    hA₁V₁ ((partitionSetoid π hπ).refl y₁), hA₂V₂ ((partitionSetoid π hπ).refl y₂),
    hdU.mono hV₁U₁ hV₂U₂⟩

/-- On a compact Hausdorff space $Y$, the quotient `PartitionQuotient π hπ` is Hausdorff if and
only if $\pi$ is an upper-semicontinuous partition. -/
theorem t2Space_partitionQuotient_iff_isUpperSemicontinuousPartition {Y : Type v}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (π : Set (Set Y)) (hπ : Setoid.IsPartition π) :
    T2Space (PartitionQuotient π hπ) ↔ IsUpperSemicontinuousPartition π := by
  refine ⟨fun ht2 A hA U hU hAU ↦ ?_, fun husc ↦ t2Space_partitionQuotient_of_isCompact π hπ
    (fun _ hA ↦ isCompact_of_mem_of_isUpperSemicontinuousPartition hπ husc hA) husc⟩
  let q := partitionQuotientMk π hπ
  have hqUc : IsClosed (q '' Uᶜ) :=
    ((isClosed_compl_iff.mpr hU).isCompact.image continuous_quotient_mk').isClosed
  refine ⟨q ⁻¹' (q '' Uᶜ)ᶜ, hqUc.isOpen_compl.preimage continuous_quotient_mk',
    fun z hzA ⟨w, hwU, hwz⟩ ↦ ?_,
    fun z hzV ↦ by_contra fun hzU ↦ hzV ⟨z, hzU, rfl⟩,
    (isSaturated_partitionSetoid_iff π hπ).mp (isSaturated_preimage_quotientMk _ _)⟩
  have hrel : partitionSetoid π hπ z w := (partitionSetoid π hπ).symm (Quotient.eq.mp hwz)
  exact hwU (hAU (hrel A hA hzA))

end UpperSemicontinuous

/-! ### 3. Hausdorff compactification characterizations for partition quotients -/

section CompactificationTheorems

private lemma isDenseEmbedding_comp_partitionQuotientMk {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {ι : X → Y}
    (hι : TopologicalSpace.IsHausdorffCompactification ι)
    (π : Set (Set Y)) (hπ : Setoid.IsPartition π)
    (ht2 : T2Space (PartitionQuotient π hπ)) (hsing : ∀ x : X, {ι x} ∈ π) :
    IsDenseEmbedding (partitionQuotientMk π hπ ∘ ι) := by
  have := hι.compactSpace
  let q := partitionQuotientMk π hπ
  have hinj : Function.Injective (q ∘ ι) := fun x₁ x₂ h ↦ by
    have hrel : partitionSetoid π hπ (ι x₁) (ι x₂) := Quotient.eq.mp h
    have hmem : ι x₂ ∈ ({ι x₁} : Set Y) := hrel {ι x₁} (hsing x₁) (Set.mem_singleton (ι x₁))
    exact hι.injective (Set.mem_singleton_iff.mp hmem).symm
  have hind : IsInducing (q ∘ ι) := by
    rw [isInducing_iff, TopologicalSpace.ext_iff_isClosed]
    intro F
    rw [isClosed_induced_iff]
    refine ⟨fun hF ↦ ?_,
      fun ⟨T, hT, hTF⟩ ↦ hTF ▸ hT.preimage (continuous_quotient_mk'.comp hι.continuous)⟩
    obtain ⟨K, hK, rfl⟩ := hι.isEmbedding.isInducing.isClosed_iff.mp hF
    refine ⟨q '' K, continuous_quotient_mk'.isClosedMap K hK, Set.ext fun x ↦ ?_⟩
    refine ⟨fun ⟨y, hyK, hyx⟩ ↦ ?_, fun hx ↦ ⟨ι x, hx, rfl⟩⟩
    have hrel : partitionSetoid π hπ (ι x) y := Quotient.eq.mp hyx.symm
    have hy_eq : y = ι x :=
      Set.mem_singleton_iff.mp (hrel {ι x} (hsing x) (Set.mem_singleton (ι x)))
    exact Set.mem_preimage.mpr (hy_eq ▸ hyK)
  exact { hind with
    dense := Quotient.mk_surjective.denseRange.comp hι.denseRange continuous_quotient_mk',
    injective := hinj }

/-- **General compactification partition theorem**: for any Hausdorff compactification
$\iota : X \to Y$ and any partition $\pi$ of $Y$ into compact sets with singleton interior fibers
$\{\iota(x)\} \in \pi$, the quotient map `partitionQuotientMk π hπ ∘ ι` is a Hausdorff
compactification of $X$ if and only if $\pi$ is an upper-semicontinuous partition. -/
theorem isHausdorffCompactification_partitionQuotient_iff_of_compact_of_singleton
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {ι : X → Y}
    (hι : TopologicalSpace.IsHausdorffCompactification ι)
    (π : Set (Set Y)) (hπ : Setoid.IsPartition π)
    (hcomp : ∀ A ∈ π, IsCompact A) (hsing : ∀ x : X, {ι x} ∈ π) :
    TopologicalSpace.IsHausdorffCompactification (partitionQuotientMk π hπ ∘ ι) ↔
      IsUpperSemicontinuousPartition π := by
  have := hι.compactSpace
  have := hι.t2Space
  refine ⟨fun hquot ↦
    (t2Space_partitionQuotient_iff_isUpperSemicontinuousPartition π hπ).mp hquot.t2Space,
    fun husc ↦ ?_⟩
  have ht2 : T2Space (PartitionQuotient π hπ) :=
    t2Space_partitionQuotient_of_isCompact π hπ hcomp husc
  exact ⟨Quotient.compactSpace, ht2,
    isDenseEmbedding_comp_partitionQuotientMk hι π hπ ht2 hsing⟩

/-- **Stone--Čech Hausdorff partition characterization**: for a Tychonoff space $X$ and a
partition $\pi$ of $\beta X$ into compact subsets containing $\{\eta_X(x)\}$ for every $x \in X$,
the quotient space $\beta X / \pi$ is a Hausdorff compactification of $X$ if and only if every open
neighborhood of each $A \in \pi$ contains a $\pi$-saturated open neighborhood of $A$. -/
theorem theorem_3_1 {X : Type u} [TopologicalSpace X] [T35Space X]
    (π : Set (Set (StoneCech X))) (hπ : Setoid.IsPartition π)
    (hcomp : ∀ A ∈ π, IsCompact A) (hsing : ∀ x : X, {stoneCechUnit x} ∈ π) :
    TopologicalSpace.IsHausdorffCompactification (partitionQuotientMk π hπ ∘ stoneCechUnit) ↔
      ∀ A ∈ π, ∀ U : Set (StoneCech X), IsOpen U → A ⊆ U →
        ∃ V : Set (StoneCech X), IsOpen V ∧ A ⊆ V ∧ V ⊆ U ∧ ∃ F ⊆ π, V = ⋃₀ F :=
  isHausdorffCompactification_partitionQuotient_iff_of_compact_of_singleton
    TopologicalSpace.isHausdorffCompactification_stoneCechUnit π hπ hcomp hsing

/-- **Unrestricted compactification quotient characterization (general codomain)**: without
assuming compactness of classes or singleton interior fibers upfront,
`partitionQuotientMk π hπ ∘ ι` is a Hausdorff compactification of $X$ if and only if every member of
$\pi$ is compact, every $\{\iota(x)\}$ belongs to $\pi$, and $\pi$ is upper-semicontinuous. -/
theorem isHausdorffCompactification_comp_partitionQuotientMk_iff
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {ι : X → Y}
    (hι : TopologicalSpace.IsHausdorffCompactification ι)
    (π : Set (Set Y)) (hπ : Setoid.IsPartition π) :
    TopologicalSpace.IsHausdorffCompactification (partitionQuotientMk π hπ ∘ ι) ↔
      (∀ A ∈ π, IsCompact A) ∧ (∀ x : X, {ι x} ∈ π) ∧ IsUpperSemicontinuousPartition π := by
  have := hι.compactSpace
  have := hι.t2Space
  refine ⟨fun hquot ↦ ?_, fun ⟨hcomp, hsing, husc⟩ ↦
    (isHausdorffCompactification_partitionQuotient_iff_of_compact_of_singleton
      hι π hπ hcomp hsing).mpr husc⟩
  have := hquot.t2Space
  have hcomp : ∀ A ∈ π, IsCompact A := fun A hA ↦ by
    obtain ⟨y, hyA⟩ := Setoid.nonempty_of_mem_partition hπ hA
    have hpre : partitionQuotientMk π hπ ⁻¹' {partitionQuotientMk π hπ y} = A := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, partitionQuotientMk_eq_iff]
      rw [eq_equivClass_partitionSetoid_of_mem π hπ hA hyA]
      rfl
    exact hpre ▸ (isClosed_singleton.preimage continuous_quotient_mk').isCompact
  have hsing : ∀ x : X, {ι x} ∈ π := fun x ↦ by
    have hpre := hι.preimage_singleton_apply_eq hquot continuous_quotient_mk' rfl x
    have heq : {z : Y | partitionSetoid π hπ z (ι x)} = {ι x} := by
      rw [← hpre]
      ext z
      change partitionSetoid π hπ z (ι x) ↔
        partitionQuotientMk π hπ z = partitionQuotientMk π hπ (ι x)
      rw [partitionQuotientMk_eq_iff]
    exact heq ▸ equivClass_partitionSetoid_mem π hπ (ι x)
  exact ⟨hcomp, hsing,
    (isHausdorffCompactification_partitionQuotient_iff_of_compact_of_singleton
      hι π hπ hcomp hsing).mp hquot⟩

/-- **Unrestricted Stone--Čech quotient characterization**: without assuming compactness of classes
or singleton interior fibers upfront, `partitionQuotientMk π hπ ∘ stoneCechUnit` is a Hausdorff
compactification of $X$ if and only if every member of $\pi$ is compact, every $\{\eta_X(x)\}$
belongs to $\pi$, and $\pi$ is upper-semicontinuous. -/
theorem isHausdorffCompactification_partitionQuotient_iff
    {X : Type u} [TopologicalSpace X] [T35Space X]
    (π : Set (Set (StoneCech X))) (hπ : Setoid.IsPartition π) :
    TopologicalSpace.IsHausdorffCompactification (partitionQuotientMk π hπ ∘ stoneCechUnit) ↔
      (∀ A ∈ π, IsCompact A) ∧
      (∀ x : X, {stoneCechUnit x} ∈ π) ∧
      IsUpperSemicontinuousPartition π :=
  isHausdorffCompactification_comp_partitionQuotientMk_iff
    TopologicalSpace.isHausdorffCompactification_stoneCechUnit π hπ

end CompactificationTheorems

/-! ### 4. Sharpness witnesses -/

section SharpnessWitnesses

/-- **Sharpness witness for singleton interior fibers**: on `Bool` with the indiscrete partition
`π = {Set.univ}`, every member of `π` is compact and `π` is upper-semicontinuous, yet singleton
interior fibers fail and `PartitionQuotient π hπ` is not a Hausdorff compactification of `Bool`. -/
theorem not_isHausdorffCompactification_of_not_singleton_fiber :
    ∃ (π : Set (Set Bool)) (hπ : Setoid.IsPartition π),
      (∀ A ∈ π, IsCompact A) ∧
      IsUpperSemicontinuousPartition π ∧
      ¬ (∀ x : Bool, ({id x} : Set Bool) ∈ π) ∧
      ¬ TopologicalSpace.IsHausdorffCompactification (partitionQuotientMk π hπ ∘ id) := by
  let π : Set (Set Bool) := {Set.univ}
  have hπ : Setoid.IsPartition π :=
    ⟨fun h ↦ absurd (Set.mem_univ true) (h ▸ Set.notMem_empty true),
      fun a ↦ ⟨Set.univ, ⟨Set.mem_singleton _, Set.mem_univ a⟩, fun _ ⟨hb, _⟩ ↦ hb⟩⟩
  refine ⟨π, hπ, fun A hA ↦ (Set.mem_singleton_iff.mp hA) ▸ isCompact_univ,
    fun A hA U _ hAU ↦ ?_, fun hsing ↦ ?_, fun hquot ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hA
    subst hA
    exact ⟨Set.univ, isOpen_univ, Subset.rfl, hAU,
      {Set.univ}, Subset.rfl, (Set.sUnion_singleton _).symm⟩
  · have htrue : ({true} : Set Bool) = Set.univ := Set.mem_singleton_iff.mp (hsing true)
    have hmem : false ∈ ({true} : Set Bool) := htrue ▸ Set.mem_univ false
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp hmem)
  · have hrel : partitionSetoid π hπ true false :=
      fun A hA _ ↦ (Set.mem_singleton_iff.mp hA) ▸ Set.mem_univ false
    have heq : (partitionQuotientMk π hπ ∘ id) true = (partitionQuotientMk π hπ ∘ id) false :=
      Quotient.sound hrel
    exact Bool.false_ne_true (hquot.injective heq).symm

/-- The closed unit square $[0, 1] \times [0, 1]$. -/
abbrev UnitSquare : Type := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1

/-- The upper half-open unit square $[0, 1] \times (0, 1]$. -/
abbrev UpperUnitSquare : Type := {p : UnitSquare // (0 : ℝ) < p.2.1}

/-- The rational bottom edge $(\mathbb{Q} \cap [0, 1]) \times \{0\}$ of `UnitSquare`. -/
def rationalBottomSegment : Set UnitSquare :=
  {p : UnitSquare | p.2.1 = 0 ∧ ¬ Irrational p.1.1}

/-- The irrational bottom edge $((\mathbb{R} \setminus \mathbb{Q}) \cap [0, 1]) \times \{0\}$ of
`UnitSquare`. -/
def irrationalBottomSegment : Set UnitSquare :=
  {p : UnitSquare | p.2.1 = 0 ∧ Irrational p.1.1}

/-- The partition of `UnitSquare` into singletons on `UpperUnitSquare` together with
`rationalBottomSegment` and `irrationalBottomSegment` on the bottom edge. -/
def unitSquareBottomPartition : Set (Set UnitSquare) :=
  Set.range (fun x : UpperUnitSquare ↦ ({x.1} : Set UnitSquare)) ∪
    {rationalBottomSegment, irrationalBottomSegment}

private lemma exists_rat_mem_of_mem_open_prod {V : Set UnitSquare} (hV : IsOpen V)
    (x₀ : Set.Icc (0 : ℝ) 1) (hx₀ : (x₀, (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ∈ V) :
    ∃ (q : ℚ) (hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1),
      ((⟨q, hq⟩ : Set.Icc (0 : ℝ) 1), (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ∈ V := by
  rcases isOpen_prod_iff.mp hV x₀ ⟨0, by norm_num⟩ hx₀ with
    ⟨W₁, W₂, hW₁, _, hx₀W₁, h0W₂, hW⟩
  rcases isOpen_induced_iff.mp hW₁ with ⟨U₁, hU₁, rfl⟩
  rcases Metric.isOpen_iff.mp hU₁ x₀.1 hx₀W₁ with ⟨ε, hε, hball⟩
  have hx0_nonneg : (0 : ℝ) ≤ x₀.1 := x₀.2.1
  have hx0_le_one : x₀.1 ≤ 1 := x₀.2.2
  have hab : max 0 (x₀.1 - ε / 2) < min 1 (x₀.1 + ε / 2) := by
    simp only [lt_min_iff, max_lt_iff]
    refine ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rcases exists_rat_btwn hab with ⟨q, haq, hqb⟩
  have hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (le_max_left _ _) haq.le, le_trans hqb.le (min_le_left _ _)⟩
  refine ⟨q, hq, hW ⟨hball ?_, h0W₂⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right 0 (x₀.1 - ε / 2)], by linarith [min_le_right 1 (x₀.1 + ε / 2)]⟩

/-- The canonical inclusion `UpperUnitSquare → UnitSquare` is a Hausdorff compactification. -/
theorem isHausdorffCompactification_upperUnitSquare :
    TopologicalSpace.IsHausdorffCompactification (Subtype.val : UpperUnitSquare → UnitSquare) := by
  refine ⟨inferInstance, inferInstance, { IsEmbedding.subtypeVal with dense := fun p ↦ ?_ }⟩
  rw [mem_closure_iff]
  intro V hV hpV
  by_cases hp : (0 : ℝ) < p.2.1
  · exact ⟨p, hpV, ⟨p, hp⟩, rfl⟩
  · have hp0 : p.2 = ⟨0, by norm_num⟩ :=
      Subtype.ext (le_antisymm (not_lt.mp hp) p.2.2.1)
    have hpV' : (p.1, (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ∈ V := by
      rw [← hp0]
      exact hpV
    rcases isOpen_prod_iff.mp hV p.1 ⟨0, by norm_num⟩ hpV' with
      ⟨W₁, W₂, _, hW₂, hp₁W₁, h0W₂, hW⟩
    rcases isOpen_induced_iff.mp hW₂ with ⟨U₂, hU₂, rfl⟩
    rcases Metric.isOpen_iff.mp hU₂ (0 : ℝ) h0W₂ with ⟨ε, hε, hball⟩
    let t : ℝ := min 1 (ε / 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hε)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, min_le_left _ _⟩
    have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    exact ⟨(p.1, ⟨t, ht_mem⟩), hW ⟨hp₁W₁, hball ht_ball⟩, ⟨(p.1, ⟨t, ht_mem⟩), ht_pos⟩, rfl⟩

/-- `unitSquareBottomPartition` is a partition of `UnitSquare`. -/
theorem isPartition_unitSquareBottomPartition :
    Setoid.IsPartition unitSquareBottomPartition := by
  refine ⟨fun h ↦ ?_, fun p ↦ ?_⟩
  · rcases h with ⟨x, hx⟩ | hq | hi
    · dsimp only at hx
      exact absurd (Set.mem_singleton x.1) (hx ▸ Set.notMem_empty x.1)
    · have hmem : ((⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1),
          (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ∈ rationalBottomSegment :=
        ⟨rfl, by simp⟩
      exact absurd hmem (hq ▸ Set.notMem_empty _)
    · obtain ⟨r, hr_irr, hr0, hr1⟩ := exists_irrational_btwn (by norm_num : (0 : ℝ) < 1)
      have hmem : ((⟨r, ⟨hr0.le, hr1.le⟩⟩ : Set.Icc (0 : ℝ) 1),
          (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ∈ irrationalBottomSegment :=
        ⟨rfl, hr_irr⟩
      exact absurd hmem (hi ▸ Set.notMem_empty _)
  · by_cases hp : (0 : ℝ) < p.2.1
    · refine ⟨{p}, ⟨Or.inl ⟨⟨p, hp⟩, rfl⟩, Set.mem_singleton p⟩, fun B ⟨hB, hpB⟩ ↦ ?_⟩
      rcases hB with ⟨x, rfl⟩ | rfl | rfl
      · exact congrArg singleton (Set.mem_singleton_iff.mp hpB).symm
      · exact absurd hpB.1 hp.ne'
      · exact absurd hpB.1 hp.ne'
    · have hp0 : p.2.1 = 0 := le_antisymm (not_lt.mp hp) p.2.2.1
      by_cases hirr : Irrational p.1.1
      · refine ⟨irrationalBottomSegment, ⟨Or.inr (Or.inr rfl), hp0, hirr⟩, fun B ⟨hB, hpB⟩ ↦ ?_⟩
        rcases hB with ⟨x, rfl⟩ | rfl | rfl
        · exact absurd ((Set.mem_singleton_iff.mp hpB) ▸ x.2) hp
        · exact absurd hirr hpB.2
        · rfl
      · refine ⟨rationalBottomSegment, ⟨Or.inr (Or.inl rfl), hp0, hirr⟩, fun B ⟨hB, hpB⟩ ↦ ?_⟩
        rcases hB with ⟨x, rfl⟩ | rfl | rfl
        · exact absurd ((Set.mem_singleton_iff.mp hpB) ▸ x.2) hp
        · rfl
        · exact absurd hpB.2 hirr

/-- Every point of `UpperUnitSquare` forms a singleton member of `unitSquareBottomPartition`. -/
theorem singleton_mem_unitSquareBottomPartition (x : UpperUnitSquare) :
    ({x.1} : Set UnitSquare) ∈ unitSquareBottomPartition :=
  Or.inl ⟨x, rfl⟩

/-- `rationalBottomSegment` is not compact in `UnitSquare`. -/
theorem not_isCompact_rationalBottomSegment : ¬ IsCompact rationalBottomSegment := by
  intro hcomp
  have hcl : IsClosed rationalBottomSegment := hcomp.isClosed
  obtain ⟨r, hr_irr, hr0, hr1⟩ := exists_irrational_btwn (by norm_num : (0 : ℝ) < 1)
  let p : UnitSquare := (⟨r, ⟨hr0.le, hr1.le⟩⟩, ⟨0, by norm_num⟩)
  have hp_cl : p ∈ closure rationalBottomSegment := by
    rw [mem_closure_iff]
    intro V hV hpV
    obtain ⟨q, hq, hmem⟩ := exists_rat_mem_of_mem_open_prod hV p.1 hpV
    exact ⟨_, hmem, rfl, Rat.not_irrational q⟩
  have hp_mem : p ∈ rationalBottomSegment := hcl.closure_eq ▸ hp_cl
  exact hp_mem.2 hr_irr

/-- The quotient of `UnitSquare` by `unitSquareBottomPartition` is not Hausdorff. -/
theorem not_t2Space_unitSquareBottomPartition :
    ¬ T2Space
      (PartitionQuotient unitSquareBottomPartition isPartition_unitSquareBottomPartition) := by
  intro ht2
  rw [t2Space_quotient_iff_hasSaturatedOpenSeparation] at ht2
  obtain ⟨r, hr_irr, hr0, hr1⟩ := exists_irrational_btwn (by norm_num : (0 : ℝ) < 1)
  let p₀ : UnitSquare := (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)
  let p₁ : UnitSquare := (⟨r, ⟨hr0.le, hr1.le⟩⟩, ⟨0, by norm_num⟩)
  have hp₀_mem : p₀ ∈ rationalBottomSegment := ⟨rfl, by dsimp [p₀]; simp⟩
  have hq_mem : rationalBottomSegment ∈ unitSquareBottomPartition := Or.inr (Or.inl rfl)
  have hrel :
      ¬ partitionSetoid unitSquareBottomPartition isPartition_unitSquareBottomPartition p₀ p₁ :=
    fun h ↦ (h rationalBottomSegment hq_mem hp₀_mem).2 hr_irr
  obtain ⟨V₀, V₁, _, hV₁, hV₀sat, _, hp₀V₀, hp₁V₁, hd⟩ := ht2 hrel
  obtain ⟨q, hq, hmem₁⟩ := exists_rat_mem_of_mem_open_prod hV₁ p₁.1 hp₁V₁
  have hrel₀ : partitionSetoid unitSquareBottomPartition isPartition_unitSquareBottomPartition
      p₀ (⟨q, hq⟩, ⟨0, by norm_num⟩) :=
    (partitionSetoid_iff unitSquareBottomPartition isPartition_unitSquareBottomPartition).mpr
      ⟨rationalBottomSegment, hq_mem, hp₀_mem, rfl, Rat.not_irrational q⟩
  exact Set.disjoint_left.mp hd (hV₀sat hrel₀ hp₀V₀) hmem₁

/-- **Sharpness witness for non-compact remainder classes**: on `UpperUnitSquare` inside
`UnitSquare` with `unitSquareBottomPartition` (partitioning the bottom edge into rational and
irrational segments), singleton interior fibers hold, yet `rationalBottomSegment` is non-compact,
upper-semicontinuity fails, and `PartitionQuotient` is not Hausdorff (hence not a Hausdorff
compactification of `UpperUnitSquare`). -/
theorem not_isHausdorffCompactification_of_noncompact_class :
    ∃ (π : Set (Set UnitSquare)) (hπ : Setoid.IsPartition π),
      (∀ x : UpperUnitSquare, ({x.1} : Set UnitSquare) ∈ π) ∧
      ¬ (∀ A ∈ π, IsCompact A) ∧
      ¬ IsUpperSemicontinuousPartition π ∧
      ¬ T2Space (PartitionQuotient π hπ) ∧
      ¬ TopologicalSpace.IsHausdorffCompactification
        (partitionQuotientMk π hπ ∘ (Subtype.val : UpperUnitSquare → UnitSquare)) := by
  refine ⟨unitSquareBottomPartition, isPartition_unitSquareBottomPartition,
    singleton_mem_unitSquareBottomPartition, ?_, ?_,
    not_t2Space_unitSquareBottomPartition, fun hquot ↦
      not_t2Space_unitSquareBottomPartition hquot.t2Space⟩
  · intro hcomp
    exact not_isCompact_rationalBottomSegment (hcomp rationalBottomSegment (Or.inr (Or.inl rfl)))
  · intro husc
    exact not_isCompact_rationalBottomSegment
      (isCompact_of_mem_of_isUpperSemicontinuousPartition isPartition_unitSquareBottomPartition husc
        (Or.inr (Or.inl rfl)))

end SharpnessWitnesses

end Papers.arxiv_1904_02009

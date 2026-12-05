module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sh. A. Ayupov, A. A. Zaitov, "On a metric
   on the space of monetary risk measures", arXiv:1906.11205v1, https://arxiv.org/abs/1906.11205.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1906_11205.Defs
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Maps.Basic

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.TietzeExtension

/-!
# $A$-Subspace Hahn–Banach Extension, Functorial Embeddings, Concentration, and Support

This module develops the Section 1 extension, functorial, and support theory of normed monetary
risk measures (`O(X)`) from Sh. A. Ayupov and A. A. Zaitov, "On a metric on the space of monetary
risk measures" (`arXiv:1906.11205v1`):

1. **$A$-subspaces and Hahn–Banach extension**: `IsASubspace`, the explicit infimal extension
   `hahnBanachExtension` of a monotone, cash-translation equivariant, unit-normalized functional
   on an $A$-subspace `L ⊆ C(X, ℝ)` for compact `X`, and `exists_extension_of_isASubspace`.
2. **Functorial surjectivity and embedding**: `functorMap_surjective_of_surjective` for continuous
   surjections on compact spaces, and `isEmbedding_functorMap_of_isEmbedding` for embeddings
   between compact Hausdorff spaces.
3. **Concentration and support**: `IsConcentratedOn`, Radul's restriction characterization
   `isConcentratedOn_iff_eqOn`, order monotonicity on concentrated sets
   `IsConcentratedOn.le_of_leOn`, closure under binary intersections `IsConcentratedOn.inter`,
   the minimal closed supporting set `support μ`, its compactness, nonemptiness, concentration
   `isConcentratedOn_support`, Dirac support `support_dirac`, and functorial support inclusion
   `support_functorMap_subset`.
4. **Support equivalence**: `restrictToSupport` and `support_equiv_iff`, showing that two normed
   monetary risk measures on a compact Hausdorff space coincide if and only if they have the same
   support and agree under the canonical homeomorphism between their supports.

## Main declarations

* `Papers.arxiv_1906_11205.IsASubspace`: subsets of `C(X, ℝ)` containing `0` and closed under
  adding real constants.
* `Papers.arxiv_1906_11205.hahnBanachExtension`,
  `Papers.arxiv_1906_11205.exists_extension_of_isASubspace`: Hahn–Banach extension theorem for
  normed monetary risk measures on $A$-subspaces.
* `Papers.arxiv_1906_11205.functorMap_surjective_of_surjective`,
  `Papers.arxiv_1906_11205.isEmbedding_functorMap_of_isEmbedding`: preservation of surjections
  and topological embeddings by `functorMap`.
* `Papers.arxiv_1906_11205.IsConcentratedOn`,
  `Papers.arxiv_1906_11205.isConcentratedOn_iff_eqOn`,
  `Papers.arxiv_1906_11205.IsConcentratedOn.inter`: concentration on closed subsets.
* `Papers.arxiv_1906_11205.support`, `Papers.arxiv_1906_11205.isConcentratedOn_support`,
  `Papers.arxiv_1906_11205.support_nonempty`, `Papers.arxiv_1906_11205.support_dirac`,
  `Papers.arxiv_1906_11205.support_functorMap_subset`,
  `Papers.arxiv_1906_11205.support_eq_singleton_iff`: support of a normed monetary risk measure.
* `Papers.arxiv_1906_11205.restrictToSupport`, `Papers.arxiv_1906_11205.support_equiv_iff`:
  characterization of equality via support and restriction.

## Source correspondence

* Section 1 ($A$-subspace Hahn–Banach extension): `IsASubspace`, `hahnBanachExtension`,
  `hahnBanachExtension_apply_of_mem`, `exists_extension_of_isASubspace`.
* Section 1 (functorial surjectivity and embeddings): `functorMap_surjective_of_surjective`,
  `isEmbedding_functorMap_of_isEmbedding`.
* Section 1 (Radul 1998 Lemma 4, concentration and support): `IsConcentratedOn`,
  `isConcentratedOn_iff_eqOn`, `IsConcentratedOn.le_of_leOn`, `IsConcentratedOn.inter`, `support`,
  `isClosed_support`, `isCompact_support`, `isConcentratedOn_support`, `support_nonempty`,
  `support_subset_iff`, `support_subset_iff_eqOn`, `le_of_leOn_support`, `support_dirac`,
  `support_functorMap_subset`, `support_eq_singleton_iff`.
* Section 1 (Proposition 1.2): `restrictToSupport`, `functorMap_restrictToSupport`,
  `support_equiv_iff`.
-/

@[expose] public section

namespace Papers.arxiv_1906_11205

/-! ### $A$-subspaces and Hahn–Banach extension -/

section ASubspaceAndExtension

/-- A subset `L` of `C(X, ℝ)` is an **$A$-subspace** if it contains `0` and is closed under
addition of real constant functions. -/
def IsASubspace {X : Type*} [TopologicalSpace X] (L : Set C(X, ℝ)) : Prop :=
  (0 : C(X, ℝ)) ∈ L ∧ ∀ φ ∈ L, ∀ c : ℝ, φ + ContinuousMap.const X c ∈ L

/-- Definitional equality for `IsASubspace`. -/
lemma isASubspace_def {X : Type*} [TopologicalSpace X] (L : Set C(X, ℝ)) :
    IsASubspace L =
      ((0 : C(X, ℝ)) ∈ L ∧ ∀ φ ∈ L, ∀ c : ℝ, φ + ContinuousMap.const X c ∈ L) :=
  rfl

/-- Equivalence characterization of `IsASubspace`. -/
@[simp, grind =]
lemma isASubspace_iff {X : Type*} [TopologicalSpace X] {L : Set C(X, ℝ)} :
    IsASubspace L ↔
      (0 : C(X, ℝ)) ∈ L ∧ ∀ φ ∈ L, ∀ c : ℝ, φ + ContinuousMap.const X c ∈ L :=
  Iff.rfl

/-- An $A$-subspace contains the zero continuous function. -/
lemma IsASubspace.zero_mem {X : Type*} [TopologicalSpace X] {L : Set C(X, ℝ)}
    (hL : IsASubspace L) : (0 : C(X, ℝ)) ∈ L :=
  hL.1

/-- An $A$-subspace is closed under adding real constant functions. -/
lemma IsASubspace.add_const {X : Type*} [TopologicalSpace X] {L : Set C(X, ℝ)}
    (hL : IsASubspace L) {φ : C(X, ℝ)} (hφ : φ ∈ L) (c : ℝ) :
    φ + ContinuousMap.const X c ∈ L :=
  hL.2 φ hφ c

/-- An $A$-subspace contains all real constant functions. -/
lemma IsASubspace.const_mem {X : Type*} [TopologicalSpace X] {L : Set C(X, ℝ)}
    (hL : IsASubspace L) (c : ℝ) : ContinuousMap.const X c ∈ L := by
  simpa only [zero_add] using hL.add_const hL.zero_mem c

/-- An $A$-subspace contains the unit constant function `1`. -/
lemma IsASubspace.one_mem {X : Type*} [TopologicalSpace X] {L : Set C(X, ℝ)}
    (hL : IsASubspace L) : (1 : C(X, ℝ)) ∈ L := by
  have h1 : ContinuousMap.const X (1 : ℝ) = 1 := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    simp
  rw [← h1]
  exact hL.const_mem 1

private lemma nonempty_of_isASubspace_normalized {X : Type*} [TopologicalSpace X]
    {L : Set C(X, ℝ)} (hL : IsASubspace L) (μ₀ : L → ℝ)
    (hadd : ∀ (φ : L) (c : ℝ),
      μ₀ ⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩ = μ₀ φ + c)
    (h1 : μ₀ ⟨1, hL.one_mem⟩ = 1) : Nonempty X := by
  by_contra hX
  have hempty : IsEmpty X := not_nonempty_iff.mp hX
  have hsub : (⟨(1 : C(X, ℝ)) + ContinuousMap.const X (-1),
      hL.add_const hL.one_mem (-1)⟩ : L) = ⟨1, hL.one_mem⟩ := by
    ext x
    exact hempty.elim x
  have ha := hadd ⟨1, hL.one_mem⟩ (-1)
  rw [hsub, h1] at ha
  linarith

private lemma map_zero_of_isASubspace {X : Type*} [TopologicalSpace X]
    {L : Set C(X, ℝ)} (hL : IsASubspace L) (μ₀ : L → ℝ)
    (hadd : ∀ (φ : L) (c : ℝ),
      μ₀ ⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩ = μ₀ φ + c)
    (h1 : μ₀ ⟨1, hL.one_mem⟩ = 1) : μ₀ ⟨0, hL.zero_mem⟩ = 0 := by
  have h0 : (⟨(1 : C(X, ℝ)) + ContinuousMap.const X (-1),
      hL.add_const hL.one_mem (-1)⟩ : L) = ⟨0, hL.zero_mem⟩ := by
    ext x
    simp
  have ha := hadd ⟨1, hL.one_mem⟩ (-1)
  rw [h0, h1, add_neg_cancel] at ha
  exact ha

private lemma map_const_of_isASubspace {X : Type*} [TopologicalSpace X]
    {L : Set C(X, ℝ)} (hL : IsASubspace L) (μ₀ : L → ℝ)
    (hadd : ∀ (φ : L) (c : ℝ),
      μ₀ ⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩ = μ₀ φ + c)
    (h1 : μ₀ ⟨1, hL.one_mem⟩ = 1) (c : ℝ) :
    μ₀ ⟨ContinuousMap.const X c, hL.const_mem c⟩ = c := by
  have hc : (⟨(0 : C(X, ℝ)) + ContinuousMap.const X c,
      hL.add_const hL.zero_mem c⟩ : L) = ⟨ContinuousMap.const X c, hL.const_mem c⟩ := by
    ext x
    simp
  have ha := hadd ⟨0, hL.zero_mem⟩ c
  rw [hc, map_zero_of_isASubspace hL μ₀ hadd h1, zero_add] at ha
  exact ha

private lemma hahnBanach_nonempty {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {L : Set C(X, ℝ)} (hL : IsASubspace L) (μ₀ : L → ℝ)
    (hadd : ∀ (φ : L) (c : ℝ),
      μ₀ ⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩ = μ₀ φ + c)
    (h1 : μ₀ ⟨1, hL.one_mem⟩ = 1) (f : C(X, ℝ)) :
    ((fun ψ : L ↦ μ₀ ψ) '' {ψ : L | f ≤ (ψ : C(X, ℝ))}).Nonempty := by
  have hne : Nonempty X := nonempty_of_isASubspace_normalized hL μ₀ hadd h1
  obtain ⟨xmax, hxmax, hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
  refine ⟨μ₀ ⟨ContinuousMap.const X (f xmax), hL.const_mem (f xmax)⟩,
    ⟨ContinuousMap.const X (f xmax), hL.const_mem (f xmax)⟩, ?_, rfl⟩
  rw [Set.mem_ofPred_eq]
  intro x
  exact hmax (Set.mem_univ x)

private lemma hahnBanach_bddBelow {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {L : Set C(X, ℝ)} (hL : IsASubspace L) (μ₀ : L → ℝ)
    (hmono : ∀ φ ψ : L, (φ : C(X, ℝ)) ≤ ψ → μ₀ φ ≤ μ₀ ψ)
    (hadd : ∀ (φ : L) (c : ℝ),
      μ₀ ⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩ = μ₀ φ + c)
    (h1 : μ₀ ⟨1, hL.one_mem⟩ = 1) (f : C(X, ℝ)) :
    BddBelow ((fun ψ : L ↦ μ₀ ψ) '' {ψ : L | f ≤ (ψ : C(X, ℝ))}) := by
  have hne : Nonempty X := nonempty_of_isASubspace_normalized hL μ₀ hadd h1
  obtain ⟨xmin, hxmin, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty f.continuous.continuousOn
  refine ⟨f xmin, ?_⟩
  rintro y ⟨ψ, hψ, rfl⟩
  rw [Set.mem_ofPred_eq] at hψ
  have hle : (⟨ContinuousMap.const X (f xmin), hL.const_mem (f xmin)⟩ : L).1 ≤ ψ.1 :=
    fun x ↦ (hmin (Set.mem_univ x)).trans (hψ x)
  have hm := hmono ⟨ContinuousMap.const X (f xmin), hL.const_mem (f xmin)⟩ ψ hle
  rwa [map_const_of_isASubspace hL μ₀ hadd h1] at hm

/-- Hahn–Banach extension of a monotone, cash-translation equivariant, unit-normalized functional
on an $A$-subspace `L ⊆ C(X, ℝ)` to a normed monetary risk measure on `X`. -/
noncomputable def hahnBanachExtension {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {L : Set C(X, ℝ)} (hL : IsASubspace L) (μ₀ : L → ℝ)
    (hmono : ∀ φ ψ : L, (φ : C(X, ℝ)) ≤ ψ → μ₀ φ ≤ μ₀ ψ)
    (hadd : ∀ (φ : L) (c : ℝ),
      μ₀ ⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩ = μ₀ φ + c)
    (h1 : μ₀ ⟨1, hL.one_mem⟩ = 1) : NormedMonetaryRiskMeasure X where
  toFun f := sInf ((fun ψ : L ↦ μ₀ ψ) '' {ψ : L | f ≤ (ψ : C(X, ℝ))})
  monotone' f g hfg := by
    refine csInf_le_csInf (hahnBanach_bddBelow hL μ₀ hmono hadd h1 f)
      (hahnBanach_nonempty hL μ₀ hadd h1 g) ?_
    refine Set.image_mono fun ψ hψ ↦ ?_
    rw [Set.mem_ofPred_eq] at hψ ⊢
    exact hfg.trans hψ
  map_add_const' f c := by
    refine le_antisymm ?_ ?_
    · rw [← sub_le_iff_le_add]
      refine le_csInf (hahnBanach_nonempty hL μ₀ hadd h1 f) ?_
      rintro y ⟨φ, hφ, rfl⟩
      rw [sub_le_iff_le_add]
      rw [Set.mem_ofPred_eq] at hφ
      have hle : f + ContinuousMap.const X c ≤
          (⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩ : L).1 :=
        ContinuousMap.le_def.mpr fun x ↦ by
          have hφx : f x ≤ φ.1 x := hφ x
          simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
          linarith
      have hmem : μ₀ ⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩ ∈
          (fun ψ : L ↦ μ₀ ψ) '' {ψ : L | f + ContinuousMap.const X c ≤ (ψ : C(X, ℝ))} :=
        ⟨⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩,
          Set.mem_ofPred_eq.mpr hle, rfl⟩
      have hcs := csInf_le
        (hahnBanach_bddBelow hL μ₀ hmono hadd h1 (f + ContinuousMap.const X c)) hmem
      rwa [hadd φ c] at hcs
    · refine le_csInf (hahnBanach_nonempty hL μ₀ hadd h1 (f + ContinuousMap.const X c)) ?_
      rintro y ⟨ψ, hψ, rfl⟩
      rw [Set.mem_ofPred_eq] at hψ
      let φ : L := ⟨ψ.1 + ContinuousMap.const X (-c), hL.add_const ψ.2 (-c)⟩
      have hle : f ≤ (φ : C(X, ℝ)) := ContinuousMap.le_def.mpr fun x ↦ by
        have hx : (f + ContinuousMap.const X c) x ≤ ψ.1 x := hψ x
        have hφx : φ.1 x = ψ.1 x + (-c) := rfl
        simp only [ContinuousMap.add_apply, ContinuousMap.const_apply] at hx
        linarith
      have hmem : μ₀ φ ∈ (fun χ : L ↦ μ₀ χ) '' {χ : L | f ≤ (χ : C(X, ℝ))} :=
        ⟨φ, Set.mem_ofPred_eq.mpr hle, rfl⟩
      have hcs := csInf_le (hahnBanach_bddBelow hL μ₀ hmono hadd h1 f) hmem
      have hsub : (⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩ : L) = ψ := by
        ext x
        simp [φ]
      have ha := hadd φ c
      rw [hsub] at ha
      linarith
  map_one' := by
    refine le_antisymm ?_ ?_
    · exact csInf_le (hahnBanach_bddBelow hL μ₀ hmono hadd h1 1)
        ⟨⟨1, hL.one_mem⟩, Set.mem_ofPred_eq.mpr le_rfl, h1⟩
    · refine le_csInf (hahnBanach_nonempty hL μ₀ hadd h1 1) ?_
      rintro y ⟨ψ, hψ, rfl⟩
      rw [Set.mem_ofPred_eq] at hψ
      rw [← h1]
      exact hmono ⟨1, hL.one_mem⟩ ψ hψ

/-- Definitional equality for `hahnBanachExtension`. -/
lemma hahnBanachExtension_def {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {L : Set C(X, ℝ)} (hL : IsASubspace L) (μ₀ : L → ℝ)
    (hmono : ∀ φ ψ : L, (φ : C(X, ℝ)) ≤ ψ → μ₀ φ ≤ μ₀ ψ)
    (hadd : ∀ (φ : L) (c : ℝ),
      μ₀ ⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩ = μ₀ φ + c)
    (h1 : μ₀ ⟨1, hL.one_mem⟩ = 1) (f : C(X, ℝ)) :
    hahnBanachExtension hL μ₀ hmono hadd h1 f =
      sInf ((fun ψ : L ↦ μ₀ ψ) '' {ψ : L | f ≤ (ψ : C(X, ℝ))}) :=
  rfl

/-- `hahnBanachExtension` agrees with `μ₀` on every element of the $A$-subspace `L`. -/
@[simp, grind =]
theorem hahnBanachExtension_apply_of_mem {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {L : Set C(X, ℝ)} (hL : IsASubspace L) (μ₀ : L → ℝ)
    (hmono : ∀ φ ψ : L, (φ : C(X, ℝ)) ≤ ψ → μ₀ φ ≤ μ₀ ψ)
    (hadd : ∀ (φ : L) (c : ℝ),
      μ₀ ⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩ = μ₀ φ + c)
    (h1 : μ₀ ⟨1, hL.one_mem⟩ = 1) {φ : C(X, ℝ)} (hφ : φ ∈ L) :
    hahnBanachExtension hL μ₀ hmono hadd h1 φ = μ₀ ⟨φ, hφ⟩ := by
  rw [hahnBanachExtension_def]
  refine le_antisymm ?_ ?_
  · exact csInf_le (hahnBanach_bddBelow hL μ₀ hmono hadd h1 φ)
      ⟨⟨φ, hφ⟩, Set.mem_ofPred_eq.mpr le_rfl, rfl⟩
  · refine le_csInf (hahnBanach_nonempty hL μ₀ hadd h1 φ) ?_
    rintro y ⟨ψ, hψ, rfl⟩
    rw [Set.mem_ofPred_eq] at hψ
    exact hmono ⟨φ, hφ⟩ ψ hψ

/-- Every monotone, cash-translation equivariant, unit-normalized functional on an
$A$-subspace `L ⊆ C(X, ℝ)` admits an extension to a normed monetary risk measure on `X`. -/
theorem exists_extension_of_isASubspace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {L : Set C(X, ℝ)} (hL : IsASubspace L) (μ₀ : L → ℝ)
    (hmono : ∀ φ ψ : L, (φ : C(X, ℝ)) ≤ ψ → μ₀ φ ≤ μ₀ ψ)
    (hadd : ∀ (φ : L) (c : ℝ),
      μ₀ ⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩ = μ₀ φ + c)
    (h1 : μ₀ ⟨1, hL.one_mem⟩ = 1) :
    ∃ μ : NormedMonetaryRiskMeasure X, ∀ (φ : C(X, ℝ)) (hφ : φ ∈ L), μ φ = μ₀ ⟨φ, hφ⟩ :=
  ⟨hahnBanachExtension hL μ₀ hmono hadd h1,
    fun _ hφ ↦ hahnBanachExtension_apply_of_mem hL μ₀ hmono hadd h1 hφ⟩

end ASubspaceAndExtension

/-! ### Functorial surjectivity and embeddings -/

section FunctorialMaps

/-- If `f : C(X, Y)` is surjective and `X` is compact, then `functorMap f` is surjective. -/
theorem functorMap_surjective_of_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] {f : C(X, Y)} (hf : Function.Surjective f) :
    Function.Surjective (functorMap f) := by
  intro ν
  let L : Set C(X, ℝ) := Set.range fun ψ : C(Y, ℝ) ↦ ψ.comp f
  have hL : IsASubspace L := by
    refine ⟨⟨0, by ext x; simp⟩, ?_⟩
    rintro φ ⟨ψ, rfl⟩ c
    exact ⟨ψ + ContinuousMap.const Y c, by ext x; simp⟩
  let μ₀ : L → ℝ := fun φ ↦ ν φ.2.choose
  have huniq : ∀ (φ : L) (ψ : C(Y, ℝ)), ψ.comp f = φ.1 → ψ = φ.2.choose := by
    intro φ ψ hψ
    ext y
    obtain ⟨x, rfl⟩ := hf y
    have h1 : ψ (f x) = φ.1 x := DFunLike.congr_fun hψ x
    have h2 : φ.2.choose (f x) = φ.1 x := DFunLike.congr_fun φ.2.choose_spec x
    exact h1.trans h2.symm
  have hmono : ∀ φ₁ φ₂ : L, (φ₁ : C(X, ℝ)) ≤ φ₂ → μ₀ φ₁ ≤ μ₀ φ₂ := by
    intro φ₁ φ₂ hle
    refine ν.monotone fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hf y
    have h1 : φ₁.2.choose (f x) = φ₁.1 x := DFunLike.congr_fun φ₁.2.choose_spec x
    have h2 : φ₂.2.choose (f x) = φ₂.1 x := DFunLike.congr_fun φ₂.2.choose_spec x
    have hle' : φ₁.1 x ≤ φ₂.1 x := hle x
    exact (h1.trans_le hle').trans_eq h2.symm
  have hadd : ∀ (φ : L) (c : ℝ),
      μ₀ ⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩ = μ₀ φ + c := by
    intro φ c
    have hcomp : (φ.2.choose + ContinuousMap.const Y c).comp f =
        φ.1 + ContinuousMap.const X c := by
      refine DFunLike.ext _ _ fun x ↦ ?_
      have hx : φ.2.choose (f x) = φ.1 x := DFunLike.congr_fun φ.2.choose_spec x
      simp only [ContinuousMap.comp_apply, ContinuousMap.add_apply,
        ContinuousMap.const_apply]
      rw [hx]
    have heq : (⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩ : L).2.choose =
        φ.2.choose + ContinuousMap.const Y c :=
      (huniq ⟨φ.1 + ContinuousMap.const X c, hL.add_const φ.2 c⟩
        (φ.2.choose + ContinuousMap.const Y c) hcomp).symm
    simp only [μ₀, heq, NormedMonetaryRiskMeasure.map_add_const]
  have h1 : μ₀ ⟨1, hL.one_mem⟩ = 1 := by
    have hcomp : (1 : C(Y, ℝ)).comp f = 1 := by
      ext x
      simp
    have heq : (⟨1, hL.one_mem⟩ : L).2.choose = 1 :=
      (huniq ⟨1, hL.one_mem⟩ 1 hcomp).symm
    simp only [μ₀, heq, NormedMonetaryRiskMeasure.map_one]
  obtain ⟨μ, hμ⟩ := exists_extension_of_isASubspace hL μ₀ hmono hadd h1
  refine ⟨μ, DFunLike.ext _ _ fun ψ ↦ ?_⟩
  rw [functorMap_apply, hμ (ψ.comp f) ⟨ψ, rfl⟩]
  have heq : (⟨ψ.comp f, ⟨ψ, rfl⟩⟩ : L).2.choose = ψ :=
    (huniq ⟨ψ.comp f, ⟨ψ, rfl⟩⟩ ψ rfl).symm
  simp only [μ₀, heq]

/-- If `f : C(X, Y)` is a topological embedding between compact Hausdorff spaces, then
`functorMap f` is also a topological embedding. -/
theorem isEmbedding_functorMap_of_isEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y] [T2Space Y]
    {f : C(X, Y)} (hf : Topology.IsEmbedding f) :
    Topology.IsEmbedding (functorMap f) := by
  have hce : Topology.IsClosedEmbedding f := ⟨hf, (isCompact_range hf.continuous).isClosed⟩
  have hinj : Function.Injective (functorMap f) := by
    intro μ₁ μ₂ hμ
    refine DFunLike.ext _ _ fun φ ↦ ?_
    obtain ⟨ψ, hψ⟩ := φ.exists_extension hce
    have hψ' : ψ.comp f = φ := by
      ext x
      exact DFunLike.congr_fun hψ x
    calc
      μ₁ φ = μ₁ (ψ.comp f) := by rw [hψ']
      _ = functorMap f μ₁ ψ := (functorMap_apply f μ₁ ψ).symm
      _ = functorMap f μ₂ ψ := by rw [hμ]
      _ = μ₂ (ψ.comp f) := functorMap_apply f μ₂ ψ
      _ = μ₂ φ := by rw [hψ']
  have hclosed : IsClosedMap (functorMap f) := fun s hs ↦
    (hs.isCompact.image (map_continuous (functorMap f))).isClosed
  exact (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (map_continuous (functorMap f)) hinj hclosed).isEmbedding

end FunctorialMaps

/-! ### Concentration and support -/

section ConcentrationAndSupport

/-- A normed monetary risk measure `μ : NormedMonetaryRiskMeasure X` is **concentrated** on a
subset `A : Set X` if `A` is closed and `μ` lies in the image of `functorMap` along the subtype
inclusion `A → X`. -/
def IsConcentratedOn {X : Type*} [TopologicalSpace X] (μ : NormedMonetaryRiskMeasure X)
    (A : Set X) : Prop :=
  IsClosed A ∧ ∃ ν : NormedMonetaryRiskMeasure A,
    functorMap ⟨Subtype.val, continuous_subtype_val⟩ ν = μ

/-- Definitional equality for `IsConcentratedOn`. -/
lemma isConcentratedOn_def {X : Type*} [TopologicalSpace X]
    (μ : NormedMonetaryRiskMeasure X) (A : Set X) :
    IsConcentratedOn μ A =
      (IsClosed A ∧ ∃ ν : NormedMonetaryRiskMeasure A,
        functorMap ⟨Subtype.val, continuous_subtype_val⟩ ν = μ) :=
  rfl

/-- Equivalence characterization of `IsConcentratedOn`. -/
@[simp, grind =]
lemma isConcentratedOn_iff {X : Type*} [TopologicalSpace X]
    {μ : NormedMonetaryRiskMeasure X} {A : Set X} :
    IsConcentratedOn μ A ↔
      IsClosed A ∧ ∃ ν : NormedMonetaryRiskMeasure A,
        functorMap ⟨Subtype.val, continuous_subtype_val⟩ ν = μ :=
  Iff.rfl

/-- A set on which `μ` is concentrated is closed. -/
lemma IsConcentratedOn.isClosed {X : Type*} [TopologicalSpace X]
    {μ : NormedMonetaryRiskMeasure X} {A : Set X} (h : IsConcentratedOn μ A) :
    IsClosed A :=
  h.1

/-- Every normed monetary risk measure is concentrated on `Set.univ`. -/
theorem IsConcentratedOn.univ {X : Type*} [TopologicalSpace X]
    (μ : NormedMonetaryRiskMeasure X) : IsConcentratedOn μ Set.univ := by
  let proj : C(X, (Set.univ : Set X)) :=
    ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, continuous_id.subtype_mk _⟩
  refine ⟨isClosed_univ, functorMap proj μ, DFunLike.ext _ _ fun φ ↦ ?_⟩
  rw [functorMap_apply, functorMap_apply]
  have hid : (φ.comp ⟨Subtype.val, continuous_subtype_val⟩).comp proj = φ := by
    ext x
    rfl
  rw [hid]

/-- On a compact Hausdorff space `X`, `μ` is concentrated on a closed set `A` if and only if `μ`
assigns equal values to any two continuous functions agreeing on `A`. -/
theorem isConcentratedOn_iff_eqOn {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {μ : NormedMonetaryRiskMeasure X} {A : Set X} (hA : IsClosed A) :
    IsConcentratedOn μ A ↔ ∀ φ ψ : C(X, ℝ), Set.EqOn φ ψ A → μ φ = μ ψ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ν, rfl⟩ φ ψ hEq
    have hcomp : φ.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) =
        ψ.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) := by
      ext x
      exact hEq x.2
    rw [functorMap_apply, functorMap_apply, hcomp]
  · intro hEq
    refine ⟨hA, ?_⟩
    choose extFun hext using fun f : C(A, ℝ) ↦ f.exists_restrict_eq hA
    have hext_eqOn : ∀ (f : C(A, ℝ)) (x : X) (hx : x ∈ A), extFun f x = f ⟨x, hx⟩ := by
      intro f x hx
      exact DFunLike.congr_fun (hext f) ⟨x, hx⟩
    let ν : NormedMonetaryRiskMeasure A :=
      { toFun := fun f ↦ μ (extFun f)
        monotone' := fun f g hfg ↦ by
          have h1 : μ (extFun f) ≤ μ (extFun f ⊔ extFun g) := μ.monotone le_sup_left
          have h2 : μ (extFun f ⊔ extFun g) = μ (extFun g) := by
            refine hEq (extFun f ⊔ extFun g) (extFun g) fun x hx ↦ ?_
            simp only [ContinuousMap.sup_apply, sup_eq_right]
            rw [hext_eqOn f x hx, hext_eqOn g x hx]
            exact hfg ⟨x, hx⟩
          exact h1.trans_eq h2
        map_add_const' := fun f c ↦ by
          have h1 : μ (extFun (f + ContinuousMap.const A c)) =
              μ (extFun f + ContinuousMap.const X c) := by
            refine hEq _ _ fun x hx ↦ ?_
            simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
            rw [hext_eqOn (f + ContinuousMap.const A c) x hx, hext_eqOn f x hx]
            rfl
          rw [h1, μ.map_add_const]
        map_one' := by
          have h1 : μ (extFun 1) = μ 1 := by
            refine hEq _ _ fun x hx ↦ ?_
            rw [hext_eqOn 1 x hx]
            rfl
          rw [h1, μ.map_one] }
    refine ⟨ν, DFunLike.ext _ _ fun φ ↦ ?_⟩
    rw [functorMap_apply]
    change μ (extFun (φ.comp ⟨Subtype.val, continuous_subtype_val⟩)) = μ φ
    refine hEq _ _ fun x hx ↦ ?_
    rw [hext_eqOn (φ.comp ⟨Subtype.val, continuous_subtype_val⟩) x hx]
    rfl

/-- If `μ` is concentrated on `A` and `φ ≤ ψ` pointwise on `A`, then `μ φ ≤ μ ψ`. -/
theorem IsConcentratedOn.le_of_leOn {X : Type*} [TopologicalSpace X]
    {μ : NormedMonetaryRiskMeasure X} {A : Set X} (hA : IsConcentratedOn μ A)
    {φ ψ : C(X, ℝ)} (hφψ : ∀ x ∈ A, φ x ≤ ψ x) : μ φ ≤ μ ψ := by
  obtain ⟨_, ν, rfl⟩ := hA
  rw [functorMap_apply, functorMap_apply]
  exact ν.monotone fun x ↦ hφψ x.1 x.2

/-- If `μ` is concentrated on two closed sets `A₁` and `A₂`, then `μ` is concentrated on
`A₁ ∩ A₂`. -/
theorem IsConcentratedOn.inter {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {μ : NormedMonetaryRiskMeasure X} {A₁ A₂ : Set X}
    (h₁ : IsConcentratedOn μ A₁) (h₂ : IsConcentratedOn μ A₂) :
    IsConcentratedOn μ (A₁ ∩ A₂) := by
  classical
  have hcl : IsClosed (A₁ ∩ A₂) := h₁.isClosed.inter h₂.isClosed
  rw [isConcentratedOn_iff_eqOn hcl]
  intro φ ψ hEq
  let χ₀ : ↥(A₁ ∪ A₂) → ℝ := fun x ↦ if x.1 ∈ A₁ then φ x.1 else ψ x.1
  have hcont : Continuous χ₀ := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : χ₀ ⁻¹' C =
        (Subtype.val ⁻¹' (A₁ ∩ φ ⁻¹' C)) ∪ (Subtype.val ⁻¹' (A₂ ∩ ψ ⁻¹' C)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, χ₀]
      split_ifs with hx₁
      · refine ⟨fun hφC ↦ Or.inl ⟨hx₁, hφC⟩, ?_⟩
        rintro (⟨_, hφC⟩ | ⟨hx₂, hψC⟩)
        · exact hφC
        · rwa [hEq ⟨hx₁, hx₂⟩]
      · have hx₂ : x.1 ∈ A₂ := x.2.resolve_left hx₁
        refine ⟨fun hψC ↦ Or.inr ⟨hx₂, hψC⟩, ?_⟩
        rintro (⟨habs, _⟩ | ⟨_, hψC⟩)
        · exact (hx₁ habs).elim
        · exact hψC
    rw [hpre]
    exact ((h₁.isClosed.inter (hC.preimage φ.continuous)).preimage continuous_subtype_val).union
      ((h₂.isClosed.inter (hC.preimage ψ.continuous)).preimage continuous_subtype_val)
  obtain ⟨χ, hχ⟩ := ContinuousMap.exists_restrict_eq (h₁.isClosed.union h₂.isClosed) ⟨χ₀, hcont⟩
  have hEq₁ : Set.EqOn φ χ A₁ := by
    intro x hx₁
    have hrestr := DFunLike.congr_fun hχ ⟨x, Or.inl hx₁⟩
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, χ₀, hx₁, ↓reduceIte] at hrestr
    exact hrestr.symm
  have hEq₂ : Set.EqOn χ ψ A₂ := by
    intro x hx₂
    have hrestr := DFunLike.congr_fun hχ ⟨x, Or.inr hx₂⟩
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, χ₀] at hrestr
    split_ifs at hrestr with hx₁
    · exact hrestr.trans (hEq ⟨hx₁, hx₂⟩)
    · exact hrestr
  exact ((isConcentratedOn_iff_eqOn h₁.isClosed).mp h₁ φ χ hEq₁).trans
    ((isConcentratedOn_iff_eqOn h₂.isClosed).mp h₂ χ ψ hEq₂)

/-- The **support** `supp μ` of a normed monetary risk measure `μ` is the intersection of all
closed sets on which `μ` is concentrated. -/
def support {X : Type*} [TopologicalSpace X] (μ : NormedMonetaryRiskMeasure X) : Set X :=
  ⋂₀ {A : Set X | IsConcentratedOn μ A}

/-- Definitional equality for `support`. -/
lemma support_def {X : Type*} [TopologicalSpace X] (μ : NormedMonetaryRiskMeasure X) :
    support μ = ⋂₀ {A : Set X | IsConcentratedOn μ A} :=
  rfl

/-- The support of a normed monetary risk measure is closed. -/
theorem isClosed_support {X : Type*} [TopologicalSpace X] (μ : NormedMonetaryRiskMeasure X) :
    IsClosed (support μ) :=
  isClosed_sInter fun _ hA ↦ hA.isClosed

/-- On a compact space `X`, the support of a normed monetary risk measure is compact. -/
theorem isCompact_support {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (μ : NormedMonetaryRiskMeasure X) : IsCompact (support μ) :=
  (isClosed_support μ).isCompact

/-- On a compact Hausdorff space `X`, every normed monetary risk measure `μ` is concentrated on
its support `support μ`. -/
theorem isConcentratedOn_support {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (μ : NormedMonetaryRiskMeasure X) : IsConcentratedOn μ (support μ) := by
  rw [isConcentratedOn_iff_eqOn (isClosed_support μ)]
  intro φ ψ hEq
  refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
  let U : Set X := {x : X | |φ x - ψ x| < ε}
  have hU : IsOpen U := isOpen_lt (φ.continuous.sub ψ.continuous).abs continuous_const
  have hsubU : support μ ⊆ U := by
    intro x hx
    simp only [U, Set.mem_ofPred_eq, hEq hx, sub_self, abs_zero]
    exact hε
  let ι := {A : Set X // IsConcentratedOn μ A}
  have hinter : Disjoint Set.univ (⋂ i : ι, i.1 \ U) := by
    rw [Set.disjoint_left]
    intro x _ hx
    rw [Set.mem_iInter] at hx
    have hxsupp : x ∈ support μ := by
      rw [support_def, Set.mem_sInter]
      intro A hA
      exact (hx ⟨A, hA⟩).1
    exact (hx ⟨Set.univ, IsConcentratedOn.univ μ⟩).2 (hsubU hxsupp)
  have hconc_fin : ∀ t : Finset ι, IsConcentratedOn μ (⋂ i ∈ t, i.1) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simpa only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ] using
        IsConcentratedOn.univ μ
    | insert a s has ih =>
      rw [Finset.set_biInter_insert]
      exact a.2.inter ih
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed (fun i : ι ↦ i.1 \ U)
    (fun i ↦ i.2.isClosed.sdiff hU) hinter
  have ht_conc := hconc_fin t
  have ht_sub : (⋂ i ∈ t, i.1) ⊆ U := by
    intro x hx
    by_contra hxU
    rw [Set.disjoint_left] at ht
    refine ht (Set.mem_univ x) ?_
    rw [Set.mem_iInter₂]
    intro i hi
    rw [Set.mem_iInter₂] at hx
    exact ⟨hx i hi, hxU⟩
  have hle1 : μ φ ≤ μ (ψ + ContinuousMap.const X ε) := by
    refine ht_conc.le_of_leOn fun x hx ↦ ?_
    have hlt : |φ x - ψ x| < ε := ht_sub hx
    have hlt1 := (abs_sub_lt_iff.mp hlt).1
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    linarith
  have hle2 : μ ψ ≤ μ (φ + ContinuousMap.const X ε) := by
    refine ht_conc.le_of_leOn fun x hx ↦ ?_
    have hlt : |φ x - ψ x| < ε := ht_sub hx
    have hlt2 := (abs_sub_lt_iff.mp hlt).2
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    linarith
  rw [μ.map_add_const] at hle1 hle2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- On a compact Hausdorff space `X`, the support of any normed monetary risk measure is
nonempty. -/
theorem support_nonempty {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (μ : NormedMonetaryRiskMeasure X) : (support μ).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h01 : μ 0 = μ 1 := by
    refine (isConcentratedOn_iff_eqOn (isClosed_support μ)).mp
      (isConcentratedOn_support μ) 0 1 ?_
    rw [hne]
    exact Set.eqOn_empty 0 1
  rw [μ.map_zero, μ.map_one] at h01
  exact zero_ne_one h01

/-- On a compact Hausdorff space `X`, `support μ ⊆ A` if and only if `μ` is concentrated on the
closed set `A`. -/
theorem support_subset_iff {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {μ : NormedMonetaryRiskMeasure X} {A : Set X} (hA : IsClosed A) :
    support μ ⊆ A ↔ IsConcentratedOn μ A := by
  refine ⟨fun hsub ↦ ?_, fun hconc ↦ Set.sInter_subset_of_mem hconc⟩
  rw [isConcentratedOn_iff_eqOn hA]
  intro φ ψ hEq
  exact (isConcentratedOn_iff_eqOn (isClosed_support μ)).mp
    (isConcentratedOn_support μ) φ ψ (hEq.mono hsub)

/-- On a compact Hausdorff space `X`, `support μ ⊆ A` for a closed set `A` if and only if `μ`
agrees on all pairs of continuous functions agreeing on `A`. -/
theorem support_subset_iff_eqOn {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {μ : NormedMonetaryRiskMeasure X} {A : Set X} (hA : IsClosed A) :
    support μ ⊆ A ↔ ∀ φ ψ : C(X, ℝ), Set.EqOn φ ψ A → μ φ = μ ψ :=
  (support_subset_iff hA).trans (isConcentratedOn_iff_eqOn hA)

/-- On a compact Hausdorff space `X`, if `φ ≤ ψ` pointwise on `support μ`, then `μ φ ≤ μ ψ`. -/
theorem le_of_leOn_support {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (μ : NormedMonetaryRiskMeasure X) {φ ψ : C(X, ℝ)}
    (hφψ : ∀ x ∈ support μ, φ x ≤ ψ x) : μ φ ≤ μ ψ :=
  (isConcentratedOn_support μ).le_of_leOn hφψ

/-- On a compact Hausdorff space `X`, the support of the Dirac measure `dirac x` is `{x}`. -/
@[simp]
theorem support_dirac {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] (x : X) :
    support (NormedMonetaryRiskMeasure.dirac x) = {x} := by
  refine le_antisymm ?_ ?_
  · rw [support_subset_iff_eqOn isClosed_singleton]
    intro φ ψ hEq
    simp only [NormedMonetaryRiskMeasure.dirac_apply]
    exact hEq (Set.mem_singleton x)
  · obtain ⟨y, hy⟩ := support_nonempty (NormedMonetaryRiskMeasure.dirac x)
    have hsub : support (NormedMonetaryRiskMeasure.dirac x) ⊆ {x} := by
      rw [support_subset_iff_eqOn isClosed_singleton]
      intro φ ψ hEq
      simp only [NormedMonetaryRiskMeasure.dirac_apply]
      exact hEq (Set.mem_singleton x)
    obtain rfl : y = x := hsub hy
    exact Set.singleton_subset_iff.mpr hy

/-- On compact Hausdorff spaces `X` and `Y`, the support of `functorMap f μ` is contained in
`f '' support μ`. -/
theorem support_functorMap_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (f : C(X, Y)) (μ : NormedMonetaryRiskMeasure X) :
    support (functorMap f μ) ⊆ f '' support μ := by
  have hclosed : IsClosed (f '' support μ) :=
    ((isCompact_support μ).image f.continuous).isClosed
  rw [support_subset_iff_eqOn hclosed]
  intro φ ψ hEq
  rw [functorMap_apply, functorMap_apply]
  refine (isConcentratedOn_iff_eqOn (isClosed_support μ)).mp
    (isConcentratedOn_support μ) (φ.comp f) (ψ.comp f) ?_
  intro x hx
  exact hEq (Set.mem_image_of_mem f hx)

/-- On a compact Hausdorff space `X`, `support μ = {x}` if and only if `μ = dirac x`. -/
theorem support_eq_singleton_iff {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (μ : NormedMonetaryRiskMeasure X) (x : X) :
    support μ = {x} ↔ μ = NormedMonetaryRiskMeasure.dirac x := by
  refine ⟨fun hsupp ↦ DFunLike.ext _ _ fun φ ↦ ?_, fun hdirac ↦ hdirac ▸ support_dirac x⟩
  rw [NormedMonetaryRiskMeasure.dirac_apply]
  have hEq : Set.EqOn φ (ContinuousMap.const X (φ x)) (support μ) := by
    intro y hy
    rw [hsupp, Set.mem_singleton_iff] at hy
    rw [hy, ContinuousMap.const_apply]
  have hμ := (isConcentratedOn_iff_eqOn (isClosed_support μ)).mp
    (isConcentratedOn_support μ) φ (ContinuousMap.const X (φ x)) hEq
  rwa [μ.map_const] at hμ

end ConcentrationAndSupport

/-! ### Support equivalence characterization -/

section SupportEquivalence

/-- Canonical restriction of a normed monetary risk measure `μ` on a compact Hausdorff space `X`
to a normed monetary risk measure on `support μ`. -/
noncomputable def restrictToSupport {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (μ : NormedMonetaryRiskMeasure X) : NormedMonetaryRiskMeasure (support μ) :=
  (isConcentratedOn_support μ).2.choose

/-- Pushing forward `restrictToSupport μ` along the subtype inclusion recovers `μ`. -/
@[simp]
theorem functorMap_restrictToSupport {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (μ : NormedMonetaryRiskMeasure X) :
    functorMap ⟨Subtype.val, continuous_subtype_val⟩ (restrictToSupport μ) = μ :=
  (isConcentratedOn_support μ).2.choose_spec

/-- Two normed monetary risk measures on a compact Hausdorff space coincide if and only if they
have the same support and their restrictions to their supports agree under the canonical
homeomorphism between equal subsets. -/
theorem support_equiv_iff {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) :
    μ₁ = μ₂ ↔ ∃ h : support μ₁ = support μ₂,
      functorMap (Homeomorph.setCongr h : C(support μ₁, support μ₂)) (restrictToSupport μ₁) =
        restrictToSupport μ₂ := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨rfl, DFunLike.ext _ _ fun ψ ↦ ?_⟩
    rw [functorMap_apply]
    have hid : ψ.comp (Homeomorph.setCongr (rfl : support μ₁ = support μ₁) :
        C(support μ₁, support μ₁)) = ψ := by
      ext x
      rfl
    rw [hid]
  · rintro ⟨h, hmap⟩
    have hcomp : (⟨Subtype.val, continuous_subtype_val⟩ : C(support μ₂, X)).comp
        (Homeomorph.setCongr h : C(support μ₁, support μ₂)) =
        (⟨Subtype.val, continuous_subtype_val⟩ : C(support μ₁, X)) := by
      ext x
      rfl
    calc
      μ₁ = functorMap ⟨Subtype.val, continuous_subtype_val⟩ (restrictToSupport μ₁) :=
        (functorMap_restrictToSupport μ₁).symm
      _ = functorMap ((⟨Subtype.val, continuous_subtype_val⟩ : C(support μ₂, X)).comp
          (Homeomorph.setCongr h : C(support μ₁, support μ₂))) (restrictToSupport μ₁) := by
        rw [hcomp]
      _ = functorMap ⟨Subtype.val, continuous_subtype_val⟩
          (functorMap (Homeomorph.setCongr h : C(support μ₁, support μ₂))
            (restrictToSupport μ₁)) := by
        rw [functorMap_comp, ContinuousMap.comp_apply]
      _ = functorMap ⟨Subtype.val, continuous_subtype_val⟩ (restrictToSupport μ₂) := by rw [hmap]
      _ = μ₂ := functorMap_restrictToSupport μ₂

end SupportEquivalence

end Papers.arxiv_1906_11205

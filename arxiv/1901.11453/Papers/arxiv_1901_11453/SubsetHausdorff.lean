module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg P. Bachmann, "The SuperM-Tree:
   Indexing metric spaces with sized objects", arXiv:1901.11453,
   https://arxiv.org/abs/1901.11453. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_1901_11453.MetricSubsetSpace
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

/-!
# Directed (Subset) Hausdorff Distance on Finite Sets (Section 2.3, Proposition 6)

This module formalizes Section 2.3 (`sec:hdsubset`, `main.tex:387-435`) of Jörg P. Bachmann,
*"The SuperM-Tree: Indexing metric spaces with sized objects"* (`arXiv:1901.11453`).

## Main definitions

* `Papers.arxiv_1901_11453.cardPreorder`: Cardinality total preorder on finite sets
  (`A ⊑ B ↔ |A| ≤ |B|`, `main.tex:391`).
* `Papers.arxiv_1901_11453.shd`: Directed (subset) Hausdorff distance
  `SHD(A, B) := max_{a ∈ A} min_{b ∈ B} dist a b` on finite sets in any metric space `α`
  (generalizing `ℝ` per `main.tex:397, 403`).

## Main results

* `Papers.arxiv_1901_11453.shd_eq_sup'_infDist` and
  `Papers.arxiv_1901_11453.hausdorffDist_eq_max_shd`: Bridges to Mathlib's `Metric.infDist`
  and `Metric.hausdorffDist`, proving `Hausdorff(A, B) = max { SHD(A, B), SHD(B, A) }`
  (`main.tex:405`).
* `Papers.arxiv_1901_11453.shd_triangle_of_nonempty`,
  `Papers.arxiv_1901_11453.shd_triangle`, and
  `Papers.arxiv_1901_11453.shdPseudoMetricSubsetSpace`: Repaired Proposition 6
  (`prop:hdmetricsubsetspace`, `main.tex:406-435`) showing `(Finset α, cardPreorder α, shd)` is
  a `PseudoMetricSubsetSpace` for every metric space `α`.
* `Papers.arxiv_1901_11453.shd_eq_zero_iff_subset` and
  `Papers.arxiv_1901_11453.shd_eq_zero_iff_eq_of_card_eq`: Exact zero-distance characterization
  (`SHD(A, B) = 0 ↔ A ⊆ B` for nonempty `B`) and same-size separation.
* `Papers.arxiv_1901_11453.shd_counterexample` and
  `Papers.arxiv_1901_11453.not_metricSubsetSpace_shd`: Disproof showing literal axiom `S₂`
  fails on `A = {0}`, `B = {0, 1}`.
-/

public section

namespace Papers.arxiv_1901_11453

/-- Cardinality total preorder on finite sets: `A ⊑ B ↔ |A| ≤ |B|` (`main.tex:391`). -/
def cardPreorder (α : Type*) : TotalPreorder (Finset α) :=
  TotalPreorder.ofMap Finset.card

/-- Characterization of `cardPreorder`. -/
@[simp]
theorem cardPreorder_le {α : Type*} (A B : Finset α) :
    (cardPreorder α).le A B ↔ A.card ≤ B.card :=
  TotalPreorder.ofMap_le Finset.card A B

/-- Directed (subset) Hausdorff distance `SHD(A, B) := max_{a ∈ A} min_{b ∈ B} dist a b`
on finite sets in any metric space `α` (`main.tex:397, 403`), totalized to `0` when either set is
empty. -/
noncomputable def shd {α : Type*} [MetricSpace α] (A B : Finset α) : ℝ :=
  if hA : A.Nonempty then
    if hB : B.Nonempty then
      A.sup' hA fun a ↦ B.inf' hB fun b ↦ dist a b
    else 0
  else 0

/-- Formula for `shd` on nonempty finite sets. -/
theorem shd_of_nonempty {α : Type*} [MetricSpace α]
    {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty) :
    shd A B = A.sup' hA fun a ↦ B.inf' hB fun b ↦ dist a b := by
  unfold shd
  simp only [hA, hB, ↓reduceDIte]

/-- On finite sets of reals, `shd A B = max_{a ∈ A} min_{b ∈ B} |a - b|` verbatim
(`main.tex:403`). -/
theorem shd_real_eq {A B : Finset ℝ} (hA : A.Nonempty) (hB : B.Nonempty) :
    shd A B = A.sup' hA fun a ↦ B.inf' hB fun b ↦ |a - b| := by
  rw [shd_of_nonempty hA hB]
  simp only [Real.dist_eq]

/-- `shd ∅ B = 0`. -/
@[simp]
theorem shd_empty_left {α : Type*} [MetricSpace α] (B : Finset α) :
    shd (∅ : Finset α) B = 0 := by
  unfold shd
  simp

/-- Nonnegativity of `shd`. -/
theorem shd_nonneg {α : Type*} [MetricSpace α] (A B : Finset α) :
    0 ≤ shd A B := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · rw [shd_of_nonempty hA hB]
      have ⟨a, ha⟩ := hA
      calc (0 : ℝ) ≤ B.inf' hB fun b ↦ dist a b :=
            (Finset.le_inf'_iff hB _).mpr fun _ _ ↦ dist_nonneg
        _ ≤ A.sup' hA fun a' ↦ B.inf' hB fun b ↦ dist a' b :=
            Finset.le_sup' (fun a' ↦ B.inf' hB fun b ↦ dist a' b) ha
    · unfold shd; simp [hA, hB]
  · unfold shd; simp [hA]

/-- Bridge to Mathlib's `Metric.infDist`: for nonempty finite `B`,
`B.inf' hB (dist a ·) = Metric.infDist a (B : Set α)`. -/
theorem inf'_dist_eq_infDist {α : Type*} [MetricSpace α]
    (a : α) {B : Finset α} (hB : B.Nonempty) :
    (B.inf' hB fun b ↦ dist a b) = Metric.infDist a (B : Set α) := by
  have hglb_mathlib : IsGLB ((dist a ·) '' (B : Set α)) (Metric.infDist a (B : Set α)) :=
    Metric.isGLB_infDist (Finset.coe_nonempty.mpr hB)
  obtain ⟨b₀, hb₀, hb₀_eq⟩ := Finset.exists_mem_eq_inf' hB (fun b ↦ dist a b)
  have hglb_finset : IsGLB ((dist a ·) '' (B : Set α)) (B.inf' hB fun b ↦ dist a b) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact Finset.inf'_le (fun b' ↦ dist a b') (Finset.mem_coe.mp hb)
    · intro x hx
      rw [hb₀_eq]
      exact hx ⟨b₀, Finset.mem_coe.mpr hb₀, rfl⟩
  exact hglb_finset.unique hglb_mathlib

/-- Bridge expressing `shd` directly via Mathlib's `Metric.infDist`. -/
theorem shd_eq_sup'_infDist {α : Type*} [MetricSpace α]
    {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty) :
    shd A B = A.sup' hA fun a ↦ Metric.infDist a (B : Set α) := by
  rw [shd_of_nonempty hA hB]
  refine Finset.sup'_congr hA rfl fun a _ ↦ ?_
  exact inf'_dist_eq_infDist a hB

/-- Pointwise bound: for every `a ∈ A`, `Metric.infDist a (B : Set α) ≤ shd A B`. -/
theorem infDist_le_shd {α : Type*} [MetricSpace α]
    {A B : Finset α} (hB : B.Nonempty) {a : α} (ha : a ∈ A) :
    Metric.infDist a (B : Set α) ≤ shd A B := by
  have hA : A.Nonempty := ⟨a, ha⟩
  rw [shd_eq_sup'_infDist hA hB]
  exact Finset.le_sup' (fun a' ↦ Metric.infDist a' (B : Set α)) ha

/-- Upper-bound characterization of `shd` on nonempty finite sets. -/
theorem shd_le_iff {α : Type*} [MetricSpace α]
    {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty) {r : ℝ} :
    shd A B ≤ r ↔ ∀ a ∈ A, ∃ b ∈ B, dist a b ≤ r := by
  rw [shd_of_nonempty hA hB, Finset.sup'_le_iff]
  constructor
  · intro h a ha
    obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_inf' hB (fun b ↦ dist a b)
    exact ⟨b, hb, hbeq ▸ h a ha⟩
  · intro h a ha
    obtain ⟨b, hb, hle⟩ := h a ha
    exact le_trans (Finset.inf'_le (fun b' ↦ dist a b') hb) hle

/-- Exact relation with Mathlib's symmetric Hausdorff distance (`main.tex:405`):
`Metric.hausdorffDist (A : Set α) (B : Set α) = max (shd A B) (shd B A)`. -/
theorem hausdorffDist_eq_max_shd {α : Type*} [MetricSpace α]
    {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty) :
    Metric.hausdorffDist (A : Set α) (B : Set α) = max (shd A B) (shd B A) := by
  have hfin : Metric.hausdorffEDist (A : Set α) (B : Set α) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (Finset.coe_nonempty.mpr hA) (Finset.coe_nonempty.mpr hB)
      (Finset.finite_toSet A).isBounded (Finset.finite_toSet B).isBounded
  refine le_antisymm ?_ ?_
  · refine Metric.hausdorffDist_le_of_infDist (le_max_of_le_left (shd_nonneg A B)) ?_ ?_
    · intro a ha
      exact le_trans (infDist_le_shd hB (Finset.mem_coe.mp ha)) (le_max_left _ _)
    · intro b hb
      exact le_trans (infDist_le_shd hA (Finset.mem_coe.mp hb)) (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [shd_eq_sup'_infDist hA hB, Finset.sup'_le_iff]
      intro a ha
      exact Metric.infDist_le_hausdorffDist_of_mem (Finset.mem_coe.mpr ha) hfin
    · rw [shd_eq_sup'_infDist hB hA, Finset.sup'_le_iff]
      intro b hb
      rw [Metric.hausdorffDist_comm]
      have hfin' : Metric.hausdorffEDist (B : Set α) (A : Set α) ≠ ⊤ := by
        rwa [Metric.hausdorffEDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem (Finset.mem_coe.mpr hb) hfin'

/-- Reflexivity: `shd A A = 0`. -/
@[simp]
theorem shd_self {α : Type*} [MetricSpace α] (A : Finset α) :
    shd A A = 0 := by
  refine le_antisymm ?_ (shd_nonneg A A)
  by_cases hA : A.Nonempty
  · rw [shd_le_iff hA hA]
    intro a ha
    exact ⟨a, ha, by simp⟩
  · unfold shd
    simp [hA]

/-- Monotonicity of `shd` in the first argument (used in `main.tex:432-433`). -/
theorem shd_mono_left {α : Type*} [MetricSpace α]
    {A₁ A₂ B : Finset α} (hsub : A₁ ⊆ A₂) (hB : B.Nonempty) :
    shd A₁ B ≤ shd A₂ B := by
  by_cases hA₁ : A₁.Nonempty
  · have hA₂ : A₂.Nonempty := hA₁.mono hsub
    rw [shd_le_iff hA₁ hB]
    intro a ha
    exact (shd_le_iff hA₂ hB).mp le_rfl a (hsub ha)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA₁, shd_empty_left]
    exact shd_nonneg A₂ B

/-- Existence of a nearest-neighbor mapping `f : α → α` from `A` into nonempty `B`
(`main.tex:413-427`). -/
theorem exists_nearest_neighbor_map {α : Type*} [MetricSpace α]
    (A : Finset α) {B : Finset α} (hB : B.Nonempty) :
    ∃ f : α → α, (∀ a ∈ A, f a ∈ B) ∧
      ∀ a ∈ A, dist a (f a) = B.inf' hB fun b ↦ dist a b := by
  classical
  choose f hf_mem hf_eq using fun a : α ↦ Finset.exists_mem_eq_inf' hB (fun b ↦ dist a b)
  exact ⟨f, fun a _ ↦ hf_mem a, fun a _ ↦ (hf_eq a).symm⟩

/-- Unconditional triangle inequality for `shd` on nonempty finite sets (following the
nearest-neighbor proof of Proposition 6, `prop:hdmetricsubsetspace`, `main.tex:411-435`). -/
theorem shd_triangle_of_nonempty {α : Type*} [MetricSpace α]
    {A B C : Finset α} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    shd A C ≤ shd A B + shd B C := by
  obtain ⟨f, hf_mem, hf_eq⟩ := exists_nearest_neighbor_map A hB
  obtain ⟨g, hg_mem, hg_eq⟩ := exists_nearest_neighbor_map B hC
  rw [shd_of_nonempty hA hC, Finset.sup'_le_iff]
  intro a ha
  have hfa : f a ∈ B := hf_mem a ha
  have hgfa : g (f a) ∈ C := hg_mem (f a) hfa
  calc (C.inf' hC fun c ↦ dist a c)
      ≤ dist a (g (f a)) := Finset.inf'_le (fun c ↦ dist a c) hgfa
    _ ≤ dist a (f a) + dist (f a) (g (f a)) := dist_triangle a (f a) (g (f a))
    _ = (B.inf' hB fun b ↦ dist a b) + (C.inf' hC fun c ↦ dist (f a) c) := by
        rw [hf_eq a ha, hg_eq (f a) hfa]
    _ ≤ shd A B + shd B C := by
        rw [shd_of_nonempty hA hB, shd_of_nonempty hB hC]
        exact add_le_add
          (Finset.le_sup' (fun a' ↦ B.inf' hB fun b ↦ dist a' b) ha)
          (Finset.le_sup' (fun b' ↦ C.inf' hC fun c ↦ dist b' c) hfa)

/-- Transitive-chain triangle inequality (`S₁`) for `shd` on all finite sets (Proposition 6,
`prop:hdmetricsubsetspace`, `main.tex:406-435`). -/
theorem shd_triangle {α : Type*} [MetricSpace α]
    {A B C : Finset α} (hAB : A.card ≤ B.card) (hBC : B.card ≤ C.card) :
    shd A C ≤ shd A B + shd B C := by
  by_cases hA : A.Nonempty
  · have hApos : 0 < A.card := Finset.card_pos.mpr hA
    have hB : B.Nonempty := Finset.card_pos.mp (by omega)
    have hC : C.Nonempty := Finset.card_pos.mp (by omega)
    exact shd_triangle_of_nonempty hA hB hC
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, shd_empty_left]
    linarith [shd_nonneg ∅ B, shd_nonneg B C]

/-- Repaired Proposition 6 (`prop:hdmetricsubsetspace`, `main.tex:406-409`):
`(Finset α, cardPreorder α, shd)` is a `PseudoMetricSubsetSpace` for every metric space `α`. -/
noncomputable def shdPseudoMetricSubsetSpace (α : Type*) [MetricSpace α] :
    PseudoMetricSubsetSpace (Finset α) where
  preorder := cardPreorder α
  dist := shd
  dist_nonneg := shd_nonneg
  dist_self := shd_self
  dist_triangle h₁ h₂ :=
    shd_triangle ((cardPreorder_le _ _).mp h₁) ((cardPreorder_le _ _).mp h₂)

/-- Preorder projection of `shdPseudoMetricSubsetSpace`. -/
@[simp]
theorem shdPseudoMetricSubsetSpace_preorder (α : Type*) [MetricSpace α] :
    (shdPseudoMetricSubsetSpace α).preorder = cardPreorder α := by
  rfl

/-- Preorder relation of `shdPseudoMetricSubsetSpace`. -/
theorem shdPseudoMetricSubsetSpace_le (α : Type*) [MetricSpace α] (A B : Finset α) :
    (shdPseudoMetricSubsetSpace α).le A B ↔ A.card ≤ B.card :=
  cardPreorder_le A B

/-- Distance projection of `shdPseudoMetricSubsetSpace`. -/
@[simp]
theorem shdPseudoMetricSubsetSpace_dist (α : Type*) [MetricSpace α] (A B : Finset α) :
    (shdPseudoMetricSubsetSpace α).dist A B = shd A B := by
  rfl

/-- Exact zero-distance characterization for `shd`: for nonempty finite `B`,
`shd A B = 0 ↔ A ⊆ B`. -/
theorem shd_eq_zero_iff_subset {α : Type*} [MetricSpace α]
    {A B : Finset α} (hB : B.Nonempty) :
    shd A B = 0 ↔ A ⊆ B := by
  by_cases hA : A.Nonempty
  · constructor
    · intro h0 a ha
      obtain ⟨b, hb, hle⟩ := (shd_le_iff hA hB).mp (le_of_eq h0) a ha
      have hd0 : dist a b = 0 := le_antisymm hle dist_nonneg
      exact dist_eq_zero.mp hd0 ▸ hb
    · intro hsub
      refine le_antisymm ?_ (shd_nonneg A B)
      rw [shd_le_iff hA hB]
      intro a ha
      exact ⟨a, hsub ha, by simp⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp

/-- Same-size separation for `shd`: when `|A| = |B|`, `shd A B = 0 ↔ A = B`. -/
theorem shd_eq_zero_iff_eq_of_card_eq {α : Type*} [MetricSpace α]
    {A B : Finset α} (hcard : A.card = B.card) :
    shd A B = 0 ↔ A = B := by
  by_cases hB : B.Nonempty
  · rw [shd_eq_zero_iff_subset hB]
    exact ⟨fun hsub ↦ Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm),
      fun h ↦ h ▸ Finset.Subset.rfl⟩
  · have hBempty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    subst hBempty
    have hAempty : A = ∅ := Finset.card_eq_zero.mp hcard
    subst hAempty
    simp

/-- Concrete counterexample to literal axiom `S₂` (`SHD(A, B) = 0 ↔ A = B`) for Proposition 6
(`prop:hdmetricsubsetspace`, `main.tex:406-409`): `A = {0}` and `B = {0, 1}` are nonempty finite
sets of reals with `|A| ≤ |B|`, `SHD(A, B) = 0`, and `A ≠ B`. -/
theorem shd_counterexample :
    let A : Finset ℝ := {0}
    let B : Finset ℝ := {0, 1}
    A.Nonempty ∧ B.Nonempty ∧ A.card ≤ B.card ∧ shd A B = 0 ∧ A ≠ B := by
  have hA : ({0} : Finset ℝ).Nonempty := ⟨0, by simp⟩
  have hB : ({0, 1} : Finset ℝ).Nonempty := ⟨0, by simp⟩
  have hsub : ({0} : Finset ℝ) ⊆ {0, 1} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    exact Or.inl hx
  have hcard : ({0} : Finset ℝ).card ≤ ({0, 1} : Finset ℝ).card := Finset.card_le_card hsub
  have hne : ({0} : Finset ℝ) ≠ {0, 1} := by
    intro h
    have h1 : (1 : ℝ) ∈ ({0} : Finset ℝ) := h ▸ (by simp)
    norm_num at h1
  exact ⟨hA, hB, hcard, (shd_eq_zero_iff_subset hB).mpr hsub, hne⟩

/-- Disproof of the literal `MetricSubsetSpace` claim in Proposition 6
(`prop:hdmetricsubsetspace`, `main.tex:406-409`): no literal `MetricSubsetSpace` on nonempty finite
sets of reals with the cardinality preorder can agree with `shd` on `|A| ≤ |B|`. -/
theorem not_metricSubsetSpace_shd :
    ¬ ∃ M : MetricSubsetSpace {A : Finset ℝ // A.Nonempty},
      (∀ A B, M.le A B ↔ A.1.card ≤ B.1.card) ∧
      (∀ A B, A.1.card ≤ B.1.card → M.dist A B = shd A.1 B.1) := by
  rintro ⟨M, _, hdist⟩
  let A : {A : Finset ℝ // A.Nonempty} := ⟨{0}, shd_counterexample.1⟩
  let B : {A : Finset ℝ // A.Nonempty} := ⟨{0, 1}, shd_counterexample.2.1⟩
  have hle : A.1.card ≤ B.1.card := shd_counterexample.2.2.1
  have hM0 : M.dist A B = 0 := by rw [hdist A B hle, shd_counterexample.2.2.2.1]
  have hAB : A = B := M.eq_of_dist_eq_zero hM0
  exact shd_counterexample.2.2.2.2 (congrArg Subtype.val hAB)

end Papers.arxiv_1901_11453

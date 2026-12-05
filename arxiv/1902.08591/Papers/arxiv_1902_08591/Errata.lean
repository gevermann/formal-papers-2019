module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   S. Ramkumar, C. Ganesa Moorthy, "Urysohn Lemmas in Topological Vector Spaces",
   arXiv:1902.08591v1, https://arxiv.org/abs/1902.08591. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1902_08591.Preliminaries

/-!
# Statement and Proof Counterexamples for Urysohn Lemmas in Topological Vector Spaces

This module formalizes concrete counterexamples on genuine Mathlib carriers for three statement
and proof discrepancies in `main.tex` (`arXiv:1902.08591v1`):

1. Proposition 7 (`lines 56–59`) states that every convex subset of a locally convex space with
   more than one point is convex completely regular, via `y ↦ min (p (x - y)) 1`. That function
   is quasiconvex rather than convex in general, and neither `Set.Icc (0 : ℝ) 2` nor
   `(Set.univ : Set ℝ)` is convex completely regular.
2. First Urysohn lemma 8 (`line 61`) and Second Urysohn lemma 10 (`line 72`) omit the hypothesis
   that the ambient subset `A` is convex. The non-convex two-interval union
   `twoIntervalUnion = [0, 1] ∪ [2, 3] ⊆ ℝ` satisfies all stated hypotheses (locally convex,
   convex normal, locally compact, and complete in the seminormed space `ℝ`), yet admits no
   quasiconvex function `f : twoIntervalUnion → ℝ` (nor `1 - f`).
3. The proofs of Proposition 4 (`line 44`) and Lemma 9 (`line 69`) assert that for a finite open
   cover `⋃ i, (x_i + U_i) ∩ A` of `A₀` by open convex neighborhoods of `0`, the convex hull of
   the union is open in `A`. On the compact convex set `parabolaHornSet ⊆ ℝ^3` and
   `parabolaHornA0 = [0, 1] × {0} × {1}`, an explicit finite open convex cover yields a convex hull
   that is not open in `parabolaHornSet`.

## Main declarations

* Proposition 7 counterexamples (Discrepancy 1):
  * `Papers.arxiv_1902_08591.not_convexOn_Icc_min_norm_one`,
    `Papers.arxiv_1902_08591.not_convexOn_min_norm_one`
  * `Papers.arxiv_1902_08591.nontrivial_Icc_zero_two`,
    `Papers.arxiv_1902_08591.convex_Icc_zero_two`
  * `Papers.arxiv_1902_08591.not_isConvexCompletelyRegular_Icc_two`,
    `Papers.arxiv_1902_08591.not_isConvexCompletelyRegular_univ`
* Missing convexity of `A` in First Urysohn lemma 8 and Second Urysohn lemma 10 (Discrepancy 2):
  * `Papers.arxiv_1902_08591.twoIntervalUnion`, `Papers.arxiv_1902_08591.twoIntervalUnion_def`,
    `Papers.arxiv_1902_08591.not_convex_twoIntervalUnion`
  * `Papers.arxiv_1902_08591.isClosed_twoIntervalUnion`,
    `Papers.arxiv_1902_08591.isCompact_twoIntervalUnion`,
    `Papers.arxiv_1902_08591.locallyCompactSpace_twoIntervalUnion`,
    `Papers.arxiv_1902_08591.isComplete_twoIntervalUnion`,
    `Papers.arxiv_1902_08591.withSeminorms_real`
  * `Papers.arxiv_1902_08591.isLocallyConvexSubset_twoIntervalUnion`,
    `Papers.arxiv_1902_08591.isConvexNormal_twoIntervalUnion`
  * `Papers.arxiv_1902_08591.twoIntervalUnionA0`, `Papers.arxiv_1902_08591.twoIntervalUnionB`,
    `Papers.arxiv_1902_08591.twoIntervalUnionA0_nonempty`,
    `Papers.arxiv_1902_08591.isClosed_twoIntervalUnionA0`,
    `Papers.arxiv_1902_08591.isCompact_twoIntervalUnionA0`,
    `Papers.arxiv_1902_08591.convex_twoIntervalUnionA0`,
    `Papers.arxiv_1902_08591.isOpen_twoIntervalUnionB`,
    `Papers.arxiv_1902_08591.convex_twoIntervalUnionB`,
    `Papers.arxiv_1902_08591.twoIntervalUnionA0_subset_B`,
    `Papers.arxiv_1902_08591.twoIntervalUnionB_compl_nonempty`
  * `Papers.arxiv_1902_08591.not_exists_quasiconvexOn_twoIntervalUnion`,
    `Papers.arxiv_1902_08591.not_exists_one_sub_quasiconvexOn_twoIntervalUnion`
* Convex-hull openness step in Proposition 4 and Lemma 9 (Discrepancy 3):
  * `Papers.arxiv_1902_08591.parabolaHornSet`, `Papers.arxiv_1902_08591.parabolaHornA0`,
    `Papers.arxiv_1902_08591.mem_parabolaHornSet_iff`,
    `Papers.arxiv_1902_08591.mem_parabolaHornA0_iff`
  * `Papers.arxiv_1902_08591.convex_parabolaHornSet`,
    `Papers.arxiv_1902_08591.isClosed_parabolaHornSet`,
    `Papers.arxiv_1902_08591.isCompact_parabolaHornSet`,
    `Papers.arxiv_1902_08591.isLocallyConvexSubset_parabolaHornSet`,
    `Papers.arxiv_1902_08591.locallyCompactSpace_parabolaHornSet`,
    `Papers.arxiv_1902_08591.isComplete_parabolaHornSet`
  * `Papers.arxiv_1902_08591.parabolaHornA0_subset`,
    `Papers.arxiv_1902_08591.parabolaHornA0_nonempty`,
    `Papers.arxiv_1902_08591.isClosed_parabolaHornA0`,
    `Papers.arxiv_1902_08591.isCompact_parabolaHornA0`,
    `Papers.arxiv_1902_08591.convex_parabolaHornA0`
  * `Papers.arxiv_1902_08591.parabolaHornX1`, `Papers.arxiv_1902_08591.parabolaHornX2`,
    `Papers.arxiv_1902_08591.parabolaHornX3`, `Papers.arxiv_1902_08591.parabolaHornU1`,
    `Papers.arxiv_1902_08591.parabolaHornU3`, `Papers.arxiv_1902_08591.parabolaHornCover`
  * `Papers.arxiv_1902_08591.parabolaHornX1_mem_A0`,
    `Papers.arxiv_1902_08591.parabolaHornX2_mem_A0`,
    `Papers.arxiv_1902_08591.parabolaHornX3_mem_A0`,
    `Papers.arxiv_1902_08591.isOpen_parabolaHornU1`,
    `Papers.arxiv_1902_08591.convex_parabolaHornU1`,
    `Papers.arxiv_1902_08591.neg_parabolaHornU1`,
    `Papers.arxiv_1902_08591.zero_mem_parabolaHornU1`,
    `Papers.arxiv_1902_08591.isOpen_parabolaHornU3`,
    `Papers.arxiv_1902_08591.convex_parabolaHornU3`,
    `Papers.arxiv_1902_08591.neg_parabolaHornU3`,
    `Papers.arxiv_1902_08591.zero_mem_parabolaHornU3`,
    `Papers.arxiv_1902_08591.parabolaHornA0_subset_cover`
  * `Papers.arxiv_1902_08591.isCompact_closure_parabolaHornU1_inter`,
    `Papers.arxiv_1902_08591.isCompact_closure_parabolaHornU2_inter`,
    `Papers.arxiv_1902_08591.isCompact_closure_parabolaHornU3_inter`
  * `Papers.arxiv_1902_08591.convexHull_parabolaHornCover_subset`,
    `Papers.arxiv_1902_08591.not_isOpen_convexHull_cover_parabolaHornSet`

## Source correspondence

* Discrepancy 1 corresponds to Proposition 7 (`main.tex`, `arXiv:1902.08591v1`, `lines 56–59`).
* Discrepancy 2 corresponds to First Urysohn lemma 8 (`lines 60–65`) and Second Urysohn lemma 10
  (`lines 71–74`).
* Discrepancy 3 corresponds to the proofs of Proposition 4 (`lines 38–45`) and Lemma 9
  (`lines 66–70`).

## Formalization notes

All three items above are formalized with counterexamples on `ℝ` and `EuclideanSpace ℝ (Fin 3)`
satisfying the standing and local hypotheses of the corresponding statements and proofs.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_1902_08591

section Proposition7Counterexample

/-- The truncated distance `y ↦ min |y| 1` fails to be convex on `[0, 2]`. -/
theorem not_convexOn_Icc_min_norm_one :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (fun y : ℝ ↦ min |y| 1) := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hineq := h.2 h0 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at hineq

/-- The truncated distance `y ↦ min |y| 1` fails to be convex on `ℝ`. -/
theorem not_convexOn_min_norm_one :
    ¬ ConvexOn ℝ (Set.univ : Set ℝ) (fun y : ℝ ↦ min |y| 1) :=
  fun h ↦ not_convexOn_Icc_min_norm_one (h.subset (Set.subset_univ _) (convex_Icc 0 2))

private lemma not_isConvexCompletelyRegular_of_zero_one_two {A : Set ℝ}
    (h0 : (0 : ℝ) ∈ A) (h1 : (1 : ℝ) ∈ A) (h2 : (2 : ℝ) ∈ A) :
    ¬ IsConvexCompletelyRegular A := by
  intro h
  obtain ⟨hA_conv, hsep⟩ := isConvexCompletelyRegular_iff.mp h
  let x : A := ⟨0, h0⟩
  let B : Set A := {y : A | y.1 < 1}
  have hB_open : IsOpen B := isOpen_Iio.preimage continuous_subtype_val
  have hB_conv : Convex ℝ (Subtype.val '' B) := by
    rw [show B = (↑) ⁻¹' Set.Iio (1 : ℝ) from rfl, Subtype.image_preimage_coe]
    exact hA_conv.inter (convex_Iio (1 : ℝ))
  have hxB : x ∈ B := by
    change (0 : ℝ) < 1
    norm_num
  obtain ⟨f, hfx, hfBc, _, hf_conv⟩ := hsep x B hB_open hB_conv hxB
  have h1Bc : (⟨1, h1⟩ : A) ∈ Bᶜ := by
    change ¬ (1 : ℝ) < 1
    norm_num
  have h2Bc : (⟨2, h2⟩ : A) ∈ Bᶜ := by
    change ¬ (2 : ℝ) < 1
    norm_num
  have hf1 : f ⟨1, h1⟩ = 1 := hfBc h1Bc
  have hf2 : f ⟨2, h2⟩ = 1 := hfBc h2Bc
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmid_eq : (1 / 2 : ℝ) • x.1 + (1 - 1 / 2 : ℝ) • (⟨2, h2⟩ : A).1 = 1 := by
    change (1 / 2 : ℝ) * 0 + (1 - 1 / 2 : ℝ) * 2 = 1
    norm_num
  have hmid : (1 / 2 : ℝ) • x.1 + (1 - 1 / 2 : ℝ) • (⟨2, h2⟩ : A).1 ∈ A := by
    rw [hmid_eq]
    exact h1
  have hineq := ((convexOn_subspaceExtend_iff f).mp hf_conv).2 x ⟨2, h2⟩ ht hmid
  have hcoe : (⟨(1 / 2 : ℝ) • x.1 + (1 - 1 / 2 : ℝ) • (⟨2, h2⟩ : A).1, hmid⟩ : A) =
      ⟨1, h1⟩ :=
    Subtype.ext hmid_eq
  rw [hcoe, hf1, hfx, hf2] at hineq
  linarith

/-- The closed interval `[0, 2]` in `ℝ` has at least two distinct points. -/
theorem nontrivial_Icc_zero_two : (Set.Icc (0 : ℝ) 2).Nontrivial :=
  ⟨0, ⟨le_rfl, by norm_num⟩, 2, ⟨by norm_num, le_rfl⟩, by norm_num⟩

/-- The closed interval `[0, 2]` in `ℝ` is convex. -/
theorem convex_Icc_zero_two : Convex ℝ (Set.Icc (0 : ℝ) 2) :=
  convex_Icc 0 2

/-- The nontrivial compact convex set `[0, 2] ⊆ ℝ` is not convex completely regular. -/
theorem not_isConvexCompletelyRegular_Icc_two :
    ¬ IsConvexCompletelyRegular (Set.Icc (0 : ℝ) 2) :=
  not_isConvexCompletelyRegular_of_zero_one_two
    ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩

/-- The entire space `ℝ` is not convex completely regular. -/
theorem not_isConvexCompletelyRegular_univ :
    ¬ IsConvexCompletelyRegular (Set.univ : Set ℝ) :=
  not_isConvexCompletelyRegular_of_zero_one_two (Set.mem_univ 0) (Set.mem_univ 1) (Set.mem_univ 2)

end Proposition7Counterexample

section TwoIntervalUnionCounterexample

/-- The disjoint union of two closed unit intervals `[0, 1] ∪ [2, 3]` in `ℝ`. -/
def twoIntervalUnion : Set ℝ := Set.Icc (0 : ℝ) 1 ∪ Set.Icc (2 : ℝ) 3

/-- Definitional unfolding of `Papers.arxiv_1902_08591.twoIntervalUnion`. -/
theorem twoIntervalUnion_def :
    twoIntervalUnion = Set.Icc (0 : ℝ) 1 ∪ Set.Icc (2 : ℝ) 3 := by
  rfl

/-- The two-interval union `[0, 1] ∪ [2, 3]` is not convex. -/
theorem not_convex_twoIntervalUnion : ¬ Convex ℝ twoIntervalUnion := by
  intro hconv
  have h0 : (0 : ℝ) ∈ twoIntervalUnion := Or.inl ⟨le_rfl, zero_le_one⟩
  have h2 : (2 : ℝ) ∈ twoIntervalUnion := Or.inr ⟨le_rfl, by norm_num⟩
  have hmid : (1 / 4 : ℝ) • (0 : ℝ) + (3 / 4 : ℝ) • (2 : ℝ) ∈ twoIntervalUnion :=
    hconv h0 h2 (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 4 : ℝ) • (0 : ℝ) + (3 / 4 : ℝ) • (2 : ℝ) = 3 / 2 := by norm_num
  rw [heq] at hmid
  rcases hmid with ⟨_, hle⟩ | ⟨hge, _⟩ <;> linarith

/-- The two-interval union `[0, 1] ∪ [2, 3]` is closed in `ℝ`. -/
theorem isClosed_twoIntervalUnion : IsClosed twoIntervalUnion :=
  isClosed_Icc.union isClosed_Icc

/-- The two-interval union `[0, 1] ∪ [2, 3]` is compact in `ℝ`. -/
theorem isCompact_twoIntervalUnion : IsCompact twoIntervalUnion :=
  isCompact_Icc.union isCompact_Icc

/-- The subspace `[0, 1] ∪ [2, 3]` of `ℝ` is locally compact. -/
theorem locallyCompactSpace_twoIntervalUnion : LocallyCompactSpace twoIntervalUnion :=
  isClosed_twoIntervalUnion.locallyCompactSpace

/-- The two-interval union `[0, 1] ∪ [2, 3]` is complete in `ℝ`. -/
theorem isComplete_twoIntervalUnion : IsComplete twoIntervalUnion :=
  isClosed_twoIntervalUnion.isComplete

/-- The topology on `ℝ` is induced by the single seminorm `normSeminorm ℝ ℝ`. -/
theorem withSeminorms_real : WithSeminorms (fun _ : Unit ↦ normSeminorm ℝ ℝ) :=
  norm_withSeminorms ℝ ℝ

/-- The two-interval union `[0, 1] ∪ [2, 3]` is a locally convex subset of `ℝ`. -/
theorem isLocallyConvexSubset_twoIntervalUnion : IsLocallyConvexSubset twoIntervalUnion := by
  rw [isLocallyConvexSubset_iff]
  intro x U hU
  obtain ⟨t, ht_nhds, ht_sub⟩ := (mem_nhds_subtype twoIntervalUnion x U).mp hU
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp ht_nhds
  let δ : ℝ := min r (1 / 2)
  have hδ : 0 < δ := lt_min hr (by norm_num)
  have hball_nhds : Metric.ball x.1 δ ∈ 𝓝 x.1 := Metric.ball_mem_nhds x.1 hδ
  have hball_sub : Metric.ball x.1 δ ⊆ t :=
    (Metric.ball_subset_ball (min_le_left r (1 / 2))).trans hr_sub
  refine ⟨(↑) ⁻¹' Metric.ball x.1 δ,
    continuousAt_subtype_val.preimage_mem_nhds hball_nhds, ?_,
    (Set.preimage_mono hball_sub).trans ht_sub⟩
  rw [Subtype.image_preimage_coe]
  rcases x.2 with hx1 | hx2
  · have hinter : twoIntervalUnion ∩ Metric.ball x.1 δ = Set.Icc 0 1 ∩ Metric.ball x.1 δ := by
      ext y
      simp only [Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq]
      refine ⟨fun ⟨hy_mem, hy_ball⟩ ↦ ⟨?_, hy_ball⟩, fun ⟨hy1, hy_ball⟩ ↦ ⟨Or.inl hy1, hy_ball⟩⟩
      rcases hy_mem with hy1 | hy2
      · exact hy1
      · have hδ_le : δ ≤ 1 / 2 := min_le_right r (1 / 2)
        have hy_lt : y < 3 / 2 := by
          have := (abs_lt.mp hy_ball).2
          linarith [hx1.2]
        linarith [hy2.1]
    rw [hinter]
    exact (convex_Icc 0 1).inter (convex_ball x.1 δ)
  · have hinter : twoIntervalUnion ∩ Metric.ball x.1 δ = Set.Icc 2 3 ∩ Metric.ball x.1 δ := by
      ext y
      simp only [Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq]
      refine ⟨fun ⟨hy_mem, hy_ball⟩ ↦ ⟨?_, hy_ball⟩, fun ⟨hy2, hy_ball⟩ ↦ ⟨Or.inr hy2, hy_ball⟩⟩
      rcases hy_mem with hy1 | hy2
      · have hδ_le : δ ≤ 1 / 2 := min_le_right r (1 / 2)
        have hy_gt : 3 / 2 < y := by
          have := (abs_lt.mp hy_ball).1
          linarith [hx2.1]
        linarith [hy1.2]
      · exact hy2
    rw [hinter]
    exact (convex_Icc 2 3).inter (convex_ball x.1 δ)

private lemma convex_subset_twoIntervalUnion_cases {S : Set ℝ}
    (hS_sub : S ⊆ twoIntervalUnion) (hS_conv : Convex ℝ S) :
    S ⊆ Set.Icc 0 1 ∨ S ⊆ Set.Icc 2 3 := by
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hnot1, hnot2⟩ := hnot
  rw [Set.not_subset] at hnot1 hnot2
  obtain ⟨b, hbS, hb1⟩ := hnot1
  obtain ⟨a, haS, ha2⟩ := hnot2
  have ha1 : a ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hS_sub haS with h | h
    · exact h
    · exact (ha2 h).elim
  have hb2 : b ∈ Set.Icc (2 : ℝ) 3 := by
    rcases hS_sub hbS with h | h
    · exact (hb1 h).elim
    · exact h
  let t : ℝ := (3 / 2 - a) / (b - a)
  have hba : 0 < b - a := by linarith [ha1.2, hb2.1]
  have ht0 : 0 ≤ t := div_nonneg (by linarith [ha1.2]) hba.le
  have h1t0 : 0 ≤ 1 - t := by
    rw [sub_nonneg, div_le_one hba]
    linarith [hb2.1]
  have hmem : (1 - t) • a + t • b ∈ S :=
    hS_conv haS hbS h1t0 ht0 (sub_add_cancel 1 t)
  have heq : (1 - t) • a + t • b = 3 / 2 := by
    change (1 - t) * a + t * b = 3 / 2
    dsimp [t]
    field_simp [hba.ne']
    ring
  rw [heq] at hmem
  rcases hS_sub hmem with ⟨_, hle⟩ | ⟨hge, _⟩ <;> linarith

private lemma isConvexNormal_twoIntervalUnion_aux
    {A₀ B : Set twoIntervalUnion} (hA₀_ne : A₀.Nonempty) (hA₀_cl : IsClosed A₀)
    (hB_open : IsOpen B) (hB_conv : Convex ℝ (Subtype.val '' B)) (hA₀B : A₀ ⊆ B)
    {l u : ℝ} (hB_sub : Subtype.val '' B ⊆ Set.Icc l u)
    (hIcc_eq : twoIntervalUnion ∩ Set.Ioo (l - 1 / 2) (u + 1 / 2) = Set.Icc l u) :
    ∃ C : Set twoIntervalUnion,
      IsOpen C ∧ Convex ℝ (Subtype.val '' C) ∧ A₀ ⊆ C ∧ closure C ⊆ B := by
  have _ : CompactSpace twoIntervalUnion := isCompact_iff_compactSpace.mp isCompact_twoIntervalUnion
  have hA₀_cpt : IsCompact (Subtype.val '' A₀) := hA₀_cl.isCompact.image continuous_subtype_val
  have hA₀_ne_img : (Subtype.val '' A₀).Nonempty := hA₀_ne.image _
  let a : ℝ := sInf (Subtype.val '' A₀)
  let b : ℝ := sSup (Subtype.val '' A₀)
  have ha_mem : a ∈ Subtype.val '' A₀ := hA₀_cpt.sInf_mem hA₀_ne_img
  have hb_mem : b ∈ Subtype.val '' A₀ := hA₀_cpt.sSup_mem hA₀_ne_img
  have hA₀_sub_img : Subtype.val '' A₀ ⊆ Subtype.val '' B := Set.image_mono hA₀B
  have hIcc_ab_sub_B : Set.Icc a b ⊆ Subtype.val '' B :=
    hB_conv.ordConnected.out (hA₀_sub_img ha_mem) (hA₀_sub_img hb_mem)
  obtain ⟨U, hU_open, hUB⟩ := isOpen_induced_iff.mp hB_open
  have hB_img_sub_U : Subtype.val '' B ⊆ U := by
    rintro _ ⟨y, hyB, rfl⟩
    rw [← hUB] at hyB
    exact hyB
  have hIcc_sub_U : Set.Icc a b ⊆ U := hIcc_ab_sub_B.trans hB_img_sub_U
  obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_cthickening_subset_open hU_open hIcc_sub_U
  let C : Set twoIntervalUnion :=
    (↑) ⁻¹' (Set.Ioo (a - δ) (b + δ) ∩ Set.Ioo (l - 1 / 2) (u + 1 / 2))
  refine ⟨C, ((isOpen_Ioo).inter isOpen_Ioo).preimage continuous_subtype_val, ?_, ?_, ?_⟩
  · have hC_img : Subtype.val '' C = Set.Ioo (a - δ) (b + δ) ∩ Set.Icc l u := by
      dsimp [C]
      rw [← Set.preimage_inter, Subtype.image_preimage_coe]
      ext y
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨hyU, hy1, hy2⟩
        refine ⟨hy1, ?_⟩
        rw [← hIcc_eq]
        exact ⟨hyU, hy2⟩
      · rintro ⟨hy1, hyIcc⟩
        rw [← hIcc_eq] at hyIcc
        exact ⟨hyIcc.1, hy1, hyIcc.2⟩
    rw [hC_img]
    exact (convex_Ioo _ _).inter (convex_Icc _ _)
  · intro x hxA₀
    have hx_img : x.1 ∈ Subtype.val '' A₀ := ⟨x, hxA₀, rfl⟩
    have hax : a ≤ x.1 := csInf_le hA₀_cpt.bddBelow hx_img
    have hxb : x.1 ≤ b := le_csSup hA₀_cpt.bddAbove hx_img
    have hx_lu : x.1 ∈ Set.Icc l u := hB_sub (hA₀_sub_img hx_img)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hx_lu.1], by linarith [hx_lu.2]⟩⟩
  · let D : Set twoIntervalUnion :=
      (↑) ⁻¹' (Set.Icc (a - δ) (b + δ) ∩ Set.Icc l u)
    have hD_closed : IsClosed D :=
      (isClosed_Icc.inter isClosed_Icc).preimage continuous_subtype_val
    have hCD : C ⊆ D := by
      intro x hxC
      have hx_Icc : x.1 ∈ Set.Icc l u := by
        rw [← hIcc_eq]
        exact ⟨x.2, hxC.2⟩
      exact ⟨⟨le_of_lt hxC.1.1, le_of_lt hxC.1.2⟩, hx_Icc⟩
    refine (closure_minimal hCD hD_closed).trans fun y hyD ↦ ?_
    have hy1 : a - δ ≤ y.1 := hyD.1.1
    have hy2 : y.1 ≤ b + δ := hyD.1.2
    have hab : a ≤ b := csInf_le hA₀_cpt.bddBelow hb_mem
    let z : ℝ := max a (min y.1 b)
    have hz_mem : z ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    have hyz : dist y.1 z ≤ δ := by
      rw [Real.dist_eq, abs_le]
      dsimp [z]
      by_cases hya : a ≤ y.1
      · by_cases hyb : y.1 ≤ b
        · rw [min_eq_left hyb, max_eq_right hya]
          constructor <;> linarith
        · rw [min_eq_right (le_of_not_ge hyb), max_eq_right hab]
          constructor <;> linarith
      · rw [min_eq_left (le_trans (le_of_not_ge hya) hab), max_eq_left (le_of_not_ge hya)]
        constructor <;> linarith
    have hy_cthick : y.1 ∈ Metric.cthickening δ (Set.Icc a b) :=
      Metric.mem_cthickening_of_dist_le y.1 z δ (Set.Icc a b) hz_mem hyz
    rw [← hUB]
    exact hthick hy_cthick

/-- The non-convex set `[0, 1] ∪ [2, 3] ⊆ ℝ` is convex normal. -/
theorem isConvexNormal_twoIntervalUnion : IsConvexNormal twoIntervalUnion := by
  rw [isConvexNormal_iff]
  refine ⟨isLocallyConvexSubset_twoIntervalUnion,
    fun A₀ B hA₀_ne hA₀_cl hB_open hB_conv hA₀B ↦ ?_⟩
  have hB_sub_union : Subtype.val '' B ⊆ twoIntervalUnion := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  rcases convex_subset_twoIntervalUnion_cases hB_sub_union hB_conv with hB1 | hB2
  · refine isConvexNormal_twoIntervalUnion_aux hA₀_ne hA₀_cl hB_open hB_conv hA₀B hB1 ?_
    ext y
    simp only [Set.mem_inter_iff, twoIntervalUnion_def, Set.mem_union, Set.mem_Icc, Set.mem_Ioo]
    exact ⟨fun ⟨hy, hy_lt, hy_gt⟩ ↦ hy.elim id fun h ↦ absurd h.1 (by linarith),
      fun hy ↦ ⟨Or.inl hy, by linarith [hy.1], by linarith [hy.2]⟩⟩
  · refine isConvexNormal_twoIntervalUnion_aux hA₀_ne hA₀_cl hB_open hB_conv hA₀B hB2 ?_
    ext y
    simp only [Set.mem_inter_iff, twoIntervalUnion_def, Set.mem_union, Set.mem_Icc, Set.mem_Ioo]
    exact ⟨fun ⟨hy, hy_lt, hy_gt⟩ ↦ hy.elim (fun h ↦ absurd h.2 (by linarith)) id,
      fun hy ↦ ⟨Or.inr hy, by linarith [hy.1], by linarith [hy.2]⟩⟩

/-- The singleton `{0}` inside `twoIntervalUnion`. -/
def twoIntervalUnionA0 : Set twoIntervalUnion :=
  {⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩}

/-- The clopen convex interval `[0, 1]` inside `twoIntervalUnion`. -/
def twoIntervalUnionB : Set twoIntervalUnion :=
  {x : twoIntervalUnion | x.1 ≤ 1}

/-- `twoIntervalUnionA0` is nonempty. -/
theorem twoIntervalUnionA0_nonempty : twoIntervalUnionA0.Nonempty :=
  Set.singleton_nonempty _

/-- `twoIntervalUnionA0` is closed in `twoIntervalUnion`. -/
theorem isClosed_twoIntervalUnionA0 : IsClosed twoIntervalUnionA0 :=
  isClosed_singleton

/-- `twoIntervalUnionA0` is compact in `twoIntervalUnion`. -/
theorem isCompact_twoIntervalUnionA0 : IsCompact twoIntervalUnionA0 :=
  isCompact_singleton

/-- The ambient image of `twoIntervalUnionA0` in `ℝ` is convex. -/
theorem convex_twoIntervalUnionA0 : Convex ℝ (Subtype.val '' twoIntervalUnionA0) := by
  rw [twoIntervalUnionA0, Set.image_singleton]
  exact convex_singleton 0

/-- `twoIntervalUnionB` is open in `twoIntervalUnion`. -/
theorem isOpen_twoIntervalUnionB : IsOpen twoIntervalUnionB := by
  have heq : twoIntervalUnionB = (↑) ⁻¹' Set.Iio (3 / 2 : ℝ) := by
    ext x
    simp only [twoIntervalUnionB, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
    refine ⟨fun h ↦ by linarith, fun h ↦ ?_⟩
    rcases x.2 with hx1 | hx2
    · exact hx1.2
    · linarith [hx2.1]
  rw [heq]
  exact isOpen_Iio.preimage continuous_subtype_val

/-- The ambient image of `twoIntervalUnionB` in `ℝ` is convex. -/
theorem convex_twoIntervalUnionB : Convex ℝ (Subtype.val '' twoIntervalUnionB) := by
  have heq : Subtype.val '' twoIntervalUnionB = Set.Icc (0 : ℝ) 1 := by
    ext y
    simp only [Set.mem_image, Subtype.exists, twoIntervalUnionB, Set.mem_ofPred_eq,
      exists_and_right, exists_eq_right]
    refine ⟨fun ⟨hy_union, hy1⟩ ↦ ?_, fun hy ↦ ⟨Or.inl hy, hy.2⟩⟩
    rcases hy_union with hy | hy
    · exact hy
    · linarith [hy.1]
  rw [heq]
  exact convex_Icc 0 1

/-- `twoIntervalUnionA0` is contained in `twoIntervalUnionB`. -/
theorem twoIntervalUnionA0_subset_B : twoIntervalUnionA0 ⊆ twoIntervalUnionB := by
  intro x hx
  rw [twoIntervalUnionA0, Set.mem_singleton_iff] at hx
  subst hx
  change (0 : ℝ) ≤ 1
  norm_num

/-- The complement of `twoIntervalUnionB` in `twoIntervalUnion` is nonempty. -/
theorem twoIntervalUnionB_compl_nonempty : twoIntervalUnionBᶜ.Nonempty :=
  ⟨⟨2, Or.inr ⟨le_rfl, by norm_num⟩⟩, by
    change ¬ (2 : ℝ) ≤ 1
    norm_num⟩

/-- No function `f : twoIntervalUnion → ℝ` has quasiconvex extension
`subspaceExtend twoIntervalUnion f`, because quasiconvexity forces the domain to be convex. -/
theorem not_exists_quasiconvexOn_twoIntervalUnion :
    ¬ ∃ f : twoIntervalUnion → ℝ,
      QuasiconvexOn ℝ twoIntervalUnion (subspaceExtend twoIntervalUnion f) :=
  fun ⟨_, hf⟩ ↦ not_convex_twoIntervalUnion hf.convex

/-- Equivalently, no function `f : twoIntervalUnion → ℝ` makes `1 - f` quasiconvex on
`twoIntervalUnion`. -/
theorem not_exists_one_sub_quasiconvexOn_twoIntervalUnion :
    ¬ ∃ f : twoIntervalUnion → ℝ,
      QuasiconvexOn ℝ twoIntervalUnion (subspaceExtend twoIntervalUnion (fun x ↦ 1 - f x)) :=
  fun ⟨f, hf⟩ ↦ not_exists_quasiconvexOn_twoIntervalUnion ⟨fun x ↦ 1 - f x, hf⟩

end TwoIntervalUnionCounterexample

section ParabolaHornCounterexample

/-- Compact convex subset of `ℝ^3` whose cross-sections vary continuously with `p 0` and flatten
to segments at `p 2 = 0` while opening out parabolically near `p 0 = 1/2`. -/
def parabolaHornSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Set.Icc 0 1 ∧ |p 1| ≤ 1 ∧ p 2 ∈ Set.Icc 0 1 ∧
    p 1 ^ 2 ≤ (p 2 / 4 + (1 - |2 * p 0 - 1|)) * p 2}

/-- The closed segment `[0, 1] × {0} × {1}` inside `parabolaHornSet`. -/
def parabolaHornA0 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 = 0 ∧ p 2 = 1}

/-- Membership characterization for `parabolaHornSet`. -/
theorem mem_parabolaHornSet_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ parabolaHornSet ↔
      p 0 ∈ Set.Icc 0 1 ∧ |p 1| ≤ 1 ∧ p 2 ∈ Set.Icc 0 1 ∧
        p 1 ^ 2 ≤ (p 2 / 4 + (1 - |2 * p 0 - 1|)) * p 2 := by
  rfl

/-- Membership characterization for `parabolaHornA0`. -/
theorem mem_parabolaHornA0_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ parabolaHornA0 ↔ p 0 ∈ Set.Icc 0 1 ∧ p 1 = 0 ∧ p 2 = 1 := by
  rfl

private lemma parabolaHornSet_nonneg_width {p : EuclideanSpace ℝ (Fin 3)}
    (hp0 : p 0 ∈ Set.Icc (0 : ℝ) 1) (hp2 : 0 ≤ p 2) :
    0 ≤ p 2 / 4 + (1 - |2 * p 0 - 1|) := by
  have habs : |2 * p 0 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hp0.1], by linarith [hp0.2]⟩
  linarith

private lemma quadratic_mul_convex_comb {y₁ y₂ u₁ u₂ z₁ z₂ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (h₁ : y₁ ^ 2 ≤ u₁ * z₁) (h₂ : y₂ ^ 2 ≤ u₂ * z₂) :
    (a * y₁ + b * y₂) ^ 2 ≤ (a * u₁ + b * u₂) * (a * z₁ + b * z₂) := by
  have hcross_sq : (2 * y₁ * y₂) ^ 2 ≤ (u₁ * z₂ + u₂ * z₁) ^ 2 := by
    have hdiff : (u₁ * z₂ + u₂ * z₁) ^ 2 - (2 * y₁ * y₂) ^ 2 =
        (u₁ * z₂ - u₂ * z₁) ^ 2 + 4 * (u₁ * z₁ * (u₂ * z₂) - y₁ ^ 2 * y₂ ^ 2) := by ring
    have hprod : y₁ ^ 2 * y₂ ^ 2 ≤ u₁ * z₁ * (u₂ * z₂) :=
      mul_le_mul h₁ h₂ (sq_nonneg y₂) (mul_nonneg hu₁ hz₁)
    linarith [sq_nonneg (u₁ * z₂ - u₂ * z₁)]
  have hsum_nonneg : 0 ≤ u₁ * z₂ + u₂ * z₁ :=
    add_nonneg (mul_nonneg hu₁ hz₂) (mul_nonneg hu₂ hz₁)
  have hcross : 2 * y₁ * y₂ ≤ u₁ * z₂ + u₂ * z₁ := by
    have habs := sq_le_sq.mp hcross_sq
    rw [abs_of_nonneg hsum_nonneg] at habs
    exact (le_abs_self _).trans habs
  have hmain : (a * u₁ + b * u₂) * (a * z₁ + b * z₂) - (a * y₁ + b * y₂) ^ 2 =
      a ^ 2 * (u₁ * z₁ - y₁ ^ 2) + b ^ 2 * (u₂ * z₂ - y₂ ^ 2) +
        a * b * (u₁ * z₂ + u₂ * z₁ - 2 * y₁ * y₂) := by ring
  have ht1 : 0 ≤ a ^ 2 * (u₁ * z₁ - y₁ ^ 2) := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h₁)
  have ht2 : 0 ≤ b ^ 2 * (u₂ * z₂ - y₂ ^ 2) := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr h₂)
  have ht3 : 0 ≤ a * b * (u₁ * z₂ + u₂ * z₁ - 2 * y₁ * y₂) :=
    mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hcross)
  linarith

/-- `parabolaHornSet` is convex in `EuclideanSpace ℝ (Fin 3)`. -/
theorem convex_parabolaHornSet : Convex ℝ parabolaHornSet := by
  rintro p hp q hq a b ha hb hab
  rcases hp with ⟨hp0, hp1, hp2, hpq⟩
  rcases hq with ⟨hq0, hq1, hq2, hqq⟩
  refine ⟨convex_Icc (0 : ℝ) 1 hp0 hq0 ha hb hab, ?_,
    convex_Icc (0 : ℝ) 1 hp2 hq2 ha hb hab, ?_⟩
  · change |a * p 1 + b * q 1| ≤ 1
    calc
      |a * p 1 + b * q 1| ≤ |a * p 1| + |b * q 1| := abs_add_le _ _
      _ = a * |p 1| + b * |q 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  · change (a * p 1 + b * q 1) ^ 2 ≤
      ((a * p 2 + b * q 2) / 4 + (1 - |2 * (a * p 0 + b * q 0) - 1|)) * (a * p 2 + b * q 2)
    let u₁ := p 2 / 4 + (1 - |2 * p 0 - 1|)
    let u₂ := q 2 / 4 + (1 - |2 * q 0 - 1|)
    have hu₁ : 0 ≤ u₁ := parabolaHornSet_nonneg_width hp0 hp2.1
    have hu₂ : 0 ≤ u₂ := parabolaHornSet_nonneg_width hq0 hq2.1
    have hcomb := quadratic_mul_convex_comb ha hb hu₁ hu₂ hp2.1 hq2.1 hpq hqq
    have habs_lin : |2 * (a * p 0 + b * q 0) - 1| ≤ a * |2 * p 0 - 1| + b * |2 * q 0 - 1| := by
      have hid : 2 * (a * p 0 + b * q 0) - 1 = a * (2 * p 0 - 1) + b * (2 * q 0 - 1) := by
        calc
          2 * (a * p 0 + b * q 0) - 1 = 2 * (a * p 0 + b * q 0) - (a + b) := by rw [hab]
          _ = a * (2 * p 0 - 1) + b * (2 * q 0 - 1) := by ring
      rw [hid]
      calc
        |a * (2 * p 0 - 1) + b * (2 * q 0 - 1)| ≤ |a * (2 * p 0 - 1)| + |b * (2 * q 0 - 1)| :=
          abs_add_le _ _
        _ = a * |2 * p 0 - 1| + b * |2 * q 0 - 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hu_le :
        a * u₁ + b * u₂ ≤ (a * p 2 + b * q 2) / 4 + (1 - |2 * (a * p 0 + b * q 0) - 1|) := by
      dsimp [u₁, u₂]
      linarith
    have hz_nonneg : 0 ≤ a * p 2 + b * q 2 := add_nonneg (mul_nonneg ha hp2.1) (mul_nonneg hb hq2.1)
    exact hcomb.trans (mul_le_mul_of_nonneg_right hu_le hz_nonneg)

/-- `parabolaHornSet` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_parabolaHornSet : IsClosed parabolaHornSet := by
  let c : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i p ↦ p i
  have hc : ∀ i, Continuous (c i) := PiLp.continuous_apply 2 (fun _ ↦ ℝ)
  have heq : parabolaHornSet =
      {p | c 0 p ∈ Set.Icc 0 1} ∩ {p | |c 1 p| ≤ 1} ∩ {p | c 2 p ∈ Set.Icc 0 1} ∩
        {p | c 1 p ^ 2 ≤ (c 2 p / 4 + (1 - |2 * c 0 p - 1|)) * c 2 p} := by
    ext p
    simp [parabolaHornSet, c, and_assoc]
  rw [heq]
  exact (((isClosed_Icc.preimage (hc 0)).inter (isClosed_Iic.preimage (hc 1).abs)).inter
    (isClosed_Icc.preimage (hc 2))).inter
    (isClosed_le ((hc 1).pow 2)
      ((((hc 2).div_const 4).add (continuous_const.sub
        (((continuous_const.mul (hc 0)).sub continuous_const).abs))).mul (hc 2)))

/-- `parabolaHornSet` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_parabolaHornSet : IsCompact parabolaHornSet := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_parabolaHornSet ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))]
  refine ⟨3, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖p i‖ ^ 2 ≤ 3 ^ 2 := by
    rw [Fin.sum_univ_three]
    have h0 : ‖p 0‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [hp.1.1, hp.1.2]
    have h1 : ‖p 1‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [abs_nonneg (p 1), hp.2.1, sq_abs (p 1)]
    have h2 : ‖p 2‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [hp.2.2.1.1, hp.2.2.1.2]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsum⟩

/-- `parabolaHornSet` is a locally convex subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isLocallyConvexSubset_parabolaHornSet : IsLocallyConvexSubset parabolaHornSet :=
  isLocallyConvexSubset_of_convex convex_parabolaHornSet

/-- `parabolaHornSet` is locally compact in the subspace topology. -/
theorem locallyCompactSpace_parabolaHornSet : LocallyCompactSpace parabolaHornSet :=
  isClosed_parabolaHornSet.locallyCompactSpace

/-- `parabolaHornSet` is complete in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isComplete_parabolaHornSet : IsComplete parabolaHornSet :=
  isClosed_parabolaHornSet.isComplete

/-- `parabolaHornA0` is contained in `parabolaHornSet`. -/
theorem parabolaHornA0_subset : parabolaHornA0 ⊆ parabolaHornSet := by
  rintro p ⟨hp0, hp1, hp2⟩
  refine ⟨hp0, ?_, ?_, ?_⟩
  · simp [hp1]
  · simp [hp2]
  · rw [hp1, hp2]
    have habs : |2 * p 0 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hp0.1], by linarith [hp0.2]⟩
    linarith

/-- `parabolaHornA0` is nonempty. -/
theorem parabolaHornA0_nonempty : parabolaHornA0.Nonempty :=
  ⟨!₂[0, 0, 1], ⟨le_rfl, zero_le_one⟩, by simp, by simp⟩

/-- `parabolaHornA0` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_parabolaHornA0 : IsClosed parabolaHornA0 := by
  let c : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i p ↦ p i
  have hc : ∀ i, Continuous (c i) := PiLp.continuous_apply 2 (fun _ ↦ ℝ)
  have heq : parabolaHornA0 =
      {p | c 0 p ∈ Set.Icc 0 1} ∩ {p | c 1 p = 0} ∩ {p | c 2 p = 1} := by
    ext p
    simp [parabolaHornA0, c, and_assoc]
  rw [heq]
  exact ((isClosed_Icc.preimage (hc 0)).inter (isClosed_eq (hc 1) continuous_const)).inter
    (isClosed_eq (hc 2) continuous_const)

/-- `parabolaHornA0` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_parabolaHornA0 : IsCompact parabolaHornA0 :=
  isCompact_parabolaHornSet.of_isClosed_subset isClosed_parabolaHornA0 parabolaHornA0_subset

/-- `parabolaHornA0` is convex in `EuclideanSpace ℝ (Fin 3)`. -/
theorem convex_parabolaHornA0 : Convex ℝ parabolaHornA0 := by
  rintro p ⟨hp0, hp1, hp2⟩ q ⟨hq0, hq1, hq2⟩ a b ha hb hab
  refine ⟨convex_Icc (0 : ℝ) 1 hp0 hq0 ha hb hab, ?_, ?_⟩
  · change a * p 1 + b * q 1 = 0
    rw [hp1, hq1]
    ring
  · change a * p 2 + b * q 2 = 1
    rw [hp2, hq2]
    linarith

/-- First basepoint `x₁ = (0, 0, 1)` of the cover of `parabolaHornA0`. -/
def parabolaHornX1 : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

/-- Second basepoint `x₂ = (1, 0, 1)` of the cover of `parabolaHornA0`. -/
def parabolaHornX2 : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 1]

/-- Third basepoint `x₃ = (1/2, 0, 1)` of the cover of `parabolaHornA0`. -/
noncomputable def parabolaHornX3 : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, 0, 1]

/-- Open convex symmetric neighborhood `U₁ = {v | |v 0| < 1/4}` of `0` in `ℝ^3`. -/
def parabolaHornU1 : Set (EuclideanSpace ℝ (Fin 3)) := {v | |v 0| < 1 / 4}

/-- Open convex symmetric neighborhood `U₃ = {v | |v 0| < 1/3 ∧ |v 1| < 1/2 ∧ |v 2| < 1/2}`
of `0` in `ℝ^3`. -/
def parabolaHornU3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | |v 0| < 1 / 3 ∧ |v 1| < 1 / 2 ∧ |v 2| < 1 / 2}

/-- Union of the three open neighborhoods covering `parabolaHornA0` in `parabolaHornSet`. -/
noncomputable def parabolaHornCover : Set (EuclideanSpace ℝ (Fin 3)) :=
  ((parabolaHornX1 +ᵥ parabolaHornU1) ∩ parabolaHornSet) ∪
    ((parabolaHornX2 +ᵥ parabolaHornU1) ∩ parabolaHornSet) ∪
    ((parabolaHornX3 +ᵥ parabolaHornU3) ∩ parabolaHornSet)

/-- `parabolaHornX1 ∈ parabolaHornA0`. -/
theorem parabolaHornX1_mem_A0 : parabolaHornX1 ∈ parabolaHornA0 :=
  ⟨⟨le_rfl, zero_le_one⟩, by simp [parabolaHornX1], by simp [parabolaHornX1]⟩

/-- `parabolaHornX2 ∈ parabolaHornA0`. -/
theorem parabolaHornX2_mem_A0 : parabolaHornX2 ∈ parabolaHornA0 :=
  ⟨⟨zero_le_one, le_rfl⟩, by simp [parabolaHornX2], by simp [parabolaHornX2]⟩

/-- `parabolaHornX3 ∈ parabolaHornA0`. -/
theorem parabolaHornX3_mem_A0 : parabolaHornX3 ∈ parabolaHornA0 :=
  ⟨⟨by norm_num [parabolaHornX3], by norm_num [parabolaHornX3]⟩,
    by simp [parabolaHornX3], by simp [parabolaHornX3]⟩

/-- `parabolaHornU1` is open in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_parabolaHornU1 : IsOpen parabolaHornU1 := by
  have heq : parabolaHornU1 =
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) ⁻¹' Set.Ioo (-1 / 4) (1 / 4) := by
    ext v
    simp only [parabolaHornU1, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [heq]
  exact isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)

private lemma abs_convex_comb_lt {x y a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : |x| < r) (hy : |y| < r) : |a * x + b * y| < r := by
  calc
    |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * r + b * r := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hy
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          subst ha1
          simpa using hx
        · exact add_lt_add (mul_lt_mul_of_pos_left hx ha_pos) (mul_lt_mul_of_pos_left hy hb_pos)
    _ = r := by
      calc
        a * r + b * r = (a + b) * r := by ring
        _ = r := by rw [hab, one_mul]

/-- `parabolaHornU1` is convex in `EuclideanSpace ℝ (Fin 3)`. -/
theorem convex_parabolaHornU1 : Convex ℝ parabolaHornU1 :=
  fun _ hu _ hv _ _ ha hb hab ↦ abs_convex_comb_lt ha hb hab hu hv

/-- `parabolaHornU1` is symmetric (`-parabolaHornU1 = parabolaHornU1`). -/
theorem neg_parabolaHornU1 : -parabolaHornU1 = parabolaHornU1 := by
  ext v
  simp [parabolaHornU1]

/-- `0 ∈ parabolaHornU1`. -/
theorem zero_mem_parabolaHornU1 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ parabolaHornU1 := by
  simp [parabolaHornU1]

/-- `parabolaHornU3` is open in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_parabolaHornU3 : IsOpen parabolaHornU3 := by
  have heq : parabolaHornU3 =
      ((fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) ⁻¹' Set.Ioo (-1 / 3) (1 / 3)) ∩
        ((fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) ⁻¹' Set.Ioo (-1 / 2) (1 / 2)) ∩
        ((fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) ⁻¹' Set.Ioo (-1 / 2) (1 / 2)) := by
    ext v
    simp only [parabolaHornU3, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Ioo, abs_lt]
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨⟨⟨by linarith [h0.1], h0.2⟩, ⟨by linarith [h1.1], h1.2⟩⟩,
        ⟨by linarith [h2.1], h2.2⟩⟩
    · rintro ⟨⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩, ⟨h2l, h2r⟩⟩
      exact ⟨⟨by linarith, h0r⟩, ⟨by linarith, h1r⟩, ⟨by linarith, h2r⟩⟩
  rw [heq]
  exact ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2))

/-- `parabolaHornU3` is convex in `EuclideanSpace ℝ (Fin 3)`. -/
theorem convex_parabolaHornU3 : Convex ℝ parabolaHornU3 :=
  fun _ hu _ hv _ _ ha hb hab ↦
    ⟨abs_convex_comb_lt ha hb hab hu.1 hv.1,
      abs_convex_comb_lt ha hb hab hu.2.1 hv.2.1,
      abs_convex_comb_lt ha hb hab hu.2.2 hv.2.2⟩

/-- `parabolaHornU3` is symmetric (`-parabolaHornU3 = parabolaHornU3`). -/
theorem neg_parabolaHornU3 : -parabolaHornU3 = parabolaHornU3 := by
  ext v
  simp [parabolaHornU3]

/-- `0 ∈ parabolaHornU3`. -/
theorem zero_mem_parabolaHornU3 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ parabolaHornU3 := by
  simp [parabolaHornU3]

/-- The three open neighborhoods `(xᵢ + Uᵢ) ∩ parabolaHornSet` cover `parabolaHornA0`. -/
theorem parabolaHornA0_subset_cover : parabolaHornA0 ⊆ parabolaHornCover := by
  intro p hp
  have hpA : p ∈ parabolaHornSet := parabolaHornA0_subset hp
  rcases hp with ⟨hp0, hp1, hp2⟩
  by_cases h1 : p 0 < 1 / 4
  · refine Or.inl (Or.inl ⟨⟨p - parabolaHornX1, ?_, by simp⟩, hpA⟩)
    change |(p - parabolaHornX1) 0| < 1 / 4
    simp only [PiLp.sub_apply, parabolaHornX1, Matrix.cons_val_zero, sub_zero]
    rw [abs_of_nonneg hp0.1]
    exact h1
  · by_cases h2 : 3 / 4 < p 0
    · refine Or.inl (Or.inr ⟨⟨p - parabolaHornX2, ?_, by simp⟩, hpA⟩)
      change |(p - parabolaHornX2) 0| < 1 / 4
      simp only [PiLp.sub_apply, parabolaHornX2, Matrix.cons_val_zero]
      rw [abs_of_nonpos (by linarith [hp0.2])]
      linarith
    · refine Or.inr ⟨⟨p - parabolaHornX3, ?_, by simp⟩, hpA⟩
      have h0l : 1 / 4 ≤ p 0 := le_of_not_gt h1
      have h0r : p 0 ≤ 3 / 4 := le_of_not_gt h2
      refine ⟨?_, ?_, ?_⟩
      · simp only [PiLp.sub_apply, parabolaHornX3, Matrix.cons_val_zero]
        rw [abs_lt]
        constructor <;> linarith
      · simp only [PiLp.sub_apply, parabolaHornX3, Matrix.cons_val_one, Matrix.cons_val_zero,
          hp1, sub_zero, abs_zero]
        norm_num
      · simp only [PiLp.sub_apply, parabolaHornX3, Matrix.cons_val_two, hp2]
        norm_num

/-- `(parabolaHornX1 +ᵥ closure parabolaHornU1) ∩ parabolaHornSet` is compact. -/
theorem isCompact_closure_parabolaHornU1_inter :
    IsCompact ((parabolaHornX1 +ᵥ closure parabolaHornU1) ∩ parabolaHornSet) :=
  isCompact_parabolaHornSet.inter_left
    ((Homeomorph.vadd parabolaHornX1).isClosed_image.mpr isClosed_closure)

/-- `(parabolaHornX2 +ᵥ closure parabolaHornU1) ∩ parabolaHornSet` is compact. -/
theorem isCompact_closure_parabolaHornU2_inter :
    IsCompact ((parabolaHornX2 +ᵥ closure parabolaHornU1) ∩ parabolaHornSet) :=
  isCompact_parabolaHornSet.inter_left
    ((Homeomorph.vadd parabolaHornX2).isClosed_image.mpr isClosed_closure)

/-- `(parabolaHornX3 +ᵥ closure parabolaHornU3) ∩ parabolaHornSet` is compact. -/
theorem isCompact_closure_parabolaHornU3_inter :
    IsCompact ((parabolaHornX3 +ᵥ closure parabolaHornU3) ∩ parabolaHornSet) :=
  isCompact_parabolaHornSet.inter_left
    ((Homeomorph.vadd parabolaHornX3).isClosed_image.mpr isClosed_closure)

/-- The convex hull of `parabolaHornCover` is contained in `parabolaHornSet`. -/
theorem convexHull_parabolaHornCover_subset :
    convexHull ℝ parabolaHornCover ⊆ parabolaHornSet := by
  refine convexHull_min ?_ convex_parabolaHornSet
  rintro p ((⟨_, hp⟩ | ⟨_, hp⟩) | ⟨_, hp⟩) <;> exact hp

private lemma parabolaHorn_wing_quadratic_bound {p : EuclideanSpace ℝ (Fin 3)}
    (hpA : p ∈ parabolaHornSet) (habs : 1 / 2 ≤ |2 * p 0 - 1|) :
    (4 / 3 : ℝ) * p 1 ^ 2 ≤ p 2 := by
  have hp2_nonneg : 0 ≤ p 2 := hpA.2.2.1.1
  have hp2_le : p 2 ≤ 1 := hpA.2.2.1.2
  have hquad := hpA.2.2.2
  have hwidth : p 2 / 4 + (1 - |2 * p 0 - 1|) ≤ 3 / 4 := by linarith
  have hmul : (p 2 / 4 + (1 - |2 * p 0 - 1|)) * p 2 ≤ (3 / 4) * p 2 :=
    mul_le_mul_of_nonneg_right hwidth hp2_nonneg
  linarith

private lemma parabolaHornCover_quadratic_bound :
    parabolaHornCover ⊆ {p : EuclideanSpace ℝ (Fin 3) | (4 / 3 : ℝ) * p 1 ^ 2 ≤ p 2} := by
  rintro p ((⟨hp1, hpA⟩ | ⟨hp2, hpA⟩) | ⟨hp3, hpA⟩)
  · obtain ⟨v, hv, rfl⟩ := hp1
    have h0 : |v 0| < 1 / 4 := hv
    have hv0_eq : (parabolaHornX1 +ᵥ v) 0 = v 0 := by simp [parabolaHornX1]
    have hp0_lt : (parabolaHornX1 +ᵥ v) 0 < 1 / 4 := hv0_eq ▸ (abs_lt.mp h0).2
    refine parabolaHorn_wing_quadratic_bound hpA ?_
    rw [abs_of_nonpos (by linarith)]
    linarith
  · obtain ⟨v, hv, rfl⟩ := hp2
    have h0 : |v 0| < 1 / 4 := hv
    have hv0_eq : (parabolaHornX2 +ᵥ v) 0 = 1 + v 0 := by simp [parabolaHornX2]
    have hp0_gt : 3 / 4 < (parabolaHornX2 +ᵥ v) 0 := by
      rw [hv0_eq]
      linarith [(abs_lt.mp h0).1]
    refine parabolaHorn_wing_quadratic_bound hpA ?_
    rw [abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨v, hv, rfl⟩ := hp3
    have h1_eq : (parabolaHornX3 +ᵥ v) 1 = v 1 := by simp [parabolaHornX3]
    have h2_eq : (parabolaHornX3 +ᵥ v) 2 = 1 + v 2 := by simp [parabolaHornX3]
    change (4 / 3 : ℝ) * (parabolaHornX3 +ᵥ v) 1 ^ 2 ≤ (parabolaHornX3 +ᵥ v) 2
    rw [h1_eq, h2_eq]
    have hv1_sq : v 1 ^ 2 < 1 / 4 := by nlinarith [abs_lt.mp hv.2.1]
    have hv2_gt : 1 / 2 < 1 + v 2 := by linarith [(abs_lt.mp hv.2.2).1]
    linarith

private lemma sq_convex_comb_le {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc
      a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
          = a * (1 - a) * x ^ 2 + b * (1 - b) * y ^ 2 - 2 * a * b * (x * y) := by ring
      _ = a * b * x ^ 2 + b * a * y ^ 2 - 2 * a * b * (x * y) := by
            rw [show (1 - a : ℝ) = b by linarith, show (1 - b : ℝ) = a by linarith]
      _ = a * b * (x - y) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

private lemma convexHull_parabolaHornCover_quadratic_bound :
    ∀ p ∈ convexHull ℝ parabolaHornCover, (4 / 3 : ℝ) * p 1 ^ 2 ≤ p 2 := by
  have hS_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | (4 / 3 : ℝ) * p 1 ^ 2 ≤ p 2} := by
    rintro p hp q hq a b ha hb hab
    change (4 / 3 : ℝ) * (a * p 1 + b * q 1) ^ 2 ≤ a * p 2 + b * q 2
    have hjensen := sq_convex_comb_le (x := p 1) (y := q 1) ha hb hab
    change (4 / 3 : ℝ) * p 1 ^ 2 ≤ p 2 at hp
    change (4 / 3 : ℝ) * q 1 ^ 2 ≤ q 2 at hq
    calc
      (4 / 3 : ℝ) * (a * p 1 + b * q 1) ^ 2
          ≤ (4 / 3 : ℝ) * (a * p 1 ^ 2 + b * q 1 ^ 2) :=
            mul_le_mul_of_nonneg_left hjensen (by norm_num)
      _ = a * ((4 / 3 : ℝ) * p 1 ^ 2) + b * ((4 / 3 : ℝ) * q 1 ^ 2) := by ring
      _ ≤ a * p 2 + b * q 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
  exact convexHull_min parabolaHornCover_quadratic_bound hS_conv

private lemma parabolaHorn_gamma_mem {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    (!₂[1 / 2, t, t ^ 2] : EuclideanSpace ℝ (Fin 3)) ∈ parabolaHornSet := by
  let γ : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, t, t ^ 2]
  have hγ0 : γ 0 = 1 / 2 := rfl
  have hγ1 : γ 1 = t := rfl
  have hγ2 : γ 2 = t ^ 2 := rfl
  refine ⟨⟨by rw [hγ0]; norm_num, by rw [hγ0]; norm_num⟩, by rw [hγ1, abs_of_pos ht0]; linarith,
    ⟨sq_nonneg t, by rw [hγ2]; nlinarith⟩, by rw [hγ0, hγ1, hγ2]; norm_num; nlinarith [sq_nonneg t]⟩

private lemma parabolaHorn_gamma_ball {t ε : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (ht2 : t ≤ ε / 2) (hε : 0 < ε) :
    (!₂[1 / 2, t, t ^ 2] : EuclideanSpace ℝ (Fin 3)) ∈
      Metric.ball (!₂[1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ε := by
  let γ : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, t, t ^ 2]
  let m : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, 0, 0]
  have hγ0 : γ 0 = 1 / 2 := rfl
  have hγ1 : γ 1 = t := rfl
  have hγ2 : γ 2 = t ^ 2 := rfl
  have hm0 : m 0 = 1 / 2 := rfl
  have hm1 : m 1 = 0 := rfl
  have hm2 : m 2 = 0 := rfl
  rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  have ht_sq_le_one : t ^ 2 ≤ 1 := by nlinarith
  have ht_four : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  have ht_sq_eps : t ^ 2 ≤ ε ^ 2 / 4 := by nlinarith
  have hε_sq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hsum : ∑ i : Fin 3, ‖(γ - m) i‖ ^ 2 < ε ^ 2 := by
    rw [Fin.sum_univ_three]
    change ‖γ 0 - m 0‖ ^ 2 + ‖γ 1 - m 1‖ ^ 2 + ‖γ 2 - m 2‖ ^ 2 < ε ^ 2
    rw [hγ0, hγ1, hγ2, hm0, hm1, hm2, sub_self, norm_zero, sub_zero, sub_zero,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linarith
  have hsqrt : √(∑ i : Fin 3, ‖(γ - m) i‖ ^ 2) < √(ε ^ 2) :=
    Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum
  rwa [Real.sqrt_sq hε.le] at hsqrt

private lemma parabolaHorn_endpoint_mem_set {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (!₂[x, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ parabolaHornSet := by
  let q : EuclideanSpace ℝ (Fin 3) := !₂[x, 0, 0]
  have hq0 : q 0 = x := by simp [q]
  have hq1 : q 1 = 0 := by simp [q]
  have hq2 : q 2 = 0 := by simp [q]
  refine ⟨⟨hq0 ▸ hx0, hq0 ▸ hx1⟩, by rw [hq1]; norm_num,
    ⟨hq2 ▸ le_rfl, by rw [hq2]; norm_num⟩, by rw [hq0, hq1, hq2]; norm_num⟩

private noncomputable def parabolaHornMid : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, 0, 0]

private lemma parabolaHorn_mid_mem_convexHull :
    parabolaHornMid ∈ convexHull ℝ parabolaHornCover := by
  let q₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
  let q₂ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  have hq₁_cov : q₁ ∈ parabolaHornCover := by
    refine Or.inl (Or.inl ⟨⟨q₁ - parabolaHornX1, ?_, by simp⟩,
      parabolaHorn_endpoint_mem_set le_rfl zero_le_one⟩)
    change |q₁ 0 - parabolaHornX1 0| < 1 / 4
    have h0 : q₁ 0 = 0 := by simp [q₁]
    have hx : parabolaHornX1 0 = 0 := by simp [parabolaHornX1]
    rw [h0, hx]; norm_num
  have hq₂_cov : q₂ ∈ parabolaHornCover := by
    refine Or.inl (Or.inr ⟨⟨q₂ - parabolaHornX2, ?_, by simp⟩,
      parabolaHorn_endpoint_mem_set zero_le_one le_rfl⟩)
    change |q₂ 0 - parabolaHornX2 0| < 1 / 4
    have h0 : q₂ 0 = 1 := by simp [q₂]
    have hx : parabolaHornX2 0 = 1 := by simp [parabolaHornX2]
    rw [h0, hx]; norm_num
  have hm_eq : parabolaHornMid = (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂ := by
    ext i
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    fin_cases i <;> simp [parabolaHornMid, q₁, q₂]
  rw [hm_eq]
  exact (convex_convexHull ℝ parabolaHornCover)
    (subset_convexHull ℝ _ hq₁_cov) (subset_convexHull ℝ _ hq₂_cov)
    (by norm_num) (by norm_num) (by norm_num)

private lemma parabolaHorn_exists_outside_convexHull {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ parabolaHornSet ∩ Metric.ball parabolaHornMid ε,
      p ∉ convexHull ℝ parabolaHornCover := by
  let t : ℝ := min (1 / 2) (ε / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hε)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_eps : t ≤ ε / 2 := min_le_right _ _
  refine ⟨!₂[1 / 2, t, t ^ 2],
    ⟨parabolaHorn_gamma_mem ht_pos ht_le_half,
      parabolaHorn_gamma_ball ht_pos ht_le_half ht_le_eps hε⟩,
    fun hmem ↦ ?_⟩
  have hbound := convexHull_parabolaHornCover_quadratic_bound _ hmem
  have h1 : (!₂[1 / 2, t, t ^ 2] : EuclideanSpace ℝ (Fin 3)) 1 = t := rfl
  have h2 : (!₂[1 / 2, t, t ^ 2] : EuclideanSpace ℝ (Fin 3)) 2 = t ^ 2 := rfl
  rw [h1, h2] at hbound
  have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  linarith

/-- The convex hull of `parabolaHornCover` is not open in `parabolaHornSet`. -/
theorem not_isOpen_convexHull_cover_parabolaHornSet :
    ¬ IsOpen ((↑) ⁻¹' convexHull ℝ parabolaHornCover : Set parabolaHornSet) := by
  intro hopen
  obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp hopen
  have hm_set : parabolaHornMid ∈ parabolaHornSet :=
    convexHull_parabolaHornCover_subset parabolaHorn_mid_mem_convexHull
  have hm_pre : (⟨parabolaHornMid, hm_set⟩ : parabolaHornSet) ∈
      ((↑) ⁻¹' convexHull ℝ parabolaHornCover : Set parabolaHornSet) :=
    parabolaHorn_mid_mem_convexHull
  rw [← hU_pre] at hm_pre
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open parabolaHornMid hm_pre
  obtain ⟨p, ⟨hp_set, hp_ball⟩, hp_not⟩ := parabolaHorn_exists_outside_convexHull hε
  have hp_in_U : (⟨p, hp_set⟩ : parabolaHornSet) ∈ ((↑) ⁻¹' U : Set parabolaHornSet) :=
    hball hp_ball
  rw [hU_pre] at hp_in_U
  exact hp_not hp_in_U

end ParabolaHornCounterexample

end Papers.arxiv_1902_08591

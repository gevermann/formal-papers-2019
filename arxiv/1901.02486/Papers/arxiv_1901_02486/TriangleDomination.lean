/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, Rémy Sanchis,
   "Agglomeration in a preferential attachment random graph with edge-steps",
   arXiv:1901.02486 (v1), https://arxiv.org/abs/1901.02486. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1901_02486.TrianglePeeling

/-!
# Conditional-Expectation Peeling and Arrival-Time Moment Bounds for Triangles

This module proves the one-step conditional-expectation peeling inequality (`peel_stepFactor`),
the unified three-step distinct-index peeling bound (`three_step_peel_distinct`), and the single-
and double-arrival inverse `(p / 2)`-moment bounds (`sum_inv_pow_numVertices_add_le`,
`sum_inv_pow_two_numVertices_le`) for Section 4 (`\label{prop:exptriangle}`,
`clus_arxiv.tex:461–600, 698–772`) of Alves–Ribeiro–Sanchis (`arXiv:1901.02486v1`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph Function BigOperators

namespace Papers.arxiv_1901_02486

/-! ### Simple-Adaptedness of Step Factors and Future-Independent Integration -/

/-- A random variable `X : PAOmega → α` is `SimpleAdapted ℱ` if it takes values in a `Finset α`
and each fiber `{ω | X ω = y}` is measurable with respect to `ℱ`. -/
def SimpleAdapted {α : Type*} (ℱ : MeasurableSpace PAOmega) (X : PAOmega → α) : Prop :=
  ∃ S : Finset α, (∀ ω, X ω ∈ S) ∧ ∀ y, MeasurableSet[ℱ] {ω | X ω = y}

theorem simpleAdapted_def {α : Type*} (ℱ : MeasurableSpace PAOmega) (X : PAOmega → α) :
    SimpleAdapted ℱ X ↔
      ∃ S : Finset α, (∀ ω, X ω ∈ S) ∧ ∀ y, MeasurableSet[ℱ] {ω | X ω = y} :=
  Iff.rfl

/-- Composition with any function `f : α → β` preserves `SimpleAdapted`. -/
lemma SimpleAdapted.comp {α β : Type*} {ℱ : MeasurableSpace PAOmega}
    {X : PAOmega → α} (hX : SimpleAdapted ℱ X) (f : α → β) :
    SimpleAdapted ℱ (fun ω ↦ f (X ω)) := by
  classical
  obtain ⟨S, hS, hmeas⟩ := hX
  refine ⟨S.image f, fun ω ↦ Finset.mem_image_of_mem f (hS ω), fun y ↦ ?_⟩
  have heq : {ω | f (X ω) = y} = ⋃ a ∈ S.filter (fun a ↦ f a = y), {ω | X ω = a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    exact ⟨fun h ↦ ⟨X ω, ⟨⟨hS ω, h⟩, rfl⟩⟩, fun ⟨a, ⟨⟨_, hfa⟩, hxa⟩⟩ ↦ hxa ▸ hfa⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun a _ ↦ hmeas a

/-- Pairing two `SimpleAdapted` variables preserves `SimpleAdapted`. -/
lemma SimpleAdapted.prod {α β : Type*} {ℱ : MeasurableSpace PAOmega}
    {X : PAOmega → α} {Y : PAOmega → β} (hX : SimpleAdapted ℱ X) (hY : SimpleAdapted ℱ Y) :
    SimpleAdapted ℱ (fun ω ↦ (X ω, Y ω)) := by
  classical
  obtain ⟨SX, hSX, hmX⟩ := hX
  obtain ⟨SY, hSY, hmY⟩ := hY
  refine ⟨SX ×ˢ SY, fun ω ↦ Finset.mem_product.mpr ⟨hSX ω, hSY ω⟩, fun ⟨a, b⟩ ↦ ?_⟩
  have heq : {ω | (X ω, Y ω) = (a, b)} = {ω | X ω = a} ∩ {ω | Y ω = b} := by
    ext ω; simp [Prod.mk.injEq]
  rw [heq]
  exact (hmX a).inter (hmY b)

/-- Monotonicity of `SimpleAdapted` along sub-`σ`-algebras. -/
lemma SimpleAdapted.mono {α : Type*} {ℱ₁ ℱ₂ : MeasurableSpace PAOmega} (hle : ℱ₁ ≤ ℱ₂)
    {X : PAOmega → α} (hX : SimpleAdapted ℱ₁ X) :
    SimpleAdapted ℱ₂ X := by
  obtain ⟨S, hS, hmeas⟩ := hX
  exact ⟨S, hS, fun y ↦ hle _ (hmeas y)⟩

/-- Pointwise product of two `SimpleAdapted ℱ` real-valued random variables is `SimpleAdapted ℱ`. -/
lemma SimpleAdapted.mul {ℱ : MeasurableSpace PAOmega} {X Y : PAOmega → ℝ}
    (hX : SimpleAdapted ℱ X) (hY : SimpleAdapted ℱ Y) :
    SimpleAdapted ℱ (fun ω ↦ X ω * Y ω) :=
  (hX.prod hY).comp fun ⟨a, b⟩ ↦ a * b

/-- Any real-valued `SimpleAdapted` function is `StronglyMeasurable` with respect to `ℱ`. -/
lemma SimpleAdapted.stronglyMeasurable {ℱ : MeasurableSpace PAOmega} {X : PAOmega → ℝ}
    (hX : SimpleAdapted ℱ X) :
    StronglyMeasurable[ℱ] X := by
  obtain ⟨S, hS, hmeas⟩ := hX
  have heq : X = fun ω ↦ ∑ y ∈ S, ({ω' | X ω' = y}.indicator (fun _ ↦ y)) ω := by
    ext ω
    rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro y _ hy; simp [Set.indicator_of_notMem, Ne.symm hy]
    · intro hnot; exact absurd (hS ω) hnot
  rw [heq]
  have hsum_sm : StronglyMeasurable[ℱ]
      (∑ y ∈ S, ({ω' | X ω' = y}.indicator (fun _ : PAOmega ↦ y))) :=
    Finset.stronglyMeasurable_sum S fun y _ ↦
      (stronglyMeasurable_const : StronglyMeasurable[ℱ] (fun _ : PAOmega ↦ y)).indicator
        (hmeas y)
  have hfn_eq : (∑ y ∈ S, ({ω' | X ω' = y}.indicator (fun _ : PAOmega ↦ y))) =
      fun ω ↦ ∑ y ∈ S, ({ω' | X ω' = y}.indicator (fun _ ↦ y)) ω := by
    ext ω; exact Finset.sum_apply ω S _
  rwa [← hfn_eq]

/-- Any real-valued `SimpleAdapted` function is `Integrable` under `paMeasure`. -/
lemma SimpleAdapted.integrable_paMeasure {ℱ : MeasurableSpace PAOmega}
    (hle : ℱ ≤ MeasurableSpace.pi)
    {X : PAOmega → ℝ} (hX : SimpleAdapted ℱ X) :
    Integrable X paMeasure := by
  obtain ⟨S, hS, hmeas⟩ := hX
  let ω₀ : PAOmega := fun _ ↦ (0 : ℝ)
  let C : ℝ := S.sup' ⟨X ω₀, hS ω₀⟩ (fun y : ℝ ↦ |y|)
  have hsm : @AEStronglyMeasurable PAOmega ℝ _ MeasurableSpace.pi _ X paMeasure :=
    ((SimpleAdapted.stronglyMeasurable ⟨S, hS, hmeas⟩).mono hle).aestronglyMeasurable
  refine Integrable.of_bound hsm C (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.le_sup' (fun y : ℝ ↦ |y|) (hS ω)

/-- Dependent composition of a `SimpleAdapted ℱ` selector `X` with a family `f : α → PAOmega → β`
of `SimpleAdapted ℱ` functions is `SimpleAdapted ℱ`. -/
lemma SimpleAdapted.of_fin_dep {α β : Type*} {ℱ : MeasurableSpace PAOmega}
    {X : PAOmega → α} (hX : SimpleAdapted ℱ X) {f : α → PAOmega → β}
    (hf : ∀ a, SimpleAdapted ℱ (f a)) :
    SimpleAdapted ℱ (fun ω ↦ f (X ω) ω) := by
  classical
  obtain ⟨SX, hSX, hmX⟩ := hX
  choose Sf hSf hmSf using hf
  refine ⟨SX.biUnion Sf, fun ω ↦ Finset.mem_biUnion.mpr ⟨X ω, hSX ω, hSf (X ω) ω⟩, fun y ↦ ?_⟩
  have heq : {ω : PAOmega | f (X ω) ω = y} =
      ⋃ a ∈ SX, ({ω : PAOmega | X ω = a} ∩ {ω : PAOmega | f a ω = y}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    exact ⟨fun h ↦ ⟨X ω, hSX ω, rfl, h⟩, fun ⟨a, _, ha, hf_eq⟩ ↦ ha ▸ hf_eq⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun a _ ↦ (hmX a).inter (hmSf a y)

/-- Indicator `ω ↦ if P ω then (1 : ℝ) else 0` is `SimpleAdapted ℱ` whenever `{ω | P ω}` is
`MeasurableSet[ℱ]`. -/
lemma simpleAdapted_ite_one_zero {ℱ : MeasurableSpace PAOmega} {P : PAOmega → Prop}
    [DecidablePred P] (hP : MeasurableSet[ℱ] {ω | P ω}) :
    SimpleAdapted ℱ (fun ω ↦ if P ω then (1 : ℝ) else 0) := by
  refine ⟨({0, 1} : Finset ℝ), fun ω ↦ by dsimp only; split_ifs <;> simp, fun y ↦ ?_⟩
  by_cases hy0 : y = 0
  · subst hy0
    have heq : {ω : PAOmega | (if P ω then (1 : ℝ) else 0) = 0} = {ω | P ω}ᶜ := by
      ext ω; simp
    rw [heq]; exact hP.compl
  · by_cases hy1 : y = 1
    · subst hy1
      have heq : {ω : PAOmega | (if P ω then (1 : ℝ) else 0) = 1} = {ω | P ω} := by
        ext ω; simp
      rw [heq]; exact hP
    · have heq : {ω : PAOmega | (if P ω then (1 : ℝ) else 0) = y} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> simp [Ne.symm hy0, Ne.symm hy1]
      rw [heq]; exact @MeasurableSet.empty PAOmega ℱ

/-- `paState p t` is `SimpleAdapted (paFiltration t)` for every `t : ℕ`. -/
lemma paState_simpleAdapted (p : ℝ) (t : ℕ) :
    SimpleAdapted (paFiltration t) (paState p t) := by
  classical
  induction t with
  | zero =>
    refine ⟨{(Graph.bouquet 1 {1}, 1)}, fun ω ↦ by simp [paState_zero], fun y ↦ ?_⟩
    by_cases hy : y = (Graph.bouquet 1 {1}, 1)
    · subst hy
      have : {ω : PAOmega | paState p 0 ω = (Graph.bouquet 1 {1}, 1)} = Set.univ := by
        ext; simp [paState_zero]
      rw [this]; exact @MeasurableSet.univ PAOmega (paFiltration 0)
    · have : {ω : PAOmega | paState p 0 ω = y} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, paState_zero]
        exact Ne.symm hy
      rw [this]; exact @MeasurableSet.empty PAOmega (paFiltration 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · refine ⟨{(Graph.bouquet 1 {1}, 1)}, fun ω ↦ by simp [paState_one], fun y ↦ ?_⟩
      by_cases hy : y = (Graph.bouquet 1 {1}, 1)
      · subst hy
        have : {ω : PAOmega | paState p 1 ω = (Graph.bouquet 1 {1}, 1)} = Set.univ := by
          ext; simp [paState_one]
        rw [this]; exact @MeasurableSet.univ PAOmega (paFiltration 1)
      · have : {ω : PAOmega | paState p 1 ω = y} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, paState_one]
          exact Ne.symm hy
        rw [this]; exact @MeasurableSet.empty PAOmega (paFiltration 1)
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm1.ne'
      have hst : SimpleAdapted (paFiltration (s.succ + 1)) (paState p (s + 1)) :=
        ih.mono (paFiltration.mono (Nat.le_succ (s + 1)))
      have hc0 : Measurable[paFiltration (s.succ + 1)] (fun ω : PAOmega ↦ ω (s + 1, 0)) :=
        measurable_coord_paFiltration (Nat.lt_succ_self (s + 1)) 0
      have hc1 : Measurable[paFiltration (s.succ + 1)] (fun ω : PAOmega ↦ ω (s + 1, 1)) :=
        measurable_coord_paFiltration (Nat.lt_succ_self (s + 1)) 1
      have hc2 : Measurable[paFiltration (s.succ + 1)] (fun ω : PAOmega ↦ ω (s + 1, 2)) :=
        measurable_coord_paFiltration (Nat.lt_succ_self (s + 1)) 2
      have h_eq : paState p (s + 2) = fun ω ↦
          stepGraph p (s + 1) (paState p (s + 1) ω).1 (paState p (s + 1) ω).2
            (ω (s + 1, 0)) (ω (s + 1, 1)) (ω (s + 1, 2)) := by
        funext ω; rw [paState_succ p hm1 ω, paGraph_def, paNumVertices_def]
      rw [h_eq]
      refine SimpleAdapted.of_fin_dep (f := fun st ω ↦
          stepGraph p (s + 1) st.1 st.2 (ω (s + 1, 0)) (ω (s + 1, 1)) (ω (s + 1, 2)))
        hst fun st ↦ ?_
      have hb : SimpleAdapted (paFiltration (s.succ + 1))
          (fun ω : PAOmega ↦ decide (ω (s + 1, 0) ≤ p)) := by
        refine ⟨Finset.univ, fun _ ↦ Finset.mem_univ _, fun b ↦ ?_⟩
        by_cases hb0 : b = true
        · subst hb0
          have : {ω : PAOmega | decide (ω (s + 1, 0) ≤ p) = true} =
              {ω | ω (s + 1, 0) ≤ p} := by ext ω; simp
          rw [this]; exact hc0 measurableSet_Iic
        · have hb1 : b = false := by revert b; decide
          subst hb1
          have : {ω : PAOmega | decide (ω (s + 1, 0) ≤ p) = false} =
              {ω | ω (s + 1, 0) ≤ p}ᶜ := by ext ω; simp
          rw [this]; exact (hc0 measurableSet_Iic).compl
      have hp1 : SimpleAdapted (paFiltration (s.succ + 1))
          (fun ω : PAOmega ↦ pickByDegree st.1 st.2 (s + 1) (ω (s + 1, 1))) := by
        refine ⟨Finset.Icc 1 (max 1 st.2), fun ω ↦ ?_, fun w ↦
          hc1 (measurableSet_pickByDegree_eq st.1 st.2 (s + 1) w)⟩
        by_cases hn : 1 ≤ st.2
        · have hm := pickByDegree_mem (G := st.1) hn (s + 1) (ω (s + 1, 1))
          simp only [Finset.mem_Icc, Set.mem_Icc] at hm ⊢
          omega
        · have hno : ¬ ∃ u ∈ Finset.Icc 1 st.2,
              (cumDeg st.1 (u - 1) : ℝ) / (2 * ((s + 1 : ℕ) : ℝ)) ≤ ω (s + 1, 1) ∧
                ω (s + 1, 1) < (cumDeg st.1 u : ℝ) / (2 * ((s + 1 : ℕ) : ℝ)) := by
            rintro ⟨u, hu, _⟩; simp only [Finset.mem_Icc] at hu; omega
          have h1 : pickByDegree st.1 st.2 (s + 1) (ω (s + 1, 1)) = 1 := by
            rw [pickByDegree_def, dite_eq_right hno]
          simp [h1]
      have hp2 : SimpleAdapted (paFiltration (s.succ + 1))
          (fun ω : PAOmega ↦ pickByDegree st.1 st.2 (s + 1) (ω (s + 1, 2))) := by
        refine ⟨Finset.Icc 1 (max 1 st.2), fun ω ↦ ?_, fun w ↦
          hc2 (measurableSet_pickByDegree_eq st.1 st.2 (s + 1) w)⟩
        by_cases hn : 1 ≤ st.2
        · have hm := pickByDegree_mem (G := st.1) hn (s + 1) (ω (s + 1, 2))
          simp only [Finset.mem_Icc, Set.mem_Icc] at hm ⊢
          omega
        · have hno : ¬ ∃ u ∈ Finset.Icc 1 st.2,
              (cumDeg st.1 (u - 1) : ℝ) / (2 * ((s + 1 : ℕ) : ℝ)) ≤ ω (s + 1, 2) ∧
                ω (s + 1, 2) < (cumDeg st.1 u : ℝ) / (2 * ((s + 1 : ℕ) : ℝ)) := by
            rintro ⟨u, hu, _⟩; simp only [Finset.mem_Icc] at hu; omega
          have h1 : pickByDegree st.1 st.2 (s + 1) (ω (s + 1, 2)) = 1 := by
            rw [pickByDegree_def, dite_eq_right hno]
          simp [h1]
      let g' : Bool × ℕ × ℕ → Graph ℕ ℕ × ℕ := fun z ↦
        if h : V(st.1) = Set.Icc 1 st.2 ∧ E(st.1) = Set.Icc 1 (s + 1) ∧ 1 ≤ st.2 then
          let u := min (max 1 z.2.1) st.2
          let w := min (max 1 z.2.2) st.2
          have hu : u ∈ Set.Icc 1 st.2 := ⟨le_min (le_max_left 1 z.2.1) h.2.2, min_le_right _ _⟩
          have hw : w ∈ Set.Icc 1 st.2 := ⟨le_min (le_max_left 1 z.2.2) h.2.2, min_le_right _ _⟩
          have he : (s + 1) + 1 ∉ E(st.1) := by rw [h.2.1]; simp
          if z.1 then
            (addSingleEdge st.1 (Set.Icc 1 (st.2 + 1)) ((s + 1) + 1) (st.2 + 1) u
              (h.1 ▸ Set.Icc_subset_Icc_right (Nat.le_succ st.2))
              (Set.right_mem_Icc.mpr (by omega))
              (Set.Icc_subset_Icc_right (Nat.le_succ st.2) hu) he, st.2 + 1)
          else
            (addSingleEdge st.1 (Set.Icc 1 st.2) ((s + 1) + 1) u w
              (h.1 ▸ Subset.rfl) hu hw he, st.2)
        else (st.1, st.2)
      have hcomp := (hb.prod (hp1.prod hp2)).comp g'
      convert hcomp using 1
      funext ω
      rw [stepGraph_def]
      dsimp [g']
      split_ifs with h hc hc'
      · have hu_m := pickByDegree_mem (G := st.1) h.2.2 (s + 1) (ω (s + 1, 1))
        simp only [Set.mem_Icc] at hu_m
        have hu_eq : min (max 1 (pickByDegree st.1 st.2 (s + 1) (ω (s + 1, 1)))) st.2 =
            pickByDegree st.1 st.2 (s + 1) (ω (s + 1, 1)) := by omega
        simp only [hu_eq]
      · simp at hc'
        linarith
      · simp at *
        linarith
      · have hu_m := pickByDegree_mem (G := st.1) h.2.2 (s + 1) (ω (s + 1, 1))
        have hw_m := pickByDegree_mem (G := st.1) h.2.2 (s + 1) (ω (s + 1, 2))
        simp only [Set.mem_Icc] at hu_m hw_m
        have hu_eq : min (max 1 (pickByDegree st.1 st.2 (s + 1) (ω (s + 1, 1)))) st.2 =
            pickByDegree st.1 st.2 (s + 1) (ω (s + 1, 1)) := by omega
        have hw_eq : min (max 1 (pickByDegree st.1 st.2 (s + 1) (ω (s + 1, 2)))) st.2 =
            pickByDegree st.1 st.2 (s + 1) (ω (s + 1, 2)) := by omega
        simp only [hu_eq, hw_eq]
      · rfl

/-- Every `stepFactor p t isVert s u v` is `SimpleAdapted (paFiltration (s + 1))`. -/
lemma stepFactor_simpleAdapted (p : ℝ) (t : ℕ) (isVert : Bool) (s u v : ℕ) :
    SimpleAdapted (paFiltration (s + 1)) (stepFactor p t isVert s u v) := by
  have hst : SimpleAdapted (paFiltration (s + 1)) (paState p s) :=
    (paState_simpleAdapted p s).mono (paFiltration.mono (Nat.le_succ s))
  have hc0 : Measurable[paFiltration (s + 1)] (fun ω : PAOmega ↦ ω (s, 0)) :=
    measurable_coord_paFiltration (Nat.lt_succ_self s) 0
  have hc1 : Measurable[paFiltration (s + 1)] (fun ω : PAOmega ↦ ω (s, 1)) :=
    measurable_coord_paFiltration (Nat.lt_succ_self s) 1
  have hc2 : Measurable[paFiltration (s + 1)] (fun ω : PAOmega ↦ ω (s, 2)) :=
    measurable_coord_paFiltration (Nat.lt_succ_self s) 2
  have hc3 : Measurable[paFiltration (s + 1)] (fun ω : PAOmega ↦ ω (s, 3)) :=
    measurable_coord_paFiltration (Nat.lt_succ_self s) 3
  have hsf_eq : stepFactor p t isVert s u v = fun ω : PAOmega ↦
      (fun st : Graph ℕ ℕ × ℕ ↦
        if isVert then
          (if st.2 + 1 = v then (1 : ℝ) else 0) *
            ((if ω (s, 0) ≤ p ∧ st.2 + 1 = v ∧ pickByDegree st.1 st.2 s (ω (s, 1)) = u
                then (1 : ℝ) else 0) +
              (1 - (if ω (s, 0) ≤ p ∧ st.2 + 1 = v ∧ pickByDegree st.1 st.2 s (ω (s, 1)) = u
                then (1 : ℝ) else 0)) *
                (if auxUnif s ω ≤ (probVertBar p t u s -
                    p * (st.1.degree u : ℝ) / (2 * (s : ℝ))) /
                    (1 - p * (st.1.degree u : ℝ) / (2 * (s : ℝ))) then 1 else 0))
        else
          (if ¬ ω (s, 0) ≤ p ∧
              ((pickByDegree st.1 st.2 s (ω (s, 1)) = u ∧
                pickByDegree st.1 st.2 s (ω (s, 2)) = v) ∨
               (pickByDegree st.1 st.2 s (ω (s, 1)) = v ∧
                pickByDegree st.1 st.2 s (ω (s, 2)) = u)) then (1 : ℝ) else 0) +
            (1 - (if ¬ ω (s, 0) ≤ p ∧
                ((pickByDegree st.1 st.2 s (ω (s, 1)) = u ∧
                  pickByDegree st.1 st.2 s (ω (s, 2)) = v) ∨
                 (pickByDegree st.1 st.2 s (ω (s, 1)) = v ∧
                  pickByDegree st.1 st.2 s (ω (s, 2)) = u)) then (1 : ℝ) else 0)) *
              (if auxUnif s ω ≤ (probEdgeBar p t u v s -
                  (1 - p) * (st.1.degree u : ℝ) * (st.1.degree v : ℝ) / (2 * (s : ℝ) ^ 2)) /
                  (1 - (1 - p) * (st.1.degree u : ℝ) * (st.1.degree v : ℝ) / (2 * (s : ℝ) ^ 2))
                then 1 else 0)) (paState p s ω) := by
    ext ω
    simp only [stepFactor_def, domVertexStep_def, domEdgeStep_def, indArr_def,
      vertexStepPair_def, edgeStepPair_def, condVertVal_def, condEdgeVal_def,
      paGraph_def, paNumVertices_def]
  rw [hsf_eq]
  refine SimpleAdapted.of_fin_dep (f := fun st ω ↦
      if isVert then
        (if st.2 + 1 = v then (1 : ℝ) else 0) *
          ((if ω (s, 0) ≤ p ∧ st.2 + 1 = v ∧ pickByDegree st.1 st.2 s (ω (s, 1)) = u
              then (1 : ℝ) else 0) +
            (1 - (if ω (s, 0) ≤ p ∧ st.2 + 1 = v ∧ pickByDegree st.1 st.2 s (ω (s, 1)) = u
              then (1 : ℝ) else 0)) *
              (if auxUnif s ω ≤ (probVertBar p t u s -
                  p * (st.1.degree u : ℝ) / (2 * (s : ℝ))) /
                  (1 - p * (st.1.degree u : ℝ) / (2 * (s : ℝ))) then 1 else 0))
      else
        (if ¬ ω (s, 0) ≤ p ∧
            ((pickByDegree st.1 st.2 s (ω (s, 1)) = u ∧
              pickByDegree st.1 st.2 s (ω (s, 2)) = v) ∨
             (pickByDegree st.1 st.2 s (ω (s, 1)) = v ∧
              pickByDegree st.1 st.2 s (ω (s, 2)) = u)) then (1 : ℝ) else 0) +
          (1 - (if ¬ ω (s, 0) ≤ p ∧
              ((pickByDegree st.1 st.2 s (ω (s, 1)) = u ∧
                pickByDegree st.1 st.2 s (ω (s, 2)) = v) ∨
               (pickByDegree st.1 st.2 s (ω (s, 1)) = v ∧
                pickByDegree st.1 st.2 s (ω (s, 2)) = u)) then (1 : ℝ) else 0)) *
            (if auxUnif s ω ≤ (probEdgeBar p t u v s -
                (1 - p) * (st.1.degree u : ℝ) * (st.1.degree v : ℝ) / (2 * (s : ℝ) ^ 2)) /
                (1 - (1 - p) * (st.1.degree u : ℝ) * (st.1.degree v : ℝ) / (2 * (s : ℝ) ^ 2))
              then 1 else 0)) hst fun st ↦ ?_
  let cE : ℝ := (1 - p) * (st.1.degree u : ℝ) * (st.1.degree v : ℝ) / (2 * (s : ℝ) ^ 2)
  let cV : ℝ := p * (st.1.degree u : ℝ) / (2 * (s : ℝ))
  let p₀ : ℝ := probEdgeBar p t u v s
  let q₀ : ℝ := probVertBar p t u s
  let gSt : PAOmega → ℝ := fun ω ↦
    if ¬ ω (s, 0) ≤ p ∧
        ((pickByDegree st.1 st.2 s (ω (s, 1)) = u ∧ pickByDegree st.1 st.2 s (ω (s, 2)) = v) ∨
         (pickByDegree st.1 st.2 s (ω (s, 1)) = v ∧ pickByDegree st.1 st.2 s (ω (s, 2)) = u))
    then 1 else 0
  let eSt : PAOmega → ℝ := fun ω ↦
    if ω (s, 0) ≤ p ∧ st.2 + 1 = v ∧ pickByDegree st.1 st.2 s (ω (s, 1)) = u then 1 else 0
  let uESt : PAOmega → ℝ := fun ω ↦ if auxUnif s ω ≤ (p₀ - cE) / (1 - cE) then 1 else 0
  let uVSt : PAOmega → ℝ := fun ω ↦ if auxUnif s ω ≤ (q₀ - cV) / (1 - cV) then 1 else 0
  have hm_c : MeasurableSet[paFiltration (s + 1)] {ω : PAOmega | ω (s, 0) ≤ p} :=
    hc0 measurableSet_Iic
  have hm_p1 : ∀ w : ℕ, MeasurableSet[paFiltration (s + 1)]
      {ω : PAOmega | pickByDegree st.1 st.2 s (ω (s, 1)) = w} := fun w ↦
    hc1 (measurableSet_pickByDegree_eq st.1 st.2 s w)
  have hm_p2 : ∀ w : ℕ, MeasurableSet[paFiltration (s + 1)]
      {ω : PAOmega | pickByDegree st.1 st.2 s (ω (s, 2)) = w} := fun w ↦
    hc2 (measurableSet_pickByDegree_eq st.1 st.2 s w)
  have hm_g : MeasurableSet[paFiltration (s + 1)]
      {ω : PAOmega | ¬ ω (s, 0) ≤ p ∧
        ((pickByDegree st.1 st.2 s (ω (s, 1)) = u ∧ pickByDegree st.1 st.2 s (ω (s, 2)) = v) ∨
         (pickByDegree st.1 st.2 s (ω (s, 1)) = v ∧ pickByDegree st.1 st.2 s (ω (s, 2)) = u))} := by
    convert hm_c.compl.inter (((hm_p1 u).inter (hm_p2 v)).union ((hm_p1 v).inter (hm_p2 u)))
      using 1
    ext ω; simp
  have hg_fin : SimpleAdapted (paFiltration (s + 1)) gSt := simpleAdapted_ite_one_zero hm_g
  have hm_e : MeasurableSet[paFiltration (s + 1)]
      {ω : PAOmega | ω (s, 0) ≤ p ∧ st.2 + 1 = v ∧
        pickByDegree st.1 st.2 s (ω (s, 1)) = u} := by
    by_cases hv : st.2 + 1 = v
    · convert hm_c.inter (hm_p1 u) using 1
      ext ω; simp [hv]
    · have heq : {ω : PAOmega | ω (s, 0) ≤ p ∧ st.2 + 1 = v ∧
          pickByDegree st.1 st.2 s (ω (s, 1)) = u} = ∅ := by ext ω; simp [hv]
      rw [heq]; exact @MeasurableSet.empty PAOmega (paFiltration (s + 1))
  have he_fin : SimpleAdapted (paFiltration (s + 1)) eSt := simpleAdapted_ite_one_zero hm_e
  have hm_uE : MeasurableSet[paFiltration (s + 1)]
      {ω : PAOmega | auxUnif s ω ≤ (p₀ - cE) / (1 - cE)} := by
    convert hc3 (measurableSet_Iic (a := (p₀ - cE) / (1 - cE))) using 1
    ext ω; simp [auxUnif_apply]
  have hm_uV : MeasurableSet[paFiltration (s + 1)]
      {ω : PAOmega | auxUnif s ω ≤ (q₀ - cV) / (1 - cV)} := by
    convert hc3 (measurableSet_Iic (a := (q₀ - cV) / (1 - cV))) using 1
    ext ω; simp [auxUnif_apply]
  have huE_fin : SimpleAdapted (paFiltration (s + 1)) uESt := simpleAdapted_ite_one_zero hm_uE
  have huV_fin : SimpleAdapted (paFiltration (s + 1)) uVSt := simpleAdapted_ite_one_zero hm_uV
  have h_fin_st : SimpleAdapted (paFiltration (s + 1)) (fun ω : PAOmega ↦ if isVert then
      (if st.2 + 1 = v then (1 : ℝ) else 0) * (eSt ω + (1 - eSt ω) * uVSt ω)
      else gSt ω + (1 - gSt ω) * uESt ω) := by
    cases isVert
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hg_fin.prod huE_fin).comp fun ⟨a, b⟩ ↦ a + (1 - a) * b
    · simp only [↓reduceIte]
      exact (he_fin.prod huV_fin).comp fun ⟨a, b⟩ ↦
        (if st.2 + 1 = v then (1 : ℝ) else 0) * (a + (1 - a) * b)
  exact h_fin_st

/-- Integral factorization for four step-`s` indicator events multiplied by a `SimpleAdapted
(futureSigma (s + 1))` function `B` over `A ∈ paFiltration s`. -/
lemma integral_step4_future (s : ℕ) {A : Set PAOmega} (hA : MeasurableSet[paFiltration s] A)
    {E₀ E₁ E₂ E₃ : Set ℝ} (hE₀ : MeasurableSet E₀) (hE₁ : MeasurableSet E₁)
    (hE₂ : MeasurableSet E₂) (hE₃ : MeasurableSet E₃)
    {B : PAOmega → ℝ} (hB : SimpleAdapted (futureSigma (s + 1)) B) :
    ∫ ω in A,
      ({ω' | ω' (s, 0) ∈ E₀}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | ω' (s, 1) ∈ E₁}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | ω' (s, 2) ∈ E₂}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | ω' (s, 3) ∈ E₃}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      B ω ∂paMeasure =
    paMeasure.real A * unitUniform.real E₀ * unitUniform.real E₁ *
      unitUniform.real E₂ * unitUniform.real E₃ * ∫ ω, B ω ∂paMeasure := by
  classical
  have hle_s : paFiltration s ≤ MeasurableSpace.pi := paFiltration.le s
  have hle_fut : futureSigma (s + 1) ≤ MeasurableSpace.pi := futureSigma_le (s + 1)
  obtain ⟨SB, hSB, hmSB⟩ := hB
  let rect : PAOmega → ℝ := fun ω ↦
    ({ω' | ω' (s, 0) ∈ E₀}.indicator (fun _ ↦ (1 : ℝ)) ω) *
    ({ω' | ω' (s, 1) ∈ E₁}.indicator (fun _ ↦ (1 : ℝ)) ω) *
    ({ω' | ω' (s, 2) ∈ E₂}.indicator (fun _ ↦ (1 : ℝ)) ω) *
    ({ω' | ω' (s, 3) ∈ E₃}.indicator (fun _ ↦ (1 : ℝ)) ω)
  let RSet : Set PAOmega :=
    {ω' | ω' (s, 0) ∈ E₀} ∩ {ω' | ω' (s, 1) ∈ E₁} ∩
    {ω' | ω' (s, 2) ∈ E₂} ∩ {ω' | ω' (s, 3) ∈ E₃}
  have hm0 : MeasurableSet {ω' : PAOmega | ω' (s, 0) ∈ E₀} := measurable_pi_apply (s, 0) hE₀
  have hm1 : MeasurableSet {ω' : PAOmega | ω' (s, 1) ∈ E₁} := measurable_pi_apply (s, 1) hE₁
  have hm2 : MeasurableSet {ω' : PAOmega | ω' (s, 2) ∈ E₂} := measurable_pi_apply (s, 2) hE₂
  have hm3 : MeasurableSet {ω' : PAOmega | ω' (s, 3) ∈ E₃} := measurable_pi_apply (s, 3) hE₃
  have hmR : MeasurableSet RSet := ((hm0.inter hm1).inter hm2).inter hm3
  have hrect_eq : rect = RSet.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    dsimp [rect, RSet]
    by_cases h0 : ω (s, 0) ∈ E₀ <;> by_cases h1 : ω (s, 1) ∈ E₁ <;>
      by_cases h2 : ω (s, 2) ∈ E₂ <;> by_cases h3 : ω (s, 3) ∈ E₃ <;> simp [h0, h1, h2, h3]
  have hB_decomp : B = fun ω ↦ ∑ y ∈ SB, ({ω' | B ω' = y}.indicator (fun _ ↦ y)) ω := by
    ext ω
    rw [Finset.sum_eq_single (B ω)]
    · simp
    · intro y _ hy; simp [Set.indicator_of_notMem, Ne.symm hy]
    · intro hnot; exact absurd (hSB ω) hnot
  have hsum_int : ∀ (S : Finset ℝ) (f : ℝ → PAOmega → ℝ),
      (∀ y ∈ S, Integrable (f y) paMeasure) →
      ∫ ω, ∑ y ∈ S, f y ω ∂paMeasure = ∑ y ∈ S, ∫ ω, f y ω ∂paMeasure := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S' hx ih =>
      simp_rw [Finset.sum_insert hx]
      have hrest_int : Integrable (fun ω ↦ ∑ y ∈ S', f y ω) paMeasure := by
        clear hx ih
        induction S' using Finset.induction_on with
        | empty => simp
        | @insert z S'' hz ih' =>
          simp_rw [Finset.sum_insert hz]
          exact (hf z (Finset.mem_insert_of_mem (Finset.mem_insert_self z S''))).add
            (ih' fun w hw ↦ hf w (by simp only [Finset.mem_insert] at hw ⊢; tauto))
      rw [integral_add (hf x (Finset.mem_insert_self x S')) hrest_int,
        ih fun w hw ↦ hf w (Finset.mem_insert_of_mem hw)]
  have hsum_setInt : ∀ (S : Finset ℝ) (f : ℝ → PAOmega → ℝ),
      (∀ y ∈ S, IntegrableOn (f y) A paMeasure) →
      ∫ ω in A, ∑ y ∈ S, f y ω ∂paMeasure = ∑ y ∈ S, ∫ ω in A, f y ω ∂paMeasure := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S' hx ih =>
      simp_rw [Finset.sum_insert hx]
      have hrest_int : IntegrableOn (fun ω ↦ ∑ y ∈ S', f y ω) A paMeasure := by
        clear hx ih
        induction S' using Finset.induction_on with
        | empty => simp
        | @insert z S'' hz ih' =>
          simp_rw [Finset.sum_insert hz]
          exact (hf z (Finset.mem_insert_of_mem (Finset.mem_insert_self z S''))).add
            (ih' fun w hw ↦ hf w (by simp only [Finset.mem_insert] at hw ⊢; tauto))
      rw [integral_add (hf x (Finset.mem_insert_self x S')) hrest_int,
        ih fun w hw ↦ hf w (Finset.mem_insert_of_mem hw)]
  have hint_B : ∫ ω, B ω ∂paMeasure = ∑ y ∈ SB, y * paMeasure.real {ω' | B ω' = y} := by
    conv_lhs => rw [hB_decomp]
    rw [hsum_int SB _ fun y _ ↦ (integrable_const y).indicator (hle_fut _ (hmSB y))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_indicator (hle_fut _ (hmSB y)), setIntegral_const, smul_eq_mul, mul_comm]
  have hprod_decomp : (fun ω ↦ rect ω * B ω) =
      fun ω ↦ ∑ y ∈ SB, y * ((RSet ∩ {ω' | B ω' = y}).indicator (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω
    conv_lhs => rw [hB_decomp, hrect_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hR : ω ∈ RSet <;> by_cases hBy : ω ∈ {ω' | B ω' = y} <;> simp [hR, hBy]
  have hint_lhs : ∫ ω in A, rect ω * B ω ∂paMeasure =
      ∑ y ∈ SB, y * paMeasure.real (A ∩ RSet ∩ {ω' | B ω' = y}) := by
    rw [setIntegral_congr_fun (hle_s _ hA) fun ω _ ↦ congrFun hprod_decomp ω]
    have hint_term : ∀ y ∈ SB, IntegrableOn (fun ω ↦
        y * ((RSet ∩ {ω' | B ω' = y}).indicator (fun _ ↦ (1 : ℝ)) ω)) A paMeasure := by
      intro y _
      exact ((integrable_const (1 : ℝ)).indicator
        (hmR.inter (hle_fut _ (hmSB y)))).const_mul y |>.integrableOn
    rw [hsum_setInt SB _ hint_term]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_const_mul,
      integral_indicator (hmR.inter (hle_fut _ (hmSB y))),
      Measure.restrict_restrict (hmR.inter (hle_fut _ (hmSB y))),
      setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm _ A, ← Set.inter_assoc]
  rw [hint_lhs, hint_B, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hfac := paMeasure_inter_step4_future s hA hE₀ hE₁ hE₂ hE₃ (hmSB y)
  dsimp [RSet]
  simp only [← Set.inter_assoc] at hfac ⊢
  rw [hfac]
  ring

/-! ### One-Step Peeling Inequality (`\label{eq:hexpec}`, `\label{eq:fexpec}`) -/

/-- Helper: partition a set integral over `A ∈ paFiltration s` along fibers of `paState p s`. -/
private lemma setIntegral_partition_paState (p : ℝ) (s : ℕ) {A : Set PAOmega}
    (hA : MeasurableSet[paFiltration s] A) {f : PAOmega → ℝ} (hf : Integrable f paMeasure) :
    ∫ ω in A, f ω ∂paMeasure =
      ∑ st ∈ (paState_simpleAdapted p s).choose,
        ∫ ω in A ∩ {ω' | paState p s ω' = st}, f ω ∂paMeasure := by
  have hle_s : paFiltration s ≤ MeasurableSpace.pi := paFiltration.le s
  have hS := (paState_simpleAdapted p s).choose_spec.1
  have hmS := (paState_simpleAdapted p s).choose_spec.2
  have hdisj : ((paState_simpleAdapted p s).choose : Set (Graph ℕ ℕ × ℕ)).PairwiseDisjoint
      (fun st ↦ A ∩ {ω' | paState p s ω' = st}) := by
    intro st₁ _ st₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩
    exact hne (h1.symm.trans h2)
  have hunion : A = ⋃ st ∈ (paState_simpleAdapted p s).choose, A ∩ {ω' | paState p s ω' = st} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun h ↦ ⟨paState p s ω, hS ω, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  conv_lhs => rw [hunion]
  exact integral_biUnion_finset _ (fun st _ ↦ (hle_s _ hA).inter (hle_s _ (hmS st)))
    hdisj (fun _ _ ↦ hf.integrableOn)

/-- One-step peeling inequality for `stepFactor p t isVert s u v` on a `paFiltration s`-measurable
event `A` where degrees of `u` and `v` satisfy the `GoodUpTo` envelope at time `s`, against a
non-negative `SimpleAdapted (futureSigma (s + 1))` factor `B`. -/
theorem peel_stepFactor {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t)
    {s u v : ℕ} (hs1 : 1 ≤ s) (hu1 : 1 ≤ u) (huv : u < v) (isVert : Bool)
    {A : Set PAOmega} (hA : MeasurableSet[paFiltration s] A)
    (hA_good : ∀ ω ∈ A,
      ((paGraph p s ω).degree u : ℝ) ≤
        constCp p * (s : ℝ) ^ (cp p) * Real.log (t : ℝ) / (u : ℝ) ^ (cp p) ∧
      ((paGraph p s ω).degree v : ℝ) ≤
        constCp p * (s : ℝ) ^ (cp p) * Real.log (t : ℝ) / (v : ℝ) ^ (cp p))
    {B : PAOmega → ℝ} (hB : SimpleAdapted (futureSigma (s + 1)) B) :
    ∫ ω in A, stepFactor p t isVert s u v ω * B ω ∂paMeasure ≤
      stepBar p t isVert s u v * ∫ ω in A, stepInd p isVert s v ω * B ω ∂paMeasure := by
  have hle_s : paFiltration s ≤ MeasurableSpace.pi := paFiltration.le s
  have hle_succ : paFiltration (s + 1) ≤ MeasurableSpace.pi := paFiltration.le (s + 1)
  have hle_fut : futureSigma (s + 1) ≤ MeasurableSpace.pi := futureSigma_le (s + 1)
  have hB_pi : SimpleAdapted MeasurableSpace.pi B := hB.mono hle_fut
  have hsf_pi : SimpleAdapted MeasurableSpace.pi (stepFactor p t isVert s u v) :=
    (stepFactor_simpleAdapted p t isVert s u v).mono hle_succ
  have hint_lhs : Integrable (fun ω ↦ stepFactor p t isVert s u v ω * B ω) paMeasure :=
    (hsf_pi.mul hB_pi).integrable_paMeasure le_rfl
  have hB_int : Integrable B paMeasure := hB.integrable_paMeasure hle_fut
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu1
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (t : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hcp_pos : 0 < cp p := cp_pos (by linarith)
  have htri_pos : 0 < constCp p := constCp_pos hp0.le hp1.le
  have hmS := (paState_simpleAdapted p s).choose_spec.2
  cases isVert
  · have hint_lhs' : Integrable (fun ω ↦ domEdgeStep p t s u v ω * B ω) paMeasure := by
      simpa [stepFactor_def] using hint_lhs
    simp only [stepFactor_def, stepBar_def, stepInd_def, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [setIntegral_partition_paState p s hA hint_lhs',
      setIntegral_partition_paState p s hA hB_int]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun st _ ↦ ?_
    let Ast := A ∩ {ω' | paState p s ω' = st}
    have hAst_meas : MeasurableSet[paFiltration s] Ast := hA.inter (hmS st)
    by_cases hne : Ast.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [Ast, hne]
    obtain ⟨ω₀, hω₀⟩ := hne
    have hst_eq : paState p s ω₀ = st := hω₀.2
    have hinv := paState_invariants p s hs1 ω₀
    rw [paGraph_def, paNumVertices_def, hst_eq] at hinv
    obtain ⟨hV_st, _, hn_st, _⟩ := hinv
    have hsum_st : ∑ w ∈ Finset.Icc 1 st.2, st.1.degree w = 2 * s := by
      have := paGraph_sum_degree p hs1 ω₀
      rw [paGraph_def, paNumVertices_def, hst_eq, cumDeg_def] at this
      exact this
    let c : ℝ := (1 - p) * (st.1.degree u : ℝ) * (st.1.degree v : ℝ) / (2 * (s : ℝ) ^ 2)
    let p₀ : ℝ := probEdgeBar p t u v s
    have hc0 : 0 ≤ c := by dsimp [c]; have : 0 < 1 - p := sub_pos.mpr hp1; positivity
    have hc_lt1 : c < 1 := by
      by_cases huv_mem : u ∈ Finset.Icc 1 st.2 ∧ v ∈ Finset.Icc 1 st.2
      · have hduv_nat : st.1.degree u + st.1.degree v ≤ 2 * s := by
          rw [← hsum_st]
          have hsub : ({u, v} : Finset ℕ) ⊆ Finset.Icc 1 st.2 := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> tauto
          have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w ↦ st.1.degree w)
            hsub fun _ _ _ ↦ Nat.zero_le _
          rwa [Finset.sum_pair (by omega : u ≠ v)] at hsum2
        have hduv : (st.1.degree u : ℝ) + (st.1.degree v : ℝ) ≤ 2 * (s : ℝ) := by
          exact_mod_cast hduv_nat
        have hprod_le : (st.1.degree u : ℝ) * (st.1.degree v : ℝ) ≤ (s : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ((st.1.degree u : ℝ) - (st.1.degree v : ℝ))]
        have hc_half : c ≤ (1 - p) / 2 := by
          dsimp [c]
          rw [div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [show 0 < 1 - p by linarith]
        linarith
      · rw [not_and_or] at huv_mem
        rcases huv_mem with hu_not | hv_not
        · have hd0 : st.1.degree u = 0 := by
            apply st.1.degree_eq_zero_of_notMem; rw [hV_st]; simpa using hu_not
          simp [c, hd0]
        · have hd0 : st.1.degree v = 0 := by
            apply st.1.degree_eq_zero_of_notMem; rw [hV_st]; simpa using hv_not
          simp [c, hd0]
    have hc_le_p₀ : c ≤ p₀ := by
      dsimp [p₀]; rw [probEdgeBar_def]
      refine le_min hc_lt1.le ?_
      have hgood0 := hA_good ω₀ hω₀.1
      rw [paGraph_def, hst_eq] at hgood0
      have hprod_deg : (st.1.degree u : ℝ) * (st.1.degree v : ℝ) ≤
          (constCp p * (s : ℝ) ^ (cp p) * Real.log (t : ℝ) / (u : ℝ) ^ (cp p)) *
          (constCp p * (s : ℝ) ^ (cp p) * Real.log (t : ℝ) / (v : ℝ) ^ (cp p)) :=
        mul_le_mul hgood0.1 hgood0.2 (Nat.cast_nonneg _) (by positivity)
      have hs_pow : (s : ℝ) ^ (cp p) * (s : ℝ) ^ (cp p) / (s : ℝ) ^ 2 = ((s : ℝ) ^ p)⁻¹ := by
        rw [← Real.rpow_add hs_pos, ← Real.rpow_neg hs_pos.le,
          show (s : ℝ) ^ (2 : ℕ) = (s : ℝ) ^ (2 : ℝ) by norm_cast,
          div_eq_mul_inv, ← Real.rpow_neg hs_pos.le, ← Real.rpow_add hs_pos, cp_def]
        congr 1; ring
      have h1p_half : (1 - p) / 2 ≤ 1 := by linarith
      calc c = ((1 - p) / 2) * ((st.1.degree u : ℝ) * (st.1.degree v : ℝ) / (s : ℝ) ^ 2) := by
            dsimp [c]; ring
        _ ≤ 1 * (((constCp p * (s : ℝ) ^ (cp p) * Real.log (t : ℝ) / (u : ℝ) ^ (cp p)) *
              (constCp p * (s : ℝ) ^ (cp p) * Real.log (t : ℝ) / (v : ℝ) ^ (cp p))) /
              (s : ℝ) ^ 2) :=
            mul_le_mul h1p_half (div_le_div_of_nonneg_right hprod_deg (by positivity))
              (by positivity) zero_le_one
        _ = (constCp p ^ 2 * (Real.log (t : ℝ)) ^ 2 /
              ((u : ℝ) ^ (cp p) * (v : ℝ) ^ (cp p))) *
              ((s : ℝ) ^ (cp p) * (s : ℝ) ^ (cp p) / (s : ℝ) ^ 2) := by ring
        _ = constCp p ^ 2 * (Real.log (t : ℝ)) ^ 2 /
              ((u : ℝ) ^ (cp p) * (v : ℝ) ^ (cp p) * (s : ℝ) ^ p) := by
            rw [hs_pow]; ring
    let α : ℝ := (p₀ - c) / (1 - c)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hc_le_p₀) (by linarith)
    have hα1 : α ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [probEdgeBar_le_one p t u v s]
    have hunit_α : unitUniform.real {x : ℝ | x ≤ α} = α := unitUniform_le_p hα0 hα1
    have hunit_c : unitUniform.real {x : ℝ | ¬ x ≤ p} = 1 - p :=
      unitUniform_gt_p hp0.le hp1.le
    have hunit_pick : ∀ w : ℕ,
        unitUniform.real {x : ℝ | pickByDegree st.1 st.2 s x = w} =
          (st.1.degree w : ℝ) / (2 * (s : ℝ)) := by
      intro w
      by_cases hw : w ∈ Finset.Icc 1 st.2
      · exact unitUniform_pickByDegree hs1 hsum_st hw
      · have hdeg0 : st.1.degree w = 0 := by
          apply st.1.degree_eq_zero_of_notMem; rw [hV_st]; simpa using hw
        have hemp : {x : ℝ | pickByDegree st.1 st.2 s x = w} = ∅ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro heq
          have hm := pickByDegree_mem (G := st.1) hn_st s x
          rw [← heq] at hw; exact hw (Finset.mem_Icc.mpr hm)
        rw [hemp, hdeg0]; simp
    let rect4 : Set ℝ → Set ℝ → Set ℝ → Set ℝ → PAOmega → ℝ := fun E₀ E₁ E₂ E₃ ω ↦
      ({ω' | ω' (s, 0) ∈ E₀}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | ω' (s, 1) ∈ E₁}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | ω' (s, 2) ∈ E₂}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | ω' (s, 3) ∈ E₃}.indicator (fun _ ↦ (1 : ℝ)) ω)
    have hrect_int : ∀ E₀ E₁ E₂ E₃, MeasurableSet E₀ → MeasurableSet E₁ →
        MeasurableSet E₂ → MeasurableSet E₃ →
        Integrable (fun ω ↦ rect4 E₀ E₁ E₂ E₃ ω * B ω) paMeasure := by
      intro E₀ E₁ E₂ E₃ hE₀ hE₁ hE₂ hE₃
      let RSet : Set PAOmega :=
        {ω' | ω' (s, 0) ∈ E₀} ∩ {ω' | ω' (s, 1) ∈ E₁} ∩
        {ω' | ω' (s, 2) ∈ E₂} ∩ {ω' | ω' (s, 3) ∈ E₃}
      have hm0 : MeasurableSet {ω' : PAOmega | ω' (s, 0) ∈ E₀} := measurable_pi_apply (s, 0) hE₀
      have hm1 : MeasurableSet {ω' : PAOmega | ω' (s, 1) ∈ E₁} := measurable_pi_apply (s, 1) hE₁
      have hm2 : MeasurableSet {ω' : PAOmega | ω' (s, 2) ∈ E₂} := measurable_pi_apply (s, 2) hE₂
      have hm3 : MeasurableSet {ω' : PAOmega | ω' (s, 3) ∈ E₃} := measurable_pi_apply (s, 3) hE₃
      have hmR : MeasurableSet RSet := ((hm0.inter hm1).inter hm2).inter hm3
      have heq : (fun ω ↦ rect4 E₀ E₁ E₂ E₃ ω * B ω) = RSet.indicator B := by
        ext ω; dsimp [rect4, RSet]
        by_cases h0 : ω (s, 0) ∈ E₀ <;> by_cases h1 : ω (s, 1) ∈ E₁ <;>
          by_cases h2 : ω (s, 2) ∈ E₂ <;> by_cases h3 : ω (s, 3) ∈ E₃ <;> simp [h0, h1, h2, h3]
      rw [heq]; exact hB_int.indicator hmR
    let Ec : Set ℝ := {x | ¬ x ≤ p}
    let Eu : Set ℝ := {x | pickByDegree st.1 st.2 s x = u}
    let Ev : Set ℝ := {x | pickByDegree st.1 st.2 s x = v}
    let Eα : Set ℝ := {x | x ≤ α}
    have hEc : MeasurableSet Ec := measurableSet_Iic.compl
    have hEu : MeasurableSet Eu := measurableSet_pickByDegree_eq st.1 st.2 s u
    have hEv : MeasurableSet Ev := measurableSet_pickByDegree_eq st.1 st.2 s v
    have hEα : MeasurableSet Eα := measurableSet_Iic
    have hdecomp : Set.EqOn (fun ω ↦ domEdgeStep p t s u v ω * B ω)
        (fun ω ↦ rect4 Ec Eu Ev Set.univ ω * B ω +
          rect4 Ec Ev Eu Set.univ ω * B ω +
          rect4 Set.univ Set.univ Set.univ Eα ω * B ω -
          rect4 Ec Eu Ev Eα ω * B ω -
          rect4 Ec Ev Eu Eα ω * B ω) Ast := by
      intro ω hω
      dsimp only
      have hst_ω : paState p s ω = st := hω.2
      have huv_ne : u ≠ v := by omega
      rw [domEdgeStep_def, edgeStepPair_def, condEdgeVal_def]
      dsimp [rect4, Ec, Eu, Ev, Eα, p₀, c, α]
      rw [paGraph_def, paNumVertices_def, hst_ω]
      by_cases hc_ω : ω (s, 0) ≤ p <;>
        by_cases h1u : pickByDegree st.1 st.2 s (ω (s, 1)) = u <;>
        by_cases h1v : pickByDegree st.1 st.2 s (ω (s, 1)) = v <;>
        by_cases h2u : pickByDegree st.1 st.2 s (ω (s, 2)) = u <;>
        by_cases h2v : pickByDegree st.1 st.2 s (ω (s, 2)) = v <;>
        by_cases hu3 : auxUnif s ω ≤ (probEdgeBar p t u v s -
          (1 - p) * (st.1.degree u : ℝ) * (st.1.degree v : ℝ) / (2 * (s : ℝ) ^ 2)) /
          (1 - (1 - p) * (st.1.degree u : ℝ) * (st.1.degree v : ℝ) / (2 * (s : ℝ) ^ 2)) <;>
        simp_all only [huv_ne.symm, auxUnif_apply, Set.mem_ofPred_eq, Set.mem_univ,
          Set.indicator_of_mem, Set.indicator_of_notMem, ↓reduceIte, not_false_eq_true,
          not_true_eq_false, true_and, false_and, false_or, or_false, mul_one, mul_zero,
          zero_mul, add_zero, zero_add, sub_zero, sub_self] <;>
        ring
    rw [setIntegral_congr_fun (hle_s _ hAst_meas) hdecomp]
    have hi1 := hrect_int Ec Eu Ev Set.univ hEc hEu hEv MeasurableSet.univ
    have hi2 := hrect_int Ec Ev Eu Set.univ hEc hEv hEu MeasurableSet.univ
    have hi3 := hrect_int Set.univ Set.univ Set.univ Eα
      MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ hEα
    have hi4 := hrect_int Ec Eu Ev Eα hEc hEu hEv hEα
    have hi5 := hrect_int Ec Ev Eu Eα hEc hEv hEu hEα
    have hi12 : Integrable (fun ω ↦ rect4 Ec Eu Ev Set.univ ω * B ω +
        rect4 Ec Ev Eu Set.univ ω * B ω) paMeasure := hi1.add hi2
    have hi123 : Integrable (fun ω ↦ rect4 Ec Eu Ev Set.univ ω * B ω +
        rect4 Ec Ev Eu Set.univ ω * B ω +
        rect4 Set.univ Set.univ Set.univ Eα ω * B ω) paMeasure := hi12.add hi3
    have hi1234 : Integrable (fun ω ↦ rect4 Ec Eu Ev Set.univ ω * B ω +
        rect4 Ec Ev Eu Set.univ ω * B ω +
        rect4 Set.univ Set.univ Set.univ Eα ω * B ω -
        rect4 Ec Eu Ev Eα ω * B ω) paMeasure := hi123.sub hi4
    rw [integral_sub hi1234.integrableOn hi5.integrableOn,
      integral_sub hi123.integrableOn hi4.integrableOn,
      integral_add hi12.integrableOn hi3.integrableOn,
      integral_add hi1.integrableOn hi2.integrableOn,
      integral_step4_future s hAst_meas hEc hEu hEv MeasurableSet.univ hB,
      integral_step4_future s hAst_meas hEc hEv hEu MeasurableSet.univ hB,
      integral_step4_future s hAst_meas MeasurableSet.univ MeasurableSet.univ
        MeasurableSet.univ hEα hB,
      integral_step4_future s hAst_meas hEc hEu hEv hEα hB,
      integral_step4_future s hAst_meas hEc hEv hEu hEα hB]
    dsimp [Ec, Eu, Ev, Eα]
    simp only [probReal_univ, mul_one, hunit_c, hunit_pick u, hunit_pick v, hunit_α]
    have hB_Ast : ∫ ω in Ast, B ω ∂paMeasure = paMeasure.real Ast * ∫ ω, B ω ∂paMeasure := by
      have h1 := integral_step4_future s hAst_meas MeasurableSet.univ MeasurableSet.univ
        MeasurableSet.univ MeasurableSet.univ hB
      simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ, one_mul, probReal_univ,
        mul_one] at h1
      exact h1
    rw [hB_Ast]
    have h_alg : paMeasure.real Ast * (1 - p) * ((st.1.degree u : ℝ) / (2 * (s : ℝ))) *
        ((st.1.degree v : ℝ) / (2 * (s : ℝ))) * ∫ ω, B ω ∂paMeasure +
        paMeasure.real Ast * (1 - p) * ((st.1.degree v : ℝ) / (2 * (s : ℝ))) *
          ((st.1.degree u : ℝ) / (2 * (s : ℝ))) * ∫ ω, B ω ∂paMeasure +
        paMeasure.real Ast * α * ∫ ω, B ω ∂paMeasure -
        paMeasure.real Ast * (1 - p) * ((st.1.degree u : ℝ) / (2 * (s : ℝ))) *
          ((st.1.degree v : ℝ) / (2 * (s : ℝ))) * α * ∫ ω, B ω ∂paMeasure -
        paMeasure.real Ast * (1 - p) * ((st.1.degree v : ℝ) / (2 * (s : ℝ))) *
          ((st.1.degree u : ℝ) / (2 * (s : ℝ))) * α * ∫ ω, B ω ∂paMeasure =
        paMeasure.real Ast * (c + (1 - c) * α) * ∫ ω, B ω ∂paMeasure := by
      dsimp [c]; field_simp [hs_pos.ne']; ring
    have hc_α : c + (1 - c) * α = p₀ := by
      dsimp [α]; field_simp [show 1 - c ≠ 0 by linarith]; ring
    rw [h_alg, hc_α]
    exact le_of_eq (by ring)
  · have hint_lhs' : Integrable (fun ω ↦ domVertexStep p t s u v ω * B ω) paMeasure := by
      simpa [stepFactor_def] using hint_lhs
    simp only [stepFactor_def, stepBar_def, stepInd_def, ↓reduceIte]
    let A' : Set PAOmega := A ∩ {ω | paNumVertices p s ω + 1 = v}
    have h_arr_meas : MeasurableSet[paFiltration s] {ω | paNumVertices p s ω + 1 = v} := by
      have hfin : SimpleAdapted (paFiltration s) (fun ω : PAOmega ↦ (paNumVertices p s ω : ℝ)) := by
        have heq : (fun ω : PAOmega ↦ (paNumVertices p s ω : ℝ)) =
            fun ω ↦ ((paState p s ω).2 : ℝ) := by ext ω; rw [paNumVertices_def]
        rw [heq]; exact (paState_simpleAdapted p s).comp fun st ↦ (st.2 : ℝ)
      have heq : {ω : PAOmega | paNumVertices p s ω + 1 = v} =
          (fun ω ↦ (paNumVertices p s ω : ℝ)) ⁻¹' {((v : ℝ) - 1)} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro h
          have : (paNumVertices p s ω : ℝ) + 1 = (v : ℝ) := by exact_mod_cast h
          linarith
        · intro h
          have : (paNumVertices p s ω : ℝ) + 1 = (v : ℝ) := by linarith
          exact_mod_cast this
      rw [heq]; exact hfin.stronglyMeasurable.measurable (measurableSet_singleton _)
    have hA'_meas : MeasurableSet[paFiltration s] A' := hA.inter h_arr_meas
    have hlhs_A' : ∫ ω in A, domVertexStep p t s u v ω * B ω ∂paMeasure =
        ∫ ω in A', domVertexStep p t s u v ω * B ω ∂paMeasure := by
      rw [← integral_indicator (hle_s _ hA), ← integral_indicator (hle_s _ hA'_meas)]
      congr 1; ext ω
      by_cases hωA : ω ∈ A <;> by_cases hωv : paNumVertices p s ω + 1 = v <;>
        simp [A', domVertexStep_def, indArr_def, hωA, hωv]
    have hrhs_A' : ∫ ω in A, indArr p s v ω * B ω ∂paMeasure =
        ∫ ω in A', B ω ∂paMeasure := by
      rw [← integral_indicator (hle_s _ hA), ← integral_indicator (hle_s _ hA'_meas)]
      congr 1; ext ω
      by_cases hωA : ω ∈ A <;> by_cases hωv : paNumVertices p s ω + 1 = v <;>
        simp [A', indArr_def, hωA, hωv]
    rw [hlhs_A', hrhs_A',
      setIntegral_partition_paState p s hA'_meas hint_lhs',
      setIntegral_partition_paState p s hA'_meas hB_int,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun st _ ↦ ?_
    let Ast := A' ∩ {ω' | paState p s ω' = st}
    have hAst_meas : MeasurableSet[paFiltration s] Ast := hA'_meas.inter (hmS st)
    by_cases hne : Ast.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [Ast, hne]
    obtain ⟨ω₀, hω₀⟩ := hne
    have hst_eq : paState p s ω₀ = st := hω₀.2
    have hv_st : st.2 + 1 = v := by
      have h1 : paNumVertices p s ω₀ + 1 = v := hω₀.1.2
      rwa [paNumVertices_def, hst_eq] at h1
    have hinv := paState_invariants p s hs1 ω₀
    rw [paGraph_def, paNumVertices_def, hst_eq] at hinv
    obtain ⟨hV_st, _, hn_st, _⟩ := hinv
    have hsum_st : ∑ w ∈ Finset.Icc 1 st.2, st.1.degree w = 2 * s := by
      have := paGraph_sum_degree p hs1 ω₀
      rw [paGraph_def, paNumVertices_def, hst_eq, cumDeg_def] at this
      exact this
    have hu_mem : u ∈ Finset.Icc 1 st.2 := Finset.mem_Icc.mpr ⟨hu1, by omega⟩
    let c : ℝ := p * (st.1.degree u : ℝ) / (2 * (s : ℝ))
    let q₀ : ℝ := probVertBar p t u s
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    have hc_lt1 : c < 1 := by
      have hdeg_le : (st.1.degree u : ℝ) ≤ 2 * (s : ℝ) := by
        have := paGraph_degree_le_two_mul p hs1 u ω₀
        rw [paGraph_def, hst_eq] at this; exact_mod_cast this
      have hc_le_p : c ≤ p := by
        dsimp [c]; rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hc_le_q₀ : c ≤ q₀ := by
      dsimp [q₀]; rw [probVertBar_def]
      refine le_min hc_lt1.le ?_
      have hgood0 := hA_good ω₀ hω₀.1.1
      rw [paGraph_def, hst_eq] at hgood0
      have hs_pow : (s : ℝ) ^ (cp p) / (s : ℝ) = ((s : ℝ) ^ (p / 2))⁻¹ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_neg hs_pos.le,
          ← Real.rpow_add hs_pos, cp_def]
        congr 1; ring
      have hp_half : p / 2 ≤ 1 := by linarith
      calc c = (p / 2) * ((st.1.degree u : ℝ) / (s : ℝ)) := by dsimp [c]; ring
        _ ≤ 1 * ((constCp p * (s : ℝ) ^ (cp p) * Real.log (t : ℝ) / (u : ℝ) ^ (cp p)) /
              (s : ℝ)) :=
            mul_le_mul hp_half (div_le_div_of_nonneg_right hgood0.1 hs_pos.le)
              (by positivity) zero_le_one
        _ = (constCp p * Real.log (t : ℝ) / (u : ℝ) ^ (cp p)) *
              ((s : ℝ) ^ (cp p) / (s : ℝ)) := by ring
        _ = constCp p * Real.log (t : ℝ) / ((u : ℝ) ^ (cp p) * (s : ℝ) ^ (p / 2)) := by
            rw [hs_pow]; ring
    let α : ℝ := (q₀ - c) / (1 - c)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hc_le_q₀) (by linarith)
    have hα1 : α ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [probVertBar_le_one p t u s]
    have hunit_α : unitUniform.real {x : ℝ | x ≤ α} = α := unitUniform_le_p hα0 hα1
    have hunit_c : unitUniform.real {x : ℝ | x ≤ p} = p := unitUniform_le_p hp0.le hp1.le
    have hunit_pick : unitUniform.real {x : ℝ | pickByDegree st.1 st.2 s x = u} =
        (st.1.degree u : ℝ) / (2 * (s : ℝ)) :=
      unitUniform_pickByDegree hs1 hsum_st hu_mem
    let rect4 : Set ℝ → Set ℝ → Set ℝ → Set ℝ → PAOmega → ℝ := fun E₀ E₁ E₂ E₃ ω ↦
      ({ω' | ω' (s, 0) ∈ E₀}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | ω' (s, 1) ∈ E₁}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | ω' (s, 2) ∈ E₂}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      ({ω' | ω' (s, 3) ∈ E₃}.indicator (fun _ ↦ (1 : ℝ)) ω)
    have hrect_int : ∀ E₀ E₁ E₂ E₃, MeasurableSet E₀ → MeasurableSet E₁ →
        MeasurableSet E₂ → MeasurableSet E₃ →
        Integrable (fun ω ↦ rect4 E₀ E₁ E₂ E₃ ω * B ω) paMeasure := by
      intro E₀ E₁ E₂ E₃ hE₀ hE₁ hE₂ hE₃
      let RSet : Set PAOmega :=
        {ω' | ω' (s, 0) ∈ E₀} ∩ {ω' | ω' (s, 1) ∈ E₁} ∩
        {ω' | ω' (s, 2) ∈ E₂} ∩ {ω' | ω' (s, 3) ∈ E₃}
      have hm0 : MeasurableSet {ω' : PAOmega | ω' (s, 0) ∈ E₀} := measurable_pi_apply (s, 0) hE₀
      have hm1 : MeasurableSet {ω' : PAOmega | ω' (s, 1) ∈ E₁} := measurable_pi_apply (s, 1) hE₁
      have hm2 : MeasurableSet {ω' : PAOmega | ω' (s, 2) ∈ E₂} := measurable_pi_apply (s, 2) hE₂
      have hm3 : MeasurableSet {ω' : PAOmega | ω' (s, 3) ∈ E₃} := measurable_pi_apply (s, 3) hE₃
      have hmR : MeasurableSet RSet := ((hm0.inter hm1).inter hm2).inter hm3
      have heq : (fun ω ↦ rect4 E₀ E₁ E₂ E₃ ω * B ω) = RSet.indicator B := by
        ext ω; dsimp [rect4, RSet]
        by_cases h0 : ω (s, 0) ∈ E₀ <;> by_cases h1 : ω (s, 1) ∈ E₁ <;>
          by_cases h2 : ω (s, 2) ∈ E₂ <;> by_cases h3 : ω (s, 3) ∈ E₃ <;> simp [h0, h1, h2, h3]
      rw [heq]; exact hB_int.indicator hmR
    let Ec : Set ℝ := {x | x ≤ p}
    let Eu : Set ℝ := {x | pickByDegree st.1 st.2 s x = u}
    let Eα : Set ℝ := {x | x ≤ α}
    have hEc : MeasurableSet Ec := measurableSet_Iic
    have hEu : MeasurableSet Eu := measurableSet_pickByDegree_eq st.1 st.2 s u
    have hEα : MeasurableSet Eα := measurableSet_Iic
    have hdecomp : Set.EqOn (fun ω ↦ domVertexStep p t s u v ω * B ω)
        (fun ω ↦ rect4 Ec Eu Set.univ Set.univ ω * B ω +
          rect4 Set.univ Set.univ Set.univ Eα ω * B ω -
          rect4 Ec Eu Set.univ Eα ω * B ω) Ast := by
      intro ω hω
      dsimp only
      have hst_ω : paState p s ω = st := hω.2
      rw [domVertexStep_def, vertexStepPair_def, indArr_def, condVertVal_def]
      dsimp [rect4, Ec, Eu, Eα, q₀, c, α]
      rw [paGraph_def, paNumVertices_def, hst_ω]
      by_cases hc_ω : ω (s, 0) ≤ p <;>
        by_cases h1u : pickByDegree st.1 st.2 s (ω (s, 1)) = u <;>
        by_cases hu3 : auxUnif s ω ≤ (probVertBar p t u s -
          p * (st.1.degree u : ℝ) / (2 * (s : ℝ))) /
          (1 - p * (st.1.degree u : ℝ) / (2 * (s : ℝ))) <;>
        simp_all only [auxUnif_apply, Set.mem_ofPred_eq, Set.mem_univ, Set.indicator_of_mem,
          Set.indicator_of_notMem, ↓reduceIte, not_false_eq_true,
          true_and, false_and, mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero];
        ring
    rw [setIntegral_congr_fun (hle_s _ hAst_meas) hdecomp]
    have hi1 := hrect_int Ec Eu Set.univ Set.univ hEc hEu MeasurableSet.univ MeasurableSet.univ
    have hi2 := hrect_int Set.univ Set.univ Set.univ Eα
      MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ hEα
    have hi3 := hrect_int Ec Eu Set.univ Eα hEc hEu MeasurableSet.univ hEα
    have hi12 : Integrable (fun ω ↦ rect4 Ec Eu Set.univ Set.univ ω * B ω +
        rect4 Set.univ Set.univ Set.univ Eα ω * B ω) paMeasure := hi1.add hi2
    rw [integral_sub hi12.integrableOn hi3.integrableOn,
      integral_add hi1.integrableOn hi2.integrableOn,
      integral_step4_future s hAst_meas hEc hEu MeasurableSet.univ MeasurableSet.univ hB,
      integral_step4_future s hAst_meas MeasurableSet.univ MeasurableSet.univ
        MeasurableSet.univ hEα hB,
      integral_step4_future s hAst_meas hEc hEu MeasurableSet.univ hEα hB]
    dsimp [Ec, Eu, Eα]
    simp only [probReal_univ, mul_one, hunit_c, hunit_pick, hunit_α]
    have hB_Ast : ∫ ω in Ast, B ω ∂paMeasure = paMeasure.real Ast * ∫ ω, B ω ∂paMeasure := by
      have h1 := integral_step4_future s hAst_meas MeasurableSet.univ MeasurableSet.univ
        MeasurableSet.univ MeasurableSet.univ hB
      simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ, one_mul, probReal_univ,
        mul_one] at h1
      exact h1
    rw [hB_Ast]
    have h_alg : paMeasure.real Ast * p * ((st.1.degree u : ℝ) / (2 * (s : ℝ))) *
        ∫ ω, B ω ∂paMeasure +
        paMeasure.real Ast * α * ∫ ω, B ω ∂paMeasure -
        paMeasure.real Ast * p * ((st.1.degree u : ℝ) / (2 * (s : ℝ))) * α *
        ∫ ω, B ω ∂paMeasure =
        paMeasure.real Ast * (c + (1 - c) * α) * ∫ ω, B ω ∂paMeasure := by
      dsimp [c]; ring
    have hc_α : c + (1 - c) * α = q₀ := by
      dsimp [α]; field_simp [show 1 - c ≠ 0 by linarith]; ring
    rw [h_alg, hc_α]
    exact le_of_eq (by ring)

end Papers.arxiv_1901_02486

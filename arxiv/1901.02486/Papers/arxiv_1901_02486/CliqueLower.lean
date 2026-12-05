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

public import Papers.arxiv_1901_02486.Transition

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi
import PaperLib.Probability.Concentration.Bennett

/-!
# High-Probability Clique Lower Bound for Preferential Attachment with Edge-Steps

Formalizes the high-probability clique-number lower bound (`[ARS17]` Theorem 1, cited in
`clus_arxiv.tex` at lines 196, 797, 804): for `0 < p ≤ 1` and
`0 < ε < 1`, `paMeasure.real {ω | t ^ (alpha p * (1 - ε)) ≤ omega (paGraph p t ω)} → 1` as
`t → ∞` (`ars17_clique_lower_bound`).

Source correspondence: `clus_arxiv.tex` (`arXiv:1901.02486v1`)
Section 1.3 (Theorem 2, lines 196–201) and Section 5 (lines 797, 804).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Graph Topology

namespace Papers.arxiv_1901_02486

/-! ### Finite-Range Measurability, Graph Clique Criterion, and Edge Persistence -/

private lemma pickByDegree_mem_Icc_max (G : Graph ℕ ℕ) (n s : ℕ) (x : ℝ) :
    pickByDegree G n s x ∈ Finset.Icc 1 (max 1 n) := by
  simp only [Finset.mem_Icc]
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · simp [pickByDegree_def, h0]
  · have hm := pickByDegree_mem (G := G) hn s x
    rw [Set.mem_Icc] at hm; exact ⟨hm.1, hm.2.trans (le_max_right _ _)⟩

/-- `paState p t` takes values in a `Finset` with `paFiltration t`-measurable level sets. -/
private lemma paState_finite_range (p : ℝ) (t : ℕ) :
    ∃ S : Finset (Graph ℕ ℕ × ℕ), (∀ ω, paState p t ω ∈ S) ∧
      ∀ st, MeasurableSet[paFiltration t] {ω | paState p t ω = st} := by
  classical
  have hbase : ∀ (r : ℕ) (x₀ : Graph ℕ ℕ × ℕ), (∀ ω, paState p r ω = x₀) →
      ∃ S : Finset (Graph ℕ ℕ × ℕ), (∀ ω, paState p r ω ∈ S) ∧
        ∀ st, MeasurableSet[paFiltration r] {ω | paState p r ω = st} := by
    intro r x₀ hx₀; refine ⟨{x₀}, fun ω ↦ by simp [hx₀], fun st ↦ ?_⟩
    by_cases hst : st = x₀
    · rw [show {ω : PAOmega | paState p r ω = st} = Set.univ from
        Set.ext fun ω ↦ by simp [hx₀, hst]]
      exact @MeasurableSet.univ PAOmega (paFiltration r)
    · rw [show {ω : PAOmega | paState p r ω = st} = ∅ from
        Set.ext fun ω ↦ by simp [hx₀, Ne.symm hst]]
      exact @MeasurableSet.empty PAOmega (paFiltration r)
  induction t with
  | zero => exact hbase 0 (Graph.bouquet 1 {1}, 1) (fun _ ↦ by simp)
  | succ m ih =>
    cases m with
    | zero => exact hbase 1 (Graph.bouquet 1 {1}, 1) (fun _ ↦ by simp)
    | succ s =>
      obtain ⟨S₀, hS₀, hmS₀⟩ := ih
      have hs1 : 1 ≤ s + 1 := by omega
      have hcoord0 : Measurable[paFiltration (s + 2)] (fun ω : PAOmega ↦ ω (s + 1, 0)) :=
        measurable_coord_paFiltration (by omega) 0
      have hm_b : ∀ b : Bool,
          MeasurableSet[paFiltration (s + 2)] {ω : PAOmega | decide (ω (s + 1, 0) ≤ p) = b} := by
        intro b; cases b
        · exact (show {ω : PAOmega | decide (ω (s + 1, 0) ≤ p) = false} =
            (fun ω : PAOmega ↦ ω (s + 1, 0)) ⁻¹' Set.Ioi p by ext; simp) ▸ hcoord0 measurableSet_Ioi
        · exact (show {ω : PAOmega | decide (ω (s + 1, 0) ≤ p) = true} =
            (fun ω : PAOmega ↦ ω (s + 1, 0)) ⁻¹' Set.Iic p by ext; simp) ▸ hcoord0 measurableSet_Iic
      have hm_pick : ∀ (G : Graph ℕ ℕ) (n u : ℕ) (j : Fin 4),
          MeasurableSet[paFiltration (s + 2)]
            {ω : PAOmega | pickByDegree G n (s + 1) (ω (s + 1, j)) = u} := fun G n u j ↦
        (measurable_coord_paFiltration (by omega) j) (measurableSet_pickByDegree_eq G n (s + 1) u)
      let fStep : (Graph ℕ ℕ × ℕ) × Bool × ℕ × ℕ → Graph ℕ ℕ × ℕ := fun ⟨⟨G, n⟩, b, u, w⟩ ↦
        if h : V(G) = Set.Icc 1 n ∧ E(G) = Set.Icc 1 (s + 1) ∧ 1 ≤ n ∧
            u ∈ Set.Icc 1 n ∧ w ∈ Set.Icc 1 n then
          have he : s + 1 + 1 ∉ E(G) := by rw [h.2.1]; simp
          if b then (addSingleEdge G (Set.Icc 1 (n + 1)) (s + 1 + 1) (n + 1) u
            (h.1 ▸ Set.Icc_subset_Icc_right (Nat.le_succ n)) (Set.right_mem_Icc.mpr (by omega))
            (Set.Icc_subset_Icc_right (Nat.le_succ n) h.2.2.2.1) he, n + 1)
          else (addSingleEdge G (Set.Icc 1 n) (s + 1 + 1) u w (h.1 ▸ Subset.rfl)
            h.2.2.2.1 h.2.2.2.2 he, n)
        else (G, n)
      let Tuples : Finset ((Graph ℕ ℕ × ℕ) × Bool × ℕ × ℕ) :=
        S₀.biUnion fun st ↦ ({st} : Finset _) ×ˢ (Finset.univ : Finset Bool) ×ˢ
          Finset.Icc 1 (max 1 st.2) ×ˢ Finset.Icc 1 (max 1 st.2)
      let g : PAOmega → (Graph ℕ ℕ × ℕ) × Bool × ℕ × ℕ := fun ω ↦
        (paState p (s + 1) ω, decide (ω (s + 1, 0) ≤ p),
         pickByDegree (paState p (s + 1) ω).1 (paState p (s + 1) ω).2 (s + 1) (ω (s + 1, 1)),
         pickByDegree (paState p (s + 1) ω).1 (paState p (s + 1) ω).2 (s + 1) (ω (s + 1, 2)))
      have hg_mem : ∀ ω, g ω ∈ Tuples := fun ω ↦ Finset.mem_biUnion.mpr
        ⟨paState p (s + 1) ω, hS₀ ω, Finset.mk_mem_product (Finset.mem_singleton_self _)
          (Finset.mk_mem_product (Finset.mem_univ _) (Finset.mk_mem_product
            (pickByDegree_mem_Icc_max _ _ _ _) (pickByDegree_mem_Icc_max _ _ _ _)))⟩
      have heq_fn : paState p (s + 2) = fun ω ↦ fStep (g ω) := by
        funext ω; rw [paState_succ p hs1 ω, stepGraph_def, paGraph_def, paNumVertices_def]
        dsimp only [fStep, g]; have hinv := paState_invariants p (s + 1) hs1 ω
        rw [paGraph_def, paNumVertices_def] at hinv
        rw [dite_eq_left ⟨hinv.1, hinv.2.1, hinv.2.2.1⟩,
          dite_eq_left ⟨hinv.1, hinv.2.1, hinv.2.2.1,
            pickByDegree_mem (G := (paState p (s + 1) ω).1) hinv.2.2.1 _ _,
            pickByDegree_mem (G := (paState p (s + 1) ω).1) hinv.2.2.1 _ _⟩]
        by_cases hc : ω (s + 1, 0) ≤ p <;> simp [hc]
      refine ⟨Tuples.image fStep, fun ω ↦ heq_fn ▸ Finset.mem_image_of_mem fStep (hg_mem ω),
        fun y ↦ ?_⟩
      rw [show {ω : PAOmega | paState p (s + 2) ω = y} =
          ⋃ q ∈ Tuples.filter (fun q ↦ fStep q = y),
            {ω | paState p (s + 1) ω = q.1} ∩ {ω | decide (ω (s + 1, 0) ≤ p) = q.2.1} ∩
            {ω | pickByDegree q.1.1 q.1.2 (s + 1) (ω (s + 1, 1)) = q.2.2.1} ∩
            {ω | pickByDegree q.1.1 q.1.2 (s + 1) (ω (s + 1, 2)) = q.2.2.2} by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Set.mem_inter_iff,
          exists_prop, heq_fn]
        refine ⟨fun hy ↦ ⟨g ω, ⟨hg_mem ω, hy⟩, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩,
          fun ⟨⟨st, b, u, w⟩, ⟨_, hy⟩, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ ↦ ?_⟩
        have hgeq : g ω = (st, b, u, w) := by dsimp only [g]; simp only [h1, h2, h3, h4]
        rwa [hgeq]]
      exact Finset.measurableSet_biUnion _ fun q _ ↦
        (((paFiltration.mono (Nat.le_succ (s + 1)) _ (hmS₀ q.1)).inter (hm_b q.2.1)).inter
          (hm_pick q.1.1 q.1.2 q.2.2.1 1)).inter (hm_pick q.1.1 q.1.2 q.2.2.2 2)

/-- Any predicate on `paState p t` defines a `paFiltration t`-measurable set. -/
private lemma measurableSet_paState_pred (p : ℝ) (t : ℕ) (P : Graph ℕ ℕ × ℕ → Prop) :
    MeasurableSet[paFiltration t] {ω : PAOmega | P (paState p t ω)} := by
  classical
  obtain ⟨S, hS, hmS⟩ := paState_finite_range p t
  rw [show {ω : PAOmega | P (paState p t ω)} =
      ⋃ st ∈ S.filter (fun st ↦ P st), {ω | paState p t ω = st} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    exact ⟨fun h ↦ ⟨paState p t ω, ⟨hS ω, h⟩, rfl⟩, fun ⟨_, ⟨_, hstP⟩, hst_ω⟩ ↦ hst_ω ▸ hstP⟩]
  exact Finset.measurableSet_biUnion _ fun st _ ↦ hmS st

private lemma measurableSet_paState_top (p : ℝ) (t : ℕ) (P : Graph ℕ ℕ × ℕ → Prop) :
    MeasurableSet {ω : PAOmega | P (paState p t ω)} :=
  paFiltration.le t _ (measurableSet_paState_pred p t P)
private lemma measurableSet_paGraph_top (p : ℝ) (t : ℕ) (P : Graph ℕ ℕ → Prop) :
    MeasurableSet {ω : PAOmega | P (paGraph p t ω)} :=
  (show {ω : PAOmega | P (paGraph p t ω)} = {ω | P (paState p t ω).1} by simp [paGraph_def]) ▸
    measurableSet_paState_top p t (fun st ↦ P st.1)
private lemma integrable_paGraph_comp_real (p : ℝ) (t : ℕ) (f : Graph ℕ ℕ → ℝ) :
    Integrable (fun ω : PAOmega ↦ f (paGraph p t ω)) paMeasure := by
  obtain ⟨S, hS, _⟩ := paState_finite_range p t; let ω₀ : PAOmega := fun _ ↦ 0
  have hm : Measurable (fun ω : PAOmega ↦ f (paGraph p t ω)) :=
    fun B _ ↦ measurableSet_paGraph_top p t (fun G ↦ f G ∈ B)
  exact Integrable.of_bound hm.aestronglyMeasurable
    (S.sup' ⟨paState p t ω₀, hS ω₀⟩ (fun st ↦ |f st.1|))
    (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le
      ((show |f (paGraph p t ω)| = |f (paState p t ω).1| by simp [paGraph_def]).trans_le
        (Finset.le_sup' (fun st ↦ |f st.1|) (hS ω))))

private lemma paState_eq_props {p : ℝ} {s : ℕ} (hs : 1 ≤ s) {st : Graph ℕ ℕ × ℕ}
    {ω₀ : PAOmega} (hst : paState p s ω₀ = st) :
    V(st.1) = Set.Icc 1 st.2 ∧ (∑ u ∈ Finset.Icc 1 st.2, st.1.degree u = 2 * s) ∧
      ∀ i, 1 ≤ st.1.degree i → i ∈ Finset.Icc 1 st.2 := by
  have hinv := paState_invariants p s hs ω₀; rw [paGraph_def, paNumVertices_def, hst] at hinv
  have hsum : ∑ u ∈ Finset.Icc 1 st.2, st.1.degree u = 2 * s := by
    have := paGraph_sum_degree p hs ω₀
    rwa [paGraph_def, paNumVertices_def, hst, cumDeg_def] at this
  refine ⟨hinv.1, hsum, fun i hi ↦ ?_⟩
  by_contra hnot; have := st.1.degree_eq_zero_of_notMem (by rw [hinv.1]; simpa using hnot); omega

private lemma measurable_pickByDegree_step (p : ℝ) (s : ℕ) (k : Fin 4) :
    Measurable (fun ω : PAOmega ↦
      pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, k))) := by
  classical
  obtain ⟨S, hS, hmS⟩ := paState_finite_range p s; intro B _
  rw [show (fun ω : PAOmega ↦
      pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, k))) ⁻¹' B =
      ⋃ st ∈ S, {ω | paState p s ω = st} ∩
        (fun ω : PAOmega ↦ ω (s, k)) ⁻¹' {x | pickByDegree st.1 st.2 s x ∈ B} by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_prop, paGraph_def, paNumVertices_def]
    exact ⟨fun h ↦ ⟨paState p s ω, hS ω, rfl, h⟩, fun ⟨_, _, hst_ω, h⟩ ↦ hst_ω ▸ h⟩]
  refine Finset.measurableSet_biUnion S fun st _ ↦
    (paFiltration.le s _ (hmS st)).inter ((measurable_pi_apply (s, k)) ?_)
  rw [show {x : ℝ | pickByDegree st.1 st.2 s x ∈ B} =
      ⋃ u ∈ (Finset.Icc 1 (max 1 st.2)).filter (fun u ↦ u ∈ B),
        {x : ℝ | pickByDegree st.1 st.2 s x = u} by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    exact ⟨fun hxB ↦ ⟨_, ⟨pickByDegree_mem_Icc_max _ _ _ _, hxB⟩, rfl⟩,
      fun ⟨_, ⟨_, huB⟩, h⟩ ↦ h ▸ huB⟩]
  exact Finset.measurableSet_biUnion _ fun u _ ↦ measurableSet_pickByDegree_eq st.1 st.2 s u

private lemma underlyingSimpleGraph_adj_mono (p : ℝ) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t)
    {u v : ℕ} (ω : PAOmega) (hadj : (underlyingSimpleGraph (paGraph p s ω)).Adj u v) :
    (underlyingSimpleGraph (paGraph p t ω)).Adj u v := by
  induction hst with
  | refl => exact hadj
  | @step m hm ih =>
    have hm1 : 1 ≤ m := hs.trans hm
    rw [underlyingSimpleGraph_adj] at ih ⊢; refine ⟨ih.1, ?_⟩; obtain ⟨f, hlink⟩ := ih.2
    rw [Nat.succ_eq_add_one, paGraph_def, paState_succ p hm1 ω, stepGraph_def, dite_eq_left
      ⟨paGraph_vertexSet p hm1 ω, paGraph_edgeSet p hm1 ω, paNumVertices_pos p hm1 ω⟩]
    dsimp only; by_cases hc : ω (m, 0) ≤ p <;>
      (simp only [hc, ↓reduceIte]; refine ⟨f, ?_⟩
       rw [addSingleEdge_isLink_iff]; exact Or.inr hlink)

private lemma underlyingSimpleGraph_adj_succ_of_edgeStep (p : ℝ) {s : ℕ} (hs : 1 ≤ s)
    {u v : ℕ} (huv : u ≠ v) (ω : PAOmega) (hc : ¬ ω (s, 0) ≤ p)
    (hpick :
      (pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, 1)) = u ∧
       pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, 2)) = v) ∨
      (pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, 1)) = v ∧
       pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, 2)) = u)) :
    (underlyingSimpleGraph (paGraph p (s + 1) ω)).Adj u v := by
  rw [underlyingSimpleGraph_adj]; refine ⟨huv, s + 1, ?_⟩
  rw [paGraph_def, paState_succ p hs ω, stepGraph_def, dite_eq_left
    ⟨paGraph_vertexSet p hs ω, paGraph_edgeSet p hs ω, paNumVertices_pos p hs ω⟩]
  dsimp only; simp only [hc, ↓reduceIte, addSingleEdge_isLink_iff, true_and]
  exact Or.inl (hpick.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩))

/-! ### Early Vertex Arrival via Bennett/Bernstein Concentration -/

private lemma paNumVertices_eq_one_add_sum (p : ℝ) {s : ℕ} (hs : 1 ≤ s) (ω : PAOmega) :
    (paNumVertices p s ω : ℝ) =
      1 + ∑ r ∈ Finset.Ico 1 s, (if ω (r, 0) ≤ p then (1 : ℝ) else 0) := by
  induction hs with
  | refl => simp
  | @step m hm ih =>
    rw [Nat.succ_eq_add_one, paNumVertices_succ p hm ω, Nat.cast_add, ih,
      Finset.sum_Ico_succ_top hm]
    by_cases hc : ω (m, 0) ≤ p <;> simp [hc, add_assoc]

private noncomputable def vertexStepCentered (p : ℝ) (r : ℕ) (ω : PAOmega) : ℝ :=
  p - if ω (r, 0) ≤ p then (1 : ℝ) else 0

private lemma iIndepFun_vertexStepCentered (p : ℝ) :
    iIndepFun (vertexStepCentered p) paMeasure := by
  have hind_coord : iIndepFun (fun (q : ℕ × Fin 4) (ω : PAOmega) ↦ ω q) paMeasure :=
    paMeasure_def ▸ iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (by fun_prop)
  have hg_meas : Measurable (fun x : ℝ ↦ p - if x ≤ p then (1 : ℝ) else 0) :=
    measurable_const.sub (measurable_const.ite measurableSet_Iic measurable_const)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let emb : ℕ ↪ ℕ × Fin 4 := ⟨fun r ↦ (r, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hemb : ∀ r, emb r = (r, 0) := fun _ ↦ rfl
  let sets' : ℕ × Fin 4 → Set ℝ := fun q ↦
    if q.2 = 0 then (fun x : ℝ ↦ p - if x ≤ p then (1 : ℝ) else 0) ⁻¹' sets q.1 else Set.univ
  have hmul := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_coord) (S.map emb)
    (sets := sets')
    (fun q hq ↦ by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hq
      rw [hemb]; exact hg_meas (hsets r hr))
  have hinter_eq : (⋂ r ∈ S, vertexStepCentered p r ⁻¹' sets r) =
      (⋂ q ∈ S.map emb, (fun ω : PAOmega ↦ ω q) ⁻¹' sets' q) := by
    ext ω; dsimp only [sets']
    simp only [Finset.mem_map, hemb, Set.mem_iInter, Set.mem_preimage, forall_exists_index]
    exact ⟨fun h q r ⟨hrS, hq⟩ ↦ by subst hq; simpa [vertexStepCentered] using h r hrS,
      fun h r hr ↦ by simpa [vertexStepCentered] using h (r, 0) r ⟨hr, rfl⟩⟩
  rw [hinter_eq, hmul, Finset.prod_map]
  exact Finset.prod_congr rfl fun r _ ↦ congrArg paMeasure
    (Set.ext fun ω ↦ by rw [hemb]; exact Iff.rfl)

private lemma vertexStepCentered_props {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) :
    MemLp (vertexStepCentered p r) 2 paMeasure ∧ paMeasure[vertexStepCentered p r] = 0 ∧
    (∀ ω, vertexStepCentered p r ω ≤ 1) ∧
    ∫ ω, (vertexStepCentered p r ω) ^ 2 ∂paMeasure = p * (1 - p) := by
  have hm0 : Measurable (fun ω : PAOmega ↦ ω (r, 0)) := measurable_pi_apply (r, 0)
  have hset_meas : MeasurableSet {ω : PAOmega | ω (r, 0) ≤ p} := hm0 measurableSet_Iic
  have hprob : paMeasure.real {ω : PAOmega | ω (r, 0) ≤ p} = p := by
    change paMeasure.real ((fun ω : PAOmega ↦ ω (r, 0)) ⁻¹' Set.Iic p) = p
    rw [Measure.real, paMeasure_def, ← Measure.map_apply hm0 measurableSet_Iic,
      Measure.infinitePi_map_eval]; exact unitUniform_le_p hp0.le hp1.le
  have hint_ind :
      ∫ ω, {ω' : PAOmega | ω' (r, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω ∂paMeasure = p := by
    rw [integral_indicator hset_meas, setIntegral_const, smul_eq_mul, mul_one, hprob]
  refine ⟨MemLp.of_bound
      (measurable_const.sub (measurable_const.ite hset_meas measurable_const)).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]; dsimp only [vertexStepCentered]
        split_ifs <;> constructor <;> linarith), ?_,
    fun ω ↦ by dsimp only [vertexStepCentered]; split_ifs <;> linarith, ?_⟩
  · rw [show vertexStepCentered p r =
        fun ω ↦ p - {ω' : PAOmega | ω' (r, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω by
      ext ω; dsimp only [vertexStepCentered]; by_cases h : ω (r, 0) ≤ p <;> simp [h],
      integral_sub (integrable_const p) ((integrable_const (1 : ℝ)).indicator hset_meas),
      integral_const, smul_eq_mul, probReal_univ, one_mul, hint_ind, sub_self]
  · rw [show (fun ω ↦ (vertexStepCentered p r ω) ^ 2) = fun ω ↦ p ^ 2 +
        (1 - 2 * p) * {ω' : PAOmega | ω' (r, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) ω by
      ext ω; dsimp only [vertexStepCentered]; by_cases h : ω (r, 0) ≤ p
      · simp [h]; ring
      · simp [h],
      integral_add (integrable_const (p ^ 2))
        (((integrable_const (1 : ℝ)).indicator hset_meas).const_mul (1 - 2 * p)),
      integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul, hint_ind]; ring

/-- Exponential upper bound on `paMeasure.real {ω | paNumVertices p s ω < m}` when `2 ≤ s`,
`1 ≤ m`, and `m ≤ p * s / 2`. -/
private lemma prob_paNumVertices_lt_le_exp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {s m : ℕ} (hs : 2 ≤ s) (hm1 : 1 ≤ m) (hms : (m : ℝ) ≤ p * (s : ℝ) / 2) :
    paMeasure.real {ω | paNumVertices p s ω < m} ≤ Real.exp (-(p ^ 2 / 16) * (s : ℝ)) := by
  let δ : ℝ := p * ((s - 1 : ℕ) : ℝ) - ((m : ℝ) - 2)
  have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  have hs_ge2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hδ_lo : p * (s : ℝ) / 2 ≤ δ := by dsimp only [δ]; rw [hs1]; linarith
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ_hi : δ ≤ (s : ℝ) := by dsimp only [δ]; rw [hs1]; nlinarith
  have hsub : {ω : PAOmega | paNumVertices p s ω < m} ⊆
      {ω : PAOmega | δ ≤ ∑ r ∈ Finset.Ico 1 s, vertexStepCentered p r ω} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    have hreal : (paNumVertices p s ω : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hω
    rw [paNumVertices_eq_one_add_sum p (by omega) ω] at hreal
    have hsum_eq : ∑ r ∈ Finset.Ico 1 s, vertexStepCentered p r ω = p * ((s - 1 : ℕ) : ℝ) -
        ∑ r ∈ Finset.Ico 1 s, (if ω (r, 0) ≤ p then (1 : ℝ) else 0) := by
      simp only [vertexStepCentered, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, mul_comm]
    dsimp only [δ]; linarith
  let v : ℝ := ∑ r ∈ Finset.Ico 1 s, ∫ ω, (vertexStepCentered p r ω) ^ 2 ∂paMeasure
  have hv_eq : v = ((s - 1 : ℕ) : ℝ) * (p * (1 - p)) := by
    dsimp only [v]; simp only [(vertexStepCentered_props hp0 hp1 _).2.2.2, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul]
  have hs_sub_pos : 0 < (s : ℝ) - 1 := by linarith
  have hv_pos : 0 < v := by rw [hv_eq, hs1]; positivity
  have hv_le : v ≤ (s : ℝ) := by rw [hv_eq, hs1]; nlinarith [show p * (1 - p) ≤ 1 by nlinarith]
  have hben := (iIndepFun_vertexStepCentered p).measureReal_sum_ge_le_exp_bennettRate
    (s := Finset.Ico 1 s) (b := 1) (ε := δ) (fun r _ ↦ (vertexStepCentered_props hp0 hp1 r).1)
    (fun r _ ↦ (vertexStepCentered_props hp0 hp1 r).2.1)
    (fun r _ ↦ ae_of_all _ (vertexStepCentered_props hp0 hp1 r).2.2.1) zero_lt_one hv_pos hδ_pos.le
  have hexp_le : -δ ^ 2 / (2 * (v + 1 * δ / 3)) ≤ -(p ^ 2 / 16) * (s : ℝ) := by
    have : (p * (s : ℝ) / 2) ^ 2 ≤ δ ^ 2 := by nlinarith
    have : (p ^ 2 / 16) * (s : ℝ) ≤ δ ^ 2 / (2 * (v + 1 * δ / 3)) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [show (p ^ 2 / 16) * (s : ℝ) * (4 * (s : ℝ)) = (p * (s : ℝ) / 2) ^ 2 by ring]
    linarith [show -δ ^ 2 / (2 * (v + 1 * δ / 3)) = -(δ ^ 2 / (2 * (v + 1 * δ / 3))) by ring]
  exact (measureReal_mono hsub).trans (hben.trans
    ((exp_neg_bennettRate_le_exp_neg_bernstein zero_lt_one hv_pos hδ_pos.le).trans
      (Real.exp_le_exp.mpr hexp_le)))

/-! ### Power Potentials for Degree Growth -/

private noncomputable def powInv (θ d : ℕ) : ℝ := 1 / (d : ℝ) ^ θ

/-- Increment upper bound for `powInv θ x = 1 / x ^ θ` when `a ∈ {1, 2}` and `x` is large. -/
private lemma powInv_step_le {θ x a : ℕ} (hθ : 1 ≤ θ) (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) (hx2 : 2 ≤ x)
    (hx_large : 16 * ((θ : ℝ) + (θ : ℝ) ^ 2) / ((θ : ℝ) * δ) ≤ (x : ℝ)) :
    powInv θ (x + a) - powInv θ x ≤
      -((a : ℝ) * (θ : ℝ) * (1 - δ / 4) / (x : ℝ)) * powInv θ x := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_le2 : (a : ℝ) ≤ 2 := by exact_mod_cast ha2
  have hθ_pos : (0 : ℝ) < (θ : ℝ) := Nat.cast_pos.mpr hθ
  let u : ℝ := (a : ℝ) / ((x : ℝ) + (a : ℝ))
  have hu_le_one : u ≤ 1 := by dsimp only [u]; rw [div_le_one (by positivity)]; linarith
  have hratio : powInv θ (x + a) = (1 - u) ^ θ * powInv θ x := by
    dsimp only [powInv, u]; push_cast
    rw [show 1 - (a : ℝ) / ((x : ℝ) + (a : ℝ)) = (x : ℝ) / ((x : ℝ) + (a : ℝ)) by
      field_simp [(by positivity : (x : ℝ) + (a : ℝ) ≠ 0)]; ring, div_pow]
    field_simp [hx_pos.ne', (by positivity : (x : ℝ) + (a : ℝ) ≠ 0)]
  let y : ℝ := (θ : ℝ) * u; have hy_nonneg : 0 ≤ y := by dsimp only [y, u]; positivity
  have hexp_bound : (1 - u) ^ θ ≤ 1 - y + y ^ 2 := by
    have h1 : (1 - u) ^ θ ≤ Real.exp (-y) :=
      (pow_le_pow_left₀ (by linarith [hu_le_one])
        ((show 1 - u = -u + 1 by ring) ▸ Real.add_one_le_exp (-u)) θ).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; dsimp only [y]; ring)
    have h2 : Real.exp (-y) ≤ (1 + y)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp y])
    have h3 : (1 + y)⁻¹ ≤ 1 - y + y ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg y]
    exact h1.trans (h2.trans h3)
  have hu_lo : (a : ℝ) / (x : ℝ) - 4 / (x : ℝ) ^ 2 ≤ u := by
    have hx_ge2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
    have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have ha_sq : (a : ℝ) ^ 2 ≤ 4 := by nlinarith
    dsimp only [u]; rw [sub_le_iff_le_add]
    have hle4 : (a : ℝ) ^ 2 / ((x : ℝ) * ((x : ℝ) + (a : ℝ))) ≤ 4 / (x : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (x : ℝ)]
    linarith [show (a : ℝ) / (x : ℝ) - (a : ℝ) / ((x : ℝ) + (a : ℝ)) =
      (a : ℝ) ^ 2 / ((x : ℝ) * ((x : ℝ) + (a : ℝ))) by
        field_simp [hx_pos.ne', (by positivity : (x : ℝ) + (a : ℝ) ≠ 0)]; ring]
  have hu_hi : u ≤ 2 / (x : ℝ) := div_le_div₀ zero_le_two ha_le2 hx_pos (by linarith)
  have hquad : -y + y ^ 2 ≤ -((a : ℝ) * (θ : ℝ) * (1 - δ / 4) / (x : ℝ)) := by
    have hy2 : y ^ 2 ≤ 4 * (θ : ℝ) ^ 2 / (x : ℝ) ^ 2 := by
      have hu_sq : u ^ 2 ≤ (2 / (x : ℝ)) ^ 2 := by
        nlinarith [show 0 ≤ u by dsimp only [u]; positivity]
      dsimp only [y]; nlinarith [sq_nonneg (θ : ℝ),
        show ((θ : ℝ) * (2 / (x : ℝ))) ^ 2 = 4 * (θ : ℝ) ^ 2 / (x : ℝ) ^ 2 by ring]
    have hy_lo : (a : ℝ) * (θ : ℝ) / (x : ℝ) - 4 * (θ : ℝ) / (x : ℝ) ^ 2 ≤ y := by
      dsimp only [y]; have hmul := mul_le_mul_of_nonneg_left hu_lo hθ_pos.le
      linarith [show (θ : ℝ) * ((a : ℝ) / (x : ℝ) - 4 / (x : ℝ) ^ 2) =
        (a : ℝ) * (θ : ℝ) / (x : ℝ) - 4 * (θ : ℝ) / (x : ℝ) ^ 2 by ring]
    have herr_le : 4 * ((θ : ℝ) + (θ : ℝ) ^ 2) / (x : ℝ) ^ 2 ≤
        (a : ℝ) * (θ : ℝ) * (δ / 4) / (x : ℝ) := by
      have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have h1 : 16 * ((θ : ℝ) + (θ : ℝ) ^ 2) ≤ (x : ℝ) * ((θ : ℝ) * δ) :=
        (div_le_iff₀ (by positivity)).mp hx_large
      have h2 : 4 * ((θ : ℝ) + (θ : ℝ) ^ 2) ≤ (a : ℝ) * (θ : ℝ) * (δ / 4) * (x : ℝ) := by nlinarith
      rw [div_le_div_iff₀ (by positivity) hx_pos]
      nlinarith [mul_le_mul_of_nonneg_right h2 hx_pos.le]
    linarith [show 4 * (θ : ℝ) / (x : ℝ) ^ 2 + 4 * (θ : ℝ) ^ 2 / (x : ℝ) ^ 2 =
        4 * ((θ : ℝ) + (θ : ℝ) ^ 2) / (x : ℝ) ^ 2 by ring,
      show (a : ℝ) * (θ : ℝ) / (x : ℝ) - (a : ℝ) * (θ : ℝ) * (δ / 4) / (x : ℝ) =
        (a : ℝ) * (θ : ℝ) * (1 - δ / 4) / (x : ℝ) by ring]
  rw [hratio, show (1 - u) ^ θ * powInv θ x - powInv θ x = ((1 - u) ^ θ - 1) * powInv θ x by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (by dsimp only [powInv]; positivity)

/-- Harmonic tail lower bound `Real.log t₂ - (Real.log s₀ + 1) ≤ ∑_{s ∈ [s₀, t₂)} 1/s`. -/
private lemma harmonic_Ico_ge_sub_log {s₀ t₂ : ℕ} (hs₀ : 1 ≤ s₀) (hst : s₀ ≤ t₂) :
    Real.log (t₂ : ℝ) - (Real.log (s₀ : ℝ) + 1) ≤ ∑ s ∈ Finset.Ico s₀ t₂, (1 : ℝ) / (s : ℝ) := by
  have hlo : ∀ r : ℕ, 1 ≤ r → Real.log (r : ℝ) ≤ ∑ s ∈ Finset.Ico 1 r, (1 : ℝ) / (s : ℝ) := by
    intro r hr; induction r, hr using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]; have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hlog : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
        rw [← Real.log_div (by positivity) hk0.ne',
          show ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) by field_simp]
        exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
      push_cast; linarith
  have hstrong : ∀ q : ℕ, 2 ≤ q →
      ∑ s ∈ Finset.Ico 1 q, (1 : ℝ) / (s : ℝ) ≤ Real.log ((q : ℝ) - 1) + 1 := by
    intro q hq; induction q, hq using Nat.le_induction with
    | base => simp; norm_num
    | succ u hu ihu =>
      have hu1 : 1 ≤ u := Nat.le_of_succ_le hu; rw [Finset.sum_Ico_succ_top hu1]
      have hu0 : (0 : ℝ) < u := Nat.cast_pos.mpr hu1
      have hum1 : (0 : ℝ) < (u : ℝ) - 1 := by have : (2 : ℝ) ≤ u := Nat.cast_le.mpr hu; linarith
      have hd : 1 / (u : ℝ) ≤ Real.log (u : ℝ) - Real.log ((u : ℝ) - 1) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hum1 hu0)
        rw [Real.log_div hum1.ne' hu0.ne'] at h
        linarith [show 1 - ((u : ℝ) - 1) / (u : ℝ) = 1 / (u : ℝ) by field_simp; ring]
      rw [show ((u + 1 : ℕ) : ℝ) - 1 = (u : ℝ) by push_cast; ring]; linarith
  have hhi : ∑ s ∈ Finset.Ico 1 s₀, (1 : ℝ) / (s : ℝ) ≤ Real.log (s₀ : ℝ) + 1 := by
    rcases Nat.eq_or_lt_of_le hs₀ with rfl | hs2
    · simp
    · have hs2' : (2 : ℝ) ≤ (s₀ : ℝ) := Nat.cast_le.mpr hs2
      have hlog_mono := Real.log_le_log (by linarith : (0 : ℝ) < (s₀ : ℝ) - 1)
        (by linarith : (s₀ : ℝ) - 1 ≤ (s₀ : ℝ))
      linarith [hstrong s₀ hs2]
  linarith [hlo t₂ (hs₀.trans hst),
    (Finset.sum_Ico_consecutive (fun s ↦ (1 : ℝ) / (s : ℝ)) hs₀ hst).symm]

private lemma prod_le_prod_of_nonneg {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ S, 0 ≤ f i) (hfg : ∀ i ∈ S, f i ≤ g i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a T))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      ((hf0 a (Finset.mem_insert_self a T)).trans (hfg a (Finset.mem_insert_self a T)))

/-- Product bound `∏_{s ∈ [s₀, t₂)} (1 - c / s) ≤ Real.exp c * (s₀ / t₂) ^ c`. -/
private lemma prod_one_sub_div_Ico_le {s₀ t₂ : ℕ} (hs₀ : 1 ≤ s₀) (hst : s₀ ≤ t₂)
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ (s₀ : ℝ)) :
    ∏ s ∈ Finset.Ico s₀ t₂, (1 - c / (s : ℝ)) ≤ Real.exp c * ((s₀ : ℝ) / (t₂ : ℝ)) ^ c := by
  have hexp_prod : ∏ s ∈ Finset.Ico s₀ t₂, (1 - c / (s : ℝ)) ≤
      Real.exp (-c * ∑ s ∈ Finset.Ico s₀ t₂, (1 : ℝ) / (s : ℝ)) := by
    calc ∏ s ∈ Finset.Ico s₀ t₂, (1 - c / (s : ℝ))
        ≤ ∏ s ∈ Finset.Ico s₀ t₂, Real.exp (-c / (s : ℝ)) :=
          prod_le_prod_of_nonneg _ _ _
            (fun s hs ↦ by
              have hs_ge : (s₀ : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hs).1
              have hs_pos : (0 : ℝ) < (s : ℝ) := by
                have : (1 : ℝ) ≤ (s₀ : ℝ) := Nat.one_le_cast.mpr hs₀; linarith
              exact sub_nonneg.mpr ((div_le_one hs_pos).mpr (hc_le.trans hs_ge)))
            (fun s _ ↦ (show 1 - c / (s : ℝ) = -c / (s : ℝ) + 1 by ring) ▸
              Real.add_one_le_exp (-c / (s : ℝ)))
      _ = Real.exp (-c * ∑ s ∈ Finset.Ico s₀ t₂, (1 : ℝ) / (s : ℝ)) := by
          rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hs₀_pos : (0 : ℝ) < s₀ := Nat.cast_pos.mpr hs₀
  have ht₂_pos : (0 : ℝ) < t₂ := Nat.cast_pos.mpr (hs₀.trans hst)
  rw [show Real.exp c * ((s₀ : ℝ) / (t₂ : ℝ)) ^ c =
      Real.exp (-c * (Real.log (t₂ : ℝ) - (Real.log (s₀ : ℝ) + 1))) by
    rw [Real.rpow_def_of_pos (div_pos hs₀_pos ht₂_pos), Real.log_div hs₀_pos.ne' ht₂_pos.ne',
      ← Real.exp_add]; congr 1; ring]
  exact hexp_prod.trans (Real.exp_le_exp.mpr (by nlinarith [harmonic_Ico_ge_sub_log hs₀ hst]))

/-- Product of three step-`s` coordinate indicators. -/
private noncomputable def stepInd3 (s : ℕ) (A₀ A₁ A₂ : Set ℝ) (ω : PAOmega) : ℝ :=
  ({ω' : PAOmega | ω' (s, 0) ∈ A₀}.indicator (fun _ ↦ (1 : ℝ)) ω) *
  ({ω' : PAOmega | ω' (s, 1) ∈ A₁}.indicator (fun _ ↦ (1 : ℝ)) ω) *
  ({ω' : PAOmega | ω' (s, 2) ∈ A₂}.indicator (fun _ ↦ (1 : ℝ)) ω)

private lemma stepInd3_eq_indicator (s : ℕ) (A₀ A₁ A₂ : Set ℝ) :
    stepInd3 s A₀ A₁ A₂ =
      ({ω' : PAOmega | ω' (s, 0) ∈ A₀} ∩ {ω' | ω' (s, 1) ∈ A₁} ∩ {ω' | ω' (s, 2) ∈ A₂}).indicator
        (fun _ ↦ (1 : ℝ)) := by
  ext ω; dsimp only [stepInd3]
  by_cases h0 : ω (s, 0) ∈ A₀ <;> by_cases h1 : ω (s, 1) ∈ A₁ <;>
    by_cases h2 : ω (s, 2) ∈ A₂ <;> simp [h0, h1, h2]

private lemma integrable_stepInd3 (s : ℕ) {A₀ A₁ A₂ : Set ℝ}
    (hA₀ : MeasurableSet A₀) (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) :
    Integrable (stepInd3 s A₀ A₁ A₂) paMeasure := by
  rw [stepInd3_eq_indicator]; exact (integrable_const (1 : ℝ)).indicator
    ((((measurable_pi_apply (s, 0)) hA₀).inter ((measurable_pi_apply (s, 1)) hA₁)).inter
      ((measurable_pi_apply (s, 2)) hA₂))

/-- Helper evaluating a product of three coordinate indicator functions on `Ast`. -/
private lemma setIntegral_step_indicators {s : ℕ} {Ast : Set PAOmega}
    (hAst : MeasurableSet[paFiltration s] Ast)
    {E₀ E₁ E₂ : Set ℝ} (hE₀ : MeasurableSet E₀) (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    ∫ ω in Ast, stepInd3 s E₀ E₁ E₂ ω ∂paMeasure =
      paMeasure.real Ast * unitUniform.real E₀ * unitUniform.real E₁ * unitUniform.real E₂ := by
  have hm : MeasurableSet
      ({ω' : PAOmega | ω' (s, 0) ∈ E₀} ∩ {ω' | ω' (s, 1) ∈ E₁} ∩ {ω' | ω' (s, 2) ∈ E₂}) :=
    (((measurable_pi_apply (s, 0)) hE₀).inter ((measurable_pi_apply (s, 1)) hE₁)).inter
      ((measurable_pi_apply (s, 2)) hE₂)
  rw [stepInd3_eq_indicator, integral_indicator hm, Measure.restrict_restrict hm,
    setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm _ Ast, ← Set.inter_assoc,
    ← Set.inter_assoc]
  exact paMeasure_inter_step_events s hAst hE₀ hE₁ hE₂

private lemma setIntegral_degree_potential_succ_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {s i : ℕ} (hs : 1 ≤ s) (g : ℕ → ℝ) (α : ℝ) (β : ℕ → ℝ)
    {A : Set PAOmega} (hA : MeasurableSet[paFiltration s] A)
    (hdegA : ∀ ω ∈ A, 1 ≤ (paGraph p s ω).degree i)
    (hg_nonneg : ∀ d, 0 ≤ g d)
    (hβ : ∀ ω ∈ A, α / (s : ℝ) ≤
      β ((paGraph p s ω).degree i) * (((paGraph p s ω).degree i : ℝ) / (2 * (s : ℝ))))
    (hg1 : ∀ ω ∈ A, g ((paGraph p s ω).degree i + 1) - g ((paGraph p s ω).degree i) ≤
        -(β ((paGraph p s ω).degree i)) * g ((paGraph p s ω).degree i))
    (hg2 : ∀ ω ∈ A, g ((paGraph p s ω).degree i + 2) - g ((paGraph p s ω).degree i) ≤
        -(2 * β ((paGraph p s ω).degree i)) * g ((paGraph p s ω).degree i)) :
    ∫ ω in A, g ((paGraph p (s + 1) ω).degree i) ∂paMeasure ≤
      (1 - 2 * α * cp p / (s : ℝ)) * ∫ ω in A, g ((paGraph p s ω).degree i) ∂paMeasure := by
  have hle_s : paFiltration s ≤ MeasurableSpace.pi := paFiltration.le s
  obtain ⟨S, hS, hmS⟩ := paState_finite_range p s
  have hpart : ∀ (f : PAOmega → ℝ), Integrable f paMeasure → ∫ ω in A, f ω ∂paMeasure =
      ∑ st ∈ S, ∫ ω in A ∩ {ω' | paState p s ω' = st}, f ω ∂paMeasure := by
    intro f hf
    (conv_lhs =>
      rw [show A = ⋃ st ∈ S, A ∩ {ω' | paState p s ω' = st} by
        ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
        exact ⟨fun h ↦ ⟨paState p s ω, hS ω, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩])
    exact integral_biUnion_finset S (fun st _ ↦ (hle_s _ hA).inter (hle_s _ (hmS st)))
      (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2))
      (fun _ _ ↦ hf.integrableOn)
  rw [hpart _ (integrable_paGraph_comp_real p (s + 1) (fun G ↦ g (G.degree i))),
    hpart _ (integrable_paGraph_comp_real p s (fun G ↦ g (G.degree i))), Finset.mul_sum]
  refine Finset.sum_le_sum fun st _ ↦ ?_
  let Ast := A ∩ {ω' | paState p s ω' = st}
  have hAst_meas : MeasurableSet[paFiltration s] Ast := hA.inter (hmS st)
  rcases Set.eq_empty_or_nonempty Ast with hne_Ast | ⟨ω₀, hω₀⟩
  · simp [Ast, hne_Ast]
  obtain ⟨_, hsum_st, hmem_of_pos⟩ := paState_eq_props hs hω₀.2
  have hi_mem := hmem_of_pos i (by have := hdegA ω₀ hω₀.1; rwa [paGraph_def, hω₀.2] at this)
  have hnew_ne : st.2 + 1 ≠ i := by have := (Finset.mem_Icc.mp hi_mem).2; omega
  let E₀ : Set ℝ := {x | x ≤ p}; let E₁ : Set ℝ := {x | pickByDegree st.1 st.2 s x = i}
  have hE₀m : MeasurableSet E₀ := measurableSet_Iic
  have hE₁m : MeasurableSet E₁ := measurableSet_pickByDegree_eq st.1 st.2 s i
  let f₀ : PAOmega → ℝ := fun _ ↦ g (st.1.degree i)
  let f₁ : PAOmega → ℝ := fun ω ↦ (g (st.1.degree i + 1) - g (st.1.degree i)) *
    (stepInd3 s E₀ E₁ Set.univ ω + stepInd3 s E₀ᶜ E₁ E₁ᶜ ω + stepInd3 s E₀ᶜ E₁ᶜ E₁ ω)
  let f₂ : PAOmega → ℝ := fun ω ↦
    (g (st.1.degree i + 2) - g (st.1.degree i)) * stepInd3 s E₀ᶜ E₁ E₁ ω
  have hdecomp : Set.EqOn (fun ω ↦ g ((paGraph p (s + 1) ω).degree i))
      (fun ω ↦ f₀ ω + f₁ ω + f₂ ω) Ast := by
    intro ω hω; have hdeg := paGraph_degree_succ p hs i ω
    rw [paGraph_def, paNumVertices_def, hω.2] at hdeg
    dsimp only [f₀, f₁, f₂, stepInd3]; rw [hdeg]
    simp only [hnew_ne.symm, ↓reduceIte, E₀, E₁, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Set.mem_univ, Set.indicator_apply]
    by_cases hc : ω (s, 0) ≤ p <;>
      by_cases h1 : pickByDegree st.1 st.2 s (ω (s, 1)) = i <;>
      by_cases h2 : pickByDegree st.1 st.2 s (ω (s, 2)) = i
    all_goals
      have h1i : (i = pickByDegree st.1 st.2 s (ω (s, 1))) =
          (pickByDegree st.1 st.2 s (ω (s, 1)) = i) := propext eq_comm
      have h2i : (i = pickByDegree st.1 st.2 s (ω (s, 2))) =
          (pickByDegree st.1 st.2 s (ω (s, 2)) = i) := propext eq_comm
      simp only [h1i, h2i, hc, h1, h2, not_true, not_false_eq_true, ite_true, ite_false,
        show (1 : ℕ) + 1 = 2 from rfl]
      ring_nf
  let q₁ : ℝ := (st.1.degree i : ℝ) / (2 * (s : ℝ))
  have hE₁_prob : unitUniform.real E₁ = q₁ := unitUniform_pickByDegree hs hsum_st hi_mem
  have hE₁c_prob : unitUniform.real E₁ᶜ = 1 - q₁ := by
    have := measureReal_add_measureReal_compl (μ := unitUniform) hE₁m
    rw [probReal_univ, hE₁_prob] at this; linarith
  have hi01 := integrable_stepInd3 s hE₀m hE₁m MeasurableSet.univ
  have hi02 := integrable_stepInd3 s hE₀m.compl hE₁m hE₁m.compl
  have hi03 := integrable_stepInd3 s hE₀m.compl hE₁m.compl hE₁m
  have hi20 := integrable_stepInd3 s hE₀m.compl hE₁m hE₁m
  rw [setIntegral_congr_fun (hle_s _ hAst_meas) hdecomp,
    integral_add (f := fun ω ↦ f₀ ω + f₁ ω) (g := f₂)
      (((integrable_const _).add (((hi01.add hi02).add hi03).const_mul _)).integrableOn)
      (hi20.const_mul _).integrableOn,
    integral_add (f := f₀) (g := f₁) (integrable_const _).integrableOn
      (((hi01.add hi02).add hi03).const_mul _).integrableOn,
    setIntegral_const, smul_eq_mul,
    show ∫ ω in Ast, f₁ ω ∂paMeasure = (g (st.1.degree i + 1) - g (st.1.degree i)) *
        (paMeasure.real Ast * (p * q₁ + 2 * (1 - p) * q₁ * (1 - q₁))) by
      dsimp only [f₁]
      rw [integral_const_mul,
        integral_add (f := fun ω ↦ stepInd3 s E₀ E₁ Set.univ ω + stepInd3 s E₀ᶜ E₁ E₁ᶜ ω)
          (g := stepInd3 s E₀ᶜ E₁ᶜ E₁) (hi01.add hi02).integrableOn hi03.integrableOn,
        integral_add (f := stepInd3 s E₀ E₁ Set.univ) (g := stepInd3 s E₀ᶜ E₁ E₁ᶜ)
          hi01.integrableOn hi02.integrableOn,
        setIntegral_step_indicators hAst_meas hE₀m hE₁m MeasurableSet.univ,
        setIntegral_step_indicators hAst_meas hE₀m.compl hE₁m hE₁m.compl,
        setIntegral_step_indicators hAst_meas hE₀m.compl hE₁m.compl hE₁m,
        probReal_univ, unitUniform_le_p hp0.le hp1.le,
        show unitUniform.real E₀ᶜ = unitUniform.real {x | ¬ x ≤ p} from rfl,
        unitUniform_gt_p hp0.le hp1.le, hE₁_prob, hE₁c_prob]; ring,
    show ∫ ω in Ast, f₂ ω ∂paMeasure = (g (st.1.degree i + 2) - g (st.1.degree i)) *
        (paMeasure.real Ast * ((1 - p) * q₁ ^ 2)) by
      dsimp only [f₂]; rw [integral_const_mul,
        setIntegral_step_indicators hAst_meas hE₀m.compl hE₁m hE₁m,
        show unitUniform.real E₀ᶜ = unitUniform.real {x | ¬ x ≤ p} from rfl,
        unitUniform_gt_p hp0.le hp1.le, hE₁_prob]; ring,
    setIntegral_congr_fun (hle_s _ hAst_meas)
      (fun _ hω ↦ show g ((paGraph p s _).degree i) = g (st.1.degree i) by
        rw [paGraph_def, hω.2]),
    setIntegral_const, smul_eq_mul]
  have hg1_st : g (st.1.degree i + 1) - g (st.1.degree i) ≤
      -(β (st.1.degree i)) * g (st.1.degree i) := by
    have := hg1 ω₀ hω₀.1; rwa [paGraph_def, hω₀.2] at this
  have hg2_st : g (st.1.degree i + 2) - g (st.1.degree i) ≤
      -(2 * β (st.1.degree i)) * g (st.1.degree i) := by
    have := hg2 ω₀ hω₀.1; rwa [paGraph_def, hω₀.2] at this
  have hβ_st : α / (s : ℝ) ≤ β (st.1.degree i) * q₁ := by
    have := hβ ω₀ hω₀.1; rwa [paGraph_def, hω₀.2] at this
  have hq₁_nonneg : 0 ≤ q₁ := by dsimp only [q₁]; positivity
  have hq₁_le1 : q₁ ≤ 1 := by
    dsimp only [q₁]; rw [div_le_one (by positivity)]
    have hdeg_le := paGraph_degree_le_two_mul p hs i ω₀
    rw [paGraph_def, hω₀.2] at hdeg_le; exact_mod_cast hdeg_le
  have hAst_nonneg : 0 ≤ paMeasure.real Ast := measureReal_nonneg
  have hsum_bound := add_le_add
    (mul_le_mul_of_nonneg_right hg1_st
      (show 0 ≤ paMeasure.real Ast * (p * q₁ + 2 * (1 - p) * q₁ * (1 - q₁)) by
        have hp' : 0 ≤ 1 - p := by linarith
        have hq' : 0 ≤ 1 - q₁ := by linarith
        positivity))
    (mul_le_mul_of_nonneg_right hg2_st
      (show 0 ≤ paMeasure.real Ast * ((1 - p) * q₁ ^ 2) by positivity))
  rw [show (-(β (st.1.degree i)) * g (st.1.degree i)) *
        (paMeasure.real Ast * (p * q₁ + 2 * (1 - p) * q₁ * (1 - q₁))) +
      (-(2 * β (st.1.degree i)) * g (st.1.degree i)) * (paMeasure.real Ast * ((1 - p) * q₁ ^ 2)) =
      -(β (st.1.degree i) * q₁) * (2 * cp p * (paMeasure.real Ast * g (st.1.degree i))) by
    rw [cp_def]; ring] at hsum_bound
  have hcp_pos : 0 < cp p := cp_pos (by linarith : p < 2)
  have hnonneg_fac : 0 ≤ 2 * cp p * (paMeasure.real Ast * g (st.1.degree i)) :=
    mul_nonneg (by positivity) (mul_nonneg hAst_nonneg (hg_nonneg _))
  have hdrift_le := mul_le_mul_of_nonneg_right (neg_le_neg hβ_st) hnonneg_fac
  linarith [show -(α / (s : ℝ)) * (2 * cp p * (paMeasure.real Ast * g (st.1.degree i))) =
    -(2 * α * cp p / (s : ℝ)) * (paMeasure.real Ast * g (st.1.degree i)) by ring]

private lemma prob_degree_lt_via_potential {p : ℝ} {t₁ t₂ i : ℕ} (ht₁ : 1 ≤ t₁) (hst : t₁ ≤ t₂)
    {A : Set PAOmega} (hA : MeasurableSet[paFiltration t₁] A)
    {B : Set PAOmega} (hB : MeasurableSet B) (hBA : B ⊆ A)
    (g : ℕ → ℝ) (c thr : ℝ) (hc_pos : 0 < c) (hc_le : c ≤ (t₁ : ℝ)) (hthr_pos : 0 < thr)
    (hg_nonneg : ∀ d, 0 ≤ g d) (hg_le1 : ∀ ω ∈ A, g ((paGraph p t₁ ω).degree i) ≤ 1)
    (hthr_le : ∀ ω ∈ B, thr ≤ g ((paGraph p t₂ ω).degree i))
    (hstep : ∀ r, t₁ ≤ r → r < t₂ →
      ∫ ω in A, g ((paGraph p (r + 1) ω).degree i) ∂paMeasure ≤
        (1 - c / (r : ℝ)) * ∫ ω in A, g ((paGraph p r ω).degree i) ∂paMeasure) :
    paMeasure.real B ≤ (1 / thr) * Real.exp c * ((t₁ : ℝ) / (t₂ : ℝ)) ^ c := by
  have hprod_aux : ∀ {u : ℕ}, t₁ ≤ u → (∀ r, t₁ ≤ r → r < u →
      ∫ ω in A, g ((paGraph p (r + 1) ω).degree i) ∂paMeasure ≤
        (1 - c / (r : ℝ)) * ∫ ω in A, g ((paGraph p r ω).degree i) ∂paMeasure) →
      ∫ ω in A, g ((paGraph p u ω).degree i) ∂paMeasure ≤
        (∏ s ∈ Finset.Ico t₁ u, (1 - c / (s : ℝ))) *
          ∫ ω in A, g ((paGraph p t₁ ω).degree i) ∂paMeasure := by
    intro u hu; induction hu with
    | refl => intro _; simp
    | @step r hr ih =>
      intro hst_r
      have hr_ge : (t₁ : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (Nat.cast_pos.mpr ht₁) hr_ge
      have hfac : 0 ≤ 1 - c / (r : ℝ) := by
        have : c / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (hc_le.trans hr_ge); linarith
      rw [Finset.prod_Ico_succ_top hr]
      exact (hst_r r hr (Nat.lt_succ_self r)).trans ((mul_le_mul_of_nonneg_left
        (ih fun q hq1 hq2 ↦ hst_r q hq1 (Nat.lt_succ_of_lt hq2)) hfac).trans_eq (by ring))
  have hprod := hprod_aux hst hstep
  have hinit_le : ∫ ω in A, g ((paGraph p t₁ ω).degree i) ∂paMeasure ≤ 1 := by
    have hle1 := setIntegral_mono_on
      (integrable_paGraph_comp_real p t₁ (fun G ↦ g (G.degree i))).integrableOn
      (integrable_const (1 : ℝ)).integrableOn (paFiltration.le t₁ _ hA) hg_le1
    rw [setIntegral_const, smul_eq_mul, mul_one] at hle1
    exact hle1.trans ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hprod_nonneg : 0 ≤ ∏ s ∈ Finset.Ico t₁ t₂, (1 - c / (s : ℝ)) :=
    Finset.prod_nonneg fun s hs ↦ by
      have hs_ge : (t₁ : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hs).1
      have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (Nat.cast_pos.mpr ht₁) hs_ge
      have : c / (s : ℝ) ≤ 1 := (div_le_one hs_pos).mpr (hc_le.trans hs_ge); linarith
  have hint_t₂ : ∫ ω in A, g ((paGraph p t₂ ω).degree i) ∂paMeasure ≤
      Real.exp c * ((t₁ : ℝ) / (t₂ : ℝ)) ^ c :=
    hprod.trans ((mul_le_mul_of_nonneg_left hinit_le hprod_nonneg).trans
      (by rw [mul_one]; exact prod_one_sub_div_Ico_le ht₁ hst hc_pos hc_le))
  have hint2 := integrable_paGraph_comp_real p t₂ (fun G ↦ g (G.degree i))
  have hmarkov : thr * paMeasure.real B ≤ ∫ ω in A, g ((paGraph p t₂ ω).degree i) ∂paMeasure := by
    have h1 := setIntegral_mono_on (integrable_const thr).integrableOn hint2.integrableOn hB hthr_le
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1.trans (setIntegral_mono_set hint2.integrableOn (ae_of_all _ fun ω ↦ hg_nonneg _)
      (Eventually.of_forall hBA))
  have hmul := mul_le_mul_of_nonneg_left (hmarkov.trans hint_t₂) (by positivity : 0 ≤ 1 / thr)
  rw [show (1 / thr) * (thr * paMeasure.real B) = paMeasure.real B by field_simp [hthr_pos.ne']]
    at hmul
  linarith [show (1 / thr) * (Real.exp c * ((t₁ : ℝ) / (t₂ : ℝ)) ^ c) =
    (1 / thr) * Real.exp c * ((t₁ : ℝ) / (t₂ : ℝ)) ^ c by ring]

private lemma prob_degree_lt_const_le_exp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {s₀ t₁ i M : ℕ} (hs₀ : 1 ≤ s₀) (hst : s₀ ≤ t₁)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ (1 / 8) * cp p) :
    paMeasure.real {ω | i ∈ Finset.Icc 1 (paNumVertices p s₀ ω) ∧
        (paGraph p t₁ ω).degree i < M} ≤
      (2 : ℝ) ^ M * Real.exp c₀ * ((s₀ : ℝ) / (t₁ : ℝ)) ^ c₀ := by
  let A : Set PAOmega := {ω | i ∈ Finset.Icc 1 (paNumVertices p s₀ ω)}
  have hA_meas : MeasurableSet[paFiltration s₀] A := by
    simpa [A, paNumVertices_def] using
      measurableSet_paState_pred p s₀ (fun st ↦ i ∈ Finset.Icc 1 st.2)
  have hdegA : ∀ ω ∈ A, 1 ≤ (paGraph p s₀ ω).degree i := fun ω hω ↦
    paGraph_degree_pos_of_mem p hs₀ ω (Set.mem_Icc.mpr (Finset.mem_Icc.mp hω))
  have hB_meas : MeasurableSet {ω : PAOmega | i ∈ Finset.Icc 1 (paNumVertices p s₀ ω) ∧
      (paGraph p t₁ ω).degree i < M} :=
    (paFiltration.le s₀ _ hA_meas).inter (measurableSet_paGraph_top p t₁ (fun G ↦ G.degree i < M))
  have hcp_pos : 0 < cp p := cp_pos (by linarith : p < 2)
  have hc₀_le_s₀ : c₀ ≤ (s₀ : ℝ) :=
    (hc₀_le.trans (by linarith [cp_le_one hp0.le])).trans (Nat.one_le_cast.mpr hs₀)
  let thr : ℝ := (1 / 2 : ℝ) ^ M
  have hthr_inv : 1 / thr = (2 : ℝ) ^ M := by dsimp only [thr]; rw [one_div_pow, one_div_one_div]
  rw [← hthr_inv]
  let g : ℕ → ℝ := fun d ↦ if d < M then (1 / 2 : ℝ) ^ d else 0
  have hg_nn : ∀ d, 0 ≤ g d := fun d ↦ by dsimp only [g]; split_ifs <;> positivity
  refine prob_degree_lt_via_potential hs₀ hst hA_meas hB_meas (fun _ h ↦ h.1)
    g c₀ thr hc₀_pos hc₀_le_s₀ (by dsimp only [thr]; positivity) hg_nn
    (fun ω _ ↦ by dsimp only [g]; split_ifs
                  · exact pow_le_one₀ (by positivity) (by norm_num)
                  · exact zero_le_one)
    (fun ω hω ↦ by
      have hlt : (paGraph p t₁ ω).degree i < M := hω.2
      dsimp only [g, thr]; split_ifs with h
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
      · exact absurd hlt h)
    (fun r hr _ ↦ ?_)
  have hr1 : 1 ≤ r := hs₀.trans hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hdegr : ∀ ω ∈ A, 1 ≤ (paGraph p r ω).degree i := fun ω hω ↦
    (hdegA ω hω).trans (paGraph_degree_mono p hs₀ hr i ω)
  rw [show 1 - c₀ / (r : ℝ) = 1 - 2 * (c₀ / (2 * cp p)) * cp p / (r : ℝ) by
    field_simp [hcp_pos.ne', hr_pos.ne']]
  have hstep_a : ∀ (a : ℕ) (ω : PAOmega), 1 ≤ a → a ≤ 2 →
      g ((paGraph p r ω).degree i + a) - g ((paGraph p r ω).degree i) ≤
        -((a : ℝ) * (1 / 4 : ℝ)) * g ((paGraph p r ω).degree i) := by
    intro a ω ha1 ha2
    by_cases hM_le : M ≤ (paGraph p r ω).degree i
    · have h1 : ¬ (paGraph p r ω).degree i < M := not_lt.mpr hM_le
      have h2 : ¬ (paGraph p r ω).degree i + a < M := not_lt.mpr (by omega)
      dsimp only [g]; simp only [h2, h1, ↓reduceIte, sub_self, mul_zero, le_refl]
    · have hd_lt : (paGraph p r ω).degree i < M := not_le.mp hM_le
      have hga_le : g ((paGraph p r ω).degree i + a) ≤
          (1 / 2 : ℝ) ^ ((paGraph p r ω).degree i + 1) := by
        dsimp only [g]; split_ifs
        · exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        · positivity
      have hgd_eq : g ((paGraph p r ω).degree i) = (1 / 2 : ℝ) ^ (paGraph p r ω).degree i := by
        dsimp only [g]; simp only [hd_lt, ↓reduceIte]
      have hdiff : g ((paGraph p r ω).degree i + a) - g ((paGraph p r ω).degree i) ≤
          -(1 / 2 : ℝ) * g ((paGraph p r ω).degree i) := by
        rw [hgd_eq] at *; rw [pow_succ] at hga_le; linarith
      have ha_le : (a : ℝ) ≤ 2 := by exact_mod_cast ha2
      have hgd_nn : 0 ≤ g ((paGraph p r ω).degree i) := hg_nn _
      exact hdiff.trans (mul_le_mul_of_nonneg_right (by linarith) hgd_nn)
  refine setIntegral_degree_potential_succ_le hp0 hp1 hr1 g (c₀ / (2 * cp p)) (fun _ ↦ 1 / 4)
    (paFiltration.mono hr _ hA_meas) hdegr hg_nn (fun ω hω ↦ ?_)
    (fun ω _ ↦ by simpa using hstep_a 1 ω le_rfl (by omega))
    (fun ω _ ↦ by simpa [Nat.cast_ofNat] using hstep_a 2 ω (by omega) le_rfl)
  have hd_ge1 : (1 : ℝ) ≤ ((paGraph p r ω).degree i : ℝ) := by exact_mod_cast hdegr ω hω
  have hα_le : c₀ / (2 * cp p) ≤ 1 / 16 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [div_le_iff₀ hr_pos]
  have h1 : (1 / 4 : ℝ) * (((paGraph p r ω).degree i : ℝ) / (2 * (r : ℝ))) * (r : ℝ) =
      ((paGraph p r ω).degree i : ℝ) / 8 := by field_simp [hr_pos.ne']; norm_num
  linarith

private lemma prob_degree_lt_of_ge_const_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {θ K M t₁ t₂ i : ℕ} (hθ : 1 ≤ θ) (ht₁ : 1 ≤ t₁) (hst : t₁ ≤ t₂) (hM : 1 ≤ M)
    {δ D : ℝ} (hδ : 0 < δ) (hδ_lt : δ < 1 / 2)
    (hM_ge : 4 * (K : ℝ) / δ ≤ (M : ℝ))
    (hMK_large : 16 * ((θ : ℝ) + (θ : ℝ) ^ 2) / ((θ : ℝ) * δ) ≤ (M : ℝ) + (K : ℝ))
    (hK_ge2 : 2 ≤ K) (ht₁_large : (θ : ℝ) * (1 - δ / 2) * cp p ≤ (t₁ : ℝ))
    (hD_pos : 0 < D) (hKD : (K : ℝ) ≤ D) :
    paMeasure.real {ω | M ≤ (paGraph p t₁ ω).degree i ∧ ((paGraph p t₂ ω).degree i : ℝ) < D} ≤
      (2 * D) ^ θ * Real.exp ((θ : ℝ) * (1 - δ / 2) * cp p) *
        ((t₁ : ℝ) / (t₂ : ℝ)) ^ ((θ : ℝ) * (1 - δ / 2) * cp p) := by
  let A : Set PAOmega := {ω | M ≤ (paGraph p t₁ ω).degree i}
  have hA_meas : MeasurableSet[paFiltration t₁] A := by
    simpa [A, paGraph_def] using measurableSet_paState_pred p t₁ (fun st ↦ M ≤ st.1.degree i)
  have hB_meas : MeasurableSet {ω : PAOmega | M ≤ (paGraph p t₁ ω).degree i ∧
      ((paGraph p t₂ ω).degree i : ℝ) < D} :=
    (paFiltration.le t₁ _ hA_meas).inter
      (measurableSet_paGraph_top p t₂ (fun G ↦ (G.degree i : ℝ) < D))
  have hcp_pos : 0 < cp p := cp_pos (by linarith : p < 2)
  have hδ2_pos : 0 < 1 - δ / 2 := by linarith
  have hδ4_pos : 0 < 1 - δ / 4 := by linarith
  let α : ℝ := ((θ : ℝ) / 2) * (1 - δ / 2); let c : ℝ := 2 * α * cp p
  let thr : ℝ := 1 / (2 * D) ^ θ
  rw [← show 1 / thr = (2 * D) ^ θ by dsimp only [thr]; rw [one_div_one_div],
    show (θ : ℝ) * (1 - δ / 2) * cp p = c by dsimp only [c, α]; ring]
  let g : ℕ → ℝ := fun d ↦ powInv θ (d + K)
  have hg_nn : ∀ d, 0 ≤ g d := fun d ↦ by dsimp only [g, powInv]; positivity
  refine prob_degree_lt_via_potential ht₁ hst hA_meas hB_meas (fun _ h ↦ h.1)
    g c thr (by dsimp only [c, α]; positivity)
    (by dsimp only [c, α]; linarith) (by dsimp only [thr]; positivity) hg_nn
    (fun ω _ ↦ div_le_one_of_le₀
      (one_le_pow₀ (by have h1 : 1 ≤ (paGraph p t₁ ω).degree i + K := by omega
                       exact_mod_cast h1)) (pow_nonneg (Nat.cast_nonneg _) θ))
    (fun ω hω ↦ one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.mpr (by omega)) θ)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith [hω.2, hKD]) θ))
    (fun r hr _ ↦ ?_)
  have hr1 : 1 ≤ r := ht₁.trans hr
  have hdegr : ∀ ω ∈ A, 1 ≤ (paGraph p r ω).degree i := fun ω hω ↦
    hM.trans (hω.trans (paGraph_degree_mono p ht₁ hr i ω))
  have hdrift : ∀ (a : ℕ) (ω : PAOmega), ω ∈ A → 1 ≤ a → a ≤ 2 →
      g ((paGraph p r ω).degree i + a) - g ((paGraph p r ω).degree i) ≤
        -((a : ℝ) * (2 * α / ((paGraph p r ω).degree i : ℝ))) * g ((paGraph p r ω).degree i) := by
    intro a ω hω ha1 ha2
    have hdM : (M : ℝ) ≤ ((paGraph p r ω).degree i : ℝ) :=
      Nat.cast_le.mpr (hω.trans (paGraph_degree_mono p ht₁ hr i ω))
    have hstepa := powInv_step_le hθ ha1 ha2 hδ
      (by omega : 2 ≤ (paGraph p r ω).degree i + K) (by push_cast; linarith)
    dsimp only [g]; rw [Nat.add_right_comm]
    refine hstepa.trans (mul_le_mul_of_nonneg_right ?_ (hg_nn _))
    push_cast; generalize ((paGraph p r ω).degree i : ℝ) = d at hdM ⊢
    have hd_pos : 0 < d := lt_of_lt_of_le (Nat.cast_pos.mpr hM) hdM
    have hratio : (1 - δ / 4) * (d + (K : ℝ)) ≤ d := by
      have h1 : 4 * (K : ℝ) ≤ (M : ℝ) * δ := (div_le_iff₀ hδ).mp hM_ge; nlinarith
    have hsq : 1 - δ / 2 ≤ (1 - δ / 4) ^ 2 := by nlinarith [sq_nonneg (δ / 4)]
    have hratio2 : (1 - δ / 4) ^ 2 * (d + (K : ℝ)) ≤ (1 - δ / 4) * d := by
      nlinarith [mul_le_mul_of_nonneg_left hratio hδ4_pos.le]
    have h2 : (1 - δ / 2) * (d + (K : ℝ)) ≤ (1 - δ / 4) * d := by
      nlinarith [Nat.cast_nonneg (α := ℝ) K]
    have h3 : (a : ℝ) * (2 * α) * (d + (K : ℝ)) ≤ (a : ℝ) * (θ : ℝ) * (1 - δ / 4) * d := by
      dsimp only [α]; nlinarith [show 0 ≤ (a : ℝ) * (θ : ℝ) by positivity]
    have h4 : (a : ℝ) * (2 * α) / d ≤ (a : ℝ) * (θ : ℝ) * (1 - δ / 4) / (d + (K : ℝ)) := by
      rw [div_le_div_iff₀ hd_pos (by linarith [Nat.cast_nonneg (α := ℝ) K])]; exact h3
    linarith [show (a : ℝ) * (2 * α / d) = (a : ℝ) * (2 * α) / d by ring]
  rw [show 1 - c / (r : ℝ) = 1 - 2 * α * cp p / (r : ℝ) by dsimp only [c]]
  refine setIntegral_degree_potential_succ_le hp0 hp1 hr1 g α
    (fun d ↦ 2 * α / (d : ℝ)) (paFiltration.mono hr _ hA_meas) hdegr hg_nn (fun ω hω ↦ ?_)
    (fun ω hω ↦ by
      have h := hdrift 1 ω hω le_rfl (by omega); push_cast at h
      simpa [Nat.add_assoc, Nat.add_comm 1 K] using h)
    (fun ω hω ↦ by
      have h := hdrift 2 ω hω (by omega) le_rfl; push_cast at h
      simpa [Nat.add_assoc, Nat.add_comm 2 K] using h)
  have hd_pos : (0 : ℝ) < ((paGraph p r ω).degree i : ℝ) := Nat.cast_pos.mpr (hdegr ω hω)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  exact le_of_eq (by field_simp [hd_pos.ne', hr_pos.ne'])

/-! ### Edge-Step Connection Between High-Degree Vertices -/

/-- Event that vertices `i` and `j` maintain degree `≥ D` throughout `[t₂, t₂ + n)` while
remaining non-adjacent in `underlyingSimpleGraph (paGraph p (t₂ + n) ω)`. -/
private def noEdgePrefixEvent (p : ℝ) (t₂ i j : ℕ) (D : ℝ) (n : ℕ) : Set PAOmega :=
  {ω | (∀ s ∈ Finset.Ico t₂ (t₂ + n),
          D ≤ ((paGraph p s ω).degree i : ℝ) ∧ D ≤ ((paGraph p s ω).degree j : ℝ)) ∧
       ¬ (underlyingSimpleGraph (paGraph p (t₂ + n) ω)).Adj i j}

private lemma measurableSet_noEdgePrefixEvent (p : ℝ) (t₂ i j : ℕ) (D : ℝ) (n : ℕ) :
    MeasurableSet[paFiltration (t₂ + n)] (noEdgePrefixEvent p t₂ i j D n) := by
  rw [show noEdgePrefixEvent p t₂ i j D n =
      (⋂ s ∈ Finset.Ico t₂ (t₂ + n),
        {ω : PAOmega | D ≤ ((paGraph p s ω).degree i : ℝ) ∧
          D ≤ ((paGraph p s ω).degree j : ℝ)}) ∩
      {ω : PAOmega | ¬ (underlyingSimpleGraph (paGraph p (t₂ + n) ω)).Adj i j} by
    ext ω; simp [noEdgePrefixEvent]]
  have hm_s : ∀ s : ℕ, MeasurableSet[paFiltration s]
      {ω : PAOmega | D ≤ ((paGraph p s ω).degree i : ℝ) ∧ D ≤ ((paGraph p s ω).degree j : ℝ)} :=
    fun s ↦ by
      simpa [paGraph_def] using measurableSet_paState_pred p s
        (fun st ↦ D ≤ (st.1.degree i : ℝ) ∧ D ≤ (st.1.degree j : ℝ))
  refine (Finset.measurableSet_biInter _ fun s hs ↦
    paFiltration.mono (Finset.mem_Ico.mp hs).2.le _ (hm_s s)).inter ?_
  simpa [paGraph_def] using
    measurableSet_paState_pred p (t₂ + n) (fun st ↦ ¬ (underlyingSimpleGraph st.1).Adj i j)

private lemma prob_noEdgePrefixEvent_succ_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {t₂ t i j n : ℕ} (ht₂ : 1 ≤ t₂) (hnt : t₂ + n < t) (hij : i ≠ j)
    {D : ℝ} (hD1 : 1 ≤ D) (hDt : D ≤ (t : ℝ)) :
    paMeasure.real (noEdgePrefixEvent p t₂ i j D (n + 1)) ≤
      (1 - (1 - p) * D ^ 2 / (2 * (t : ℝ) ^ 2)) *
        paMeasure.real (noEdgePrefixEvent p t₂ i j D n) := by
  let s : ℕ := t₂ + n; have hs1 : 1 ≤ s := by dsimp only [s]; omega
  let F' : Set PAOmega := noEdgePrefixEvent p t₂ i j D n ∩
    {ω : PAOmega | D ≤ ((paGraph p s ω).degree i : ℝ) ∧ D ≤ ((paGraph p s ω).degree j : ℝ)}
  have hF'_meas : MeasurableSet[paFiltration s] F' :=
    (measurableSet_noEdgePrefixEvent p t₂ i j D n).inter (by
      simpa [paGraph_def] using measurableSet_paState_pred p s
        (fun st ↦ D ≤ (st.1.degree i : ℝ) ∧ D ≤ (st.1.degree j : ℝ)))
  let E_edge : Set PAOmega := {ω : PAOmega | ¬ ω (s, 0) ≤ p} ∩
    (({ω : PAOmega | pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, 1)) = i} ∩
      {ω : PAOmega | pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, 2)) = j}) ∪
     ({ω : PAOmega | pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, 1)) = j} ∩
      {ω : PAOmega | pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, 2)) = i}))
  have hE_meas : MeasurableSet E_edge :=
    ((measurable_pi_apply (s, 0)) measurableSet_Iic.compl).inter
      ((((measurable_pickByDegree_step p s 1) (MeasurableSet.of_discrete (s := {i}))).inter
        ((measurable_pickByDegree_step p s 2) (MeasurableSet.of_discrete (s := {j})))).union
       (((measurable_pickByDegree_step p s 1) (MeasurableSet.of_discrete (s := {j}))).inter
        ((measurable_pickByDegree_step p s 2) (MeasurableSet.of_discrete (s := {i})))))
  have hsucc_sub : noEdgePrefixEvent p t₂ i j D (n + 1) ⊆ F' \ E_edge := by
    intro ω hω; simp only [noEdgePrefixEvent, Set.mem_ofPred_eq] at hω
    rw [show t₂ + (n + 1) = s + 1 by dsimp only [s]; omega] at hω; dsimp only [s] at *
    exact ⟨⟨⟨fun r hr ↦ hω.1 r (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hr).1, by have := (Finset.mem_Ico.mp hr).2; omega⟩), fun hadj ↦ hω.2
        (underlyingSimpleGraph_adj_mono p hs1 (Nat.le_succ s) ω hadj)⟩,
      hω.1 (t₂ + n) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)⟩, fun hedge ↦ hω.2
        (underlyingSimpleGraph_adj_succ_of_edgeStep p hs1 hij ω hedge.1 hedge.2)⟩
  obtain ⟨S, hS, hmS⟩ := paState_finite_range p s
  have hpart : ∀ (B : Set PAOmega), MeasurableSet B →
      paMeasure.real B = ∑ st ∈ S, paMeasure.real (B ∩ {ω' | paState p s ω' = st}) := by
    intro B hB
    (conv_lhs =>
      rw [show B = ⋃ st ∈ S, B ∩ {ω' | paState p s ω' = st} by
        ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
        exact ⟨fun h ↦ ⟨paState p s ω, hS ω, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩])
    exact measureReal_biUnion_finset
      (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2))
      (fun st _ ↦ hB.inter (paFiltration.le s _ (hmS st)))
  let q : ℝ := (1 - p) * D ^ 2 / (2 * (t : ℝ) ^ 2)
  have hstep_st : ∀ st ∈ S, paMeasure.real ((F' \ E_edge) ∩ {ω' | paState p s ω' = st}) ≤
      (1 - q) * paMeasure.real (F' ∩ {ω' | paState p s ω' = st}) := by
    intro st _; let Fst := F' ∩ {ω' | paState p s ω' = st}
    have hFst_meas : MeasurableSet[paFiltration s] Fst := hF'_meas.inter (hmS st)
    have hdiff_eq : (F' \ E_edge) ∩ {ω' | paState p s ω' = st} = Fst \ E_edge := by
      ext ω; simp only [Fst, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    rcases Set.eq_empty_or_nonempty Fst with hne | ⟨ω₀, hω₀⟩
    · change paMeasure.real ((F' \ E_edge) ∩ {ω' | paState p s ω' = st}) ≤
          (1 - q) * paMeasure.real Fst
      rw [hdiff_eq, hne, Set.empty_sdiff, measureReal_empty, mul_zero]
    obtain ⟨_, hsum_st, hmem_of_pos⟩ := paState_eq_props hs1 hω₀.2
    have hdi_ge : D ≤ (st.1.degree i : ℝ) := by have := hω₀.1.2.1; rwa [paGraph_def, hω₀.2] at this
    have hdj_ge : D ≤ (st.1.degree j : ℝ) := by have := hω₀.1.2.2; rwa [paGraph_def, hω₀.2] at this
    have hi_mem := hmem_of_pos i (by exact_mod_cast (hD1.trans hdi_ge))
    have hj_mem := hmem_of_pos j (by exact_mod_cast (hD1.trans hdj_ge))
    let E₀ : Set ℝ := {x | ¬ x ≤ p}; let Ei : Set ℝ := {x | pickByDegree st.1 st.2 s x = i}
    let Ej : Set ℝ := {x | pickByDegree st.1 st.2 s x = j}
    let P₁ : Set PAOmega := Fst ∩ {ω | ω (s, 0) ∈ E₀} ∩ {ω | ω (s, 1) ∈ Ei} ∩ {ω | ω (s, 2) ∈ Ej}
    let P₂ : Set PAOmega := Fst ∩ {ω | ω (s, 0) ∈ E₀} ∩ {ω | ω (s, 1) ∈ Ej} ∩ {ω | ω (s, 2) ∈ Ei}
    have hP₂_meas : MeasurableSet P₂ :=
      (((paFiltration.le s _ hFst_meas).inter ((measurable_pi_apply (s, 0))
        measurableSet_Iic.compl)).inter
        ((measurable_pi_apply (s, 1)) (measurableSet_pickByDegree_eq st.1 st.2 s j))).inter
        ((measurable_pi_apply (s, 2)) (measurableSet_pickByDegree_eq st.1 st.2 s i))
    have hP_eq : Fst ∩ E_edge = P₁ ∪ P₂ := by
      ext ω
      simp only [P₁, P₂, Fst, E_edge, E₀, Ei, Ej, Set.mem_inter_iff, Set.mem_union,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hF', hst⟩, h0, h12⟩
        rw [paGraph_def, hst, paNumVertices_def, hst] at h12; tauto
      · rintro (⟨⟨⟨⟨hF', hst⟩, h0⟩, h1⟩, h2⟩ | ⟨⟨⟨⟨hF', hst⟩, h0⟩, h1⟩, h2⟩)
        · rw [paGraph_def, hst, paNumVertices_def, hst]; tauto
        · rw [paGraph_def, hst, paNumVertices_def, hst]; tauto
    have hPE_ge : q * paMeasure.real Fst ≤ paMeasure.real (Fst ∩ E_edge) := by
      rw [hP_eq, measureReal_union (Set.disjoint_left.mpr fun ω hω1 hω2 ↦ by
          simp only [P₁, P₂, Ei, Ej, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω1 hω2
          exact hij (hω1.1.2.symm.trans hω2.1.2)) hP₂_meas
          (measure_ne_top paMeasure _) (measure_ne_top paMeasure _)]
      dsimp only [P₁, P₂, Ei, Ej]
      have hE₀m : MeasurableSet E₀ := measurableSet_Iic.compl
      rw [paMeasure_inter_step_events s hFst_meas hE₀m
          (measurableSet_pickByDegree_eq st.1 st.2 s i)
          (measurableSet_pickByDegree_eq st.1 st.2 s j),
        paMeasure_inter_step_events s hFst_meas hE₀m
          (measurableSet_pickByDegree_eq st.1 st.2 s j)
          (measurableSet_pickByDegree_eq st.1 st.2 s i),
        (unitUniform_gt_p hp0.le hp1.le : unitUniform.real E₀ = 1 - p),
        unitUniform_pickByDegree hs1 hsum_st hi_mem,
        unitUniform_pickByDegree hs1 hsum_st hj_mem]
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
      have hst_le : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hnt.le
      have hprod_ge : D ^ 2 / (2 * (t : ℝ) ^ 2) ≤
          2 * ((st.1.degree i : ℝ) / (2 * (s : ℝ))) * ((st.1.degree j : ℝ) / (2 * (s : ℝ))) := by
        have h1 : D ^ 2 / (2 * (t : ℝ) ^ 2) ≤ D ^ 2 / (2 * (s : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        have h2 : D ^ 2 / (2 * (s : ℝ) ^ 2) ≤
            ((st.1.degree i : ℝ) * (st.1.degree j : ℝ)) / (2 * (s : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        have h3 : 2 * ((st.1.degree i : ℝ) / (2 * (s : ℝ))) *
            ((st.1.degree j : ℝ) / (2 * (s : ℝ))) =
            ((st.1.degree i : ℝ) * (st.1.degree j : ℝ)) / (2 * (s : ℝ) ^ 2) := by
          field_simp [hs_pos.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_left hprod_ge
        (mul_nonneg (measureReal_nonneg (μ := paMeasure) (s := Fst)) (by linarith : 0 ≤ 1 - p))
      dsimp only [q]; linarith [show paMeasure.real Fst * (1 - p) *
        ((st.1.degree i : ℝ) / (2 * (s : ℝ))) * ((st.1.degree j : ℝ) / (2 * (s : ℝ))) +
        paMeasure.real Fst * (1 - p) * ((st.1.degree j : ℝ) / (2 * (s : ℝ))) *
        ((st.1.degree i : ℝ) / (2 * (s : ℝ))) = (paMeasure.real Fst * (1 - p)) *
        (2 * ((st.1.degree i : ℝ) / (2 * (s : ℝ))) * ((st.1.degree j : ℝ) / (2 * (s : ℝ)))) by ring,
        show (1 - p) * D ^ 2 / (2 * (t : ℝ) ^ 2) * paMeasure.real Fst =
        (paMeasure.real Fst * (1 - p)) * (D ^ 2 / (2 * (t : ℝ) ^ 2)) by ring]
    have hsplit_Fst := measureReal_union (μ := paMeasure) disjoint_sdiff_inter
      ((paFiltration.le s _ hFst_meas).inter hE_meas) (measure_ne_top _ _) (measure_ne_top _ _)
    rw [Set.sdiff_union_inter] at hsplit_Fst; rw [hdiff_eq]; linarith
  calc paMeasure.real (noEdgePrefixEvent p t₂ i j D (n + 1))
      ≤ paMeasure.real (F' \ E_edge) := measureReal_mono hsucc_sub
    _ ≤ ∑ st ∈ S, (1 - q) * paMeasure.real (F' ∩ {ω' | paState p s ω' = st}) :=
        (hpart _ ((paFiltration.le s _ hF'_meas).diff hE_meas)).trans_le
          (Finset.sum_le_sum hstep_st)
    _ ≤ (1 - q) * paMeasure.real (noEdgePrefixEvent p t₂ i j D n) := by
        have hq_le1 : q ≤ 1 := by
          dsimp only [q]; have : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
          rw [div_le_one (by positivity)]; nlinarith
        rw [← Finset.mul_sum, ← hpart _ (paFiltration.le s _ hF'_meas)]
        exact mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left) (by linarith)

private lemma prob_noEdge_at_time_le_exp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {t₂ t i j : ℕ} (ht₂ : 1 ≤ t₂) (ht₂t : t₂ ≤ t) (hij : i ≠ j)
    {D : ℝ} (hD1 : 1 ≤ D) (hDt : D ≤ (t : ℝ)) :
    paMeasure.real {ω | (∀ s ∈ Finset.Ico t₂ t,
      D ≤ ((paGraph p s ω).degree i : ℝ) ∧ D ≤ ((paGraph p s ω).degree j : ℝ)) ∧
      ¬ (underlyingSimpleGraph (paGraph p t ω)).Adj i j} ≤
      Real.exp (-((1 - p) * D ^ 2 / (2 * (t : ℝ) ^ 2)) * ((t - t₂ : ℕ) : ℝ)) := by
  let q : ℝ := (1 - p) * D ^ 2 / (2 * (t : ℝ) ^ 2)
  have hq_le1 : q ≤ 1 := by
    dsimp only [q]; have : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    rw [div_le_one (by positivity)]; nlinarith
  have hpow : ∀ n : ℕ, t₂ + n ≤ t →
      paMeasure.real (noEdgePrefixEvent p t₂ i j D n) ≤ (1 - q) ^ n := by
    intro n hn; induction n with
    | zero =>
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (probReal_univ.trans (pow_zero _).symm)
    | @succ m ih =>
      exact (prob_noEdgePrefixEvent_succ_le hp0 hp1 ht₂ (by omega) hij hD1 hDt).trans
        ((mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans_eq (by ring))
  rw [show {ω : PAOmega | (∀ s ∈ Finset.Ico t₂ t, D ≤ ((paGraph p s ω).degree i : ℝ) ∧
      D ≤ ((paGraph p s ω).degree j : ℝ)) ∧ ¬ (underlyingSimpleGraph (paGraph p t ω)).Adj i j} =
      noEdgePrefixEvent p t₂ i j D (t - t₂) by
    dsimp only [noEdgePrefixEvent]; rw [Nat.add_sub_of_le ht₂t]]
  exact (hpow (t - t₂) (by omega)).trans ((pow_le_pow_left₀ (by linarith : 0 ≤ 1 - q)
    (by have := Real.add_one_le_exp (-q); linarith) _).trans_eq
    (by rw [← Real.exp_nat_mul]; dsimp only [q]; ring_nf))

/-! ### Main Theorem: High-Probability Clique Lower Bound (`[ARS17]` Theorem 1) -/

private lemma markov_filter_card_le {F : Finset ℕ} {E : ℕ → Set PAOmega}
    (hE : ∀ i, MeasurableSet (E i)) {m : ℕ} (hm : 1 ≤ m) {A : Set PAOmega}
    (hA : A ⊆ {ω | m ≤ ∑ i ∈ F, (E i).indicator (fun _ ↦ (1 : ℕ)) ω}) (hAm : MeasurableSet A) :
    paMeasure.real A ≤ (1 / (m : ℝ)) * ∑ i ∈ F, paMeasure.real (E i) := by
  classical
  have hsum : ∀ (G : Finset ℕ),
      Integrable (fun ω ↦ ∑ i ∈ G, (E i).indicator (fun _ ↦ (1 : ℝ)) ω) paMeasure ∧
      ∫ ω, (∑ i ∈ G, (E i).indicator (fun _ ↦ (1 : ℝ)) ω) ∂paMeasure =
        ∑ i ∈ G, paMeasure.real (E i) := by
    intro G; induction G using Finset.induction_on with
    | empty => simp
    | @insert a G ha ih =>
      have hi_a : Integrable (fun ω ↦ (E a).indicator (fun _ ↦ (1 : ℝ)) ω) paMeasure :=
        (integrable_const (1 : ℝ)).indicator (hE a)
      simp only [Finset.sum_insert ha]; refine ⟨hi_a.add ih.1, ?_⟩
      rw [integral_add hi_a ih.1, ih.2, integral_indicator (hE a),
        setIntegral_const, smul_eq_mul, mul_one]
  have h1 := setIntegral_mono_on (integrable_const (m : ℝ)).integrableOn (hsum F).1.integrableOn
    hAm fun ω hω ↦ by simpa only [Nat.cast_sum, Set.indicator_apply, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero] using (Nat.cast_le.mpr (hA hω) : (m : ℝ) ≤ _)
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
  have h2 := (h1.trans (setIntegral_le_integral (hsum F).1
    (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))).trans_eq (hsum F).2
  have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (m : ℝ))
  rwa [← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega : m ≠ 0)), one_mul] at hmul

private lemma cliqueLower_good_compl_subset (p : ℝ) {t : ℕ} (ht12 : 12 ≤ t)
    (α₁ γ₁ δ : ℝ) (M : ℕ) (_ht₁_le : Nat.ceil ((t : ℝ) ^ (α₁ + δ)) ≤ t / 2) :
    let m_req := Nat.ceil ((t : ℝ) ^ α₁); let k := 2 * m_req
    let s₀ := Nat.ceil ((8 / p) * (t : ℝ) ^ α₁); let t₁ := Nat.ceil ((t : ℝ) ^ (α₁ + δ))
    let D := (t : ℝ) ^ γ₁
    {ω : PAOmega | (t : ℝ) ^ α₁ ≤ (omega (paGraph p t ω) : ℝ)}ᶜ ⊆
      ({ω | paNumVertices p s₀ ω < k} ∪
       {ω | k ≤ paNumVertices p s₀ ω ∧
            m_req ≤ ∑ i ∈ Finset.Icc 1 k,
              ({ω' : PAOmega |
                (i ∈ Finset.Icc 1 (paNumVertices p s₀ ω') ∧ (paGraph p t₁ ω').degree i < M) ∨
                (M ≤ (paGraph p t₁ ω').degree i ∧
                 ((paGraph p (t / 2) ω').degree i : ℝ) < D)}).indicator (fun _ ↦ (1 : ℕ)) ω}) ∪
      (⋃ i ∈ Finset.Icc 1 k, ⋃ j ∈ Finset.Ioo i (k + 1),
        {ω | (∀ s ∈ Finset.Ico (t / 2) t,
                D ≤ ((paGraph p s ω).degree i : ℝ) ∧ D ≤ ((paGraph p s ω).degree j : ℝ)) ∧
             ¬ (underlyingSimpleGraph (paGraph p t ω)).Adj i j}) := by
  classical
  intro m_req k s₀ t₁ D ω hω
  by_contra hnot; simp only [Set.mem_union, not_or] at hnot; obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hnot
  have hk_num : k ≤ paNumVertices p s₀ ω := by
    simp only [Set.mem_ofPred_eq, not_lt] at hn1; exact hn1
  let badP : ℕ → Prop := fun i ↦
    (i ∈ Finset.Icc 1 (paNumVertices p s₀ ω) ∧ (paGraph p t₁ ω).degree i < M) ∨
    (M ≤ (paGraph p t₁ ω).degree i ∧ ((paGraph p (t / 2) ω).degree i : ℝ) < D)
  have hbad_lt : ((Finset.Icc 1 k).filter badP).card < m_req := by
    simp only [Set.mem_ofPred_eq, not_and, not_le, Finset.card_filter, Set.indicator_apply]
      at hn2 ⊢
    exact hn2 hk_num
  let S_good := (Finset.Icc 1 k).filter (fun i ↦ ¬ badP i)
  have hsum_cards : ((Finset.Icc 1 k).filter badP).card + S_good.card = (Finset.Icc 1 k).card := by
    dsimp only [S_good]; rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl (g := fun _ ↦ (1 : ℕ)) fun i _ ↦ by
      split_ifs <;> omega).trans (by simp)
  have hgood_ge : m_req ≤ S_good.card := by dsimp only [S_good, k] at *; simp at hsum_cards; omega
  have hdeg_good : ∀ i ∈ S_good, ∀ s ∈ Finset.Ico (t / 2) t,
      D ≤ ((paGraph p s ω).degree i : ℝ) := by
    intro i hi s hs
    simp only [S_good, badP, Finset.mem_filter, Finset.mem_Icc, not_or, not_and, not_lt] at hi
    rw [Finset.mem_Ico] at hs
    exact (hi.2.2 (hi.2.1 ⟨hi.1.1, hi.1.2.trans hk_num⟩)).trans
      (by exact_mod_cast paGraph_degree_mono p (by omega : 1 ≤ t / 2) hs.1 i ω)
  have hadj_pair : ∀ u ∈ S_good, ∀ v ∈ S_good, u < v →
      (underlyingSimpleGraph (paGraph p t ω)).Adj u v := by
    intro u hu v hv huv
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and] at hn3
    have hv_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2
    exact not_not.mp (hn3 u (Finset.mem_filter.mp hu).1 v (Finset.mem_Ioo.mpr ⟨huv, by omega⟩)
      (fun s hs ↦ ⟨hdeg_good u hu s hs, hdeg_good v hv s hs⟩))
  have hcl : (underlyingSimpleGraph (paGraph p t ω)).IsClique (S_good : Set ℕ) :=
    fun u hu v hv huv ↦
      (lt_or_gt_of_ne huv).elim (hadj_pair u hu v hv) (fun h ↦ (hadj_pair v hv u hu h).symm)
  have hom : m_req ≤ omega (paGraph p t ω) := by
    rw [omega_def, SimpleGraph.cliqueNum]
    refine hgood_ge.trans (le_csSup ⟨t, ?_⟩ ⟨S_good, hcl, rfl⟩)
    rintro n ⟨s, hsc, rfl⟩; by_cases hs1 : s.card ≤ 1
    · omega
    · refine (Finset.card_le_card fun u hu ↦ ?_).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      obtain ⟨v, hv, huv⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) u
      have huV : u ∈ V(paGraph p t ω) :=
        ((underlyingSimpleGraph_adj.mp (hsc hu hv huv.symm)).2).left_mem
      rw [paGraph_vertexSet p (by omega : 1 ≤ t) ω, Set.mem_Icc] at huV
      exact Finset.mem_Icc.mpr ⟨huV.1, huV.2.trans (paNumVertices_le p (by omega : 1 ≤ t) ω)⟩
  exact hω ((Nat.le_ceil ((t : ℝ) ^ α₁)).trans (by exact_mod_cast hom))

private lemma cliqueLower_badEdge_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {α₁ η γ₁ c₃ : ℝ} (hγ₁_lt : γ₁ < 1) (hexp_ident : 2 * γ₁ - 2 = -1 + η)
    (hc₃_eq : c₃ = (1 - p) / 6) {t : ℕ} (ht12 : 12 ≤ t)
    (ht_γ₁ : 1 ≤ (t : ℝ) ^ γ₁) (hα₁_lt_pt : (t : ℝ) ^ α₁ < (p / 32) * (t : ℝ)) :
    let k := 2 * Nat.ceil ((t : ℝ) ^ α₁); let D := (t : ℝ) ^ γ₁
    paMeasure.real (⋃ i ∈ Finset.Icc 1 k, ⋃ j ∈ Finset.Ioo i (k + 1),
      {ω | (∀ s ∈ Finset.Ico (t / 2) t,
              D ≤ ((paGraph p s ω).degree i : ℝ) ∧ D ≤ ((paGraph p s ω).degree j : ℝ)) ∧
           ¬ (underlyingSimpleGraph (paGraph p t ω)).Adj i j}) ≤
      (t : ℝ) ^ (2 : ℝ) * Real.exp (-c₃ * (t : ℝ) ^ η) := by
  intro k D; have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hD_le_t : D ≤ (t : ℝ) := by
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
    dsimp only [D]; simpa using Real.rpow_le_rpow_of_exponent_le ht_ge1 hγ₁_lt.le
  have hkt_le_t : k ≤ t := by
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (t : ℝ) ^ α₁)
    have : 0 < (t : ℝ) ^ α₁ := Real.rpow_pos_of_pos ht_pos _
    have : (12 : ℝ) ≤ t := by exact_mod_cast ht12
    have hlt : (k : ℝ) < (t : ℝ) := by dsimp only [k]; push_cast; nlinarith
    exact_mod_cast hlt.le
  have hexp_edge : ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Ioo i (k + 1),
      paMeasure.real {ω |
        (∀ s ∈ Finset.Ico (t / 2) t,
          D ≤ ((paGraph p s ω).degree i : ℝ) ∧ D ≤ ((paGraph p s ω).degree j : ℝ)) ∧
        ¬ (underlyingSimpleGraph (paGraph p t ω)).Adj i j} ≤
        Real.exp (-c₃ * (t : ℝ) ^ η) := by
    intro i _ j hj; rw [Finset.mem_Ioo] at hj
    have hb := prob_noEdge_at_time_le_exp hp0 hp1 (by omega : 1 ≤ t / 2)
      (by omega : t / 2 ≤ t) (by omega : i ≠ j) ht_γ₁ hD_le_t
    have hDt_sq : D ^ 2 / (t : ℝ) ^ 2 = (t : ℝ) ^ (-1 + η) := by
      dsimp only [D]; rw [← Real.rpow_natCast ((t : ℝ) ^ γ₁) 2, ← Real.rpow_natCast (t : ℝ) 2,
        ← Real.rpow_mul ht_pos.le, ← Real.rpow_sub ht_pos]
      congr 1; push_cast; linarith [hexp_ident]
    have hdiff_ge : (t : ℝ) / 3 ≤ ((t - t / 2 : ℕ) : ℝ) := by
      have : (t : ℝ) ≤ 3 * ((t - t / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : t ≤ 3 * (t - t / 2))
      linarith
    have hpow_split : (t : ℝ) ^ (-1 + η) * (t : ℝ) = (t : ℝ) ^ η := by
      (conv_lhs => rhs; rw [← Real.rpow_one (t : ℝ)]); rw [← Real.rpow_add ht_pos]; congr 1; ring
    refine hb.trans (Real.exp_le_exp.mpr ?_)
    have h1 : ((1 - p) / 2) * ((t : ℝ) ^ (-1 + η) * ((t : ℝ) / 3)) ≤
        ((1 - p) / 2) * ((t : ℝ) ^ (-1 + η) * ((t - t / 2 : ℕ) : ℝ)) := by gcongr
    have hlhs : -((1 - p) * D ^ 2 / (2 * (t : ℝ) ^ 2)) * ((t - t / 2 : ℕ) : ℝ) =
        -(((1 - p) / 2) * ((t : ℝ) ^ (-1 + η) * ((t - t / 2 : ℕ) : ℝ))) := by
      rw [show (1 - p) * D ^ 2 / (2 * (t : ℝ) ^ 2) = ((1 - p) / 2) * (D ^ 2 / (t : ℝ) ^ 2) by ring,
        hDt_sq]; ring
    have hrhs : -c₃ * (t : ℝ) ^ η = -(((1 - p) / 2) * ((t : ℝ) ^ (-1 + η) * ((t : ℝ) / 3))) := by
      rw [show (t : ℝ) ^ (-1 + η) * ((t : ℝ) / 3) = ((t : ℝ) ^ (-1 + η) * (t : ℝ)) / 3 by ring,
        hpow_split, hc₃_eq]; ring
    rw [hlhs, hrhs]; linarith
  have hsum1 := (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hi ↦
    (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj ↦ hexp_edge i hi j hj))
  have hsum2 : (∑ i ∈ Finset.Icc 1 k, ∑ _ ∈ Finset.Ioo i (k + 1), Real.exp (-c₃ * (t : ℝ) ^ η)) ≤
      ∑ _ ∈ Finset.Icc 1 k, (t : ℝ) * Real.exp (-c₃ * (t : ℝ) ^ η) :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [Finset.sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact_mod_cast (show (Finset.Ioo i (k + 1)).card ≤ t by rw [Nat.card_Ioo]; omega)
  refine (hsum1.trans hsum2).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Real.rpow_two, sq,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkt_le_t) ht_pos.le) (Real.exp_pos _).le

private lemma cliqueLower_badDeg_twoStage_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {α₁ δ γ₁ c₀ c₂ C₂₁ C₂₂ : ℝ} {θ K M : ℕ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2) (hθ1 : 1 ≤ θ) (hK2 : 2 ≤ K) (hM1 : 1 ≤ M)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ (1 / 8) * cp p)
    (hc₂_eq : c₂ = (θ : ℝ) * (1 - δ / 2) * cp p) (hc₂_pos : 0 < c₂)
    (hc₂_exp : (θ : ℝ) * γ₁ - c₂ * (1 - α₁ - δ) ≤ -3) (hM_ge : 4 * (K : ℝ) / δ ≤ (M : ℝ))
    (hMK_large : 16 * ((θ : ℝ) + (θ : ℝ) ^ 2) / ((θ : ℝ) * δ) ≤ (M : ℝ) + (K : ℝ))
    (hC₂₁_eq : C₂₁ = 2 * ((2 : ℝ) ^ M * Real.exp c₀ * (16 / p) ^ c₀))
    (hC₂₂_eq : C₂₂ = 2 * ((2 : ℝ) ^ θ * Real.exp c₂ * 6 ^ c₂))
    {t : ℕ} (ht12 : 12 ≤ t) (ht_α₁ : 1 ≤ (t : ℝ) ^ α₁) (ht_δ : 16 / p ≤ (t : ℝ) ^ δ)
    (ht_γ₁ : max 1 (K : ℝ) ≤ (t : ℝ) ^ γ₁) (ht_t₁ : max 1 c₂ ≤ (t : ℝ) ^ (α₁ + δ))
    (ht₁_lt_t : (t : ℝ) ^ (α₁ + δ) < (t : ℝ) / 6) :
    let m_req := Nat.ceil ((t : ℝ) ^ α₁); let k := 2 * m_req
    let s₀ := Nat.ceil ((8 / p) * (t : ℝ) ^ α₁); let t₁ := Nat.ceil ((t : ℝ) ^ (α₁ + δ))
    let D := (t : ℝ) ^ γ₁
    paMeasure.real {ω | k ≤ paNumVertices p s₀ ω ∧
        m_req ≤ ∑ i ∈ Finset.Icc 1 k,
          ({ω' : PAOmega |
            (i ∈ Finset.Icc 1 (paNumVertices p s₀ ω') ∧ (paGraph p t₁ ω').degree i < M) ∨
            (M ≤ (paGraph p t₁ ω').degree i ∧
             ((paGraph p (t / 2) ω').degree i : ℝ) < D)}).indicator (fun _ ↦ (1 : ℕ)) ω} ≤
      C₂₁ * (t : ℝ) ^ (-c₀ * δ) + C₂₂ * (t : ℝ) ^ (-3 : ℝ) := by
  classical
  intro m_req k s₀ t₁ D
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht₁_rpow_ge1 : 1 ≤ (t : ℝ) ^ (α₁ + δ) := (le_max_left _ _).trans ht_t₁
  have hm_req_pos : 1 ≤ m_req := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hs₀_pos : 1 ≤ s₀ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hs₀_hi : (s₀ : ℝ) ≤ (16 / p) * (t : ℝ) ^ α₁ := by
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (8 / p) * (t : ℝ) ^ α₁)
    have hge1 : 1 ≤ (8 / p) * (t : ℝ) ^ α₁ := by rw [div_mul_eq_mul_div, one_le_div hp0]; linarith
    dsimp only [s₀]; linarith [show (8 / p) * (t : ℝ) ^ α₁ + (8 / p) * (t : ℝ) ^ α₁ =
      (16 / p) * (t : ℝ) ^ α₁ by ring]
  have ht₁_pos : 1 ≤ t₁ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have ht₁_lo : (t : ℝ) ^ (α₁ + δ) ≤ (t₁ : ℝ) := Nat.le_ceil _
  have ht₁_hi : (t₁ : ℝ) ≤ 2 * (t : ℝ) ^ (α₁ + δ) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (t : ℝ) ^ (α₁ + δ)); dsimp only [t₁]; linarith
  have hs₀_le_t₁ : s₀ ≤ t₁ := by
    have h1 : (16 / p) * (t : ℝ) ^ α₁ ≤ (t : ℝ) ^ (α₁ + δ) := by
      rw [Real.rpow_add ht_pos, mul_comm ((t : ℝ) ^ α₁) _]
      exact mul_le_mul_of_nonneg_right ht_δ (by positivity)
    exact_mod_cast (show (s₀ : ℝ) ≤ (t₁ : ℝ) by linarith)
  have ht2_lo : (t : ℝ) / 3 ≤ ((t / 2 : ℕ) : ℝ) := by
    have : (t : ℝ) ≤ 3 * ((t / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : t ≤ 3 * (t / 2))
    linarith
  have ht₁_le_t2 : t₁ ≤ t / 2 := by exact_mod_cast (show (t₁ : ℝ) ≤ ((t / 2 : ℕ) : ℝ) by linarith)
  let Bad : ℕ → Set PAOmega := fun i ↦
    {ω | i ∈ Finset.Icc 1 (paNumVertices p s₀ ω) ∧ (paGraph p t₁ ω).degree i < M} ∪
    {ω | M ≤ (paGraph p t₁ ω).degree i ∧ ((paGraph p (t / 2) ω).degree i : ℝ) < D}
  have hBad_meas : ∀ i, MeasurableSet (Bad i) := fun i ↦
    ((by simpa [paNumVertices_def] using
        measurableSet_paState_top p s₀ (fun st ↦ i ∈ Finset.Icc 1 st.2) :
        MeasurableSet {ω : PAOmega | i ∈ Finset.Icc 1 (paNumVertices p s₀ ω)}).inter
      (measurableSet_paGraph_top p t₁ (fun G ↦ G.degree i < M))).union
    ((measurableSet_paGraph_top p t₁ (fun G ↦ M ≤ G.degree i)).inter
      (measurableSet_paGraph_top p (t / 2) (fun G ↦ (G.degree i : ℝ) < D)))
  have hBad_i : ∀ i ∈ Finset.Icc 1 k, paMeasure.real (Bad i) ≤
      (C₂₁ / 2) * (t : ℝ) ^ (-c₀ * δ) + (C₂₂ / 2) * (t : ℝ) ^ (-3 : ℝ) := by
    intro i _
    have hb1 :=
      prob_degree_lt_const_le_exp (i := i) (M := M) hp0 hp1 hs₀_pos hs₀_le_t₁ hc₀_pos hc₀_le
    have hratio1 : ((s₀ : ℝ) / (t₁ : ℝ)) ^ c₀ ≤ (16 / p) ^ c₀ * (t : ℝ) ^ (-c₀ * δ) := by
      have h1a := div_le_div₀ (by positivity) hs₀_hi (by positivity) ht₁_lo
      rw [show ((16 / p) * (t : ℝ) ^ α₁) / (t : ℝ) ^ (α₁ + δ) =
          (16 / p) * ((t : ℝ) ^ α₁ / (t : ℝ) ^ (α₁ + δ)) by ring,
        show (t : ℝ) ^ α₁ / (t : ℝ) ^ (α₁ + δ) = (t : ℝ) ^ (-δ) by
          rw [← Real.rpow_sub ht_pos]; congr 1; ring] at h1a
      exact (Real.rpow_le_rpow (by positivity) h1a hc₀_pos.le).trans_eq (by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht_pos.le]
        congr 2; ring)
    have hb2 := prob_degree_lt_of_ge_const_le (i := i) hp0 hp1 hθ1 ht₁_pos ht₁_le_t2 hM1 hδ_pos
      hδ_lt hM_ge hMK_large hK2
      (by rw [← hc₂_eq]; exact ((le_max_right _ _).trans ht_t₁).trans ht₁_lo)
      (by positivity : 0 < D) ((le_max_right _ _).trans ht_γ₁)
    rw [← hc₂_eq] at hb2
    have h2D_eq : (2 * D) ^ θ = (2 : ℝ) ^ θ * (t : ℝ) ^ ((θ : ℝ) * γ₁) := by
      dsimp only [D]; rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ γ₁) θ, ← Real.rpow_mul ht_pos.le,
        mul_comm γ₁]
    have hratio2 : ((t₁ : ℝ) / ((t / 2 : ℕ) : ℝ)) ^ c₂ ≤
        6 ^ c₂ * (t : ℝ) ^ (-c₂ * (1 - α₁ - δ)) := by
      have h2a₁ := div_le_div₀ (by positivity) ht₁_hi (by positivity) ht2_lo
      rw [show (2 * (t : ℝ) ^ (α₁ + δ)) / ((t : ℝ) / 3) =
          6 * ((t : ℝ) ^ (α₁ + δ) / (t : ℝ)) by ring,
        show (t : ℝ) ^ (α₁ + δ) / (t : ℝ) = (t : ℝ) ^ (-(1 - α₁ - δ)) by
          (conv_lhs => rhs; rw [← Real.rpow_one (t : ℝ)]); rw [← Real.rpow_sub ht_pos]
          congr 1; ring] at h2a₁
      exact (Real.rpow_le_rpow (by positivity) h2a₁ hc₂_pos.le).trans_eq (by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht_pos.le]
        congr 2; ring)
    have ht1_le : paMeasure.real
        {ω | i ∈ Finset.Icc 1 (paNumVertices p s₀ ω) ∧ (paGraph p t₁ ω).degree i < M} ≤
        (C₂₁ / 2) * (t : ℝ) ^ (-c₀ * δ) := by
      have hmul := hb1.trans (mul_le_mul_of_nonneg_left hratio1 (by positivity))
      rwa [show (2 : ℝ) ^ M * Real.exp c₀ * ((16 / p) ^ c₀ * (t : ℝ) ^ (-c₀ * δ)) =
          (C₂₁ / 2) * (t : ℝ) ^ (-c₀ * δ) by rw [hC₂₁_eq]; ring] at hmul
    have ht2_le : paMeasure.real
        {ω | M ≤ (paGraph p t₁ ω).degree i ∧ ((paGraph p (t / 2) ω).degree i : ℝ) < D} ≤
        (C₂₂ / 2) * (t : ℝ) ^ (-3 : ℝ) := by
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
      have hb' : paMeasure.real {ω | M ≤ (paGraph p t₁ ω).degree i ∧
            ((paGraph p (t / 2) ω).degree i : ℝ) < D} ≤
          (C₂₂ / 2) * (t : ℝ) ^ ((θ : ℝ) * γ₁ - c₂ * (1 - α₁ - δ)) :=
        (by rw [← h2D_eq]; exact hb2.trans (by gcongr) : paMeasure.real _ ≤
          ((2 : ℝ) ^ θ * (t : ℝ) ^ ((θ : ℝ) * γ₁)) * Real.exp c₂ *
            (6 ^ c₂ * (t : ℝ) ^ (-c₂ * (1 - α₁ - δ)))).trans_eq (by
          rw [hC₂₂_eq, show (t : ℝ) ^ ((θ : ℝ) * γ₁ - c₂ * (1 - α₁ - δ)) =
              (t : ℝ) ^ ((θ : ℝ) * γ₁) * (t : ℝ) ^ (-c₂ * (1 - α₁ - δ)) by
            rw [← Real.rpow_add ht_pos]; congr 1; ring]; ring)
      exact hb'.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht_ge1 hc₂_exp) (by rw [hC₂₂_eq]; positivity))
    exact (measureReal_union_le _ _).trans (add_le_add ht1_le ht2_le)
  let B_deg : Set PAOmega := {ω | k ≤ paNumVertices p s₀ ω ∧
    m_req ≤ ∑ i ∈ Finset.Icc 1 k, (Bad i).indicator (fun _ ↦ (1 : ℕ)) ω}
  have hB_deg_meas : MeasurableSet B_deg :=
    (by simpa [paNumVertices_def] using measurableSet_paState_top p s₀ (fun st ↦ k ≤ st.2) :
        MeasurableSet {ω : PAOmega | k ≤ paNumVertices p s₀ ω}).inter
      ((Finset.measurable_sum _ fun i _ ↦
        (measurable_const (a := (1 : ℕ))).indicator (hBad_meas i)) measurableSet_Ici)
  have hm_pos : (0 : ℝ) < (m_req : ℝ) := Nat.cast_pos.mpr hm_req_pos
  have hsum_le : ∑ i ∈ Finset.Icc 1 k, paMeasure.real (Bad i) ≤
      (k : ℝ) * ((C₂₁ / 2) * (t : ℝ) ^ (-c₀ * δ) + (C₂₂ / 2) * (t : ℝ) ^ (-3 : ℝ)) :=
    (Finset.sum_le_sum hBad_i).trans_eq
      (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
  have hmul := (markov_filter_card_le hBad_meas hm_req_pos
      (fun (_ : PAOmega) (hω : _ ∈ B_deg) ↦ hω.2) hB_deg_meas).trans
    (mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (m_req : ℝ)))
  rwa [show (1 / (m_req : ℝ)) *
      ((k : ℝ) * ((C₂₁ / 2) * (t : ℝ) ^ (-c₀ * δ) + (C₂₂ / 2) * (t : ℝ) ^ (-3 : ℝ))) =
    C₂₁ * (t : ℝ) ^ (-c₀ * δ) + C₂₂ * (t : ℝ) ^ (-3 : ℝ) by
      dsimp only [k]; push_cast; field_simp [hm_pos.ne']] at hmul

/-- High-probability lower bound on the clique number of `paGraph p t ω` (the
Alves–Ribeiro–Sanchis `[ARS17]` clique bound): for every `0 < p ≤ 1` and `0 < ε < 1`,
`paMeasure.real {ω | t ^ (alpha p * (1 - ε)) ≤ omega (paGraph p t ω)} → 1` as `t → ∞`. -/
public theorem ars17_clique_lower_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto
      (fun t : ℕ ↦ paMeasure.real {ω | (t : ℝ) ^ (alpha p * (1 - ε)) ≤
        (omega (paGraph p t ω) : ℝ)})
      Filter.atTop (nhds 1) := by
  rcases hp1.eq_or_lt with rfl | hp1
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun t ht ↦ ?_)
    dsimp only; rw [show {ω | (t : ℝ) ^ (alpha 1 * (1 - ε)) ≤ (omega (paGraph 1 t ω) : ℝ)} =
      Set.univ from Set.eq_univ_of_forall fun ω ↦ ?_, probReal_univ]
    rw [show alpha 1 = 0 by rw [alpha_def]; norm_num, zero_mul, Real.rpow_zero]
    have h1 : 1 ≤ omega (paGraph 1 t ω) := by
      rw [omega_def, SimpleGraph.cliqueNum]
      refine le_csSup ⟨t, fun n ⟨s, hs⟩ ↦ ?_⟩
        ⟨{1}, (SimpleGraph.isNClique_singleton (a := 1)).mpr rfl⟩
      rw [← hs.2]
      rcases le_or_gt s.card 1 with hs1 | hs1
      · exact hs1.trans ht
      · refine (Finset.card_le_card (t := Finset.Icc 1 t) fun u hu ↦ ?_).trans
          (by rw [Nat.card_Icc]; omega)
        obtain ⟨v, hv, huv⟩ := Finset.exists_mem_ne hs1 u
        have huV := ((underlyingSimpleGraph_adj.mp (hs.1 hu hv huv.symm)).2).left_mem
        rw [paGraph_vertexSet 1 ht ω, Set.mem_Icc] at huV
        exact Finset.mem_Icc.mpr ⟨huV.1, huV.2.trans (paNumVertices_le 1 ht ω)⟩
    exact_mod_cast h1
  let α₁ : ℝ := alpha p * (1 - ε)
  have hα₁_pos : 0 < α₁ := mul_pos (alpha_pos hp1) (sub_pos.mpr hε1)
  have hα₁_lt : α₁ < 1 / 2 := by
    have := alpha_pos hp1; have := alpha_lt_half hp0 hp1; dsimp only [α₁]; nlinarith
  have hcp_pos : 0 < cp p := cp_pos (by linarith : p < 2)
  have hcp_lt1 : cp p < 1 := by rw [cp_def]; linarith
  let δ_deg : ℝ := (1 - p) * ε / 4; have hδ_deg_pos : 0 < δ_deg := by dsimp only [δ_deg]; positivity
  let γ₁ : ℝ := cp p * (1 - α₁) - δ_deg; let η : ℝ := (1 - p) * ε / 2
  have hexp_ident : 2 * γ₁ - 2 = -1 + η := by
    dsimp only [γ₁, η, α₁, δ_deg]; rw [cp_def, alpha_def]
    field_simp [show 2 - p ≠ 0 by linarith]; ring
  have hγ₁_pos : 0 < γ₁ := by dsimp only [γ₁, δ_deg]; rw [cp_def]; nlinarith
  have hγ₁_lt : γ₁ < 1 := by dsimp only [γ₁]; nlinarith
  let δ : ℝ := min (δ_deg / 4) (1 / 4); have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hgap_deg : δ_deg / 2 ≤ (1 - δ / 2) * cp p * (1 - α₁ - δ) - γ₁ := by
    have : δ ≤ δ_deg / 4 := min_le_left _ _; dsimp only [γ₁]
    have h1a : cp p * (1 + (1 - α₁ - δ) / 2) ≤ 2 := by nlinarith
    nlinarith [show (1 - δ / 2) * cp p * (1 - α₁ - δ) - (cp p * (1 - α₁) - δ_deg) =
      δ_deg - cp p * δ * (1 + (1 - α₁ - δ) / 2) by ring]
  let c₀ : ℝ := (1 / 8) * cp p; have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  let θ : ℕ := Nat.ceil (6 / δ_deg) + 1; let c₂ : ℝ := (θ : ℝ) * (1 - δ / 2) * cp p
  have hθ_ge : 6 / δ_deg ≤ (θ : ℝ) := by
    dsimp only [θ]; push_cast; linarith [Nat.le_ceil (6 / δ_deg)]
  have hc₂_pos : 0 < c₂ := by
    have hθ_pos : 0 < (θ : ℝ) := by positivity
    have hδ_half : 0 < 1 - δ / 2 := by linarith
    dsimp only [c₂]; positivity
  have hc₂_exp : (θ : ℝ) * γ₁ - c₂ * (1 - α₁ - δ) ≤ -3 := by
    have hθ_mul : 3 ≤ (θ : ℝ) * (δ_deg / 2) := by
      have := (div_le_iff₀ hδ_deg_pos).mp hθ_ge; linarith
    have hmul := mul_le_mul_of_nonneg_left hgap_deg (Nat.cast_nonneg θ)
    linarith [show c₂ * (1 - α₁ - δ) - (θ : ℝ) * γ₁ =
      (θ : ℝ) * ((1 - δ / 2) * cp p * (1 - α₁ - δ) - γ₁) by dsimp only [c₂]; ring]
  let K : ℕ := max 2 (Nat.ceil (16 * ((θ : ℝ) + (θ : ℝ) ^ 2) / ((θ : ℝ) * δ)) + 1)
  let M : ℕ := Nat.ceil (4 * (K : ℝ) / δ) + 1
  have hM_ge : 4 * (K : ℝ) / δ ≤ (M : ℝ) := by
    dsimp only [M]; push_cast; linarith [Nat.le_ceil (4 * (K : ℝ) / δ)]
  have hMK_large : 16 * ((θ : ℝ) + (θ : ℝ) ^ 2) / ((θ : ℝ) * δ) ≤ (M : ℝ) + (K : ℝ) := by
    have hcast : ((Nat.ceil (16 * ((θ : ℝ) + (θ : ℝ) ^ 2) / ((θ : ℝ) * δ)) + 1 : ℕ) : ℝ) ≤
        (K : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    push_cast at hcast; linarith [Nat.le_ceil (16 * ((θ : ℝ) + (θ : ℝ) ^ 2) / ((θ : ℝ) * δ)),
      Nat.cast_nonneg (α := ℝ) M]
  let c₃ : ℝ := (1 - p) / 6; let C₂₂ : ℝ := 2 * ((2 : ℝ) ^ θ * Real.exp c₂ * 6 ^ c₂)
  let C₂₁ : ℝ := 2 * ((2 : ℝ) ^ M * Real.exp c₀ * (16 / p) ^ c₀)
  let err : ℕ → ℝ := fun t ↦ Real.exp (-(p / 2) * (t : ℝ) ^ α₁) + C₂₁ * (t : ℝ) ^ (-c₀ * δ) +
    C₂₂ * (t : ℝ) ^ (-3 : ℝ) + (t : ℝ) ^ (2 : ℝ) * Real.exp (-c₃ * (t : ℝ) ^ η)
  have ht_rpow_top : ∀ {r : ℝ}, 0 < r → Tendsto (fun t : ℕ ↦ (t : ℝ) ^ r) atTop atTop :=
    fun {r} hr ↦ (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have ht_rpow_neg : ∀ {r : ℝ}, r < 0 → Tendsto (fun t : ℕ ↦ (t : ℝ) ^ r) atTop (nhds 0) :=
    fun {r} hr ↦ (show (fun t : ℕ ↦ (t : ℝ) ^ r) = (fun x : ℝ ↦ x ^ (-(-r))) ∘ Nat.cast by
      ext; simp) ▸ (tendsto_rpow_neg_atTop (neg_pos.mpr hr)).comp tendsto_natCast_atTop_atTop
  have herr_tendsto : Tendsto err atTop (nhds 0) := by
    have h1 := Real.tendsto_exp_atBot.comp
      ((ht_rpow_top hα₁_pos).const_mul_atTop_of_neg (by linarith : -(p / 2) < 0))
    have h4_eq : (fun t : ℕ ↦ (t : ℝ) ^ (2 : ℝ) * Real.exp (-c₃ * (t : ℝ) ^ η)) =ᶠ[atTop]
        (fun u : ℝ ↦ u ^ (2 / η) * Real.exp (-c₃ * u)) ∘ (fun t : ℕ ↦ (t : ℝ) ^ η) := by
      filter_upwards [eventually_gt_atTop 0] with t ht
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
      dsimp only [Function.comp_apply]; rw [← Real.rpow_mul ht_pos.le]
      congr 2; field_simp [show η ≠ 0 by dsimp only [η]; positivity]
    have h4 := Tendsto.congr' h4_eq.symm ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / η) c₃
      (by dsimp only [c₃]; positivity)).comp (ht_rpow_top (by dsimp only [η]; positivity)))
    simpa [err] using ((h1.add ((ht_rpow_neg (by nlinarith : -c₀ * δ < 0)).const_mul C₂₁)).add
      ((ht_rpow_neg (by norm_num : (-3 : ℝ) < 0)).const_mul C₂₂)).add h4
  have hev_lt_linear : ∀ {β c : ℝ}, β < 1 → 0 < c →
      ∀ᶠ t : ℕ in atTop, (t : ℝ) ^ β < c * (t : ℝ) := by
    intro β c hβ hc
    filter_upwards [eventually_gt_atTop 0,
      (ht_rpow_neg (by linarith : β - 1 < 0)).eventually_lt_const hc] with t ht hlt
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [← show (t : ℝ) ^ β / (t : ℝ) = (t : ℝ) ^ (β - 1) by
      (conv_lhs => rhs; rw [← Real.rpow_one (t : ℝ)]); rw [← Real.rpow_sub ht_pos]] at hlt
    exact (div_lt_iff₀ ht_pos).mp hlt
  have h_ev_le : ∀ᶠ t in atTop,
      1 - err t ≤ paMeasure.real {ω | (t : ℝ) ^ α₁ ≤ (omega (paGraph p t ω) : ℝ)} := by
    filter_upwards [eventually_ge_atTop 12, (ht_rpow_top hα₁_pos).eventually_ge_atTop 1,
      (ht_rpow_top hδ_pos).eventually_ge_atTop (16 / p),
      (ht_rpow_top hγ₁_pos).eventually_ge_atTop (max 1 (K : ℝ)),
      (ht_rpow_top (by linarith : 0 < α₁ + δ)).eventually_ge_atTop (max 1 c₂),
      hev_lt_linear (by linarith : α₁ < 1) (by positivity : 0 < p / 32),
      hev_lt_linear (by linarith : α₁ + δ < 1) (by norm_num : (0 : ℝ) < 1 / 6)]
      with t ht12 ht_α₁ ht_δ ht_γ₁ ht_t₁ hα₁_lt_pt ht₁_lt_t
    let m_req := Nat.ceil ((t : ℝ) ^ α₁); let k := 2 * m_req
    let s₀ := Nat.ceil ((8 / p) * (t : ℝ) ^ α₁); let t₁ := Nat.ceil ((t : ℝ) ^ (α₁ + δ))
    have hk_pos : 1 ≤ k := by
      have := Nat.ceil_pos.mpr (by linarith [ht_α₁] : 0 < (t : ℝ) ^ α₁); dsimp only [k]; omega
    have hk_le : (k : ℝ) ≤ 4 * (t : ℝ) ^ α₁ := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (t : ℝ) ^ α₁)
      dsimp only [k, m_req]; push_cast; linarith
    have hs₀_lo : (8 / p) * (t : ℝ) ^ α₁ ≤ (s₀ : ℝ) := Nat.le_ceil _
    have hs₀_ge2 : 2 ≤ s₀ := by
      have : 1 < (8 / p) * (t : ℝ) ^ α₁ := by
        rw [div_mul_eq_mul_div, one_lt_div hp0]; linarith [hp1]
      exact_mod_cast (show (1 : ℝ) < (s₀ : ℝ) by linarith)
    have ht₁_le_t2 : t₁ ≤ t / 2 := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (t : ℝ) ^ (α₁ + δ))
      have : (12 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht12
      have : (t : ℝ) ≤ 3 * ((t / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : t ≤ 3 * (t / 2))
      exact_mod_cast (show (t₁ : ℝ) ≤ ((t / 2 : ℕ) : ℝ) by dsimp only [t₁]; linarith)
    have hb1 : paMeasure.real {ω | paNumVertices p s₀ ω < k} ≤
        Real.exp (-(p / 2) * (t : ℝ) ^ α₁) := by
      have hks₀ : (k : ℝ) ≤ p * (s₀ : ℝ) / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hs₀_lo (by positivity : 0 ≤ p / 2)
        linarith [show (p / 2) * ((8 / p) * (t : ℝ) ^ α₁) = 4 * (t : ℝ) ^ α₁ by
          field_simp [hp0.ne']; ring, show (p / 2) * (s₀ : ℝ) = p * (s₀ : ℝ) / 2 by ring]
      have h2 : (p / 2) * (t : ℝ) ^ α₁ ≤ (p ^ 2 / 16) * (s₀ : ℝ) := by
        nlinarith [show (p ^ 2 / 16) * ((8 / p) * (t : ℝ) ^ α₁) = (p / 2) * (t : ℝ) ^ α₁ by
          field_simp [hp0.ne']; ring, show 0 < p ^ 2 / 16 by positivity]
      exact (prob_paNumVertices_lt_le_exp hp0 hp1 hs₀_ge2 hk_pos hks₀).trans
        (Real.exp_le_exp.mpr (by linarith))
    have hb2 := cliqueLower_badDeg_twoStage_bound hp0 hp1 hδ_pos hδ_lt (Nat.le_add_left 1 _)
      (le_max_left _ _) (Nat.le_add_left 1 _) hc₀_pos le_rfl rfl hc₂_pos hc₂_exp hM_ge hMK_large
      rfl rfl ht12 ht_α₁ ht_δ ht_γ₁ ht_t₁ (by linarith [ht₁_lt_t])
    have hb3 := cliqueLower_badEdge_bound hp0 hp1 hγ₁_lt hexp_ident rfl ht12
      ((le_max_left _ _).trans ht_γ₁) hα₁_lt_pt
    have hcompl_le : paMeasure.real {ω | (t : ℝ) ^ α₁ ≤ (omega (paGraph p t ω) : ℝ)}ᶜ ≤ err t := by
      have htot := (measureReal_mono (cliqueLower_good_compl_subset p ht12 α₁ γ₁ δ M
        ht₁_le_t2)).trans ((measureReal_union_le _ _).trans
        (add_le_add ((measureReal_union_le _ _).trans (add_le_add hb1 hb2)) hb3))
      simp only [err, C₂₁, C₂₂, c₀, c₂, c₃, M, θ] at htot ⊢; linarith
    have hsum_one := (measureReal_add_measureReal_compl (μ := paMeasure)
      (measurableSet_paGraph_top p t (fun G ↦ (t : ℝ) ^ α₁ ≤ (omega G : ℝ)))).trans probReal_univ
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub herr_tendsto) tendsto_const_nhds h_ev_le
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

end Papers.arxiv_1901_02486

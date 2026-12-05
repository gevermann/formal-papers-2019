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

public import Papers.arxiv_1901_02486.UpperDegree
public import Papers.arxiv_1901_02486.TriangleSums

import Mathlib.Probability.Independence.InfinitePi

/-!
# Edge/Vertex Step Decomposition and Filtered Domination for Triangles

This module formalizes the one-step edge/vertex indicator decomposition (`\label{eq:edgeind}`),
the high-probability degree-envelope stopping event `GoodUpTo` (`clus_arxiv.tex:451–459`), and
the negatively-correlated dominating random variables `domEdgeStep` (`h_{s+1}^{u,v}`) and
`domVertexStep` (`f_{s+1}^{u,v}`) constructed via the independent uniform sequence `(U_s)_{s ≥ 0}`
(`auxUnif s`, `clus_arxiv.tex:430–599`).

## Main declarations

* `edgeStepPair`, `vertexStepPair`, `indArr`, `postVertices`, `DistinctSteps`:
  one-step edge/vertex creation indicators and distinct-step triples.
* `GoodUpTo`, `measurableSet_goodUpTo`, `goodUpTo_anti`, `measureReal_compl_goodUpTo_le`:
  high-probability degree envelope `{tilde{eta} > s}` bounded via `thm_upper_degree`.
* `probEdgeBar`, `probVertBar`, `domEdgeStep`, `domVertexStep`, `stepFactor`, `stepBar`:
  dominating Bernoulli-completed variables (`\label{eq:pijdef}`, `\label{eq:qijdef}`).
* `three_step_peel_distinct`: unified conditional-expectation peeling bound over distinct
  steps (`s₁, s₂, s₃`) (`\label{eq:hprod}`, `\label{eq:hfprod}`,
  `\label{eq:ghdom}`, `\label{eq:ghefdom}`).
* `sum_inv_pow_numVertices_add_le`, `sum_inv_pow_two_numVertices_le`:
  arrival-time inverse `(p / 2)`-moment bounds via `arrivalTime_inv_pow_sum_le`
  (`\label{eq:exptaub}`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph Function BigOperators

namespace Papers.arxiv_1901_02486

/-! ### Step-by-Step Edge/Vertex Indicators (`\label{eq:edgeind}`) -/

/-- Indicator that an edge between `u` and `v` is added at transition `s → s + 1` via an
edge-step (`g_{s+1}^{u,v}`, `\label{eq:edgeind}`). -/
noncomputable def edgeStepPair (p : ℝ) (s u v : ℕ) (ω : PAOmega) : ℝ :=
  let G := paGraph p s ω
  let n := paNumVertices p s ω
  let x₁ := pickByDegree G n s (ω (s, 1))
  let x₂ := pickByDegree G n s (ω (s, 2))
  if ¬ ω (s, 0) ≤ p ∧ ((x₁ = u ∧ x₂ = v) ∨ (x₁ = v ∧ x₂ = u)) then 1 else 0

/-- Indicator that an edge between `u` and `v` (`u < v`) is added at transition `s → s + 1` via a
vertex-step arriving at `v` (`e_{s+1}^{u,v}`, `\label{eq:edgeind}`). -/
noncomputable def vertexStepPair (p : ℝ) (s u v : ℕ) (ω : PAOmega) : ℝ :=
  let G := paGraph p s ω
  let n := paNumVertices p s ω
  let x₁ := pickByDegree G n s (ω (s, 1))
  if ω (s, 0) ≤ p ∧ n + 1 = v ∧ x₁ = u then 1 else 0

/-- Indicator `𝟏_{paNumVertices p s ω + 1 = v}` that `v` is the next vertex to arrive at step
`s + 1`. -/
noncomputable def indArr (p : ℝ) (s v : ℕ) (ω : PAOmega) : ℝ :=
  if paNumVertices p s ω + 1 = v then 1 else 0

/-- Number of vertex-steps occurring in the half-open step interval `[a, b)`. -/
noncomputable def postVertices (p : ℝ) (a b : ℕ) (ω : PAOmega) : ℕ :=
  ∑ r ∈ Finset.Ico a b, if ω (r, 0) ≤ p then (1 : ℕ) else 0

/-- Ordered triples of pairwise distinct step indices `(s₁, s₂, s₃) ∈ [1, t)^3`. -/
noncomputable def DistinctSteps (t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Ico 1 t) ×ˢ (Finset.Ico 1 t) ×ˢ (Finset.Ico 1 t)).filter fun s ↦
    s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2

lemma edgeStepPair_nonneg (p : ℝ) (s u v : ℕ) (ω : PAOmega) :
    0 ≤ edgeStepPair p s u v ω := by
  dsimp [edgeStepPair]; split_ifs <;> norm_num

lemma edgeStepPair_le_one (p : ℝ) (s u v : ℕ) (ω : PAOmega) :
    edgeStepPair p s u v ω ≤ 1 := by
  dsimp [edgeStepPair]; split_ifs <;> norm_num

lemma vertexStepPair_nonneg (p : ℝ) (s u v : ℕ) (ω : PAOmega) :
    0 ≤ vertexStepPair p s u v ω := by
  dsimp [vertexStepPair]; split_ifs <;> norm_num

lemma vertexStepPair_le_one (p : ℝ) (s u v : ℕ) (ω : PAOmega) :
    vertexStepPair p s u v ω ≤ 1 := by
  dsimp [vertexStepPair]; split_ifs <;> norm_num

lemma indArr_nonneg (p : ℝ) (s v : ℕ) (ω : PAOmega) :
    0 ≤ indArr p s v ω := by
  dsimp [indArr]; split_ifs <;> norm_num

lemma indArr_le_one (p : ℝ) (s v : ℕ) (ω : PAOmega) :
    indArr p s v ω ≤ 1 := by
  dsimp [indArr]; split_ifs <;> norm_num

/-- Vertex-count increment identity `paNumVertices p b ω = paNumVertices p a ω +
postVertices p a b ω` for `1 ≤ a ≤ b`. -/
lemma paNumVertices_eq_add_postVertices (p : ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (ω : PAOmega) :
    paNumVertices p b ω = paNumVertices p a ω + postVertices p a b ω := by
  rw [paNumVertices_eq_one_add_sum p (ha.trans hab) ω, paNumVertices_eq_one_add_sum p ha ω,
    postVertices, ← Finset.sum_Ico_consecutive _ ha hab]
  omega

/-- Every edge between `u < v` in `paGraph p t ω` (`1 ≤ t`) was created at some step `s ∈ [1, t)`
by either an edge-step or a vertex-step. -/
lemma adj_paGraph_imp_exists_step (p : ℝ) {t : ℕ} (ht : 1 ≤ t) {u v : ℕ} (huv : u < v)
    (ω : PAOmega) (hadj : (paGraph p t ω).Adj u v) :
    ∃ s ∈ Finset.Ico 1 t, edgeStepPair p s u v ω = 1 ∨ vertexStepPair p s u v ω = 1 := by
  induction ht with
  | refl =>
    rw [paGraph_one] at hadj
    have hu1 : u = 1 := by simpa using hadj.left_mem
    have hv1 : v = 1 := by simpa using hadj.right_mem
    omega
  | @step m hm ih =>
    obtain ⟨f, hf⟩ := hadj
    have hV := paGraph_vertexSet p hm ω
    have hE := paGraph_edgeSet p hm ω
    have hn := paNumVertices_pos p hm ω
    have hcond : V(paGraph p m ω) = Set.Icc 1 (paNumVertices p m ω) ∧
        E(paGraph p m ω) = Set.Icc 1 m ∧ 1 ≤ paNumVertices p m ω := ⟨hV, hE, hn⟩
    have hst := paState_succ p hm ω
    rw [paGraph_def, hst, stepGraph_def, dite_eq_left hcond] at hf
    dsimp only at hf
    by_cases hc : ω (m, 0) ≤ p
    · simp only [hc, ↓reduceIte, addSingleEdge_isLink_iff] at hf
      rcases hf with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | hlink
      · have hmem := pickByDegree_mem (G := paGraph p m ω) hn m (ω (m, 1))
        rw [Set.mem_Icc] at hmem
        omega
      · refine ⟨m, Finset.mem_Ico.mpr ⟨hm, Nat.lt_succ_self m⟩, Or.inr ?_⟩
        dsimp [vertexStepPair]
        exact ite_eq_left ⟨hc, rfl, rfl⟩
      · obtain ⟨s, hs_mem, hor⟩ := ih ⟨f, hlink⟩
        exact ⟨s, Finset.Ico_subset_Ico_right (Nat.le_succ m) hs_mem, hor⟩
    · simp only [hc, ↓reduceIte, addSingleEdge_isLink_iff] at hf
      rcases hf with ⟨rfl, hpair⟩ | hlink
      · refine ⟨m, Finset.mem_Ico.mpr ⟨hm, Nat.lt_succ_self m⟩, Or.inl ?_⟩
        dsimp [edgeStepPair]
        have hpair' :
            (pickByDegree (paGraph p m ω) (paNumVertices p m ω) m (ω (m, 1)) = u ∧
             pickByDegree (paGraph p m ω) (paNumVertices p m ω) m (ω (m, 2)) = v) ∨
            (pickByDegree (paGraph p m ω) (paNumVertices p m ω) m (ω (m, 1)) = v ∧
             pickByDegree (paGraph p m ω) (paNumVertices p m ω) m (ω (m, 2)) = u) := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        exact ite_eq_left ⟨hc, hpair'⟩
      · obtain ⟨s, hs_mem, hor⟩ := ih ⟨f, hlink⟩
        exact ⟨s, Finset.Ico_subset_Ico_right (Nat.le_succ m) hs_mem, hor⟩

/-- Indicator `1_{(paGraph p t ω).Adj u v} ∈ {0, 1}` of adjacency of `u` and `v` at step `t`. -/
noncomputable def adjInd (p : ℝ) (t u v : ℕ) (ω : PAOmega) : ℝ := by
  classical exact if (paGraph p t ω).Adj u v then 1 else 0

/-- Unfolding lemma for `adjInd` under classical decidability. -/
lemma adjInd_def (p : ℝ) (t u v : ℕ) (ω : PAOmega) [Decidable ((paGraph p t ω).Adj u v)] :
    adjInd p t u v ω = if (paGraph p t ω).Adj u v then 1 else 0 := by
  dsimp [adjInd]; split_ifs <;> rfl

/-- Pointwise bound on the adjacency indicator of `u < v` by the sum of step indicators. -/
lemma adj_ind_le_sum_steps (p : ℝ) {t : ℕ} (ht : 1 ≤ t) {u v : ℕ} (huv : u < v) (ω : PAOmega) :
    adjInd p t u v ω ≤
      ∑ s ∈ Finset.Ico 1 t, (edgeStepPair p s u v ω + vertexStepPair p s u v ω) := by
  classical
  rw [adjInd_def]
  by_cases hadj : (paGraph p t ω).Adj u v
  · rw [ite_eq_left hadj]
    obtain ⟨s, hs_mem, hor⟩ := adj_paGraph_imp_exists_step p ht huv ω hadj
    have h1 : (1 : ℝ) ≤ edgeStepPair p s u v ω + vertexStepPair p s u v ω := by
      rcases hor with hg | he
      · linarith [vertexStepPair_nonneg p s u v ω]
      · linarith [edgeStepPair_nonneg p s u v ω]
    exact h1.trans (Finset.single_le_sum
      (fun r _ ↦ add_nonneg (edgeStepPair_nonneg p r u v ω) (vertexStepPair_nonneg p r u v ω))
      hs_mem)
  · rw [ite_eq_right hadj]
    exact Finset.sum_nonneg fun r _ ↦
      add_nonneg (edgeStepPair_nonneg p r u v ω) (vertexStepPair_nonneg p r u v ω)

/-- At most one edge is added per step, so step indicators for distinct strictly ordered pairs
`(u₁, v₁) ≠ (u₂, v₂)` at the same step `s` have zero product (`clus_arxiv.tex:541–545`). -/
lemma stepPair_mul_eq_zero_of_ne (p : ℝ) (s : ℕ) {u₁ v₁ u₂ v₂ : ℕ}
    (h1 : u₁ < v₁) (h2 : u₂ < v₂) (hne : (u₁, v₁) ≠ (u₂, v₂)) (ω : PAOmega) :
    (edgeStepPair p s u₁ v₁ ω + vertexStepPair p s u₁ v₁ ω) *
      (edgeStepPair p s u₂ v₂ ω + vertexStepPair p s u₂ v₂ ω) = 0 := by
  by_cases hc : ω (s, 0) ≤ p
  · have hg1 : edgeStepPair p s u₁ v₁ ω = 0 := by
      dsimp [edgeStepPair]; exact ite_eq_right (by tauto)
    have hg2 : edgeStepPair p s u₂ v₂ ω = 0 := by
      dsimp [edgeStepPair]; exact ite_eq_right (by tauto)
    rw [hg1, hg2, zero_add, zero_add]
    dsimp [vertexStepPair]
    split_ifs with ha hb
    · exfalso
      apply hne
      ext <;> dsimp only <;> omega
    · ring
    · ring
    · ring
  · have he1 : vertexStepPair p s u₁ v₁ ω = 0 := by
      dsimp [vertexStepPair]; exact ite_eq_right (by tauto)
    have he2 : vertexStepPair p s u₂ v₂ ω = 0 := by
      dsimp [vertexStepPair]; exact ite_eq_right (by tauto)
    rw [he1, he2, add_zero, add_zero]
    dsimp [edgeStepPair]
    split_ifs with ha hb
    · exfalso
      apply hne
      rcases ha.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hb.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        ext <;> dsimp only <;> omega
    · ring
    · ring
    · ring

/-- Vertex `k` (`j < k`) cannot be connected to both `i` and `j` via vertex-steps, since `k`
arrives only once (`clus_arxiv.tex:599`). -/
lemma vertexStepPair_mul_eq_zero (p : ℝ) {s₂ s₃ : ℕ} (hs₂ : 1 ≤ s₂) (hs₃ : 1 ≤ s₃)
    {i j k : ℕ} (hij : i < j) (ω : PAOmega) :
    vertexStepPair p s₂ j k ω * vertexStepPair p s₃ i k ω = 0 := by
  dsimp [vertexStepPair]
  split_ifs with h2 h3
  · exfalso
    rcases h2 with ⟨hc2, hn2, hx2⟩
    rcases h3 with ⟨hc3, hn3, hx3⟩
    have hsucc2 : paNumVertices p (s₂ + 1) ω = k := by
      rw [paNumVertices_succ p hs₂ ω, ite_eq_left hc2]; omega
    have hsucc3 : paNumVertices p (s₃ + 1) ω = k := by
      rw [paNumVertices_succ p hs₃ ω, ite_eq_left hc3]; omega
    rcases lt_trichotomy s₂ s₃ with hlt | rfl | hgt
    · have hmono := paNumVertices_mono (p := p) (by omega : 1 ≤ s₂ + 1) (by omega : s₂ + 1 ≤ s₃) ω
      omega
    · omega
    · have hmono := paNumVertices_mono (p := p) (by omega : 1 ≤ s₃ + 1) (by omega : s₃ + 1 ≤ s₂) ω
      omega
  · ring
  · ring
  · ring

/-- Six-term distinct-step expansion of the triangle indicator for `1 ≤ i < j < k ≤ t`
(`clus_arxiv.tex:541–599, 631–661`). -/
lemma triple_adj_le_six_terms (p : ℝ) {t : ℕ} (ht : 1 ≤ t) {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (ω : PAOmega) :
    adjInd p t i j ω * adjInd p t j k ω * adjInd p t i k ω ≤
      ∑ s ∈ DistinctSteps t,
        (edgeStepPair p s.1 i j ω * edgeStepPair p s.2.1 j k ω * edgeStepPair p s.2.2 i k ω +
         vertexStepPair p s.1 i j ω * edgeStepPair p s.2.1 j k ω * edgeStepPair p s.2.2 i k ω +
         edgeStepPair p s.1 i j ω * vertexStepPair p s.2.1 j k ω * edgeStepPair p s.2.2 i k ω +
         edgeStepPair p s.1 i j ω * edgeStepPair p s.2.1 j k ω * vertexStepPair p s.2.2 i k ω +
         vertexStepPair p s.1 i j ω * edgeStepPair p s.2.1 j k ω * vertexStepPair p s.2.2 i k ω +
         vertexStepPair p s.1 i j ω * vertexStepPair p s.2.1 j k ω *
           edgeStepPair p s.2.2 i k ω) := by
  classical
  have hik : i < k := hij.trans hjk
  let f₁ : ℕ → ℝ := fun s ↦ edgeStepPair p s i j ω + vertexStepPair p s i j ω
  let f₂ : ℕ → ℝ := fun s ↦ edgeStepPair p s j k ω + vertexStepPair p s j k ω
  let f₃ : ℕ → ℝ := fun s ↦ edgeStepPair p s i k ω + vertexStepPair p s i k ω
  have hf_nn : ∀ r : ℕ, 0 ≤ f₁ r ∧ 0 ≤ f₂ r ∧ 0 ≤ f₃ r := fun r ↦
    ⟨add_nonneg (edgeStepPair_nonneg p r i j ω) (vertexStepPair_nonneg p r i j ω),
     add_nonneg (edgeStepPair_nonneg p r j k ω) (vertexStepPair_nonneg p r j k ω),
     add_nonneg (edgeStepPair_nonneg p r i k ω) (vertexStepPair_nonneg p r i k ω)⟩
  have h1 := adj_ind_le_sum_steps p ht hij ω
  have h2 := adj_ind_le_sum_steps p ht hjk ω
  have h3 := adj_ind_le_sum_steps p ht hik ω
  have h0_jk : 0 ≤ adjInd p t j k ω := by rw [adjInd_def]; split_ifs <;> norm_num
  have h0_ik : 0 ≤ adjInd p t i k ω := by rw [adjInd_def]; split_ifs <;> norm_num
  have hmul_le : adjInd p t i j ω * adjInd p t j k ω * adjInd p t i k ω ≤
      ∑ s ∈ (Finset.Ico 1 t) ×ˢ (Finset.Ico 1 t) ×ˢ (Finset.Ico 1 t),
        f₁ s.1 * f₂ s.2.1 * f₃ s.2.2 := by
    have h12 : adjInd p t i j ω * adjInd p t j k ω ≤
        (∑ s₁ ∈ Finset.Ico 1 t, f₁ s₁) * (∑ s₂ ∈ Finset.Ico 1 t, f₂ s₂) :=
      mul_le_mul h1 h2 h0_jk (Finset.sum_nonneg fun r _ ↦ (hf_nn r).1)
    have h123 : adjInd p t i j ω * adjInd p t j k ω * adjInd p t i k ω ≤
        ((∑ s₁ ∈ Finset.Ico 1 t, f₁ s₁) * (∑ s₂ ∈ Finset.Ico 1 t, f₂ s₂)) *
          (∑ s₃ ∈ Finset.Ico 1 t, f₃ s₃) :=
      mul_le_mul h12 h3 h0_ik
        (mul_nonneg (Finset.sum_nonneg fun r _ ↦ (hf_nn r).1)
          (Finset.sum_nonneg fun r _ ↦ (hf_nn r).2.1))
    refine h123.trans_eq ?_
    simp only [Finset.sum_product, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
    exact Finset.sum_comm
  have hfilter : ∑ s ∈ (Finset.Ico 1 t) ×ˢ (Finset.Ico 1 t) ×ˢ (Finset.Ico 1 t),
      f₁ s.1 * f₂ s.2.1 * f₃ s.2.2 =
      ∑ s ∈ DistinctSteps t, f₁ s.1 * f₂ s.2.1 * f₃ s.2.2 := by
    rw [DistinctSteps, ← Finset.sum_filter_add_sum_filter_not _
      (fun s : ℕ × ℕ × ℕ ↦ s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2)]
    have hzero : ∑ s ∈ ((Finset.Ico 1 t) ×ˢ (Finset.Ico 1 t) ×ˢ (Finset.Ico 1 t)).filter
        (fun s ↦ ¬ (s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2)),
        f₁ s.1 * f₂ s.2.1 * f₃ s.2.2 = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hs
      rcases hs with ⟨⟨hs1, hs2, hs3⟩, hnot⟩
      by_cases h12 : s.1 = s.2.1
      · rw [h12]
        have h := stepPair_mul_eq_zero_of_ne p s.2.1 hij hjk
          (by intro heq; injection heq with h_eq; omega) ω
        dsimp [f₁, f₂]; rw [h, zero_mul]
      · by_cases h13 : s.1 = s.2.2
        · rw [h13]
          have h := stepPair_mul_eq_zero_of_ne p s.2.2 hij hik
            (by intro heq; injection heq with h_eq; omega) ω
          calc f₁ s.2.2 * f₂ s.2.1 * f₃ s.2.2
              = (f₁ s.2.2 * f₃ s.2.2) * f₂ s.2.1 := by ring
            _ = 0 * f₂ s.2.1 := by dsimp [f₁, f₃]; rw [h]
            _ = 0 := zero_mul _
        · have h23 : s.2.1 = s.2.2 := by by_contra hne; exact hnot ⟨h12, h13, hne⟩
          rw [h23]
          have h := stepPair_mul_eq_zero_of_ne p s.2.2 hjk hik
            (by intro heq; injection heq with h_eq; omega) ω
          calc f₁ s.1 * f₂ s.2.2 * f₃ s.2.2
              = f₁ s.1 * (f₂ s.2.2 * f₃ s.2.2) := by ring
            _ = f₁ s.1 * 0 := by dsimp [f₂, f₃]; rw [h]
            _ = 0 := mul_zero _
    rw [hzero, add_zero]
  refine hmul_le.trans (hfilter.le.trans (Finset.sum_le_sum fun s hs ↦ ?_))
  simp only [DistinctSteps, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hs
  have hee : vertexStepPair p s.2.1 j k ω * vertexStepPair p s.2.2 i k ω = 0 :=
    vertexStepPair_mul_eq_zero p hs.1.2.1.1 hs.1.2.2.1 hij ω
  dsimp [f₁, f₂, f₃]
  refine (calc (edgeStepPair p s.1 i j ω + vertexStepPair p s.1 i j ω) *
        (edgeStepPair p s.2.1 j k ω + vertexStepPair p s.2.1 j k ω) *
        (edgeStepPair p s.2.2 i k ω + vertexStepPair p s.2.2 i k ω)
      = (edgeStepPair p s.1 i j ω * edgeStepPair p s.2.1 j k ω * edgeStepPair p s.2.2 i k ω +
         vertexStepPair p s.1 i j ω * edgeStepPair p s.2.1 j k ω * edgeStepPair p s.2.2 i k ω +
         edgeStepPair p s.1 i j ω * vertexStepPair p s.2.1 j k ω * edgeStepPair p s.2.2 i k ω +
         edgeStepPair p s.1 i j ω * edgeStepPair p s.2.1 j k ω * vertexStepPair p s.2.2 i k ω +
         vertexStepPair p s.1 i j ω * edgeStepPair p s.2.1 j k ω * vertexStepPair p s.2.2 i k ω +
         vertexStepPair p s.1 i j ω * vertexStepPair p s.2.1 j k ω * edgeStepPair p s.2.2 i k ω) +
        (edgeStepPair p s.1 i j ω + vertexStepPair p s.1 i j ω) *
          (vertexStepPair p s.2.1 j k ω * vertexStepPair p s.2.2 i k ω) := by ring
    _ = _ := by rw [hee, mul_zero, add_zero]).le

/-! ### High-Probability Degree Envelope `GoodUpTo` (`clus_arxiv.tex:451–459`) -/

/-- Stopping event `{tilde{eta} > s}` that vertices `i, j, k` have degrees bounded by
`constCp p * r ^ (cp p) * Real.log t / v ^ (cp p)` for all `1 ≤ r ≤ s`
(`clus_arxiv.tex:451–459`). -/
def GoodUpTo (p : ℝ) (t i j k s : ℕ) : Set PAOmega :=
  {ω | ∀ r ∈ Finset.Icc 1 s, ∀ v ∈ ({i, j, k} : Finset ℕ),
    ((paGraph p r ω).degree v : ℝ) ≤
      constCp p * (r : ℝ) ^ (cp p) * Real.log (t : ℝ) / (v : ℝ) ^ (cp p)}

lemma measurableSet_goodUpTo (p : ℝ) (t i j k s : ℕ) :
    MeasurableSet[paFiltration s] (GoodUpTo p t i j k s) := by
  have heq : GoodUpTo p t i j k s =
      ⋂ r ∈ Finset.Icc 1 s, ⋂ v ∈ ({i, j, k} : Finset ℕ),
        {ω : PAOmega | ((paGraph p r ω).degree v : ℝ) ≤
          constCp p * (r : ℝ) ^ (cp p) * Real.log (t : ℝ) / (v : ℝ) ^ (cp p)} := by
    ext ω; simp [GoodUpTo]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun r hr ↦ Finset.measurableSet_biInter _ fun v _ ↦ ?_
  have hrs : r ≤ s := (Finset.mem_Icc.mp hr).2
  have hfin : FinAdapted (paFiltration s) (fun ω : PAOmega ↦ ((paGraph p r ω).degree v : ℝ)) := by
    have heq_fn : (fun ω : PAOmega ↦ ((paGraph p r ω).degree v : ℝ)) =
        fun ω ↦ ((paState p r ω).1.degree v : ℝ) := by ext ω; rw [paGraph_def]
    rw [heq_fn]
    exact ((paState_finAdapted p r).mono (paFiltration.mono hrs)).comp fun st ↦ (st.1.degree v : ℝ)
  exact hfin.stronglyMeasurable.measurable measurableSet_Iic

lemma goodUpTo_anti (p : ℝ) (t i j k : ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    GoodUpTo p t i j k s₂ ⊆ GoodUpTo p t i j k s₁ := by
  intro ω hω r hr v hv
  exact hω r (Finset.Icc_subset_Icc_right hs hr) v hv

/-- Tail probability bound `paMeasure.real (GoodUpTo p t i j k t)ᶜ ≤ 3 * (t : ℝ) ^ (-10 : ℝ)`
from `thm_upper_degree` (`clus_arxiv.tex:378–380, 681`). -/
theorem measureReal_compl_goodUpTo_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t)
    {i j k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    paMeasure.real (GoodUpTo p t i j k t)ᶜ ≤ 3 * (t : ℝ) ^ (-10 : ℝ) := by
  let BadV : ℕ → Set PAOmega := fun v ↦ {ω | ∃ r ∈ Finset.Icc 1 t,
    constCp p * (r : ℝ) ^ (cp p) * Real.log (t : ℝ) / (v : ℝ) ^ (cp p) ≤
      ((paGraph p r ω).degree v : ℝ)}
  have hsingle : ∀ v : ℕ, 1 ≤ v → paMeasure.real (BadV v) ≤ (t : ℝ) ^ (-10 : ℝ) :=
    fun v hv1 ↦ constCp_prefix_tail_bound hp0.le hp1.le ht hv1
  have hcompl_sub : (GoodUpTo p t i j k t)ᶜ ⊆ BadV i ∪ (BadV j ∪ BadV k) := by
    intro ω hω
    simp only [GoodUpTo, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    rcases hω with ⟨r, hr, v, hv, hgt⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [Set.mem_union]
    rcases hv with rfl | rfl | rfl
    · exact Or.inl ⟨r, hr, hgt.le⟩
    · exact Or.inr (Or.inl ⟨r, hr, hgt.le⟩)
    · exact Or.inr (Or.inr ⟨r, hr, hgt.le⟩)
  calc paMeasure.real (GoodUpTo p t i j k t)ᶜ
      ≤ paMeasure.real (BadV i ∪ (BadV j ∪ BadV k)) := measureReal_mono hcompl_sub
    _ ≤ paMeasure.real (BadV i) + paMeasure.real (BadV j ∪ BadV k) :=
        measureReal_union_le (μ := paMeasure) _ _
    _ ≤ paMeasure.real (BadV i) + (paMeasure.real (BadV j) + paMeasure.real (BadV k)) := by
        linarith [measureReal_union_le (μ := paMeasure) (BadV j) (BadV k)]
    _ ≤ (t : ℝ) ^ (-10 : ℝ) + ((t : ℝ) ^ (-10 : ℝ) + (t : ℝ) ^ (-10 : ℝ)) := by
        linarith [hsingle i hi, hsingle j hj, hsingle k hk]
    _ = 3 * (t : ℝ) ^ (-10 : ℝ) := by ring

/-! ### Dominating Random Variables and Unified Peeling (`\label{eq:ghdom}`,
`\label{eq:ghefdom}`) -/

/-- Upper probability `p_{s+1}^{u,v}` for edge-step domination (`\label{eq:pijdef}`). -/
noncomputable def probEdgeBar (p : ℝ) (t u v s : ℕ) : ℝ :=
  min 1 (constCp p ^ 2 * (Real.log (t : ℝ)) ^ 2 /
    ((u : ℝ) ^ (cp p) * (v : ℝ) ^ (cp p) * (s : ℝ) ^ p))

/-- Upper probability factor `q_{s+1}^{u,v}` (without arrival indicator) for vertex-step
domination (`\label{eq:qijdef}`). -/
noncomputable def probVertBar (p : ℝ) (t u s : ℕ) : ℝ :=
  min 1 (constCp p * Real.log (t : ℝ) / ((u : ℝ) ^ (cp p) * (s : ℝ) ^ (p / 2)))

/-- Conditional edge-step probability `(1 - p) d_s(u) d_s(v) / (2 s^2)` given `paFiltration s`. -/
noncomputable def condEdgeVal (p : ℝ) (s u v : ℕ) (ω : PAOmega) : ℝ :=
  (1 - p) * ((paGraph p s ω).degree u : ℝ) * ((paGraph p s ω).degree v : ℝ) / (2 * (s : ℝ) ^ 2)

/-- Conditional vertex-step probability `p d_s(u) / (2 s)` given `paFiltration s` and arrival. -/
noncomputable def condVertVal (p : ℝ) (s u : ℕ) (ω : PAOmega) : ℝ :=
  p * ((paGraph p s ω).degree u : ℝ) / (2 * (s : ℝ))

/-- Bernoulli-completed dominating variable `h_{s+1}^{u,v}` for `edgeStepPair` using `auxUnif s`
(`clus_arxiv.tex:443`). -/
noncomputable def domEdgeStep (p : ℝ) (t s u v : ℕ) (ω : PAOmega) : ℝ :=
  let c := condEdgeVal p s u v ω
  let p₀ := probEdgeBar p t u v s
  edgeStepPair p s u v ω +
    (1 - edgeStepPair p s u v ω) * (if auxUnif s ω ≤ (p₀ - c) / (1 - c) then 1 else 0)

/-- Bernoulli-completed dominating variable `f_{s+1}^{u,v}` for `vertexStepPair` using `auxUnif s`
(`clus_arxiv.tex:447`). -/
noncomputable def domVertexStep (p : ℝ) (t s u v : ℕ) (ω : PAOmega) : ℝ :=
  let c := condVertVal p s u ω
  let q₀ := probVertBar p t u s
  indArr p s v ω * (vertexStepPair p s u v ω +
    (1 - vertexStepPair p s u v ω) * (if auxUnif s ω ≤ (q₀ - c) / (1 - c) then 1 else 0))

/-- Unified dominating step factor (`isVert = false` for `domEdgeStep`, `isVert = true` for
`domVertexStep`). -/
noncomputable def stepFactor (p : ℝ) (t : ℕ) (isVert : Bool) (s u v : ℕ) (ω : PAOmega) : ℝ :=
  if isVert then domVertexStep p t s u v ω else domEdgeStep p t s u v ω

/-- Unified upper probability bound (`probEdgeBar` vs `probVertBar`). -/
noncomputable def stepBar (p : ℝ) (t : ℕ) (isVert : Bool) (s u v : ℕ) : ℝ :=
  if isVert then probVertBar p t u s else probEdgeBar p t u v s

/-- Unified residual arrival indicator (`1` for edge-step, `indArr p s v` for vertex-step). -/
noncomputable def stepInd (p : ℝ) (isVert : Bool) (s v : ℕ) (ω : PAOmega) : ℝ :=
  if isVert then indArr p s v ω else 1

theorem edgeStepPair_def (p : ℝ) (s u v : ℕ) (ω : PAOmega) :
    edgeStepPair p s u v ω =
      let G := paGraph p s ω
      let n := paNumVertices p s ω
      let x₁ := pickByDegree G n s (ω (s, 1))
      let x₂ := pickByDegree G n s (ω (s, 2))
      if ¬ ω (s, 0) ≤ p ∧ ((x₁ = u ∧ x₂ = v) ∨ (x₁ = v ∧ x₂ = u)) then 1 else 0 := by
  simp [edgeStepPair]

theorem vertexStepPair_def (p : ℝ) (s u v : ℕ) (ω : PAOmega) :
    vertexStepPair p s u v ω =
      let G := paGraph p s ω
      let n := paNumVertices p s ω
      let x₁ := pickByDegree G n s (ω (s, 1))
      if ω (s, 0) ≤ p ∧ n + 1 = v ∧ x₁ = u then 1 else 0 := by
  simp [vertexStepPair]

theorem indArr_def (p : ℝ) (s v : ℕ) (ω : PAOmega) :
    indArr p s v ω = if paNumVertices p s ω + 1 = v then 1 else 0 := by
  simp [indArr]

theorem postVertices_def (p : ℝ) (a b : ℕ) (ω : PAOmega) :
    postVertices p a b ω = ∑ r ∈ Finset.Ico a b, if ω (r, 0) ≤ p then (1 : ℕ) else 0 := by
  simp [postVertices]

theorem probEdgeBar_def (p : ℝ) (t u v s : ℕ) :
    probEdgeBar p t u v s = min 1 (constCp p ^ 2 * (Real.log (t : ℝ)) ^ 2 /
      ((u : ℝ) ^ (cp p) * (v : ℝ) ^ (cp p) * (s : ℝ) ^ p)) := by
  simp [probEdgeBar]

theorem probVertBar_def (p : ℝ) (t u s : ℕ) :
    probVertBar p t u s =
      min 1 (constCp p * Real.log (t : ℝ) / ((u : ℝ) ^ (cp p) * (s : ℝ) ^ (p / 2))) := by
  simp [probVertBar]

theorem condEdgeVal_def (p : ℝ) (s u v : ℕ) (ω : PAOmega) :
    condEdgeVal p s u v ω =
      (1 - p) * ((paGraph p s ω).degree u : ℝ) * ((paGraph p s ω).degree v : ℝ) /
        (2 * (s : ℝ) ^ 2) := by
  simp [condEdgeVal]

theorem condVertVal_def (p : ℝ) (s u : ℕ) (ω : PAOmega) :
    condVertVal p s u ω = p * ((paGraph p s ω).degree u : ℝ) / (2 * (s : ℝ)) := by
  simp [condVertVal]

theorem domEdgeStep_def (p : ℝ) (t s u v : ℕ) (ω : PAOmega) :
    domEdgeStep p t s u v ω =
      let c := condEdgeVal p s u v ω
      let p₀ := probEdgeBar p t u v s
      edgeStepPair p s u v ω +
        (1 - edgeStepPair p s u v ω) * (if auxUnif s ω ≤ (p₀ - c) / (1 - c) then 1 else 0) := by
  simp [domEdgeStep]

theorem domVertexStep_def (p : ℝ) (t s u v : ℕ) (ω : PAOmega) :
    domVertexStep p t s u v ω =
      let c := condVertVal p s u ω
      let q₀ := probVertBar p t u s
      indArr p s v ω * (vertexStepPair p s u v ω +
        (1 - vertexStepPair p s u v ω) * (if auxUnif s ω ≤ (q₀ - c) / (1 - c) then 1 else 0)) := by
  simp [domVertexStep]

theorem stepFactor_def (p : ℝ) (t : ℕ) (isVert : Bool) (s u v : ℕ) (ω : PAOmega) :
    stepFactor p t isVert s u v ω =
      if isVert then domVertexStep p t s u v ω else domEdgeStep p t s u v ω := by
  simp [stepFactor]

theorem stepBar_def (p : ℝ) (t : ℕ) (isVert : Bool) (s u v : ℕ) :
    stepBar p t isVert s u v = if isVert then probVertBar p t u s else probEdgeBar p t u v s := by
  simp [stepBar]

theorem stepInd_def (p : ℝ) (isVert : Bool) (s v : ℕ) (ω : PAOmega) :
    stepInd p isVert s v ω = if isVert then indArr p s v ω else 1 := by
  simp [stepInd]

theorem distinctSteps_def (t : ℕ) :
    DistinctSteps t = ((Finset.Ico 1 t) ×ˢ (Finset.Ico 1 t) ×ˢ (Finset.Ico 1 t)).filter fun s ↦
      s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2 := by
  simp [DistinctSteps]

theorem goodUpTo_def (p : ℝ) (t i j k s : ℕ) :
    GoodUpTo p t i j k s =
      {ω | ∀ r ∈ Finset.Icc 1 s, ∀ v ∈ ({i, j, k} : Finset ℕ),
        ((paGraph p r ω).degree v : ℝ) ≤
          constCp p * (r : ℝ) ^ (cp p) * Real.log (t : ℝ) / (v : ℝ) ^ (cp p)} := by
  simp [GoodUpTo]

lemma probEdgeBar_nonneg (p : ℝ) (t u v s : ℕ) : 0 ≤ probEdgeBar p t u v s := by
  dsimp [probEdgeBar]
  exact le_min zero_le_one (by positivity)

lemma probEdgeBar_le_one (p : ℝ) (t u v s : ℕ) : probEdgeBar p t u v s ≤ 1 :=
  min_le_left _ _

lemma probVertBar_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t)
    (u s : ℕ) : 0 ≤ probVertBar p t u s := by
  dsimp [probVertBar]
  have hcp := constCp_pos hp0.le hp1.le
  have hlog : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  exact le_min zero_le_one (by positivity)

lemma probVertBar_le_one (p : ℝ) (t u s : ℕ) : probVertBar p t u s ≤ 1 :=
  min_le_left _ _

lemma domEdgeStep_nonneg (p : ℝ) (t s u v : ℕ) (ω : PAOmega) :
    0 ≤ domEdgeStep p t s u v ω := by
  dsimp [domEdgeStep]
  have h0 := edgeStepPair_nonneg p s u v ω
  have h1 := edgeStepPair_le_one p s u v ω
  have hind : 0 ≤ (if auxUnif s ω ≤ (probEdgeBar p t u v s - condEdgeVal p s u v ω) /
      (1 - condEdgeVal p s u v ω) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  nlinarith

lemma domEdgeStep_le_two (p : ℝ) (t s u v : ℕ) (ω : PAOmega) :
    domEdgeStep p t s u v ω ≤ 2 := by
  dsimp [domEdgeStep]
  have h0 := edgeStepPair_nonneg p s u v ω
  have h1 := edgeStepPair_le_one p s u v ω
  have hind : (if auxUnif s ω ≤ (probEdgeBar p t u v s - condEdgeVal p s u v ω) /
      (1 - condEdgeVal p s u v ω) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  nlinarith

lemma edgeStepPair_le_domEdgeStep (p : ℝ) (t s u v : ℕ) (ω : PAOmega) :
    edgeStepPair p s u v ω ≤ domEdgeStep p t s u v ω := by
  dsimp [domEdgeStep]
  have h1 := edgeStepPair_le_one p s u v ω
  have hind : 0 ≤ (if auxUnif s ω ≤ (probEdgeBar p t u v s - condEdgeVal p s u v ω) /
      (1 - condEdgeVal p s u v ω) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  nlinarith

lemma domVertexStep_nonneg (p : ℝ) (t s u v : ℕ) (ω : PAOmega) :
    0 ≤ domVertexStep p t s u v ω := by
  dsimp [domVertexStep]
  have h0 := vertexStepPair_nonneg p s u v ω
  have h1 := vertexStepPair_le_one p s u v ω
  have hi0 := indArr_nonneg p s v ω
  have hind : 0 ≤ (if auxUnif s ω ≤ (probVertBar p t u s - condVertVal p s u ω) /
      (1 - condVertVal p s u ω) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  exact mul_nonneg hi0 (by nlinarith)

lemma domVertexStep_le_two (p : ℝ) (t s u v : ℕ) (ω : PAOmega) :
    domVertexStep p t s u v ω ≤ 2 := by
  dsimp [domVertexStep]
  have h0 := vertexStepPair_nonneg p s u v ω
  have h1 := vertexStepPair_le_one p s u v ω
  have hi0 := indArr_nonneg p s v ω
  have hi1 := indArr_le_one p s v ω
  have hind : (if auxUnif s ω ≤ (probVertBar p t u s - condVertVal p s u ω) /
      (1 - condVertVal p s u ω) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have hinner : vertexStepPair p s u v ω +
      (1 - vertexStepPair p s u v ω) *
        (if auxUnif s ω ≤ (probVertBar p t u s - condVertVal p s u ω) /
          (1 - condVertVal p s u ω) then (1 : ℝ) else 0) ≤ 2 := by nlinarith
  nlinarith

lemma vertexStepPair_le_domVertexStep (p : ℝ) (t s u v : ℕ) (ω : PAOmega) :
    vertexStepPair p s u v ω ≤ domVertexStep p t s u v ω := by
  by_cases h : ω (s, 0) ≤ p ∧ paNumVertices p s ω + 1 = v ∧
      pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, 1)) = u
  · have hv1 : vertexStepPair p s u v ω = 1 := by dsimp [vertexStepPair]; exact ite_eq_left h
    have hi1 : indArr p s v ω = 1 := by dsimp [indArr]; exact ite_eq_left h.2.1
    dsimp [domVertexStep]
    rw [hv1, hi1]
    ring_nf
    exact le_rfl
  · have hv0 : vertexStepPair p s u v ω = 0 := by dsimp [vertexStepPair]; exact ite_eq_right h
    rw [hv0]
    exact domVertexStep_nonneg p t s u v ω

/-- Coordinate index set `{q : ℕ × Fin 4 | t ≤ q.1}` strictly at or after step `t`. -/
def coordSetGe (t : ℕ) : Set (ℕ × Fin 4) := {q | t ≤ q.1}

/-- Future `σ`-algebra generated by coordinates at steps `≥ t`. -/
@[instance_reducible]
def futureSigma (t : ℕ) : MeasurableSpace PAOmega :=
  ⨆ (q : ℕ × Fin 4) (_ : t ≤ q.1),
    MeasurableSpace.comap (fun ω : PAOmega ↦ ω q) inferInstance

lemma futureSigma_le (t : ℕ) : futureSigma t ≤ MeasurableSpace.pi :=
  iSup₂_le fun q _ ↦ (measurable_pi_apply q).comap_le

lemma futureSigma_anti {a b : ℕ} (hab : a ≤ b) : futureSigma b ≤ futureSigma a :=
  iSup₂_le fun q hq ↦ le_iSup₂ (f := fun (q : ℕ × Fin 4) (_ : a ≤ q.1) ↦
    MeasurableSpace.comap (fun ω : PAOmega ↦ ω q) inferInstance) q (hab.trans hq)

lemma measurable_coord_futureSigma {a r : ℕ} (har : a ≤ r) (j : Fin 4) :
    Measurable[futureSigma a] (fun ω : PAOmega ↦ ω (r, j)) :=
  (measurable_iff_comap_le (m₁ := ⨆ (q : ℕ × Fin 4) (_ : a ≤ q.1),
    MeasurableSpace.comap (fun ω : PAOmega ↦ ω q) inferInstance)).mpr
    (le_iSup₂ (f := fun (q : ℕ × Fin 4) (_ : a ≤ q.1) ↦
      MeasurableSpace.comap (fun ω : PAOmega ↦ ω q) inferInstance) (r, j) har)

lemma measurableSet_futureSigma_iff_comap (t : ℕ) {F : Set PAOmega} :
    MeasurableSet[futureSigma t] F ↔
      ∃ C : Set (coordSetGe t → ℝ), MeasurableSet C ∧
        (fun ω : PAOmega ↦ (fun j : coordSetGe t ↦ ω j.1)) ⁻¹' C = F := by
  rw [futureSigma, ← MeasurableSpace.measurableSet_comap]
  congr! 1
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun q hq ↦ ?_
    have hmem : q ∈ coordSetGe t := hq
    have hcomp : (fun ω : PAOmega ↦ ω q) =
        (fun f : coordSetGe t → ℝ ↦ f ⟨q, hmem⟩) ∘
          (fun ω : PAOmega ↦ (fun j : coordSetGe t ↦ ω j.1)) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨q, hmem⟩ : coordSetGe t)).comap_le
  · refine measurable_iff_comap_le.mp ((@measurable_pi_iff PAOmega (coordSetGe t) (fun _ ↦ ℝ)
        (⨆ (q : ℕ × Fin 4) (_ : t ≤ q.1),
          MeasurableSpace.comap (fun ω : PAOmega ↦ ω q) inferInstance)
        (fun _ ↦ inferInstance) _).mpr fun j ↦ ?_)
    have hq : t ≤ j.1.1 := j.2
    exact (measurable_iff_comap_le
      (m₁ := ⨆ (q : ℕ × Fin 4) (_ : t ≤ q.1),
        MeasurableSpace.comap (fun ω : PAOmega ↦ ω q) inferInstance)).mpr
      (le_iSup₂ (f := fun (q : ℕ × Fin 4) (_ : t ≤ q.1) ↦
        MeasurableSpace.comap (fun ω : PAOmega ↦ ω q) inferInstance) j.1 hq)

/-- Factorization of `paMeasure.real` across past (`paFiltration s`), all four step-`s` coordinates
`(s, 0)..(s, 3)`, and future (`futureSigma (s + 1)`). -/
lemma paMeasure_inter_step4_future (s : ℕ) {A : Set PAOmega}
    (hA : MeasurableSet[paFiltration s] A)
    {E₀ E₁ E₂ E₃ : Set ℝ} (hE₀ : MeasurableSet E₀) (hE₁ : MeasurableSet E₁)
    (hE₂ : MeasurableSet E₂) (hE₃ : MeasurableSet E₃)
    {F : Set PAOmega} (hF : MeasurableSet[futureSigma (s + 1)] F) :
    paMeasure.real (A ∩ {ω | ω (s, 0) ∈ E₀} ∩ {ω | ω (s, 1) ∈ E₁} ∩
      {ω | ω (s, 2) ∈ E₂} ∩ {ω | ω (s, 3) ∈ E₃} ∩ F) =
      paMeasure.real A * unitUniform.real E₀ * unitUniform.real E₁ *
        unitUniform.real E₂ * unitUniform.real E₃ * paMeasure.real F := by
  obtain ⟨B, hB, rfl⟩ := (measurableSet_paFiltration_iff_comap s).mp hA
  obtain ⟨C, hC, rfl⟩ := (measurableSet_futureSigma_iff_comap (s + 1)).mp hF
  have hind_coord : iIndepFun (fun (q : ℕ × Fin 4) (ω : PAOmega) ↦ ω q) paMeasure := by
    rw [paMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (by fun_prop)
  let S₁ : Set (ℕ × Fin 4) := coordSetLt s
  let S₂ : Set (ℕ × Fin 4) := ({(s, 0), (s, 1), (s, 2), (s, 3)} : Set (ℕ × Fin 4))
  let S₃ : Set (ℕ × Fin 4) := coordSetGe (s + 1)
  have hdisj12_3 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Set.disjoint_left]
    rintro q (hq1 | hq2) hq3
    · dsimp only [S₁] at hq1
      rw [coordSetLt_def] at hq1
      have hq1' : q.1 < s := hq1
      have hq3' : s + 1 ≤ q.1 := hq3
      omega
    · simp only [S₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq2
      change s + 1 ≤ q.1 at hq3
      rcases hq2 with rfl | rfl | rfl | rfl <;> simp at hq3
  have hdisj1_2 : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro q hq1 hq2
    dsimp only [S₁] at hq1
    rw [coordSetLt_def] at hq1
    simp only [S₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq2
    rcases hq2 with rfl | rfl | rfl | rfl <;> simp at hq1
  have hind_12_3 : IndepFun (fun (ω : PAOmega) (j : (S₁ ∪ S₂ : Set (ℕ × Fin 4))) ↦ ω j.1)
      (fun (ω : PAOmega) (j : S₃) ↦ ω j.1) paMeasure :=
    hind_coord.indepFun_set _ _ hdisj12_3 (fun q ↦ measurable_pi_apply q)
  have hind_1_2 : IndepFun (fun (ω : PAOmega) (j : S₁) ↦ ω j.1)
      (fun (ω : PAOmega) (j : S₂) ↦ ω j.1) paMeasure :=
    hind_coord.indepFun_set _ _ hdisj1_2 (fun q ↦ measurable_pi_apply q)
  let proj1 : ((S₁ ∪ S₂ : Set (ℕ × Fin 4)) → ℝ) → (S₁ → ℝ) :=
    fun g j ↦ g ⟨j.1, Or.inl j.2⟩
  have hproj1 : Measurable proj1 :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (⟨j.1, Or.inl j.2⟩ : (S₁ ∪ S₂ : Set (ℕ × Fin 4)))
  let D : Set ((S₁ ∪ S₂ : Set (ℕ × Fin 4)) → ℝ) :=
    (proj1 ⁻¹' B) ∩
      ((fun g ↦ g ⟨(s, 0), Or.inr (Or.inl rfl)⟩) ⁻¹' E₀) ∩
      ((fun g ↦ g ⟨(s, 1), Or.inr (Or.inr (Or.inl rfl))⟩) ⁻¹' E₁) ∩
      ((fun g ↦ g ⟨(s, 2), Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩) ⁻¹' E₂) ∩
      ((fun g ↦ g ⟨(s, 3), Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩) ⁻¹' E₃)
  have hDm : MeasurableSet D :=
    ((((hproj1 hB).inter (measurable_pi_apply _ hE₀)).inter
      (measurable_pi_apply _ hE₁)).inter (measurable_pi_apply _ hE₂)).inter
      (measurable_pi_apply _ hE₃)
  have hpreD : (fun (ω : PAOmega) (j : (S₁ ∪ S₂ : Set (ℕ × Fin 4))) ↦ ω j.1) ⁻¹' D =
      ((fun (ω : PAOmega) (j : coordSetLt s) ↦ ω j.1) ⁻¹' B) ∩
        {ω : PAOmega | ω (s, 0) ∈ E₀} ∩ {ω : PAOmega | ω (s, 1) ∈ E₁} ∩
        {ω : PAOmega | ω (s, 2) ∈ E₂} ∩ {ω : PAOmega | ω (s, 3) ∈ E₃} := by
    ext ω; simp [D, proj1, S₁, Set.mem_inter_iff]
  have hmul_F : paMeasure ((((fun (ω : PAOmega) (j : coordSetLt s) ↦ ω j.1) ⁻¹' B) ∩
      {ω | ω (s, 0) ∈ E₀} ∩ {ω | ω (s, 1) ∈ E₁} ∩ {ω | ω (s, 2) ∈ E₂} ∩ {ω | ω (s, 3) ∈ E₃}) ∩
      ((fun (ω : PAOmega) (j : S₃) ↦ ω j.1) ⁻¹' C)) =
      paMeasure (((fun (ω : PAOmega) (j : coordSetLt s) ↦ ω j.1) ⁻¹' B) ∩
        {ω | ω (s, 0) ∈ E₀} ∩ {ω | ω (s, 1) ∈ E₁} ∩ {ω | ω (s, 2) ∈ E₂} ∩ {ω | ω (s, 3) ∈ E₃}) *
      paMeasure ((fun (ω : PAOmega) (j : S₃) ↦ ω j.1) ⁻¹' C) := by
    rw [← hpreD]
    exact hind_12_3.measure_inter_preimage_eq_mul D C hDm hC
  let D₂ : Set (S₂ → ℝ) :=
    ((fun g ↦ g ⟨(s, 0), Or.inl rfl⟩) ⁻¹' E₀) ∩
      ((fun g ↦ g ⟨(s, 1), Or.inr (Or.inl rfl)⟩) ⁻¹' E₁) ∩
      ((fun g ↦ g ⟨(s, 2), Or.inr (Or.inr (Or.inl rfl))⟩) ⁻¹' E₂) ∩
      ((fun g ↦ g ⟨(s, 3), Or.inr (Or.inr (Or.inr rfl))⟩) ⁻¹' E₃)
  have hD₂m : MeasurableSet D₂ :=
    (((measurable_pi_apply (⟨(s, 0), Or.inl rfl⟩ : S₂) hE₀).inter
      (measurable_pi_apply (⟨(s, 1), Or.inr (Or.inl rfl)⟩ : S₂) hE₁)).inter
      (measurable_pi_apply (⟨(s, 2), Or.inr (Or.inr (Or.inl rfl))⟩ : S₂) hE₂)).inter
      (measurable_pi_apply (⟨(s, 3), Or.inr (Or.inr (Or.inr rfl))⟩ : S₂) hE₃)
  have hpreD₂ : (fun (ω : PAOmega) (j : S₂) ↦ ω j.1) ⁻¹' D₂ =
      {ω : PAOmega | ω (s, 0) ∈ E₀} ∩ {ω : PAOmega | ω (s, 1) ∈ E₁} ∩
        {ω : PAOmega | ω (s, 2) ∈ E₂} ∩ {ω : PAOmega | ω (s, 3) ∈ E₃} := by
    ext ω; simp [D₂, Set.mem_inter_iff]
  have hmul_A : paMeasure (((fun (ω : PAOmega) (j : coordSetLt s) ↦ ω j.1) ⁻¹' B) ∩
      {ω | ω (s, 0) ∈ E₀} ∩ {ω | ω (s, 1) ∈ E₁} ∩ {ω | ω (s, 2) ∈ E₂} ∩ {ω | ω (s, 3) ∈ E₃}) =
      paMeasure ((fun (ω : PAOmega) (j : coordSetLt s) ↦ ω j.1) ⁻¹' B) *
      paMeasure ({ω | ω (s, 0) ∈ E₀} ∩ {ω | ω (s, 1) ∈ E₁} ∩
        {ω | ω (s, 2) ∈ E₂} ∩ {ω | ω (s, 3) ∈ E₃}) := by
    have hinter5 : ∀ (W X Y Z U : Set PAOmega), W ∩ X ∩ Y ∩ Z ∩ U = W ∩ (X ∩ Y ∩ Z ∩ U) := by
      intro W X Y Z U; ext ω; simp [and_assoc]
    rw [hinter5, ← hpreD₂]
    exact hind_1_2.measure_inter_preimage_eq_mul B D₂ hB hD₂m
  let Fin4 : Finset (ℕ × Fin 4) := {(s, 0), (s, 1), (s, 2), (s, 3)}
  let E : (ℕ × Fin 4) → Set ℝ := fun q ↦
    if q = (s, 0) then E₀ else if q = (s, 1) then E₁ else if q = (s, 2) then E₂ else E₃
  have hEm : ∀ q ∈ Fin4, MeasurableSet (E q) := by
    intro q hq
    simp only [Fin4, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp [E, hE₀, hE₁, hE₂, hE₃]
  have hmul_4 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_coord) Fin4 hEm
  have hinter_4 : (⋂ q ∈ Fin4, (fun ω : PAOmega ↦ ω q) ⁻¹' E q) =
      {ω | ω (s, 0) ∈ E₀} ∩ {ω | ω (s, 1) ∈ E₁} ∩ {ω | ω (s, 2) ∈ E₂} ∩ {ω | ω (s, 3) ∈ E₃} := by
    ext ω
    simp only [Fin4, Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simpa [E] using h (s, 0) (Or.inl rfl)
      · simpa [E] using h (s, 1) (Or.inr (Or.inl rfl))
      · simpa [E] using h (s, 2) (Or.inr (Or.inr (Or.inl rfl)))
      · simpa [E] using h (s, 3) (Or.inr (Or.inr (Or.inr rfl)))
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ q hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp [E, h0, h1, h2, h3]
  rw [hinter_4] at hmul_4
  simp only [Fin4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    E, ↓reduceIte] at hmul_4
  have hcoord : ∀ (j : ℕ × Fin 4) {G : Set ℝ}, MeasurableSet G →
      paMeasure ((fun ω : PAOmega ↦ ω j) ⁻¹' G) = unitUniform G := by
    intro j G hG
    rw [paMeasure_def, ← Measure.map_apply (measurable_pi_apply j) hG,
      Measure.infinitePi_map_eval]
  rw [hcoord (s, 0) hE₀, hcoord (s, 1) hE₁, hcoord (s, 2) hE₂, hcoord (s, 3) hE₃] at hmul_4
  have hall : paMeasure (((fun ω (j : coordSetLt s) ↦ ω j.1) ⁻¹' B) ∩
      {ω | ω (s, 0) ∈ E₀} ∩ {ω | ω (s, 1) ∈ E₁} ∩ {ω | ω (s, 2) ∈ E₂} ∩ {ω | ω (s, 3) ∈ E₃} ∩
      ((fun ω (j : S₃) ↦ ω j.1) ⁻¹' C)) =
      paMeasure ((fun ω (j : coordSetLt s) ↦ ω j.1) ⁻¹' B) *
        (unitUniform E₀ * (unitUniform E₁ * (unitUniform E₂ * unitUniform E₃))) *
        paMeasure ((fun ω (j : S₃) ↦ ω j.1) ⁻¹' C) := by
    rw [hmul_F, hmul_A, hmul_4]
  have hreal := congrArg ENNReal.toReal hall
  simp only [ENNReal.toReal_mul] at hreal
  change paMeasure.real _ = paMeasure.real _ *
    (unitUniform.real _ * (unitUniform.real _ * (unitUniform.real _ * unitUniform.real _))) *
    paMeasure.real _ at hreal
  linarith

end Papers.arxiv_1901_02486

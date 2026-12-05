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

public import Papers.arxiv_1901_02486.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Deterministic Invariants, Normalizing Bounds, and Transition Law

This module establishes the deterministic structural invariants of the preferential attachment
process with edge-steps `(paGraph p t)_{t ≥ 1}`, asymptotic polynomial bounds on the normalizing
product `φ(t)`, the exact `unitUniform` selection probabilities of `pickByDegree`, and the
conditional-expectation transition identity given `paFiltration s`.

## Main declarations

* `paGraph_vertexSet`, `paGraph_edgeSet`, `paNumVertices_pos`, `paNumVertices_le`:
  vertex and edge sets of `paGraph p t ω`.
* `degree_addSingleEdge`, `paGraph_degree_succ`, `paGraph_sum_degree`,
  `paGraph_degree_le_two_mul`, `paGraph_degree_mono`, `paGraph_degree_one_ge_two`:
  exact one-step degree recurrence, handshaking sum `∑_{v=1}^{N_t} d_t(v) = 2t`, monotonicity,
  and deterministic bounds.
* `phi_bounds`: existence of `0 < c₂ ≤ c₁` (depending on `p` only) such that
  `c₂ t^{c_p} ≤ φ(t) ≤ c₁ t^{c_p}` for all `t ≥ 1`.
* `unitUniform_pickByDegree`, `unitUniform_le_p`, `unitUniform_gt_p`: exact preferential-attachment
  selection probabilities under `unitUniform`.

## Source correspondence

Compiled source `clus_arxiv.tex`:
* Section 1.1 (`eq:PArule`, lines 163–172): `paGraph_vertexSet`, `paGraph_edgeSet`,
  `paGraph_sum_degree`, `unitUniform_pickByDegree`.
* Section 2.2 (`def:phi`, lines 257–264, 306): `phi_bounds`, `paGraph_degree_le_two_mul`.
* Section 3 (`eq:upct`, line 370): `numCherries_paGraph_le`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph

namespace Papers.arxiv_1901_02486

/-! ### Deterministic Vertex, Edge, and Degree Invariants -/

/-- Auxiliary combined invariant for `paState p t ω` at `1 ≤ t`. -/
lemma paState_invariants (p : ℝ) :
    ∀ t : ℕ, 1 ≤ t → ∀ ω : PAOmega,
      V(paGraph p t ω) = Set.Icc 1 (paNumVertices p t ω) ∧
      E(paGraph p t ω) = Set.Icc 1 t ∧
      1 ≤ paNumVertices p t ω ∧
      paNumVertices p t ω ≤ t := by
  intro t ht
  induction ht with
  | refl =>
    intro ω
    simp [paGraph_one, paNumVertices_one]
  | @step s hs ih =>
    intro ω
    obtain ⟨hV, hE, hn1, _⟩ := ih ω
    have hst : paState p (s + 1) ω =
        stepGraph p s (paGraph p s ω) (paNumVertices p s ω)
          (ω (s, 0)) (ω (s, 1)) (ω (s, 2)) := paState_succ p hs ω
    have hcond : V(paGraph p s ω) = Set.Icc 1 (paNumVertices p s ω) ∧
        E(paGraph p s ω) = Set.Icc 1 s ∧ 1 ≤ paNumVertices p s ω := ⟨hV, hE, hn1⟩
    rw [paGraph_def, paNumVertices_def, hst, stepGraph_def, dite_eq_left hcond]
    dsimp only
    by_cases hc : ω (s, 0) ≤ p
    · simp only [hc, ↓reduceIte]
      refine ⟨addSingleEdge_vertexSet _ _ _ _ _ _ _ _ _, ?_, by omega, by omega⟩
      rw [addSingleEdge_edgeSet, hE]
      ext e
      simp only [Set.mem_insert_iff, Set.mem_Icc]
      omega
    · simp only [hc, ↓reduceIte]
      refine ⟨addSingleEdge_vertexSet _ _ _ _ _ _ _ _ _, ?_, hn1, by omega⟩
      rw [addSingleEdge_edgeSet, hE]
      ext e
      simp only [Set.mem_insert_iff, Set.mem_Icc]
      omega

/-- Vertex set of `paGraph p t ω` is `Set.Icc 1 (paNumVertices p t ω)` for `1 ≤ t`. -/
lemma paGraph_vertexSet (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    V(paGraph p t ω) = Set.Icc 1 (paNumVertices p t ω) :=
  (paState_invariants p t ht ω).1

/-- Edge set of `paGraph p t ω` is `Set.Icc 1 t` for `1 ≤ t`. -/
lemma paGraph_edgeSet (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    E(paGraph p t ω) = Set.Icc 1 t :=
  (paState_invariants p t ht ω).2.1

/-- At least one vertex is present in `paGraph p t ω` for `1 ≤ t`. -/
lemma paNumVertices_pos (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    1 ≤ paNumVertices p t ω :=
  (paState_invariants p t ht ω).2.2.1

/-- At most `t` vertices are present in `paGraph p t ω` for `1 ≤ t`. -/
lemma paNumVertices_le (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    paNumVertices p t ω ≤ t :=
  (paState_invariants p t ht ω).2.2.2

/-- `V(paGraph p t ω)` is finite for `1 ≤ t`. -/
lemma paGraph_vertexSet_finite (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    V(paGraph p t ω).Finite := by
  rw [paGraph_vertexSet p ht ω]
  exact Set.finite_Icc 1 _

/-- `E(paGraph p t ω)` is finite for `1 ≤ t`. -/
lemma paGraph_edgeSet_finite (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    E(paGraph p t ω).Finite := by
  rw [paGraph_edgeSet p ht ω]
  exact Set.finite_Icc 1 t

/-- Every vertex `v` in `paGraph p t ω` (`1 ≤ t`) has finite incidence set. -/
lemma paGraph_incidenceSet_finite (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (v : ℕ) (ω : PAOmega) :
    ((paGraph p t ω).incidenceSet v).Finite :=
  (paGraph_edgeSet_finite p ht ω).subset ((paGraph p t ω).incidenceSet_subset_edgeSet v)

/-- Adding a single new edge `e ∉ E(G)` between `u` and `w` updates `G.degree v` by
`(if v = u then 1 else 0) + (if v = w then 1 else 0)` for both loops (`u = w`) and
non-loops (`u ≠ w`). -/
lemma degree_addSingleEdge {G : Graph ℕ ℕ} {V : Set ℕ} {e u w : ℕ}
    (hV : V(G) ⊆ V) (hu : u ∈ V) (hw : w ∈ V) (he : e ∉ E(G))
    {v : ℕ} (hfin : (G.incidenceSet v).Finite) :
    (addSingleEdge G V e u w hV hu hw he).degree v =
      G.degree v + (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
  let G' := addSingleEdge G V e u w hV hu hw he
  have hinc_eq : G'.incidenceSet v =
      (if v = u ∨ v = w then {e} else ∅) ∪ G.incidenceSet v := by
    ext f
    simp only [Graph.mem_incidenceSet, Graph.Inc, G', addSingleEdge_isLink_iff, Set.mem_union]
    split_ifs with hvuw
    · simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, ⟨rfl, _⟩ | hlink⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨y, hlink⟩
      · rintro (rfl | ⟨y, hlink⟩)
        · rcases hvuw with rfl | rfl
          · exact ⟨w, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
          · exact ⟨u, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
        · exact ⟨y, Or.inr hlink⟩
    · simp only [Set.mem_empty_iff_false, false_or]
      constructor
      · rintro ⟨y, ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | hlink⟩
        · exact absurd (Or.inl rfl) hvuw
        · exact absurd (Or.inr rfl) hvuw
        · exact ⟨y, hlink⟩
      · rintro ⟨y, hlink⟩
        exact ⟨y, Or.inr hlink⟩
  have hloop_eq : G'.loopSet v =
      (if v = u ∧ u = w then {e} else ∅) ∪ G.loopSet v := by
    ext f
    simp only [Graph.mem_loopSet, ← Graph.isLink_self_iff, G', addSingleEdge_isLink_iff,
      Set.mem_union]
    split_ifs with hvuw
    · rcases hvuw with ⟨rfl, rfl⟩
      simp
    · simp only [Set.mem_empty_iff_false, false_or]
      constructor
      · rintro (⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | hlink)
        · exact absurd ⟨rfl, rfl⟩ hvuw
        · exact absurd ⟨rfl, rfl⟩ hvuw
        · exact hlink
      · exact Or.inr
  have hfin_left1 : (if v = u ∨ v = w then ({e} : Set ℕ) else ∅).Finite := by
    split_ifs <;> simp
  have hfin_left2 : (if v = u ∧ u = w then ({e} : Set ℕ) else ∅).Finite := by
    split_ifs <;> simp
  have hfin' : (G'.incidenceSet v).Finite := by
    rw [hinc_eq]
    exact hfin_left1.union hfin
  have he_not_inc : e ∉ G.incidenceSet v := fun h ↦ he h.edge_mem
  have he_not_loop : e ∉ G.loopSet v := fun h ↦ he h.edge_mem
  have hdisj1 : Disjoint (if v = u ∨ v = w then ({e} : Set ℕ) else ∅) (G.incidenceSet v) := by
    split_ifs <;> simp [he_not_inc]
  have hdisj2 : Disjoint (if v = u ∧ u = w then ({e} : Set ℕ) else ∅) (G.loopSet v) := by
    split_ifs <;> simp [he_not_loop]
  have hinc_card : (G'.incidenceSet v).ncard =
      (if v = u ∨ v = w then 1 else 0) + (G.incidenceSet v).ncard := by
    rw [hinc_eq, Set.ncard_union_eq hdisj1 hfin_left1 hfin]
    split_ifs <;> simp
  have hloop_card : (G'.loopSet v).ncard =
      (if v = u ∧ u = w then 1 else 0) + (G.loopSet v).ncard := by
    rw [hloop_eq, Set.ncard_union_eq hdisj2 hfin_left2
      (hfin.subset (G.loopSet_subset_incidenceSet v))]
    split_ifs <;> simp
  rw [G'.degree_eq_ncard_add_ncard hfin', G.degree_eq_ncard_add_ncard hfin,
    hinc_card, hloop_card]
  split_ifs <;> omega

/-- Exact one-step degree recurrence for `paGraph p (s + 1)` (`1 ≤ s`). -/
lemma paGraph_degree_succ (p : ℝ) {s : ℕ} (hs : 1 ≤ s) (v : ℕ) (ω : PAOmega) :
    let G := paGraph p s ω
    let n := paNumVertices p s ω
    let u := pickByDegree G n s (ω (s, 1))
    let w := pickByDegree G n s (ω (s, 2))
    (paGraph p (s + 1) ω).degree v =
      G.degree v +
        if ω (s, 0) ≤ p then (if v = n + 1 then 1 else 0) + (if v = u then 1 else 0)
        else (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
  intro G n u w
  have hV := paGraph_vertexSet p hs ω
  have hE := paGraph_edgeSet p hs ω
  have hn := paNumVertices_pos p hs ω
  have hfin := paGraph_incidenceSet_finite p hs v ω
  have hcond : V(G) = Set.Icc 1 n ∧ E(G) = Set.Icc 1 s ∧ 1 ≤ n := ⟨hV, hE, hn⟩
  have hst := paState_succ p hs ω
  rw [paGraph_def, hst, stepGraph_def, dite_eq_left hcond]
  dsimp only
  by_cases hc : ω (s, 0) ≤ p
  · simp only [hc, ↓reduceIte]
    exact (degree_addSingleEdge _ _ _ _ hfin).trans (add_assoc _ _ _)
  · simp only [hc, ↓reduceIte]
    exact (degree_addSingleEdge _ _ _ _ hfin).trans (add_assoc _ _ _)

/-- One-step vertex count recurrence for `paNumVertices p (s + 1)` (`1 ≤ s`). -/
lemma paNumVertices_succ (p : ℝ) {s : ℕ} (hs : 1 ≤ s) (ω : PAOmega) :
    paNumVertices p (s + 1) ω =
      paNumVertices p s ω + if ω (s, 0) ≤ p then 1 else 0 := by
  have hcond : V(paGraph p s ω) = Set.Icc 1 (paNumVertices p s ω) ∧
      E(paGraph p s ω) = Set.Icc 1 s ∧ 1 ≤ paNumVertices p s ω :=
    ⟨paGraph_vertexSet p hs ω, paGraph_edgeSet p hs ω, paNumVertices_pos p hs ω⟩
  have hst := paState_succ p hs ω
  rw [paNumVertices_def, hst, stepGraph_def, dite_eq_left hcond]
  dsimp only
  by_cases hc : ω (s, 0) ≤ p <;> simp [hc]

/-- Degree of any vertex outside `Set.Icc 1 (paNumVertices p t ω)` is `0` (`1 ≤ t`). -/
lemma paGraph_degree_eq_zero_of_notMem (p : ℝ) {t : ℕ} (ht : 1 ≤ t) {v : ℕ} (ω : PAOmega)
    (hv : v ∉ Set.Icc 1 (paNumVertices p t ω)) :
    (paGraph p t ω).degree v = 0 := by
  apply (paGraph p t ω).degree_eq_zero_of_notMem
  rwa [paGraph_vertexSet p ht ω]

/-- Total degree sum in `paGraph p t ω` equals `2 * t` for all `t ≥ 1` (`clus_arxiv.tex:245`). -/
lemma paGraph_sum_degree (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    cumDeg (paGraph p t ω) (paNumVertices p t ω) = 2 * t := by
  induction ht with
  | refl =>
    rw [cumDeg_def, paNumVertices_one, Finset.Icc_self, Finset.sum_singleton, paGraph_one,
      Graph.degree_bouquet 1 (Set.finite_singleton 1), Set.ncard_singleton]
  | @step s hs ih =>
    have hn_succ := paNumVertices_succ p hs ω
    have hdeg_succ := fun v ↦ paGraph_degree_succ p hs v ω
    have hn_pos := paNumVertices_pos p hs ω
    let n := paNumVertices p s ω
    let G := paGraph p s ω
    let u := pickByDegree G n s (ω (s, 1))
    let w := pickByDegree G n s (ω (s, 2))
    have hu : u ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr (pickByDegree_mem hn_pos s _)
    have hw : w ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr (pickByDegree_mem hn_pos s _)
    rw [cumDeg_def, hn_succ]
    by_cases hc : ω (s, 0) ≤ p
    · simp only [hc, ↓reduceIte] at hdeg_succ ⊢
      have h_ico : Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) := rfl
      rw [h_ico, Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
      have h_top : (paGraph p (s + 1) ω).degree (n + 1) = 1 := by
        rw [hdeg_succ (n + 1)]
        have h0 : G.degree (n + 1) = 0 :=
          paGraph_degree_eq_zero_of_notMem p hs ω (by simp [n])
        have hnu : n + 1 ≠ u := by
          have := (Finset.mem_Icc.mp hu).2
          omega
        simp [G, n, u, h0, hnu]
      have h_rest : ∑ v ∈ Finset.Icc 1 n, (paGraph p (s + 1) ω).degree v =
          cumDeg G n + 1 := by
        calc ∑ v ∈ Finset.Icc 1 n, (paGraph p (s + 1) ω).degree v
            = ∑ v ∈ Finset.Icc 1 n,
                (G.degree v + ((if v = n + 1 then 1 else 0) + (if v = u then 1 else 0))) := by
              refine Finset.sum_congr rfl fun v _ ↦ hdeg_succ v
          _ = (∑ v ∈ Finset.Icc 1 n, G.degree v) +
                ((∑ v ∈ Finset.Icc 1 n, if v = n + 1 then 1 else 0) +
                 (∑ v ∈ Finset.Icc 1 n, if v = u then 1 else 0)) := by
              simp only [Finset.sum_add_distrib]
          _ = cumDeg G n + (0 + 1) := by
              have h1 : ∑ v ∈ Finset.Icc 1 n, (if v = n + 1 then 1 else 0) = 0 := by
                refine Finset.sum_eq_zero fun v hv ↦ ?_
                have := (Finset.mem_Icc.mp hv).2
                simp [show v ≠ n + 1 by omega]
              rw [h1, Finset.sum_ite_eq' (Finset.Icc 1 n) u (fun _ ↦ 1),
                ite_eq_left hu, ← cumDeg_def]
          _ = cumDeg G n + 1 := by omega
      have h_ico2 : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := rfl
      rw [h_ico2, h_rest, h_top, ih]
      omega
    · simp only [hc, ↓reduceIte, add_zero] at hdeg_succ ⊢
      calc ∑ v ∈ Finset.Icc 1 n, (paGraph p (s + 1) ω).degree v
          = ∑ v ∈ Finset.Icc 1 n,
              (G.degree v + ((if v = u then 1 else 0) + (if v = w then 1 else 0))) := by
            refine Finset.sum_congr rfl fun v _ ↦ hdeg_succ v
        _ = (∑ v ∈ Finset.Icc 1 n, G.degree v) +
              ((∑ v ∈ Finset.Icc 1 n, if v = u then 1 else 0) +
               (∑ v ∈ Finset.Icc 1 n, if v = w then 1 else 0)) := by
            simp only [Finset.sum_add_distrib]
        _ = cumDeg G n + (1 + 1) := by
            rw [Finset.sum_ite_eq' (Finset.Icc 1 n) u (fun _ ↦ 1), ite_eq_left hu,
              Finset.sum_ite_eq' (Finset.Icc 1 n) w (fun _ ↦ 1), ite_eq_left hw, ← cumDeg_def]
        _ = 2 * (s + 1) := by rw [ih]; omega

/-- Deterministic upper bound `d_t(v) ≤ 2 * t` for all `t ≥ 1` (`clus_arxiv.tex:306`). -/
lemma paGraph_degree_le_two_mul (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (v : ℕ) (ω : PAOmega) :
    (paGraph p t ω).degree v ≤ 2 * t := by
  by_cases hv : v ∈ Finset.Icc 1 (paNumVertices p t ω)
  · have hle : (paGraph p t ω).degree v ≤
        ∑ w ∈ Finset.Icc 1 (paNumVertices p t ω), (paGraph p t ω).degree w :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
    rw [← cumDeg_def] at hle
    exact hle.trans_eq (paGraph_sum_degree p ht ω)
  · rw [Finset.mem_Icc] at hv
    rw [paGraph_degree_eq_zero_of_notMem p ht ω (by simp [hv])]
    exact Nat.zero_le _

/-- Degrees are non-decreasing in time: `d_s(v) ≤ d_t(v)` for `1 ≤ s ≤ t`. -/
lemma paGraph_degree_mono (p : ℝ) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (v : ℕ) (ω : PAOmega) :
    (paGraph p s ω).degree v ≤ (paGraph p t ω).degree v := by
  induction hst with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm1 : 1 ≤ m := hs.trans hm
    have hstep := paGraph_degree_succ p hm1 v ω
    dsimp only at hstep
    rw [Nat.succ_eq_add_one, hstep]
    exact ih.trans (Nat.le_add_right _ _)

/-- Vertex `1` has degree `≥ 2` at all times `t ≥ 1`. -/
lemma paGraph_degree_one_ge_two (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    2 ≤ (paGraph p t ω).degree 1 := by
  have h1 : (paGraph p 1 ω).degree 1 = 2 := by
    rw [paGraph_one, Graph.degree_bouquet 1 (Set.finite_singleton 1), Set.ncard_singleton]
  exact h1 ▸ paGraph_degree_mono p le_rfl ht 1 ω

/-- Every vertex `v ∈ Set.Icc 1 (paNumVertices p t ω)` has degree `≥ 1` (`1 ≤ t`). -/
lemma paGraph_degree_pos_of_mem (p : ℝ) {t : ℕ} (ht : 1 ≤ t) {v : ℕ} (ω : PAOmega)
    (hv : v ∈ Set.Icc 1 (paNumVertices p t ω)) :
    1 ≤ (paGraph p t ω).degree v := by
  induction ht with
  | refl =>
    rw [paNumVertices_one, Set.Icc_self, Set.mem_singleton_iff] at hv
    subst hv
    have := paGraph_degree_one_ge_two p le_rfl ω
    omega
  | @step s hs ih =>
    have hn_succ := paNumVertices_succ p hs ω
    have hdeg_succ := paGraph_degree_succ p hs v ω
    dsimp only at hdeg_succ
    rw [hn_succ] at hv
    rw [Nat.succ_eq_add_one, hdeg_succ]
    by_cases hc : ω (s, 0) ≤ p
    · simp only [hc, ↓reduceIte] at hv ⊢
      rw [Set.mem_Icc] at hv
      by_cases htop : v = paNumVertices p s ω + 1
      · subst htop
        simp only [↓reduceIte]
        exact le_add_of_nonneg_of_le (Nat.zero_le _) (Nat.le_add_right 1 _)
      · have hv' : v ∈ Set.Icc 1 (paNumVertices p s ω) := Set.mem_Icc.mpr ⟨hv.1, by omega⟩
        exact (ih hv').trans (Nat.le_add_right _ _)
    · simp only [hc, ↓reduceIte, add_zero] at hv ⊢
      exact (ih hv).trans (Nat.le_add_right _ _)

/-- Upper bound
`numCherries (paGraph p t ω) ≤ ∑ v ∈ Finset.Icc 1 t, ((paGraph p t ω).degree v).choose 2`
(`eq:upct`, `clus_arxiv.tex:370`). -/
lemma numCherries_paGraph_le (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    numCherries (paGraph p t ω) ≤
      ∑ v ∈ Finset.Icc 1 t, ((paGraph p t ω).degree v).choose 2 := by
  rw [numCherries_def]
  have hsub : (Function.support fun v : ℕ ↦ (numNeighbors (paGraph p t ω) v).choose 2) ⊆
      (Finset.Icc 1 t : Set ℕ) := by
    intro v hv
    have hvV := support_choose_two_numNeighbors_subset hv
    rw [paGraph_vertexSet p ht ω, Set.mem_Icc] at hvV
    have hnt := paNumVertices_le p ht ω
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_le_sum fun v _ ↦ Nat.choose_le_choose 2 ?_
  exact numNeighbors_le_degree (paGraph_incidenceSet_finite p ht v ω)

/-! ### Asymptotic Bounds for `φ(t)` (`clus_arxiv.tex:264`) -/

/-- Harmonic sum bounds `Real.log m ≤ ∑_{s=1}^{m-1} 1/s ≤ Real.log m + 1` for `1 ≤ m`. -/
private lemma harmonic_ico_bounds {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m : ℝ) ≤ ∑ s ∈ Finset.Ico 1 m, (1 : ℝ) / (s : ℝ) ∧
    ∑ s ∈ Finset.Ico 1 m, (1 : ℝ) / (s : ℝ) ≤ Real.log (m : ℝ) + 1 := by
  induction hm with
  | refl => simp
  | @step k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hlog_step : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
      rw [← Real.log_div hk1.ne' hk0.ne']
      have h1 : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by field_simp
      rw [h1]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    have hhi : ∑ s ∈ Finset.Ico 1 k, (1 : ℝ) / (s : ℝ) + 1 / (k : ℝ) ≤
        Real.log ((k : ℝ) + 1) + 1 := by
      by_cases hk_eq : k = 1
      · subst hk_eq; norm_num
        exact Real.log_nonneg (by norm_num)
      · have hk2_nat : 2 ≤ k := by
          have : 1 ≤ k := hk
          omega
        have hk2 : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk2_nat
        have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        have hlog_lo : 1 / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k : ℝ) - 1) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hkm1 hk0)
          rw [Real.log_div hkm1.ne' hk0.ne'] at h
          have h1 : 1 - ((k : ℝ) - 1) / (k : ℝ) = 1 / (k : ℝ) := by field_simp; ring
          linarith
        have hlog_k : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 1) :=
          Real.log_le_log hk0 (by linarith)
        have hstrong : ∀ r : ℕ, 2 ≤ r →
            ∑ s ∈ Finset.Ico 1 r, (1 : ℝ) / (s : ℝ) ≤ Real.log ((r : ℝ) - 1) + 1 := by
          intro r hr
          induction hr with
          | refl => simp; norm_num
          | @step q hq ihq =>
            have hq_pos : 1 ≤ q := Nat.le_of_succ_le hq
            rw [Finset.sum_Ico_succ_top hq_pos]
            have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
            have hq2 : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq
            have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
            have hd : 1 / (q : ℝ) ≤ Real.log (q : ℝ) - Real.log ((q : ℝ) - 1) := by
              have h := Real.log_le_sub_one_of_pos (div_pos hqm1 hq0)
              rw [Real.log_div hqm1.ne' hq0.ne'] at h
              have h1 : 1 - ((q : ℝ) - 1) / (q : ℝ) = 1 / (q : ℝ) := by field_simp; ring
              linarith
            push_cast at ihq ⊢
            have hring : (q : ℝ) + 1 - 1 = (q : ℝ) := by ring
            rw [hring]
            linarith
        have hs := hstrong k hk2_nat
        linarith
    push_cast
    exact ⟨by linarith [ih.1], hhi⟩

/-- Reciprocal-square partial sum bound `∑_{s=1}^{m-1} 1/s^2 ≤ 2` for `1 ≤ m`. -/
private lemma inv_sq_ico_le_two {m : ℕ} (hm : 1 ≤ m) :
    ∑ s ∈ Finset.Ico 1 m, (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 2 := by
  have hstrong : ∀ r : ℕ, 1 ≤ r →
      ∑ s ∈ Finset.Ico 1 (r + 1), (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 2 - 1 / (r : ℝ) := by
    intro r hr
    induction hr with
    | refl => simp; norm_num
    | @step q hq ihq =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ q + 1)]
      have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by linarith
      have hd : 1 / (((q : ℝ) + 1) ^ 2) ≤ 1 / (q : ℝ) - 1 / ((q : ℝ) + 1) := by
        have : 1 / (q : ℝ) - 1 / ((q : ℝ) + 1) = 1 / ((q : ℝ) * ((q : ℝ) + 1)) := by
          field_simp; ring
        rw [this]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      push_cast at ihq ⊢
      linarith
  have hsub : Finset.Ico 1 m ⊆ Finset.Ico 1 (m + 1) :=
    Finset.Ico_subset_Ico_right (Nat.le_succ m)
  have hle1 : ∑ s ∈ Finset.Ico 1 m, (1 : ℝ) / ((s : ℝ) ^ 2) ≤
      ∑ s ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / ((s : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpos : 0 < 1 / (m : ℝ) := by positivity
  linarith [hstrong m hm]

/-- For `p < 2`, there exist constants `0 < c₁, c₂` (depending on `p` only) such that
`c₂ * t ^ (cp p) ≤ phi p t ≤ c₁ * t ^ (cp p)` for all `t ≥ 1`. -/
lemma phi_bounds {p : ℝ} (hp : p < 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ t : ℕ, 1 ≤ t →
      c₂ * (t : ℝ) ^ (cp p) ≤ phi p t ∧ phi p t ≤ c₁ * (t : ℝ) ^ (cp p) := by
  have hcp0 : 0 < cp p := cp_pos hp
  refine ⟨Real.exp (cp p * 2), Real.exp (-cp p ^ 2 * 2), Real.exp_pos _, Real.exp_pos _, ?_⟩
  intro t ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hphi_pos : 0 < phi p t := phi_pos hp t
  have hlog_eq : Real.log (phi p t) =
      ∑ s ∈ Finset.Ico 1 t, Real.log (1 + cp p / (s : ℝ)) := by
    rw [phi_def, Real.log_prod]
    intro s hs
    rw [Finset.mem_Ico] at hs
    have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    positivity
  obtain ⟨hharm_lo, hharm_hi⟩ := harmonic_ico_bounds ht
  have hsq_hi := inv_sq_ico_le_two ht
  constructor
  · rw [← Real.exp_log hphi_pos, Real.rpow_def_of_pos ht_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [hlog_eq]
    have hterm : ∀ s ∈ Finset.Ico 1 t,
        cp p / (s : ℝ) - (cp p) ^ 2 / ((s : ℝ) ^ 2) ≤ Real.log (1 + cp p / (s : ℝ)) := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
      set u := cp p / (s : ℝ)
      have hu0 : 0 ≤ u := by positivity
      have hu2 : u ^ 2 = (cp p) ^ 2 / ((s : ℝ) ^ 2) := by dsimp [u]; ring
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + u))
      rw [Real.log_inv] at h
      have h1 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
      have h2 : u - u ^ 2 ≤ u / (1 + u) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith [sq_nonneg u]
      linarith
    have hsum1 : ∑ s ∈ Finset.Ico 1 t, (cp p / (s : ℝ) - (cp p) ^ 2 / ((s : ℝ) ^ 2)) ≤
        ∑ s ∈ Finset.Ico 1 t, Real.log (1 + cp p / (s : ℝ)) :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib] at hsum1
    have hs1 : ∑ s ∈ Finset.Ico 1 t, cp p / (s : ℝ) =
        cp p * ∑ s ∈ Finset.Ico 1 t, (1 : ℝ) / (s : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    have hs2 : ∑ s ∈ Finset.Ico 1 t, (cp p) ^ 2 / ((s : ℝ) ^ 2) =
        (cp p) ^ 2 * ∑ s ∈ Finset.Ico 1 t, (1 : ℝ) / ((s : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hs1, hs2] at hsum1
    nlinarith [sq_nonneg (cp p)]
  · rw [← Real.exp_log hphi_pos, Real.rpow_def_of_pos ht_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [hlog_eq]
    have hterm : ∀ s ∈ Finset.Ico 1 t,
        Real.log (1 + cp p / (s : ℝ)) ≤ cp p / (s : ℝ) := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    have hsum1 : ∑ s ∈ Finset.Ico 1 t, Real.log (1 + cp p / (s : ℝ)) ≤
        cp p * ∑ s ∈ Finset.Ico 1 t, (1 : ℝ) / (s : ℝ) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    nlinarith

/-! ### Deterministic Endpoint Structure at `p = 0` and `p = 1` -/

/-- Finiteness of the set of vertex triangles in `paGraph p t ω` for `1 ≤ t`. -/
lemma finite_paGraph_triangles (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    {s : Finset ℕ | s.card = 3 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → (paGraph p t ω).Adj u v}.Finite := by
  classical
  have hfin := paGraph_vertexSet_finite p ht ω
  refine ((hfin.toFinset.powersetCard 3).finite_toSet).subset ?_
  rintro s ⟨hs3, hadj⟩
  simp only [Finset.mem_coe, Finset.mem_powersetCard]
  refine ⟨fun a ha ↦ hfin.mem_toFinset.mpr ?_, hs3⟩
  obtain ⟨b, hb, hab⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) a
  exact (hadj a ha b hb hab.symm).left_mem

/-- At `p = 0`, if all coins `ω (s, 0)` (`1 ≤ s < t`) are strictly positive, then
`paNumVertices 0 t ω = 1`. -/
lemma paNumVertices_p_zero_eq_one {t : ℕ} (ht : 1 ≤ t) {ω : PAOmega}
    (hω : ∀ s ∈ Finset.Ico 1 t, ¬ ω (s, 0) ≤ 0) :
    paNumVertices 0 t ω = 1 := by
  induction ht with
  | refl => simp
  | @step s hs ih =>
    have hstep := paNumVertices_succ 0 hs ω
    have hcoin : ¬ ω (s, 0) ≤ 0 := hω s (Finset.mem_Ico.mpr ⟨hs, Nat.lt_succ_self s⟩)
    simp only [hcoin, ↓reduceIte, add_zero] at hstep
    exact hstep.trans (ih fun r hr ↦ hω r (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hr).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hr).2⟩))

/-- If `paNumVertices 0 t ω = 1` (`1 ≤ t`), then `paGraph 0 t ω` has no triangles. -/
lemma paGraph_p_zero_numTriangles_eq_zero {t : ℕ} (ht : 1 ≤ t) {ω : PAOmega}
    (hn1 : paNumVertices 0 t ω = 1) :
    numTriangles (paGraph 0 t ω) = 0 := by
  have hV1 : V(paGraph 0 t ω) = {1} := by
    rw [paGraph_vertexSet 0 ht ω, hn1, Set.Icc_self]
  rw [numTriangles_def, Set.ncard_eq_zero (hs := finite_paGraph_triangles 0 ht ω)]
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall]
  intro hs3
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  refine ⟨a, ha, b, hb, hab, fun hadj ↦ ?_⟩
  have ha1 : a ∈ ({1} : Set ℕ) := hV1 ▸ hadj.left_mem
  have hb1 : b ∈ ({1} : Set ℕ) := hV1 ▸ hadj.right_mem
  simp only [Set.mem_singleton_iff] at ha1 hb1
  exact hab (ha1.trans hb1.symm)

/-- Edge-step tree invariant at `p = 1`: every edge `e` in `G` is either the initial self-loop
`e = 1` on vertex `1`, or `2 ≤ e ≤ t` linking vertex `e` to a strictly earlier vertex `< e`. -/
def IsTreeStepEdges (G : Graph ℕ ℕ) (t : ℕ) : Prop :=
  ∀ e x y, G.IsLink e x y →
    (e = 1 ∧ x = 1 ∧ y = 1) ∨ (2 ≤ e ∧ e ≤ t ∧ ((x = e ∧ y < e) ∨ (y = e ∧ x < e)))

/-- At `p = 1`, if all coins `ω (s, 0)` (`1 ≤ s < t`) satisfy `ω (s, 0) ≤ 1`, then
`paNumVertices 1 t ω = t` and `IsTreeStepEdges (paGraph 1 t ω) t`. -/
lemma paGraph_p_one_tree_invariants {t : ℕ} (ht : 1 ≤ t) {ω : PAOmega}
    (hω : ∀ s ∈ Finset.Ico 1 t, ω (s, 0) ≤ 1) :
    paNumVertices 1 t ω = t ∧ IsTreeStepEdges (paGraph 1 t ω) t := by
  induction ht with
  | refl =>
    refine ⟨paNumVertices_one 1 ω, fun e x y hlink ↦ ?_⟩
    rw [paGraph_one, Graph.bouquet_isLink] at hlink
    exact Or.inl ⟨hlink.1, hlink.2⟩
  | @step s hs ih =>
    obtain ⟨ih_n, ih_E⟩ := ih fun r hr ↦ hω r (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hr).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hr).2⟩)
    have hcoin : ω (s, 0) ≤ 1 := hω s (Finset.mem_Ico.mpr ⟨hs, Nat.lt_succ_self s⟩)
    have hn_succ : paNumVertices 1 (s + 1) ω = s + 1 := by
      rw [paNumVertices_succ 1 hs ω, ih_n]; simp [hcoin]
    refine ⟨hn_succ, fun e x y hlink ↦ ?_⟩
    have hcond : V(paGraph 1 s ω) = Set.Icc 1 (paNumVertices 1 s ω) ∧
        E(paGraph 1 s ω) = Set.Icc 1 s ∧ 1 ≤ paNumVertices 1 s ω :=
      ⟨paGraph_vertexSet 1 hs ω, paGraph_edgeSet 1 hs ω, paNumVertices_pos 1 hs ω⟩
    rw [paGraph_def, paState_succ 1 hs ω, stepGraph_def, dite_eq_left hcond] at hlink
    dsimp only at hlink
    simp only [hcoin, ↓reduceIte, addSingleEdge_isLink_iff] at hlink
    rcases hlink with ⟨rfl, hxy⟩ | hold
    · right
      have hu_mem := Set.mem_Icc.mp
        (pickByDegree_mem (G := paGraph 1 s ω) (paNumVertices_pos 1 hs ω) s (ω (s, 1)))
      have hu_le : pickByDegree (paGraph 1 s ω) (paNumVertices 1 s ω) s (ω (s, 1)) ≤ s :=
        hu_mem.2.trans_eq ih_n
      refine ⟨by omega, le_rfl, ?_⟩
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩
    · rcases ih_E e x y hold with h1 | ⟨he2, hes, hxy⟩
      · exact Or.inl h1
      · exact Or.inr ⟨he2, hes.trans (Nat.le_succ s), hxy⟩

/-- Every `paGraph 1 t ω` satisfying `IsTreeStepEdges (paGraph 1 t ω) t` has zero triangles. -/
lemma isTreeStepEdges_numTriangles_eq_zero {t : ℕ} (ht : 1 ≤ t) {ω : PAOmega}
    (htree : IsTreeStepEdges (paGraph 1 t ω) t) :
    numTriangles (paGraph 1 t ω) = 0 := by
  rw [numTriangles_def, Set.ncard_eq_zero (hs := finite_paGraph_triangles 1 ht ω)]
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hs3 hadj
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs3
  have hex_ord : ∃ x y z : ℕ, x ∈ ({a, b, c} : Finset ℕ) ∧
      y ∈ ({a, b, c} : Finset ℕ) ∧ z ∈ ({a, b, c} : Finset ℕ) ∧ x < y ∧ y < z := by
    rcases lt_trichotomy a b with hab_lt | rfl | hba_lt
    · rcases lt_trichotomy b c with hbc_lt | rfl | hcb_lt
      · exact ⟨a, b, c, by simp, by simp, by simp, hab_lt, hbc_lt⟩
      · exact absurd rfl hbc
      · rcases lt_trichotomy a c with hac_lt | rfl | hca_lt
        · exact ⟨a, c, b, by simp, by simp, by simp, hac_lt, hcb_lt⟩
        · exact absurd rfl hac
        · exact ⟨c, a, b, by simp, by simp, by simp, hca_lt, hab_lt⟩
    · exact absurd rfl hab
    · rcases lt_trichotomy a c with hac_lt | rfl | hca_lt
      · exact ⟨b, a, c, by simp, by simp, by simp, hba_lt, hac_lt⟩
      · exact absurd rfl hac
      · rcases lt_trichotomy b c with hbc_lt | rfl | hcb_lt
        · exact ⟨b, c, a, by simp, by simp, by simp, hbc_lt, hca_lt⟩
        · exact absurd rfl hbc
        · exact ⟨c, b, a, by simp, by simp, by simp, hcb_lt, hba_lt⟩
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz⟩ := hex_ord
  obtain ⟨e₁, he₁⟩ := hadj x hx z hz (by omega)
  obtain ⟨e₂, he₂⟩ := hadj y hy z hz (by omega)
  have hze₁ : z = e₁ := by
    rcases htree e₁ x z he₁ with ⟨_, hx1, hz1⟩ | ⟨_, _, ⟨hxe, _⟩ | ⟨hze, _⟩⟩
    · omega
    · omega
    · exact hze
  have hze₂ : z = e₂ := by
    rcases htree e₂ y z he₂ with ⟨_, hy1, hz1⟩ | ⟨_, _, ⟨hye, _⟩ | ⟨hze, _⟩⟩
    · omega
    · omega
    · exact hze
  rw [← hze₁] at he₁
  rw [← hze₂] at he₂
  have hxy_eq : x = y := he₁.left_unique he₂
  omega

/-- For `3 ≤ t`, every `paGraph 1 t ω` satisfying `IsTreeStepEdges (paGraph 1 t ω) t` has at least
one cherry (`1 ≤ numCherries (paGraph 1 t ω)`). -/
lemma isTreeStepEdges_one_le_numCherries {t : ℕ} (ht : 3 ≤ t) {ω : PAOmega}
    (htree : IsTreeStepEdges (paGraph 1 t ω) t) :
    1 ≤ numCherries (paGraph 1 t ω) := by
  have ht1 : 1 ≤ t := by omega
  have hE := paGraph_edgeSet 1 ht1 ω
  have hV := paGraph_vertexSet 1 ht1 ω
  have hfin := paGraph_vertexSet_finite 1 ht1 ω
  have he2_mem : (2 : ℕ) ∈ E(paGraph 1 t ω) := by
    rw [hE]; exact Set.mem_Icc.mpr ⟨by omega, by omega⟩
  have he3_mem : (3 : ℕ) ∈ E(paGraph 1 t ω) := by
    rw [hE]; exact Set.mem_Icc.mpr ⟨by omega, ht⟩
  obtain ⟨x₂, y₂, hlink2⟩ := ((paGraph 1 t ω).edge_mem_iff_exists_isLink 2).mp he2_mem
  obtain ⟨x₃, y₃, hlink3⟩ := ((paGraph 1 t ω).edge_mem_iff_exists_isLink 3).mp he3_mem
  have hx2_ge : 1 ≤ x₂ := ((Set.mem_Icc.mp (hV ▸ hlink2.left_mem)).1)
  have hy2_ge : 1 ≤ y₂ := ((Set.mem_Icc.mp (hV ▸ hlink2.right_mem)).1)
  have hx3_ge : 1 ≤ x₃ := ((Set.mem_Icc.mp (hV ▸ hlink3.left_mem)).1)
  have hy3_ge : 1 ≤ y₃ := ((Set.mem_Icc.mp (hV ▸ hlink3.right_mem)).1)
  have hadj12 : (paGraph 1 t ω).Adj 1 2 := by
    rcases htree 2 x₂ y₂ hlink2 with ⟨h21, _⟩ | ⟨_, _, ⟨rfl, hy⟩ | ⟨rfl, hx⟩⟩
    · omega
    · have : y₂ = 1 := by omega
      subst this; exact ⟨2, hlink2.symm⟩
    · have : x₂ = 1 := by omega
      subst this; exact ⟨2, hlink2⟩
  have htwo_cherry : ∀ v a b : ℕ, v ≠ a → v ≠ b → a ≠ b →
      (paGraph 1 t ω).Adj v a → (paGraph 1 t ω).Adj v b →
      1 ≤ numCherries (paGraph 1 t ω) := by
    intro v a b hva hvb hab hadja hadjb
    have hsub : (({a, b} : Finset ℕ) : Set ℕ) ⊆ distinctNeighbors (paGraph 1 t ω) v := by
      intro w hw
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact mem_distinctNeighbors_iff.mpr ⟨hva, hadja⟩
      · exact mem_distinctNeighbors_iff.mpr ⟨hvb, hadjb⟩
    have hfin_dn : (distinctNeighbors (paGraph 1 t ω) v).Finite :=
      hfin.subset fun _ hw ↦ (mem_distinctNeighbors_iff.mp hw).2.right_mem
    have h2_le : 2 ≤ numNeighbors (paGraph 1 t ω) v := by
      rw [numNeighbors_def, ← Finset.card_pair hab, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub hfin_dn
    have h1_le_ch : 1 ≤ (numNeighbors (paGraph 1 t ω) v).choose 2 := by
      have hchoose : (2 : ℕ).choose 2 ≤ (numNeighbors (paGraph 1 t ω) v).choose 2 :=
        Nat.choose_le_choose 2 h2_le
      simpa using hchoose
    exact h1_le_ch.trans (choose_two_numNeighbors_le_numCherries hfin v)
  rcases htree 3 x₃ y₃ hlink3 with ⟨h31, _⟩ | ⟨_, _, ⟨rfl, hy⟩ | ⟨rfl, hx⟩⟩
  · omega
  · have hy_cases : y₃ = 1 ∨ y₃ = 2 := by omega
    rcases hy_cases with rfl | rfl
    · exact htwo_cherry 1 2 3 (by omega) (by omega) (by omega) hadj12 ⟨3, hlink3.symm⟩
    · exact htwo_cherry 2 1 3 (by omega) (by omega) (by omega) hadj12.symm ⟨3, hlink3.symm⟩
  · have hx_cases : x₃ = 1 ∨ x₃ = 2 := by omega
    rcases hx_cases with rfl | rfl
    · exact htwo_cherry 1 2 3 (by omega) (by omega) (by omega) hadj12 ⟨3, hlink3⟩
    · exact htwo_cherry 2 1 3 (by omega) (by omega) (by omega) hadj12.symm ⟨3, hlink3⟩

end Papers.arxiv_1901_02486

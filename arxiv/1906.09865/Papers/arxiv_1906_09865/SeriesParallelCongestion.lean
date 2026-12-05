module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Nickerl, "The Minimum Tollbooth
   Problem in Atomic Network Congestion Games with Unsplittable Flows", arXiv:1906.09865,
   https://arxiv.org/abs/1906.09865. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1906_09865.SeriesParallelGraph
import Mathlib.Tactic.Linarith

/-!
# Section 4: Exact Latency and Congestion Lemmas for `satSPGame`

This module establishes support-uniqueness, exact edge latency lookup lemmas, and exact
congestion formulas under `satSPState` for the series-parallel reduction `satSPGame`.

## Main results

* `Papers.arxiv_1906_09865.walk_edges_eq_of_support_eq`
* `Papers.arxiv_1906_09865.implementsState_congr_of_pathEdges`
* `Papers.arxiv_1906_09865.satSPState_congestion_s_d0`
* `Papers.arxiv_1906_09865.satSPState_congestion_s_dj`
* `Papers.arxiv_1906_09865.satSPState_congestion_alpha`
* `Papers.arxiv_1906_09865.satSPState_congestion_beta`
-/

public section

namespace Papers.arxiv_1906_09865

open Cslib.Complexity Cslib.GameTheory Cslib.Logic.PL

/-! ### Support Uniqueness: Matching `statePaths` Determines `pathEdges` and Nash Equilibria -/

private theorem walk_edges_eq_zipWith {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) :
    w.edges = w.support.zipWith (fun a b => s(a, b)) w.support.tail := by
  induction w with
  | nil => rfl
  | @cons a b c h p ih =>
    cases hs : p.support with
    | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil p)
    | cons x xs =>
      have hhd := SimpleGraph.Walk.head_support p
      simp only [hs, List.head_cons] at hhd
      subst hhd
      simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons, hs,
        List.tail_cons, List.zipWith_cons_cons, ih]

theorem walk_edges_eq_of_support_eq {V : Type*} {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    (w₁ : G.Walk u₁ v₁) (w₂ : G.Walk u₂ v₂) (h : w₁.support = w₂.support) :
    w₁.edges = w₂.edges := by
  rw [walk_edges_eq_zipWith w₁, walk_edges_eq_zipWith w₂, h]

theorem implementsState_congr_of_pathEdges {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq V] (Γ : AtomicNetworkCongestionGame ι V) (θ : TollVector V)
    {S₁ S₂ : Γ.State} (heq : ∀ i, Γ.pathEdges (S₁ i) = Γ.pathEdges (S₂ i)) :
    Γ.ImplementsState θ S₁ ↔ Γ.ImplementsState θ S₂ := by
  have hcong : ∀ S₁' S₂' : Γ.State, (∀ r, Γ.pathEdges (S₁' r) = Γ.pathEdges (S₂' r)) →
      ∀ e, Γ.congestion S₁' e = Γ.congestion S₂' e := by
    intro S₁' S₂' h' e
    change (Finset.univ.filter fun r => e ∈ Γ.pathEdges (S₁' r)).card =
      (Finset.univ.filter fun r => e ∈ Γ.pathEdges (S₂' r)).card
    congr 1; ext r; rw [Finset.mem_filter, Finset.mem_filter, h' r]
  have hcost : ∀ S₁' S₂' : Γ.State, (∀ r, Γ.pathEdges (S₁' r) = Γ.pathEdges (S₂' r)) →
      ∀ i, (Γ.withTolls θ).playerCost i S₁' = (Γ.withTolls θ).playerCost i S₂' := by
    intro S₁' S₂' h' i
    rw [AtomicNetworkCongestionGame.withTolls_playerCost,
      AtomicNetworkCongestionGame.withTolls_playerCost, h' i]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hcong S₁' S₂' h' e]
  rw [implementsState_iff, implementsState_iff]
  constructor
  · intro h i p'
    have h1 := h i p'
    have hc1 := hcost S₁ S₂ heq i
    have hupd : ∀ r, Γ.pathEdges (Function.update S₁ i p' r) =
        Γ.pathEdges (Function.update S₂ i p' r) := fun r => by
      by_cases hr : r = i
      · subst hr; simp
      · simp [Function.update_of_ne hr, heq r]
    have hc2 := hcost _ _ hupd i
    exact le_trans (le_of_eq hc1.symm) (le_trans h1 (le_of_eq hc2))
  · intro h i p'
    have h1 := h i p'
    have hc1 := hcost S₁ S₂ heq i
    have hupd : ∀ r, Γ.pathEdges (Function.update S₁ i p' r) =
        Γ.pathEdges (Function.update S₂ i p' r) := fun r => by
      by_cases hr : r = i
      · subst hr; simp
      · simp [Function.update_of_ne hr, heq r]
    have hc2 := hcost _ _ hupd i
    exact le_trans (le_of_eq hc1) (le_trans h1 (le_of_eq hc2.symm))

/-! ### Exact Latency Lookup Lemmas for `satSPGame` -/

private theorem satSPGame_edges_unique (vars : List ℕ) (ψ : CNF ℕ)
    {ed₁ ed₂ : EncodedEdge} (h₁ : ed₁ ∈ (satSPGame vars ψ).edges)
    (h₂ : ed₂ ∈ (satSPGame vars ψ).edges)
    (hsym : s(ed₁.u, ed₁.v) = s(ed₂.u, ed₂.v)) :
    ed₁.lat = ed₂.lat := by
  have hmem : ∀ ed ∈ (satSPGame vars ψ).edges,
      (ed.u = 0 ∧ ed.v = ψ.length + 3 + 5 * vars.length ∧
        ed.lat = EncodedLatency.const vars.length) ∨
      (ed.u = ψ.length + 3 + 5 * vars.length ∧ ed.v = ψ.length + 2 + 5 * vars.length ∧
        ed.lat = EncodedLatency.const 0) ∨
      (ed.u = 0 ∧ ed.v = 1 ∧
        ed.lat = EncodedLatency.threshold 0 vars.length (spBigM vars.length)) ∨
      (ed.u = 1 ∧ ed.v = ψ.length + 2 ∧ ed.lat = EncodedLatency.const 0) ∨
      (∃ j < ψ.length, ed.u = 0 ∧ ed.v = 1 + (j + 1) ∧
        ed.lat = EncodedLatency.threshold (vars.length + 1 - clauseEffLen vars (ψ.getD j [])) 1
          (spBigM vars.length)) ∨
      (∃ j < ψ.length, ed.u = 1 + (j + 1) ∧ ed.v = ψ.length + 2 ∧
        ed.lat = EncodedLatency.const 0) ∨
      (∃ i < vars.length,
        (ed.u = ψ.length + 2 + 5 * i ∧ ed.v = ψ.length + 2 + 5 * i + 1 ∧
          ed.lat = EncodedLatency.const 0) ∨
        (ed.u = ψ.length + 2 + 5 * i ∧ ed.v = ψ.length + 2 + 5 * i + 2 ∧
          ed.lat = EncodedLatency.threshold 0 (spCapAlpha vars.length ψ (vars.getD i 0))
            (spBigM vars.length)) ∨
        (ed.u = ψ.length + 2 + 5 * i + 2 ∧ ed.v = ψ.length + 2 + 5 * i + 1 ∧
          ed.lat = EncodedLatency.const 0) ∨
        (ed.u = ψ.length + 2 + 5 * i + 1 ∧ ed.v = ψ.length + 2 + 5 * (i + 1) ∧
          ed.lat = EncodedLatency.const 0) ∨
        (ed.u = ψ.length + 2 + 5 * i + 1 ∧ ed.v = ψ.length + 2 + 5 * i + 3 ∧
          ed.lat = EncodedLatency.threshold 0 (spCapBeta vars.length ψ (vars.getD i 0))
            (spBigM vars.length)) ∨
        (ed.u = ψ.length + 2 + 5 * i + 3 ∧ ed.v = ψ.length + 2 + 5 * (i + 1) ∧
          ed.lat = EncodedLatency.const 0) ∨
        (ed.u = ψ.length + 2 + 5 * i ∧ ed.v = ψ.length + 2 + 5 * i + 4 ∧
          ed.lat = EncodedLatency.const 1) ∨
        (ed.u = ψ.length + 2 + 5 * i + 4 ∧ ed.v = ψ.length + 2 + 5 * (i + 1) ∧
          ed.lat = EncodedLatency.const 0)) := by
    intro ed hed
    simp only [spDEdges_eq_append, spBlockEdges_eq_list, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hed
    rcases hed with ((rfl | rfl) | ((rfl | rfl) | ⟨j, hj, rfl | rfl⟩)) |
      ⟨i, hi, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, Or.inl ⟨rfl, rfl, rfl⟩⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, hi, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))⟩)))))
  rw [Sym2.eq_iff] at hsym
  have h1 := hmem ed₁ h₁
  have h2 := hmem ed₂ h₂
  rcases h1 with ⟨hu1, hv1, hl1⟩ | ⟨hu1, hv1, hl1⟩ | ⟨hu1, hv1, hl1⟩ | ⟨hu1, hv1, hl1⟩ |
    ⟨j1, hj1, hu1, hv1, hl1⟩ | ⟨j1, hj1, hu1, hv1, hl1⟩ | ⟨i1, hi1, hb1⟩
  · rcases h2 with ⟨_, _, hl2⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ |
      ⟨j2, hj2, hu2, hv2, _⟩ | ⟨j2, hj2, hu2, hv2, _⟩ | ⟨i2, hi2, hb2⟩
    · rw [hl1, hl2]
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases hb2 with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ |
        ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ <;> omega
  · rcases h2 with ⟨hu2, hv2, _⟩ | ⟨_, _, hl2⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ |
      ⟨j2, hj2, hu2, hv2, _⟩ | ⟨j2, hj2, hu2, hv2, _⟩ | ⟨i2, hi2, hb2⟩
    · omega
    · rw [hl1, hl2]
    · omega
    · omega
    · omega
    · omega
    · rcases hb2 with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ |
        ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ <;> omega
  · rcases h2 with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨_, _, hl2⟩ | ⟨hu2, hv2, _⟩ |
      ⟨j2, hj2, hu2, hv2, _⟩ | ⟨j2, hj2, hu2, hv2, _⟩ | ⟨i2, hi2, hb2⟩
    · omega
    · omega
    · rw [hl1, hl2]
    · omega
    · omega
    · omega
    · rcases hb2 with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ |
        ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ <;> omega
  · rcases h2 with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨_, _, hl2⟩ |
      ⟨j2, hj2, hu2, hv2, _⟩ | ⟨j2, hj2, hu2, hv2, _⟩ | ⟨i2, hi2, hb2⟩
    · omega
    · omega
    · omega
    · rw [hl1, hl2]
    · omega
    · omega
    · rcases hb2 with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ |
        ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ <;> omega
  · rcases h2 with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ |
      ⟨j2, hj2, hu2, hv2, hl2⟩ | ⟨j2, hj2, hu2, hv2, _⟩ | ⟨i2, hi2, hb2⟩
    · omega
    · omega
    · omega
    · omega
    · have hj_eq : j1 = j2 := by omega
      subst hj_eq; rw [hl1, hl2]
    · omega
    · rcases hb2 with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ |
        ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ <;> omega
  · rcases h2 with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ |
      ⟨j2, hj2, hu2, hv2, _⟩ | ⟨_, _, _, _, hl2⟩ | ⟨i2, hi2, hb2⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hl1, hl2]
    · rcases hb2 with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ |
        ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ <;> omega
  · rcases h2 with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, _⟩ |
      ⟨j2, hj2, hu2, hv2, _⟩ | ⟨j2, hj2, hu2, hv2, _⟩ | ⟨i2, hi2, hb2⟩
    · rcases hb1 with ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ |
        ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ <;> omega
    · rcases hb1 with ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ |
        ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ <;> omega
    · rcases hb1 with ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ |
        ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ <;> omega
    · rcases hb1 with ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ |
        ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ <;> omega
    · rcases hb1 with ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ |
        ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ <;> omega
    · rcases hb1 with ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ |
        ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ | ⟨hu1, hv1, _⟩ <;> omega
    · rcases hb1 with ⟨hu1, hv1, hl1⟩ | ⟨hu1, hv1, hl1⟩ | ⟨hu1, hv1, hl1⟩ | ⟨hu1, hv1, hl1⟩ |
        ⟨hu1, hv1, hl1⟩ | ⟨hu1, hv1, hl1⟩ | ⟨hu1, hv1, hl1⟩ | ⟨hu1, hv1, hl1⟩ <;>
      rcases hb2 with ⟨hu2, hv2, hl2⟩ | ⟨hu2, hv2, hl2⟩ | ⟨hu2, hv2, hl2⟩ | ⟨hu2, hv2, hl2⟩ |
        ⟨hu2, hv2, hl2⟩ | ⟨hu2, hv2, hl2⟩ | ⟨hu2, hv2, hl2⟩ | ⟨hu2, hv2, hl2⟩
      all_goals
        first
        | (rw [hl1, hl2]; done)
        | (have hi_eq : i1 = i2 := by omega
           subst hi_eq; rw [hl1, hl2]; done)
        | omega

theorem satSPGame_lookup_of_mem (vars : List ℕ) (ψ : CNF ℕ)
    {u v : ℕ} {lat : EncodedLatency}
    (hmem : (⟨u, v, lat⟩ : EncodedEdge) ∈ (satSPGame vars ψ).edges)
    (hu : u < (satSPGame vars ψ).numVertices) (hv : v < (satSPGame vars ψ).numVertices) :
    (satSPGame vars ψ).lookupLatency s(⟨u, hu⟩, ⟨v, hv⟩) = lat :=
  lookupLatency_eq_of_mem_of_unique (satSPGame vars ψ) ⟨u, v, lat⟩ hmem hu hv fun _ h' hs =>
    satSPGame_edges_unique vars ψ h' hmem hs

theorem satSPGame_lat_s_z (vars : List ℕ) (ψ : CNF ℕ) (k : ℕ) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).latency
      s(⟨spVS, by grind⟩,
        ⟨spVZ ψ.length vars.length, by grind⟩) k =
      (vars.length : ℝ) := by
  change (((satSPGame vars ψ).lookupLatency _).eval k : ℝ) = _
  have hmem : (⟨spVS, spVZ ψ.length vars.length, EncodedLatency.const vars.length⟩ : EncodedEdge) ∈
      (satSPGame vars ψ).edges := by simp
  rw [satSPGame_lookup_of_mem vars ψ hmem, EncodedLatency.eval_const]

theorem satSPGame_lat_z_t (vars : List ℕ) (ψ : CNF ℕ) (k : ℕ) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).latency
      s(⟨spVZ ψ.length vars.length, by grind⟩,
        ⟨spVT ψ.length vars.length, by grind⟩) k =
      0 := by
  change (((satSPGame vars ψ).lookupLatency _).eval k : ℝ) = 0
  have hmem : (⟨spVZ ψ.length vars.length, spVT ψ.length vars.length,
      EncodedLatency.const 0⟩ : EncodedEdge) ∈ (satSPGame vars ψ).edges := by simp
  rw [satSPGame_lookup_of_mem vars ψ hmem, EncodedLatency.eval_const]; norm_num

theorem satSPGame_lat_s_d0 (vars : List ℕ) (ψ : CNF ℕ) (k : ℕ) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).latency
      s(⟨spVS, by grind⟩,
        ⟨spVD 0, by grind⟩) k =
      ((EncodedLatency.threshold 0 vars.length (spBigM vars.length)).eval k : ℝ) := by
  change (((satSPGame vars ψ).lookupLatency _).eval k : ℝ) = _
  have hmem : (⟨spVS, spVD 0, EncodedLatency.threshold 0 vars.length (spBigM vars.length)⟩ :
      EncodedEdge) ∈ (satSPGame vars ψ).edges := by simp [spDEdges_eq_append]
  rw [satSPGame_lookup_of_mem vars ψ hmem]

theorem satSPGame_lat_d_u0 (vars : List ℕ) (ψ : CNF ℕ) {r : ℕ} (hr : r ≤ ψ.length) (k : ℕ) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).latency
      s(⟨spVD r, by grind⟩,
        ⟨spVU ψ.length 0, by grind⟩) k = 0 := by
  change (((satSPGame vars ψ).lookupLatency _).eval k : ℝ) = 0
  have hmem : (⟨spVD r, spVU ψ.length 0, EncodedLatency.const 0⟩ : EncodedEdge) ∈
      (satSPGame vars ψ).edges := by
    cases r with
    | zero => simp [spDEdges_eq_append]
    | succ j =>
      simp only [spDEdges_eq_append, List.mem_append, List.mem_cons, List.mem_flatMap,
        List.mem_range]
      exact Or.inl (Or.inr (Or.inr ⟨j, by omega, Or.inr (Or.inl rfl)⟩))
  rw [satSPGame_lookup_of_mem vars ψ hmem, EncodedLatency.eval_const]; norm_num

theorem satSPGame_lat_s_dj (vars : List ℕ) (ψ : CNF ℕ) {j : ℕ} (hj : j < ψ.length) (k : ℕ) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).latency
      s(⟨spVS, by grind⟩,
        ⟨spVD (j + 1), by grind⟩) k =
      ((EncodedLatency.threshold (vars.length + 1 - clauseEffLen vars (ψ.getD j [])) 1
        (spBigM vars.length)).eval k : ℝ) := by
  change (((satSPGame vars ψ).lookupLatency _).eval k : ℝ) = _
  have hmem : (⟨spVS, spVD (j + 1),
      EncodedLatency.threshold (vars.length + 1 - clauseEffLen vars (ψ.getD j [])) 1
        (spBigM vars.length)⟩ : EncodedEdge) ∈ (satSPGame vars ψ).edges := by
    simp only [spDEdges_eq_append, List.mem_append, List.mem_cons, List.mem_flatMap,
      List.mem_range]
    exact Or.inl (Or.inr (Or.inr ⟨j, hj, Or.inl rfl⟩))
  rw [satSPGame_lookup_of_mem vars ψ hmem]

theorem satSPGame_lat_u_w (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length)
    (k : ℕ) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).latency
      s(⟨spVU ψ.length i, by grind⟩,
        ⟨spVW ψ.length i, by grind⟩) k = 0 := by
  change (((satSPGame vars ψ).lookupLatency _).eval k : ℝ) = 0
  have hmem : (⟨spVU ψ.length i, spVW ψ.length i, EncodedLatency.const 0⟩ : EncodedEdge) ∈
      (satSPGame vars ψ).edges := by
    simp only [spBlockEdges_eq_list, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons]
    exact Or.inr ⟨i, hi, Or.inl rfl⟩
  rw [satSPGame_lookup_of_mem vars ψ hmem, EncodedLatency.eval_const]; norm_num

theorem satSPGame_lat_u_alpha (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length)
    (k : ℕ) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).latency
      s(⟨spVU ψ.length i, by grind⟩,
        ⟨spVAlpha ψ.length i, by grind⟩) k =
      ((EncodedLatency.threshold 0 (spCapAlpha vars.length ψ (vars.getD i 0))
        (spBigM vars.length)).eval k : ℝ) := by
  change (((satSPGame vars ψ).lookupLatency _).eval k : ℝ) = _
  have hmem : (⟨spVU ψ.length i, spVAlpha ψ.length i,
      EncodedLatency.threshold 0 (spCapAlpha vars.length ψ (vars.getD i 0))
        (spBigM vars.length)⟩ : EncodedEdge) ∈ (satSPGame vars ψ).edges := by
    simp only [spBlockEdges_eq_list, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons]
    exact Or.inr ⟨i, hi, Or.inr (Or.inl rfl)⟩
  rw [satSPGame_lookup_of_mem vars ψ hmem]

theorem satSPGame_lat_alpha_w (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length)
    (k : ℕ) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).latency
      s(⟨spVAlpha ψ.length i, by grind⟩,
        ⟨spVW ψ.length i, by grind⟩) k = 0 := by
  change (((satSPGame vars ψ).lookupLatency _).eval k : ℝ) = 0
  have hmem : (⟨spVAlpha ψ.length i, spVW ψ.length i, EncodedLatency.const 0⟩ : EncodedEdge) ∈
      (satSPGame vars ψ).edges := by
    simp only [spBlockEdges_eq_list, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons]
    exact Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inl rfl))⟩
  rw [satSPGame_lookup_of_mem vars ψ hmem, EncodedLatency.eval_const]; norm_num

theorem satSPGame_lat_w_u1 (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length)
    (k : ℕ) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).latency
      s(⟨spVW ψ.length i, by grind⟩,
        ⟨spVU ψ.length (i + 1), by grind⟩) k = 0 := by
  change (((satSPGame vars ψ).lookupLatency _).eval k : ℝ) = 0
  have hmem : (⟨spVW ψ.length i, spVU ψ.length (i + 1), EncodedLatency.const 0⟩ : EncodedEdge) ∈
      (satSPGame vars ψ).edges := by
    simp only [spBlockEdges_eq_list, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons]
    exact Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  rw [satSPGame_lookup_of_mem vars ψ hmem, EncodedLatency.eval_const]; norm_num

theorem satSPGame_lat_w_beta (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length)
    (k : ℕ) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).latency
      s(⟨spVW ψ.length i, by grind⟩,
        ⟨spVBeta ψ.length i, by grind⟩) k =
      ((EncodedLatency.threshold 0 (spCapBeta vars.length ψ (vars.getD i 0))
        (spBigM vars.length)).eval k : ℝ) := by
  change (((satSPGame vars ψ).lookupLatency _).eval k : ℝ) = _
  have hmem : (⟨spVW ψ.length i, spVBeta ψ.length i,
      EncodedLatency.threshold 0 (spCapBeta vars.length ψ (vars.getD i 0))
        (spBigM vars.length)⟩ : EncodedEdge) ∈ (satSPGame vars ψ).edges := by
    simp only [spBlockEdges_eq_list, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons]
    exact Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  rw [satSPGame_lookup_of_mem vars ψ hmem]

theorem satSPGame_lat_beta_u1 (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length)
    (k : ℕ) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).latency
      s(⟨spVBeta ψ.length i, by grind⟩,
        ⟨spVU ψ.length (i + 1), by grind⟩) k = 0 := by
  change (((satSPGame vars ψ).lookupLatency _).eval k : ℝ) = 0
  have hmem : (⟨spVBeta ψ.length i, spVU ψ.length (i + 1), EncodedLatency.const 0⟩ : EncodedEdge) ∈
      (satSPGame vars ψ).edges := by
    simp only [spBlockEdges_eq_list, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons]
    exact Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
  rw [satSPGame_lookup_of_mem vars ψ hmem, EncodedLatency.eval_const]; norm_num

theorem satSPGame_lat_u_gamma (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length)
    (k : ℕ) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).latency
      s(⟨spVU ψ.length i, by grind⟩,
        ⟨spVGamma ψ.length i, by grind⟩) k =
      1 := by
  change (((satSPGame vars ψ).lookupLatency _).eval k : ℝ) = 1
  have hmem : (⟨spVU ψ.length i, spVGamma ψ.length i, EncodedLatency.const 1⟩ : EncodedEdge) ∈
      (satSPGame vars ψ).edges := by
    simp only [spBlockEdges_eq_list, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons]
    exact Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
  rw [satSPGame_lookup_of_mem vars ψ hmem, EncodedLatency.eval_const]; norm_num

theorem satSPGame_lat_gamma_u1 (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length)
    (k : ℕ) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).latency
      s(⟨spVGamma ψ.length i, by grind⟩,
        ⟨spVU ψ.length (i + 1), by grind⟩) k = 0 := by
  change (((satSPGame vars ψ).lookupLatency _).eval k : ℝ) = 0
  have hmem : (⟨spVGamma ψ.length i, spVU ψ.length (i + 1),
      EncodedLatency.const 0⟩ : EncodedEdge) ∈ (satSPGame vars ψ).edges := by
    simp only [spBlockEdges_eq_list, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩
  rw [satSPGame_lookup_of_mem vars ψ hmem, EncodedLatency.eval_const]; norm_num

/-! ### Edge Membership & Congestion Under `satSPState` -/

/-- Witness player `p_k` (`0 ≤ k < vars.length`) in `satSPGame vars ψ`. -/
abbrev spPW (vars : List ℕ) (ψ : CNF ℕ) (k : ℕ) (hk : k < vars.length) :
    Fin (satSPGame vars ψ).players.length :=
  ⟨k, by simp; omega⟩

/-- Clause player `q_j` (`0 ≤ j < ψ.length`) in `satSPGame vars ψ`. -/
abbrev spPC (vars : List ℕ) (ψ : CNF ℕ) (j : ℕ) (hj : j < ψ.length) :
    Fin (satSPGame vars ψ).players.length :=
  ⟨vars.length + j, by simp; omega⟩

/-- Direct edge `a_i = {u_i, w_i}` in block `i` of `satSPGame vars ψ`. -/
abbrev eA (vars : List ℕ) (ψ : CNF ℕ) (i : ℕ) (hi : i < vars.length) :
    Sym2 (Fin (satSPGame vars ψ).numVertices) :=
  s(⟨spVU ψ.length i, by grind⟩,
    ⟨spVW ψ.length i, by grind⟩)

/-- Direct edge `b_i = {w_i, u_{i+1}}` in block `i` of `satSPGame vars ψ`. -/
abbrev eB (vars : List ℕ) (ψ : CNF ℕ) (i : ℕ) (hi : i < vars.length) :
    Sym2 (Fin (satSPGame vars ψ).numVertices) :=
  s(⟨spVW ψ.length i, by grind⟩,
    ⟨spVU ψ.length (i + 1), by grind⟩)

/-- First bypass edge `{u_i, α_i}` in block `i` of `satSPGame vars ψ`. -/
abbrev eAlpha1 (vars : List ℕ) (ψ : CNF ℕ) (i : ℕ) (hi : i < vars.length) :
    Sym2 (Fin (satSPGame vars ψ).numVertices) :=
  s(⟨spVU ψ.length i, by grind⟩,
    ⟨spVAlpha ψ.length i, by grind⟩)

/-- Second bypass edge `{α_i, w_i}` in block `i` of `satSPGame vars ψ`. -/
abbrev eAlpha2 (vars : List ℕ) (ψ : CNF ℕ) (i : ℕ) (hi : i < vars.length) :
    Sym2 (Fin (satSPGame vars ψ).numVertices) :=
  s(⟨spVAlpha ψ.length i, by grind⟩,
    ⟨spVW ψ.length i, by grind⟩)

/-- First bypass edge `{w_i, β_i}` in block `i` of `satSPGame vars ψ`. -/
abbrev eBeta1 (vars : List ℕ) (ψ : CNF ℕ) (i : ℕ) (hi : i < vars.length) :
    Sym2 (Fin (satSPGame vars ψ).numVertices) :=
  s(⟨spVW ψ.length i, by grind⟩,
    ⟨spVBeta ψ.length i, by grind⟩)

/-- Second bypass edge `{β_i, u_{i+1}}` in block `i` of `satSPGame vars ψ`. -/
abbrev eBeta2 (vars : List ℕ) (ψ : CNF ℕ) (i : ℕ) (hi : i < vars.length) :
    Sym2 (Fin (satSPGame vars ψ).numVertices) :=
  s(⟨spVBeta ψ.length i, by grind⟩,
    ⟨spVU ψ.length (i + 1), by grind⟩)

/-- First witness edge `{u_i, γ_i}` in block `i` of `satSPGame vars ψ`. -/
abbrev eGamma1 (vars : List ℕ) (ψ : CNF ℕ) (i : ℕ) (hi : i < vars.length) :
    Sym2 (Fin (satSPGame vars ψ).numVertices) :=
  s(⟨spVU ψ.length i, by grind⟩,
    ⟨spVGamma ψ.length i, by grind⟩)

/-- Second witness edge `{γ_i, u_{i+1}}` in block `i` of `satSPGame vars ψ`. -/
abbrev eGamma2 (vars : List ℕ) (ψ : CNF ℕ) (i : ℕ) (hi : i < vars.length) :
    Sym2 (Fin (satSPGame vars ψ).numVertices) :=
  s(⟨spVGamma ψ.length i, by grind⟩,
    ⟨spVU ψ.length (i + 1), by grind⟩)

/-- Entry-branch edge `{s, d_r}` (`0 ≤ r ≤ ψ.length`) in `satSPGame vars ψ`. -/
abbrev eSD (vars : List ℕ) (ψ : CNF ℕ) (r : ℕ) (hr : r ≤ ψ.length) :
    Sym2 (Fin (satSPGame vars ψ).numVertices) :=
  s(⟨spVS, by grind⟩,
    ⟨spVD r, by grind⟩)

/-- Entry-branch connecting edge `{d_r, u_0}` (`0 ≤ r ≤ ψ.length`) in `satSPGame vars ψ`. -/
abbrev eDU (vars : List ℕ) (ψ : CNF ℕ) (r : ℕ) (hr : r ≤ ψ.length) :
    Sym2 (Fin (satSPGame vars ψ).numVertices) :=
  s(⟨spVD r, by grind⟩,
    ⟨spVU ψ.length 0, by grind⟩)

theorem satSPState_mem_pW_iff (vars : List ℕ) (ψ : CNF ℕ) {k : ℕ} (hk : k < vars.length)
    (e : Sym2 (Fin (satSPGame vars ψ).numVertices)) :
    e ∈ ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).pathEdges
        (satSPState vars ψ (spPW vars ψ k hk)) ↔
      e = eSD vars ψ 0 (Nat.zero_le _) ∨
      e = eDU vars ψ 0 (Nat.zero_le _) ∨
      ∃ (i : ℕ) (hi : i < vars.length),
        if i = k then e = eGamma1 vars ψ i hi ∨ e = eGamma2 vars ψ i hi
        else e = eAlpha1 vars ψ i hi ∨ e = eAlpha2 vars ψ i hi ∨
          e = eBeta1 vars ψ i hi ∨ e = eBeta2 vars ψ i hi := by
  rw [satSPState_pathEdges_lt vars ψ hk, List.mem_toFinset, spFullPath_edges,
    List.mem_cons, List.mem_cons, spChainWalk_edges]
  refine or_congr_right (or_congr_right (exists_congr fun i => exists_congr fun hi => ?_))
  rw [spWitnessBlockWalk_edges]
  split_ifs <;> simp

theorem satSPState_mem_pC_iff (vars : List ℕ) (ψ : CNF ℕ) {j : ℕ} (hj : j < ψ.length)
    (e : Sym2 (Fin (satSPGame vars ψ).numVertices)) :
    e ∈ ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).pathEdges
        (satSPState vars ψ (spPC vars ψ j hj)) ↔
      e = eSD vars ψ (j + 1) (by omega) ∨
      e = eDU vars ψ (j + 1) (by omega) ∨
      ∃ (i : ℕ) (hi : i < vars.length),
        (if clauseHasNeg (ψ.getD j []) (vars.getD i 0) then e = eA vars ψ i hi
          else e = eAlpha1 vars ψ i hi ∨ e = eAlpha2 vars ψ i hi) ∨
        (if clauseHasPos (ψ.getD j []) (vars.getD i 0) then e = eB vars ψ i hi
          else e = eBeta1 vars ψ i hi ∨ e = eBeta2 vars ψ i hi) := by
  rw [satSPState_pathEdges_ge vars ψ hj, List.mem_toFinset, spFullPath_edges,
    List.mem_cons, List.mem_cons, spChainWalk_edges]
  refine or_congr_right (or_congr_right (exists_congr fun i => exists_congr fun hi => ?_))
  rw [spClauseBlockWalk_edges]
  cases clauseHasNeg (ψ.getD j []) (vars.getD i 0) <;>
    cases clauseHasPos (ψ.getD j []) (vars.getD i 0) <;> simp [or_assoc]

/-- Any edge in block `i` cannot equal a `D`-edge or an edge in a different block `i' ≠ i`. -/
theorem sp_edge_vals_ne {m n a b c d : ℕ}
    {ha : a < spNumVertices m n} {hb : b < spNumVertices m n}
    {hc : c < spNumVertices m n} {hd : d < spNumVertices m n}
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    (s(⟨a, ha⟩, ⟨b, hb⟩) : Sym2 (Fin (spNumVertices m n))) ≠ s(⟨c, hc⟩, ⟨d, hd⟩) := by
  intro h; rw [Sym2.eq_iff] at h
  exact hne (h.imp (fun ⟨h1, h2⟩ => ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)
    (fun ⟨h1, h2⟩ => ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩))

theorem satSPState_congestion_s_d0 (vars : List ℕ) (ψ : CNF ℕ) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).congestion
      (satSPState vars ψ) (eSD vars ψ 0 (Nat.zero_le _)) = vars.length := by
  let Γ := (satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)
  change (Finset.univ.filter fun r =>
    eSD vars ψ 0 (Nat.zero_le _) ∈ Γ.pathEdges (satSPState vars ψ r)).card = vars.length
  have hfilt : (Finset.univ.filter fun r : Fin (satSPGame vars ψ).players.length =>
      eSD vars ψ 0 (Nat.zero_le _) ∈ Γ.pathEdges (satSPState vars ψ r)) =
      Finset.univ.filter fun r => r.1 < vars.length := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hr : r.1 < vars.length
    · have hidx : r = spPW vars ψ r.1 hr := Fin.ext rfl
      rw [hidx, satSPState_mem_pW_iff]
      exact ⟨fun _ => hr, fun _ => Or.inl rfl⟩
    · have hlt : r.1 < vars.length + ψ.length := by have := r.2; simpa using this
      set j := r.1 - vars.length
      have hj : j < ψ.length := by omega
      have hidx : r = spPC vars ψ j hj := Fin.ext (by grind)
      rw [hidx, satSPState_mem_pC_iff]
      refine ⟨fun h => ?_, fun h => by dsimp only [spPC] at h; omega⟩
      exfalso
      rcases h with h | h | ⟨i, hi, h | h⟩
      · exact sp_edge_vals_ne (by grind) h
      · exact sp_edge_vals_ne (by grind) h
      · split_ifs at h
        · exact sp_edge_vals_ne (by grind) h
        · rcases h with h | h
          · exact sp_edge_vals_ne (by grind) h
          · exact sp_edge_vals_ne (by grind) h
      · split_ifs at h
        · exact sp_edge_vals_ne (by grind) h
        · rcases h with h | h
          · exact sp_edge_vals_ne (by grind) h
          · exact sp_edge_vals_ne (by grind) h
  rw [hfilt]
  refine Finset.card_bij (fun (r : Fin (satSPGame vars ψ).players.length) _ => r.1)
    (fun r hr => Finset.mem_range.2 (Finset.mem_filter.1 hr).2)
    (fun _ _ _ _ h => Fin.ext h) (fun k hk => ?_) |>.trans (Finset.card_range vars.length)
  exact ⟨spPW vars ψ k (Finset.mem_range.1 hk),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hk⟩, rfl⟩

theorem satSPState_congestion_s_dj (vars : List ℕ) (ψ : CNF ℕ) {j : ℕ} (hj : j < ψ.length) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).congestion
      (satSPState vars ψ) (eSD vars ψ (j + 1) (by omega)) = 1 := by
  let Γ := (satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)
  change (Finset.univ.filter fun r =>
    eSD vars ψ (j + 1) (by omega) ∈ Γ.pathEdges (satSPState vars ψ r)).card = 1
  have hfilt : (Finset.univ.filter fun r : Fin (satSPGame vars ψ).players.length =>
      eSD vars ψ (j + 1) (by omega) ∈ Γ.pathEdges (satSPState vars ψ r)) = {spPC vars ψ j hj} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hmem
      by_cases hr : r.1 < vars.length
      · exfalso
        have hidx : r = spPW vars ψ r.1 hr := Fin.ext rfl
        rw [hidx, satSPState_mem_pW_iff] at hmem
        rcases hmem with h | h | ⟨i, hi, h⟩
        · exact sp_edge_vals_ne (by grind) h
        · exact sp_edge_vals_ne (by grind) h
        · split_ifs at h
          · rcases h with h | h
            · exact sp_edge_vals_ne (by grind) h
            · exact sp_edge_vals_ne (by grind) h
          · rcases h with h | h | h | h
            · exact sp_edge_vals_ne (by grind) h
            · exact sp_edge_vals_ne (by grind) h
            · exact sp_edge_vals_ne (by grind) h
            · exact sp_edge_vals_ne (by grind) h
      · have hlt : r.1 < vars.length + ψ.length := by have := r.2; simpa using this
        set j' := r.1 - vars.length
        have hj' : j' < ψ.length := by omega
        have hidx : r = spPC vars ψ j' hj' := Fin.ext (by grind)
        rw [hidx, satSPState_mem_pC_iff] at hmem
        rcases hmem with h | h | ⟨i, hi, h | h⟩
        · rw [Sym2.eq_iff] at h
          have heq : j = j' := by
            rcases h with ⟨_, hb⟩ | ⟨ha, _⟩
            · have := congrArg Fin.val hb; grind
            · have := congrArg Fin.val ha; grind
          exact Fin.ext (by grind)
        · exact absurd h (sp_edge_vals_ne (by grind))
        · exfalso; split_ifs at h
          · exact sp_edge_vals_ne (by grind) h
          · rcases h with h | h
            · exact sp_edge_vals_ne (by grind) h
            · exact sp_edge_vals_ne (by grind) h
        · exfalso; split_ifs at h
          · exact sp_edge_vals_ne (by grind) h
          · rcases h with h | h
            · exact sp_edge_vals_ne (by grind) h
            · exact sp_edge_vals_ne (by grind) h
    · rintro rfl; rw [satSPState_mem_pC_iff]; exact Or.inl rfl
  rw [hfilt, Finset.card_singleton]

theorem satSPState_pW_uses_alpha_iff (vars : List ℕ) (ψ : CNF ℕ)
    {k i : ℕ} (hk : k < vars.length) (hi : i < vars.length) :
    eAlpha1 vars ψ i hi ∈ ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).pathEdges
        (satSPState vars ψ (spPW vars ψ k hk)) ↔ k ≠ i := by
  rw [satSPState_mem_pW_iff]
  constructor
  · intro h
    rcases h with h | h | ⟨i', hi', h⟩
    · exact absurd h (sp_edge_vals_ne (by grind))
    · exact absurd h (sp_edge_vals_ne (by grind))
    · split_ifs at h with hik
      · rcases h with h | h
        · exact absurd h (sp_edge_vals_ne (by grind))
        · exact absurd h (sp_edge_vals_ne (by grind))
      · rcases h with h | h | h | h
        · rw [Sym2.eq_iff] at h
          have heq : i = i' := by
            rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
              (have := congrArg Fin.val ha; dsimp only at this;
               grind)
          omega
        · exact absurd h (sp_edge_vals_ne (by grind))
        · exact absurd h (sp_edge_vals_ne (by grind))
        · exact absurd h (sp_edge_vals_ne (by grind))
  · intro hne
    right; right; refine ⟨i, hi, ?_⟩
    rw [ite_eq_right_iff.2 (fun h => absurd h.symm hne)]
    exact Or.inl rfl

theorem satSPState_pC_uses_alpha_iff (vars : List ℕ) (ψ : CNF ℕ)
    {j i : ℕ} (hj : j < ψ.length) (hi : i < vars.length) :
    eAlpha1 vars ψ i hi ∈ ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).pathEdges
        (satSPState vars ψ (spPC vars ψ j hj)) ↔
      clauseHasNeg (ψ.getD j []) (vars.getD i 0) = false := by
  rw [satSPState_mem_pC_iff]
  constructor
  · intro h
    rcases h with h | h | ⟨i', hi', h | h⟩
    · exact absurd h (sp_edge_vals_ne (by grind))
    · exact absurd h (sp_edge_vals_ne (by grind))
    · split_ifs at h with hneg
      · exact absurd h (sp_edge_vals_ne (by grind))
      · rcases h with h | h
        · rw [Sym2.eq_iff] at h
          have heq : i = i' := by
            rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
              (have := congrArg Fin.val ha; dsimp only at this;
               grind)
          subst heq; exact Bool.eq_false_iff.2 hneg
        · exact absurd h (sp_edge_vals_ne (by grind))
    · split_ifs at h
      · exact absurd h (sp_edge_vals_ne (by grind))
      · rcases h with h | h
        · exact absurd h (sp_edge_vals_ne (by grind))
        · exact absurd h (sp_edge_vals_ne (by grind))
  · intro hf
    right; right; refine ⟨i, hi, Or.inl ?_⟩
    rw [hf]; simp

theorem satSPState_pW_uses_beta_iff (vars : List ℕ) (ψ : CNF ℕ)
    {k i : ℕ} (hk : k < vars.length) (hi : i < vars.length) :
    eBeta1 vars ψ i hi ∈ ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).pathEdges
        (satSPState vars ψ (spPW vars ψ k hk)) ↔ k ≠ i := by
  rw [satSPState_mem_pW_iff]
  constructor
  · intro h
    rcases h with h | h | ⟨i', hi', h⟩
    · exact absurd h (sp_edge_vals_ne (by grind))
    · exact absurd h (sp_edge_vals_ne (by grind))
    · split_ifs at h with hik
      · rcases h with h | h
        · exact absurd h (sp_edge_vals_ne (by grind))
        · exact absurd h (sp_edge_vals_ne (by grind))
      · rcases h with h | h | h | h
        · exact absurd h (sp_edge_vals_ne (by grind))
        · exact absurd h (sp_edge_vals_ne (by grind))
        · rw [Sym2.eq_iff] at h
          have heq : i = i' := by
            rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
              (have := congrArg Fin.val ha; dsimp only at this;
               grind)
          omega
        · exact absurd h (sp_edge_vals_ne (by grind))
  · intro hne
    right; right; refine ⟨i, hi, ?_⟩
    rw [ite_eq_right_iff.2 (fun h => absurd h.symm hne)]
    exact Or.inr (Or.inr (Or.inl rfl))

theorem satSPState_pC_uses_beta_iff (vars : List ℕ) (ψ : CNF ℕ)
    {j i : ℕ} (hj : j < ψ.length) (hi : i < vars.length) :
    eBeta1 vars ψ i hi ∈ ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).pathEdges
        (satSPState vars ψ (spPC vars ψ j hj)) ↔
      clauseHasPos (ψ.getD j []) (vars.getD i 0) = false := by
  rw [satSPState_mem_pC_iff]
  constructor
  · intro h
    rcases h with h | h | ⟨i', hi', h | h⟩
    · exact absurd h (sp_edge_vals_ne (by grind))
    · exact absurd h (sp_edge_vals_ne (by grind))
    · split_ifs at h
      · exact absurd h (sp_edge_vals_ne (by grind))
      · rcases h with h | h
        · exact absurd h (sp_edge_vals_ne (by grind))
        · exact absurd h (sp_edge_vals_ne (by grind))
    · split_ifs at h with hpos
      · exact absurd h (sp_edge_vals_ne (by grind))
      · rcases h with h | h
        · rw [Sym2.eq_iff] at h
          have heq : i = i' := by
            rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
              (have := congrArg Fin.val ha; dsimp only at this;
               grind)
          subst heq; exact Bool.eq_false_iff.2 hpos
        · exact absurd h (sp_edge_vals_ne (by grind))
  · intro hf
    right; right; refine ⟨i, hi, Or.inr ?_⟩
    rw [hf]; simp

private theorem card_filter_list_eq_fin_card {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length =
      (Finset.univ.filter fun j : Fin L.length => p (L.getD j.1 L[j.1]) = true).card := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter_cons]
    have hsplit : (Finset.univ.filter fun j : Fin (a :: xs).length =>
        p ((a :: xs).getD j.1 (a :: xs)[j.1]) = true).card =
        (Finset.univ.filter fun j : Fin xs.length => p (xs.getD j.1 xs[j.1]) = true).card +
        (if p a = true then 1 else 0) := by
      change (Finset.univ.filter fun j : Fin (xs.length + 1) =>
        p ((a :: xs).getD j.1 (a :: xs)[j.1]) = true).card = _
      rw [Fin.card_filter_univ_succ]
      change (if p a = true then _ + 1 else _) = _
      split_ifs <;> rfl
    rw [hsplit, ← ih]
    cases p a <;> simp

theorem satSPState_congestion_alpha (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ}
    (hi : i < vars.length) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).congestion
      (satSPState vars ψ) (eAlpha1 vars ψ i hi) = spCapAlpha vars.length ψ (vars.getD i 0) := by
  let Γ := (satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)
  change (Finset.univ.filter fun r =>
    eAlpha1 vars ψ i hi ∈ Γ.pathEdges (satSPState vars ψ r)).card = _
  let W := Finset.univ.filter fun r : Fin (satSPGame vars ψ).players.length =>
    r.1 < vars.length ∧ r.1 ≠ i
  let C := Finset.univ.filter fun r : Fin (satSPGame vars ψ).players.length =>
    vars.length ≤ r.1 ∧ clauseHasNeg (ψ.getD (r.1 - vars.length) []) (vars.getD i 0) = false
  have hdisj : Disjoint W C := by
    rw [Finset.disjoint_left]
    intro r hrW hrC
    have h1 := (Finset.mem_filter.1 hrW).2.1
    have h2 := (Finset.mem_filter.1 hrC).2.1
    omega
  have hunion : (Finset.univ.filter fun r : Fin (satSPGame vars ψ).players.length =>
      eAlpha1 vars ψ i hi ∈ Γ.pathEdges (satSPState vars ψ r)) = W ∪ C := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, W, C]
    by_cases hr : r.1 < vars.length
    · have hidx : r = spPW vars ψ r.1 hr := Fin.ext rfl
      rw [hidx, satSPState_pW_uses_alpha_iff]
      constructor
      · intro h; exact Or.inl ⟨hr, h⟩
      · rintro (⟨_, h⟩ | ⟨hge, _⟩)
        · exact h
        · omega
    · have hlt : r.1 < vars.length + ψ.length := by have := r.2; simpa using this
      set j := r.1 - vars.length
      have hj : j < ψ.length := by omega
      have hidx : r = spPC vars ψ j hj := Fin.ext (by grind)
      rw [hidx, satSPState_pC_uses_alpha_iff]
      constructor
      · intro h; exact Or.inr ⟨by omega, by simpa [j] using h⟩
      · rintro (⟨hlt', _⟩ | ⟨_, h⟩)
        · omega
        · simpa [j] using h
  have hWcard : W.card = vars.length - 1 := by
    have hbij : W.card = ((Finset.range vars.length).erase i).card := by
      refine Finset.card_bij (fun r _ => r.1)
        (fun r hr => Finset.mem_erase.2
          ⟨(Finset.mem_filter.1 hr).2.2, Finset.mem_range.2 (Finset.mem_filter.1 hr).2.1⟩)
        (fun _ _ _ _ h => Fin.ext h) fun k hk => ?_
      obtain ⟨hne, hlt⟩ := Finset.mem_erase.1 hk
      exact ⟨spPW vars ψ k (Finset.mem_range.1 hlt),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hlt, hne⟩, rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range]
  have hCcard : C.card = (ψ.filter fun c => !clauseHasNeg c (vars.getD i 0)).length := by
    rw [card_filter_list_eq_fin_card]
    refine Finset.card_bij (fun r hr =>
        ⟨r.1 - vars.length, by
          have := r.2; simp only [List.length_replicate] at this
          have := (Finset.mem_filter.1 hr).2.1; omega⟩)
      (fun r hr => ?_) (fun r₁ hr₁ r₂ hr₂ h => ?_) (fun j hj => ?_)
    · have h2 := (Finset.mem_filter.1 hr).2
      have hlt : r.1 - vars.length < ψ.length := by
        have := r.2; simp only [List.length_replicate] at this; omega
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hget : ψ.getD (r.1 - vars.length) ψ[r.1 - vars.length] =
          ψ.getD (r.1 - vars.length) [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rw [hget, h2.2]; rfl
    · have h1 := (Finset.mem_filter.1 hr₁).2.1
      have h2 := (Finset.mem_filter.1 hr₂).2.1
      have hv := congrArg Fin.val h; dsimp only at hv
      exact Fin.ext (by omega)
    · have hj' := (Finset.mem_filter.1 hj).2
      have hget : ψ.getD j.1 ψ[j.1] = ψ.getD j.1 [] := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget] at hj'
      refine ⟨spPC vars ψ j.1 j.2, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        by dsimp only [spPC]; omega, ?_⟩, Fin.ext (by dsimp only [spPC]; omega)⟩
      have hsub : vars.length + j.1 - vars.length = j.1 := by omega
      rw [hsub]; simpa [Bool.not_eq_true'] using hj'
  rw [hunion, Finset.card_union_of_disjoint hdisj, hWcard, hCcard]; rfl

theorem satSPState_congestion_beta (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ}
    (hi : i < vars.length) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).congestion
      (satSPState vars ψ) (eBeta1 vars ψ i hi) = spCapBeta vars.length ψ (vars.getD i 0) := by
  let Γ := (satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)
  change (Finset.univ.filter fun r =>
    eBeta1 vars ψ i hi ∈ Γ.pathEdges (satSPState vars ψ r)).card = _
  let W := Finset.univ.filter fun r : Fin (satSPGame vars ψ).players.length =>
    r.1 < vars.length ∧ r.1 ≠ i
  let C := Finset.univ.filter fun r : Fin (satSPGame vars ψ).players.length =>
    vars.length ≤ r.1 ∧ clauseHasPos (ψ.getD (r.1 - vars.length) []) (vars.getD i 0) = false
  have hdisj : Disjoint W C := by
    rw [Finset.disjoint_left]
    intro r hrW hrC
    have h1 := (Finset.mem_filter.1 hrW).2.1
    have h2 := (Finset.mem_filter.1 hrC).2.1
    omega
  have hunion : (Finset.univ.filter fun r : Fin (satSPGame vars ψ).players.length =>
      eBeta1 vars ψ i hi ∈ Γ.pathEdges (satSPState vars ψ r)) = W ∪ C := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, W, C]
    by_cases hr : r.1 < vars.length
    · have hidx : r = spPW vars ψ r.1 hr := Fin.ext rfl
      rw [hidx, satSPState_pW_uses_beta_iff]
      constructor
      · intro h; exact Or.inl ⟨hr, h⟩
      · rintro (⟨_, h⟩ | ⟨hge, _⟩)
        · exact h
        · omega
    · have hlt : r.1 < vars.length + ψ.length := by have := r.2; simpa using this
      set j := r.1 - vars.length
      have hj : j < ψ.length := by omega
      have hidx : r = spPC vars ψ j hj := Fin.ext (by grind)
      rw [hidx, satSPState_pC_uses_beta_iff]
      constructor
      · intro h; exact Or.inr ⟨by omega, by simpa [j] using h⟩
      · rintro (⟨hlt', _⟩ | ⟨_, h⟩)
        · omega
        · simpa [j] using h
  have hWcard : W.card = vars.length - 1 := by
    have hbij : W.card = ((Finset.range vars.length).erase i).card := by
      refine Finset.card_bij (fun r _ => r.1)
        (fun r hr => Finset.mem_erase.2
          ⟨(Finset.mem_filter.1 hr).2.2, Finset.mem_range.2 (Finset.mem_filter.1 hr).2.1⟩)
        (fun _ _ _ _ h => Fin.ext h) fun k hk => ?_
      obtain ⟨hne, hlt⟩ := Finset.mem_erase.1 hk
      exact ⟨spPW vars ψ k (Finset.mem_range.1 hlt),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hlt, hne⟩, rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range]
  have hCcard : C.card = (ψ.filter fun c => !clauseHasPos c (vars.getD i 0)).length := by
    rw [card_filter_list_eq_fin_card]
    refine Finset.card_bij (fun r hr =>
        ⟨r.1 - vars.length, by
          have := r.2; simp only [List.length_replicate] at this
          have := (Finset.mem_filter.1 hr).2.1; omega⟩)
      (fun r hr => ?_) (fun r₁ hr₁ r₂ hr₂ h => ?_) (fun j hj => ?_)
    · have h2 := (Finset.mem_filter.1 hr).2
      have hlt : r.1 - vars.length < ψ.length := by
        have := r.2; simp only [List.length_replicate] at this; omega
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hget : ψ.getD (r.1 - vars.length) ψ[r.1 - vars.length] =
          ψ.getD (r.1 - vars.length) [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rw [hget, h2.2]; rfl
    · have h1 := (Finset.mem_filter.1 hr₁).2.1
      have h2 := (Finset.mem_filter.1 hr₂).2.1
      have hv := congrArg Fin.val h; dsimp only at hv
      exact Fin.ext (by omega)
    · have hj' := (Finset.mem_filter.1 hj).2
      have hget : ψ.getD j.1 ψ[j.1] = ψ.getD j.1 [] := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget] at hj'
      refine ⟨spPC vars ψ j.1 j.2, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        by dsimp only [spPC]; omega, ?_⟩, Fin.ext (by dsimp only [spPC]; omega)⟩
      have hsub : vars.length + j.1 - vars.length = j.1 := by omega
      rw [hsub]; simpa [Bool.not_eq_true'] using hj'
  rw [hunion, Finset.card_union_of_disjoint hdisj, hWcard, hCcard]; rfl

end Papers.arxiv_1906_09865

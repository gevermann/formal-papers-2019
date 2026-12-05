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

public import Papers.arxiv_1906_09865.Defs
import Mathlib.Tactic.Linarith

/-!
# Generic Graph-Congestion Helpers and Forced-Toll Triangle Gadget

This module provides reusable walk-cut, congestion, path-edge, and latency-lookup helpers for
atomic network congestion games, together with the constant-size 3-vertex forced-toll triangle
game (`forcedTriangleGame`) used both as the invalid-clause image in our `HittingSet` reductions
and as a non-vacuity witness for `AtomicMINTB` and `SocialOptimumDecision`.

## Main definitions

* `Papers.arxiv_1906_09865.forcedTriangleGame`

## Main results

* `Papers.arxiv_1906_09865.exists_cut_edge_of_walk`
* `Papers.arxiv_1906_09865.lookupLatency_eq_of_mem_of_unique`
* `Papers.arxiv_1906_09865.forcedTriangleGame_not_mem_atomicMINTB`
* `Papers.arxiv_1906_09865.forcedTriangleGame_mem_atomicMINTB_one`
* `Papers.arxiv_1906_09865.forcedTriangleGame_not_mem_socialOptimum`
* `Papers.arxiv_1906_09865.forcedTriangleGame_mem_socialOptimum_nine`
-/

public section

namespace Papers.arxiv_1906_09865

open Cslib.GameTheory

/-! ### Generic Walk, Congestion, and Lookup Helpers -/

/-- Unfolding of `ImplementsState` exposing unilateral deviations as `Γ.Path i`. -/
theorem implementsState_iff {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (Γ : AtomicNetworkCongestionGame ι V) (θ : TollVector V) (S : Γ.State) :
    Γ.ImplementsState θ S ↔
      ∀ (i : ι) (p' : Γ.Path i),
        (Γ.withTolls θ).playerCost i S ≤
          (Γ.withTolls θ).playerCost i (Function.update S i p') :=
  Iff.rfl

/-- Player cost of a unilateral deviation `Function.update S i p'` in a tolled game. -/
theorem withTolls_playerCost_update {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (Γ : AtomicNetworkCongestionGame ι V) (θ : TollVector V) (S : Γ.State) (i : ι)
    (p' : Γ.Path i) :
    (Γ.withTolls θ).playerCost i (Function.update S i p') =
      ∑ e ∈ Γ.pathEdges p',
        (Γ.latency e (Γ.congestion (Function.update S i p') e) + θ.toll e) := by
  change ∑ e ∈ Γ.pathEdges (Function.update S i p' i), _ = _
  rw [Function.update_self]; rfl

/-- Any walk starting inside a predicate `P` and ending outside `P` traverses an edge crossing
from `P` to `¬ P`. -/
theorem exists_cut_edge_of_walk {V : Type*} {G : SimpleGraph V} {x y : V}
    (P : V → Prop) (w : G.Walk x y) (hx : P x) (hy : ¬ P y) :
    ∃ a b : V, P a ∧ ¬ P b ∧ s(a, b) ∈ w.edges := by
  induction w with
  | nil => exact absurd hx hy
  | @cons u v z huv w' ih =>
    by_cases hv : P v
    · obtain ⟨a, b, ha, hb, hmem⟩ := ih hv hy
      exact ⟨a, b, ha, hb, List.mem_cons_of_mem _ hmem⟩
    · exact ⟨u, v, hx, hv, List.mem_cons_self⟩

/-- If an undirected edge appears in `g.edges` and all entries in `g.edges` with the same unordered
endpoints carry the same latency, then `g.lookupLatency` returns that latency. -/
theorem lookupLatency_eq_of_mem_of_unique (g : EncodedNetworkGame)
    (ed : EncodedEdge) (hmem : ed ∈ g.edges)
    (hu : ed.u < g.numVertices) (hv : ed.v < g.numVertices)
    (huniq : ∀ ed' ∈ g.edges, s(ed'.u, ed'.v) = s(ed.u, ed.v) → ed'.lat = ed.lat) :
    g.lookupLatency s(⟨ed.u, hu⟩, ⟨ed.v, hv⟩) = ed.lat :=
  EncodedNetworkGame.lookupLatency_eq_of_mem_of_unique g ed hmem hu hv huniq

/-- If a player `i` uses edge `e` in state `S`, then `e` has congestion at least `1`. -/
theorem one_le_congestion_of_mem {ι V : Type*} [Fintype ι] [DecidableEq V]
    (Γ : AtomicNetworkCongestionGame ι V) (S : Γ.State) {i : ι} {e : Sym2 V}
    (he : e ∈ Γ.pathEdges (S i)) : 1 ≤ Γ.congestion S e := by
  change 1 ≤ (Finset.univ.filter fun j => e ∈ Γ.pathEdges (S j)).card
  exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, he⟩⟩

/-- If two distinct players `i ≠ j` both use edge `e` in state `S`, then `e` has congestion at
least `2`. -/
theorem two_le_congestion_of_mem {ι V : Type*} [Fintype ι] [DecidableEq V]
    (Γ : AtomicNetworkCongestionGame ι V) (S : Γ.State) {i j : ι} (hij : i ≠ j) {e : Sym2 V}
    (hi : e ∈ Γ.pathEdges (S i)) (hj : e ∈ Γ.pathEdges (S j)) : 2 ≤ Γ.congestion S e := by
  classical
  change 2 ≤ (Finset.univ.filter fun r => e ∈ Γ.pathEdges (S r)).card
  have hsub : ({i, j} : Finset ι) ⊆ Finset.univ.filter fun r => e ∈ Γ.pathEdges (S r) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
  have hcard : ({i, j} : Finset ι).card = 2 := Finset.card_pair hij
  linarith [Finset.card_le_card hsub]

/-- Lower bound on a player's cost from a subset of edges on its path. -/
theorem sum_le_playerCost_of_subset {ι V : Type*} [Fintype ι] [DecidableEq V]
    (Γ : AtomicNetworkCongestionGame ι V) (S : Γ.State) (i : ι) (E : Finset (Sym2 V))
    (hE : E ⊆ Γ.pathEdges (S i)) :
    ∑ e ∈ E, Γ.latency e (Γ.congestion S e) ≤ Γ.playerCost i S := by
  rw [AtomicNetworkCongestionGame.playerCost_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hE fun e _ _ => Γ.latency_nonneg e _

/-- If `E ⊆ pathEdges (S i)` already accounts for all of `playerCost i S`, then no edge outside
`E` with strictly positive latency can belong to `pathEdges (S i)`. -/
theorem not_mem_pathEdges_of_sum_eq_playerCost {ι V : Type*} [Fintype ι] [DecidableEq V]
    (Γ : AtomicNetworkCongestionGame ι V) (S : Γ.State) (i : ι) (E : Finset (Sym2 V))
    (hE : E ⊆ Γ.pathEdges (S i))
    (heq : ∑ e ∈ E, Γ.latency e (Γ.congestion S e) = Γ.playerCost i S)
    {e : Sym2 V} (heE : e ∉ E) (hpos : 0 < Γ.latency e (Γ.congestion S e)) :
    e ∉ Γ.pathEdges (S i) := by
  intro hmem
  have hsub : insert e E ⊆ Γ.pathEdges (S i) := Finset.insert_subset hmem hE
  have hle := sum_le_playerCost_of_subset Γ S i (insert e E) hsub
  rw [Finset.sum_insert heE, heq] at hle
  linarith

/-- Lower bound on a single player's cost from one edge on its path. -/
theorem latency_le_playerCost_of_mem {ι V : Type*} [Fintype ι] [DecidableEq V]
    (Γ : AtomicNetworkCongestionGame ι V) (S : Γ.State) (i : ι) {e : Sym2 V}
    (he : e ∈ Γ.pathEdges (S i)) :
    Γ.latency e (Γ.congestion S e) ≤ Γ.playerCost i S := by
  have h := sum_le_playerCost_of_subset Γ S i {e} (Finset.singleton_subset_iff.2 he)
  simpa using h

/-- Lower bound on a player's cost from two distinct edges on its path. -/
theorem add_latency_le_playerCost {ι V : Type*} [Fintype ι] [DecidableEq V]
    (Γ : AtomicNetworkCongestionGame ι V) (S : Γ.State) (i : ι) {e₁ e₂ : Sym2 V}
    (hne : e₁ ≠ e₂) (h₁ : e₁ ∈ Γ.pathEdges (S i)) (h₂ : e₂ ∈ Γ.pathEdges (S i)) :
    Γ.latency e₁ (Γ.congestion S e₁) + Γ.latency e₂ (Γ.congestion S e₂) ≤ Γ.playerCost i S := by
  have hsub : ({e₁, e₂} : Finset (Sym2 V)) ⊆ Γ.pathEdges (S i) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have h := sum_le_playerCost_of_subset Γ S i {e₁, e₂} hsub
  rwa [Finset.sum_pair hne] at h

/-- Lower bound on a player's cost from three pairwise distinct edges on its path. -/
theorem add3_latency_le_playerCost {ι V : Type*} [Fintype ι] [DecidableEq V]
    (Γ : AtomicNetworkCongestionGame ι V) (S : Γ.State) (i : ι) {e₁ e₂ e₃ : Sym2 V}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (h₁ : e₁ ∈ Γ.pathEdges (S i)) (h₂ : e₂ ∈ Γ.pathEdges (S i)) (h₃ : e₃ ∈ Γ.pathEdges (S i)) :
    Γ.latency e₁ (Γ.congestion S e₁) + Γ.latency e₂ (Γ.congestion S e₂) +
      Γ.latency e₃ (Γ.congestion S e₃) ≤ Γ.playerCost i S := by
  have hsub : ({e₁, e₂, e₃} : Finset (Sym2 V)) ⊆ Γ.pathEdges (S i) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have h := sum_le_playerCost_of_subset Γ S i {e₁, e₂, e₃} hsub
  have h1not : e₁ ∉ ({e₂, e₃} : Finset (Sym2 V)) := by simp [h12, h13]
  rw [Finset.sum_insert h1not, Finset.sum_pair h23] at h
  linarith

/-- Any edge `e` contributes `(congestion S e) * latency e (congestion S e)` to `socialCost S`. -/
theorem edge_contrib_le_socialCost {ι V : Type*} [Fintype ι] [Finite V] [DecidableEq V]
    (Γ : AtomicNetworkCongestionGame ι V) (S : Γ.State) (e : Sym2 V) :
    (Γ.congestion S e : ℝ) * Γ.latency e (Γ.congestion S e) ≤ Γ.socialCost S := by
  let _ := Fintype.ofFinite V
  rw [AtomicNetworkCongestionGame.socialCost_eq_sum_edges]
  exact Finset.single_le_sum
    (f := fun e' : Sym2 V => (Γ.congestion S e' : ℝ) * Γ.latency e' (Γ.congestion S e'))
    (fun e' _ => mul_nonneg (Nat.cast_nonneg _) (Γ.latency_nonneg e' _)) (Finset.mem_univ e)

/-- A 1-edge path from `u` to `v` given adjacency. -/
@[expose] def edgePath {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.Path u v :=
  ⟨SimpleGraph.Walk.cons h .nil, SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
    (by simp [h.ne])⟩

/-- A 2-edge path `u - w - v` given adjacency and distinct endpoints. -/
@[expose] def twoEdgePath {V : Type*} {G : SimpleGraph V} {u w v : V}
    (h1 : G.Adj u w) (h2 : G.Adj w v) (huv : u ≠ v) : G.Path u v :=
  ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil),
    SimpleGraph.Walk.IsPath.cons
      (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [h2.ne]))
      (by simp [h1.ne, huv])⟩

/-- A 3-edge path `u - x - y - v` given adjacency and pairwise distinct vertices. -/
@[expose] def threeEdgePath {V : Type*} {G : SimpleGraph V} {u x y v : V}
    (h1 : G.Adj u x) (h2 : G.Adj x y) (h3 : G.Adj y v)
    (huy : u ≠ y) (huv : u ≠ v) (hxv : x ≠ v) : G.Path u v :=
  ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 .nil)),
    SimpleGraph.Walk.IsPath.cons
      (SimpleGraph.Walk.IsPath.cons
        (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [h3.ne]))
        (by simp [h2.ne, hxv]))
      (by simp [h1.ne, huy, huv])⟩

theorem edgePath_edges {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (edgePath h).1.edges = [s(u, v)] := rfl

theorem twoEdgePath_edges {V : Type*} {G : SimpleGraph V} {u w v : V}
    (h1 : G.Adj u w) (h2 : G.Adj w v) (huv : u ≠ v) :
    (twoEdgePath h1 h2 huv).1.edges = [s(u, w), s(w, v)] := rfl

theorem threeEdgePath_edges {V : Type*} {G : SimpleGraph V} {u x y v : V}
    (h1 : G.Adj u x) (h2 : G.Adj x y) (h3 : G.Adj y v)
    (huy : u ≠ y) (huv : u ≠ v) (hxv : x ≠ v) :
    (threeEdgePath h1 h2 h3 huy huv hxv).1.edges = [s(u, x), s(x, y), s(y, v)] := rfl

theorem pathEdges_edgePath {ι V : Type*} [DecidableEq V]
    (Γ : AtomicNetworkCongestionGame ι V) {i : ι} (h : Γ.graph.Adj (Γ.source i) (Γ.sink i)) :
    Γ.pathEdges (i := i) (edgePath h) = {s(Γ.source i, Γ.sink i)} := by
  ext e
  simp [AtomicNetworkCongestionGame.mem_pathEdges_iff, edgePath_edges]

theorem pathEdges_twoEdgePath {ι V : Type*} [DecidableEq V]
    (Γ : AtomicNetworkCongestionGame ι V) {i : ι} {w : V}
    (h1 : Γ.graph.Adj (Γ.source i) w) (h2 : Γ.graph.Adj w (Γ.sink i))
    (hne : Γ.source i ≠ Γ.sink i) :
    Γ.pathEdges (i := i) (twoEdgePath h1 h2 hne) = {s(Γ.source i, w), s(w, Γ.sink i)} := by
  ext e
  simp [AtomicNetworkCongestionGame.mem_pathEdges_iff, twoEdgePath_edges]

theorem pathEdges_threeEdgePath {ι V : Type*} [DecidableEq V]
    (Γ : AtomicNetworkCongestionGame ι V) {i : ι} {x y : V}
    (h1 : Γ.graph.Adj (Γ.source i) x) (h2 : Γ.graph.Adj x y) (h3 : Γ.graph.Adj y (Γ.sink i))
    (hsy : Γ.source i ≠ y) (hst : Γ.source i ≠ Γ.sink i) (hxt : x ≠ Γ.sink i) :
    Γ.pathEdges (i := i) (threeEdgePath h1 h2 h3 hsy hst hxt) =
      {s(Γ.source i, x), s(x, y), s(y, Γ.sink i)} := by
  ext e
  simp [AtomicNetworkCongestionGame.mem_pathEdges_iff, threeEdgePath_edges]

/-- Cast walk endpoints along equalities without changing support or edges. -/
def walkCast {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) : G.Walk a' b' :=
  ha ▸ hb ▸ w

theorem walkCast_isPath {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') {w : G.Walk a b} (hw : w.IsPath) :
    (walkCast ha hb w).IsPath := by
  subst ha; subst hb; exact hw

theorem walkCast_support {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) :
    (walkCast ha hb w).support = w.support := by
  subst ha; subst hb; rfl

theorem walkCast_edges {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) :
    (walkCast ha hb w).edges = w.edges := by
  subst ha; subst hb; rfl

/-- Cast path endpoints along equalities without changing the underlying edge list. -/
def pathCast {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (p : G.Path a b) : G.Path a' b' :=
  ha ▸ hb ▸ p

theorem pathCast_edges {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (p : G.Path a b) :
    (pathCast ha hb p).1.edges = p.1.edges := by
  subst ha; subst hb; rfl

theorem pathCast_support {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (p : G.Path a b) :
    (pathCast ha hb p).1.support = p.1.support := by
  subst ha; subst hb; rfl

theorem toGame_pathEdges_pathCast (g : EncodedNetworkGame) (hwf : g.WellFormed)
    {i : Fin g.players.length} {a b : Fin g.numVertices}
    (ha : a = (g.toGame hwf).source i) (hb : b = (g.toGame hwf).sink i)
    (p : g.toSimpleGraph.Path a b) :
    (g.toGame hwf).pathEdges (i := i) (pathCast (G := g.toSimpleGraph) ha hb p) =
      p.1.edges.toFinset := by
  change (pathCast (G := g.toSimpleGraph) ha hb p).1.edges.toFinset = _
  rw [pathCast_edges]

theorem walk_ne_cases {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (w : G.Walk a b) :
    ∃ (c : V) (hac : G.Adj a c) (w' : G.Walk c b), w = SimpleGraph.Walk.cons hac w' := by
  cases w with
  | nil => exact absurd rfl hab
  | cons hac w' => exact ⟨_, hac, w', rfl⟩

theorem path_ne_cases {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (p : G.Path a b) :
    ∃ (c : V) (hac : G.Adj a c) (w' : G.Walk c b),
      p.1 = SimpleGraph.Walk.cons hac w' ∧ (SimpleGraph.Walk.cons hac w').IsPath := by
  rcases p with ⟨w, hw⟩
  obtain ⟨c, hac, w', rfl⟩ := walk_ne_cases hab w
  exact ⟨c, hac, w', rfl, hw⟩

/-! ### Constant-Size Forced-Toll Triangle Gadget -/

/-- A 3-vertex, 3-edge, 2-player atomic network congestion game whose unique social optimum has
social cost `9` and requires exactly `1` tollbooth to implement. Used both for invalid
(empty/out-of-range clause) Hitting Set instances and as a non-vacuity witness. -/
@[expose] def forcedTriangleGame : EncodedNetworkGame where
  numVertices := 3
  edges :=
    [ ⟨0, 1, EncodedLatency.cap1 7 100⟩,
      ⟨0, 2, EncodedLatency.cap1 2 100⟩,
      ⟨2, 1, EncodedLatency.linear 2⟩ ]
  players := [(2, 1), (0, 1)]

private abbrev ftV0 : Fin forcedTriangleGame.numVertices := ⟨0, by decide⟩
private abbrev ftV1 : Fin forcedTriangleGame.numVertices := ⟨1, by decide⟩
private abbrev ftV2 : Fin forcedTriangleGame.numVertices := ⟨2, by decide⟩
private abbrev ftP0 : Fin forcedTriangleGame.players.length := ⟨0, by decide⟩
private abbrev ftP1 : Fin forcedTriangleGame.players.length := ⟨1, by decide⟩

private theorem ftV_cases (v : Fin forcedTriangleGame.numVertices) :
    v = ftV0 ∨ v = ftV1 ∨ v = ftV2 := by
  rcases v with ⟨k, hk⟩
  have hk' : k < 3 := hk
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem ftP_cases (i : Fin forcedTriangleGame.players.length) :
    i = ftP0 ∨ i = ftP1 := by
  rcases i with ⟨k, hk⟩
  have hk' : k < 2 := hk
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem ftP_sum {M : Type*} [AddCommMonoid M]
    (f : Fin forcedTriangleGame.players.length → M) :
    ∑ i, f i = f ftP0 + f ftP1 := by
  have huniv : (Finset.univ : Finset (Fin forcedTriangleGame.players.length)) = {ftP0, ftP1} := by
    ext i; simp [ftP_cases i]
  rw [huniv, Finset.sum_pair (by decide)]

private theorem forcedTriangleGame_adj (a b : Fin forcedTriangleGame.numVertices) :
    forcedTriangleGame.toSimpleGraph.Adj a b ↔ a ≠ b := by
  rw [EncodedNetworkGame.toSimpleGraph_adj]
  constructor
  · exact And.left
  · intro hne
    refine ⟨hne, ?_⟩
    rcases ftV_cases a with rfl | rfl | rfl <;> rcases ftV_cases b with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | simp [forcedTriangleGame]

theorem forcedTriangleGame_wellFormed : forcedTriangleGame.WellFormed := by
  intro i
  rcases ftP_cases i with rfl | rfl
  · exact ⟨by decide, by decide,
      SimpleGraph.Adj.reachable ((forcedTriangleGame_adj ftV2 ftV1).2 (by decide))⟩
  · exact ⟨by decide, by decide,
      SimpleGraph.Adj.reachable ((forcedTriangleGame_adj ftV0 ftV1).2 (by decide))⟩

private theorem forcedTriangle_lat01 :
    forcedTriangleGame.lookupLatency s(ftV0, ftV1) = EncodedLatency.cap1 7 100 := by
  refine lookupLatency_eq_of_mem_of_unique forcedTriangleGame
    ⟨0, 1, EncodedLatency.cap1 7 100⟩ (by simp [forcedTriangleGame])
    (by decide) (by decide) fun ed' hmem hsym => ?_
  simp only [forcedTriangleGame, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · rfl
  · simp at hsym
  · simp at hsym

private theorem forcedTriangle_lat02 :
    forcedTriangleGame.lookupLatency s(ftV0, ftV2) = EncodedLatency.cap1 2 100 := by
  refine lookupLatency_eq_of_mem_of_unique forcedTriangleGame
    ⟨0, 2, EncodedLatency.cap1 2 100⟩ (by simp [forcedTriangleGame])
    (by decide) (by decide) fun ed' hmem hsym => ?_
  simp only [forcedTriangleGame, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · simp at hsym
  · rfl
  · simp at hsym

private theorem forcedTriangle_lat21 :
    forcedTriangleGame.lookupLatency s(ftV2, ftV1) = EncodedLatency.linear 2 := by
  refine lookupLatency_eq_of_mem_of_unique forcedTriangleGame
    ⟨2, 1, EncodedLatency.linear 2⟩ (by simp [forcedTriangleGame])
    (by decide) (by decide) fun ed' hmem hsym => ?_
  simp only [forcedTriangleGame, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · simp at hsym
  · simp at hsym
  · rfl

private theorem forcedTriangle_path01_cases
    (p : forcedTriangleGame.toSimpleGraph.Path ftV0 ftV1) :
    p.1.edges.toFinset = {s(ftV0, ftV1)} ∨
      p.1.edges.toFinset = {s(ftV0, ftV2), s(ftV2, ftV1)} := by
  rcases p with ⟨w, hw⟩
  cases w with
  | @cons _ b _ hab w1 =>
    have hb0 : b ≠ ftV0 := hab.ne.symm
    rcases ftV_cases b with rfl | rfl | rfl
    · exact absurd rfl hb0
    · cases w1 with
      | nil =>
        left; ext e
        simp [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
      | cons h1 w2 =>
        exfalso
        have hnd := hw.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.2.1 (SimpleGraph.Walk.end_mem_support w2)
    · cases w1 with
      | @cons _ c _ hbc w2 =>
        have hc2 : c ≠ ftV2 := hbc.ne.symm
        have hc0 : c ≠ ftV0 := by
          intro h; subst h
          have hnd := hw.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support w2))
        rcases ftV_cases c with rfl | rfl | rfl
        · exact absurd rfl hc0
        · cases w2 with
          | nil =>
            right; ext e
            simp [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
          | cons h2 w3 =>
            exfalso
            have hnd := hw.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.2.2.1 (SimpleGraph.Walk.end_mem_support w3)
        · exact absurd rfl hc2

private theorem forcedTriangle_path21_cases
    (p : forcedTriangleGame.toSimpleGraph.Path ftV2 ftV1) :
    p.1.edges.toFinset = {s(ftV2, ftV1)} ∨
      p.1.edges.toFinset = {s(ftV2, ftV0), s(ftV0, ftV1)} := by
  rcases p with ⟨w, hw⟩
  cases w with
  | @cons _ b _ hab w1 =>
    have hb2 : b ≠ ftV2 := hab.ne.symm
    rcases ftV_cases b with rfl | rfl | rfl
    · cases w1 with
      | @cons _ c _ hbc w2 =>
        have hc0 : c ≠ ftV0 := hbc.ne.symm
        have hc2 : c ≠ ftV2 := by
          intro h; subst h
          have hnd := hw.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support w2))
        rcases ftV_cases c with rfl | rfl | rfl
        · exact absurd rfl hc0
        · cases w2 with
          | nil =>
            right; ext e
            simp [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
          | cons h2 w3 =>
            exfalso
            have hnd := hw.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.2.2.1 (SimpleGraph.Walk.end_mem_support w3)
        · exact absurd rfl hc2
    · cases w1 with
      | nil =>
        left; ext e
        simp [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
      | cons h1 w2 =>
        exfalso
        have hnd := hw.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.2.1 (SimpleGraph.Walk.end_mem_support w2)
    · exact absurd rfl hb2

/-- Every state of `forcedTriangleGame` has social cost at least `9`, with equality only when
player `0` uses `{2, 1}` and player `1` uses `{0, 1}`. -/
private theorem forcedTriangle_socialCost_ge_nine (hwf : forcedTriangleGame.WellFormed)
    (S : (forcedTriangleGame.toGame hwf).State) :
    9 ≤ (forcedTriangleGame.toGame hwf).socialCost S ∧
      ((forcedTriangleGame.toGame hwf).socialCost S = 9 →
        (forcedTriangleGame.toGame hwf).pathEdges (S ftP0) = {s(ftV2, ftV1)} ∧
        (forcedTriangleGame.toGame hwf).pathEdges (S ftP1) = {s(ftV0, ftV1)}) := by
  classical
  let Γ := forcedTriangleGame.toGame hwf
  change 9 ≤ Γ.socialCost S ∧
    (Γ.socialCost S = 9 →
      Γ.pathEdges (S ftP0) = {s(ftV2, ftV1)} ∧ Γ.pathEdges (S ftP1) = {s(ftV0, ftV1)})
  have hc0 := forcedTriangle_path21_cases (S ftP0)
  have hc1 := forcedTriangle_path01_cases (S ftP1)
  have hsc : Γ.socialCost S = Γ.playerCost ftP0 S + Γ.playerCost ftP1 S := by
    rw [AtomicNetworkCongestionGame.socialCost_eq_sum_playerCost, ftP_sum]
  have hcong : ∀ e : Sym2 (Fin forcedTriangleGame.numVertices),
      Γ.congestion S e = (if e ∈ Γ.pathEdges (S ftP0) then 1 else 0) +
        (if e ∈ Γ.pathEdges (S ftP1) then 1 else 0) := by
    intro e
    change (Finset.univ.filter fun j => e ∈ Γ.pathEdges (S j)).card = _
    rw [Finset.card_filter, ftP_sum]
  rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1
  · have he0 : Γ.pathEdges (S ftP0) = {s(ftV2, ftV1)} := h0
    have he1 : Γ.pathEdges (S ftP1) = {s(ftV0, ftV1)} := h1
    have hp0 : Γ.playerCost ftP0 S = 2 := by
      rw [AtomicNetworkCongestionGame.playerCost_eq, he0, Finset.sum_singleton, hcong, he0, he1]
      change ((forcedTriangleGame.lookupLatency s(ftV2, ftV1)).eval _ : ℝ) = 2
      rw [forcedTriangle_lat21]; norm_num
    have hp1 : Γ.playerCost ftP1 S = 7 := by
      rw [AtomicNetworkCongestionGame.playerCost_eq, he1, Finset.sum_singleton, hcong, he0, he1]
      change ((forcedTriangleGame.lookupLatency s(ftV0, ftV1)).eval _ : ℝ) = 7
      rw [forcedTriangle_lat01]; norm_num [EncodedLatency.eval_cap1_one]
    rw [hsc, hp0, hp1]
    exact ⟨by norm_num, fun _ => ⟨he0, he1⟩⟩
  · have he0 : Γ.pathEdges (S ftP0) = {s(ftV2, ftV1)} := h0
    have he1 : Γ.pathEdges (S ftP1) = {s(ftV0, ftV2), s(ftV2, ftV1)} := h1
    have hp0 : Γ.playerCost ftP0 S = 4 := by
      rw [AtomicNetworkCongestionGame.playerCost_eq, he0, Finset.sum_singleton, hcong, he0, he1]
      change ((forcedTriangleGame.lookupLatency s(ftV2, ftV1)).eval _ : ℝ) = 4
      rw [forcedTriangle_lat21]; norm_num
    have hp1 : Γ.playerCost ftP1 S = 6 := by
      rw [AtomicNetworkCongestionGame.playerCost_eq, he1, Finset.sum_pair (by decide),
        hcong, hcong, he0, he1]
      change ((forcedTriangleGame.lookupLatency s(ftV0, ftV2)).eval _ : ℝ) +
        ((forcedTriangleGame.lookupLatency s(ftV2, ftV1)).eval _ : ℝ) = 6
      rw [forcedTriangle_lat02, forcedTriangle_lat21]; norm_num [EncodedLatency.eval_cap1_one]
    rw [hsc, hp0, hp1]
    exact ⟨by norm_num, fun h => by norm_num at h⟩
  · have he0 : Γ.pathEdges (S ftP0) = {s(ftV2, ftV0), s(ftV0, ftV1)} := h0
    have he1 : Γ.pathEdges (S ftP1) = {s(ftV0, ftV1)} := h1
    have hlat01 : Γ.latency s(ftV0, ftV1) 2 = 100 := by
      change ((forcedTriangleGame.lookupLatency s(ftV0, ftV1)).eval 2 : ℝ) = 100
      rw [forcedTriangle_lat01, EncodedLatency.eval_cap1_ge_two (by omega) le_rfl]; norm_num
    have hc01 : Γ.congestion S s(ftV0, ftV1) = 2 := by
      rw [hcong, he0, he1]; simp
    have hp1 : 100 ≤ Γ.playerCost ftP1 S := by
      have h := latency_le_playerCost_of_mem Γ S ftP1 (e := s(ftV0, ftV1)) (by simp [he1])
      rw [hc01, hlat01] at h; exact h
    have hp0 := Γ.playerCost_nonneg ftP0 S
    rw [hsc]
    exact ⟨by linarith, fun h => by linarith⟩
  · have he0 : Γ.pathEdges (S ftP0) = {s(ftV2, ftV0), s(ftV0, ftV1)} := h0
    have he1 : Γ.pathEdges (S ftP1) = {s(ftV0, ftV2), s(ftV2, ftV1)} := h1
    have hlat02 : Γ.latency s(ftV0, ftV2) 2 = 100 := by
      change ((forcedTriangleGame.lookupLatency s(ftV0, ftV2)).eval 2 : ℝ) = 100
      rw [forcedTriangle_lat02, EncodedLatency.eval_cap1_ge_two (by omega) le_rfl]; norm_num
    have hsym : s(ftV0, ftV2) = s(ftV2, ftV0) := Sym2.eq_swap
    have hc02 : Γ.congestion S s(ftV0, ftV2) = 2 := by
      rw [hcong, he0, he1]; simp [hsym]
    have hp1 : 100 ≤ Γ.playerCost ftP1 S := by
      have h := latency_le_playerCost_of_mem Γ S ftP1 (e := s(ftV0, ftV2)) (by simp [he1])
      rw [hc02, hlat02] at h; exact h
    have hp0 := Γ.playerCost_nonneg ftP0 S
    rw [hsc]
    exact ⟨by linarith, fun h => by linarith⟩

/-- The optimal state of `forcedTriangleGame`: player `0` takes `{2, 1}` and player `1` takes
`{0, 1}`. -/
private noncomputable def forcedTriangleOptState (hwf : forcedTriangleGame.WellFormed) :
    (forcedTriangleGame.toGame hwf).State := fun i =>
  match i with
  | ⟨0, _⟩ => edgePath ((forcedTriangleGame_adj ftV2 ftV1).2 (by decide))
  | ⟨1, _⟩ => edgePath ((forcedTriangleGame_adj ftV0 ftV1).2 (by decide))

private theorem forcedTriangleOptState_edges0 (hwf : forcedTriangleGame.WellFormed) :
    (forcedTriangleGame.toGame hwf).pathEdges (forcedTriangleOptState hwf ftP0) =
      {s(ftV2, ftV1)} :=
  pathEdges_edgePath (forcedTriangleGame.toGame hwf) (i := ftP0)
    ((forcedTriangleGame_adj ftV2 ftV1).2 (by decide))

private theorem forcedTriangleOptState_edges1 (hwf : forcedTriangleGame.WellFormed) :
    (forcedTriangleGame.toGame hwf).pathEdges (forcedTriangleOptState hwf ftP1) =
      {s(ftV0, ftV1)} :=
  pathEdges_edgePath (forcedTriangleGame.toGame hwf) (i := ftP1)
    ((forcedTriangleGame_adj ftV0 ftV1).2 (by decide))

private theorem forcedTriangleOptState_socialCost (hwf : forcedTriangleGame.WellFormed) :
    (forcedTriangleGame.toGame hwf).socialCost (forcedTriangleOptState hwf) = 9 := by
  classical
  let Γ := forcedTriangleGame.toGame hwf
  let S := forcedTriangleOptState hwf
  have he0 : Γ.pathEdges (S ftP0) = {s(ftV2, ftV1)} := forcedTriangleOptState_edges0 hwf
  have he1 : Γ.pathEdges (S ftP1) = {s(ftV0, ftV1)} := forcedTriangleOptState_edges1 hwf
  have hcong : ∀ e : Sym2 (Fin forcedTriangleGame.numVertices),
      Γ.congestion S e = (if e ∈ Γ.pathEdges (S ftP0) then 1 else 0) +
        (if e ∈ Γ.pathEdges (S ftP1) then 1 else 0) := by
    intro e
    change (Finset.univ.filter fun j => e ∈ Γ.pathEdges (S j)).card = _
    rw [Finset.card_filter, ftP_sum]
  change Γ.socialCost S = 9
  rw [AtomicNetworkCongestionGame.socialCost_eq_sum_playerCost, ftP_sum,
    AtomicNetworkCongestionGame.playerCost_eq, AtomicNetworkCongestionGame.playerCost_eq,
    he0, he1, Finset.sum_singleton, Finset.sum_singleton, hcong, hcong, he0, he1]
  change ((forcedTriangleGame.lookupLatency s(ftV2, ftV1)).eval _ : ℝ) +
    ((forcedTriangleGame.lookupLatency s(ftV0, ftV1)).eval _ : ℝ) = 9
  rw [forcedTriangle_lat21, forcedTriangle_lat01]
  norm_num [EncodedLatency.eval_cap1_one]

/-- `⟨forcedTriangleGame, 0⟩ ∉ SocialOptimumDecision`: its minimum social cost is `9 > 0`. -/
theorem forcedTriangleGame_not_mem_socialOptimum :
    (⟨forcedTriangleGame, 0⟩ : SocialOptimumInstance) ∉ SocialOptimumDecision := by
  rintro ⟨hwf, S, hS⟩
  have h9 := (forcedTriangle_socialCost_ge_nine hwf S).1
  simp only [Nat.cast_zero] at hS
  linarith

/-- `⟨forcedTriangleGame, 9⟩ ∈ SocialOptimumDecision` (non-vacuity witness). -/
theorem forcedTriangleGame_mem_socialOptimum_nine :
    (⟨forcedTriangleGame, 9⟩ : SocialOptimumInstance) ∈ SocialOptimumDecision := by
  refine ⟨forcedTriangleGame_wellFormed, forcedTriangleOptState forcedTriangleGame_wellFormed, ?_⟩
  rw [forcedTriangleOptState_socialCost]
  norm_num

/-- `⟨forcedTriangleGame, 0⟩ ∉ AtomicMINTB`: its unique social optimum cannot be implemented with
`0` tollbooths. -/
theorem forcedTriangleGame_not_mem_atomicMINTB :
    (⟨forcedTriangleGame, 0⟩ : AtomicMINTBInstance) ∉ AtomicMINTB := by
  classical
  rintro ⟨hwf, S, θ, hopt, himp, hcnt⟩
  let Γ := forcedTriangleGame.toGame hwf
  change Γ.IsSocialOptimum S at hopt
  change Γ.ImplementsState θ S at himp
  change Γ.tolledCount θ ≤ 0 at hcnt
  have hle : Γ.socialCost S ≤ 9 := by
    calc Γ.socialCost S ≤ Γ.socialCost (forcedTriangleOptState hwf) := hopt _
      _ = 9 := forcedTriangleOptState_socialCost hwf
  have hge := forcedTriangle_socialCost_ge_nine hwf S
  have heq9 : Γ.socialCost S = 9 := le_antisymm hle hge.1
  obtain ⟨he0, he1⟩ := hge.2 heq9
  have hzero : ∀ e ∈ Γ.graph.edgeSet, θ.toll e = 0 := by
    intro e he
    by_contra hne
    have hpos : 0 < θ.toll e := lt_of_le_of_ne (θ.nonneg e) (Ne.symm hne)
    have hmem : e ∈ Γ.tolledEdges θ := (Γ.mem_tolledEdges_iff).2 ⟨he, hpos⟩
    have h1 : 1 ≤ Γ.tolledCount θ := by
      rw [Γ.tolledCount_eq_card]
      exact Finset.card_pos.2 ⟨e, hmem⟩
    omega
  have h01_ne : ftV0 ≠ ftV1 := by decide
  let pdev : Γ.Path ftP1 := twoEdgePath ((forcedTriangleGame_adj ftV0 ftV2).2 (by decide))
    ((forcedTriangleGame_adj ftV2 ftV1).2 (by decide)) h01_ne
  have hnash := (implementsState_iff Γ θ S).1 himp ftP1 pdev
  have hcur : (Γ.withTolls θ).playerCost ftP1 S = 7 := by
    rw [AtomicNetworkCongestionGame.withTolls_playerCost, he1, Finset.sum_singleton]
    have hcong : Γ.congestion S s(ftV0, ftV1) = 1 := by
      change (Finset.univ.filter fun j => s(ftV0, ftV1) ∈ Γ.pathEdges (S j)).card = 1
      rw [Finset.card_filter, ftP_sum, he0, he1]; simp
    rw [hcong, hzero s(ftV0, ftV1) ((forcedTriangleGame_adj ftV0 ftV1).2 (by decide))]
    change ((forcedTriangleGame.lookupLatency s(ftV0, ftV1)).eval 1 : ℝ) + 0 = 7
    rw [forcedTriangle_lat01, EncodedLatency.eval_cap1_one]; norm_num
  have hdev_edges : Γ.pathEdges (Function.update S ftP1 pdev ftP1) =
      {s(ftV0, ftV2), s(ftV2, ftV1)} := by
    rw [Function.update_self]
    exact pathEdges_twoEdgePath Γ (i := ftP1)
      ((forcedTriangleGame_adj ftV0 ftV2).2 (by decide))
      ((forcedTriangleGame_adj ftV2 ftV1).2 (by decide)) h01_ne
  have hdev_edges0 : Γ.pathEdges (Function.update S ftP1 pdev ftP0) = {s(ftV2, ftV1)} := by
    rw [Function.update_of_ne (by decide)]; exact he0
  have hdev : (Γ.withTolls θ).playerCost ftP1 (Function.update S ftP1 pdev) = 6 := by
    have hpe : Γ.pathEdges pdev = {s(ftV0, ftV2), s(ftV2, ftV1)} := by
      simpa [Function.update_self] using hdev_edges
    rw [withTolls_playerCost_update, hpe, Finset.sum_pair (by decide)]
    have hc02 : Γ.congestion (Function.update S ftP1 pdev) s(ftV0, ftV2) = 1 := by
      change (Finset.univ.filter fun j =>
        s(ftV0, ftV2) ∈ Γ.pathEdges (Function.update S ftP1 pdev j)).card = 1
      rw [Finset.card_filter, ftP_sum, hdev_edges0, hdev_edges]; simp
    have hc21 : Γ.congestion (Function.update S ftP1 pdev) s(ftV2, ftV1) = 2 := by
      change (Finset.univ.filter fun j =>
        s(ftV2, ftV1) ∈ Γ.pathEdges (Function.update S ftP1 pdev j)).card = 2
      rw [Finset.card_filter, ftP_sum, hdev_edges0, hdev_edges]; simp
    rw [hc02, hc21,
      hzero s(ftV0, ftV2) ((forcedTriangleGame_adj ftV0 ftV2).2 (by decide)),
      hzero s(ftV2, ftV1) ((forcedTriangleGame_adj ftV2 ftV1).2 (by decide))]
    change ((forcedTriangleGame.lookupLatency s(ftV0, ftV2)).eval 1 : ℝ) + 0 +
      (((forcedTriangleGame.lookupLatency s(ftV2, ftV1)).eval 2 : ℝ) + 0) = 6
    rw [forcedTriangle_lat02, forcedTriangle_lat21, EncodedLatency.eval_cap1_one]; norm_num
  linarith

/-- `⟨forcedTriangleGame, 1⟩ ∈ AtomicMINTB` (non-vacuity witness): tolling `{0, 2}` by `1`
implements the social optimum. -/
theorem forcedTriangleGame_mem_atomicMINTB_one :
    (⟨forcedTriangleGame, 1⟩ : AtomicMINTBInstance) ∈ AtomicMINTB := by
  classical
  let Γ := forcedTriangleGame.toGame forcedTriangleGame_wellFormed
  let S := forcedTriangleOptState forcedTriangleGame_wellFormed
  let θ : TollVector (Fin forcedTriangleGame.numVertices) :=
    ⟨fun e => if e = s(ftV0, ftV2) then 1 else 0,
      fun e => by split_ifs <;> norm_num⟩
  refine ⟨forcedTriangleGame_wellFormed, S, θ, ?_, ?_, ?_⟩
  · intro S'
    change Γ.socialCost S ≤ Γ.socialCost S'
    rw [forcedTriangleOptState_socialCost]
    exact (forcedTriangle_socialCost_ge_nine forcedTriangleGame_wellFormed S').1
  · change Γ.ImplementsState θ S
    rw [implementsState_iff]
    have he0 : Γ.pathEdges (S ftP0) = {s(ftV2, ftV1)} :=
      forcedTriangleOptState_edges0 forcedTriangleGame_wellFormed
    have he1 : Γ.pathEdges (S ftP1) = {s(ftV0, ftV1)} :=
      forcedTriangleOptState_edges1 forcedTriangleGame_wellFormed
    intro i p'
    rcases ftP_cases i with rfl | rfl
    · have hcur : (Γ.withTolls θ).playerCost ftP0 S = 2 := by
        rw [AtomicNetworkCongestionGame.withTolls_playerCost, he0, Finset.sum_singleton]
        have hc : Γ.congestion S s(ftV2, ftV1) = 1 := by
          change (Finset.univ.filter fun j => s(ftV2, ftV1) ∈ Γ.pathEdges (S j)).card = 1
          rw [Finset.card_filter, ftP_sum, he0, he1]; simp
        rw [hc]
        change ((forcedTriangleGame.lookupLatency s(ftV2, ftV1)).eval 1 : ℝ) +
          θ.toll s(ftV2, ftV1) = 2
        rw [forcedTriangle_lat21]; simp [θ]
      rw [hcur]
      rcases forcedTriangle_path21_cases p' with hp' | hp'
      · have hpe : Γ.pathEdges (Function.update S ftP0 p' ftP0) = {s(ftV2, ftV1)} := by
          rw [Function.update_self]; exact hp'
        have hmem : s(ftV2, ftV1) ∈ Γ.pathEdges (Function.update S ftP0 p' ftP0) := by
          rw [hpe]; simp
        have hc := one_le_congestion_of_mem Γ (Function.update S ftP0 p') hmem
        have hle := latency_le_playerCost_of_mem (Γ.withTolls θ) (Function.update S ftP0 p')
          ftP0 hmem
        have hm := Γ.latency_mono s(ftV2, ftV1) hc
        have ht := θ.nonneg s(ftV2, ftV1)
        have h1 : Γ.latency s(ftV2, ftV1) 1 = 2 := by
          change ((forcedTriangleGame.lookupLatency s(ftV2, ftV1)).eval 1 : ℝ) = 2
          rw [forcedTriangle_lat21]; norm_num
        change Γ.latency s(ftV2, ftV1) (Γ.congestion (Function.update S ftP0 p') s(ftV2, ftV1)) +
          θ.toll s(ftV2, ftV1) ≤ _ at hle
        linarith
      · have hpe : Γ.pathEdges (Function.update S ftP0 p' ftP0) =
            {s(ftV2, ftV0), s(ftV0, ftV1)} := by
          rw [Function.update_self]; exact hp'
        have hmem : s(ftV0, ftV1) ∈ Γ.pathEdges (Function.update S ftP0 p' ftP0) := by
          rw [hpe]; simp
        have hc := one_le_congestion_of_mem Γ (Function.update S ftP0 p') hmem
        have hle := latency_le_playerCost_of_mem (Γ.withTolls θ) (Function.update S ftP0 p')
          ftP0 hmem
        have hm := Γ.latency_mono s(ftV0, ftV1) hc
        have ht := θ.nonneg s(ftV0, ftV1)
        have h1 : Γ.latency s(ftV0, ftV1) 1 = 7 := by
          change ((forcedTriangleGame.lookupLatency s(ftV0, ftV1)).eval 1 : ℝ) = 7
          rw [forcedTriangle_lat01, EncodedLatency.eval_cap1_one]; norm_num
        change Γ.latency s(ftV0, ftV1) (Γ.congestion (Function.update S ftP0 p') s(ftV0, ftV1)) +
          θ.toll s(ftV0, ftV1) ≤ _ at hle
        linarith
    · have hcur : (Γ.withTolls θ).playerCost ftP1 S = 7 := by
        rw [AtomicNetworkCongestionGame.withTolls_playerCost, he1, Finset.sum_singleton]
        have hc : Γ.congestion S s(ftV0, ftV1) = 1 := by
          change (Finset.univ.filter fun j => s(ftV0, ftV1) ∈ Γ.pathEdges (S j)).card = 1
          rw [Finset.card_filter, ftP_sum, he0, he1]; simp
        rw [hc]
        change ((forcedTriangleGame.lookupLatency s(ftV0, ftV1)).eval 1 : ℝ) +
          θ.toll s(ftV0, ftV1) = 7
        rw [forcedTriangle_lat01, EncodedLatency.eval_cap1_one]; simp [θ]
      rw [hcur]
      rcases forcedTriangle_path01_cases p' with hp' | hp'
      · have hpe : Γ.pathEdges (Function.update S ftP1 p' ftP1) = {s(ftV0, ftV1)} := by
          rw [Function.update_self]; exact hp'
        have hmem : s(ftV0, ftV1) ∈ Γ.pathEdges (Function.update S ftP1 p' ftP1) := by
          rw [hpe]; simp
        have hc := one_le_congestion_of_mem Γ (Function.update S ftP1 p') hmem
        have hle := latency_le_playerCost_of_mem (Γ.withTolls θ) (Function.update S ftP1 p')
          ftP1 hmem
        have hm := Γ.latency_mono s(ftV0, ftV1) hc
        have ht := θ.nonneg s(ftV0, ftV1)
        have h1 : Γ.latency s(ftV0, ftV1) 1 = 7 := by
          change ((forcedTriangleGame.lookupLatency s(ftV0, ftV1)).eval 1 : ℝ) = 7
          rw [forcedTriangle_lat01, EncodedLatency.eval_cap1_one]; norm_num
        change Γ.latency s(ftV0, ftV1) (Γ.congestion (Function.update S ftP1 p') s(ftV0, ftV1)) +
          θ.toll s(ftV0, ftV1) ≤ _ at hle
        linarith
      · have hpe : Γ.pathEdges (Function.update S ftP1 p' ftP1) =
            {s(ftV0, ftV2), s(ftV2, ftV1)} := by
          rw [Function.update_self]; exact hp'
        have hpe0 : Γ.pathEdges (Function.update S ftP1 p' ftP0) = {s(ftV2, ftV1)} := by
          rw [Function.update_of_ne (by decide)]; exact he0
        have hc02 : Γ.congestion (Function.update S ftP1 p') s(ftV0, ftV2) = 1 := by
          change (Finset.univ.filter fun j =>
            s(ftV0, ftV2) ∈ Γ.pathEdges (Function.update S ftP1 p' j)).card = 1
          rw [Finset.card_filter, ftP_sum, hpe0, hpe]; simp
        have hc21 : Γ.congestion (Function.update S ftP1 p') s(ftV2, ftV1) = 2 := by
          change (Finset.univ.filter fun j =>
            s(ftV2, ftV1) ∈ Γ.pathEdges (Function.update S ftP1 p' j)).card = 2
          rw [Finset.card_filter, ftP_sum, hpe0, hpe]; simp
        have hpe' : Γ.pathEdges p' = {s(ftV0, ftV2), s(ftV2, ftV1)} := hp'
        rw [withTolls_playerCost_update, hpe', Finset.sum_pair (by decide), hc02, hc21]
        change 7 ≤ ((forcedTriangleGame.lookupLatency s(ftV0, ftV2)).eval 1 : ℝ) +
          θ.toll s(ftV0, ftV2) +
          (((forcedTriangleGame.lookupLatency s(ftV2, ftV1)).eval 2 : ℝ) +
            θ.toll s(ftV2, ftV1))
        rw [forcedTriangle_lat02, forcedTriangle_lat21, EncodedLatency.eval_cap1_one]
        simp [θ]; norm_num
  · change Γ.tolledCount θ ≤ 1
    have hsub : Γ.tolledEdges θ ⊆ {s(ftV0, ftV2)} := by
      intro e he
      rw [Γ.mem_tolledEdges_iff] at he
      simp only [Finset.mem_singleton]
      by_contra hne
      simp [θ, hne] at he
    calc Γ.tolledCount θ = (Γ.tolledEdges θ).card := Γ.tolledCount_eq_card θ
      _ ≤ ({s(ftV0, ftV2)} : Finset (Sym2 (Fin forcedTriangleGame.numVertices))).card :=
          Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _

end Papers.arxiv_1906_09865

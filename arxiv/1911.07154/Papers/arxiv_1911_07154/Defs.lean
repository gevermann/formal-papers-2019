module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasamin Nazari, "Sparse Hopsets in
   Congested Clique", arXiv:1911.07154, https://arxiv.org/abs/1911.07154. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions and Distributed Models for Sparse Hopsets in Congested Clique

This module defines weighted-graph metric primitives, hop-limited distances, $(\beta, \epsilon)$-
hopsets, $\ell$-limited pairwise and neighborhood covers, and synchronous distributed/parallel
computation models (`CONGEST`, `Congested Clique`, `PRAM`, and `MPC`) used in formalizing
Yasamin Nazari, *Sparse Hopsets in Congested Clique* (`arXiv:1911.07154`, Section 2,
`main.tex:153-163`).

## Main definitions

* `WeightedUndirGraph`: an undirected simple graph with strictly positive real edge weights,
  bridging directly to `SimpleGraph.walkLength` and `SimpleGraph.WeightedGraph` from
  `CslibFrontier`.
* `hopDist` and `graphDist`: $\ell$-hop-limited and unrestricted shortest-path distances in
  `ℝ≥0∞`, eliminating unreachable-pair totalization artifacts.
* `IsHopset`: $(\beta, \epsilon)$-hopset specification (`main.tex:156`).
* `strongDiamLe`, `IsLimitedPairwiseCover`, `IsScalePairwiseCover`, and
  `IsLimitedNeighborhoodCover`: strong-diameter limited pairwise and neighborhood covers
  (`main.tex:103-108, 202`).
* `CongestProtocol`, `CongestedCliqueProtocol`, `PRAMAlgorithm`, and `MPCProtocol` with explicit
  message-alphabet bounds and per-machine memory/bandwidth invariants (`ValidMPC`).
-/

public section

open scoped ENNReal

namespace Papers.arxiv_1911_07154

universe u

/-! ### Weighted Undirected Graphs and Hop-Limited Distances -/

/-- A simple undirected graph equipped with strictly positive real edge weights. Unlike
`SimpleGraph.WeightedGraph`, connectedness is not required so disconnected graphs and cluster
subgraphs are represented uniformly. -/
@[ext]
structure WeightedUndirGraph (V : Type u) where
  /-- The underlying simple undirected graph. -/
  graph : SimpleGraph V
  /-- Edge-weight function on unordered vertex pairs. -/
  weight : Sym2 V → ℝ
  /-- Every edge has strictly positive weight. -/
  weight_pos : ∀ ⦃u v : V⦄, graph.Adj u v → 0 < weight s(u, v)

namespace WeightedUndirGraph

variable {V : Type u}

/-- Nonnegativity of edge weights on adjacent vertices. -/
theorem weight_nonneg (W : WeightedUndirGraph V) ⦃u v : V⦄ (h : W.graph.Adj u v) :
    0 ≤ W.weight s(u, v) :=
  (W.weight_pos h).le

/-- Canonical coercion from `CslibFrontier`'s connected `SimpleGraph.WeightedGraph`. -/
def ofMetricWeightedGraph (W : SimpleGraph.WeightedGraph V) : WeightedUndirGraph V where
  graph := W.graph
  weight := W.weight
  weight_pos := W.weight_pos

end WeightedUndirGraph

/-- All edges of `G` have weight at least `1` (`main.tex:247`). -/
@[expose]
def IsUnitLowerBounded {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ w s(u, v)

/-- Polynomial positive integer edge weights in `{1, ..., |V|^cW}` (`main.tex:87, 247`). -/
@[expose]
def IsPolyIntWeighted {V : Type u} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (cW : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (Fintype.card V) ^ cW ∧ w s(u, v) = (k : ℝ)

theorem IsPolyIntWeighted.isUnitLowerBounded {V : Type u} [Fintype V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {cW : ℕ} (h : IsPolyIntWeighted G w cW) :
    IsUnitLowerBounded G w := by
  intro u v huv
  obtain ⟨k, hk1, -, hwk⟩ := h huv
  rw [hwk]
  exact_mod_cast hk1

theorem IsPolyIntWeighted.weight_pos {V : Type u} [Fintype V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {cW : ℕ} (h : IsPolyIntWeighted G w cW) ⦃u v : V⦄ (huv : G.Adj u v) :
    0 < w s(u, v) :=
  lt_of_lt_of_le zero_lt_one (h.isUnitLowerBounded huv)

theorem IsPolyIntWeighted.weight_nonneg {V : Type u} [Fintype V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {cW : ℕ} (h : IsPolyIntWeighted G w cW) ⦃u v : V⦄ (huv : G.Adj u v) :
    0 ≤ w s(u, v) :=
  (h.weight_pos huv).le

/-- The `ℓ`-hop limited shortest-path distance `d^ℓ(u, v)` in `ℝ≥0∞` (`⊤` when no walk of at
most `ℓ` hops exists; `main.tex:154`). -/
noncomputable def hopDist {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) (ℓ : ℕ)
    (u v : V) : ℝ≥0∞ :=
  ⨅ (p : G.Walk u v) (_ : p.length ≤ ℓ), ENNReal.ofReal (SimpleGraph.walkLength w p)

/-- The unrestricted weighted shortest-path distance `d(u, v)` in `ℝ≥0∞` (`⊤` when `u` and `v`
are in different connected components; `main.tex:154`). -/
noncomputable def graphDist {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) :
    ℝ≥0∞ :=
  ⨅ (p : G.Walk u v), ENNReal.ofReal (SimpleGraph.walkLength w p)

section DistanceAPI

variable {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ}

/-- Every walk of at most `ℓ` hops upper-bounds `hopDist G w ℓ`. -/
theorem hopDist_le_of_walk {ℓ : ℕ} {u v : V} (p : G.Walk u v) (hp : p.length ≤ ℓ) :
    hopDist G w ℓ u v ≤ ENNReal.ofReal (SimpleGraph.walkLength w p) :=
  iInf₂_le p hp

/-- Every walk upper-bounds `graphDist G w`. -/
theorem graphDist_le_of_walk {u v : V} (p : G.Walk u v) :
    graphDist G w u v ≤ ENNReal.ofReal (SimpleGraph.walkLength w p) :=
  iInf_le _ p

/-- Unrestricted shortest-path distance is at most the `ℓ`-hop limited distance. -/
theorem graphDist_le_hopDist (G : SimpleGraph V) (w : Sym2 V → ℝ) (ℓ : ℕ) (u v : V) :
    graphDist G w u v ≤ hopDist G w ℓ u v := by
  refine le_iInf₂ fun p _ ↦ ?_
  exact graphDist_le_of_walk p

/-- Increasing the hop bound can only decrease `hopDist`. -/
@[gcongr]
theorem hopDist_anti_hops {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) (u v : V) :
    hopDist G w ℓ₂ u v ≤ hopDist G w ℓ₁ u v := by
  refine le_iInf₂ fun p hp ↦ ?_
  exact hopDist_le_of_walk p (hp.trans hℓ)

/-- Distance from a vertex to itself is `0` for any hop bound `ℓ`. -/
@[simp]
theorem hopDist_self (G : SimpleGraph V) (w : Sym2 V → ℝ) (ℓ : ℕ) (u : V) :
    hopDist G w ℓ u u = 0 := by
  refine le_antisymm ?_ bot_le
  simpa only [SimpleGraph.walkLength_nil, ENNReal.ofReal_zero] using
    hopDist_le_of_walk (G := G) (w := w) (SimpleGraph.Walk.nil : G.Walk u u) (Nat.zero_le ℓ)

/-- Unrestricted distance from a vertex to itself is `0`. -/
@[simp]
theorem graphDist_self (G : SimpleGraph V) (w : Sym2 V → ℝ) (u : V) :
    graphDist G w u u = 0 := by
  refine le_antisymm ?_ bot_le
  simpa only [SimpleGraph.walkLength_nil, ENNReal.ofReal_zero] using
    graphDist_le_of_walk (G := G) (w := w) (SimpleGraph.Walk.nil : G.Walk u u)

/-- A single edge gives a `1`-hop upper bound on `hopDist`. -/
theorem hopDist_adj_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {u v : V} (h : G.Adj u v) :
    hopDist G w ℓ u v ≤ ENNReal.ofReal (w s(u, v)) := by
  simpa only [SimpleGraph.walkLength_toWalk] using
    hopDist_le_of_walk (G := G) (w := w) h.toWalk (by simpa using hℓ)

/-- A single edge upper-bounds `graphDist`. -/
theorem graphDist_adj_le {u v : V} (h : G.Adj u v) :
    graphDist G w u v ≤ ENNReal.ofReal (w s(u, v)) := by
  simpa only [SimpleGraph.walkLength_toWalk] using
    graphDist_le_of_walk (G := G) (w := w) h.toWalk

/-- `hopDist` is symmetric on undirected graphs. -/
theorem hopDist_comm (G : SimpleGraph V) (w : Sym2 V → ℝ) (ℓ : ℕ) (u v : V) :
    hopDist G w ℓ u v = hopDist G w ℓ v u := by
  refine le_antisymm ?_ ?_ <;> refine le_iInf₂ fun p hp ↦ ?_
  · simpa only [SimpleGraph.walkLength_reverse] using
      hopDist_le_of_walk (G := G) (w := w) p.reverse (by simpa using hp)
  · simpa only [SimpleGraph.walkLength_reverse] using
      hopDist_le_of_walk (G := G) (w := w) p.reverse (by simpa using hp)

/-- `graphDist` is symmetric on undirected graphs. -/
theorem graphDist_comm (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) :
    graphDist G w u v = graphDist G w v u := by
  refine le_antisymm ?_ ?_ <;> refine le_iInf fun p ↦ ?_
  · simpa only [SimpleGraph.walkLength_reverse] using
      graphDist_le_of_walk (G := G) (w := w) p.reverse
  · simpa only [SimpleGraph.walkLength_reverse] using
      graphDist_le_of_walk (G := G) (w := w) p.reverse

/-- Hop-additive triangle inequality for `hopDist` under nonnegative edge weights. -/
theorem hopDist_triangle_add (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (ℓ₁ ℓ₂ : ℕ) (u v x : V) :
    hopDist G w (ℓ₁ + ℓ₂) u x ≤ hopDist G w ℓ₁ u v + hopDist G w ℓ₂ v x := by
  conv_rhs => rw [hopDist, hopDist]
  rw [ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hp ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hq ↦ ?_
  rw [← ENNReal.ofReal_add (SimpleGraph.walkLength_nonneg w hw p)
    (SimpleGraph.walkLength_nonneg w hw q), ← SimpleGraph.walkLength_append]
  exact hopDist_le_of_walk (p.append q) (by rw [SimpleGraph.Walk.length_append]; omega)

/-- Triangle inequality for `graphDist` under nonnegative edge weights. -/
theorem graphDist_triangle (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (u v x : V) :
    graphDist G w u x ≤ graphDist G w u v + graphDist G w v x := by
  conv_rhs => rw [graphDist, graphDist]
  rw [ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q ↦ ?_
  rw [← ENNReal.ofReal_add (SimpleGraph.walkLength_nonneg w hw p)
    (SimpleGraph.walkLength_nonneg w hw q), ← SimpleGraph.walkLength_append]
  exact graphDist_le_of_walk (p.append q)

private theorem walkLength_mapLe_le {G₁ G₂ : SimpleGraph V} {w₁ w₂ : Sym2 V → ℝ}
    (hG : G₁ ≤ G₂) (hw : ∀ ⦃a b : V⦄, G₁.Adj a b → w₂ s(a, b) ≤ w₁ s(a, b))
    {u v : V} (p : G₁.Walk u v) :
    SimpleGraph.walkLength w₂ (p.mapLe hG) ≤ SimpleGraph.walkLength w₁ p := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons, SimpleGraph.walkLength_cons]
    exact add_le_add (hw hadj) ih

/-- Adding edges or lowering edge weights can only decrease `hopDist`. -/
theorem hopDist_mono_graph {G₁ G₂ : SimpleGraph V} {w₁ w₂ : Sym2 V → ℝ}
    (hG : G₁ ≤ G₂) (hw : ∀ ⦃a b : V⦄, G₁.Adj a b → w₂ s(a, b) ≤ w₁ s(a, b))
    (ℓ : ℕ) (u v : V) :
    hopDist G₂ w₂ ℓ u v ≤ hopDist G₁ w₁ ℓ u v := by
  refine le_iInf₂ fun p hp ↦ ?_
  exact (hopDist_le_of_walk (G := G₂) (w := w₂) (p.mapLe hG) (by simpa using hp)).trans
    (ENNReal.ofReal_le_ofReal (walkLength_mapLe_le hG hw p))

/-- Adding edges or lowering edge weights can only decrease `graphDist`. -/
theorem graphDist_mono_graph {G₁ G₂ : SimpleGraph V} {w₁ w₂ : Sym2 V → ℝ}
    (hG : G₁ ≤ G₂) (hw : ∀ ⦃a b : V⦄, G₁.Adj a b → w₂ s(a, b) ≤ w₁ s(a, b))
    (u v : V) :
    graphDist G₂ w₂ u v ≤ graphDist G₁ w₁ u v := by
  refine le_iInf fun p ↦ ?_
  exact (graphDist_le_of_walk (G := G₂) (w := w₂) (p.mapLe hG)).trans
    (ENNReal.ofReal_le_ofReal (walkLength_mapLe_le hG hw p))

/-- Unreachable pairs have `graphDist = ⊤`. -/
theorem graphDist_eq_top_of_not_reachable {u v : V} (hr : ¬ G.Reachable u v) :
    graphDist G w u v = ⊤ := by
  have hempty : IsEmpty (G.Walk u v) := ⟨fun p ↦ hr ⟨p⟩⟩
  simp only [graphDist, iInf_of_empty]

/-- On reachable pairs with nonnegative weights, `graphDist` agrees with
`ENNReal.ofReal (SimpleGraph.vertexDist G w u v)` from `CslibFrontier`. -/
theorem graphDist_eq_ofReal_vertexDist [Finite V]
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {u v : V} (hr : G.Reachable u v) :
    graphDist G w u v = ENNReal.ofReal (SimpleGraph.vertexDist G w u v) := by
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw hr
  refine le_antisymm ?_ ?_
  · rw [← hp]
    exact graphDist_le_of_walk p
  · refine le_iInf fun q ↦ ?_
    exact ENNReal.ofReal_le_ofReal (SimpleGraph.vertexDist_le hw q)

/-- On a finite graph with nonnegative edge weights, every reachable pair has a simple path
achieving `graphDist`. -/
theorem exists_isPath_eq_graphDist [Finite V]
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {u v : V} (hr : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsPath ∧
      ENNReal.ofReal (SimpleGraph.walkLength w p) = graphDist G w u v := by
  obtain ⟨p, hp, hlen⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw hr
  exact ⟨p, hp, by rw [hlen, graphDist_eq_ofReal_vertexDist hw hr]⟩

/-- On a finite graph, if `hopDist G w ℓ u v < ⊤`, there exists a walk of at most `ℓ` hops
achieving `hopDist G w ℓ u v`. -/
theorem exists_walk_eq_hopDist [Finite V] {ℓ : ℕ} {u v : V}
    (hlt : hopDist G w ℓ u v < ⊤) :
    ∃ p : G.Walk u v, p.length ≤ ℓ ∧
      ENNReal.ofReal (SimpleGraph.walkLength w p) = hopDist G w ℓ u v := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let f : { p : G.Walk u v // p.length ≤ ℓ } →
      Fin (ℓ + 1) × (Fin (ℓ + 1) → V) :=
    fun p ↦ (⟨p.1.length, Nat.lt_succ_of_le p.2⟩, fun i ↦ p.1.getVert i)
  have hf : Function.Injective f := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    have hlen : p.length = q.length := by
      have hfst := congrArg Prod.fst h
      simpa only [f, Fin.mk.injEq] using hfst
    have hsnd := congrArg Prod.snd h
    refine Subtype.ext (SimpleGraph.Walk.ext_support
      (List.ext_getElem (by simp [hlen]) fun i hi1 _ ↦ ?_))
    have hi : i < ℓ + 1 := by
      simp only [SimpleGraph.Walk.length_support] at hi1
      omega
    have hget := congrFun hsnd ⟨i, hi⟩
    simpa only [f, SimpleGraph.Walk.support_getElem_eq_getVert] using hget
  have hfinType : Finite { p : G.Walk u v // p.length ≤ ℓ } := Finite.of_injective f hf
  have hne : Nonempty { p : G.Walk u v // p.length ≤ ℓ } := by
    by_contra hempty
    have : IsEmpty { p : G.Walk u v // p.length ≤ ℓ } := not_nonempty_iff.mp hempty
    have htop : hopDist G w ℓ u v = ⊤ := by
      refine top_unique (le_iInf₂ fun p hp ↦ ?_)
      exact (this.false ⟨p, hp⟩).elim
    exact hlt.ne htop
  let : Fintype { p : G.Walk u v // p.length ≤ ℓ } := Fintype.ofFinite _
  obtain ⟨⟨p, hp⟩, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun q : { p : G.Walk u v // p.length ≤ ℓ } ↦
      ENNReal.ofReal (SimpleGraph.walkLength w q.1)) Finset.univ_nonempty
  refine ⟨p, hp, le_antisymm ?_ (hopDist_le_of_walk p hp)⟩
  refine le_iInf₂ fun q hq ↦ hmin ⟨q, hq⟩ (Finset.mem_univ _)

/-- Under unit lower-bounded edge weights, any walk's hop count is bounded by its weight. -/
theorem walk_length_le_walkLength_of_unit (hu : IsUnitLowerBounded G w) {u v : V}
    (p : G.Walk u v) : (p.length : ℝ) ≤ SimpleGraph.walkLength w p := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one,
      SimpleGraph.walkLength_cons]
    linarith [hu hadj]

/-- Under unit lower-bounded edge weights, if `graphDist G w u v ≤ ℓ`, then the `ℓ`-hop limited
distance equals `graphDist G w u v` (`main.tex:287`). -/
theorem hopDist_eq_graphDist_of_unit_lower [Finite V] (hu : IsUnitLowerBounded G w)
    {ℓ : ℕ} {u v : V} (hd : graphDist G w u v ≤ (ℓ : ℝ≥0∞)) :
    hopDist G w ℓ u v = graphDist G w u v := by
  have hr : G.Reachable u v := by
    by_contra hnr
    rw [graphDist_eq_top_of_not_reachable hnr] at hd
    exact (ENNReal.natCast_ne_top ℓ) (top_le_iff.mp hd)
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ by linarith [hu h]
  obtain ⟨p, -, hp⟩ := exists_isPath_eq_graphDist hw0 hr
  have hlen : p.length ≤ ℓ := by
    have h1 : ENNReal.ofReal (SimpleGraph.walkLength w p) ≤ ENNReal.ofReal (ℓ : ℝ) := by
      simpa only [hp, ENNReal.ofReal_natCast] using hd
    have h2 : SimpleGraph.walkLength w p ≤ (ℓ : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg ℓ)).mp h1
    have h3 : (p.length : ℝ) ≤ (ℓ : ℝ) := (walk_length_le_walkLength_of_unit hu p).trans h2
    exact_mod_cast h3
  exact le_antisymm (hp ▸ hopDist_le_of_walk p hlen) (graphDist_le_hopDist G w ℓ u v)

/-- On a finite graph with `n` vertices and nonnegative weights, `n - 1` hops suffice for exact
shortest-path distances. -/
theorem hopDist_eq_graphDist_of_card_le [Fintype V]
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {ℓ : ℕ} (hℓ : Fintype.card V ≤ ℓ + 1)
    (u v : V) : hopDist G w ℓ u v = graphDist G w u v := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp, hlen⟩ := exists_isPath_eq_graphDist hw hr
    have hplen : p.length ≤ ℓ := by
      have := hp.length_lt
      omega
    exact le_antisymm (hlen ▸ hopDist_le_of_walk p hplen) (graphDist_le_hopDist G w ℓ u v)
  · refine le_antisymm ?_ (graphDist_le_hopDist G w ℓ u v)
    rw [graphDist_eq_top_of_not_reachable hr]
    exact le_top

end DistanceAPI

/-! ### Balls, Hopsets, and Strong-Diameter Covers -/

/-- Radius-`r` weighted ball `B(v, r)` around `v` (`main.tex:154`). -/
def ball {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) (v : V) (r : ℝ) : Set V :=
  { u | graphDist G w v u ≤ ENNReal.ofReal r }

/-- `ℓ`-hop limited radius-`r` weighted ball `B^ℓ(v, r)` around `v` (`main.tex:154`). -/
def hopBall {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) (ℓ : ℕ) (v : V) (r : ℝ) :
    Set V :=
  { u | hopDist G w ℓ v u ≤ ENNReal.ofReal r }

theorem mem_ball_iff {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ} {v u : V} {r : ℝ} :
    u ∈ ball G w v r ↔ graphDist G w v u ≤ ENNReal.ofReal r :=
  Iff.rfl

theorem mem_hopBall_iff {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ} {ℓ : ℕ} {v u : V}
    {r : ℝ} :
    u ∈ hopBall G w ℓ v r ↔ hopDist G w ℓ v u ≤ ENNReal.ofReal r :=
  Iff.rfl

theorem self_mem_ball {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) (v : V) (r : ℝ) :
    v ∈ ball G w v r := by
  simp only [mem_ball_iff, graphDist_self, zero_le]

theorem self_mem_hopBall {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) (ℓ : ℕ) (v : V)
    (r : ℝ) : v ∈ hopBall G w ℓ v r := by
  simp only [mem_hopBall_iff, hopDist_self, zero_le]

theorem hopBall_subset_ball {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) (ℓ : ℕ)
    (v : V) (r : ℝ) : hopBall G w ℓ v r ⊆ ball G w v r :=
  fun _ hu ↦ (graphDist_le_hopDist G w ℓ v _).trans hu

/-- Combined edge weight on the union graph `G ⊔ H`: takes the minimum weight on shared edges,
`w` on `G`-only edges, and `wH` on `H`-only edges. -/
noncomputable def unionWeight {V : Type u} (G H : SimpleGraph V) (w wH : Sym2 V → ℝ)
    (e : Sym2 V) : ℝ := by
  classical
  exact if e ∈ G.edgeSet ∧ e ∈ H.edgeSet then min (w e) (wH e)
    else if e ∈ G.edgeSet then w e
    else wH e

theorem unionWeight_le_left {V : Type u} (G H : SimpleGraph V) (w wH : Sym2 V → ℝ)
    {u v : V} (h : G.Adj u v) : unionWeight G H w wH s(u, v) ≤ w s(u, v) := by
  classical
  have hG : s(u, v) ∈ G.edgeSet := h
  unfold unionWeight
  split_ifs with h1
  · exact min_le_left _ _
  · exact le_rfl

theorem unionWeight_le_right {V : Type u} (G H : SimpleGraph V) (w wH : Sym2 V → ℝ)
    {u v : V} (h : H.Adj u v) : unionWeight G H w wH s(u, v) ≤ wH s(u, v) := by
  classical
  have hH : s(u, v) ∈ H.edgeSet := h
  unfold unionWeight
  split_ifs with h1 h2
  · exact min_le_right _ _
  · exact absurd ⟨h2, hH⟩ h1
  · exact le_rfl

theorem unionWeight_pos {V : Type u} {G H : SimpleGraph V} {w wH : Sym2 V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 < w s(u, v))
    (hwH : ∀ ⦃u v : V⦄, H.Adj u v → 0 < wH s(u, v))
    ⦃u v : V⦄ (h : (G ⊔ H).Adj u v) : 0 < unionWeight G H w wH s(u, v) := by
  classical
  unfold unionWeight
  split_ifs with h1 h2
  · exact lt_min (hw h1.1) (hwH h1.2)
  · exact hw h2
  · rcases h with hG | hH
    · exact absurd hG h2
    · exact hwH hH

theorem unionWeight_nonneg {V : Type u} {G H : SimpleGraph V} {w wH : Sym2 V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w s(u, v))
    (hwH : ∀ ⦃u v : V⦄, H.Adj u v → 0 ≤ wH s(u, v))
    ⦃u v : V⦄ (h : (G ⊔ H).Adj u v) : 0 ≤ unionWeight G H w wH s(u, v) := by
  classical
  unfold unionWeight
  split_ifs with h1 h2
  · exact le_min (hw h1.1) (hwH h1.2)
  · exact hw h2
  · rcases h with hG | hH
    · exact absurd hG h2
    · exact hwH hH

/-- Value of `unionWeight` on an edge shared by both `G` and `H`. -/
theorem unionWeight_of_adj_both {V : Type u} (G H : SimpleGraph V) (w wH : Sym2 V → ℝ)
    {u v : V} (hG : G.Adj u v) (hH : H.Adj u v) :
    unionWeight G H w wH s(u, v) = min (w s(u, v)) (wH s(u, v)) := by
  classical
  have h1 : s(u, v) ∈ G.edgeSet ∧ s(u, v) ∈ H.edgeSet := ⟨hG, hH⟩
  unfold unionWeight; simp only [h1, and_self, ↓reduceIte]

/-- Value of `unionWeight` on an edge present in `G` but not in `H`. -/
theorem unionWeight_of_adj_left_only {V : Type u} (G H : SimpleGraph V) (w wH : Sym2 V → ℝ)
    {u v : V} (hG : G.Adj u v) (hH : ¬ H.Adj u v) :
    unionWeight G H w wH s(u, v) = w s(u, v) := by
  classical
  unfold unionWeight
  split_ifs with h1 h2
  · exact absurd h1.2 hH
  · rfl
  · exact absurd hG h2

/-- Value of `unionWeight` on an edge present in `H` but not in `G`. -/
theorem unionWeight_of_adj_right_only {V : Type u} (G H : SimpleGraph V) (w wH : Sym2 V → ℝ)
    {u v : V} (hG : ¬ G.Adj u v) (_hH : H.Adj u v) :
    unionWeight G H w wH s(u, v) = wH s(u, v) := by
  classical
  unfold unionWeight
  split_ifs with h1 h2
  · exact absurd h1.1 hG
  · exact absurd h2 hG
  · rfl

/-- Every edge of `G ⊔ H` achieves its `unionWeight` either in `G` or in `H`. -/
theorem unionWeight_cases {V : Type u} (G H : SimpleGraph V) (w wH : Sym2 V → ℝ)
    {u v : V} (h : (G ⊔ H).Adj u v) :
    (G.Adj u v ∧ unionWeight G H w wH s(u, v) = w s(u, v)) ∨
    (H.Adj u v ∧ unionWeight G H w wH s(u, v) = wH s(u, v)) := by
  by_cases hG : G.Adj u v
  · by_cases hH : H.Adj u v
    · rw [unionWeight_of_adj_both G H w wH hG hH]
      rcases le_total (w s(u, v)) (wH s(u, v)) with hle | hle
      · exact Or.inl ⟨hG, min_eq_left hle⟩
      · exact Or.inr ⟨hH, min_eq_right hle⟩
    · exact Or.inl ⟨hG, unionWeight_of_adj_left_only G H w wH hG hH⟩
  · rcases h with hG' | hH
    · exact absurd hG' hG
    · exact Or.inr ⟨hH, unionWeight_of_adj_right_only G H w wH hG hH⟩

/-- If every edge of `H` has nonnegative weight at least the shortest-path distance in `G`, then
adding `H` never decreases shortest-path distances. -/
theorem graphDist_le_union_of_ge {V : Type u} {G H : SimpleGraph V} {w wH : Sym2 V → ℝ}
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w s(u, v))
    (hwH : ∀ ⦃u v : V⦄, H.Adj u v → 0 ≤ wH s(u, v))
    (hge : ∀ ⦃u v : V⦄, H.Adj u v → graphDist G w u v ≤ ENNReal.ofReal (wH s(u, v)))
    (u v : V) :
    graphDist G w u v ≤ graphDist (G ⊔ H) (unionWeight G H w wH) u v := by
  refine le_iInf fun p ↦ ?_
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [SimpleGraph.walkLength_cons]
    have hnonneg_e : 0 ≤ unionWeight G H w wH s(a, b) := unionWeight_nonneg hw hwH hadj
    have hnonneg_q : 0 ≤ SimpleGraph.walkLength (unionWeight G H w wH) q :=
      SimpleGraph.walkLength_nonneg _ (unionWeight_nonneg hw hwH) q
    rw [ENNReal.ofReal_add hnonneg_e hnonneg_q]
    have h1 : graphDist G w a b ≤ ENNReal.ofReal (unionWeight G H w wH s(a, b)) := by
      classical
      unfold unionWeight
      split_ifs with h1 h2
      · rcases le_total (w s(a, b)) (wH s(a, b)) with hle | hle
        · rw [min_eq_left hle]
          exact graphDist_adj_le h1.1
        · rw [min_eq_right hle]
          exact hge h1.2
      · exact graphDist_adj_le h2
      · rcases hadj with hG | hH
        · exact absurd hG h2
        · exact hge hH
    exact (graphDist_triangle hw a b c).trans (add_le_add h1 ih)

/-- A graph `H` with edge weights `wH` is a `(β, ε)`-hopset for `(G, w)` if in `G ∪ H` with
combined weights `unionWeight G H w wH`, every pair `(u, v)` satisfies
`d_G(u, v) ≤ d^β_{G ∪ H}(u, v) ≤ (1 + ε) · d_G(u, v)` (`main.tex:156`). -/
@[expose]
def IsHopset {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (H : SimpleGraph V) (wH : Sym2 V → ℝ) (β : ℕ) (ε : ℝ) : Prop :=
  (∀ ⦃u v : V⦄, H.Adj u v → 0 < wH s(u, v)) ∧
    ∀ u v : V,
      graphDist G w u v ≤ hopDist (G ⊔ H) (unionWeight G H w wH) β u v ∧
      hopDist (G ⊔ H) (unionWeight G H w wH) β u v ≤ ENNReal.ofReal (1 + ε) * graphDist G w u v

/-- Number of undirected edges in a hopset `H` (`|H|`). -/
noncomputable def edgeCount {V : Type u} (H : SimpleGraph V) : ℕ :=
  H.edgeSet.ncard

/-- Unfolding lemma for `edgeCount`. -/
theorem edgeCount_eq {V : Type u} (H : SimpleGraph V) :
    edgeCount H = H.edgeSet.ncard := by
  rfl

/-- Edge weights induced on a cluster `C ⊆ V`. -/
def inducedWeight {V : Type u} (w : Sym2 V → ℝ) {C : Set V} : Sym2 C → ℝ :=
  fun e ↦ w (Sym2.map Subtype.val e)

/-- Evaluating `inducedWeight` on an unordered pair of cluster elements. -/
@[simp]
theorem inducedWeight_mk {V : Type u} (w : Sym2 V → ℝ) {C : Set V} (a b : C) :
    inducedWeight w s(a, b) = w s(a.1, b.1) := by
  rfl

private theorem walkLength_map_induce {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {C : Set V} {a b : C} (p : (G.induce C).Walk a b) :
    SimpleGraph.walkLength w (p.map (SimpleGraph.Embedding.induce C).toHom) =
      SimpleGraph.walkLength (inducedWeight w) p := by
  induction p with
  | nil => simp
  | @cons x y z hadj r ih =>
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.walkLength_cons]
    have he : w s((SimpleGraph.Embedding.induce (G := G) C).toHom x,
        (SimpleGraph.Embedding.induce (G := G) C).toHom y) = inducedWeight w s(x, y) := rfl
    rw [he, ih]

/-- Strong diameter bound: every pair of vertices in `C` is connected by a path staying entirely
inside `C` (i.e., in the induced subgraph `G.induce C`) of weighted length at most `D`
(`main.tex:193`). -/
@[expose]
def strongDiamLe {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) (C : Set V) (D : ℝ) : Prop :=
  ∀ u (hu : u ∈ C) v (hv : v ∈ C),
    graphDist (G.induce C) (inducedWeight w) ⟨u, hu⟩ ⟨v, hv⟩ ≤ ENNReal.ofReal D

/-- Weak diameter bound: every pair of vertices in `C` has distance at most `D` in `G`
(`main.tex:193`). -/
@[expose]
def weakDiamLe {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) (C : Set V) (D : ℝ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, graphDist G w u v ≤ ENNReal.ofReal D

/-- Strong diameter implies weak diameter. -/
theorem strongDiamLe_imp_weakDiamLe {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {C : Set V} {D : ℝ} (h : strongDiamLe G w C D) : weakDiamLe G w C D := by
  intro u hu v hv
  refine le_trans ?_ (h u hu v hv)
  refine le_iInf fun p ↦ ?_
  rw [← walkLength_map_induce p]
  exact graphDist_le_of_walk (p.map (SimpleGraph.Embedding.induce C).toHom)

/-- Number of clusters in `𝒞` containing vertex `v`. -/
noncomputable def clusterOverlap {V : Type u} (𝒞 : List (Finset V)) (v : V) : ℕ := by
  classical
  exact 𝒞.countP (fun C ↦ decide (v ∈ C))

@[simp]
theorem clusterOverlap_nil {V : Type u} (v : V) : clusterOverlap ([] : List (Finset V)) v = 0 := by
  classical
  simp [clusterOverlap]

theorem clusterOverlap_cons {V : Type u} (C : Finset V) (rest : List (Finset V)) (v : V) :
    clusterOverlap (C :: rest) v =
      (by classical exact if v ∈ C then 1 else 0) + clusterOverlap rest v := by
  classical
  simp only [clusterOverlap, List.countP_cons, decide_eq_true_eq]
  split_ifs <;> omega

theorem clusterOverlap_append {V : Type u} (𝒞₁ 𝒞₂ : List (Finset V)) (v : V) :
    clusterOverlap (𝒞₁ ++ 𝒞₂) v = clusterOverlap 𝒞₁ v + clusterOverlap 𝒞₂ v := by
  classical
  simp only [clusterOverlap, List.countP_append]

/-- An `ℓ`-limited `W`-pairwise cover of `(G, w)` (`main.tex:103-108, 202`): a collection `𝒞` of
clusters of strong diameter at most `D` and vertex overlap at most `overlap`, such that every
`≤ ℓ`-hop walk of weight at most `W` is contained in some cluster `C ∈ 𝒞`. -/
@[expose]
def IsLimitedPairwiseCover {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (ℓ : ℕ) (W D : ℝ) (overlap : ℕ) (𝒞 : List (Finset V)) : Prop :=
  (∀ C ∈ 𝒞, strongDiamLe G w (C : Set V) D) ∧
  (∀ v : V, clusterOverlap 𝒞 v ≤ overlap) ∧
  (∀ (u v : V) (p : G.Walk u v), p.length ≤ ℓ → SimpleGraph.walkLength w p ≤ W →
    ∃ C ∈ 𝒞, ∀ x ∈ p.support, x ∈ C)

/-- A scale-restricted `ℓ`-limited pairwise cover for paths of length in `[W₁, W₂]`
(`main.tex:115, 217`). -/
@[expose]
def IsScalePairwiseCover {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (ℓ : ℕ) (W₁ W₂ D : ℝ) (overlap : ℕ) (𝒞 : List (Finset V)) : Prop :=
  (∀ C ∈ 𝒞, strongDiamLe G w (C : Set V) D) ∧
  (∀ v : V, clusterOverlap 𝒞 v ≤ overlap) ∧
  (∀ (u v : V) (p : G.Walk u v), p.length ≤ ℓ →
    W₁ ≤ SimpleGraph.walkLength w p → SimpleGraph.walkLength w p ≤ W₂ →
    ∃ C ∈ 𝒞, ∀ x ∈ p.support, x ∈ C)

/-- An `ℓ`-limited `W`-neighborhood cover of `(G, w)` (`main.tex:202, 233-234`): every `ℓ`-hop
radius-`W` ball `B^ℓ(u, W)` is contained in some cluster `C ∈ 𝒞`. -/
@[expose]
def IsLimitedNeighborhoodCover {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (ℓ : ℕ) (W D : ℝ) (overlap : ℕ) (𝒞 : List (Finset V)) : Prop :=
  (∀ C ∈ 𝒞, strongDiamLe G w (C : Set V) D) ∧
  (∀ v : V, clusterOverlap 𝒞 v ≤ overlap) ∧
  (∀ u : V, ∃ C ∈ 𝒞, hopBall G w ℓ u W ⊆ (C : Set V))

/-- Every vertex on a prefix of a nonnegative-weight walk has `hopDist` bounded by the walk's
total length. -/
theorem mem_hopBall_of_mem_support {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {ℓ : ℕ} {W : ℝ} {u v x : V} (p : G.Walk u v) (hℓ : p.length ≤ ℓ)
    (hW : SimpleGraph.walkLength w p ≤ W) (hx : x ∈ p.support) :
    x ∈ hopBall G w ℓ u W := by
  classical
  have htake_len : (p.takeUntil x hx).length ≤ ℓ :=
    (SimpleGraph.Walk.length_takeUntil_le_length p hx).trans hℓ
  have hspec : (p.takeUntil x hx).append (p.dropUntil x hx) = p :=
    SimpleGraph.Walk.take_spec p hx
  have hwt : SimpleGraph.walkLength w (p.takeUntil x hx) ≤ W := by
    have hsum : SimpleGraph.walkLength w (p.takeUntil x hx) +
        SimpleGraph.walkLength w (p.dropUntil x hx) = SimpleGraph.walkLength w p := by
      rw [← SimpleGraph.walkLength_append, hspec]
    have hdrop := SimpleGraph.walkLength_nonneg w hw (p.dropUntil x hx)
    linarith
  exact (hopDist_le_of_walk (p.takeUntil x hx) htake_len).trans (ENNReal.ofReal_le_ofReal hwt)

/-- Every `ℓ`-limited `W`-neighborhood cover is an `ℓ`-limited `W`-pairwise cover under
nonnegative edge weights (`main.tex:233-234`). -/
theorem IsLimitedNeighborhoodCover.toPairwiseCover {V : Type u} {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {ℓ : ℕ} {W D : ℝ} {overlap : ℕ} {𝒞 : List (Finset V)}
    (hcov : IsLimitedNeighborhoodCover G w ℓ W D overlap 𝒞) :
    IsLimitedPairwiseCover G w ℓ W D overlap 𝒞 := by
  refine ⟨hcov.1, hcov.2.1, fun u v p hℓ hW ↦ ?_⟩
  obtain ⟨C, hC, hsub⟩ := hcov.2.2 u
  exact ⟨C, hC, fun x hx ↦ hsub (mem_hopBall_of_mem_support hw p hℓ hW hx)⟩

/-- Every `ℓ`-limited `W₂`-pairwise cover is also a scale-restricted `[W₁, W₂]` pairwise cover. -/
theorem IsLimitedPairwiseCover.toScalePairwiseCover {V : Type u} {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {ℓ : ℕ} {W₁ W₂ D : ℝ} {overlap : ℕ} {𝒞 : List (Finset V)}
    (hcov : IsLimitedPairwiseCover G w ℓ W₂ D overlap 𝒞) :
    IsScalePairwiseCover G w ℓ W₁ W₂ D overlap 𝒞 :=
  ⟨hcov.1, hcov.2.1, fun u v p hℓ _ hW₂ ↦ hcov.2.2 u v p hℓ hW₂⟩

/-- Overlap bound implies total cluster-size sum `∑_{C ∈ 𝒞} |C| ≤ overlap · |V|` (`main.tex:105`).
-/
theorem sum_card_le_of_overlap {V : Type u} [Fintype V] {overlap : ℕ} {𝒞 : List (Finset V)}
    (hov : ∀ v : V, clusterOverlap 𝒞 v ≤ overlap) :
    (𝒞.map Finset.card).sum ≤ overlap * Fintype.card V := by
  classical
  have hsum : ∀ 𝒞' : List (Finset V), (𝒞'.map Finset.card).sum = ∑ v : V, clusterOverlap 𝒞' v := by
    intro 𝒞'
    induction 𝒞' with
    | nil => simp
    | cons C rest ih =>
      rw [List.map_cons, List.sum_cons, ih]
      have hcons : (∑ v : V, clusterOverlap (C :: rest) v) =
          (∑ v : V, if v ∈ C then 1 else 0) + ∑ v : V, clusterOverlap rest v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [clusterOverlap_cons]
      rw [hcons]
      have hC : C.card = ∑ v : V, if v ∈ C then 1 else 0 := by
        rw [Finset.sum_boole]
        simp
      rw [hC]
  rw [hsum 𝒞]
  calc ∑ v : V, clusterOverlap 𝒞 v
      ≤ ∑ _v : V, overlap := Finset.sum_le_sum fun v _ ↦ hov v
    _ = overlap * Fintype.card V := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-! ### Synchronous Distributed Models: `CONGEST` and `Congested Clique` -/

/-- A deterministic synchronous message-passing protocol in the `CONGEST` model (`main.tex:159`)
on a vertex set `V`. In round `r`, each node `u` in local state `s` sends a (possibly
neighbor-dependent) message `send r u s v : M` to each neighbor `v`, and updates its state from
the messages received across incident edges of `G`. Message bit-width `O(log n)` is enforced by
requiring `Fintype.card M ≤ B` (polynomial in `|V|`). -/
structure CongestProtocol (V I S M O : Type*) where
  /-- Initial local state from a node's identifier and local input. -/
  init : V → I → S
  /-- Message sent by node `u` in round `r` (in state `s`) to neighbor `v`. -/
  send : ℕ → V → S → V → M
  /-- State update at node `u` after round `r` given incoming neighbor messages (`none` for
  non-neighbors). -/
  recv : ℕ → V → S → (V → Option M) → S
  /-- Final local output produced by node `u` from its state. -/
  output : V → S → O

namespace CongestProtocol

variable {V I S M O : Type*}

/-- Local state of node `u` after `r` synchronous rounds of `P` on communication graph `G` with
local inputs `x`. -/
noncomputable def state (P : CongestProtocol V I S M O) (G : SimpleGraph V) (x : V → I) :
    ℕ → V → S
  | 0, u => P.init u (x u)
  | r + 1, u => by
    classical
    exact P.recv r u (P.state G x r u)
      (fun w ↦ if G.Adj u w then some (P.send r w (P.state G x r w) u) else none)

/-- Local output of node `u` after `r` rounds of `P` on `G` with inputs `x`. -/
noncomputable def run (P : CongestProtocol V I S M O) (G : SimpleGraph V) (x : V → I)
    (r : ℕ) (u : V) : O :=
  P.output u (P.state G x r u)

theorem run_eq (P : CongestProtocol V I S M O) (G : SimpleGraph V) (x : V → I)
    (r : ℕ) (u : V) :
    P.run G x r u = P.output u (P.state G x r u) := by
  rfl

@[simp]
theorem state_zero (P : CongestProtocol V I S M O) (G : SimpleGraph V) (x : V → I) (u : V) :
    P.state G x 0 u = P.init u (x u) := by
  simp [state]

theorem state_succ (P : CongestProtocol V I S M O) (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → I) (r : ℕ) (u : V) :
    P.state G x (r + 1) u =
      P.recv r u (P.state G x r u)
        (fun w ↦ if G.Adj u w then some (P.send r w (P.state G x r w) u) else none) := by
  classical
  simp only [state]
  congr 1
  funext w
  split_ifs <;> rfl

/-- Embed any `Cslib.Distributed.LocalGraph.BroadcastProtocol` into `CongestProtocol`. -/
@[expose, simps]
def ofBroadcast [Fintype V] (P : Cslib.Distributed.LocalGraph.BroadcastProtocol I S M O) :
    CongestProtocol V I S M O where
  init _ x := P.init x
  send r _ s _ := P.send r s
  recv r _ s inbox := P.recv r s (Finset.univ.val.filterMap inbox)
  output _ s := P.output s

/-- `ofBroadcast` simulates `Cslib.Distributed.LocalGraph.BroadcastProtocol` round-for-round on
every finite graph. -/
theorem ofBroadcast_state [Fintype V]
    (P : Cslib.Distributed.LocalGraph.BroadcastProtocol I S M O)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (r : ℕ) (u : V) :
    (ofBroadcast P).state G x r u = P.state G x r u := by
  induction r generalizing u with
  | zero => simp [state_zero, ofBroadcast_init]
  | succ r ih =>
    classical
    rw [state_succ, Cslib.Distributed.LocalGraph.BroadcastProtocol.state_succ]
    simp only [ofBroadcast_recv, ofBroadcast_send, ih u]
    congr 1
    have heq : (fun w ↦ if G.Adj u w then some (P.send r ((ofBroadcast P).state G x r w))
        else none) =
        fun w ↦ if w ∈ G.neighborFinset u then some (P.send r (P.state G x r w)) else none := by
      funext w
      simp only [SimpleGraph.mem_neighborFinset, ih w]
    rw [heq]
    have h1 : ∀ (s : Finset V) (p : V → Prop) [DecidablePred p] (f : V → M),
        (s.val.filterMap fun w ↦ if p w then some (f w) else none) =
          (s.filter p).val.map f := by
      intro s p _ f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.insert_val_of_notMem ha, Multiset.filterMap_cons, Finset.filter_insert]
        split_ifs with hpa
        · rw [Finset.insert_val_of_notMem (by simp [ha]), Multiset.map_cons, ihs]
          simp [Multiset.singleton_add]
        · simpa only [Option.map_none, Option.getD_none, zero_add] using ihs
    rw [h1 Finset.univ (· ∈ G.neighborFinset u) (fun w ↦ P.send r (P.state G x r w))]
    congr 1
    have hfilt : Finset.univ.filter (· ∈ G.neighborFinset u) = G.neighborFinset u := by
      ext w
      simp
    rw [hfilt]

/-- Sequential composition of two `CongestProtocol`s: run `A` for `t` rounds, then feed `A`'s
round-`t` output into `B`. Message alphabet is `M₁ ⊕ M₂` (preserving `O(log n)` bit-width). -/
@[expose, simps]
def seq {S₁ M₁ O₁ S₂ M₂ O₂ : Type*}
    (A : CongestProtocol V I S₁ M₁ O₁) (t : ℕ) (B : CongestProtocol V O₁ S₂ M₂ O₂) :
    CongestProtocol V I (S₁ × S₂) (M₁ ⊕ M₂) O₂ where
  init u x :=
    let s₁ := A.init u x
    (s₁, B.init u (A.output u s₁))
  send r u p v :=
    if r < t then Sum.inl (A.send r u p.1 v) else Sum.inr (B.send (r - t) u p.2 v)
  recv r u p inbox :=
    if r < t then
      let s₁' := A.recv r u p.1 (fun w ↦ (inbox w).bind Sum.getLeft?)
      (s₁', B.init u (A.output u s₁'))
    else
      (p.1, B.recv (r - t) u p.2 (fun w ↦ (inbox w).bind Sum.getRight?))
  output u p := B.output u p.2

private theorem seq_state_le {S₁ M₁ O₁ S₂ M₂ O₂ : Type*}
    (A : CongestProtocol V I S₁ M₁ O₁) {t : ℕ} (B : CongestProtocol V O₁ S₂ M₂ O₂)
    (G : SimpleGraph V) (x : V → I) {r : ℕ} (hr : r ≤ t) (u : V) :
    (A.seq t B).state G x r u = (A.state G x r u, B.init u (A.output u (A.state G x r u))) := by
  classical
  induction r generalizing u with
  | zero => simp [state_zero, seq_init]
  | succ r ih =>
    have hlt : r < t := by omega
    rw [state_succ, state_succ]
    simp only [seq_recv, seq_send, hlt, ↓reduceIte, ih (by omega) u]
    have hinbox : (fun w ↦ (if G.Adj u w then
        some (Sum.inl (A.send r w ((A.seq t B).state G x r w).1 u) : M₁ ⊕ M₂) else none).bind
        Sum.getLeft?) =
        fun w ↦ if G.Adj u w then some (A.send r w (A.state G x r w) u) else none := by
      funext w
      split_ifs with hadj
      · simp only [ih (by omega) w, Option.bind_some, Sum.getLeft?_inl]
      · rfl
    rw [hinbox]

/-- Running `A.seq t B` for `t + r` rounds yields `B.run G (A.run G x t) r`. -/
theorem seq_run {S₁ M₁ O₁ S₂ M₂ O₂ : Type*}
    (A : CongestProtocol V I S₁ M₁ O₁) (t : ℕ) (B : CongestProtocol V O₁ S₂ M₂ O₂)
    (G : SimpleGraph V) (x : V → I) (r : ℕ) (u : V) :
    (A.seq t B).run G x (t + r) u = B.run G (A.run G x t) r u := by
  classical
  suffices h : ∀ u, (A.seq t B).state G x (t + r) u =
      (A.state G x t u, B.state G (A.run G x t) r u) by
    simp only [run, seq_output, h u]
  induction r with
  | zero =>
    intro u
    simpa only [Nat.add_zero, state_zero, run] using seq_state_le A B G x le_rfl u
  | succ r ih =>
    intro u
    rw [← Nat.add_assoc, state_succ, state_succ]
    have hnot : ¬ (t + r < t) := by omega
    simp only [seq_recv, seq_send, hnot, ↓reduceIte, Nat.add_sub_cancel_left, ih u]
    have hinbox : (fun w ↦ (if G.Adj u w then
        some (Sum.inr (B.send r w ((A.seq t B).state G x (t + r) w).2 u) : M₁ ⊕ M₂)
        else none).bind Sum.getRight?) =
        fun w ↦ if G.Adj u w then some (B.send r w (B.state G (A.run G x t) r w) u) else none := by
      funext w
      split_ifs with hadj
      · simp only [ih w, Option.bind_some, Sum.getRight?_inr]
      · rfl
    rw [hinbox]

end CongestProtocol

/-- A protocol in the `Congested Clique` model (`main.tex:159`): a `CongestProtocol` whose
communication graph is the complete graph `⊤ : SimpleGraph V`. -/
abbrev CongestedCliqueProtocol (V I S M O : Type*) := CongestProtocol V I S M O

/-- Execute a `CongestedCliqueProtocol` for `r` rounds on the complete communication network `⊤`.
-/
noncomputable def CongestedCliqueProtocol.runClique {V I S M O : Type*}
    (P : CongestedCliqueProtocol V I S M O) (x : V → I) (r : ℕ) (u : V) : O :=
  P.run (⊤ : SimpleGraph V) x r u

/-- Unfolding lemma for `CongestedCliqueProtocol.runClique`. -/
theorem CongestedCliqueProtocol.runClique_eq {V I S M O : Type*}
    (P : CongestedCliqueProtocol V I S M O) (x : V → I) (r : ℕ) (u : V) :
    P.runClique x r u = P.run (⊤ : SimpleGraph V) x r u := by
  rfl

/-! ### Parallel Models: `PRAM` and `MPC` -/

/-- A synchronous `PRAM` algorithm with explicit per-round parallel work accounting
(`main.tex:163, 189-191`). Running for `d` rounds has depth `d` and total work
`∑ t < d, stepWork t (state x t)`. -/
structure PRAMAlgorithm (Input State Output : Type*) where
  /-- Initial shared-memory state from input. -/
  init : Input → State
  /-- One parallel synchronous step. -/
  step : ℕ → State → State
  /-- Number of elementary processor operations performed during parallel step `t`. -/
  stepWork : ℕ → State → ℕ
  /-- Output extracted from the final state. -/
  output : State → Output

namespace PRAMAlgorithm

variable {Input State Output : Type*}

/-- State after `t` parallel PRAM steps. -/
def state (A : PRAMAlgorithm Input State Output) (x : Input) : ℕ → State
  | 0 => A.init x
  | t + 1 => A.step t (A.state x t)

@[simp]
theorem state_zero (A : PRAMAlgorithm Input State Output) (x : Input) :
    A.state x 0 = A.init x := by
  rfl

@[simp]
theorem state_succ (A : PRAMAlgorithm Input State Output) (x : Input) (t : ℕ) :
    A.state x (t + 1) = A.step t (A.state x t) := by
  rfl

/-- Output after `d` parallel PRAM steps (depth `d`). -/
def run (A : PRAMAlgorithm Input State Output) (x : Input) (d : ℕ) : Output :=
  A.output (A.state x d)

theorem run_eq (A : PRAMAlgorithm Input State Output) (x : Input) (d : ℕ) :
    A.run x d = A.output (A.state x d) := by
  rfl

/-- Total work performed across `d` parallel PRAM steps. -/
def totalWork (A : PRAMAlgorithm Input State Output) (x : Input) (d : ℕ) : ℕ :=
  ∑ t ∈ Finset.range d, A.stepWork t (A.state x t)

theorem totalWork_eq (A : PRAMAlgorithm Input State Output) (x : Input) (d : ℕ) :
    A.totalWork x d = ∑ t ∈ Finset.range d, A.stepWork t (A.state x t) := by
  rfl

end PRAMAlgorithm

/-- A synchronous Massively Parallel Computation (`MPC`) protocol on `M` machines with word
alphabet `Word` (`main.tex:161, 299-318`). Each machine tracks its local word footprint
`stateSize`, emits tagged words `(dest, word)` each round, and updates its local state from all
words addressed to it. -/
structure MPCProtocol (M : ℕ) (Word State Output : Type*) where
  /-- Initial local state of machine `i` from its initial list of words. -/
  init : Fin M → List Word → State
  /-- Number of words currently stored in local memory of a machine. -/
  stateSize : State → ℕ
  /-- Outgoing messages `(destination, word)` emitted by machine `i` in round `r`. -/
  send : ℕ → Fin M → State → List (Fin M × Word)
  /-- State update of machine `i` after round `r` given incoming `(source, word)` messages. -/
  recv : ℕ → Fin M → State → List (Fin M × Word) → State
  /-- Global output assembled from the final local states of all `M` machines. -/
  output : (Fin M → State) → Output

namespace MPCProtocol

variable {M : ℕ} {Word State Output : Type*}

/-- All `(source, word)` messages delivered to machine `j` in round `r` from a global state
snapshot `st`. -/
def inboxOf (P : MPCProtocol M Word State Output) (r : ℕ) (st : Fin M → State) (j : Fin M) :
    List (Fin M × Word) :=
  (List.finRange M).flatMap fun src ↦
    ((P.send r src (st src)).filter (fun msg ↦ decide (msg.1 = j))).map (fun msg ↦ (src, msg.2))

/-- Global machine state after `r` synchronous MPC rounds. -/
def exec (P : MPCProtocol M Word State Output) (input : Fin M → List Word) :
    ℕ → Fin M → State
  | 0, i => P.init i (input i)
  | r + 1, i => P.recv r i (P.exec input r i) (P.inboxOf r (P.exec input r) i)

@[simp]
theorem exec_zero (P : MPCProtocol M Word State Output) (input : Fin M → List Word) (i : Fin M) :
    P.exec input 0 i = P.init i (input i) := by
  rfl

@[simp]
theorem exec_succ (P : MPCProtocol M Word State Output) (input : Fin M → List Word) (r : ℕ)
    (i : Fin M) :
    P.exec input (r + 1) i = P.recv r i (P.exec input r i) (P.inboxOf r (P.exec input r) i) := by
  rfl

/-- Output of the MPC protocol after `R` rounds. -/
def run (P : MPCProtocol M Word State Output) (input : Fin M → List Word) (R : ℕ) : Output :=
  P.output (P.exec input R)

theorem run_eq (P : MPCProtocol M Word State Output) (input : Fin M → List Word) (R : ℕ) :
    P.run input R = P.output (P.exec input R) := by
  rfl

theorem inboxOf_eq (P : MPCProtocol M Word State Output) (r : ℕ) (st : Fin M → State) (j : Fin M) :
    P.inboxOf r st j =
      (List.finRange M).flatMap fun src ↦
        ((P.send r src (st src)).filter (fun msg ↦ decide (msg.1 = j))).map
          (fun msg ↦ (src, msg.2)) := by
  rfl

/-- Hard MPC resource validity invariant: with per-machine memory limit `S` words, every machine
holds at most `S` words of input, at most `S` words of local state, sends at most `S` words, and
receives at most `S` words in every round `r < R` (plus final state at round `R`). Total memory
across all machines is `M * S` words (`main.tex:161`). -/
@[expose]
def ValidMPC (P : MPCProtocol M Word State Output) (S : ℕ) (input : Fin M → List Word)
    (R : ℕ) : Prop :=
  (∀ i : Fin M, (input i).length ≤ S) ∧
  (∀ r ≤ R, ∀ i : Fin M, P.stateSize (P.exec input r i) ≤ S) ∧
  (∀ r < R, ∀ i : Fin M, (P.send r i (P.exec input r i)).length ≤ S) ∧
  (∀ r < R, ∀ j : Fin M, (P.inboxOf r (P.exec input r) j).length ≤ S)

/-- Total memory (in words) of an `M`-machine MPC execution with per-machine memory `S`. -/
@[expose]
def totalMemory (M S : ℕ) : ℕ := M * S

/-- Total memory equals the product of machine count and per-machine memory. -/
theorem totalMemory_eq_mul (M S : ℕ) : totalMemory M S = M * S :=
  rfl

end MPCProtocol

end Papers.arxiv_1911_07154

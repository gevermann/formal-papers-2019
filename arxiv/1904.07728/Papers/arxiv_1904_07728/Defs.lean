module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Anh Pham, "On restricted colorings of
   $(d,s)$-edge colorable graphs", arXiv:1904.07728v2 (2019-05-25),
   https://arxiv.org/abs/1904.07728. Original paper copyright (c) 2019 Lan Anh Pham, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Set.Card

/-!
# Core Graph and Coloring Definitions for $(d,s)$-Edge Colorable Graphs

Core graph-theoretic definitions and foundational APIs for Lan Anh Pham, *"On restricted colorings
of $(d,s)$-edge colorable graphs"*, `arXiv:1904.07728v2` (2019-05-25; Sections 1 and 2), formalized
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1904_07728.IsTwoColoredFourCycle`: undirected $4$-cycle in $G$ (represented by its
  $4$-element edge set $C \subseteq E(G)$) properly colored by two distinct colors under $\varphi$.
* `Papers.arxiv_1904_07728.twoColoredFourCyclesContaining`: the set of $2$-colored $4$-cycles
  under $\varphi$ containing a given edge $e \in E(G)$.
* `Papers.arxiv_1904_07728.IsStandardColoring` and `Papers.arxiv_1904_07728.IsDSEdgeColorable`:
  standard proper $d$-edge coloring of a $d$-regular graph in which every edge lies in at least
  $s - 1$ $2$-colored $4$-cycles.
* `Papers.arxiv_1904_07728.standardMatching` and `Papers.arxiv_1904_07728.IsStandardMatching`:
  monochromatic color classes and maximum-size monochromatic edge sets of a standard coloring.
* `Papers.arxiv_1904_07728.edgeEdist`, `Papers.arxiv_1904_07728.IsEdgeMatching`,
  `Papers.arxiv_1904_07728.IsDistanceMatching`, and `Papers.arxiv_1904_07728.edgeNeighborhood`:
  $\mathbb{N}_\infty$-valued shortest-path distance between edges, distance-$t$ matchings, and
  edge-induced $t$-neighborhood subgraphs.
* `Papers.arxiv_1904_07728.completeGraphFin4Coloring`,
  `Papers.arxiv_1904_07728.completeGraphFin4_isStandardColoring`,
  `Papers.arxiv_1904_07728.completeGraphFin4_nonadjacent_edge_in_two_twoColoredFourCycles`, and
  `Papers.arxiv_1904_07728.not_forall_nonadjacent_unique_twoColoredFourCycle`: $K_4$ counterexample
  to the Section 2 claim that every edge $e' \ne e$ belongs to at most one $2$-colored $4$-cycle
  containing $e$.

## Source correspondence

* Section 1 (`main.tex`, lines 66–135): $2$-colored $4$-cycles, $(d,s)$-edge colorable graphs,
  standard colorings, standard matchings, edge distance, distance-$t$ matchings, and
  $t$-neighborhoods.
* Section 2 (`main.tex`, lines 240–257): uniqueness of a $2$-colored $4$-cycle containing two
  adjacent edges and upper bound $|K| - 1$ on $2$-colored $4$-cycles through an edge.

## Formalization notes

* Section 2 (`main.tex`, lines 249–252 of `arXiv:1904.07728v2`): the claim that for a proper edge
  coloring $h'$ and an edge $e$, any edge $e' \ne e$ belongs to at most one $2$-colored $4$-cycle
  containing $e$ fails for non-adjacent edges on non-bipartite graphs, as witnessed on the
  $(3, 3)$-edge colorable graph $K_4$ by
  `completeGraphFin4_nonadjacent_edge_in_two_twoColoredFourCycles` and
  `not_forall_nonadjacent_unique_twoColoredFourCycle`.
-/

public section

namespace Papers.arxiv_1904_07728

open SimpleGraph

/-! ### 2-colored 4-cycles and `(d, s)`-edge colorability -/

section TwoColoredFourCycles

variable {V K K' : Type*}

/-- An undirected $4$-cycle in $G$ (represented by its edge set $C \subseteq E(G)$) is a
*2-colored 4-cycle* under $\varphi$ if $C = \{uv, vz, zt, tu\}$ for four pairwise distinct
vertices $u, v, z, t$ with $\varphi(uv) = \varphi(zt) \neq \varphi(vz) = \varphi(tu)$. -/
def IsTwoColoredFourCycle (G : SimpleGraph V) (φ : G.EdgeLabeling K) (C : Set (Sym2 V)) : Prop :=
  ∃ u v z t : V,
    u ≠ v ∧ u ≠ z ∧ u ≠ t ∧ v ≠ z ∧ v ≠ t ∧ z ≠ t ∧
    ∃ (huv : G.Adj u v) (hvz : G.Adj v z) (hzt : G.Adj z t) (htu : G.Adj t u),
      C = {s(u, v), s(v, z), s(z, t), s(t, u)} ∧
      φ.get u v huv = φ.get z t hzt ∧
      φ.get v z hvz = φ.get t u htu ∧
      φ.get u v huv ≠ φ.get v z hvz

lemma isTwoColoredFourCycle_def (G : SimpleGraph V) (φ : G.EdgeLabeling K) (C : Set (Sym2 V)) :
    IsTwoColoredFourCycle G φ C =
      ∃ u v z t : V,
        u ≠ v ∧ u ≠ z ∧ u ≠ t ∧ v ≠ z ∧ v ≠ t ∧ z ≠ t ∧
        ∃ (huv : G.Adj u v) (hvz : G.Adj v z) (hzt : G.Adj z t) (htu : G.Adj t u),
          C = {s(u, v), s(v, z), s(z, t), s(t, u)} ∧
          φ.get u v huv = φ.get z t hzt ∧
          φ.get v z hvz = φ.get t u htu ∧
          φ.get u v huv ≠ φ.get v z hvz := by
  rfl

@[simp, grind =]
theorem isTwoColoredFourCycle_iff {G : SimpleGraph V} {φ : G.EdgeLabeling K} {C : Set (Sym2 V)} :
    IsTwoColoredFourCycle G φ C ↔
      ∃ u v z t : V,
        u ≠ v ∧ u ≠ z ∧ u ≠ t ∧ v ≠ z ∧ v ≠ t ∧ z ≠ t ∧
        ∃ (huv : G.Adj u v) (hvz : G.Adj v z) (hzt : G.Adj z t) (htu : G.Adj t u),
          C = {s(u, v), s(v, z), s(z, t), s(t, u)} ∧
          φ.get u v huv = φ.get z t hzt ∧
          φ.get v z hvz = φ.get t u htu ∧
          φ.get u v huv ≠ φ.get v z hvz :=
  Iff.rfl

/-- Every edge of a $2$-colored $4$-cycle belongs to $E(G)$. -/
theorem IsTwoColoredFourCycle.subset_edgeSet {G : SimpleGraph V} {φ : G.EdgeLabeling K}
    {C : Set (Sym2 V)} (hC : IsTwoColoredFourCycle G φ C) : C ⊆ G.edgeSet := by
  rcases hC with ⟨u, v, z, t, -, -, -, -, -, -, huv, hvz, hzt, htu, rfl, -, -, -⟩
  intro e he
  rcases he with rfl | rfl | rfl | rfl <;> simpa using ‹_›

/-- Every $2$-colored $4$-cycle is finite. -/
theorem IsTwoColoredFourCycle.finite {G : SimpleGraph V} {φ : G.EdgeLabeling K}
    {C : Set (Sym2 V)} (hC : IsTwoColoredFourCycle G φ C) : C.Finite := by
  rcases hC with ⟨u, v, z, t, -, -, -, -, -, -, -, -, -, -, rfl, -, -, -⟩
  simp

/-- Every $2$-colored $4$-cycle consists of exactly $4$ edges. -/
theorem IsTwoColoredFourCycle.ncard_eq_four {G : SimpleGraph V} {φ : G.EdgeLabeling K}
    {C : Set (Sym2 V)} (hC : IsTwoColoredFourCycle G φ C) : C.ncard = 4 := by
  rcases hC with ⟨u, v, z, t, huv_ne, huz_ne, hut_ne, hvz_ne, hvt_ne, hzt_ne,
    -, -, -, -, rfl, -, -, -⟩
  have h12 : s(u, v) ≠ s(v, z) := by rw [ne_eq, Sym2.eq_iff]; tauto
  have h13 : s(u, v) ≠ s(z, t) := by rw [ne_eq, Sym2.eq_iff]; tauto
  have h14 : s(u, v) ≠ s(t, u) := by rw [ne_eq, Sym2.eq_iff]; tauto
  have h23 : s(v, z) ≠ s(z, t) := by rw [ne_eq, Sym2.eq_iff]; tauto
  have h24 : s(v, z) ≠ s(t, u) := by rw [ne_eq, Sym2.eq_iff]; tauto
  have h34 : s(z, t) ≠ s(t, u) := by rw [ne_eq, Sym2.eq_iff]; tauto
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
    Set.ncard_insert_of_notMem (by simp [h23, h24]),
    Set.ncard_insert_of_notMem (by simp [h34]),
    Set.ncard_singleton]

/-- Composing an edge coloring on the right with an injective map preserves $2$-colored
$4$-cycles. -/
theorem IsTwoColoredFourCycle.compRight_of_injective {G : SimpleGraph V} {φ : G.EdgeLabeling K}
    {f : K → K'} (hf : Function.Injective f) {C : Set (Sym2 V)}
    (hC : IsTwoColoredFourCycle G φ C) : IsTwoColoredFourCycle G (φ.compRight f) C := by
  rcases hC with ⟨u, v, z, t, h1, h2, h3, h4, h5, h6, huv, hvz, hzt, htu, rfl, hc1, hc2, hne⟩
  refine ⟨u, v, z, t, h1, h2, h3, h4, h5, h6, huv, hvz, hzt, htu, rfl, ?_, ?_, ?_⟩
  · simp [hc1]
  · simp [hc2]
  · simpa [hf.eq_iff] using hne

theorem isTwoColoredFourCycle_compRight_iff {G : SimpleGraph V} {φ : G.EdgeLabeling K}
    {f : K → K'} (hf : Function.Bijective f) {C : Set (Sym2 V)} :
    IsTwoColoredFourCycle G (φ.compRight f) C ↔ IsTwoColoredFourCycle G φ C := by
  refine ⟨fun hC ↦ ?_, fun hC ↦ hC.compRight_of_injective hf.injective⟩
  let e := Equiv.ofBijective f hf
  have hφ : φ = (φ.compRight f).compRight e.symm := by
    ext x y hxy
    simp [e]
  rw [hφ]
  exact hC.compRight_of_injective e.symm.injective

private lemma rooted_witness_symm {G : SimpleGraph V} {φ : G.EdgeLabeling K}
    {u v z t : V} (huv_ne : u ≠ v) (huz : u ≠ z) (hut : u ≠ t)
    (hvz_ne : v ≠ z) (hvt : v ≠ t) (hzt_ne : z ≠ t)
    (huv : G.Adj u v) (hvz : G.Adj v z) (hzt : G.Adj z t) (htu : G.Adj t u)
    (hc1 : φ.get u v huv = φ.get z t hzt)
    (hc2 : φ.get v z hvz = φ.get t u htu)
    (hne : φ.get u v huv ≠ φ.get v z hvz) :
    ∃ z' t' : V,
      v ≠ u ∧ v ≠ z' ∧ v ≠ t' ∧ u ≠ z' ∧ u ≠ t' ∧ z' ≠ t' ∧
      ∃ (hvz' : G.Adj u z') (hzt' : G.Adj z' t') (htu' : G.Adj t' v),
        ({s(u, v), s(v, z), s(z, t), s(t, u)} : Set (Sym2 V)) =
          {s(v, u), s(u, z'), s(z', t'), s(t', v)} ∧
        φ.get v u huv.symm = φ.get z' t' hzt' ∧
        φ.get u z' hvz' = φ.get t' v htu' ∧
        φ.get v u huv.symm ≠ φ.get u z' hvz' := by
  refine ⟨t, z, huv_ne.symm, hvt, hvz_ne, hut, huz, hzt_ne.symm,
    htu.symm, hzt.symm, hvz.symm, ?_, ?_, ?_, ?_⟩
  · ext x; simp [Sym2.eq_swap]; tauto
  · rw [φ.get_comm u v huv.symm, φ.get_comm z t hzt.symm]; exact hc1
  · rw [φ.get_comm t u htu.symm, φ.get_comm v z hvz.symm]; exact hc2.symm
  · rw [φ.get_comm u v huv.symm, φ.get_comm t u htu.symm, ← hc2]; exact hne

/-- Canonical rooted presentation of a $2$-colored $4$-cycle containing a given edge $s(u, v)$. -/
theorem IsTwoColoredFourCycle.exists_rooted_of_mem {G : SimpleGraph V} {φ : G.EdgeLabeling K}
    {C : Set (Sym2 V)} (hC : IsTwoColoredFourCycle G φ C) {u v : V} (huv : G.Adj u v)
    (hmem : s(u, v) ∈ C) :
    ∃ z t : V,
      u ≠ v ∧ u ≠ z ∧ u ≠ t ∧ v ≠ z ∧ v ≠ t ∧ z ≠ t ∧
      ∃ (hvz : G.Adj v z) (hzt : G.Adj z t) (htu : G.Adj t u),
        C = {s(u, v), s(v, z), s(z, t), s(t, u)} ∧
        φ.get u v huv = φ.get z t hzt ∧
        φ.get v z hvz = φ.get t u htu ∧
        φ.get u v huv ≠ φ.get v z hvz := by
  rcases hC with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd,
    hab_adj, hbc_adj, hcd_adj, hda_adj, rfl, hc1, hc2, hne⟩
  have hrot1 : ({s(a, b), s(b, c), s(c, d), s(d, a)} : Set (Sym2 V)) =
      {s(b, c), s(c, d), s(d, a), s(a, b)} := by ext x; simp; tauto
  have hrot2 : ({s(a, b), s(b, c), s(c, d), s(d, a)} : Set (Sym2 V)) =
      {s(c, d), s(d, a), s(a, b), s(b, c)} := by ext x; simp; tauto
  have hrot3 : ({s(a, b), s(b, c), s(c, d), s(d, a)} : Set (Sym2 V)) =
      {s(d, a), s(a, b), s(b, c), s(c, d)} := by ext x; simp; tauto
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
  rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨c, d, hab, hac, had, hbc, hbd, hcd, hbc_adj, hcd_adj, hda_adj, rfl, hc1, hc2, hne⟩
  · exact rooted_witness_symm hab hac had hbc hbd hcd hab_adj hbc_adj hcd_adj hda_adj hc1 hc2 hne
  · exact ⟨d, a, hbc, hbd, hab.symm, hcd, hac.symm, had.symm, hcd_adj, hda_adj, hab_adj,
      hrot1, hc2, hc1.symm, by rw [← hc1]; exact hne.symm⟩
  · rcases rooted_witness_symm hbc hbd hab.symm hcd hac.symm had.symm
      hbc_adj hcd_adj hda_adj hab_adj hc2 hc1.symm (by rw [← hc1]; exact hne.symm) with
      ⟨z', t', g1, g2, g3, g4, g5, g6, gj1, gj2, gj3, geq, gc1, gc2, gne⟩
    exact ⟨z', t', g1, g2, g3, g4, g5, g6, gj1, gj2, gj3, hrot1.trans geq, gc1, gc2, gne⟩
  · exact ⟨a, b, hcd, hac.symm, hbc.symm, had.symm, hbd.symm, hab, hda_adj, hab_adj, hbc_adj,
      hrot2, hc1.symm, hc2.symm, by rw [← hc1, ← hc2]; exact hne⟩
  · rcases rooted_witness_symm hcd hac.symm hbc.symm had.symm hbd.symm hab
      hcd_adj hda_adj hab_adj hbc_adj hc1.symm hc2.symm (by rw [← hc1, ← hc2]; exact hne) with
      ⟨z', t', g1, g2, g3, g4, g5, g6, gj1, gj2, gj3, geq, gc1, gc2, gne⟩
    exact ⟨z', t', g1, g2, g3, g4, g5, g6, gj1, gj2, gj3, hrot2.trans geq, gc1, gc2, gne⟩
  · exact ⟨b, c, had.symm, hbd.symm, hcd.symm, hab, hac, hbc, hab_adj, hbc_adj, hcd_adj,
      hrot3, hc2.symm, hc1, by rw [← hc2]; exact hne.symm⟩
  · rcases rooted_witness_symm had.symm hbd.symm hcd.symm hab hac hbc
      hda_adj hab_adj hbc_adj hcd_adj hc2.symm hc1 (by rw [← hc2]; exact hne.symm) with
      ⟨z', t', g1, g2, g3, g4, g5, g6, gj1, gj2, gj3, geq, gc1, gc2, gne⟩
    exact ⟨z', t', g1, g2, g3, g4, g5, g6, gj1, gj2, gj3, hrot3.trans geq, gc1, gc2, gne⟩

/-- The set of $2$-colored $4$-cycles in $G$ under $\varphi$ containing a given edge $e$. -/
def twoColoredFourCyclesContaining (G : SimpleGraph V) (φ : G.EdgeLabeling K)
    (e : G.edgeSet) : Set (Set (Sym2 V)) :=
  {C | IsTwoColoredFourCycle G φ C ∧ (e : Sym2 V) ∈ C}

lemma twoColoredFourCyclesContaining_def (G : SimpleGraph V) (φ : G.EdgeLabeling K)
    (e : G.edgeSet) :
    twoColoredFourCyclesContaining G φ e =
      {C | IsTwoColoredFourCycle G φ C ∧ (e : Sym2 V) ∈ C} := by
  rfl

@[simp, grind =]
theorem mem_twoColoredFourCyclesContaining_iff {G : SimpleGraph V} {φ : G.EdgeLabeling K}
    {e : G.edgeSet} {C : Set (Sym2 V)} :
    C ∈ twoColoredFourCyclesContaining G φ e ↔
      IsTwoColoredFourCycle G φ C ∧ (e : Sym2 V) ∈ C :=
  Iff.rfl

theorem twoColoredFourCyclesContaining_compRight {G : SimpleGraph V} {φ : G.EdgeLabeling K}
    {f : K → K'} (hf : Function.Bijective f) (e : G.edgeSet) :
    twoColoredFourCyclesContaining G (φ.compRight f) e =
      twoColoredFourCyclesContaining G φ e := by
  ext C
  simp only [mem_twoColoredFourCyclesContaining_iff, isTwoColoredFourCycle_compRight_iff hf]

/-- Under a proper edge coloring, a $2$-colored $4$-cycle containing $s(u, v)$ is uniquely
determined by the second color assigned to the edges incident to $u$ and $v$. -/
theorem eq_of_isTwoColoredFourCycle_of_second_color_eq {G : SimpleGraph V} {φ : G.EdgeLabeling K}
    (hprop : G.IsProperEdgeColoring φ) {u v z₁ t₁ z₂ t₂ : V}
    {hvz₁ : G.Adj v z₁} {htu₁ : G.Adj t₁ u}
    {hvz₂ : G.Adj v z₂} {htu₂ : G.Adj t₂ u}
    (hc1 : φ.get v z₁ hvz₁ = φ.get t₁ u htu₁)
    (hc2 : φ.get v z₂ hvz₂ = φ.get t₂ u htu₂)
    (heq : φ.get v z₁ hvz₁ = φ.get v z₂ hvz₂) :
    ({s(u, v), s(v, z₁), s(z₁, t₁), s(t₁, u)} : Set (Sym2 V)) =
      {s(u, v), s(v, z₂), s(z₂, t₂), s(t₂, u)} := by
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj] at hprop
  have hz : z₁ = z₂ := hprop v z₁ z₂ hvz₁ hvz₂ (by simpa [EdgeLabeling.get_eq] using heq)
  have ht : t₁ = t₂ := by
    apply hprop u t₁ t₂ htu₁.symm htu₂.symm
    have h1 : φ.get u t₁ htu₁.symm = φ.get t₁ u htu₁ := EdgeLabeling.get_comm t₁ u htu₁.symm
    have h2 : φ.get u t₂ htu₂.symm = φ.get t₂ u htu₂ := EdgeLabeling.get_comm t₂ u htu₂.symm
    simpa [EdgeLabeling.get_eq] using h1.trans (hc1.symm.trans (heq.trans (hc2.trans h2.symm)))
  subst hz ht
  rfl

/-- Under a proper edge coloring, any edge $e' \neq e$ sharing an endpoint with $e$ belongs to at
most one $2$-colored $4$-cycle containing $e$. -/
theorem eq_of_mem_twoColoredFourCyclesContaining_of_incident {G : SimpleGraph V}
    {φ : G.EdgeLabeling K} (hprop : G.IsProperEdgeColoring φ) {e : G.edgeSet} {e' : Sym2 V}
    (hne : e' ≠ (e : Sym2 V)) {w : V} (hw : w ∈ (e : Sym2 V)) (hw' : w ∈ e')
    {C₁ C₂ : Set (Sym2 V)}
    (hC₁ : C₁ ∈ twoColoredFourCyclesContaining G φ e)
    (hC₂ : C₂ ∈ twoColoredFourCyclesContaining G φ e)
    (he'₁ : e' ∈ C₁) (he'₂ : e' ∈ C₂) : C₁ = C₂ := by
  obtain ⟨e_val, he_mem⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa using he_mem
    rcases hC₁.1.exists_rooted_of_mem huv hC₁.2 with
      ⟨z₁, t₁, huv_ne, huz₁, hut₁, hvz₁_ne, hvt₁, -, hvz₁, -, htu₁, rfl, -, hc₁_opp, -⟩
    rcases hC₂.1.exists_rooted_of_mem huv hC₂.2 with
      ⟨z₂, t₂, -, huz₂, hut₂, hvz₂_ne, hvt₂, -, hvz₂, -, htu₂, rfl, -, hc₂_opp, -⟩
    apply eq_of_isTwoColoredFourCycle_of_second_color_eq hprop hc₁_opp hc₂_opp
    change w ∈ s(u, v) at hw
    simp only [Sym2.mem_iff] at hw
    rcases hw with rfl | rfl
    · have he'₁_eq : e' = s(t₁, w) := by
        rcases he'₁ with rfl | rfl | rfl | rfl
        · exact False.elim (hne rfl)
        · simp only [Sym2.mem_iff] at hw'; exact False.elim (hw'.elim huv_ne huz₁)
        · simp only [Sym2.mem_iff] at hw'; exact False.elim (hw'.elim huz₁ hut₁)
        · rfl
      have he'₂_eq : e' = s(t₂, w) := by
        rcases he'₂ with rfl | rfl | rfl | rfl
        · exact False.elim (hne rfl)
        · simp only [Sym2.mem_iff] at hw'; exact False.elim (hw'.elim huv_ne huz₂)
        · simp only [Sym2.mem_iff] at hw'; exact False.elim (hw'.elim huz₂ hut₂)
        · rfl
      have ht : t₁ = t₂ := by
        have hpair : s(t₁, w) = s(t₂, w) := he'₁_eq.symm.trans he'₂_eq
        simp only [Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · rfl
        · exact False.elim (hut₁ rfl)
      subst ht
      exact hc₁_opp.trans hc₂_opp.symm
    · have he'₁_eq : e' = s(w, z₁) := by
        rcases he'₁ with rfl | rfl | rfl | rfl
        · exact False.elim (hne rfl)
        · rfl
        · simp only [Sym2.mem_iff] at hw'; exact False.elim (hw'.elim hvz₁_ne hvt₁)
        · simp only [Sym2.mem_iff] at hw'; exact False.elim (hw'.elim hvt₁ huv_ne.symm)
      have he'₂_eq : e' = s(w, z₂) := by
        rcases he'₂ with rfl | rfl | rfl | rfl
        · exact False.elim (hne rfl)
        · rfl
        · simp only [Sym2.mem_iff] at hw'; exact False.elim (hw'.elim hvz₂_ne hvt₂)
        · simp only [Sym2.mem_iff] at hw'; exact False.elim (hw'.elim hvt₂ huv_ne.symm)
      have hz : z₁ = z₂ := by
        have hpair : s(w, z₁) = s(w, z₂) := he'₁_eq.symm.trans he'₂_eq
        simp only [Sym2.eq_iff] at hpair
        rcases hpair with ⟨-, rfl⟩ | ⟨rfl, -⟩
        · rfl
        · exact False.elim (hvz₂_ne rfl)
      subst hz
      rfl

/-- The set of colors appearing on the edges of a subset $C \subseteq E(G)$ under $\varphi$. -/
def cycleColors {G : SimpleGraph V} (φ : G.EdgeLabeling K) (C : Set (Sym2 V)) : Set K :=
  {k : K | ∃ e : G.edgeSet, (e : Sym2 V) ∈ C ∧ φ e = k}

lemma cycleColors_def {G : SimpleGraph V} (φ : G.EdgeLabeling K) (C : Set (Sym2 V)) :
    cycleColors φ C = {k : K | ∃ e : G.edgeSet, (e : Sym2 V) ∈ C ∧ φ e = k} := by
  rfl

@[simp, grind =]
theorem mem_cycleColors_iff {G : SimpleGraph V} {φ : G.EdgeLabeling K} {C : Set (Sym2 V)}
    {k : K} :
    k ∈ cycleColors φ C ↔ ∃ e : G.edgeSet, (e : Sym2 V) ∈ C ∧ φ e = k :=
  Iff.rfl

theorem IsTwoColoredFourCycle.cycleColors_eq_pair {G : SimpleGraph V} {φ : G.EdgeLabeling K}
    {u v z t : V} {huv : G.Adj u v} {hvz : G.Adj v z} {hzt : G.Adj z t} {htu : G.Adj t u}
    (hc1 : φ.get u v huv = φ.get z t hzt) (hc2 : φ.get v z hvz = φ.get t u htu) :
    cycleColors φ {s(u, v), s(v, z), s(z, t), s(t, u)} =
      {φ.get u v huv, φ.get v z hvz} := by
  ext k
  simp only [mem_cycleColors_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨e, he⟩, hmem, rfl⟩
    rcases hmem with rfl | rfl | rfl | rfl
    · left; simp [EdgeLabeling.get_eq]
    · right; simp [EdgeLabeling.get_eq]
    · left; rw [hc1]; simp [EdgeLabeling.get_eq]
    · right; rw [hc2]; simp [EdgeLabeling.get_eq]
  · rintro (rfl | rfl)
    · exact ⟨⟨s(u, v), huv⟩, Or.inl rfl, (EdgeLabeling.get_eq φ u v huv).symm⟩
    · exact ⟨⟨s(v, z), hvz⟩, Or.inr (Or.inl rfl), (EdgeLabeling.get_eq φ v z hvz).symm⟩

private lemma exists_second_color {G : SimpleGraph V} {φ : G.EdgeLabeling K}
    {u v : V} (huv : G.Adj u v) {C : Set (Sym2 V)}
    (hC : C ∈ twoColoredFourCyclesContaining G φ ⟨s(u, v), huv⟩) :
    ∃ k : K, k ∈ cycleColors φ C ∧ k ≠ φ ⟨s(u, v), huv⟩ := by
  rcases hC.1.exists_rooted_of_mem huv hC.2 with
    ⟨z, t, -, -, -, -, -, -, hvz, hzt, htu, hC_eq, hc1, hc2, hne⟩
  refine ⟨φ.get v z hvz, ?_, ?_⟩
  · rw [hC_eq, IsTwoColoredFourCycle.cycleColors_eq_pair hc1 hc2]; simp
  · intro hc
    exact hne (by simpa [EdgeLabeling.get_eq] using hc.symm)

/-- Under a proper $K$-edge coloring with finite palette $K$, every edge $e$ belongs to at most
$|K| - 1$ $2$-colored $4$-cycles. -/
theorem ncard_twoColoredFourCyclesContaining_le [Fintype K] {G : SimpleGraph V}
    {φ : G.EdgeLabeling K} (hprop : G.IsProperEdgeColoring φ) (e : G.edgeSet) :
    (twoColoredFourCyclesContaining G φ e).ncard ≤ Fintype.card K - 1 := by
  classical
  obtain ⟨e_val, he_mem⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa using he_mem
    let e₀ : G.edgeSet := ⟨s(u, v), huv⟩
    let secondCol : twoColoredFourCyclesContaining G φ e₀ → {k : K // k ≠ φ e₀} :=
      fun ⟨C, hC⟩ ↦
        let hex := exists_second_color huv hC
        ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
    have hinj : Function.Injective secondCol := by
      rintro ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ heq
      have hval : (secondCol ⟨C₁, hC₁⟩ : K) = (secondCol ⟨C₂, hC₂⟩ : K) :=
        congrArg Subtype.val heq
      have hspec₁ := Classical.choose_spec (exists_second_color huv hC₁)
      have hspec₂ := Classical.choose_spec (exists_second_color huv hC₂)
      rcases hC₁.1.exists_rooted_of_mem huv hC₁.2 with
        ⟨z₁, t₁, -, -, -, -, -, -, hvz₁, hzt₁, htu₁, hC₁_eq, hc1₁, hc2₁, -⟩
      rcases hC₂.1.exists_rooted_of_mem huv hC₂.2 with
        ⟨z₂, t₂, -, -, -, -, -, -, hvz₂, hzt₂, htu₂, hC₂_eq, hc1₂, hc2₂, -⟩
      have hk₁ : (secondCol ⟨C₁, hC₁⟩ : K) = φ.get v z₁ hvz₁ := by
        have hm : (secondCol ⟨C₁, hC₁⟩ : K) ∈
            cycleColors φ {s(u, v), s(v, z₁), s(z₁, t₁), s(t₁, u)} := by
          rw [← hC₁_eq]
          exact hspec₁.1
        rw [IsTwoColoredFourCycle.cycleColors_eq_pair hc1₁ hc2₁] at hm
        rcases hm with hm | hm
        · exact False.elim (hspec₁.2 (by simpa [secondCol, e₀, EdgeLabeling.get_eq] using hm))
        · exact hm
      have hk₂ : (secondCol ⟨C₂, hC₂⟩ : K) = φ.get v z₂ hvz₂ := by
        have hm : (secondCol ⟨C₂, hC₂⟩ : K) ∈
            cycleColors φ {s(u, v), s(v, z₂), s(z₂, t₂), s(t₂, u)} := by
          rw [← hC₂_eq]
          exact hspec₂.1
        rw [IsTwoColoredFourCycle.cycleColors_eq_pair hc1₂ hc2₂] at hm
        rcases hm with hm | hm
        · exact False.elim (hspec₂.2 (by simpa [secondCol, e₀, EdgeLabeling.get_eq] using hm))
        · exact hm
      have hEqSet := eq_of_isTwoColoredFourCycle_of_second_color_eq hprop hc2₁ hc2₂
        (hk₁.symm.trans (hval.trans hk₂))
      exact Subtype.ext (hC₁_eq.trans (hEqSet.trans hC₂_eq.symm))
    have hcard_le : Nat.card (twoColoredFourCyclesContaining G φ e₀) ≤
        Nat.card {k : K // k ≠ φ e₀} := Nat.card_le_card_of_injective secondCol hinj
    have hsub_card : Nat.card {k : K // k ≠ φ e₀} = Fintype.card K - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    exact (Set.ncard_def (twoColoredFourCyclesContaining G φ e₀)).trans_le
      (hcard_le.trans_eq hsub_card)

theorem finite_twoColoredFourCyclesContaining [Finite K] {G : SimpleGraph V}
    {φ : G.EdgeLabeling K} (hprop : G.IsProperEdgeColoring φ) (e : G.edgeSet) :
    (twoColoredFourCyclesContaining G φ e).Finite := by
  cases nonempty_fintype K
  obtain ⟨e_val, he_mem⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa using he_mem
    let e₀ : G.edgeSet := ⟨s(u, v), huv⟩
    let secondCol : twoColoredFourCyclesContaining G φ e₀ → K :=
      fun ⟨C, hC⟩ ↦ Classical.choose (exists_second_color huv hC)
    have hinj : Function.Injective secondCol := by
      rintro ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ hval
      have hspec₁ := Classical.choose_spec (exists_second_color huv hC₁)
      have hspec₂ := Classical.choose_spec (exists_second_color huv hC₂)
      rcases hC₁.1.exists_rooted_of_mem huv hC₁.2 with
        ⟨z₁, t₁, -, -, -, -, -, -, hvz₁, hzt₁, htu₁, hC₁_eq, hc1₁, hc2₁, -⟩
      rcases hC₂.1.exists_rooted_of_mem huv hC₂.2 with
        ⟨z₂, t₂, -, -, -, -, -, -, hvz₂, hzt₂, htu₂, hC₂_eq, hc1₂, hc2₂, -⟩
      have hk₁ : secondCol ⟨C₁, hC₁⟩ = φ.get v z₁ hvz₁ := by
        have hm : secondCol ⟨C₁, hC₁⟩ ∈
            cycleColors φ {s(u, v), s(v, z₁), s(z₁, t₁), s(t₁, u)} := by
          rw [← hC₁_eq]
          exact hspec₁.1
        rw [IsTwoColoredFourCycle.cycleColors_eq_pair hc1₁ hc2₁] at hm
        rcases hm with hm | hm
        · exact False.elim (hspec₁.2 (by simpa [secondCol, e₀, EdgeLabeling.get_eq] using hm))
        · exact hm
      have hk₂ : secondCol ⟨C₂, hC₂⟩ = φ.get v z₂ hvz₂ := by
        have hm : secondCol ⟨C₂, hC₂⟩ ∈
            cycleColors φ {s(u, v), s(v, z₂), s(z₂, t₂), s(t₂, u)} := by
          rw [← hC₂_eq]
          exact hspec₂.1
        rw [IsTwoColoredFourCycle.cycleColors_eq_pair hc1₂ hc2₂] at hm
        rcases hm with hm | hm
        · exact False.elim (hspec₂.2 (by simpa [secondCol, e₀, EdgeLabeling.get_eq] using hm))
        · exact hm
      have hEqSet := eq_of_isTwoColoredFourCycle_of_second_color_eq hprop hc2₁ hc2₂
        (hk₁.symm.trans (hval.trans hk₂))
      exact Subtype.ext (hC₁_eq.trans (hEqSet.trans hC₂_eq.symm))
    exact Finite.of_injective secondCol hinj

/-- A proper $d$-edge coloring $h$ of a locally finite $d$-regular graph $G$ is a *standard
coloring* for parameters $(d, s)$ if $s \le d$ and every edge of $G$ belongs to at least $s - 1$
$2$-colored $4$-cycles (written as `s ≤ ncard + 1` so $(s : \mathbb{Z}) - 1 \le \mathrm{ncard}$
holds without truncated $\mathbb{N}$-subtraction; `s ≤ d` is automatic whenever $E(G) \neq
\emptyset$ and rules out vacuous $s > 0$ claims on edgeless $0$-regular graphs). -/
def IsStandardColoring (G : SimpleGraph V) [G.LocallyFinite] (d s : ℕ)
    (h : G.EdgeLabeling (Fin d)) : Prop :=
  G.IsRegularOfDegree d ∧
    s ≤ d ∧
    G.IsProperEdgeColoring h ∧
    ∀ e : G.edgeSet, s ≤ (twoColoredFourCyclesContaining G h e).ncard + 1

lemma isStandardColoring_def (G : SimpleGraph V) [G.LocallyFinite] (d s : ℕ)
    (h : G.EdgeLabeling (Fin d)) :
    IsStandardColoring G d s h =
      (G.IsRegularOfDegree d ∧
        s ≤ d ∧
        G.IsProperEdgeColoring h ∧
        ∀ e : G.edgeSet, s ≤ (twoColoredFourCyclesContaining G h e).ncard + 1) := by
  rfl

@[simp, grind =]
theorem isStandardColoring_iff {G : SimpleGraph V} [G.LocallyFinite] {d s : ℕ}
    {h : G.EdgeLabeling (Fin d)} :
    IsStandardColoring G d s h ↔
      G.IsRegularOfDegree d ∧
        s ≤ d ∧
        G.IsProperEdgeColoring h ∧
        ∀ e : G.edgeSet, s ≤ (twoColoredFourCyclesContaining G h e).ncard + 1 :=
  Iff.rfl

/-- A locally finite graph $G$ is *$(d, s)$-edge colorable* if it is $d$-regular and admits a
standard proper $d$-edge coloring in which every edge belongs to at least $s - 1$ $2$-colored
$4$-cycles. -/
def IsDSEdgeColorable (G : SimpleGraph V) [G.LocallyFinite] (d s : ℕ) : Prop :=
  ∃ h : G.EdgeLabeling (Fin d), IsStandardColoring G d s h

lemma isDSEdgeColorable_def (G : SimpleGraph V) [G.LocallyFinite] (d s : ℕ) :
    IsDSEdgeColorable G d s = ∃ h : G.EdgeLabeling (Fin d), IsStandardColoring G d s h := by
  rfl

@[simp, grind =]
theorem isDSEdgeColorable_iff {G : SimpleGraph V} [G.LocallyFinite] {d s : ℕ} :
    IsDSEdgeColorable G d s ↔ ∃ h : G.EdgeLabeling (Fin d), IsStandardColoring G d s h :=
  Iff.rfl

theorem IsStandardColoring.isDSEdgeColorable {G : SimpleGraph V} [G.LocallyFinite] {d s : ℕ}
    {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h) :
    IsDSEdgeColorable G d s :=
  ⟨h, hG⟩

/-- In any $(d, s)$-edge colorable graph, $s \le d$. -/
theorem IsStandardColoring.le_degree {G : SimpleGraph V} [G.LocallyFinite] {d s : ℕ}
    {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h) : s ≤ d :=
  hG.2.1

/-- On any graph with at least one edge, $s \le d$ follows automatically from properness of $h$ and
the $(s - 1)$-cycle condition. -/
theorem isStandardColoring_iff_of_edgeSet_nonempty {G : SimpleGraph V} [G.LocallyFinite] {d s : ℕ}
    {h : G.EdgeLabeling (Fin d)} (hne : G.edgeSet.Nonempty) :
    IsStandardColoring G d s h ↔
      G.IsRegularOfDegree d ∧
        G.IsProperEdgeColoring h ∧
        ∀ e : G.edgeSet, s ≤ (twoColoredFourCyclesContaining G h e).ncard + 1 := by
  refine ⟨fun hG ↦ ⟨hG.1, hG.2.2.1, hG.2.2.2⟩, fun ⟨hreg, hprop, hcyc⟩ ↦ ⟨hreg, ?_, hprop, hcyc⟩⟩
  obtain ⟨e_val, he⟩ := hne
  let e : G.edgeSet := ⟨e_val, he⟩
  have hd : 0 < d := Fin.pos (h e)
  have hle := ncard_twoColoredFourCyclesContaining_le hprop e
  rw [Fintype.card_fin] at hle
  have hs := hcyc e
  omega

/-- Every nonempty $d$-regular graph with $d \ge 1$ has at least one edge. -/
theorem edgeSet_nonempty_of_isRegularOfDegree [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) : G.edgeSet.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hcard : (G.neighborFinset v).card = d := hreg v
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
  exact ⟨s(v, w), by simpa [mem_neighborFinset] using hw⟩

/-- In any finite nonempty $(d, s)$-edge colorable graph, $d < |V|$. -/
theorem IsStandardColoring.degree_lt_card [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [G.LocallyFinite] {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h) :
    d < Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hdeg : Fintype.card (G.neighborSet v) = d :=
    (G.card_neighborSet_eq_degree v).trans (hG.1 v)
  classical
  have hle : Fintype.card (G.neighborSet v) ≤ Fintype.card {w : V // w ≠ v} :=
    Fintype.card_le_of_injective (fun ⟨w, hw⟩ ↦ ⟨w, hw.ne'⟩)
      (fun ⟨w₁, _⟩ ⟨w₂, _⟩ heq ↦ by injection heq; subst_vars; rfl)
  have hcompl : Fintype.card {w : V // w ≠ v} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

private def fin4EdgeColor (a b : Fin 4) : Fin 3 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
  else 2

private lemma fin4EdgeColor_comm (a b : Fin 4) : fin4EdgeColor b a = fin4EdgeColor a b := by
  revert a b; decide

private lemma fin4EdgeColor_proper :
    ∀ x y z : Fin 4, x ≠ y → x ≠ z → fin4EdgeColor x y = fin4EdgeColor x z → y = z := by
  decide

private lemma fin4EdgeColor_cycle :
    ∀ x y z t : Fin 4, x ≠ y → x ≠ z → x ≠ t → y ≠ z → y ≠ t → z ≠ t →
      fin4EdgeColor x y = fin4EdgeColor z t ∧
      fin4EdgeColor y z = fin4EdgeColor t x ∧
      fin4EdgeColor x y ≠ fin4EdgeColor y z := by
  decide

/-- Canonical proper $3$-edge coloring of $K_4$ (`completeGraph (Fin 4)`): opposite edge pairs
$\{s(0,1), s(2,3)\}$, $\{s(0,2), s(1,3)\}$, and $\{s(0,3), s(1,2)\}$ receive colors $0, 1, 2$. -/
def completeGraphFin4Coloring : (completeGraph (Fin 4)).EdgeLabeling (Fin 3) :=
  EdgeLabeling.mk (fun a b _ ↦ fin4EdgeColor a b) (fun a b _ ↦ fin4EdgeColor_comm a b)

private lemma completeGraphFin4_two_cycles_of_distinct {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let C₁ : Set (Sym2 (Fin 4)) := {s(a, b), s(b, c), s(c, d), s(d, a)}
    let C₂ : Set (Sym2 (Fin 4)) := {s(a, b), s(b, d), s(d, c), s(c, a)}
    C₁ ≠ C₂ ∧
      C₁ ∈ twoColoredFourCyclesContaining (completeGraph (Fin 4))
        completeGraphFin4Coloring ⟨s(a, b), hab⟩ ∧
      C₂ ∈ twoColoredFourCyclesContaining (completeGraph (Fin 4))
        completeGraphFin4Coloring ⟨s(a, b), hab⟩ ∧
      s(c, d) ∈ C₁ ∧ s(c, d) ∈ C₂ := by
  obtain ⟨hc1a, hc2a, hnea⟩ := fin4EdgeColor_cycle a b c d hab hac had hbc hbd hcd
  obtain ⟨hc1b, hc2b, hneb⟩ := fin4EdgeColor_cycle a b d c hab had hac hbd hbc hcd.symm
  refine ⟨?_, ?_, ?_, by simp, by simp [Sym2.eq_swap]⟩
  · intro heq
    have hmem : s(b, c) ∈ ({s(a, b), s(b, d), s(d, c), s(c, a)} : Set (Sym2 (Fin 4))) :=
      heq ▸ by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    grind
  · exact ⟨⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hab, hbc, hcd, had.symm, rfl,
      hc1a, hc2a, hnea⟩, by simp⟩
  · exact ⟨⟨a, b, d, c, hab, had, hac, hbd, hbc, hcd.symm, hab, hbd, hcd.symm, hac.symm, rfl,
      hc1b, hc2b, hneb⟩, by simp⟩

/-- $K_4$ with `completeGraphFin4Coloring` is a standard $(3, 3)$-edge coloring. -/
theorem completeGraphFin4_isStandardColoring :
    IsStandardColoring (completeGraph (Fin 4)) 3 3 completeGraphFin4Coloring := by
  refine ⟨fun v ↦ by fin_cases v <;> decide, le_rfl, ?_, fun e ↦ ?_⟩
  · rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
    intro x y z hxy hxz heq
    rw [← EdgeLabeling.get_eq completeGraphFin4Coloring x y hxy,
      ← EdgeLabeling.get_eq completeGraphFin4Coloring x z hxz] at heq
    exact fin4EdgeColor_proper x y z hxy hxz heq
  · have htwo : ∀ {a b : Fin 4} (hab : a ≠ b),
        3 ≤ (twoColoredFourCyclesContaining (completeGraph (Fin 4))
          completeGraphFin4Coloring ⟨s(a, b), hab⟩).ncard + 1 := by
      intro a b hab
      have hpair : ∃ c d : Fin 4,
          a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
        fin_cases a <;> fin_cases b <;> first
          | exact False.elim (hab rfl)
          | exact ⟨2, 3, by decide⟩
          | exact ⟨1, 3, by decide⟩
          | exact ⟨1, 2, by decide⟩
          | exact ⟨0, 3, by decide⟩
          | exact ⟨0, 2, by decide⟩
          | exact ⟨0, 1, by decide⟩
      obtain ⟨c, d, hac, had, hbc, hbd, hcd⟩ := hpair
      obtain ⟨hne, hC₁, hC₂, -, -⟩ :=
        completeGraphFin4_two_cycles_of_distinct hab hac had hbc hbd hcd
      have hsub : ({({s(a, b), s(b, c), s(c, d), s(d, a)} : Set (Sym2 (Fin 4))),
          {s(a, b), s(b, d), s(d, c), s(c, a)}} : Set (Set (Sym2 (Fin 4)))) ⊆
          twoColoredFourCyclesContaining (completeGraph (Fin 4))
            completeGraphFin4Coloring ⟨s(a, b), hab⟩ := by
        intro C hC
        rcases hC with rfl | rfl <;> assumption
      have hnc : 2 ≤ (twoColoredFourCyclesContaining (completeGraph (Fin 4))
          completeGraphFin4Coloring ⟨s(a, b), hab⟩).ncard := by
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rwa [Set.ncard_pair hne] at hle
      omega
    obtain ⟨e_val, he⟩ := e
    induction e_val using Sym2.ind with
    | _ a b => exact htwo he

/-- Counterexample to the Section 2 claim (`main.tex`, lines 249–252) on the $(3, 3)$-edge
colorable graph $K_4$: the non-adjacent edges $s(0, 1)$ and $s(2, 3)$ belong to two distinct
$2$-colored $4$-cycles under `completeGraphFin4Coloring`. -/
theorem completeGraphFin4_nonadjacent_edge_in_two_twoColoredFourCycles :
    ∃ (e e' : (completeGraph (Fin 4)).edgeSet) (C₁ C₂ : Set (Sym2 (Fin 4))),
      (e' : Sym2 (Fin 4)) ≠ (e : Sym2 (Fin 4)) ∧
      (∀ w : Fin 4, ¬ (w ∈ (e : Sym2 (Fin 4)) ∧ w ∈ (e' : Sym2 (Fin 4)))) ∧
      C₁ ≠ C₂ ∧
      C₁ ∈ twoColoredFourCyclesContaining (completeGraph (Fin 4))
        completeGraphFin4Coloring e ∧
      C₂ ∈ twoColoredFourCyclesContaining (completeGraph (Fin 4))
        completeGraphFin4Coloring e ∧
      (e' : Sym2 (Fin 4)) ∈ C₁ ∧
      (e' : Sym2 (Fin 4)) ∈ C₂ := by
  obtain ⟨hne, hC₁, hC₂, hm1, hm2⟩ := completeGraphFin4_two_cycles_of_distinct
    (a := (0 : Fin 4)) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨s(0, 1), by decide⟩, ⟨s(2, 3), by decide⟩, _, _, by decide,
    fun w ↦ by fin_cases w <;> decide, hne, hC₁, hC₂, hm1, hm2⟩

/-- Formal disproof of the Section 2 claim (`main.tex`, lines 249–252) that in any proper coloring
every edge $e' \ne e$ belongs to at most one $2$-colored $4$-cycle containing $e$ (even for
$(d, s)$-edge colorable graphs with a standard coloring). -/
theorem not_forall_nonadjacent_unique_twoColoredFourCycle :
    ¬ (∀ {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
        {d s : ℕ} {h : G.EdgeLabeling (Fin d)}, IsStandardColoring G d s h →
        ∀ (e e' : G.edgeSet), (e' : Sym2 V) ≠ (e : Sym2 V) →
        ∀ C₁ C₂ : Set (Sym2 V),
          C₁ ∈ twoColoredFourCyclesContaining G h e → (e' : Sym2 V) ∈ C₁ →
          C₂ ∈ twoColoredFourCyclesContaining G h e → (e' : Sym2 V) ∈ C₂ →
          C₁ = C₂) := by
  intro H
  obtain ⟨e, e', C₁, C₂, hne, -, hCne, hC₁, hC₂, hm1, hm2⟩ :=
    completeGraphFin4_nonadjacent_edge_in_two_twoColoredFourCycles
  exact hCne (H completeGraphFin4_isStandardColoring e e' hne C₁ C₂ hC₁ hm1 hC₂ hm2)

end TwoColoredFourCycles

/-! ### Standard matchings -/

section StandardMatchings

variable {V K : Type*} {G : SimpleGraph V}

/-- The monochromatic edge class of color $c$ under an edge coloring $h$. -/
def standardMatching (h : G.EdgeLabeling K) (c : K) : Set (Sym2 V) :=
  (h.labelGraph c).edgeSet

lemma standardMatching_def (h : G.EdgeLabeling K) (c : K) :
    standardMatching h c = (h.labelGraph c).edgeSet := by
  rfl

@[simp, grind =]
theorem mem_standardMatching_iff {h : G.EdgeLabeling K} {c : K} {e : Sym2 V} :
    e ∈ standardMatching h c ↔ ∃ he : e ∈ G.edgeSet, h ⟨e, he⟩ = c := by
  induction e using Sym2.ind with
  | _ u v => simp [standardMatching, EdgeLabeling.labelGraph_adj]

theorem standardMatching_subset_edgeSet (h : G.EdgeLabeling K) (c : K) :
    standardMatching h c ⊆ G.edgeSet :=
  fun _ he ↦ (mem_standardMatching_iff.mp he).1

/-- A *standard matching* of $G$ with respect to $h$ is a maximum-cardinality set of edges of $G$
all receiving the same color in $h$. -/
def IsStandardMatching (h : G.EdgeLabeling K) (M : Set (Sym2 V)) : Prop :=
  (∃ c : K, M ⊆ standardMatching h c) ∧
    ∀ M' : Set (Sym2 V), (∃ c' : K, M' ⊆ standardMatching h c') → M'.ncard ≤ M.ncard

lemma isStandardMatching_def (h : G.EdgeLabeling K) (M : Set (Sym2 V)) :
    IsStandardMatching h M =
      ((∃ c : K, M ⊆ standardMatching h c) ∧
        ∀ M' : Set (Sym2 V), (∃ c' : K, M' ⊆ standardMatching h c') → M'.ncard ≤ M.ncard) := by
  rfl

@[simp, grind =]
theorem isStandardMatching_iff {h : G.EdgeLabeling K} {M : Set (Sym2 V)} :
    IsStandardMatching h M ↔
      (∃ c : K, M ⊆ standardMatching h c) ∧
        ∀ M' : Set (Sym2 V), (∃ c' : K, M' ⊆ standardMatching h c') → M'.ncard ≤ M.ncard :=
  Iff.rfl

/-- In a finite $d$-regular properly $d$-edge-colored graph, every color class has cardinality
$|V| / 2$ (satisfying $2 \cdot |M_c| = |V|$). -/
theorem two_mul_ncard_standardMatching [Fintype V] [G.LocallyFinite] {d : ℕ}
    {h : G.EdgeLabeling (Fin d)} (hreg : G.IsRegularOfDegree d)
    (hprop : G.IsProperEdgeColoring h) (c : Fin d) :
    2 * (standardMatching h c).ncard = Fintype.card V := by
  have hcard_nbhd : ∀ v : V, Fintype.card (G.neighborSet v) = Fintype.card (Fin d) := fun v ↦
    (G.card_neighborSet_eq_degree v).trans ((hreg v).trans (Fintype.card_fin d).symm)
  classical
  have hdeg1 : (h.labelGraph c).IsRegularOfDegree 1 := by
    intro v
    let incMap : G.neighborSet v → Fin d := fun ⟨w, hw⟩ ↦ h.get v w hw
    have hinj : Function.Injective incMap := by
      rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
      rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj] at hprop
      have hadj₁ : G.Adj v w₁ := hw₁
      have hadj₂ : G.Adj v w₂ := hw₂
      have hcol_eq : h ⟨s(v, w₁), hadj₁⟩ = h ⟨s(v, w₂), hadj₂⟩ := by
        rw [← EdgeLabeling.get_eq h v w₁ hadj₁, ← EdgeLabeling.get_eq h v w₂ hadj₂]
        exact heq
      exact Subtype.ext (hprop v w₁ w₂ hadj₁ hadj₂ hcol_eq)
    have hcard_dom : Fintype.card (G.neighborSet v) = Fintype.card (Fin d) := by
      convert hcard_nbhd v
    have hbij : Function.Bijective incMap :=
      (Fintype.bijective_iff_injective_and_card incMap).mpr ⟨hinj, hcard_dom⟩
    obtain ⟨⟨w₀, hw₀⟩, hw₀_eq⟩ := hbij.surjective c
    rw [← (h.labelGraph c).card_neighborSet_eq_degree v]
    have huniq : ∀ w : V, (h.labelGraph c).Adj v w ↔ w = w₀ := by
      intro w
      rw [EdgeLabeling.labelGraph_adj]
      constructor
      · rintro ⟨hw, hcol⟩
        rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj] at hprop
        have hadj₀ : G.Adj v w₀ := hw₀
        exact hprop v w w₀ hw hadj₀ (by
          rw [hcol, ← EdgeLabeling.get_eq h v w₀ hadj₀]
          exact hw₀_eq.symm)
      · rintro rfl
        refine ⟨hw₀, ?_⟩
        rw [← EdgeLabeling.get_eq h v w hw₀]
        exact hw₀_eq
    exact Fintype.card_eq_one_iff.mpr
      ⟨⟨w₀, (huniq w₀).mpr rfl⟩, fun ⟨w, hw⟩ ↦ Subtype.ext ((huniq w).mp hw)⟩
  have hsum := (h.labelGraph c).sum_degrees_eq_twice_card_edges
  have hsum_eq : ∑ v : V, (h.labelGraph c).degree v = Fintype.card V := by
    simp [hdeg1.degree_eq]
  have hedge_card : (h.labelGraph c).edgeFinset.card = (standardMatching h c).ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, standardMatching]
  omega

/-- In any finite $d$-regular properly $d$-edge-colored graph, the standard matchings are
precisely the monochromatic color classes `standardMatching h c` for $c \in \mathrm{Fin}\, d$. -/
theorem isStandardMatching_iff_exists_eq [Finite V] [G.LocallyFinite] {d : ℕ}
    {h : G.EdgeLabeling (Fin d)} (hreg : G.IsRegularOfDegree d)
    (hprop : G.IsProperEdgeColoring h) {M : Set (Sym2 V)} :
    IsStandardMatching h M ↔ ∃ c : Fin d, M = standardMatching h c := by
  cases nonempty_fintype V
  constructor
  · rintro ⟨⟨c, hsub⟩, hmax⟩
    refine ⟨c, Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)⟩
    exact hmax (standardMatching h c) ⟨c, Set.Subset.rfl⟩
  · rintro ⟨c, rfl⟩
    refine ⟨⟨c, Set.Subset.rfl⟩, ?_⟩
    rintro M' ⟨c', hsub'⟩
    have hle : M'.ncard ≤ (standardMatching h c').ncard :=
      Set.ncard_le_ncard hsub' (Set.toFinite _)
    have hc1 := two_mul_ncard_standardMatching hreg hprop c
    have hc2 := two_mul_ncard_standardMatching hreg hprop c'
    omega

end StandardMatchings

/-! ### Edge distance, distance-`t` matchings, and `t`-neighborhoods -/

section EdgeMetric

variable {V : Type*} (G : SimpleGraph V)

/-- Shortest-path distance in $\mathbb{N}_\infty$ between two unordered vertex pairs in $G$,
defined as the minimum of `G.edist u v` over $u \in e_1$ and $v \in e_2$. -/
noncomputable def edgeEdist (e₁ e₂ : Sym2 V) : ℕ∞ :=
  ⨅ u ∈ e₁, ⨅ v ∈ e₂, G.edist u v

lemma edgeEdist_def (e₁ e₂ : Sym2 V) :
    edgeEdist G e₁ e₂ = ⨅ u ∈ e₁, ⨅ v ∈ e₂, G.edist u v := by
  rfl

@[simp]
theorem edgeEdist_self {u v : V} : edgeEdist G s(u, v) s(u, v) = 0 :=
  nonpos_iff_eq_zero.mp (iInf₂_le_of_le u (by simp) (iInf₂_le_of_le u (by simp) (by simp)))

theorem le_edgeEdist_iff {t : ℕ∞} {e₁ e₂ : Sym2 V} :
    t ≤ edgeEdist G e₁ e₂ ↔ ∀ u ∈ e₁, ∀ v ∈ e₂, t ≤ G.edist u v := by
  simp [edgeEdist]

theorem edgeEdist_le_of_mem {e₁ e₂ : Sym2 V} {u v : V} (hu : u ∈ e₁) (hv : v ∈ e₂) :
    edgeEdist G e₁ e₂ ≤ G.edist u v :=
  iInf₂_le_of_le u hu (iInf₂_le_of_le v hv le_rfl)

theorem edgeEdist_comm (e₁ e₂ : Sym2 V) : edgeEdist G e₁ e₂ = edgeEdist G e₂ e₁ := by
  apply le_antisymm
  · rw [le_edgeEdist_iff]
    intro v hv u hu
    exact (edgeEdist_le_of_mem G hu hv).trans_eq SimpleGraph.edist_comm
  · rw [le_edgeEdist_iff]
    intro u hu v hv
    exact (edgeEdist_le_of_mem G hv hu).trans_eq SimpleGraph.edist_comm

theorem edgeEdist_le_iff {k : ℕ} {e₁ e₂ : Sym2 V} :
    edgeEdist G e₁ e₂ ≤ k ↔ ∃ u ∈ e₁, ∃ v ∈ e₂, G.edist u v ≤ k := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      constructor
      · intro h
        by_contra! hlt
        have hgt : ((k + 1 : ℕ) : ℕ∞) ≤ edgeEdist G s(a, b) s(c, d) := by
          rw [le_edgeEdist_iff]
          intro u hu v hv
          exact Order.add_one_le_of_lt (hlt u hu v hv)
        have hcontr : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hgt.trans h
        norm_cast at hcontr
        omega
      · rintro ⟨u, hu, v, hv, huv⟩
        exact (edgeEdist_le_of_mem G hu hv).trans huv

/-- Triangle inequality for `edgeEdist` across an intermediate edge $e_2 \in E(G)$ (adding $1$
for traversing $e_2$). -/
theorem edgeEdist_le_add_one_add {e₁ e₂ e₃ : Sym2 V} (he₂ : e₂ ∈ G.edgeSet) :
    edgeEdist G e₁ e₃ ≤ edgeEdist G e₁ e₂ + 1 + edgeEdist G e₂ e₃ := by
  rcases eq_top_or_lt_top (edgeEdist G e₁ e₂) with h1 | h1
  · simp [h1]
  rcases eq_top_or_lt_top (edgeEdist G e₂ e₃) with h3 | h3
  · simp [h3]
  obtain ⟨k₁, hk₁⟩ := ENat.ne_top_iff_exists.mp h1.ne
  obtain ⟨k₃, hk₃⟩ := ENat.ne_top_iff_exists.mp h3.ne
  have hle₁ : edgeEdist G e₁ e₂ ≤ k₁ := by simp [← hk₁]
  have hle₃ : edgeEdist G e₂ e₃ ≤ k₃ := by simp [← hk₃]
  obtain ⟨u₁, hu₁, w₁, hw₁, hd₁⟩ := (edgeEdist_le_iff G).mp hle₁
  obtain ⟨w₂, hw₂, u₃, hu₃, hd₃⟩ := (edgeEdist_le_iff G).mp hle₃
  have hw₁₂ : G.edist w₁ w₂ ≤ 1 := by
    induction e₂ using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := by simpa using he₂
      simp only [Sym2.mem_iff] at hw₁ hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
      · simp
      · exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
      · exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm).le
      · simp
  have htri₁ : G.edist u₁ u₃ ≤ G.edist u₁ w₁ + G.edist w₁ u₃ := SimpleGraph.edist_triangle
  have htri₂ : G.edist w₁ u₃ ≤ G.edist w₁ w₂ + G.edist w₂ u₃ := SimpleGraph.edist_triangle
  calc
    edgeEdist G e₁ e₃ ≤ G.edist u₁ u₃ := edgeEdist_le_of_mem G hu₁ hu₃
    _ ≤ G.edist u₁ w₁ + (G.edist w₁ w₂ + G.edist w₂ u₃) :=
      htri₁.trans (add_le_add le_rfl htri₂)
    _ = G.edist u₁ w₁ + G.edist w₁ w₂ + G.edist w₂ u₃ := (add_assoc _ _ _).symm
    _ ≤ (k₁ : ℕ∞) + 1 + (k₃ : ℕ∞) := by gcongr
    _ = edgeEdist G e₁ e₂ + 1 + edgeEdist G e₂ e₃ := by simp [hk₁, hk₃]

/-- An edge set $M \subseteq E(G)$ is a *matching* in $G$ if pairwise distinct edges in $M$ are
vertex-disjoint. -/
def IsEdgeMatching (M : Set (Sym2 V)) : Prop :=
  M ⊆ G.edgeSet ∧ ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → ∀ ⦃u⦄, u ∈ e₁ → u ∉ e₂

lemma isEdgeMatching_def (M : Set (Sym2 V)) :
    IsEdgeMatching G M =
      (M ⊆ G.edgeSet ∧
        ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → ∀ ⦃u⦄, u ∈ e₁ → u ∉ e₂) := by
  rfl

@[simp, grind =]
theorem isEdgeMatching_iff {M : Set (Sym2 V)} :
    IsEdgeMatching G M ↔
      M ⊆ G.edgeSet ∧
        ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → ∀ ⦃u⦄, u ∈ e₁ → u ∉ e₂ :=
  Iff.rfl

/-- An edge set $M \subseteq E(G)$ is a *distance-$t$ matching* in $G$ if $M$ is a matching and
any two distinct edges in $M$ lie at edge-distance at least $t$. -/
def IsDistanceMatching (t : ℕ) (M : Set (Sym2 V)) : Prop :=
  IsEdgeMatching G M ∧
    ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → (t : ℕ∞) ≤ edgeEdist G e₁ e₂

lemma isDistanceMatching_def (t : ℕ) (M : Set (Sym2 V)) :
    IsDistanceMatching G t M =
      (IsEdgeMatching G M ∧
        ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → (t : ℕ∞) ≤ edgeEdist G e₁ e₂) := by
  rfl

@[simp, grind =]
theorem isDistanceMatching_iff {t : ℕ} {M : Set (Sym2 V)} :
    IsDistanceMatching G t M ↔
      IsEdgeMatching G M ∧
        ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → (t : ℕ∞) ≤ edgeEdist G e₁ e₂ :=
  Iff.rfl

theorem IsDistanceMatching.mono_subset {G : SimpleGraph V} {t : ℕ} {M₁ M₂ : Set (Sym2 V)}
    (hM : IsDistanceMatching G t M₂) (hsub : M₁ ⊆ M₂) : IsDistanceMatching G t M₁ :=
  ⟨⟨hsub.trans hM.1.1, fun _ he₁ _ he₂ ↦ hM.1.2 (hsub he₁) (hsub he₂)⟩,
    fun _ he₁ _ he₂ ↦ hM.2 (hsub he₁) (hsub he₂)⟩

/-- Distance-$2$ matchings coincide with canonical induced matchings
`SimpleGraph.IsInducedMatching`. -/
theorem isDistanceMatching_two_iff_isInducedMatching {M : Set (Sym2 V)} :
    IsDistanceMatching G 2 M ↔ G.IsInducedMatching M := by
  rw [isDistanceMatching_iff, SimpleGraph.isInducedMatching_iff, isEdgeMatching_iff]
  constructor
  · rintro ⟨⟨hsub, -⟩, hdist⟩
    refine ⟨hsub, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩
    have hd : (2 : ℕ∞) ≤ G.edist u v := (le_edgeEdist_iff G).mp (hdist he₁ he₂ hne) u hu v hv
    refine ⟨fun hEq ↦ ?_, fun hadj ↦ ?_⟩
    · subst hEq; exact absurd hd (by simp)
    · have hle : G.edist u v ≤ 1 := (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
      exact absurd (hd.trans hle) (by decide)
  · rintro ⟨hsub, hind⟩
    refine ⟨⟨hsub, fun e₁ he₁ e₂ he₂ hne u hu hu₂ ↦ (hind he₁ he₂ hne hu hu₂).1 rfl⟩,
      fun e₁ he₁ e₂ he₂ hne ↦ (le_edgeEdist_iff G).mpr fun u hu v hv ↦ ?_⟩
    obtain ⟨hne_uv, hnadj⟩ := hind he₁ he₂ hne hu hv
    by_contra! hlt
    have hle1 : G.edist u v ≤ 1 := Order.le_of_lt_add_one hlt
    rcases eq_or_ne (G.edist u v) 0 with h0 | hne0
    · exact hne_uv (SimpleGraph.edist_eq_zero_iff.mp h0)
    · have h1 : G.edist u v = 1 :=
        le_antisymm hle1 (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0))
      exact hnadj (SimpleGraph.edist_eq_one_iff_adj.mp h1)

/-- The *$t$-neighborhood* of an edge $e \in E(G)$ is the subgraph of $G$ induced by all edges of
$G$ at distance at most $t$ from $e$. -/
noncomputable def edgeNeighborhood (t : ℕ) (e : G.edgeSet) : G.Subgraph where
  verts := {v : V | ∃ e' ∈ G.edgeSet, edgeEdist G (e : Sym2 V) e' ≤ t ∧ v ∈ e'}
  Adj u v := G.Adj u v ∧ edgeEdist G (e : Sym2 V) s(u, v) ≤ t
  adj_sub h := h.1
  edge_vert h := ⟨s(_, _), h.1, h.2, by simp⟩
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩

@[simp, grind =]
theorem edgeNeighborhood_adj {t : ℕ} {e : G.edgeSet} {u v : V} :
    (edgeNeighborhood G t e).Adj u v ↔ G.Adj u v ∧ edgeEdist G (e : Sym2 V) s(u, v) ≤ t :=
  Iff.rfl

@[simp, grind =]
theorem mem_edgeNeighborhood_verts_iff {t : ℕ} {e : G.edgeSet} {v : V} :
    v ∈ (edgeNeighborhood G t e).verts ↔
      ∃ e' ∈ G.edgeSet, edgeEdist G (e : Sym2 V) e' ≤ t ∧ v ∈ e' :=
  Iff.rfl

@[simp, grind =]
theorem mem_edgeSet_edgeNeighborhood_iff {t : ℕ} {e : G.edgeSet} {e' : Sym2 V} :
    e' ∈ (edgeNeighborhood G t e).edgeSet ↔
      e' ∈ G.edgeSet ∧ edgeEdist G (e : Sym2 V) e' ≤ t := by
  induction e' using Sym2.ind with
  | _ u v => simp [Subgraph.mem_edgeSet]

theorem self_mem_edgeSet_edgeNeighborhood (t : ℕ) (e : G.edgeSet) :
    (e : Sym2 V) ∈ (edgeNeighborhood G t e).edgeSet := by
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet_edgeNeighborhood_iff]
    exact ⟨he, by simp⟩

theorem edgeNeighborhood_mono {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (e : G.edgeSet) :
    edgeNeighborhood G t₁ e ≤ edgeNeighborhood G t₂ e := by
  constructor
  · rintro v ⟨e', he', hd, hv⟩
    exact ⟨e', he', hd.trans (by exact_mod_cast ht), hv⟩
  · rintro u v ⟨hadj, hd⟩
    exact ⟨hadj, hd.trans (by exact_mod_cast ht)⟩

end EdgeMetric

end Papers.arxiv_1904_07728

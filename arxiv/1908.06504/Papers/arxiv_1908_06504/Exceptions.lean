module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin Aichholzer, Matias Korman, Yoshio
   Okamoto, Irene Parada, Daniel Perz, André van Renssen, Birgit Vogtenhuber, "Graphs with large
   total angular resolution", arXiv:1908.06504, https://arxiv.org/abs/1908.06504. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_1908_06504.InnerDegree

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Exception Graphs E0–E9 and Simple-Cycle Interior Separation

Defines the canonical exception graphs E0–E9 of Lemma 3 (`lemma:2n-6`) and Theorem 1
(`theorem:2n-6`) of `arXiv:1908.06504`, establishes the degree-`3` bound on E1–E8 and unique
degree-`4` vertex characterization of E9a/E9b, proves the `k = 4` isomorphism lemmas
(`isExceptionE1_of_connected_edges`, `isExceptionE2_of_card_four_four`,
`isExceptionE3_of_cycle_pendant`), the 4-gon interior separation lemma
(`not_two_edges_into_ccw_four_cycle`), `polyParity` XOR partition identities for `6`-gons, and
`deg_ge_two_of_all_bounded_four`.

## Main definitions

- `exceptionE2Graph` through `exceptionE9bGraph`: canonical finite model graphs on `Fin n` for
  exceptions E2–E9 (`Fig. 1` and `Appendix B` of `arXiv:1908.06504`).
- `IsExceptionE0`, `IsExceptionE1`, `IsConnectedExceptionE1ToE8`, `IsConnectedExceptionGraph`,
  `IsExceptionGraph`: isomorphism-invariant exception predicates.

## Main results

- `degree_le_three_of_E1ToE8`: every vertex of an exception graph in E1–E8 has degree at most `3`.
- `exceptionE9a_degree_eq_four_iff`, `exceptionE9b_degree_eq_four_iff`: unique degree-`4` vertex.
- `simplePolygon_ccw_or_rev`, `exists_global_height_rotation`,
  `not_two_edges_into_ccw_four_cycle`, `deg_ge_two_of_all_bounded_four`: geometric separation
  tools on `polyParity` and `innerDegree`.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open Cslib.Complexity.Graph Cslib.Polygonal
open scoped Real

section ExceptionModels

/-- Helper building a decidable `SimpleGraph (Fin n)` from an explicit list of undirected edges. -/
@[expose] def graphOfEdges {n : ℕ} (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelGraphOfEdges {n : ℕ} (edges : List (Fin n × Fin n)) :
    DecidableRel (graphOfEdges edges).Adj := fun u v ↦ by
  dsimp only [graphOfEdges]; infer_instance

/-- **Exception E0**: a graph on `3` vertices with `1` edge (`K_2 ⊔ K_1`). -/
@[expose] def IsExceptionE0 {V : Type*} (G : SimpleGraph V) : Prop :=
  Nat.card V = 3 ∧ G.edgeSet.ncard = 1

/-- **Exception E1**: a tree on at most `4` vertices (`P_3`, `P_4`, or `K_{1,3}` for `n ≥ 3`). -/
@[expose] def IsExceptionE1 {V : Type*} (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ Nat.card V ≤ 4

/-- **Exception E2**: an empty `4`-cycle `C_4`. -/
@[expose] def exceptionE2Graph : SimpleGraph (Fin 4) :=
  graphOfEdges [(0, 1), (1, 2), (2, 3), (3, 0)]

instance : DecidableRel exceptionE2Graph.Adj := instDecidableRelGraphOfEdges _

/-- **Exception E3**: a `4`-cycle with one additional pendant vertex attached to vertex `0`. -/
@[expose] def exceptionE3Graph : SimpleGraph (Fin 5) :=
  graphOfEdges [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4)]

instance : DecidableRel exceptionE3Graph.Adj := instDecidableRelGraphOfEdges _

/-- **Exception E4**: an empty `5`-cycle `C_5`. -/
@[expose] def exceptionE4Graph : SimpleGraph (Fin 5) :=
  graphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

instance : DecidableRel exceptionE4Graph.Adj := instDecidableRelGraphOfEdges _

/-- **Exception E5**: a `5`-cycle with one inner vertex adjacent to two non-adjacent vertices
(`0` and `2`). -/
@[expose] def exceptionE5Graph : SimpleGraph (Fin 6) :=
  graphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2)]

instance : DecidableRel exceptionE5Graph.Adj := instDecidableRelGraphOfEdges _

/-- **Exception E6**: a `5`-cycle with an inner edge `5-6` and three cross edges `5-0, 5-2, 6-3`,
partitioning the `5`-gon into two empty `4`-gons and one empty `5`-gon. -/
@[expose] def exceptionE6Graph : SimpleGraph (Fin 7) :=
  graphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 6), (5, 0), (5, 2), (6, 3)]

instance : DecidableRel exceptionE6Graph.Adj := instDecidableRelGraphOfEdges _

/-- **Exception E7**: a `6`-cycle with an opposite diagonal `0-3`. -/
@[expose] def exceptionE7Graph : SimpleGraph (Fin 6) :=
  graphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3)]

instance : DecidableRel exceptionE7Graph.Adj := instDecidableRelGraphOfEdges _

/-- **Exception E8 (first form)**: a `6`-cycle with one inner vertex adjacent to `0, 2, 4`,
partitioning the `6`-gon into three empty `4`-gons. -/
@[expose] def exceptionE8aGraph : SimpleGraph (Fin 7) :=
  graphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (6, 0), (6, 2), (6, 4)]

instance : DecidableRel exceptionE8aGraph.Adj := instDecidableRelGraphOfEdges _

/-- **Exception E8 (second form)**: a `6`-cycle with an inner edge `6-7` and cross edges
`6-0, 6-2, 7-3, 7-5`, partitioning the `6`-gon into four empty `4`-gons. -/
@[expose] def exceptionE8bGraph : SimpleGraph (Fin 8) :=
  graphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
    (6, 7), (6, 0), (6, 2), (7, 3), (7, 5)]

instance : DecidableRel exceptionE8bGraph.Adj := instDecidableRelGraphOfEdges _

/-- **Exception E9 (left, Fig. 1a)**: a `6`-cycle with an inner `P_3 = (6-7-8)` and cross edges
`6-0, 6-2, 7-3, 8-4, 8-0` (`9` vertices, `13` edges; unique degree-`4` vertex `0`). -/
@[expose] def exceptionE9aGraph : SimpleGraph (Fin 9) :=
  graphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
    (6, 7), (7, 8), (6, 0), (6, 2), (7, 3), (8, 4), (8, 0)]

instance : DecidableRel exceptionE9aGraph.Adj := instDecidableRelGraphOfEdges _

/-- **Exception E9 (right, Fig. 1a)**: a `6`-cycle with an inner `C_4 = (6-7-8-9-6)` and cross
edges `6-0, 6-2, 7-3, 8-4, 9-5` (`10` vertices, `15` edges; unique degree-`4` vertex `6`). -/
@[expose] def exceptionE9bGraph : SimpleGraph (Fin 10) :=
  graphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
    (6, 7), (7, 8), (8, 9), (9, 6), (6, 0), (6, 2), (7, 3), (8, 4), (9, 5)]

instance : DecidableRel exceptionE9bGraph.Adj := instDecidableRelGraphOfEdges _

/-- Connected exceptions E1–E8 (every vertex has degree at most `3`). -/
@[expose] def IsConnectedExceptionE1ToE8 {V : Type*} (G : SimpleGraph V) : Prop :=
  IsExceptionE1 G ∨
  Nonempty (G ≃g exceptionE2Graph) ∨
  Nonempty (G ≃g exceptionE3Graph) ∨
  Nonempty (G ≃g exceptionE4Graph) ∨
  Nonempty (G ≃g exceptionE5Graph) ∨
  Nonempty (G ≃g exceptionE6Graph) ∨
  Nonempty (G ≃g exceptionE7Graph) ∨
  Nonempty (G ≃g exceptionE8aGraph) ∨
  Nonempty (G ≃g exceptionE8bGraph)

/-- All connected exceptions E1–E9 for Lemma 3 (`lemma:2n-6`). -/
@[expose] def IsConnectedExceptionGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  IsConnectedExceptionE1ToE8 G ∨
  Nonempty (G ≃g exceptionE9aGraph) ∨
  Nonempty (G ≃g exceptionE9bGraph)

/-- All exceptions E0–E9 for Theorem 1 (`theorem:2n-6`). -/
@[expose] def IsExceptionGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  IsExceptionE0 G ∨ IsConnectedExceptionGraph G

/-- Every vertex of an exception graph in E1–E8 has degree at most `3`. -/
theorem degree_le_three_of_E1ToE8 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hE : IsConnectedExceptionE1ToE8 G) (v : V) :
    let _ : Fintype V := Fintype.ofFinite V
    let _ : DecidableRel G.Adj := Classical.decRel _
    G.degree v ≤ 3 := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel _
  have hdeg_iso : ∀ {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj],
      (∀ u : Fin n, H.degree u ≤ 3) → Nonempty (G ≃g H) → G.degree v ≤ 3 := by
    rintro n H _ hH ⟨e⟩
    have hcard : G.degree v = H.degree (e v) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
      · intro x hx; simp only [SimpleGraph.mem_neighborFinset] at hx ⊢
        exact e.map_rel_iff.mpr hx
      · intro a _ b _ h; exact e.injective h
      · intro y hy; simp only [SimpleGraph.mem_neighborFinset] at hy
        exact ⟨e.symm y, by simp [← e.map_rel_iff, hy], e.apply_symm_apply y⟩
    exact hcard ▸ hH (e v)
  rcases hE with ⟨_, hn4⟩ | h2 | h3 | h4 | h5 | h6 | h7 | h8a | h8b
  · have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    rw [Nat.card_eq_fintype_card] at hn4; omega
  · exact hdeg_iso (by decide) h2
  · exact hdeg_iso (by decide) h3
  · exact hdeg_iso (by decide) h4
  · exact hdeg_iso (by decide) h5
  · exact hdeg_iso (by decide) h6
  · exact hdeg_iso (by decide) h7
  · exact hdeg_iso (by decide) h8a
  · exact hdeg_iso (by decide) h8b

/-- Unique degree-`4` vertex in E9a is `0`. -/
theorem exceptionE9a_degree_eq_four_iff (v : Fin 9) :
    exceptionE9aGraph.degree v = 4 ↔ v = 0 := by revert v; decide

/-- Unique degree-`4` vertex in E9b is `6`. -/
theorem exceptionE9b_degree_eq_four_iff (v : Fin 10) :
    exceptionE9bGraph.degree v = 4 ↔ v = 6 := by revert v; decide

/-- Every connected graph on `n ≤ 4` vertices with `m + 1 = n` is Exception E1. -/
theorem isExceptionE1_of_connected_edges {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hm : G.edgeSet.ncard + 1 = Nat.card V) (hn4 : Nat.card V ≤ 4) :
    IsExceptionE1 G := by
  refine ⟨(SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hconn, ?_⟩, hn4⟩
  rwa [Nat.card_coe_set_eq]

/-- Any connected triangle-free graph on `4` vertices with `4` edges is isomorphic to `C_4` (E2). -/
theorem isExceptionE2_of_card_four_four {V : Type*} [Finite V] {G : SimpleGraph V}
    (hn4 : Nat.card V = 4) (hm4 : G.edgeSet.ncard = 4) (hcf : G.CliqueFree 3) :
    Nonempty (G ≃g exceptionE2Graph) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcard : Fintype.card V = 4 := by rwa [← Nat.card_eq_fintype_card]
  let e0 : V ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  let H : SimpleGraph (Fin 4) := G.comap e0.symm
  have hiso0 : G ≃g H :=
    { toEquiv := e0
      map_rel_iff' := by
        intro a b; simp [H] }
  have hmH : H.edgeFinset.card = 4 := by
    have h1 : G.edgeFinset.card = 4 := by
      have : G.edgeFinset.card = G.edgeSet.ncard := by rw [← Set.ncard_coe_finset]; simp
      omega
    refine Eq.trans ?_ h1
    refine Finset.card_bij (fun e _ ↦ Sym2.map e0.symm e) ?_ ?_ ?_
    · intro e he; induction e using Sym2.ind with | _ x y =>
      simpa [H] using he
    · intro a _ b _ h; exact Sym2.map.injective e0.symm.injective h
    · intro e he; induction e using Sym2.ind with | _ x y =>
      refine ⟨s(e0 x, e0 y), ?_, by simp⟩
      simpa [H] using he
  have hcfH : H.CliqueFree 3 := by
    intro s hs; refine hcf (s.map e0.symm.toEmbedding) ⟨?_, by simp [hs.2]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact hs.1 ha hb (fun h ↦ hxy (congrArg e0.symm h))
  have hno_tri : ∀ a b c : Fin 4, H.Adj a b → H.Adj b c → ¬ H.Adj a c := fun a b c hab hbc hac ↦
    hcfH {a, b, c} ⟨by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc |
        exact hbc.symm | exact hac | exact hac.symm,
      by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbc.ne]
        · simp [hab.ne, hac.ne]⟩
  have hdeg_le2 : ∀ v : Fin 4, H.degree v ≤ 2 := by
    intro v; by_contra hgt
    have hd3 : H.degree v = 3 := by
      have := H.degree_lt_card_verts v; simp at this; omega
    have hall_adj : ∀ u : Fin 4, u ≠ v → H.Adj v u := by
      intro u huv
      have hsub : H.neighborFinset v = Finset.univ.erase v := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; exact Finset.mem_erase.mpr ⟨(H.mem_neighborFinset v x).mp hx |>.ne.symm,
            Finset.mem_univ _⟩
        · rw [SimpleGraph.card_neighborFinset_eq_degree, hd3,
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      exact (H.mem_neighborFinset v u).mp (hsub ▸ Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩)
    have hsubE : H.edgeFinset ⊆ (Finset.univ.erase v).image (fun u ↦ s(v, u)) := by
      intro e he; induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      by_cases ha : a = v
      · subst ha; exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨he.ne.symm,
          Finset.mem_univ _⟩, rfl⟩
      · by_cases hb : b = v
        · subst hb; exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨he.ne,
            Finset.mem_univ _⟩, Sym2.eq_swap⟩
        · exact (hno_tri v a b (hall_adj a ha) he (hall_adj b hb)).elim
    have hle := Finset.card_le_card hsubE
    have hle2 : ((Finset.univ.erase v).image (fun u : Fin 4 ↦ s(v, u))).card ≤ 3 :=
      Finset.card_image_le.trans (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] :
        (Finset.univ.erase v).card = 3).le
    omega
  have hdeg2 : ∀ v : Fin 4, H.degree v = 2 := by
    have hsum : ∑ v : Fin 4, H.degree v = 8 := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hmH]
    intro v; by_contra hne
    have hlt : H.degree v < 2 := by have := hdeg_le2 v; omega
    have hsum_le : ∑ u : Fin 4, H.degree u < ∑ _ : Fin 4, 2 :=
      Finset.sum_lt_sum (fun u _ ↦ hdeg_le2 u) ⟨v, Finset.mem_univ _, hlt⟩
    simp at hsum_le; omega
  have hcard0 : (H.neighborFinset 0).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 0]
  obtain ⟨a, b, hab, hN0⟩ := Finset.card_eq_two.mp hcard0
  have ha0 : H.Adj 0 a := (H.mem_neighborFinset 0 a).mp (hN0 ▸ Finset.mem_insert_self a {b})
  have hb0 : H.Adj 0 b := (H.mem_neighborFinset 0 b).mp (hN0 ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self b))
  have hnab : ¬ H.Adj a b := hno_tri 0 a b ha0 |> fun h h1 ↦ h h1 hb0
  have hex_d : ∃ d : Fin 4, d ≠ 0 ∧ d ≠ a ∧ d ≠ b := by
    have hlt : ({0, a, b} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton,
        Finset.card_univ, Fintype.card_fin]
      · omega
      · simp [hab]
      · simp [ha0.ne, hb0.ne]
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    exact ⟨d, hd.1, hd.2.1, hd.2.2⟩
  obtain ⟨d, hd0, hda, hdb⟩ := hex_d
  have had : H.Adj a d := by
    have hca : (H.neighborFinset a).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 a]
    have hsub : H.neighborFinset a ⊆ {0, d} := by
      intro x hx; have hax := (H.mem_neighborFinset a x).mp hx
      have hxall : x = 0 ∨ x = a ∨ x = b ∨ x = d := by
        have h4 : ({0, a, b, d} : Finset (Fin 4)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton, Fintype.card_fin]
          · simp [hdb.symm]
          · simp [hab, hda.symm]
          · simp [ha0.ne, hb0.ne, hd0.symm]
        have := h4 ▸ Finset.mem_univ x
        simpa [or_assoc] using this
      rcases hxall with rfl | rfl | rfl | rfl
      · simp
      · exact (hax.ne rfl).elim
      · exact (hnab hax).elim
      · simp
    have heq : H.neighborFinset a = {0, d} := Finset.eq_of_subset_of_card_le hsub (by
      rw [hca, Finset.card_insert_of_notMem (by simp [hd0.symm]), Finset.card_singleton])
    exact (H.mem_neighborFinset a d).mp (heq ▸ by simp)
  have hbd : H.Adj b d := by
    have hcb : (H.neighborFinset b).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 b]
    have hsub : H.neighborFinset b ⊆ {0, d} := by
      intro x hx; have hbx := (H.mem_neighborFinset b x).mp hx
      have hxall : x = 0 ∨ x = a ∨ x = b ∨ x = d := by
        have h4 : ({0, a, b, d} : Finset (Fin 4)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton, Fintype.card_fin]
          · simp [hdb.symm]
          · simp [hab, hda.symm]
          · simp [ha0.ne, hb0.ne, hd0.symm]
        have := h4 ▸ Finset.mem_univ x
        simpa [or_assoc] using this
      rcases hxall with rfl | rfl | rfl | rfl
      · simp
      · exact (hnab hbx.symm).elim
      · exact (hbx.ne rfl).elim
      · simp
    have heq : H.neighborFinset b = {0, d} := Finset.eq_of_subset_of_card_le hsub (by
      rw [hcb, Finset.card_insert_of_notMem (by simp [hd0.symm]), Finset.card_singleton])
    exact (H.mem_neighborFinset b d).mp (heq ▸ by simp)
  have hn0d : ¬ H.Adj 0 d := hno_tri 0 a d ha0 had
  let f : Fin 4 → Fin 4 := ![0, a, d, b]
  have hfinj : Injective f := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> try rfl
    all_goals
      exfalso
      simp only [f, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hxy
      first | exact ha0.ne hxy | exact hd0 hxy.symm | exact hb0.ne hxy | exact ha0.ne hxy.symm |
        exact hda hxy.symm | exact hab hxy | exact hd0 hxy | exact hda hxy |
        exact hdb hxy.symm | exact hb0.ne hxy.symm | exact hab hxy.symm | exact hdb hxy
  let ef : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hn0d' : ¬ H.Adj d 0 := fun h ↦ hn0d h.symm
  have hnab' : ¬ H.Adj b a := fun h ↦ hnab h.symm
  have hiso1 : exceptionE2Graph ≃g H :=
    { toEquiv := ef
      map_rel_iff' := by
        intro x y; fin_cases x <;> fin_cases y
        all_goals
          simp only [ef, Equiv.ofBijective_apply, f, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          first
          | exact ⟨fun _ ↦ by decide, fun _ ↦ by
              first
              | exact ha0 | exact ha0.symm | exact had | exact had.symm
              | exact hbd | exact hbd.symm | exact hb0 | exact hb0.symm⟩
          | exact ⟨fun h ↦ absurd h (by
              first | exact H.loopless.irrefl _ | exact hn0d | exact hn0d' | exact hnab |
                exact hnab'),
              fun h ↦ absurd h (by decide)⟩ }
  exact ⟨hiso0.trans hiso1.symm⟩

/-- Any graph matching the E3 characterization (`C_4` + pendant vertex) is isomorphic to
`exceptionE3Graph`. -/
theorem isExceptionE3_of_cycle_pendant {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) (c : Fin 4 → V) (w : V) (hc_inj : Injective c)
    (hw_ne : ∀ i : Fin 4, w ≠ c i) (hall : ∀ x : V, x = w ∨ ∃ i : Fin 4, x = c i)
    (hc_adj : ∀ i : Fin 4, G.Adj (c i) (c (finRotate 4 i)))
    (i₀ : Fin 4) (hw_adj : G.Adj w (c i₀)) (hw_uniq : ∀ j : Fin 4, G.Adj w (c j) → j = i₀) :
    Nonempty (G ≃g exceptionE3Graph) := by
  classical
  have hno_tri : ∀ a b d : V, G.Adj a b → G.Adj b d → ¬ G.Adj a d := fun a b d hab hbd had ↦
    hcf {a, b, d} ⟨by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbd |
        exact hbd.symm | exact had | exact had.symm,
      by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbd.ne]
        · simp [hab.ne, had.ne]⟩
  let c' : Fin 4 → V := fun k ↦ c ((finRotate 4 ^ i₀.1) k)
  have hc'_inj : Injective c' := hc_inj.comp (finRotate 4 ^ i₀.1).injective
  have hc'_adj : ∀ k : Fin 4, G.Adj (c' k) (c' (finRotate 4 k)) := fun k ↦ by
    have h := hc_adj ((finRotate 4 ^ i₀.1) k)
    have hcomm : (finRotate 4) ((finRotate 4 ^ i₀.1) k) =
        (finRotate 4 ^ i₀.1) ((finRotate 4) k) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ]
    rwa [hcomm] at h
  have hc'0 : c' 0 = c i₀ := by
    dsimp only [c']; congr 1
    fin_cases i₀ <;> decide
  have hw_c' : ∀ k : Fin 4, G.Adj w (c' k) ↔ k = 0 := by
    intro k; constructor
    · intro h; have heq := hw_uniq _ h
      have : (finRotate 4 ^ i₀.1) k = (finRotate 4 ^ i₀.1) 0 := by
        rw [heq]; fin_cases i₀ <;> decide
      exact (finRotate 4 ^ i₀.1).injective this
    · rintro rfl; rwa [hc'0]
  have hc'_chord02 : ¬ G.Adj (c' 0) (c' 2) := hno_tri _ _ _ (hc'_adj 0) (hc'_adj 1)
  have hc'_chord13 : ¬ G.Adj (c' 1) (c' 3) := hno_tri _ _ _ (hc'_adj 1) (hc'_adj 2)
  have hnw1 : ¬ G.Adj w (c' 1) := fun h ↦ absurd ((hw_c' 1).mp h) (by decide)
  have hnw2 : ¬ G.Adj w (c' 2) := fun h ↦ absurd ((hw_c' 2).mp h) (by decide)
  have hnw3 : ¬ G.Adj w (c' 3) := fun h ↦ absurd ((hw_c' 3).mp h) (by decide)
  let f : Fin 5 → V := ![c' 0, c' 1, c' 2, c' 3, w]
  have hfinj : Injective f := by
    intro a b hab; fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      exfalso
      simp only [f, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
      first
      | exact hw_ne _ hab | exact hw_ne _ hab.symm
      | exact (by have := hc'_inj hab; exact absurd this (by decide))
  have hfsurj : Surjective f := by
    intro x
    rcases hall x with rfl | ⟨i, rfl⟩
    · exact ⟨4, rfl⟩
    · generalize hk_def : (finRotate 4 ^ i₀.1).symm i = k
      have hk : c' k = c i := by dsimp only [c']; rw [← hk_def, Equiv.apply_symm_apply]
      fin_cases k
      · exact ⟨0, hk⟩
      · exact ⟨1, hk⟩
      · exact ⟨2, hk⟩
      · exact ⟨3, hk⟩
  let ef : Fin 5 ≃ V := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  have hiso : exceptionE3Graph ≃g G :=
    { toEquiv := ef
      map_rel_iff' := by
        intro a b; fin_cases a <;> fin_cases b
        all_goals
          dsimp only [ef, Equiv.ofBijective_apply, f]
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
          first
          | exact ⟨fun _ ↦ by decide, fun _ ↦ by
              first
              | exact hc'_adj 0 | exact (hc'_adj 0).symm
              | exact hc'_adj 1 | exact (hc'_adj 1).symm
              | exact hc'_adj 2 | exact (hc'_adj 2).symm
              | exact hc'_adj 3 | exact (hc'_adj 3).symm
              | exact (hw_c' 0).mpr rfl | exact ((hw_c' 0).mpr rfl).symm⟩
          | exact ⟨fun h ↦ absurd h (by
              first
              | exact G.loopless.irrefl _
              | exact hc'_chord02 | exact (fun h' ↦ hc'_chord02 h'.symm)
              | exact hc'_chord13 | exact (fun h' ↦ hc'_chord13 h'.symm)
              | exact hnw1 | exact (fun h' ↦ hnw1 h'.symm)
              | exact hnw2 | exact (fun h' ↦ hnw2 h'.symm)
              | exact hnw3 | exact (fun h' ↦ hnw3 h'.symm)),
              fun h ↦ absurd h (by decide)⟩ }
  exact ⟨hiso.symm⟩

end ExceptionModels

section SimpleCycleSeparation

variable {V : Type*}

/-- Cyclic reversal permutation on `Fin p` fixing `0`: `0 ↦ 0`, `i ↦ p - i` for `i > 0`. -/
@[expose] def finRev (p : ℕ) : Equiv.Perm (Fin p) where
  toFun i := ⟨(p - i.1) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega))⟩
  invFun i := ⟨(p - i.1) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega))⟩
  left_inv i := by
    ext; dsimp only
    by_cases h0 : i.1 = 0
    · simp [h0]
    · have hi := i.2
      rw [Nat.mod_eq_of_lt (by omega : p - i.1 < p),
        show p - (p - i.1) = i.1 by omega, Nat.mod_eq_of_lt hi]
  right_inv i := by
    ext; dsimp only
    by_cases h0 : i.1 = 0
    · simp [h0]
    · have hi := i.2
      rw [Nat.mod_eq_of_lt (by omega : p - i.1 < p),
        show p - (p - i.1) = i.1 by omega, Nat.mod_eq_of_lt hi]

theorem finRev_rotate {p : ℕ} (hp : 3 ≤ p) (i : Fin p) :
    finRev p (finRotate p i) = (finRotate p).symm (finRev p i) := by
  apply (finRotate p).injective
  rw [Equiv.apply_symm_apply]
  ext
  rw [val_finRotate (by omega)]
  dsimp only [finRev, Equiv.coe_fn_mk]
  rw [val_finRotate (by omega)]
  have hi := i.2
  by_cases h0 : i.1 = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < p),
      Nat.mod_eq_of_lt (by omega : p - 1 < p), Nat.sub_zero, Nat.mod_self,
      show p - 1 + 1 = p by omega, Nat.mod_self]
  · by_cases hlast : i.1 + 1 = p
    · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < p), show p - i.1 = 1 by omega,
        Nat.mod_eq_of_lt (by omega : 1 < p)]
    · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < p),
        Nat.mod_eq_of_lt (by omega : p - (i.1 + 1) < p),
        show p - (i.1 + 1) + 1 = p - i.1 by omega,
        Nat.mod_eq_of_lt (by omega : p - i.1 < p)]

theorem finRev_symm_rotate {p : ℕ} (hp : 3 ≤ p) (i : Fin p) :
    finRev p ((finRotate p).symm i) = finRotate p (finRev p i) := by
  have h := congrArg (finRev p) (finRev_rotate hp (finRev p i))
  have hinv : ∀ x : Fin p, finRev p (finRev p x) = x := (finRev p).left_inv
  rw [hinv, hinv] at h
  exact h.symm

/-- Reversing a simple polygon preserves `IsSimplePolygon`. -/
theorem isSimplePolygon_comp_finRev {p : ℕ} {P : Fin p → ℂ} (hP : IsSimplePolygon P) :
    IsSimplePolygon (P ∘ finRev p) := by
  refine ⟨hP.1, hP.2.1.comp (finRev p).injective, fun i j hij ↦ ?_⟩
  have h1 : ∀ k : Fin p, finRev p (finRotate p k) = (finRotate p).symm (finRev p k) :=
    finRev_rotate hP.1
  simp only [Function.comp_apply, h1]
  set a := (finRotate p).symm (finRev p i)
  set b := (finRotate p).symm (finRev p j)
  have ha : finRotate p a = finRev p i := Equiv.apply_symm_apply _ _
  have hb : finRotate p b = finRev p j := Equiv.apply_symm_apply _ _
  have hab : a ≠ b := fun h ↦ hij ((finRev p).injective ((finRotate p).symm.injective h))
  rw [← ha, ← hb, openSegment_symm, segment_symm]
  exact hP.2.2 a b hab

/-- Every simple polygon is either CCW or becomes CCW after cyclic reversal `finRev`. -/
theorem simplePolygon_ccw_or_rev {p : ℕ} {P : Fin p → ℂ} (hP : IsSimplePolygon P) :
    IsCCWSimplePolygon P ∨ IsCCWSimplePolygon (P ∘ finRev p) := by
  have hne_fin : Nonempty (Fin p) := ⟨⟨0, by have := hP.1; omega⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i ↦ lexCoord (P i))
    Finset.univ_nonempty
  have hi₀_all : ∀ j : Fin p, lexCoord (P i₀) ≤ lexCoord (P j) := fun j ↦ hi₀ j (Finset.mem_univ j)
  have hcross_ne : cross2D (P (finRotate p i₀) - P i₀) (P ((finRotate p).symm i₀) - P i₀) ≠ 0 := by
    -- Both vectors lie in the right half-plane (`.re > 0`, or `.re = 0 ∧ .im > 0`), so they
    -- cannot be opposite, and `corner_dir_ne` forbids same direction!
    set u := P (finRotate p i₀) - P i₀
    set v := P ((finRotate p).symm i₀) - P i₀
    have hright : ∀ k : Fin p, k ≠ i₀ →
        0 < (P k - P i₀).re ∨ ((P k - P i₀).re = 0 ∧ 0 < (P k - P i₀).im) := fun k hk ↦ by
      have hlt : lexCoord (P i₀) < lexCoord (P k) :=
        lt_of_le_of_ne (hi₀_all k) (lexCoord_injective.ne (hP.2.1.ne hk.symm))
      rcases Prod.Lex.lt_iff.mp hlt with hre | ⟨hre, him⟩
      · simp only [ofLex_lexCoord] at hre; exact Or.inl (sub_pos.mpr hre)
      · simp only [ofLex_lexCoord] at hre him
        exact Or.inr ⟨sub_eq_zero.mpr hre.symm, sub_pos.mpr him⟩
    have hu := hright _ (finRotate_ne_self (by have := hP.1; omega) i₀)
    have hv := hright _ (finRotate_symm_ne_self (by have := hP.1; omega) i₀)
    have hu0 : u ≠ 0 := hP.edge_vec_ne_zero i₀
    have hv0 : v ≠ 0 := hP.prev_vec_ne_zero i₀
    intro hzero
    -- Since `u, v ∈ {re > 0 ∨ (re = 0 ∧ im > 0)}` and `u.re * v.im = u.im * v.re`, `v = c • u`
    -- with `c > 0`, giving `u.arg = v.arg`, contradicting `hP.corner_dir_ne i₀`!
    have hsame_arg : (u.arg : Real.Angle) = (v.arg : Real.Angle) := by
      have harg_range : ∀ z : ℂ, (0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)) →
          -(Real.pi / 2) < z.arg ∧ z.arg ≤ Real.pi / 2 := fun z hz ↦ by
        rcases hz with hre | ⟨hre, him⟩
        · exact ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre),
            (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)).le⟩
        · rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨hre, him⟩]
          exact ⟨by linarith [Real.pi_pos], le_rfl⟩
      have hau := harg_range u hu
      have hav := harg_range v hv
      have hsin : Real.sin (v.arg - u.arg) = 0 := by
        have ha_re := Complex.cos_arg hu0; have ha_im := Complex.sin_arg u
        have hb_re := Complex.cos_arg hv0; have hb_im := Complex.sin_arg v
        have hna : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
        have hnb : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
        have hcs : cross2D u v = ‖u‖ * ‖v‖ * Real.sin (v.arg - u.arg) := by
          simp only [cross2D_eq_re_im]
          rw [Real.sin_sub, show u.re = ‖u‖ * Real.cos u.arg by field_simp [hna] at ha_re; linarith,
            show u.im = ‖u‖ * Real.sin u.arg by field_simp [hna] at ha_im; linarith,
            show v.re = ‖v‖ * Real.cos v.arg by field_simp [hnb] at hb_re; linarith,
            show v.im = ‖v‖ * Real.sin v.arg by field_simp [hnb] at hb_im; linarith]
          ring
        rw [hzero] at hcs
        have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0)
        nlinarith
      have hdiff_lt : |v.arg - u.arg| < Real.pi := by
        rw [abs_lt]; constructor <;> linarith [hau.1, hau.2, hav.1, hav.2]
      have hdiff0 : v.arg - u.arg = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : 0 < u.arg - v.arg := by linarith
          have h2 : u.arg - v.arg < Real.pi := by rw [abs_lt] at hdiff_lt; linarith
          have hs := Real.sin_pos_of_pos_of_lt_pi h1 h2
          rw [show u.arg - v.arg = -(v.arg - u.arg) by ring, Real.sin_neg, hsin, neg_zero] at hs
          exact lt_irrefl 0 hs
        · have h2 : v.arg - u.arg < Real.pi := by rw [abs_lt] at hdiff_lt; linarith
          exact (lt_irrefl 0) (hsin ▸ Real.sin_pos_of_pos_of_lt_pi hgt h2)
      exact congrArg (fun x : ℝ ↦ (x : Real.Angle)) (by linarith)
    exact hP.corner_dir_ne i₀ hsame_arg
  rcases lt_or_gt_of_ne hcross_ne with hneg | hpos
  · right
    refine ⟨isSimplePolygon_comp_finRev hP, fun j₀ hj₀ ↦ ?_⟩
    have hj_le : lexCoord (P (finRev p j₀)) ≤ lexCoord (P i₀) := by
      have h := hj₀ (finRev p i₀)
      have hinv : finRev p (finRev p i₀) = i₀ := (finRev p).left_inv i₀
      simpa only [Function.comp_apply, hinv] using h
    have hj_eq : finRev p j₀ = i₀ := hP.2.1 (lexCoord_injective
      (le_antisymm hj_le (hi₀_all (finRev p j₀))))
    simp only [Function.comp_apply, finRev_rotate hP.1, finRev_symm_rotate hP.1, hj_eq]
    have hantisym : cross2D (P ((finRotate p).symm i₀) - P i₀) (P (finRotate p i₀) - P i₀) =
        -cross2D (P (finRotate p i₀) - P i₀) (P ((finRotate p).symm i₀) - P i₀) := by
      simp only [cross2D_eq_re_im]; ring
    linarith
  · left
    refine ⟨hP, fun j₀ hj₀ ↦ ?_⟩
    have hj_eq : j₀ = i₀ := hP.2.1 (lexCoord_injective (le_antisymm (hj₀ i₀) (hi₀_all j₀)))
    subst hj_eq; exact hpos

/-- Any injective `p`-cycle (`p ≥ 3`) in a plane straight-line drawing forms a simple polygon. -/
theorem cycle_isSimplePolygon {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) {p : ℕ} (hp : 3 ≤ p) {c : Fin p → V}
    (hinj : Injective c) (hadj : ∀ i : Fin p, G.Adj (c i) (c (finRotate p i))) :
    IsSimplePolygon (ν ∘ c) := by
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  refine ⟨hp, hD.1.comp hinj, fun i j hij ↦ ?_⟩
  have hne_e : s(c i, c (finRotate p i)) ≠ s(c j, c (finRotate p j)) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hij (hinj h1)
    · have hi_eq : i = finRotate p j := hinj h1
      have hj_eq : finRotate p i = j := hinj h2
      have hsym : (finRotate p).symm i = j := by rw [hi_eq, Equiv.symm_apply_apply]
      exact finRotate_ne_symm hp i (hj_eq.trans hsym.symm)
  have hdisj := (isPlaneStraightLineDrawing_iff.mp hP).2 (hadj i) (hadj j) hne_e
  ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx_open hx_seg
  have hne1 : x ≠ ν (c j) := fun hx ↦ hD.2 (hadj i) (c j) (hx ▸ hx_open)
  have hne2 : x ≠ ν (c (finRotate p j)) := fun hx ↦ hD.2 (hadj i) (c (finRotate p j)) (hx ▸ hx_open)
  exact hdisj ⟨x, hx_open, mem_openSegment_of_mem_segment_ne hx_seg hne1 hne2⟩

/-- In a height-distinct plane drawing, `polyParity` along a simple polygon `Q` is constant along
any graph edge whose endpoints both avoid `Q`. -/
theorem polyParity_eq_of_adj_disjoint {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hinj_im : Injective (fun v : V ↦ (ν v).im))
    {p : ℕ} {Q : Fin p → V}
    (hQ_adj : ∀ i : Fin p, G.Adj (Q i) (Q (finRotate p i)))
    {u v : V} (huv : G.Adj u v) (hu : u ∉ Set.range Q) (hv : v ∉ Set.range Q) :
    polyParity (ν ∘ Q) (ν u) = polyParity (ν ∘ Q) (ν v) := by
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  refine (polyParity_eq_of_disjoint_segment
    (fun i ↦ hinj_im.ne (hQ_adj i).ne) (hinj_im.ne huv.ne) fun i ↦ ?_).symm
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx2 hx1
  have hne_e : s(u, v) ≠ s(Q i, Q (finRotate p i)) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hu ⟨i, h1.symm⟩
    · exact hu ⟨finRotate p i, h1.symm⟩
  have hne_u : x ≠ ν u := fun h ↦ by
    subst h
    by_cases h1 : ν u = ν (Q i)
    · exact hu ⟨i, (hD.1 h1).symm⟩
    · by_cases h2 : ν u = ν (Q (finRotate p i))
      · exact hu ⟨finRotate p i, (hD.1 h2).symm⟩
      · exact hD.2 (hQ_adj i) u (mem_openSegment_of_mem_segment_ne hx2 h1 h2)
  have hne_v : x ≠ ν v := fun h ↦ by
    subst h
    by_cases h1 : ν v = ν (Q i)
    · exact hv ⟨i, (hD.1 h1).symm⟩
    · by_cases h2 : ν v = ν (Q (finRotate p i))
      · exact hv ⟨finRotate p i, (hD.1 h2).symm⟩
      · exact hD.2 (hQ_adj i) v (mem_openSegment_of_mem_segment_ne hx2 h1 h2)
  have hx_open1 : x ∈ openSegment ℝ (ν u) (ν v) :=
    mem_openSegment_of_mem_segment_ne hx1 hne_u hne_v
  have hne_qi : x ≠ ν (Q i) := fun h ↦ hD.2 huv (Q i) (h ▸ hx_open1)
  have hne_qn : x ≠ ν (Q (finRotate p i)) := fun h ↦ hD.2 huv (Q (finRotate p i)) (h ▸ hx_open1)
  exact (isPlaneStraightLineDrawing_iff.mp hP).2 huv (hQ_adj i) hne_e
    ⟨x, hx_open1, mem_openSegment_of_mem_segment_ne hx2 hne_qi hne_qn⟩

/-- `polyParity` along a simple polygon `Q` is invariant along any walk avoiding `Q`. -/
theorem polyParity_eq_of_walk_disjoint {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hinj_im : Injective (fun v : V ↦ (ν v).im))
    {p : ℕ} {Q : Fin p → V}
    (hQ_adj : ∀ i : Fin p, G.Adj (Q i) (Q (finRotate p i)))
    {u v : V} (w : G.Walk u v) (hw : ∀ x ∈ w.support, x ∉ Set.range Q) :
    polyParity (ν ∘ Q) (ν u) = polyParity (ν ∘ Q) (ν v) := by
  induction w with
  | nil => rfl
  | @cons a b d hab w' ih =>
    have ha : a ∉ Set.range Q := hw a (by simp)
    have hb : b ∉ Set.range Q := hw b (by simp)
    exact (polyParity_eq_of_adj_disjoint hP hinj_im hQ_adj hab ha hb).trans
      (ih fun x hx ↦ hw x (by simp [hx]))

/-- Global height-distinct rotation of a finite plane drawing `(G, ν)`: there exists `ξ ≠ 0` such
that `ν' v := ξ * ν v` preserves `IsPlaneStraightLineDrawing` and `totalAngularResolution`, and
every CCW simple polygon in `(G, ν)` becomes `IsHeightDistinctCCW` in `(G, ν')`. -/
theorem exists_global_height_rotation [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) :
    ∃ ξ : ℂ, ξ ≠ 0 ∧
      IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v) ∧
      totalAngularResolution G (fun v ↦ ξ * ν v) = totalAngularResolution G ν ∧
      Injective (fun v : V ↦ (ξ * ν v).im) ∧
      (∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  let reGaps : Finset ℝ :=
    ((Finset.univ : Finset (V × V)).filter fun q ↦ (ν q.1).re < (ν q.2).re).image
      fun q ↦ (ν q.2).re - (ν q.1).re
  let d : ℝ := if h : reGaps.Nonempty then reGaps.min' h else 1
  have hd_pos : 0 < d := by
    dsimp only [d]; split_ifs with h
    · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp (Finset.min'_mem reGaps h)
      have hlt := (Finset.mem_filter.mp hq).2; linarith
    · norm_num
  let M : ℝ := (∑ q : V × V, |(ν q.2).im - (ν q.1).im|) + 1
  have hM_pos : 0 < M := by
    dsimp only [M]
    have : 0 ≤ ∑ q : V × V, |(ν q.2).im - (ν q.1).im| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let ε : ℝ := d / (2 * M)
  have hε_pos : 0 < ε := div_pos hd_pos (by linarith)
  let ξ : ℂ := (ε : ℂ) + Complex.I
  have hξ : ξ ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [ξ] at this
  have hξ_im : ∀ z : ℂ, (ξ * z).im = z.re + ε * z.im := by
    intro z; simp only [ξ, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.I_re,
      add_zero, Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, one_mul]; ring
  have hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im := by
    intro u v huv
    rw [hξ_im, hξ_im]
    rcases Prod.Lex.lt_iff.mp huv with hre | ⟨hre, him⟩
    · simp only [ofLex_lexCoord] at hre
      have hgap : d ≤ (ν v).re - (ν u).re := by
        have hmem : (ν v).re - (ν u).re ∈ reGaps :=
          Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre⟩, rfl⟩
        have hne_rg : reGaps.Nonempty := ⟨_, hmem⟩
        simp only [d, hne_rg, ↓reduceDIte]
        exact Finset.min'_le reGaps _ hmem
      have habs : |(ν v).im - (ν u).im| ≤ M := by
        dsimp only [M]
        have hle := Finset.single_le_sum (f := fun q : V × V ↦ |(ν q.2).im - (ν q.1).im|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (u, v))
        linarith
      have hbd : ε * |(ν v).im - (ν u).im| ≤ d / 2 := by
        dsimp only [ε]
        calc d / (2 * M) * |(ν v).im - (ν u).im| ≤ d / (2 * M) * M := by gcongr
          _ = d / 2 := by field_simp [hM_pos.ne']
      have hneg : -(ε * |(ν v).im - (ν u).im|) ≤ ε * ((ν v).im - (ν u).im) := by
        have := neg_abs_le ((ν v).im - (ν u).im); nlinarith
      linarith
    · simp only [ofLex_lexCoord] at hre him
      rw [hre]; nlinarith
  have hinj_im : Injective (fun v : V ↦ (ξ * ν v).im) := by
    intro u v huv; by_contra hne
    rcases lt_or_gt_of_ne (lexCoord_injective.ne (hD.1.ne hne)) with h | h
    · exact (hmono u v h).ne huv
    · exact (hmono v u h).ne huv.symm
  have hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v) := by
    rw [isPlaneStraightLineDrawing_iff] at hP ⊢
    refine ⟨⟨fun a b h ↦ hP.1.1 (mul_left_cancel₀ hξ h), fun {u v} huv w hw ↦ ?_⟩,
      fun {a b c d} hab hcd hne ⟨x, hx1, hx2⟩ ↦ ?_⟩
    · refine hP.1.2 huv w ?_
      rcases hw with ⟨s, t, hs, ht, hst, hcomb⟩
      refine ⟨s, t, hs, ht, hst, mul_left_cancel₀ hξ ?_⟩
      simp only [Complex.real_smul] at hcomb ⊢
      linear_combination hcomb
    · refine hP.2 hab hcd hne ⟨ξ⁻¹ * x, ?_, ?_⟩
      · rcases hx1 with ⟨s, t, hs, ht, hst, hcomb⟩
        refine ⟨s, t, hs, ht, hst, ?_⟩
        rw [← hcomb]; simp only [Complex.real_smul]; field_simp [hξ]
      · rcases hx2 with ⟨s, t, hs, ht, hst, hcomb⟩
        refine ⟨s, t, hs, ht, hst, ?_⟩
        rw [← hcomb]; simp only [Complex.real_smul]; field_simp [hξ]
  have htar' : totalAngularResolution G (fun v ↦ ξ * ν v) = totalAngularResolution G ν := by
    simpa [add_zero] using totalAngularResolution_comp_similarity (G := G) ν hξ 0
  exact ⟨ξ, hξ, hP', htar', hinj_im, hmono⟩

/-- If `Q` is a height-distinct CCW simple `p`-cycle in a plane drawing `(G, ν)` and `u ∉ range Q`
is adjacent to `Q i` with `(ν u).im ≠ (ν (Q i)).im`, then `polyParity (ν ∘ Q) (ν u) = true` iff
the ray `Q i → u` lies strictly CCW inside the interior sector at `Q i`. -/
theorem polyParity_eq_true_iff_sbtw_of_adj {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) {p : ℕ} {Q : Fin p → V}
    (hQ_adj : ∀ i : Fin p, G.Adj (Q i) (Q (finRotate p i)))
    (hQ_hd : IsHeightDistinctCCW (ν ∘ Q))
    {i : Fin p} {u : V} (hu : u ∉ Set.range Q) (hadj : G.Adj (Q i) u)
    (hu_im : (ν u).im ≠ (ν (Q i)).im) :
    polyParity (ν ∘ Q) (ν u) = true ↔
      sbtw ((ν (Q (finRotate p i)) - ν (Q i)).arg : Real.Angle)
        ((ν u - ν (Q i)).arg : Real.Angle)
        ((ν (Q ((finRotate p).symm i)) - ν (Q i)).arg : Real.Angle) := by
  classical
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  have hdisj : ∀ j : Fin p,
      Disjoint (openSegment ℝ (ν (Q i)) (ν u)) (segment ℝ (ν (Q j)) (ν (Q (finRotate p j)))) := by
    intro j
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx1 hx2
    have hne_e : s(Q i, u) ≠ s(Q j, Q (finRotate p j)) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hu ⟨finRotate p j, h2.symm⟩
      · exact hu ⟨j, h2.symm⟩
    have hne_qj : x ≠ ν (Q j) := fun h ↦ hD.2 hadj (Q j) (h ▸ hx1)
    have hne_qn : x ≠ ν (Q (finRotate p j)) := fun h ↦ hD.2 hadj (Q (finRotate p j)) (h ▸ hx1)
    exact (isPlaneStraightLineDrawing_iff.mp hP).2 hadj (hQ_adj j) hne_e
      ⟨x, hx1, mem_openSegment_of_mem_segment_ne hx2 hne_qj hne_qn⟩
  have hnot_on : ∀ j : Fin p, ν u ∉ segment ℝ (ν (Q j)) (ν (Q (finRotate p j))) := by
    intro j hx
    have hne1 : ν u ≠ ν (Q j) := fun h ↦ hu ⟨j, (hD.1 h).symm⟩
    have hne2 : ν u ≠ ν (Q (finRotate p j)) := fun h ↦ hu ⟨finRotate p j, (hD.1 h).symm⟩
    exact hD.2 (hQ_adj j) u (mem_openSegment_of_mem_segment_ne hx hne1 hne2)
  have hmid_eq : AffineMap.lineMap (ν (Q i)) (ν u) (1 / 2 : ℝ) =
      (1 / 2 : ℝ) • ν (Q i) + (1 / 2 : ℝ) • ν u := by
    simp only [AffineMap.lineMap_apply_module]; norm_num
  have hmid_im : (AffineMap.lineMap (ν (Q i)) (ν u) (1 / 2 : ℝ)).im ≠ (ν u).im := by
    rw [hmid_eq]; simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    intro heq; apply hu_im; linarith
  have hseg_eq : polyParity (ν ∘ Q) (AffineMap.lineMap (ν (Q i)) (ν u) (1 / 2 : ℝ)) =
      polyParity (ν ∘ Q) (ν u) := by
    refine (polyParity_eq_of_disjoint_segment
      (fun j ↦ hQ_hd.2.1.ne (finRotate_ne_self (by have := hQ_hd.1.1; omega) j).symm)
      hmid_im fun j ↦ ?_).symm
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx2 hx1
    by_cases hxu : x = ν u
    · exact hnot_on j (hxu ▸ hx2)
    · have hsub : segment ℝ (AffineMap.lineMap (ν (Q i)) (ν u) (1 / 2 : ℝ)) (ν u) ⊆
          openSegment ℝ (ν (Q i)) (ν u) ∪ {ν u} := by
        rw [hmid_eq]
        intro z hz
        rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
        by_cases ha0 : a = 0
        · right; simp [ha0, show b = 1 by linarith]
        · left
          refine ⟨a / 2, a / 2 + b, by positivity, by linarith, by linarith, ?_⟩
          module
      rcases hsub hx1 with hopen | hpt
      · exact Set.disjoint_left.mp (hdisj j) hopen hx2
      · exact hxu hpt
  rw [← hseg_eq]
  have hne_u : ν u ≠ ν (Q i) := hD.1.ne hadj.ne.symm
  have hdir1 : ((ν u - ν (Q i)).arg : Real.Angle) ≠
      ((ν (Q (finRotate p i)) - ν (Q i)).arg : Real.Angle) := by
    intro harg
    rcases mem_segment_or_of_arg_eq (hQ_hd.1.edge_vec_ne_zero i) (sub_ne_zero.mpr hne_u) harg
      with hm | hm
    · exact hnot_on i hm
    · have hne_q : ν (Q (finRotate p i)) ≠ ν (Q i) := hD.1.ne (hQ_adj i).ne.symm
      have hne_q2 : ν (Q (finRotate p i)) ≠ ν u := fun h ↦ hu ⟨finRotate p i, hD.1 h⟩
      exact hD.2 hadj (Q (finRotate p i)) (mem_openSegment_of_mem_segment_ne hm hne_q hne_q2)
  have hdir2 : ((ν u - ν (Q i)).arg : Real.Angle) ≠
      ((ν (Q ((finRotate p).symm i)) - ν (Q i)).arg : Real.Angle) := by
    intro harg
    rcases mem_segment_or_of_arg_eq (hQ_hd.1.prev_vec_ne_zero i) (sub_ne_zero.mpr hne_u) harg
      with hm | hm
    · rw [segment_symm] at hm
      have hrot : finRotate p ((finRotate p).symm i) = i := Equiv.apply_symm_apply _ _
      exact hnot_on ((finRotate p).symm i) (by rwa [hrot])
    · have hne_q : ν (Q ((finRotate p).symm i)) ≠ ν (Q i) := by
        have h := hQ_adj ((finRotate p).symm i); rw [Equiv.apply_symm_apply] at h
        exact hD.1.ne h.ne
      have hne_q2 : ν (Q ((finRotate p).symm i)) ≠ ν u := fun h ↦
        hu ⟨(finRotate p).symm i, hD.1 h⟩
      exact hD.2 hadj (Q ((finRotate p).symm i)) (mem_openSegment_of_mem_segment_ne hm hne_q hne_q2)
  have hb_im : (ν u - ν (Q i)).im ≠ 0 := by rw [Complex.sub_im]; exact sub_ne_zero.mpr hu_im
  have heq := polyParity_openSegment_eq_decide_sbtw hQ_hd i hb_im hdir1 hdir2 hdisj
    (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by constructor <;> norm_num)
  dsimp only [Function.comp_apply] at heq
  rw [heq, decide_eq_true_iff]

/-- Adding a constant angle on the left preserves `btw` on `Real.Angle`. -/
private theorem btw_angle_add_left (a b c θ : Real.Angle) :
    btw (θ + a) (θ + b) (θ + c) ↔ btw a b c := by
  induction a using Real.Angle.induction_on with | _ a =>
  induction b using Real.Angle.induction_on with | _ b =>
  induction c using Real.Angle.induction_on with | _ c =>
  induction θ using Real.Angle.induction_on with | _ t =>
  have hp := Real.two_pi_pos
  let : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨hp⟩
  change btw ((t + a : ℝ) : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
    ((t + b : ℝ) : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
    ((t + c : ℝ) : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi)) ↔
    btw (a : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
    (b : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
    (c : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
  rw [QuotientAddGroup.btw_coe_iff, QuotientAddGroup.btw_coe_iff]
  have hico (x y : ℝ) : toIcoMod hp (t + x) (t + y) = t + toIcoMod hp x y := by
    apply (toIcoMod_eq_iff hp).mpr
    have hmem := toIcoMod_mem_Ico hp x y
    obtain ⟨k, hk⟩ := (toIcoMod_eq_iff hp).mp (rfl : toIcoMod hp x y = toIcoMod hp x y) |>.2
    refine ⟨⟨by linarith [hmem.1], by linarith [hmem.2]⟩, k, ?_⟩
    rw [zsmul_eq_mul] at hk ⊢; linarith
  have hioc (x y : ℝ) : toIocMod hp (t + x) (t + y) = t + toIocMod hp x y := by
    apply (toIocMod_eq_iff hp).mpr
    have hmem := toIocMod_mem_Ioc hp x y
    obtain ⟨k, hk⟩ := (toIocMod_eq_iff hp).mp (rfl : toIocMod hp x y = toIocMod hp x y) |>.2
    refine ⟨⟨by linarith [hmem.1], by linarith [hmem.2]⟩, k, ?_⟩
    rw [zsmul_eq_mul] at hk ⊢; linarith
  rw [hico, hioc]
  constructor <;> intro h <;> linarith

/-- Multiplying nonzero complex vectors by `ξ ≠ 0` preserves strict cyclic angle order `sbtw`. -/
theorem sbtw_arg_mul_left {ξ a b c : ℂ} (hξ : ξ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    sbtw (((ξ * a).arg : ℝ) : Real.Angle) (((ξ * b).arg : ℝ) : Real.Angle)
      (((ξ * c).arg : ℝ) : Real.Angle) ↔
    sbtw ((a.arg : ℝ) : Real.Angle) ((b.arg : ℝ) : Real.Angle) ((c.arg : ℝ) : Real.Angle) := by
  let : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [Complex.arg_mul_coe_angle hξ ha, Complex.arg_mul_coe_angle hξ hb,
    Complex.arg_mul_coe_angle hξ hc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(btw_angle_add_left _ _ _ _).mp h1,
    fun h ↦ h2 ((btw_angle_add_left _ _ _ _).mpr h)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(btw_angle_add_left _ _ _ _).mpr h1,
      fun h ↦ h2 ((btw_angle_add_left _ _ _ _).mp h)⟩⟩

/-- Converting any CCW simple polygon `Q` in `(G, ν)` into a height-distinct CCW simple polygon in
`(G, fun v ↦ ξ * ν v)` using the global rotation `ξ` from `exists_global_height_rotation`. -/
theorem isHeightDistinctCCW_of_ccw_mul_left {p : ℕ} {Q : Fin p → V} {ν : V → ℂ} {ξ : ℂ}
    (hξ : ξ ≠ 0) (hccw : IsCCWSimplePolygon (ν ∘ Q))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im) :
    IsHeightDistinctCCW ((fun v ↦ ξ * ν v) ∘ Q) := by
  refine ⟨hccw.1.mul_left hξ,
    hinj_im.comp (fun a b h ↦ hccw.1.2.1 (congrArg ν h)), fun i₀ hi₀ ↦ ?_⟩
  have hlex_min : ∀ j : Fin p, lexCoord (ν (Q i₀)) ≤ lexCoord (ν (Q j)) := fun j ↦ by
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge (hi₀ j) (hmono (Q j) (Q i₀) hlt)
  have hcr := hccw.2 i₀ hlex_min
  have hns : 0 < Complex.normSq ξ := Complex.normSq_pos.mpr hξ
  simp only [Function.comp_apply]
  rw [← mul_sub, ← mul_sub, cross2D_mul_left]
  exact mul_pos hns hcr

/-- **4-Gon Interior Killer Lemma**: in a plane drawing `(G, ν)` with `TAR > 60°` and global
height-distinct rotation `ξ ≠ 0`, for any CCW simple `4`-cycle `Q`, at most ONE pair `(i, u)`
satisfies `u ∉ range Q`, `polyParity (ν' ∘ Q) (ν' u) = true`, and `G.Adj (Q i) u`. -/
theorem not_two_edges_into_ccw_four_cycle [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    {Q : Fin 4 → V} (hQ_adj : ∀ i : Fin 4, G.Adj (Q i) (Q (finRotate 4 i)))
    (hQ_ccw : IsCCWSimplePolygon (ν ∘ Q))
    (hQ_hd : IsHeightDistinctCCW ((fun v ↦ ξ * ν v) ∘ Q))
    {i₁ i₂ : Fin 4} {u₁ u₂ : V} (hne : (i₁, u₁) ≠ (i₂, u₂))
    (h1 : u₁ ∉ Set.range Q ∧
      polyParity ((fun v ↦ ξ * ν v) ∘ Q) (ξ * ν u₁) = true ∧ G.Adj (Q i₁) u₁)
    (h2 : u₂ ∉ Set.range Q ∧
      polyParity ((fun v ↦ ξ * ν v) ∘ Q) (ξ * ν u₂) = true ∧ G.Adj (Q i₂) u₂) :
    False := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let ν' : V → ℂ := fun v ↦ ξ * ν v
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  have hobs := obs_inner_degree_cycle hD ht (by omega) hQ_adj hQ_ccw
  let E : Finset (Fin 4 × V) := Finset.univ.filter fun p : Fin 4 × V ↦
    p.2 ∉ Set.range Q ∧ polyParity (ν' ∘ Q) (ν' p.2) = true ∧ G.Adj (Q p.1) p.2
  have hmem1 : (i₁, u₁) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  have hmem2 : (i₂, u₂) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
  have hge2 : 2 ≤ E.card := by
    have hsub : ({(i₁, u₁), (i₂, u₂)} : Finset (Fin 4 × V)) ⊆ E := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair : ({(i₁, u₁), (i₂, u₂)} : Finset (Fin 4 × V)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    exact hpair ▸ Finset.card_le_card hsub
  have hfib : E.card = ∑ i : Fin 4, (Finset.univ.filter fun u : V ↦
      u ∉ Set.range Q ∧ polyParity (ν' ∘ Q) (ν' u) = true ∧ G.Adj (Q i) u).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simpa only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] using hp
    · intro a _ b _ h; obtain ⟨h1', h2'⟩ := Sigma.ext_iff.mp h; exact Prod.ext h1' (eq_of_heq h2')
    · intro ⟨i, u⟩ hu; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
        true_and] at hu
      exact ⟨(i, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
  have hle_sum : ∑ i : Fin 4, (Finset.univ.filter fun u : V ↦
      u ∉ Set.range Q ∧ polyParity (ν' ∘ Q) (ν' u) = true ∧ G.Adj (Q i) u).card ≤
      ∑ i : Fin 4, innerDegree G ν Q i := by
    refine Finset.sum_le_sum fun i _ ↦ card_le_innerDegree _ fun u hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨hnot, hpar, hadj⟩ := hu
    have hu_im : (ν' u).im ≠ (ν' (Q i)).im := hinj_im.ne hadj.ne.symm
    have hsbtw' := (polyParity_eq_true_iff_sbtw_of_adj hP' hQ_adj hQ_hd hnot hadj hu_im).mp hpar
    have hne1 : ν (Q (finRotate 4 i)) - ν (Q i) ≠ 0 := hQ_ccw.1.edge_vec_ne_zero i
    have hne2 : ν u - ν (Q i) ≠ 0 := sub_ne_zero.mpr (hD.1.ne hadj.ne.symm)
    have hne3 : ν (Q ((finRotate 4).symm i)) - ν (Q i) ≠ 0 := hQ_ccw.1.prev_vec_ne_zero i
    have hsbtw : sbtw ((ν (Q (finRotate 4 i)) - ν (Q i)).arg : Real.Angle)
        ((ν u - ν (Q i)).arg : Real.Angle)
        ((ν (Q ((finRotate 4).symm i)) - ν (Q i)).arg : Real.Angle) := by
      refine (sbtw_arg_mul_left hξ hne1 hne2 hne3).mp ?_
      simpa only [ν', mul_sub] using hsbtw'
    exact ⟨hadj, fun h ↦ hnot ⟨finRotate 4 i, h.symm⟩,
      fun h ↦ hnot ⟨(finRotate 4).symm i, h.symm⟩, hsbtw⟩
  omega

private theorem finRotate4_eval :
    finRotate 4 0 = 1 ∧ finRotate 4 1 = 2 ∧ finRotate 4 2 = 3 ∧ finRotate 4 3 = 0 := by decide

private theorem finRotate5_eval :
    finRotate 5 0 = 1 ∧ finRotate 5 1 = 2 ∧ finRotate 5 2 = 3 ∧ finRotate 5 3 = 4 ∧
      finRotate 5 4 = 0 := by decide

private theorem finRotate6_eval :
    finRotate 6 0 = 1 ∧ finRotate 6 1 = 2 ∧ finRotate 6 2 = 3 ∧ finRotate 6 3 = 4 ∧
      finRotate 6 4 = 5 ∧ finRotate 6 5 = 0 := by decide

/-- General `polyParity` XOR cancellation for a `6`-gon split by an opposite chord `c 0 — c 3`
into two `4`-gons `Q₁ = ![c 0, c 1, c 2, c 3]` and `Q₂ = ![c 0, c 3, c 4, c 5]`. -/
theorem polyParity_six_chord_xor {P : Fin 6 → ℂ} {z : ℂ} :
    polyParity P z = xor (polyParity ![P 0, P 1, P 2, P 3] z)
      (polyParity ![P 0, P 3, P 4, P 5] z) := by
  classical
  have ⟨r40, r41, r42, r43⟩ := finRotate4_eval
  have ⟨r60, r61, r62, r63, r64, r65⟩ := finRotate6_eval
  rw [← Bool.add_eq_xor]
  simp only [polyParity_eq_rayParity, rayParity, polyStart_eq, polyEnd_eq,
    Fin.sum_univ_six, Fin.sum_univ_four,
    r40, r41, r42, r43, r60, r61, r62, r63, r64, r65, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    rayCrosses_reverse (P 3) (P 0) z]
  exact (by decide : ∀ a b c d e f g : Bool,
    a + b + c + d + e + f = (a + b + c + g) + (g + d + e + f)) _ _ _ _ _ _ _

/-- `polyParity` XOR cancellation for a `6`-gon split by an inner vertex `w` joined to
`c 0, c 2, c 4` into three `4`-gons `(w, c 0, c 1, c 2)`, `(w, c 2, c 3, c 4)`, and
`(w, c 4, c 5, c 0)`. -/
theorem polyParity_six_star_xor {P : Fin 6 → ℂ} {w z : ℂ} :
    polyParity P z =
      xor (polyParity ![w, P 0, P 1, P 2] z)
        (xor (polyParity ![w, P 2, P 3, P 4] z) (polyParity ![w, P 4, P 5, P 0] z)) := by
  classical
  have ⟨r40, r41, r42, r43⟩ := finRotate4_eval
  have ⟨r60, r61, r62, r63, r64, r65⟩ := finRotate6_eval
  rw [← Bool.add_eq_xor, ← Bool.add_eq_xor]
  simp only [polyParity_eq_rayParity, rayParity, polyStart_eq, polyEnd_eq,
    Fin.sum_univ_six, Fin.sum_univ_four,
    r40, r41, r42, r43, r60, r61, r62, r63, r64, r65, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    rayCrosses_reverse (P 2) w z, rayCrosses_reverse (P 4) w z, rayCrosses_reverse (P 0) w z]
  exact (by decide : ∀ a b c d e f g h k : Bool,
    a + b + c + d + e + f = (g + a + b + h) + ((h + c + d + k) + (k + e + f + g)))
    _ _ _ _ _ _ _ _ _

/-- `polyParity` XOR cancellation for a `p`-gon (`p = 6`) split by a 2-edge path `c 0 — w — c 2`
into the `4`-gon `![c 0, c 1, c 2, w]` and the `6`-gon `![c 0, w, c 2, c 3, c 4, c 5]`. -/
theorem polyParity_six_ear_xor {P : Fin 6 → ℂ} {w z : ℂ} :
    polyParity P z =
      xor (polyParity ![P 0, P 1, P 2, w] z) (polyParity ![P 0, w, P 2, P 3, P 4, P 5] z) := by
  classical
  have ⟨r40, r41, r42, r43⟩ := finRotate4_eval
  have ⟨r60, r61, r62, r63, r64, r65⟩ := finRotate6_eval
  rw [← Bool.add_eq_xor]
  simp only [polyParity_eq_rayParity, rayParity, polyStart_eq, polyEnd_eq,
    Fin.sum_univ_six, Fin.sum_univ_four,
    r40, r41, r42, r43, r60, r61, r62, r63, r64, r65, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    rayCrosses_reverse w (P 0) z, rayCrosses_reverse (P 2) w z]
  exact (by decide : ∀ a b c d e f g h : Bool,
    a + b + c + d + e + f = (a + b + h + g) + (g + h + c + d + e + f)) _ _ _ _ _ _ _ _

/-- `polyParity` XOR cancellation for a `6`-gon split by an inner `2`-path `c 0 — w — c 3`
into two `5`-gons `![c 0, c 1, c 2, c 3, w]` and `![c 0, w, c 3, c 4, c 5]`. -/
theorem polyParity_six_split_five_xor {P : Fin 6 → ℂ} {w z : ℂ} :
    polyParity P z =
      xor (polyParity ![P 0, P 1, P 2, P 3, w] z) (polyParity ![P 0, w, P 3, P 4, P 5] z) := by
  classical
  have ⟨r50, r51, r52, r53, r54⟩ := finRotate5_eval
  have ⟨r60, r61, r62, r63, r64, r65⟩ := finRotate6_eval
  rw [← Bool.add_eq_xor]
  simp only [polyParity_eq_rayParity, rayParity, polyStart_eq, polyEnd_eq,
    Fin.sum_univ_six, Fin.sum_univ_five,
    r50, r51, r52, r53, r54, r60, r61, r62, r63, r64, r65, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    rayCrosses_reverse w (P 0) z, rayCrosses_reverse (P 3) w z]
  exact (by decide : ∀ a b c d e f g h : Bool,
    a + b + c + d + e + f = (a + b + c + h + g) + (g + h + d + e + f)) _ _ _ _ _ _ _ _

/-- If `c : Fin p → V` (`p ≥ 4`) is the simple outer CCW polygon of a connected plane drawing
`(G, ν)` and every bounded face has `faceSize = 4`, then every interior vertex `v ∉ Set.range c`
has degree at least `2`. -/
theorem deg_ge_two_of_all_bounded_four [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (hp : 4 ≤ planeUnboundedCellSize G ν)
    (hinj : Injective (fun i : Fin (planeUnboundedCellSize G ν) ↦
      outerFaceVert hP hconn he i.1))
    (hfour : ∀ f : (planeRotation hP).Face, f ≠ planeOuterFace hP hconn he →
      faceSize (planeRotation hP) f = 4)
    {v : V} (hv : v ∉ Set.range (fun i : Fin (planeUnboundedCellSize G ν) ↦
      outerFaceVert hP hconn he i.1)) :
    let _ : Fintype V := Fintype.ofFinite V
    let _ : DecidableRel G.Adj := Classical.decRel _
    2 ≤ G.degree v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel _
  -- Since `G` is connected and `|V| ≥ p ≥ 4`, `v` has degree ≥ 1.
  have hdeg_pos : 1 ≤ G.degree v := by
    have hne : v ≠ outerFaceVert hP hconn he 0 := fun h ↦ hv ⟨⟨0, by omega⟩, h.symm⟩
    obtain ⟨w⟩ := hconn v (outerFaceVert hP hconn he 0)
    cases w with
    | nil => exact (hne rfl).elim
    | @cons _ b _ hvb _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset v b).mpr hvb⟩
  by_contra hlt
  have hdeg1 : G.degree v = 1 := by omega
  have hcard1 : (G.neighborFinset v).card = 1 := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨u, huN⟩ := Finset.card_eq_one.mp hcard1
  have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (huN ▸ Finset.mem_singleton_self u)
  have huniq : ∀ y : V, G.Adj v y → y = u := fun y hy ↦
    Finset.mem_singleton.mp (huN ▸ (G.mem_neighborFinset v y).mpr hy)
  obtain ⟨d, ⟨hd1, hd2⟩, _⟩ := exists_unique_dart_of_adj hvu
  let r := planeRotation hP
  -- Because `v` has degree `1`, `d` is the ONLY dart at `v`, so `r.rotate d = d`, hence
  -- `r.faceNext d.reverse = d`!
  have hd_fix : r.rotate d = d := by
    have hveq : (r.rotate d).vertex = d.vertex :=
      (r.sameCycle_iff _ _).mp (Equiv.Perm.sameCycle_apply_left.mpr .rfl)
    have hv1 : dartVert (r.rotate d) = v :=
      ((dartVert_injective_iff _ _).mpr hveq).trans hd1
    have hv2 : dartVert (r.rotate d).reverse = u := huniq _ (hv1 ▸ dart_adj (r.rotate d))
    exact dart_eq_of_vertices hveq ((dartVert_injective_iff _ _).mp (hv2.trans hd2.symm))
  have hnext_rev : r.faceNext d.reverse = d := by
    change r.rotate.symm d.reverse.reverse = d
    rw [Dart.reverse_reverse]
    exact r.rotate.symm_apply_eq.mpr hd_fix.symm
  -- The face `f = ⟦d⟧` is NOT the outer face (since `v = dartVert d ∉ range c`)!
  have hf_ne : (Quotient.mk _ d : r.Face) ≠ planeOuterFace hP hconn he := by
    intro hq
    rw [planeOuterFace_eq_mk] at hq
    obtain ⟨k, hk⟩ := (Quotient.exact hq.symm).exists_nat_pow_eq
    have hper := outerFaceDart_period hP hconn he
    let m := planeUnboundedCellSize G ν
    have hm_pos : 0 < m := by omega
    have hd_eq : d = outerFaceDart hP hconn he (k % m) := by
      rw [outerFaceDart_eq]
      dsimp only [m]
      rw [← r.faceNext.iterate_eq_pow, ← hper, Function.iterate_mod_minimalPeriod_eq,
        r.faceNext.iterate_eq_pow]
      exact hk.symm
    exact hv ⟨⟨k % m, Nat.mod_lt k hm_pos⟩, by
      change outerFaceVert hP hconn he (k % m) = v
      rw [outerFaceVert_eq, ← hd1, hd_eq]⟩
  have hf4 : Function.minimalPeriod r.faceNext d = 4 := by
    rw [← faceSize_mk_eq_minimalPeriod, hfour _ hf_ne]
  have hper4 : (r.faceNext ^ 4) d = d := by
    rw [← hf4, ← r.faceNext.iterate_eq_pow]; exact Function.isPeriodicPt_minimalPeriod _ _
  -- Walk the 4 darts of `f`: `d₀ = d = (v, u)`, `d₁ = faceNext d`, `d₂ = faceNext d₁`,
  -- `d₃ = faceNext d₂ = d.reverse` (because `faceNext d.reverse = d` and `faceNext` is injective!).
  let d₁ := r.faceNext d
  let d₂ := r.faceNext d₁
  let d₃ := r.faceNext d₂
  have hd3_next : r.faceNext d₃ = d := by
    simpa [d₁, d₂, d₃, pow_succ', Equiv.Perm.mul_apply] using hper4
  have hd3_eq : d₃ = d.reverse := r.faceNext.injective (hd3_next.trans hnext_rev.symm)
  -- Check vertices of `d₁, d₂`: `dartVert d₁ = u`, `dartVert d₂.reverse = dartVert d₃ = u`!
  -- So `d₂ = d₁.reverse`!
  have hv_d1 : dartVert d₁ = u :=
    ((dartVert_injective_iff _ _).mpr (faceNext_vertex_eq r d)).trans hd2
  have hv_d2 : dartVert d₂ = dartVert d₁.reverse :=
    (dartVert_injective_iff _ _).mpr (faceNext_vertex_eq r d₁)
  have hv_d2r : dartVert d₂.reverse = u := by
    have h := (dartVert_injective_iff _ _).mpr (faceNext_vertex_eq r d₂)
    have h' : dartVert d₃ = u := by rw [hd3_eq]; exact hd2
    exact h.symm.trans h'
  have hd2_eq : d₂ = d₁.reverse := dart_eq_of_vertices
    ((dartVert_injective_iff _ _).mp hv_d2)
    ((dartVert_injective_iff _ _).mp (by rw [Dart.reverse_reverse]; exact hv_d2r.trans hv_d1.symm))
  -- Now `f` ONLY visits `{v, u, dartVert d₁.reverse}` (3 vertices), and the rotation at `v`, `u`,
  -- `dartVert d₁.reverse` closes up inside `{v, u, dartVert d₁.reverse}`! So `|V| = 3`,
  -- contradicting `|V| ≥ p ≥ 4`!!
  have hcardV_eq : Nat.card V = 3 := by
    have hne_d0_d2 : d ≠ (r.faceNext ^ 2) d := by
      intro heq
      have h0 : (r.faceNext^[0]) d = (r.faceNext^[2]) d := by
        rw [r.faceNext.iterate_eq_pow, r.faceNext.iterate_eq_pow, pow_zero]; exact heq
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
        (by rw [hf4]; omega) (by rw [hf4]; omega)).mp h0
      omega
    -- `d₁ = faceNext d`, `d₃ = d.reverse`, `d₂ = d₁.reverse`: so `r.rotate` fixes `d` and
    -- `d₁.reverse`, and swaps `d.reverse ↔ d₁`!
    have hfix_d1r : r.rotate d₁.reverse = d₁.reverse := by
      have : r.faceNext d₁ = d₁.reverse := hd2_eq
      exact (r.rotate.symm_apply_eq.mp this).symm
    have hrot_dr : r.rotate d.reverse = d₁ := by
      have : r.faceNext d = d₁ := rfl
      change r.rotate.symm d.reverse = d₁ at this
      -- Wait: `r.faceNext d₂ = d₃ = d.reverse` gives `r.rotate.symm d₁ = d.reverse`, i.e.,
      -- `r.rotate d.reverse = d₁`!
      have h23 : r.faceNext d₂ = d.reverse := hd3_eq
      change r.rotate.symm d₂.reverse = d.reverse at h23
      rw [hd2_eq, Dart.reverse_reverse] at h23
      exact (r.rotate.symm_apply_eq.mp h23).symm
    have hrot_d1 : r.rotate d₁ = d.reverse := by
      have : r.faceNext d = d₁ := rfl
      change r.rotate.symm d.reverse = d₁ at this
      exact (r.rotate.symm_apply_eq.mp this).symm
    have hpow_fix : ∀ {x : Dart (planeListedGraph G)}, r.rotate x = x →
        ∀ k : ℤ, (r.rotate ^ k) x = x := by
      intro x hfx k
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih => rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hfx]
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by ring, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ih]
        exact r.rotate.symm_apply_eq.mpr hfx.symm
    have hpow_swap : ∀ k : ℤ, (r.rotate ^ k) d.reverse = d.reverse ∨
        (r.rotate ^ k) d.reverse = d₁ := by
      intro k
      induction k using Int.induction_on with
      | zero => left; simp
      | succ n ih =>
        rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr hrot_dr
        · exact Or.inl hrot_d1
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by ring, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr (r.rotate.symm_apply_eq.mpr hrot_d1.symm)
        · exact Or.inl (r.rotate.symm_apply_eq.mpr hrot_dr.symm)
    set w := dartVert d₁.reverse
    have hnb_w : ∀ y : V, G.Adj w y → y = u := by
      intro y hy
      obtain ⟨e, ⟨he1, he2⟩, _⟩ := exists_unique_dart_of_adj hy
      obtain ⟨k, hk⟩ := (r.sameCycle_iff d₁.reverse e).mpr
        ((dartVert_injective_iff _ _).mp he1.symm)
      have heq : d₁.reverse = e := (hpow_fix hfix_d1r k).symm.trans hk
      rw [← he2, ← heq, Dart.reverse_reverse, hv_d1]
    have hnb_u : ∀ y : V, G.Adj u y → y = v ∨ y = w := by
      intro y hy
      obtain ⟨e, ⟨he1, he2⟩, _⟩ := exists_unique_dart_of_adj hy
      obtain ⟨k, hk⟩ := (r.sameCycle_iff d.reverse e).mpr
        ((dartVert_injective_iff _ _).mp (hd2.trans he1.symm))
      rcases hpow_swap k with h | h
      · left; rw [← he2, ← hk, h, Dart.reverse_reverse, hd1]
      · right; rw [← he2, ← hk, h]
    have hall : ∀ x : V, x = u ∨ x = v ∨ x = w := by
      intro x
      obtain ⟨wk⟩ := hconn u x
      have hwalk : ∀ {a b : V} (_ : G.Walk a b), (a = u ∨ a = v ∨ a = w) →
          (b = u ∨ b = v ∨ b = w) := by
        intro a b wk
        induction wk with
        | nil => exact id
        | @cons a b c hab _ ih =>
          rintro (rfl | rfl | rfl)
          · rcases hnb_u b hab with rfl | rfl
            · exact ih (Or.inr (Or.inl rfl))
            · exact ih (Or.inr (Or.inr rfl))
          · exact ih (Or.inl (huniq b hab))
          · exact ih (Or.inl (hnb_w b hab))
      exact hwalk wk (Or.inl rfl)
    have hle3 : Nat.card V ≤ 3 := by
      rw [Nat.card_eq_fintype_card]
      have hsub : (Finset.univ : Finset V) ⊆ {u, v, w} := fun x _ ↦ by
        rcases hall x with rfl | rfl | rfl <;> simp
      calc Fintype.card V = (Finset.univ : Finset V).card := rfl
        _ ≤ ({u, v, w} : Finset V).card := Finset.card_le_card hsub
        _ ≤ 3 := by
          exact (Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    have hge4 : 4 ≤ Nat.card V := by
      rw [Nat.card_eq_fintype_card]
      have hcard_img : (Finset.univ.image (fun i : Fin (planeUnboundedCellSize G ν) ↦
          outerFaceVert hP hconn he i.1)).card = planeUnboundedCellSize G ν := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_univ (Finset.univ.image (fun i : Fin (planeUnboundedCellSize G ν) ↦
        outerFaceVert hP hconn he i.1))
      omega
    omega
  have hge4 : 4 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    have hcard_img : (Finset.univ.image (fun i : Fin (planeUnboundedCellSize G ν) ↦
        outerFaceVert hP hconn he i.1)).card = planeUnboundedCellSize G ν := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_univ (Finset.univ.image (fun i : Fin (planeUnboundedCellSize G ν) ↦
      outerFaceVert hP hconn he i.1))
    omega
  omega

end SimpleCycleSeparation

end Papers.arxiv_1908_06504


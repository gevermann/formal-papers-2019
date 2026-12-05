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

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ConnectedEuler
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Converse
public import Papers.arxiv_1908_06504.Planarization

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Prod.Lex.Basic

/-!
# Rotation System Bridge and Euler's Formula for Plane Straight-Line Drawings

Connects finite plane straight-line drawings `IsPlaneStraightLineDrawing G ν` to `CslibFrontier`'s
`PolygonalDrawing` and `RotationSystem` infrastructure, yielding Euler's formula `V + F = E + 2`,
exact combinatorial face-orbit lengths, and isomorphism invariance of the unbounded cell size.

## Main definitions

- `planeListedGraph`: canonical `Cslib.Complexity.Graph` representation of a finite `SimpleGraph`.
- `planePolygonalDrawing`: 1-segment-per-edge `PolygonalDrawing` of a straight-line drawing.
- `planeRotation`: literal clockwise `RotationSystem` induced by a plane straight-line drawing.
- `faceSize`: length (dart count) of a face orbit in a rotation system.
- `planeOuterFace`, `planeUnboundedCellSize`, `unboundedCellSize`: the unbounded cell face orbit
  (at the lexicographically leftmost vertex) and its boundary size `k`.

## Main results

- `planePolygonalDrawing_isEmbedding`: every plane straight-line drawing yields a genuine
  `PolygonalDrawing.IsEmbedding`.
- `plane_euler_formula`: `|V| + |F| = |E| + 2` for connected plane drawings with at least one edge.
- `plane_face_excess_identity`: exact Euler-handshaking identity
  `2m + k + 4 + ∑_{f ≠ outer} (size(f) - 4) = 4n` for connected plane drawings with `TAR > 60°`.
- `unboundedCellSize_eq_planeUnboundedCellSize`: `unboundedCellSize` agrees with
  `planeUnboundedCellSize` on plane drawings.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open Cslib.Complexity Cslib.Complexity.Graph Cslib.Polygonal
open scoped Real

section ListedGraphConstruction

variable {V : Type*}

/-- Canonical enumeration of a finite vertex type `V ≃ Fin (Nat.card V)`. -/
noncomputable def planeVertEquiv (V : Type*) [Finite V] : V ≃ Fin (Nat.card V) :=
  Finite.equivFin V

/-- Canonical list of oriented edge pairs `(i, j)` with `i < j` representing all undirected edges
of a finite simple graph `G`. -/
noncomputable def planeEdgePairs [Finite V] (G : SimpleGraph V) : List (ℕ × ℕ) := by
  classical
  let n := Nat.card V
  let eV := planeVertEquiv V
  exact (List.finRange n).flatMap fun i ↦
    (List.finRange n).filterMap fun j ↦
      if i.1 < j.1 ∧ G.Adj (eV.symm i) (eV.symm j) then some (i.1, j.1) else none

/-- Canonical `Cslib.Complexity.Graph` representation of a finite simple graph `G`. -/
noncomputable def planeListedGraph [Finite V] (G : SimpleGraph V) : Cslib.Complexity.Graph :=
  ⟨(List.finRange (Nat.card V)).map Fin.val, planeEdgePairs G⟩

theorem mem_planeListedGraph_vertices_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    k ∈ (planeListedGraph G).vertices ↔ k < Nat.card V := by
  simp only [planeListedGraph, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact i.2
  · intro hk; exact ⟨⟨k, hk⟩, rfl⟩

theorem mem_planeEdgePairs_iff [Finite V] (G : SimpleGraph V) (a b : ℕ) :
    (a, b) ∈ planeEdgePairs G ↔
      ∃ (ha : a < Nat.card V) (hb : b < Nat.card V),
        a < b ∧ G.Adj ((planeVertEquiv V).symm ⟨a, ha⟩) ((planeVertEquiv V).symm ⟨b, hb⟩) := by
  classical
  simp only [planeEdgePairs, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, hij⟩
    split_ifs at hij with h
    · cases hij; exact ⟨i.2, j.2, h.1, h.2⟩
  · rintro ⟨ha, hb, hab, hadj⟩
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
    simp [hab, hadj]

theorem planeEdgePairs_nodup [Finite V] (G : SimpleGraph V) :
    (planeEdgePairs G).Nodup := by
  classical
  unfold planeEdgePairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · refine (List.nodup_finRange (Nat.card V)).filterMap ?_
    intro j₁ j₂ p h1 h2
    split_ifs at h1 with c1 <;> split_ifs at h2 with c2
    · simp only [Option.mem_def, Option.some.injEq] at h1 h2
      exact Fin.ext (Prod.mk.inj (h1.trans h2.symm)).2
    · simp at h2
    · simp at h1
    · simp at h1
  · refine (List.nodup_finRange (Nat.card V)).imp ?_
    intro i₁ i₂ hne
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro p h1 h2
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at h1 h2
    obtain ⟨j₁, hj₁⟩ := h1
    obtain ⟨j₂, hj₂⟩ := h2
    split_ifs at hj₁ with c1; split_ifs at hj₂ with c2
    have hfst : i₁.1 = i₂.1 :=
      (Prod.mk.inj (Option.some.inj (hj₁.trans hj₂.symm))).1
    exact hne (Fin.ext hfst)

theorem planeListedGraph_endpoints_declared [Finite V] (G : SimpleGraph V) :
    ∀ v ∈ (planeListedGraph G).incidenceVertices, v ∈ (planeListedGraph G).vertices := by
  intro v hv
  simp only [Graph.incidenceVertices, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hv
  obtain ⟨⟨a, b⟩, hab, hveq⟩ := hv
  obtain ⟨ha, hb, _, _⟩ := (mem_planeEdgePairs_iff G a b).mp hab
  rcases hveq with h | h
  · rw [h]; exact (mem_planeListedGraph_vertices_iff G a).mpr ha
  · rw [h]; exact (mem_planeListedGraph_vertices_iff G b).mpr hb

theorem planeListedGraph_vertices_card [Finite V] (G : SimpleGraph V) :
    (planeListedGraph G).vertices.toFinset.card = Nat.card V := by
  have hnodup : ((List.finRange (Nat.card V)).map Fin.val).Nodup :=
    (List.nodup_finRange _).map Fin.val_injective
  rw [planeListedGraph, List.toFinset_card_of_nodup hnodup, List.length_map, List.length_finRange]

theorem planeListedGraph_edges_length [Finite V] (G : SimpleGraph V) :
    (planeListedGraph G).edges.length = G.edgeSet.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [planeListedGraph, ← List.toFinset_card_of_nodup (planeEdgePairs_nodup G),
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  let eV := planeVertEquiv V
  refine Finset.card_bij
    (fun (p : ℕ × ℕ) hp ↦
      let h := (mem_planeEdgePairs_iff G p.1 p.2).mp (List.mem_toFinset.mp hp)
      s(eV.symm ⟨p.1, h.1⟩, eV.symm ⟨p.2, h.2.1⟩)) ?_ ?_ ?_
  · intro p hp
    have h := (mem_planeEdgePairs_iff G p.1 p.2).mp (List.mem_toFinset.mp hp)
    exact SimpleGraph.mem_edgeFinset.mpr h.2.2.2
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (mem_planeEdgePairs_iff G p₁.1 p₁.2).mp (List.mem_toFinset.mp hp₁)
    have h2 := (mem_planeEdgePairs_iff G p₂.1 p₂.2).mp (List.mem_toFinset.mp hp₂)
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (congrArg Fin.val (eV.symm.injective ha))
        (congrArg Fin.val (eV.symm.injective hb))
    · have ha' := congrArg Fin.val (eV.symm.injective ha)
      have hb' := congrArg Fin.val (eV.symm.injective hb)
      dsimp only at ha' hb'
      omega
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have hne : (eV u).1 ≠ (eV v).1 := fun h ↦ huv.ne (eV.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨((eV u).1, (eV v).1), List.mem_toFinset.mpr
        ((mem_planeEdgePairs_iff G _ _).mpr ⟨(eV u).2, (eV v).2, hlt, by simpa [eV] using huv⟩), ?_⟩
      simp [eV]
    · refine ⟨((eV v).1, (eV u).1), List.mem_toFinset.mpr
        ((mem_planeEdgePairs_iff G _ _).mpr
          ⟨(eV v).2, (eV u).2, hgt, by simpa [eV] using huv.symm⟩), ?_⟩
      simp [eV, Sym2.eq_swap]

/-- Vertex-index lookup back into `V` for any vertex index `< Nat.card V`. -/
noncomputable def planeVertOfNat [Finite V] {k : ℕ} (hk : k < Nat.card V) : V :=
  (planeVertEquiv V).symm ⟨k, hk⟩

/-- Every dart of `planeListedGraph G` has its endpoint `< Nat.card V`. -/
theorem dart_vertex_lt [Finite V] (G : SimpleGraph V) (d : Dart (planeListedGraph G)) :
    d.vertex < Nat.card V := by
  rcases d with ⟨e, b⟩
  have hm : Dart.vertex (G := planeListedGraph G) (e, b) ∈
      (planeListedGraph G).incidenceVertices := by
    simp only [Graph.incidenceVertices, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨(planeListedGraph G).edges[e], List.getElem_mem _, ?_⟩
    rw [Dart.edge_eq_vertices]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact (mem_planeListedGraph_vertices_iff G _).mp
    (planeListedGraph_endpoints_declared G _ hm)

/-- Underlying vertex in `V` of a dart in `planeListedGraph G`. -/
noncomputable def dartVert [Finite V] {G : SimpleGraph V} (d : Dart (planeListedGraph G)) : V :=
  planeVertOfNat (dart_vertex_lt G d)

theorem dartVert_injective_iff [Finite V] {G : SimpleGraph V}
    (d₁ d₂ : Dart (planeListedGraph G)) :
    dartVert d₁ = dartVert d₂ ↔ d₁.vertex = d₂.vertex := by
  simp only [dartVert, planeVertOfNat]
  constructor
  · intro h; exact congrArg Fin.val ((planeVertEquiv V).symm.injective h)
  · intro h; congr 1; exact Fin.ext h

theorem dart_edge_spec [Finite V] (G : SimpleGraph V) (e : Fin (planeListedGraph G).edges.length) :
    Dart.vertex (G := planeListedGraph G) (e, false) <
      Dart.vertex (G := planeListedGraph G) (e, true) ∧
      G.Adj (dartVert (G := G) (e, false)) (dartVert (G := G) (e, true)) := by
  have hmem : (planeListedGraph G).edges[e] ∈ planeEdgePairs G := List.getElem_mem _
  rw [Dart.edge_eq_vertices] at hmem
  obtain ⟨_, _, hlt, hadj⟩ := (mem_planeEdgePairs_iff G _ _).mp hmem
  exact ⟨hlt, hadj⟩

theorem dart_adj [Finite V] {G : SimpleGraph V} (d : Dart (planeListedGraph G)) :
    G.Adj (dartVert d) (dartVert d.reverse) := by
  rcases d with ⟨e, b⟩
  have h := (dart_edge_spec G e).2
  cases b
  · exact h
  · exact h.symm

theorem dart_reverse_vertex_ne [Finite V] {G : SimpleGraph V} (d : Dart (planeListedGraph G)) :
    d.vertex ≠ d.reverse.vertex := fun h ↦
  (dart_adj d).ne ((dartVert_injective_iff d d.reverse).mpr h)

/-- Simplicity of `planeListedGraph G`: two darts with the same ordered endpoints coincide. -/
theorem dart_eq_of_vertices [Finite V] {G : SimpleGraph V}
    {d₁ d₂ : Dart (planeListedGraph G)}
    (h1 : d₁.vertex = d₂.vertex) (h2 : d₁.reverse.vertex = d₂.reverse.vertex) :
    d₁ = d₂ := by
  rcases d₁ with ⟨e₁, b₁⟩
  rcases d₂ with ⟨e₂, b₂⟩
  have hlt1 := (dart_edge_spec G e₁).1
  have hlt2 := (dart_edge_spec G e₂).1
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> simp only [Dart.reverse, Bool.not_false, Bool.not_true] at h1 h2
    · rfl
    · omega
    · omega
    · rfl
  subst hb
  have hedges : (planeListedGraph G).edges[e₁] = (planeListedGraph G).edges[e₂] := by
    rw [Dart.edge_eq_vertices, Dart.edge_eq_vertices]
    cases b₁
    · exact Prod.ext h1 h2
    · exact Prod.ext h2 h1
  have he : e₁ = e₂ := (List.nodup_iff_injective_getElem.mp (planeEdgePairs_nodup G)) hedges
  subst he; rfl

/-- Graph isomorphism between `(planeListedGraph G).induced` and `G`. -/
noncomputable def planeListedGraph_induced_iso [Finite V] (G : SimpleGraph V) :
    (planeListedGraph G).induced ≃g G where
  toFun x := (planeVertEquiv V).symm ⟨x.1, (mem_planeListedGraph_vertices_iff G x.1).mp x.2⟩
  invFun v := ⟨((planeVertEquiv V) v).1,
    (mem_planeListedGraph_vertices_iff G _).mpr ((planeVertEquiv V) v).2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv v := by simp
  map_rel_iff' := by
    intro x y
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    have hx := (mem_planeListedGraph_vertices_iff G x.1).mp x.2
    have hy := (mem_planeListedGraph_vertices_iff G y.1).mp y.2
    constructor
    · intro hadj
      have hne : x.1 ≠ y.1 := fun h ↦
        hadj.ne (congrArg (planeVertEquiv V).symm (Fin.ext h))
      refine ⟨hne, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; exact (mem_planeEdgePairs_iff G x.1 y.1).mpr ⟨hx, hy, hlt, hadj⟩
      · right; exact (mem_planeEdgePairs_iff G y.1 x.1).mpr ⟨hy, hx, hgt, hadj.symm⟩
    · rintro ⟨_, hmem | hmem⟩
      · exact ((mem_planeEdgePairs_iff G x.1 y.1).mp hmem).2.2.2
      · exact ((mem_planeEdgePairs_iff G y.1 x.1).mp hmem).2.2.2.symm

/-- Every ordered adjacent pair `(u, v)` of `G` corresponds to a unique dart of
`planeListedGraph G`. -/
theorem exists_unique_dart_of_adj [Finite V] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    ∃! d : Dart (planeListedGraph G), dartVert d = u ∧ dartVert d.reverse = v := by
  let iso := planeListedGraph_induced_iso G
  have hadj_l : (planeListedGraph G).toSimpleGraph.Adj (iso.symm u).1 (iso.symm v).1 :=
    (iso.symm.map_rel_iff).mpr huv
  rw [Graph.toSimpleGraph_adj] at hadj_l
  have hex : ∃ d : Dart (planeListedGraph G), dartVert d = u ∧ dartVert d.reverse = v := by
    obtain ⟨_, hmem | hmem⟩ := hadj_l
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨(⟨i, hi⟩, false), ?_, ?_⟩
      · have hv := (congrArg Prod.fst
          (Dart.edge_eq_vertices (G := planeListedGraph G) ⟨i, hi⟩)).symm.trans
            (congrArg Prod.fst hget)
        simp only [dartVert, planeVertOfNat]
        have : (⟨_, dart_vertex_lt G (⟨i, hi⟩, false)⟩ : Fin (Nat.card V)) = planeVertEquiv V u :=
          Fin.ext (by simpa [iso, planeListedGraph_induced_iso] using hv)
        rw [this, Equiv.symm_apply_apply]
      · have hv := (congrArg Prod.snd
          (Dart.edge_eq_vertices (G := planeListedGraph G) ⟨i, hi⟩)).symm.trans
            (congrArg Prod.snd hget)
        simp only [dartVert, planeVertOfNat, Dart.reverse, Bool.not_false]
        have : (⟨_, dart_vertex_lt G (⟨i, hi⟩, true)⟩ : Fin (Nat.card V)) = planeVertEquiv V v :=
          Fin.ext (by simpa [iso, planeListedGraph_induced_iso] using hv)
        rw [this, Equiv.symm_apply_apply]
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨(⟨i, hi⟩, true), ?_, ?_⟩
      · have hv := (congrArg Prod.snd
          (Dart.edge_eq_vertices (G := planeListedGraph G) ⟨i, hi⟩)).symm.trans
            (congrArg Prod.snd hget)
        simp only [dartVert, planeVertOfNat]
        have : (⟨_, dart_vertex_lt G (⟨i, hi⟩, true)⟩ : Fin (Nat.card V)) = planeVertEquiv V u :=
          Fin.ext (by simpa [iso, planeListedGraph_induced_iso] using hv)
        rw [this, Equiv.symm_apply_apply]
      · have hv := (congrArg Prod.fst
          (Dart.edge_eq_vertices (G := planeListedGraph G) ⟨i, hi⟩)).symm.trans
            (congrArg Prod.fst hget)
        simp only [dartVert, planeVertOfNat, Dart.reverse, Bool.not_true]
        have : (⟨_, dart_vertex_lt G (⟨i, hi⟩, false)⟩ : Fin (Nat.card V)) = planeVertEquiv V v :=
          Fin.ext (by simpa [iso, planeListedGraph_induced_iso] using hv)
        rw [this, Equiv.symm_apply_apply]
  obtain ⟨d, hd⟩ := hex
  refine ⟨d, hd, fun d' hd' ↦ dart_eq_of_vertices
    ((dartVert_injective_iff d' d).mp (hd'.1.trans hd.1.symm))
    ((dartVert_injective_iff d'.reverse d.reverse).mp (hd'.2.trans hd.2.symm))⟩

theorem planeListedGraph_sameComponent [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    ∀ u ∈ (planeListedGraph G).vertices, ∀ v ∈ (planeListedGraph G).vertices,
      RotationCertificate.SameComponent (planeListedGraph G) u v := by
  intro u hu v hv
  refine ⟨hu, hv, ?_⟩
  let iso := planeListedGraph_induced_iso G
  have hr : (planeListedGraph G).induced.Reachable
      (iso.symm (iso ⟨u, hu⟩)) (iso.symm (iso ⟨v, hv⟩)) :=
    (hconn (iso ⟨u, hu⟩) (iso ⟨v, hv⟩)).map iso.symm.toHom
  simpa [iso] using hr

end ListedGraphConstruction

section PolygonalBridge

variable {V : Type*}

/-- Straight-line 1-segment `PolygonalDrawing` of `(G, ν)` on `planeListedGraph G`. -/
noncomputable def planePolygonalDrawing [Finite V] (G : SimpleGraph V) (ν : V → ℂ) :
    PolygonalDrawing (planeListedGraph G) where
  vertex k := if hk : k < Nat.card V then ν (planeVertOfNat hk) else 0
  route e :=
    { bends := 0
      point := fun k ↦
        if k.1 = 0 then
          if hk : ((planeListedGraph G).edges[e]).1 < Nat.card V then
            ν (planeVertOfNat hk) else 0
        else
          if hk : ((planeListedGraph G).edges[e]).2 < Nat.card V then
            ν (planeVertOfNat hk) else 0 }
  endpoint_eq := by
    intro e b
    have he := Dart.edge_eq_vertices (G := planeListedGraph G) e
    cases b
    · simp only [Route.endpoint, Bool.false_eq_true, ↓reduceIte, Route.start, Fin.val_zero]
      rw [he]
    · simp only [Route.endpoint, ↓reduceIte, Route.finish, Route.segments, Fin.val_last,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rw [he]

theorem planePolygonalDrawing_vertex [Finite V] (G : SimpleGraph V) (ν : V → ℂ)
    {k : ℕ} (hk : k < Nat.card V) :
    (planePolygonalDrawing G ν).vertex k = ν (planeVertOfNat hk) := by
  simp [planePolygonalDrawing, hk]

theorem planePolygonalDrawing_eval [Finite V] (G : SimpleGraph V) (ν : V → ℂ)
    (e : Fin (planeListedGraph G).edges.length)
    (i : Fin ((planePolygonalDrawing G ν).route e).segments) (t : ℝ) :
    ((planePolygonalDrawing G ν).route e).eval i t =
      AffineMap.lineMap (ν (dartVert (G := G) (e, false)))
        (ν (dartVert (G := G) (e, true))) t := by
  have hi0 : i = 0 := Fin.eq_zero i
  subst hi0
  have h0 := dart_vertex_lt G (e, false)
  have h1 := dart_vertex_lt G (e, true)
  have he := Dart.edge_eq_vertices (G := planeListedGraph G) e
  change AffineMap.lineMap
    (if (0 : ℕ) = 0 then
      if hk : ((planeListedGraph G).edges[e]).1 < Nat.card V then ν (planeVertOfNat hk) else 0
    else
      if hk : ((planeListedGraph G).edges[e]).2 < Nat.card V then ν (planeVertOfNat hk) else 0)
    (if (1 : ℕ) = 0 then
      if hk : ((planeListedGraph G).edges[e]).1 < Nat.card V then ν (planeVertOfNat hk) else 0
    else
      if hk : ((planeListedGraph G).edges[e]).2 < Nat.card V then ν (planeVertOfNat hk) else 0)
    t = _
  simp only [↓reduceIte, one_ne_zero, he, h0, h1, ↓reduceDIte, dartVert]

theorem planePolygonalDrawing_germ [Finite V] (G : SimpleGraph V) (ν : V → ℂ)
    (d : Dart (planeListedGraph G)) :
    (planePolygonalDrawing G ν).germ d = ν (dartVert d.reverse) - ν (dartVert d) := by
  rcases d with ⟨e, b⟩
  have h0 := dart_vertex_lt G (e, false)
  have h1 := dart_vertex_lt G (e, true)
  have he := Dart.edge_eq_vertices (G := planeListedGraph G) e
  cases b
  · change (if (1 : ℕ) = 0 then
        if hk : ((planeListedGraph G).edges[e]).1 < Nat.card V then ν (planeVertOfNat hk) else 0
      else
        if hk : ((planeListedGraph G).edges[e]).2 < Nat.card V then ν (planeVertOfNat hk) else 0) -
      (if (0 : ℕ) = 0 then
        if hk : ((planeListedGraph G).edges[e]).1 < Nat.card V then ν (planeVertOfNat hk) else 0
      else
        if hk : ((planeListedGraph G).edges[e]).2 < Nat.card V then ν (planeVertOfNat hk)
        else 0) = _
    simp only [one_ne_zero, ↓reduceIte, he, h0, h1, ↓reduceDIte, dartVert, Dart.reverse,
      Bool.not_false]
  · change (if (0 : ℕ) = 0 then
        if hk : ((planeListedGraph G).edges[e]).1 < Nat.card V then ν (planeVertOfNat hk) else 0
      else
        if hk : ((planeListedGraph G).edges[e]).2 < Nat.card V then ν (planeVertOfNat hk) else 0) -
      (if (1 : ℕ) = 0 then
        if hk : ((planeListedGraph G).edges[e]).1 < Nat.card V then ν (planeVertOfNat hk) else 0
      else
        if hk : ((planeListedGraph G).edges[e]).2 < Nat.card V then ν (planeVertOfNat hk)
        else 0) = _
    simp only [one_ne_zero, ↓reduceIte, he, h0, h1, ↓reduceDIte, dartVert, Dart.reverse,
      Bool.not_true]

/-- Every finite plane straight-line drawing yields a genuine `PolygonalDrawing.IsEmbedding`. -/
theorem planePolygonalDrawing_isEmbedding [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) :
    (planePolygonalDrawing G ν).IsEmbedding := by
  rw [isPlaneStraightLineDrawing_iff] at hP
  have hD := hP.1
  have hnc := hP.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- vertices_injective
    intro a ha b hb hab
    have ha' := (mem_planeListedGraph_vertices_iff G a).mp ha
    have hb' := (mem_planeListedGraph_vertices_iff G b).mp hb
    rw [planePolygonalDrawing_vertex G ν ha', planePolygonalDrawing_vertex G ν hb'] at hab
    exact congrArg Fin.val ((planeVertEquiv V).symm.injective (hD.1 hab))
  · -- simple
    intro e i j s t _ _ heval
    have hi0 : i = 0 := Fin.eq_zero i
    have hj0 : j = 0 := Fin.eq_zero j
    subst hi0 hj0
    left
    rw [planePolygonalDrawing_eval, planePolygonalDrawing_eval] at heval
    have hne : ν (dartVert (G := G) (e, false)) ≠ ν (dartVert (G := G) (e, true)) :=
      hD.1.ne (dart_edge_spec G e).2.ne
    have hst : s = t := lineMap_injective_of_ne hne heval
    simp [Route.position, hst]
  · -- vertex_contacts
    intro e i t ht v hv heval
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    have hv' := (mem_planeListedGraph_vertices_iff G v).mp hv
    rw [planePolygonalDrawing_eval, planePolygonalDrawing_vertex G ν hv'] at heval
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · refine ⟨false, by simp [Route.AtEnd, Route.position], ?_⟩
      simp only [AffineMap.lineMap_apply_zero] at heval
      exact congrArg Fin.val ((planeVertEquiv V).symm.injective (hD.1 heval))
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · refine ⟨true, by simp [Route.AtEnd, Route.position, Route.segments,
          planePolygonalDrawing], ?_⟩
        simp only [AffineMap.lineMap_apply_one] at heval
        exact congrArg Fin.val ((planeVertEquiv V).symm.injective (hD.1 heval))
      · exfalso
        exact hD.2 (dart_edge_spec G e).2 (planeVertOfNat hv')
          (by rw [openSegment_eq_image_lineMap]; exact ⟨t, ⟨ht0, ht1⟩, heval⟩)
  · -- edge_contacts
    intro e f hef i j s t hs ht heval
    have hi0 : i = 0 := Fin.eq_zero i
    have hj0 : j = 0 := Fin.eq_zero j
    subst hi0 hj0
    rw [planePolygonalDrawing_eval, planePolygonalDrawing_eval] at heval
    have hadj_e := (dart_edge_spec G e).2
    have hadj_f := (dart_edge_spec G f).2
    have hsym_ne : s(dartVert (G := G) (e, false), dartVert (G := G) (e, true)) ≠
        s(dartVert (G := G) (f, false), dartVert (G := G) (f, true)) := by
      intro hsym
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hef (congrArg Prod.fst (dart_eq_of_vertices
          ((dartVert_injective_iff (e, false) (f, false)).mp h1)
          ((dartVert_injective_iff (e, true) (f, true)).mp h2)))
      · have h1' := (dartVert_injective_iff (e, false) (f, true)).mp h1
        have h2' := (dartVert_injective_iff (e, true) (f, false)).mp h2
        have hlte := (dart_edge_spec G e).1
        have hltf := (dart_edge_spec G f).1
        omega
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp only [AffineMap.lineMap_apply_zero] at heval
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp only [AffineMap.lineMap_apply_zero] at heval
        refine ⟨false, false, by simp [Route.AtEnd, Route.position],
          by simp [Route.AtEnd, Route.position], ?_⟩
        exact (dartVert_injective_iff (e, false) (f, false)).mp (hD.1 heval)
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · simp only [AffineMap.lineMap_apply_one] at heval
          refine ⟨false, true, by simp [Route.AtEnd, Route.position],
            by simp [Route.AtEnd, Route.position, Route.segments, planePolygonalDrawing], ?_⟩
          exact (dartVert_injective_iff (e, false) (f, true)).mp (hD.1 heval)
        · exfalso
          exact hD.2 hadj_f (dartVert (G := G) (e, false))
            (by rw [openSegment_eq_image_lineMap]; exact ⟨t, ⟨ht0, ht1⟩, heval.symm⟩)
    · rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · simp only [AffineMap.lineMap_apply_one] at heval
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp only [AffineMap.lineMap_apply_zero] at heval
          refine ⟨true, false,
            by simp [Route.AtEnd, Route.position, Route.segments, planePolygonalDrawing],
            by simp [Route.AtEnd, Route.position], ?_⟩
          exact (dartVert_injective_iff (e, true) (f, false)).mp (hD.1 heval)
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · simp only [AffineMap.lineMap_apply_one] at heval
            refine ⟨true, true,
              by simp [Route.AtEnd, Route.position, Route.segments, planePolygonalDrawing],
              by simp [Route.AtEnd, Route.position, Route.segments, planePolygonalDrawing], ?_⟩
            exact (dartVert_injective_iff (e, true) (f, true)).mp (hD.1 heval)
          · exfalso
            exact hD.2 hadj_f (dartVert (G := G) (e, true))
              (by rw [openSegment_eq_image_lineMap]; exact ⟨t, ⟨ht0, ht1⟩, heval.symm⟩)
      · rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · exfalso
          simp only [AffineMap.lineMap_apply_zero] at heval
          exact hD.2 hadj_e (dartVert (G := G) (f, false))
            (by rw [openSegment_eq_image_lineMap]; exact ⟨s, ⟨hs0, hs1⟩, heval⟩)
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · exfalso
            simp only [AffineMap.lineMap_apply_one] at heval
            exact hD.2 hadj_e (dartVert (G := G) (f, true))
              (by rw [openSegment_eq_image_lineMap]; exact ⟨s, ⟨hs0, hs1⟩, heval⟩)
          · exfalso
            refine hnc hadj_e hadj_f hsym_ne ⟨AffineMap.lineMap
              (ν (dartVert (G := G) (e, false))) (ν (dartVert (G := G) (e, true))) s, ?_, ?_⟩
            · rw [openSegment_eq_image_lineMap]; exact ⟨s, ⟨hs0, hs1⟩, rfl⟩
            · rw [openSegment_eq_image_lineMap]; exact ⟨t, ⟨ht0, ht1⟩, heval.symm⟩

/-- The literal clockwise rotation system read from a plane straight-line drawing `(G, ν)`. -/
noncomputable def planeRotation [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) : RotationSystem (planeListedGraph G) :=
  (planePolygonalDrawing_isEmbedding hP).rotation

theorem planeRotation_realizes [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) :
    (planePolygonalDrawing G ν).Realizes (planeRotation hP) :=
  (planePolygonalDrawing_isEmbedding hP).realizes_rotation

theorem planeRotation_numericalGenusZero [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) :
    (planeRotation hP).NumericalGenusZero :=
  (planePolygonalDrawing_isEmbedding hP).numericalGenusZero
    (planeListedGraph_endpoints_declared G) (planeRotation_realizes hP)

/-- Euler's formula `|V| + |F| = |E| + 2` for a connected finite plane straight-line drawing with
at least one edge. -/
theorem plane_euler_formula [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty) :
    Nat.card V + Nat.card (planeRotation hP).Face = G.edgeSet.ncard + 2 := by
  have hlen : 0 < (planeListedGraph G).edges.length := by
    rw [planeListedGraph_edges_length]
    exact Set.ncard_pos (Set.toFinite _) |>.mpr he
  let d₀ : Dart (planeListedGraph G) := (⟨0, hlen⟩, false)
  have heuler := ((planeRotation hP).numericalGenusZero_iff_connected_euler
    (planeListedGraph_endpoints_declared G)
    (planeListedGraph_sameComponent hconn) d₀).mp (planeRotation_numericalGenusZero hP)
  rwa [planeListedGraph_vertices_card, planeListedGraph_edges_length] at heuler

end PolygonalBridge

section FaceSizesAndUnboundedCell

variable {V : Type*}

/-- The size (number of incident darts, counting both sides of a bridge) of a face orbit `f`. -/
noncomputable def faceSize {LG : Cslib.Complexity.Graph} (r : RotationSystem LG)
    (f : r.Face) : ℕ := by
  classical
  exact (Finset.univ.filter fun d : Dart LG ↦ (Quotient.mk _ d : r.Face) = f).card

/-- Handshaking lemma for faces: the sum of face sizes equals `2 * |E|`. -/
theorem sum_faceSize_eq_two_mul_edges {LG : Cslib.Complexity.Graph} (r : RotationSystem LG) :
    let _ : Fintype r.Face := Fintype.ofFinite r.Face
    ∑ f : r.Face, faceSize r f = 2 * LG.edges.length := by
  classical
  let _ : Fintype r.Face := Fintype.ofFinite r.Face
  have hpart : (Finset.univ : Finset (Dart LG)).card =
      ∑ f : r.Face, (Finset.univ.filter fun d : Dart LG ↦ (Quotient.mk _ d : r.Face) = f).card :=
    Finset.card_eq_sum_card_fiberwise fun d _ ↦ Finset.mem_univ _
  calc ∑ f : r.Face, faceSize r f
      = (Finset.univ : Finset (Dart LG)).card := hpart.symm
    _ = Fintype.card (Dart LG) := Finset.card_univ
    _ = 2 * LG.edges.length := Dart.card LG

theorem faceSize_pos {LG : Cslib.Complexity.Graph} (r : RotationSystem LG) (f : r.Face) :
    0 < faceSize r f := by
  classical
  obtain ⟨d, rfl⟩ := Quotient.exists_rep f
  exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩⟩

theorem faceSize_mk_eq_minimalPeriod {LG : Cslib.Complexity.Graph} (r : RotationSystem LG)
    (d₀ : Dart LG) :
    faceSize r (Quotient.mk _ d₀) = Function.minimalPeriod r.faceNext d₀ := by
  classical
  let m := Function.minimalPeriod r.faceNext d₀
  have hm_pos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (r.faceNext.injective.mem_periodicPts d₀)
  unfold faceSize
  have hbij : (Finset.univ.filter fun d : Dart LG ↦
      (Quotient.mk _ d : r.Face) = Quotient.mk _ d₀) =
      (Finset.range m).image (fun k ↦ (r.faceNext ^ k) d₀) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hq
      obtain ⟨k, hk⟩ := (Quotient.exact hq).symm.exists_nat_pow_eq
      refine ⟨k % m, Nat.mod_lt k hm_pos, ?_⟩
      rw [← r.faceNext.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq,
        r.faceNext.iterate_eq_pow, hk]
    · rintro ⟨k, _, rfl⟩
      symm; exact Quotient.sound ⟨(k : ℤ), by simp⟩
  rw [hbij, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  dsimp only at hab
  rw [← r.faceNext.iterate_eq_pow, ← r.faceNext.iterate_eq_pow] at hab
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp hab

theorem faceNext_vertex_eq {LG : Cslib.Complexity.Graph} (r : RotationSystem LG) (d : Dart LG) :
    (r.faceNext d).vertex = d.reverse.vertex := by
  change (r.rotate.symm d.reverse).vertex = d.reverse.vertex
  have := r.vertex_rotate (r.rotate.symm d.reverse)
  simpa using this.symm

private theorem mem_face_orbit_faceNext {LG : Cslib.Complexity.Graph} (r : RotationSystem LG)
    {f : r.Face} {d : Dart LG} (hd : (Quotient.mk _ d : r.Face) = f) :
    (Quotient.mk _ (r.faceNext d) : r.Face) = f := by
  rw [r.face_eq_next, hd]

/-- On a loopless simple graph, no face has size `1`. -/
theorem faceSize_ne_one [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (f : (planeRotation hP).Face) :
    faceSize (planeRotation hP) f ≠ 1 := by
  classical
  intro h1
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h1
  have hmem_d : d ∈ Finset.univ.filter
      (fun x : Dart (planeListedGraph G) ↦ (Quotient.mk _ x : (planeRotation hP).Face) = f) := by
    rw [hd]; exact Finset.mem_singleton_self d
  have hqf : (Quotient.mk _ d : (planeRotation hP).Face) = f := (Finset.mem_filter.mp hmem_d).2
  have hmem_next : (planeRotation hP).faceNext d ∈ Finset.univ.filter
      (fun x : Dart (planeListedGraph G) ↦ (Quotient.mk _ x : (planeRotation hP).Face) = f) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_face_orbit_faceNext (planeRotation hP) hqf⟩
  rw [hd, Finset.mem_singleton] at hmem_next
  have hv := congrArg Dart.vertex hmem_next
  rw [faceNext_vertex_eq] at hv
  exact dart_reverse_vertex_ne d hv.symm

private theorem perm_zpow_fixed {α : Type*} (σ : Equiv.Perm α) {x : α} (hfix : σ x = x)
    (n : ℤ) : (σ ^ n) x = x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix, ih]
  | pred n ih =>
    rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    have hinv : σ.symm x = x := σ.symm_apply_eq.mpr hfix.symm
    rw [hinv, ih]

/-- On a connected simple graph, a face of size `2` forces the entire graph to be `K_2`
(hence having only `1` face). -/
theorem card_face_eq_one_of_faceSize_eq_two [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected)
    {f : (planeRotation hP).Face} (h2 : faceSize (planeRotation hP) f = 2) :
    Nat.card V = 2 ∧ G.edgeSet.ncard = 1 ∧ Nat.card (planeRotation hP).Face = 1 := by
  classical
  let r := planeRotation hP
  let S := Finset.univ.filter fun x : Dart (planeListedGraph G) ↦ (Quotient.mk _ x : r.Face) = f
  have hScard : S.card = 2 := h2
  obtain ⟨d, hd_mem⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hqf : (Quotient.mk _ d : r.Face) = f := (Finset.mem_filter.mp hd_mem).2
  let d₁ := r.faceNext d
  have hd1_ne : d₁ ≠ d := fun h ↦
    dart_reverse_vertex_ne d ((faceNext_vertex_eq r d).symm.trans (congrArg Dart.vertex h)).symm
  have hd1_mem : d₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_face_orbit_faceNext r hqf⟩
  have hS_eq : S = {d, d₁} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hd1_ne.symm, hScard]
  have hd2_mem : r.faceNext d₁ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_face_orbit_faceNext r
      (mem_face_orbit_faceNext r hqf)⟩
  have hd2_ne : r.faceNext d₁ ≠ d₁ := fun h ↦
    dart_reverse_vertex_ne d₁ ((faceNext_vertex_eq r d₁).symm.trans (congrArg Dart.vertex h)).symm
  have hd2_eq : r.faceNext d₁ = d := by
    rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hd2_mem
    exact hd2_mem.resolve_right hd2_ne
  have hd1_eq_rev : d₁ = d.reverse := by
    apply dart_eq_of_vertices (faceNext_vertex_eq r d)
    have hv := congrArg Dart.vertex hd2_eq
    rw [faceNext_vertex_eq] at hv
    simpa [Dart.reverse_reverse] using hv
  have hrot_rev : r.rotate d.reverse = d.reverse :=
    (r.rotate.symm_apply_eq.mp hd1_eq_rev).symm
  have hrot_d : r.rotate d = d := by
    have : r.rotate.symm d = d := by
      have := hd2_eq
      change r.rotate.symm d₁.reverse = d at this
      rwa [hd1_eq_rev, Dart.reverse_reverse] at this
    exact (r.rotate.symm_apply_eq.mp this).symm
  have hnb : ∀ (u : Dart (planeListedGraph G)), r.rotate u = u →
      ∀ y : V, G.Adj (dartVert u) y → y = dartVert u.reverse := by
    intro u hfix y huy
    obtain ⟨w, ⟨hw1, hw2⟩, _⟩ := exists_unique_dart_of_adj huy
    obtain ⟨k, hk⟩ := (r.sameCycle_iff u w).mpr ((dartVert_injective_iff u w).mp hw1.symm)
    have huw : u = w := (perm_zpow_fixed r.rotate hfix k).symm.trans hk
    rw [← hw2, huw]
  have hwalk : ∀ {a x : V} (_ : G.Walk a x),
      (a = dartVert d ∨ a = dartVert d.reverse) → x = dartVert d ∨ x = dartVert d.reverse := by
    intro a x w
    induction w with
    | nil => exact id
    | @cons a b c hab _ ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr (hnb d hrot_d b hab))
      · exact ih (Or.inl (by simpa using hnb d.reverse hrot_rev b hab))
  have hall_vert : ∀ x : V, x = dartVert d ∨ x = dartVert d.reverse := fun x ↦ by
    obtain ⟨w⟩ := hconn (dartVert d) x
    exact hwalk w (Or.inl rfl)
  have hne_v : dartVert d ≠ dartVert d.reverse := (dart_adj d).ne
  have hcardV : Nat.card V = 2 := by
    have : Fintype V := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card]
    have huniv : (Finset.univ : Finset V) = {dartVert d, dartVert d.reverse} := by
      ext x; simp [hall_vert x]
    rw [← Finset.card_univ, huniv, Finset.card_pair hne_v]
  have hcardE : G.edgeSet.ncard = 1 := by
    have : Fintype V := Fintype.ofFinite V
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hEF : G.edgeFinset = {s(dartVert d, dartVert d.reverse)} := by
      ext e
      induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_singleton]
      constructor
      · intro hxy
        rcases hall_vert x with rfl | rfl <;> rcases hall_vert y with rfl | rfl
        · exact (hxy.ne rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hxy.ne rfl).elim
      · intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact dart_adj d
        · exact (dart_adj d).symm
    rw [hEF, Finset.card_singleton]
  have hcardF : Nat.card r.Face = 1 := by
    have heuler := plane_euler_formula hP hconn ⟨s(dartVert d, dartVert d.reverse), dart_adj d⟩
    change Nat.card V + Nat.card r.Face = G.edgeSet.ncard + 2 at heuler
    omega
  exact ⟨hcardV, hcardE, hcardF⟩

/-- On a plane drawing with `TAR > 60°`, no face has size `3` (since `G` is triangle-free). -/
theorem faceSize_ne_three [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν)
    (f : (planeRotation hP).Face) :
    faceSize (planeRotation hP) f ≠ 3 := by
  classical
  intro h3
  let r := planeRotation hP
  let S := Finset.univ.filter fun x : Dart (planeListedGraph G) ↦ (Quotient.mk _ x : r.Face) = f
  have hScard : S.card = 3 := h3
  obtain ⟨d₀, hd₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hqf : (Quotient.mk _ d₀ : r.Face) = f := (Finset.mem_filter.mp hd₀_mem).2
  let d₁ := r.faceNext d₀
  let d₂ := r.faceNext d₁
  have hd1_mem : d₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_face_orbit_faceNext r hqf⟩
  have hd2_mem : d₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    mem_face_orbit_faceNext r (mem_face_orbit_faceNext r hqf)⟩
  have hne01 : d₀ ≠ d₁ := fun h ↦
    dart_reverse_vertex_ne d₀
      ((faceNext_vertex_eq r d₀).symm.trans (congrArg Dart.vertex h.symm)).symm
  have hne12 : d₁ ≠ d₂ := fun h ↦
    dart_reverse_vertex_ne d₁
      ((faceNext_vertex_eq r d₁).symm.trans (congrArg Dart.vertex h.symm)).symm
  have hne02 : d₀ ≠ d₂ := by
    intro h
    have hsub : S ⊆ {d₀, d₁} := by
      intro x hx
      obtain ⟨k, rfl⟩ := Quotient.exact (hqf.trans (Finset.mem_filter.mp hx).2.symm)
      have hpow : ∀ n : ℤ,
          ((r.faceNext ^ n) d₀ = d₀ ∨ (r.faceNext ^ n) d₀ = d₁) ∧
          ((r.faceNext ^ n) d₁ = d₀ ∨ (r.faceNext ^ n) d₁ = d₁) := by
        intro n
        have hstep : ∀ y, y = d₀ ∨ y = d₁ → r.faceNext y = d₀ ∨ r.faceNext y = d₁ := by
          rintro y (rfl | rfl)
          · exact Or.inr rfl
          · exact Or.inl h.symm
        have hstep_inv : ∀ y, y = d₀ ∨ y = d₁ →
            r.faceNext.symm y = d₀ ∨ r.faceNext.symm y = d₁ := by
          rintro y (rfl | rfl)
          · exact Or.inr (r.faceNext.symm_apply_eq.mpr h)
          · exact Or.inl (r.faceNext.symm_apply_eq.mpr rfl)
        induction n using Int.induction_on with
        | zero => exact ⟨Or.inl rfl, Or.inr rfl⟩
        | succ n ih =>
          rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          constructor
          · exact ih.2
          · change (r.faceNext ^ (n : ℤ)) d₂ = d₀ ∨ (r.faceNext ^ (n : ℤ)) d₂ = d₁
            rw [← h]; exact ih.1
        | pred n ih =>
          rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
          have hs0 : r.faceNext.symm d₀ = d₁ := r.faceNext.symm_apply_eq.mpr h
          have hs1 : r.faceNext.symm d₁ = d₀ := r.faceNext.symm_apply_eq.mpr rfl
          rw [hs0, hs1]; exact ⟨ih.2, ih.1⟩
      simpa only [Finset.mem_insert, Finset.mem_singleton] using (hpow k).1
    have hle := Finset.card_le_card hsub
    have hpair : ({d₀, d₁} : Finset _).card ≤ 2 := Finset.card_le_two
    omega
  have hS_eq : S = {d₀, d₁, d₂} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hScard]
      · simp [hne12]
      · simp [hne01, hne02]
  have hd3_mem : r.faceNext d₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    mem_face_orbit_faceNext r (mem_face_orbit_faceNext r (mem_face_orbit_faceNext r hqf))⟩
  have hd3_eq : r.faceNext d₂ = d₀ := by
    rw [hS_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd3_mem
    rcases hd3_mem with h | h | h
    · exact h
    · exfalso; exact hne02 (r.faceNext.injective h.symm)
    · exfalso
      exact dart_reverse_vertex_ne d₂
        ((faceNext_vertex_eq r d₂).symm.trans (congrArg Dart.vertex h)).symm
  have huv : G.Adj (dartVert d₀) (dartVert d₁) := by
    have h1 := dart_adj d₀
    rwa [← (dartVert_injective_iff d₁ d₀.reverse).mpr (faceNext_vertex_eq r d₀)] at h1
  have hvw : G.Adj (dartVert d₁) (dartVert d₂) := by
    have h1 := dart_adj d₁
    rwa [← (dartVert_injective_iff d₂ d₁.reverse).mpr (faceNext_vertex_eq r d₁)] at h1
  have hwu : G.Adj (dartVert d₂) (dartVert d₀) := by
    have h1 := dart_adj d₂
    have heq : dartVert d₀ = dartVert d₂.reverse :=
      (dartVert_injective_iff d₀ d₂.reverse).mpr
        ((congrArg Dart.vertex hd3_eq).symm.trans (faceNext_vertex_eq r d₂))
    rwa [← heq] at h1
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  have hle := exists_triangle_angle_le_pi_div_three (c := ν (dartVert d₂)) (hD.1.ne huv.ne)
  rcases hle with h | h | h
  · exact not_lt_of_ge ((totalAngularResolution_le_incidentAngle huv hwu.symm hvw.ne).trans h) ht
  · exact not_lt_of_ge ((totalAngularResolution_le_incidentAngle hvw huv.symm hwu.ne).trans h) ht
  · exact not_lt_of_ge ((totalAngularResolution_le_incidentAngle hwu hvw.symm huv.ne).trans h) ht

/-- Every face `f ≠ f₀` in a connected plane straight-line drawing with `TAR > 60°` has size
at least `4`. -/
theorem four_le_faceSize_of_ne [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected)
    (ht : Real.pi / 3 < totalAngularResolution G ν)
    {f f₀ : (planeRotation hP).Face} (hne : f ≠ f₀) :
    4 ≤ faceSize (planeRotation hP) f := by
  have hpos := faceSize_pos (planeRotation hP) f
  have hne1 := faceSize_ne_one hP f
  have hne3 := faceSize_ne_three hP ht f
  have hne2 : faceSize (planeRotation hP) f ≠ 2 := by
    intro h2
    have hcard := (card_face_eq_one_of_faceSize_eq_two hP hconn h2).2.2
    have hsub : Subsingleton (planeRotation hP).Face :=
      (Nat.card_eq_one_iff_exists.mp hcard).elim fun x hx ↦
        ⟨fun a b ↦ (hx a).trans (hx b).symm⟩
    exact hne (Subsingleton.elim f f₀)
  omega

/-- Every face in a connected plane straight-line drawing on `n ≥ 3` vertices with `TAR > 60°`
has size at least `4` (including the unbounded face). -/
theorem four_le_faceSize_of_three_le_card [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected)
    (hn : 3 ≤ Nat.card V) (ht : Real.pi / 3 < totalAngularResolution G ν)
    (f : (planeRotation hP).Face) :
    4 ≤ faceSize (planeRotation hP) f := by
  have hpos := faceSize_pos (planeRotation hP) f
  have hne1 := faceSize_ne_one hP f
  have hne3 := faceSize_ne_three hP ht f
  have hne2 : faceSize (planeRotation hP) f ≠ 2 := by
    intro h2
    have hcard := (card_face_eq_one_of_faceSize_eq_two hP hconn h2).1
    omega
  omega

/-- Lexicographic key `(re, im)` used to select the leftmost (lowest-tiebreak) vertex. -/
@[expose] noncomputable def lexCoord (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, z.im)

/-- Underlying pair of `lexCoord`. -/
@[simp] theorem ofLex_lexCoord (z : ℂ) : ofLex (lexCoord z) = (z.re, z.im) := rfl

theorem lexCoord_injective : Injective lexCoord := fun z w h ↦ by
  have h' : (z.re, z.im) = (w.re, w.im) := Prod.ext (congrArg (fun p ↦ (ofLex p).1) h)
    (congrArg (fun p ↦ (ofLex p).2) h)
  exact Complex.ext (Prod.mk.inj h').1 (Prod.mk.inj h').2

private theorem exists_leftmostVert [Finite V] [Nonempty V] (ν : V → ℂ) :
    ∃ v₀ : V, ∀ v : V, lexCoord (ν v₀) ≤ lexCoord (ν v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_min_image (Finset.univ : Finset V)
    (fun v ↦ lexCoord (ν v)) Finset.univ_nonempty
  exact ⟨v₀, fun v ↦ hv₀ v (Finset.mem_univ v)⟩

/-- The lexicographically leftmost (smallest `(re, im)`) vertex of a nonempty finite drawing. -/
noncomputable def leftmostVert [Finite V] [Nonempty V] (ν : V → ℂ) : V :=
  (exists_leftmostVert ν).choose

theorem leftmostVert_le [Finite V] [Nonempty V] (ν : V → ℂ) (v : V) :
    lexCoord (ν (leftmostVert ν)) ≤ lexCoord (ν v) :=
  (exists_leftmostVert ν).choose_spec v

theorem leftmostVert_unique [Finite V] [Nonempty V] {ν : V → ℂ} (hinj : Injective ν)
    {v₀ : V} (hmin : ∀ v : V, lexCoord (ν v₀) ≤ lexCoord (ν v)) :
    leftmostVert ν = v₀ :=
  hinj (lexCoord_injective (le_antisymm (leftmostVert_le ν v₀) (hmin (leftmostVert ν))))

/-- At any connected graph with an edge, every vertex has at least one incident dart in
`planeListedGraph G`. -/
theorem exists_dart_at_vert [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (he : G.edgeSet.Nonempty) (v : V) :
    ∃ d : Dart (planeListedGraph G), dartVert d = v := by
  obtain ⟨e, heG⟩ := he
  induction e using Sym2.ind with | _ a b =>
  have hnb : ∃ w : V, G.Adj v w := by
    by_cases hva : v = a
    · exact ⟨b, hva ▸ heG⟩
    · obtain ⟨p⟩ := hconn v a
      cases p with
      | nil => exact (hva rfl).elim
      | cons hvw _ => exact ⟨_, hvw⟩
  obtain ⟨w, hvw⟩ := hnb
  obtain ⟨d, ⟨hd1, _⟩, _⟩ := exists_unique_dart_of_adj hvw
  exact ⟨d, hd1⟩

private theorem exists_min_outerDart [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hconn : G.Connected) (he : G.edgeSet.Nonempty) :
    have : Nonempty V := hconn.nonempty
    ∃ d : Dart (planeListedGraph G), dartVert d = leftmostVert ν ∧
      ∀ x : Dart (planeListedGraph G), dartVert x = leftmostVert ν →
        ((planePolygonalDrawing G ν).germ d).arg ≤ ((planePolygonalDrawing G ν).germ x).arg := by
  classical
  have : Nonempty V := hconn.nonempty
  let fiber : Finset (Dart (planeListedGraph G)) :=
    Finset.univ.filter fun d ↦ dartVert d = leftmostVert ν
  have hne : fiber.Nonempty := by
    obtain ⟨d, hd⟩ := exists_dart_at_vert hconn he (leftmostVert ν)
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩
  obtain ⟨d, hd_mem, hd_min⟩ :=
    Finset.exists_min_image fiber (fun x ↦ ((planePolygonalDrawing G ν).germ x).arg) hne
  exact ⟨d, (Finset.mem_filter.mp hd_mem).2, fun x hx ↦
    hd_min x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)⟩

/-- The outgoing dart at the lexicographically leftmost vertex `v_min` with minimum principal
argument (pointing lowest in the right half-plane), whose right side lies in the unbounded cell. -/
noncomputable def planeOuterDart [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hconn : G.Connected) (he : G.edgeSet.Nonempty) : Dart (planeListedGraph G) :=
  (exists_min_outerDart (ν := ν) hconn he).choose

theorem planeOuterDart_vert [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hconn : G.Connected) (he : G.edgeSet.Nonempty) :
    have : Nonempty V := hconn.nonempty
    dartVert (planeOuterDart (ν := ν) hconn he) = leftmostVert ν :=
  (exists_min_outerDart (ν := ν) hconn he).choose_spec.1

theorem planeOuterDart_arg_le [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (d : Dart (planeListedGraph G))
    (hd : have : Nonempty V := hconn.nonempty; dartVert d = leftmostVert ν) :
    ((planePolygonalDrawing G ν).germ (planeOuterDart (ν := ν) hconn he)).arg ≤
      ((planePolygonalDrawing G ν).germ d).arg :=
  (exists_min_outerDart (ν := ν) hconn he).choose_spec.2 d hd

/-- The unbounded face orbit of a connected plane straight-line drawing with at least one edge. -/
noncomputable def planeOuterFace [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty) :
    (planeRotation hP).Face :=
  Quotient.mk _ (planeOuterDart (ν := ν) hconn he)

theorem planeOuterFace_eq_mk [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty) :
    planeOuterFace hP hconn he = Quotient.mk _ (planeOuterDart (ν := ν) hconn he) := by rfl

/-- Size `k` of the unbounded cell of a plane straight-line drawing (`0` if edgeless). -/
noncomputable def planeUnboundedCellSize [Finite V] (G : SimpleGraph V) (ν : V → ℂ) : ℕ := by
  classical
  exact if h : IsPlaneStraightLineDrawing G ν ∧ G.Connected ∧ G.edgeSet.Nonempty then
    faceSize (planeRotation h.1) (planeOuterFace h.1 h.2.1 h.2.2)
  else 0

theorem planeUnboundedCellSize_eq_faceSize [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty) :
    planeUnboundedCellSize G ν = faceSize (planeRotation hP) (planeOuterFace hP hconn he) := by
  classical
  simp only [planeUnboundedCellSize, hP, hconn, he, and_self, ↓reduceDIte]

theorem planeUnboundedCellSize_eq_zero_of_not_nonempty [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (he : ¬ G.edgeSet.Nonempty) : planeUnboundedCellSize G ν = 0 := by
  classical
  simp [planeUnboundedCellSize, he]

/-- Size `k` of the unbounded cell of a general straight-line drawing `D = (G, ν)`, defined as the
unbounded cell size of its planarization `P(D)`. -/
noncomputable def unboundedCellSize (G : SimpleGraph V) (ν : V → ℂ) : ℕ := by
  classical
  exact if h : Finite (PlanarizedVert G ν) then
    @planeUnboundedCellSize _ h (planarizedGraph G ν) (planarizedPos G ν)
  else 0

theorem unboundedCellSize_eq_planarized {G : SimpleGraph V} {ν : V → ℂ}
    (hfin : Finite (PlanarizedVert G ν)) :
    unboundedCellSize G ν =
      @planeUnboundedCellSize _ hfin (planarizedGraph G ν) (planarizedPos G ν) := by
  classical
  simp only [unboundedCellSize, hfin, ↓reduceDIte]

/-- Exact Euler-handshaking identity for connected plane straight-line drawings with `TAR > 60°`
and at least one edge: `2m + k + 4 + ∑_{f ≠ outer} (faceSize f - 4) = 4n`. -/
theorem plane_face_excess_identity [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (ht : Real.pi / 3 < totalAngularResolution G ν) :
    let _ : Fintype (planeRotation hP).Face := Fintype.ofFinite _
    let _ : DecidableEq (planeRotation hP).Face := Classical.decEq _
    2 * G.edgeSet.ncard + planeUnboundedCellSize G ν + 4 +
      ∑ f ∈ Finset.univ.erase (planeOuterFace hP hconn he),
        (faceSize (planeRotation hP) f - 4) =
      4 * Nat.card V := by
  classical
  let _ : Fintype (planeRotation hP).Face := Fintype.ofFinite _
  let _ : DecidableEq (planeRotation hP).Face := Classical.decEq _
  let fout := planeOuterFace hP hconn he
  have hk : planeUnboundedCellSize G ν = faceSize (planeRotation hP) fout := by
    simp only [planeUnboundedCellSize, hP, hconn, he, and_self, ↓reduceDIte]; rfl
  have hsum : ∑ f : (planeRotation hP).Face, faceSize (planeRotation hP) f =
      2 * G.edgeSet.ncard := by
    rw [← planeListedGraph_edges_length G]
    exact sum_faceSize_eq_two_mul_edges (planeRotation hP)
  have hsplit : ∑ f : (planeRotation hP).Face, faceSize (planeRotation hP) f =
      faceSize (planeRotation hP) fout +
        ∑ f ∈ Finset.univ.erase fout, faceSize (planeRotation hP) f :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ fout)).symm
  have hexcess : ∑ f ∈ Finset.univ.erase fout, faceSize (planeRotation hP) f =
      4 * (Finset.univ.erase fout).card +
        ∑ f ∈ Finset.univ.erase fout, (faceSize (planeRotation hP) f - 4) := by
    have hterm : ∀ f ∈ Finset.univ.erase fout,
        faceSize (planeRotation hP) f = 4 + (faceSize (planeRotation hP) f - 4) := by
      intro f hf
      have hge := four_le_faceSize_of_ne hP hconn ht (Finset.ne_of_mem_erase hf)
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have heuler := plane_euler_formula hP hconn he
  have hF_card : (Finset.univ.erase fout).card + 1 = Nat.card (planeRotation hP).Face := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ fout), Finset.card_univ,
      Nat.card_eq_fintype_card]
    have hpos : 0 < Fintype.card (planeRotation hP).Face := Fintype.card_pos_iff.mpr ⟨fout⟩
    omega
  change 2 * G.edgeSet.ncard + planeUnboundedCellSize G ν + 4 +
    ∑ f ∈ Finset.univ.erase fout, (faceSize (planeRotation hP) f - 4) = 4 * Nat.card V
  rw [hk]
  omega

/-- Isomorphism invariance of `planeUnboundedCellSize` when vertex positions match. -/
theorem planeUnboundedCellSize_ofIso {W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {νG : V → ℂ} {νH : W → ℂ}
    (e : G ≃g H) (hpos : ∀ v : V, νH (e v) = νG v) :
    planeUnboundedCellSize H νH = planeUnboundedCellSize G νG := by
  classical
  have hP_iff : IsPlaneStraightLineDrawing H νH ↔ IsPlaneStraightLineDrawing G νG := by
    simp only [isPlaneStraightLineDrawing_iff]
    constructor
    · rintro ⟨⟨hinj, hseg⟩, hnc⟩
      refine ⟨⟨fun a b hab ↦ e.injective (hinj (by rwa [hpos, hpos])),
        fun u v huv w hw ↦ ?_⟩, fun u₁ v₁ u₂ v₂ h₁ h₂ hne hc ↦ ?_⟩
      · rw [← hpos u, ← hpos v, ← hpos w] at hw
        exact hseg (e.map_rel_iff.mpr huv) (e w) hw
      · refine hnc (e.map_rel_iff.mpr h₁) (e.map_rel_iff.mpr h₂) ?_ ?_
        · intro heq; apply hne
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [e.injective ha, e.injective hb]
          · rw [e.injective ha, e.injective hb, Sym2.eq_swap]
        · simpa only [edgesCross_iff, hpos] using hc
    · rintro ⟨⟨hinj, hseg⟩, hnc⟩
      refine ⟨⟨fun a b hab ↦ by
          have hab' : νG (e.symm a) = νG (e.symm b) := by
            rw [← hpos (e.symm a), ← hpos (e.symm b), e.apply_symm_apply, e.apply_symm_apply]
            exact hab
          exact e.symm.injective (hinj hab'),
        fun u v huv w hw ↦ ?_⟩, fun u₁ v₁ u₂ v₂ h₁ h₂ hne hc ↦ ?_⟩
      · have h1 : νH u = νG (e.symm u) := by simpa using hpos (e.symm u)
        have h2 : νH v = νG (e.symm v) := by simpa using hpos (e.symm v)
        have h3 : νH w = νG (e.symm w) := by simpa using hpos (e.symm w)
        rw [h1, h2, h3] at hw
        exact hseg (e.symm.map_rel_iff.mpr huv) (e.symm w) hw
      · refine hnc (e.symm.map_rel_iff.mpr h₁) (e.symm.map_rel_iff.mpr h₂) ?_ ?_
        · intro heq; apply hne
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [e.symm.injective ha, e.symm.injective hb]
          · rw [e.symm.injective ha, e.symm.injective hb, Sym2.eq_swap]
        · have h1 : νH u₁ = νG (e.symm u₁) := by simpa using hpos (e.symm u₁)
          have h2 : νH v₁ = νG (e.symm v₁) := by simpa using hpos (e.symm v₁)
          have h3 : νH u₂ = νG (e.symm u₂) := by simpa using hpos (e.symm u₂)
          have h4 : νH v₂ = νG (e.symm v₂) := by simpa using hpos (e.symm v₂)
          rw [edgesCross_iff]; rwa [edgesCross_iff, h1, h2, h3, h4] at hc
  have hC_iff : H.Connected ↔ G.Connected := by
    constructor
    · intro h
      have : Nonempty V := ⟨e.symm h.nonempty.some⟩
      exact ⟨fun u v ↦ by simpa using (h (e u) (e v)).map e.symm.toHom⟩
    · intro h
      have : Nonempty W := ⟨e h.nonempty.some⟩
      exact ⟨fun u v ↦ by simpa using (h (e.symm u) (e.symm v)).map e.toHom⟩
  have hE_iff : H.edgeSet.Nonempty ↔ G.edgeSet.Nonempty := by
    constructor
    · rintro ⟨x, hx⟩; induction x using Sym2.ind with | _ a b =>
      exact ⟨s(e.symm a, e.symm b), e.symm.map_rel_iff.mpr hx⟩
    · rintro ⟨x, hx⟩; induction x using Sym2.ind with | _ a b =>
      exact ⟨s(e a, e b), e.map_rel_iff.mpr hx⟩
  by_cases hG : IsPlaneStraightLineDrawing G νG ∧ G.Connected ∧ G.edgeSet.Nonempty
  · have hH : IsPlaneStraightLineDrawing H νH ∧ H.Connected ∧ H.edgeSet.Nonempty :=
      ⟨hP_iff.mpr hG.1, hC_iff.mpr hG.2.1, hE_iff.mpr hG.2.2⟩
    simp only [planeUnboundedCellSize, hG, hH]
    let toH : Dart (planeListedGraph G) → Dart (planeListedGraph H) := fun d ↦
      (exists_unique_dart_of_adj (e.map_rel_iff.mpr (dart_adj d))).choose
    let toG : Dart (planeListedGraph H) → Dart (planeListedGraph G) := fun d ↦
      (exists_unique_dart_of_adj (e.symm.map_rel_iff.mpr (dart_adj d))).choose
    have htoH : ∀ d, dartVert (toH d) = e (dartVert d) ∧
        dartVert (toH d).reverse = e (dartVert d.reverse) := fun d ↦
      (exists_unique_dart_of_adj (e.map_rel_iff.mpr (dart_adj d))).choose_spec.1
    have htoG : ∀ d, dartVert (toG d) = e.symm (dartVert d) ∧
        dartVert (toG d).reverse = e.symm (dartVert d.reverse) := fun d ↦
      (exists_unique_dart_of_adj (e.symm.map_rel_iff.mpr (dart_adj d))).choose_spec.1
    let eD : Dart (planeListedGraph G) ≃ Dart (planeListedGraph H) :=
      { toFun := toH
        invFun := toG
        left_inv := fun d ↦ dart_eq_of_vertices
          ((dartVert_injective_iff _ _).mp (by rw [(htoG _).1, (htoH _).1, e.symm_apply_apply]))
          ((dartVert_injective_iff _ _).mp (by rw [(htoG _).2, (htoH _).2, e.symm_apply_apply]))
        right_inv := fun d ↦ dart_eq_of_vertices
          ((dartVert_injective_iff _ _).mp (by rw [(htoH _).1, (htoG _).1, e.apply_symm_apply]))
          ((dartVert_injective_iff _ _).mp (by rw [(htoH _).2, (htoG _).2, e.apply_symm_apply])) }
    have heD_v : ∀ d, dartVert (eD d) = e (dartVert d) ∧
        dartVert (eD d).reverse = e (dartVert d.reverse) := htoH
    have heD_rev : ∀ d, eD d.reverse = (eD d).reverse := fun d ↦ dart_eq_of_vertices
      ((dartVert_injective_iff _ _).mp (by rw [(heD_v _).1, (heD_v _).2]))
      ((dartVert_injective_iff _ _).mp (by
        rw [Dart.reverse_reverse, (heD_v _).2, Dart.reverse_reverse, (heD_v _).1]))
    have heD_germ : ∀ d, (planePolygonalDrawing H νH).germ (eD d) =
        (planePolygonalDrawing G νG).germ d := fun d ↦ by
      rw [planePolygonalDrawing_germ, planePolygonalDrawing_germ, (heD_v d).1, (heD_v d).2,
        hpos, hpos]
    have heD_dir : ∀ d, (planePolygonalDrawing H νH).direction (eD d) =
        (planePolygonalDrawing G νG).direction d := fun d ↦ by
      simp only [PolygonalDrawing.direction, heD_germ]
    have heD_vert_iff : ∀ a b, (eD a).vertex = (eD b).vertex ↔ a.vertex = b.vertex := fun a b ↦ by
      rw [← dartVert_injective_iff, ← dartVert_injective_iff, (heD_v a).1, (heD_v b).1,
        e.injective.eq_iff]
    let rG := planeRotation hG.1
    let rH := planeRotation hH.1
    let rT : RotationSystem (planeListedGraph H) :=
      { rotate := eD.permCongr rG.rotate
        sameCycle_iff := fun a b ↦ by
          obtain ⟨a, rfl⟩ := eD.surjective a
          obtain ⟨b, rfl⟩ := eD.surjective b
          rw [Equiv.Perm.sameCycle_equiv_iff eD rG.rotate (eD.permCongr rG.rotate)
            (fun x ↦ by simp), rG.sameCycle_iff, heD_vert_iff] }
    have hrT_realizes : (planePolygonalDrawing H νH).Realizes rT := by
      have hRG := planeRotation_realizes hG.1
      refine ⟨fun d ↦ ?_, fun a b hab hdir ↦ ?_, fun a b c hab hbc hneab hnebc hneac ↦ ?_⟩
      · obtain ⟨d, rfl⟩ := eD.surjective d; rw [heD_germ]; exact hRG.nonzero d
      · obtain ⟨a, rfl⟩ := eD.surjective a
        obtain ⟨b, rfl⟩ := eD.surjective b
        rw [heD_dir, heD_dir] at hdir
        exact congrArg eD (hRG.directions_injective a b ((heD_vert_iff a b).mp hab) hdir)
      · obtain ⟨a, rfl⟩ := eD.surjective a
        obtain ⟨b, rfl⟩ := eD.surjective b
        obtain ⟨c, rfl⟩ := eD.surjective c
        rw [heD_dir, heD_dir, heD_dir,
          hRG.clockwise a b c ((heD_vert_iff a b).mp hab) ((heD_vert_iff b c).mp hbc)
            (fun h ↦ hneab (congrArg eD h)) (fun h ↦ hnebc (congrArg eD h))
            (fun h ↦ hneac (congrArg eD h))]
        have hpow : ∀ (k : ℕ) (x : Dart (planeListedGraph G)),
            (rT.rotate ^ k) (eD x) = eD ((rG.rotate ^ k) x) := by
          intro k
          induction k with
          | zero => intro x; simp
          | succ k ih =>
            intro x
            rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
            simp [rT]
        have hdist : rT.rotationDistance (eD a) (eD c) = rG.rotationDistance a c := by
          have hac_v : a.vertex = c.vertex :=
            ((heD_vert_iff a b).mp hab).trans ((heD_vert_iff b c).mp hbc)
          refine rT.rotationDistance_eq (eD a) (eD c) (hab.trans hbc)
            (rG.rotationDistance a c) ?_ ?_
          · rw [hpow, rG.pow_rotationDistance a c hac_v]
          · intro j hj heq
            exact rG.pow_ne_of_lt_rotationDistance a c hac_v hj
              (eD.injective (by rw [← hpow j a, heq]))
        simp only [RotationSystem.rotationInterval, hdist, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨k, hk, hkb⟩
          exact ⟨k, hk, by rw [hpow (k + 1) a, hkb]⟩
        · rintro ⟨k, hk, hkb⟩
          exact ⟨k, hk, eD.injective (by rw [← hpow (k + 1) a, hkb])⟩
    have hrot_eq : ∀ d, rH.rotate (eD d) = eD (rG.rotate d) := fun d ↦ by
      have := (planeRotation_realizes hH.1).rotate_eq hrT_realizes (eD d)
      simpa [rT] using this
    have hrot_symm_eq : ∀ d, rH.rotate.symm (eD d) = eD (rG.rotate.symm d) := fun d ↦ by
      apply rH.rotate.injective
      rw [Equiv.apply_symm_apply, hrot_eq, Equiv.apply_symm_apply]
    have hfn_eq : ∀ d, rH.faceNext (eD d) = eD (rG.faceNext d) := fun d ↦ by
      change rH.rotate.symm (eD d).reverse = eD (rG.rotate.symm d.reverse)
      rw [← heD_rev, hrot_symm_eq]
    have : Nonempty V := hG.2.1.nonempty
    have : Nonempty W := hH.2.1.nonempty
    have hlm : leftmostVert νH = e (leftmostVert νG) := by
      refine leftmostVert_unique (isPlaneStraightLineDrawing_iff.mp hH.1).1.1 fun w ↦ ?_
      rw [hpos, show νH w = νG (e.symm w) from by simpa using hpos (e.symm w)]
      exact leftmostVert_le νG (e.symm w)
    have houter_eq : planeOuterDart (ν := νH) hH.2.1 hH.2.2 =
        eD (planeOuterDart (ν := νG) hG.2.1 hG.2.2) := by
      have hRH := planeRotation_realizes hH.1
      have hv1 : dartVert (planeOuterDart (ν := νH) hH.2.1 hH.2.2) =
          dartVert (eD (planeOuterDart (ν := νG) hG.2.1 hG.2.2)) := by
        have h1 : dartVert (planeOuterDart (ν := νH) hH.2.1 hH.2.2) = leftmostVert νH :=
          planeOuterDart_vert hH.2.1 hH.2.2
        have h2 : dartVert (planeOuterDart (ν := νG) hG.2.1 hG.2.2) = leftmostVert νG :=
          planeOuterDart_vert hG.2.1 hG.2.2
        rw [h1, (heD_v _).1, h2, hlm]
      have hv1' := (dartVert_injective_iff _ _).mp hv1
      have harg1 := planeOuterDart_arg_le (ν := νH) hH.2.1 hH.2.2
        (eD (planeOuterDart (ν := νG) hG.2.1 hG.2.2)) (by
          have h2 : dartVert (planeOuterDart (ν := νG) hG.2.1 hG.2.2) = leftmostVert νG :=
            planeOuterDart_vert hG.2.1 hG.2.2
          dsimp only
          rw [(heD_v _).1, h2, hlm])
      have harg2 : ((planePolygonalDrawing H νH).germ
          (eD (planeOuterDart (ν := νG) hG.2.1 hG.2.2))).arg ≤
          ((planePolygonalDrawing H νH).germ (planeOuterDart (ν := νH) hH.2.1 hH.2.2)).arg := by
        have hsym := heD_germ (eD.symm (planeOuterDart (ν := νH) hH.2.1 hH.2.2))
        rw [Equiv.apply_symm_apply] at hsym
        rw [heD_germ, hsym]
        exact planeOuterDart_arg_le (ν := νG) hG.2.1 hG.2.2 _ (by
          have h1 : dartVert (planeOuterDart (ν := νH) hH.2.1 hH.2.2) = leftmostVert νH :=
            planeOuterDart_vert hH.2.1 hH.2.2
          have h2 := (htoG (planeOuterDart (ν := νH) hH.2.1 hH.2.2)).1
          change dartVert (eD.symm (planeOuterDart (ν := νH) hH.2.1 hH.2.2)) = _ at h2
          dsimp only
          rw [h2, h1, hlm, e.symm_apply_apply])
      exact hRH.directions_injective _ _ hv1'
        (congrArg (fun x : ℝ ↦ (x : Real.Angle)) (le_antisymm harg1 harg2))
    symm
    unfold faceSize
    refine Finset.card_bij (fun d _ ↦ eD d) ?_ (fun _ _ _ _ h ↦ eD.injective h) ?_
    · intro d hd
      have hsc : rG.faceNext.SameCycle d (planeOuterDart (ν := νG) hG.2.1 hG.2.2) :=
        Quotient.exact (Finset.mem_filter.mp hd).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound ?_⟩
      rw [houter_eq]
      exact (Equiv.Perm.sameCycle_equiv_iff eD rG.faceNext rH.faceNext
        (fun x ↦ (hfn_eq x).symm) d _).mpr hsc
    · intro d hd
      refine ⟨eD.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound ?_⟩,
        Equiv.apply_symm_apply eD d⟩
      have hsc : rH.faceNext.SameCycle d (eD (planeOuterDart (ν := νG) hG.2.1 hG.2.2)) := by
        rw [← houter_eq]; exact Quotient.exact (Finset.mem_filter.mp hd).2
      rw [← Equiv.apply_symm_apply eD d] at hsc
      exact (Equiv.Perm.sameCycle_equiv_iff eD rG.faceNext rH.faceNext
        (fun x ↦ (hfn_eq x).symm) _ _).mp hsc
  · have hH : ¬ (IsPlaneStraightLineDrawing H νH ∧ H.Connected ∧ H.edgeSet.Nonempty) :=
      fun h ↦ hG ⟨hP_iff.mp h.1, hC_iff.mp h.2.1, hE_iff.mp h.2.2⟩
    simp only [planeUnboundedCellSize, hG, hH, ↓reduceDIte]

/-- For a plane straight-line drawing, `unboundedCellSize` agrees with `planeUnboundedCellSize`. -/
theorem unboundedCellSize_eq_planeUnboundedCellSize [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) :
    unboundedCellSize G ν = planeUnboundedCellSize G ν := by
  have hempty : CrossingPoints G ν = ∅ := by
    ext p
    simp only [mem_crossingPoints_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u₁, v₁, u₂, v₂, h₁, h₂, hne, hp₁, hp₂⟩
    exact hP.not_edgesCross h₁ h₂ hne ⟨p, hp₁, hp₂⟩
  have hEmpty : IsEmpty ↥(CrossingPoints G ν) := ⟨fun p ↦ by rw [hempty] at p; exact p.2⟩
  have hfin : Finite (PlanarizedVert G ν) := inferInstance
  have hEq : unboundedCellSize G ν =
      @planeUnboundedCellSize _ hfin (planarizedGraph G ν) (planarizedPos G ν) := by
    simp only [unboundedCellSize, hfin, ↓reduceDIte]
  rw [hEq]
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  let e : G ≃g planarizedGraph G ν :=
    { toFun := Sum.inl
      invFun := Sum.elim id (fun p ↦ (hEmpty.false p).elim)
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        cases x with | inl v => rfl | inr p => exact (hEmpty.false p).elim
      map_rel_iff' := by
        intro u v
        change (planarizedGraph G ν).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v
        constructor
        · intro hadj
          rcases hadj.2.1 with ⟨a, b, hab, hu, hv⟩
          have hmem : ∀ w : V, ν w ∈ segment ℝ (ν a) (ν b) → w = a ∨ w = b := by
            intro w hw
            rw [segment_eq_image_lineMap] at hw
            obtain ⟨t, ht, hteq⟩ := hw
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · left; exact hD.1 (by simpa using hteq.symm)
            · rcases eq_or_lt_of_le ht.2 with rfl | ht1
              · right; exact hD.1 (by simpa using hteq.symm)
              · exfalso
                exact hD.2 hab w (by rw [openSegment_eq_image_lineMap]; exact ⟨t, ⟨ht0, ht1⟩, hteq⟩)
          rcases hmem u hu with rfl | rfl <;> rcases hmem v hv with rfl | rfl
          · exact (hadj.1 rfl).elim
          · exact hab
          · exact hab.symm
          · exact (hadj.1 rfl).elim
        · intro huv
          refine ⟨fun h ↦ huv.ne (Sum.inl.inj h),
            ⟨u, v, huv, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩, fun c hc ↦ ?_⟩
          cases c with
          | inl w => exact hD.2 huv w hc
          | inr p => exact (hEmpty.false p).elim }
  exact planeUnboundedCellSize_ofIso e (fun _ ↦ rfl)

end FaceSizesAndUnboundedCell

end Papers.arxiv_1908_06504

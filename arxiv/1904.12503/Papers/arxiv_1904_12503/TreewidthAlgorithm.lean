module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Philipp Fischbeck, Tobias
   Friedrich, Maximilian Katzmann, "Solving Vertex Cover in Polynomial Time on Hyperbolic Random
   Graphs", arXiv:1904.12503, https://arxiv.org/abs/1904.12503. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_1904_12503.GraphWidth
public import Papers.arxiv_1904_12503.TreewidthDP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelAppend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import Mathlib.Tactic.Linarith

/-!
# Dominance Reduction and Fixed-Parameter Tractable Vertex Cover Algorithms

This module combines polynomial-time tie-broken vertex dominance reduction (`orderedDominantList`,
`dominanceResidual`) with our single-exponential treewidth solver (`TreewidthDP`) to yield uniform
deterministic multi-tape Turing machines and `Cslib.Complexity.FPT` memberships:

* `vertexCover_mem_FPT_treewidth` and `exists_tm_decide_vertexCover_treewidth`:
  `Cslib.Complexity.VertexCover ∈ Cslib.Complexity.FPT encVertexCoverInstance
    (fun x => x.graph.induced.treewidth)` in time `2 ^ (O(tw)) * poly(|x|)`.
* `exists_tm_vertexCoverNum_after_dominance`, `exists_tm_decide_vertexCover_after_dominance`, and
  `vertexCover_mem_FPT_dominance_treewidth`: exact Vertex Cover optimization and decision in time
  `2 ^ (O(tw(G'))) * poly(|G|)` where `G' = dominanceResidual G`.
* `exists_tm_minVertexCover_after_dominance`: self-reduction Turing machine outputting an explicit
  duplicate-free minimum-cardinality vertex cover `S : List ℕ` in time
  `2 ^ (O(tw(G'))) * poly(|G|)`.
-/

public section

namespace Papers.arxiv_1904_12503

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Executable Polynomial-Time Dominance Reduction -/

/-- Degree of vertex `u` inside `G.induced`. -/
@[expose] def degIn (G : Graph) (u : ℕ) : ℕ :=
  (G.distinctVertices.filter fun w => G.adjBool u w).length

/-- Boolean test checking whether `u` dominates `v` in `G.induced` (`N[v] ⊆ N[u]`). -/
@[expose] def dominatesBool (G : Graph) (u v : ℕ) : Bool :=
  G.adjBool u v &&
    G.distinctVertices.all fun w => !G.adjBool v w || decide (w = u) || G.adjBool u w

/-- Tie-broken set of simultaneously removable dominant vertices of `G`, ordered by `degIn` and
breaking degree ties by first appearance in `G.distinctVertices`. -/
@[expose] def orderedDominantList (G : Graph) : List ℕ :=
  let V := G.distinctVertices
  V.filter fun u => V.any fun v =>
    dominatesBool G u v &&
      (decide (degIn G v < degIn G u) ||
        (decide (degIn G v = degIn G u) && decide (V.idxOf u < V.idxOf v)))

/-- Residual graph `G'` obtained after removing `orderedDominantList G`. -/
@[expose] def dominanceResidual (G : Graph) : Graph :=
  let rem := sdiffList G.distinctVertices (orderedDominantList G)
  { vertices := rem
    edges := G.edges.filter fun e => memListBool rem e.1 && memListBool rem e.2 }

lemma orderedDominantList_nodup (G : Graph) : (orderedDominantList G).Nodup :=
  G.nodup_distinctVertices.filter _

lemma orderedDominantList_subset (G : Graph) :
    ∀ v ∈ orderedDominantList G, v ∈ G.vertices := fun _ hv =>
  G.mem_distinctVertices.mp (List.mem_filter.mp hv).1

lemma dominanceResidual_vertices_nodup (G : Graph) : (dominanceResidual G).vertices.Nodup :=
  nodup_sdiffList G.nodup_distinctVertices _

lemma mem_dominanceResidual_vertices {G : Graph} {v : ℕ} :
    v ∈ (dominanceResidual G).vertices ↔ v ∈ G.vertices ∧ v ∉ orderedDominantList G := by
  simp [dominanceResidual, Graph.mem_distinctVertices]

lemma dominanceResidual_adj_iff {G : Graph} {u v : ℕ}
    (hu : u ∈ (dominanceResidual G).vertices) (hv : v ∈ (dominanceResidual G).vertices) :
    (dominanceResidual G).toSimpleGraph.Adj u v ↔ G.toSimpleGraph.Adj u v := by
  simp only [Graph.toSimpleGraph_adj, dominanceResidual, List.mem_filter, Bool.and_eq_true,
    memListBool_eq_true_iff] at hu hv ⊢
  exact ⟨fun ⟨hne, h⟩ => ⟨hne, h.imp And.left And.left⟩,
    fun ⟨hne, h⟩ => ⟨hne, h.imp (fun he => ⟨he, hu, hv⟩) (fun he => ⟨he, hv, hu⟩)⟩⟩

@[fun_prop]
private lemma computableInPolyTime_degIn :
    ComputableInPolyTime (fun p : Graph × ℕ => degIn p.1 p.2)
      (encPair encGraph encNat) encUnary := by
  unfold degIn
  have hflt : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.distinctVertices.filter fun w => p.1.adjBool p.2 w)
      (encPair encGraph encNat) (encList encNat) := by fun_prop
  exact (length_list encNat).comp hflt

@[fun_prop]
private lemma computableInPolyTime_dominatesBool :
    ComputableInPolyTime (fun x : (Graph × ℕ) × ℕ => dominatesBool x.1.1 x.1.2 x.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  unfold dominatesBool; fun_prop

/-- `orderedDominantList` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_orderedDominantList :
    ComputableInPolyTime orderedDominantList encGraph (encList encNat) := by
  unfold orderedDominantList
  have hdv : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) := by fun_prop
  apply filterWithInput hdv
  let encU := encPair encGraph encNat
  have hu := id' (encIn := encU)
  apply anyWithInput (hdv.comp hu.fst')
  let encV := encPair encU encNat
  have hv := id' (encIn := encV)
  have hG := hv.fst'.fst'
  have hu_v := hv.fst'.snd'
  have hv_v := hv.snd'
  have hdom := computableInPolyTime_dominatesBool.comp hv
  have hdu := computableInPolyTime_degIn.comp hv.fst'
  have hdv_d := computableInPolyTime_degIn.comp (hG.prod hv_v)
  have hV := hdv.comp hG
  have hiu := idxOfWithInput hV hu_v
  have hiv := idxOfWithInput hV hv_v
  exact bool_and' hdom
    (bool_or' (unary_lt' hdv_d hdu) (bool_and' (hdv_d.decide_eq' hdu) (unary_lt' hiu hiv)))

/-- `dominanceResidual` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dominanceResidual :
    ComputableInPolyTime dominanceResidual encGraph encGraph := by
  unfold dominanceResidual
  have hdv : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) := by fun_prop
  have hrem :=
    computableInPolyTime_sdiffList.comp (hdv.prod computableInPolyTime_orderedDominantList)
  have hm := computableInPolyTime_memListBool encNat (by fun_prop)
  have hedges : ComputableInPolyTime
      (fun G : Graph => G.edges.filter fun e =>
        memListBool (sdiffList G.distinctVertices (orderedDominantList G)) e.1 &&
          memListBool (sdiffList G.distinctVertices (orderedDominantList G)) e.2)
      encGraph (encList (encPair encNat encNat)) := by
    apply filterWithInput (by fun_prop)
    have hr := id' (encIn := encPair encGraph (encPair encNat encNat))
    exact bool_and' (hm.comp ((hrem.comp hr.fst').prod hr.snd'.fst'))
      (hm.comp ((hrem.comp hr.fst').prod hr.snd'.snd'))
  exact encGraph_mk_polyTime hrem hedges

private lemma degIn_eq_degree (G : Graph) [DecidableRel G.induced.Adj]
    (u : {v // v ∈ G.vertices}) : degIn G u.1 = G.induced.degree u := by
  unfold degIn
  rw [← List.toFinset_card_of_nodup (G.nodup_distinctVertices.filter _),
    SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  let f : {v // v ∈ G.vertices} ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hnf : (Set.toFinset (G.induced.neighborSet u)).map f =
      (G.distinctVertices.filter fun w => G.adjBool u.1 w).toFinset := by
    ext x
    simp only [Finset.mem_map, Set.mem_toFinset, SimpleGraph.mem_neighborSet, Graph.induced_adj,
      List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices, Graph.adjBool_eq_true_iff,
      f, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨w, hadj, he⟩ => he ▸ ⟨w.2, hadj⟩, fun ⟨hx, hadj⟩ => ⟨⟨x, hx⟩, hadj, rfl⟩⟩
  rw [← hnf, Finset.card_map]

private lemma dominatesBool_eq_true_iff (G : Graph) (u v : {w // w ∈ G.vertices}) :
    dominatesBool G u.1 v.1 = true ↔ Dominates G.induced u v := by
  simp only [dominatesBool, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff,
    Graph.mem_distinctVertices, dominates_iff, Graph.induced_adj, Subtype.forall]
  constructor
  · rintro ⟨huv, hall⟩
    refine ⟨huv, fun w hw hvw hwu => ?_⟩
    rcases hall w hw with (hn | heq) | huw
    · exact absurd hvw hn
    · exact absurd (Subtype.ext heq) hwu
    · exact huw
  · rintro ⟨huv, hsub⟩
    refine ⟨huv, fun w hw => ?_⟩
    by_cases hvw : G.toSimpleGraph.Adj v.1 w
    · by_cases hwu : w = u.1
      · exact Or.inl (Or.inr hwu)
      · exact Or.inr (hsub w hw hvw fun h => hwu (congrArg Subtype.val h))
    · exact Or.inl (Or.inl hvw)

/-- **Bridge between `orderedDominantList`/`dominanceResidual` and `orderedDominantSet`**:
whenever `φ : G.induced ≃g H` preserves vertex ordering against `G.distinctVertices.idxOf`,
`orderedDominantList G` maps bijectively onto `orderedDominantSet H` and
`(dominanceResidual G).induced` is isomorphic to `H.induce ((orderedDominantSet H : Set V)ᶜ)`. -/
theorem dominanceResidual_iso_of_orderIso {V : Type*} [Fintype V] [LinearOrder V]
    {G : Graph} {H : SimpleGraph V} [DecidableRel H.Adj] (φ : G.induced ≃g H)
    (hord : ∀ a b : {v // v ∈ G.vertices},
      G.distinctVertices.idxOf a.1 < G.distinctVertices.idxOf b.1 ↔ φ a < φ b) :
    (∀ u : {v // v ∈ G.vertices},
      u.1 ∈ orderedDominantList G ↔ φ u ∈ orderedDominantSet H) ∧
    Nonempty ((dominanceResidual G).induced ≃g H.induce ((orderedDominantSet H : Set V)ᶜ)) := by
  classical
  have hdeg : ∀ a : {v // v ∈ G.vertices}, degIn G a.1 = H.degree (φ a) := fun a => by
    rw [degIn_eq_degree]
    convert (φ.degree_eq a).symm
  have hdom : ∀ a b : {v // v ∈ G.vertices},
      dominatesBool G a.1 b.1 = true ↔ Dominates H (φ a) (φ b) := fun a b => by
    rw [dominatesBool_eq_true_iff]
    refine ⟨fun ⟨hab, hsub⟩ => ⟨φ.map_rel_iff.mpr hab, fun z hbz hza => ?_⟩,
      fun ⟨hab, hsub⟩ => ⟨φ.map_rel_iff.mp hab, fun c hbc hca =>
        φ.map_rel_iff.mp (hsub (φ c) (φ.map_rel_iff.mpr hbc) (φ.injective.ne hca))⟩⟩
    obtain ⟨c, rfl⟩ := φ.surjective z
    exact φ.map_rel_iff.mpr (hsub c (φ.map_rel_iff.mp hbz) fun h => hza (congrArg φ h))
  have hmem : ∀ u : {v // v ∈ G.vertices},
      u.1 ∈ orderedDominantList G ↔ φ u ∈ orderedDominantSet H := by
    intro u
    simp only [orderedDominantList, List.mem_filter, Graph.mem_distinctVertices, u.2, true_and,
      List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rw [show (φ u ∈ orderedDominantSet H) ↔ ∃ z : V, Dominates H (φ u) z ∧
        (H.degree z < H.degree (φ u) ∨ H.degree z = H.degree (φ u) ∧ φ u < z) from by
      simp only [mem_orderedDominantSet_iff, dominates_iff, and_assoc]]
    constructor
    · rintro ⟨v, hv, hd, hlt⟩
      refine ⟨φ ⟨v, hv⟩, (hdom u ⟨v, hv⟩).mp hd, ?_⟩
      rwa [hdeg u, hdeg ⟨v, hv⟩, hord u ⟨v, hv⟩] at hlt
    · rintro ⟨z, hd, hlt⟩
      obtain ⟨v, rfl⟩ := φ.surjective z
      refine ⟨v.1, v.2, (hdom u v).mpr hd, ?_⟩
      rwa [hdeg u, hdeg v, hord u v]
  refine ⟨hmem, ⟨?_⟩⟩
  refine
    { toFun := fun x =>
        have hx := mem_dominanceResidual_vertices.mp x.2
        ⟨φ ⟨x.1, hx.1⟩, fun hm => hx.2 ((hmem ⟨x.1, hx.1⟩).mpr hm)⟩
      invFun := fun y =>
        let a := φ.symm y.1
        ⟨a.1, mem_dominanceResidual_vertices.mpr
          ⟨a.2, fun hm => y.2 (by simpa [a] using (hmem a).mp hm)⟩⟩
      left_inv := fun x => Subtype.ext <|
        congrArg (Subtype.val : {v // v ∈ G.vertices} → ℕ)
          (φ.symm_apply_apply ⟨x.1, (mem_dominanceResidual_vertices.mp x.2).1⟩)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
      map_rel_iff' := fun {x₁ x₂} => by
        change H.Adj (φ ⟨x₁.1, _⟩) (φ ⟨x₂.1, _⟩) ↔
          (dominanceResidual G).toSimpleGraph.Adj x₁.1 x₂.1
        rw [φ.map_rel_iff, Graph.induced_adj, dominanceResidual_adj_iff x₁.2 x₂.2] }

/-- **Exact soundness of `orderedDominantList` and `dominanceResidual` for Vertex Cover**:
removing `orderedDominantList G` preserves minimum vertex-cover size additively and lifts any
vertex cover of `dominanceResidual G` to a vertex cover of `G`. -/
theorem dominanceResidual_vertexCover_sound (G : Graph) :
    G.vertexCoverNum = (orderedDominantList G).length + (dominanceResidual G).vertexCoverNum ∧
      ∀ S' : List ℕ, S'.Nodup → (∀ v ∈ S', v ∈ (dominanceResidual G).vertices) →
        VertexCover.isCover (dominanceResidual G) S' = true →
        (orderedDominantList G ++ S').Nodup ∧
          (∀ v ∈ orderedDominantList G ++ S', v ∈ G.vertices) ∧
          VertexCover.isCover G (orderedDominantList G ++ S') = true := by
  classical
  let W := {v // v ∈ G.vertices}
  have hidx_inj : Function.Injective (fun a : W => G.distinctVertices.idxOf a.1) := by
    intro a b h
    have ha := G.mem_distinctVertices.mpr a.2
    have hb := G.mem_distinctVertices.mpr b.2
    have hlt_a := List.idxOf_lt_length_of_mem ha
    have hlt_b := List.idxOf_lt_length_of_mem hb
    have hga : G.distinctVertices[G.distinctVertices.idxOf a.1] = a.1 := List.getElem_idxOf hlt_a
    have hgb : G.distinctVertices[G.distinctVertices.idxOf b.1] = b.1 := List.getElem_idxOf hlt_b
    exact Subtype.ext (by rw [← hga, ← hgb]; simp [h])
  let _ : LinearOrder W := LinearOrder.lift' (fun a : W => G.distinctVertices.idxOf a.1) hidx_inj
  obtain ⟨hmem, ⟨iso⟩⟩ := dominanceResidual_iso_of_orderIso
    (SimpleGraph.Iso.refl : G.induced ≃g G.induced) (fun _ _ => Iff.rfl)
  have hvc_eq := orderedDominantSet_vertexCover_sound G.induced
  have hcard_dom : (orderedDominantList G).length = (orderedDominantSet G.induced).card := by
    rw [← List.toFinset_card_of_nodup (orderedDominantList_nodup G)]
    let f : W ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Finset.card_map f]
    congr 1; ext x
    simp only [List.mem_toFinset, Finset.mem_map, f, Function.Embedding.coeFn_mk]
    exact ⟨fun hx => ⟨⟨x, orderedDominantList_subset G x hx⟩, (hmem _).mp hx, rfl⟩,
      fun ⟨w, hw, he⟩ => he ▸ (hmem w).mpr hw⟩
  refine ⟨?_, fun S' hnd hsub hcov => ?_⟩
  · change G.induced.vertexCoverNum.toNat =
      (orderedDominantList G).length + (dominanceResidual G).induced.vertexCoverNum.toNat
    rw [hvc_eq, ← SimpleGraph.vertexCoverNum_congr iso, ← hcard_dom,
      ENat.toNat_add (ENat.natCast_ne_top _) SimpleGraph.vertexCoverNum_ne_top_of_finite,
      ENat.toNat_natCast]
  · have hnd' : (orderedDominantList G ++ S').Nodup := List.nodup_append.mpr
      ⟨orderedDominantList_nodup G, hnd, fun a ha b hb he =>
        (mem_dominanceResidual_vertices.mp (hsub b hb)).2 (he ▸ ha)⟩
    have hsub' : ∀ v ∈ orderedDominantList G ++ S', v ∈ G.vertices := fun v hv =>
      (List.mem_append.mp hv).elim (orderedDominantList_subset G v)
        fun hs => (mem_dominanceResidual_vertices.mp (hsub v hs)).1
    refine ⟨hnd', hsub', VertexCover.isCover_eq_true_iff.mpr fun u hu v hv hadj => ?_⟩
    by_cases huD : u ∈ orderedDominantList G
    · exact Or.inl (List.mem_append_left _ huD)
    · by_cases hvD : v ∈ orderedDominantList G
      · exact Or.inr (List.mem_append_left _ hvD)
      · have hur := mem_dominanceResidual_vertices.mpr ⟨hu, huD⟩
        have hvr := mem_dominanceResidual_vertices.mpr ⟨hv, hvD⟩
        have hadj' := (dominanceResidual_adj_iff hur hvr).mpr hadj
        exact ((VertexCover.isCover_eq_true_iff.mp hcov) u hur v hvr hadj').imp
          (List.mem_append_right _) (List.mem_append_right _)

private def IsMinVC (G : Graph) (C : Finset {v // v ∈ G.vertices}) : Prop :=
  G.induced.IsVertexCover (C : Set {v // v ∈ G.vertices}) ∧ C.card = G.vertexCoverNum

private lemma exists_isMinVC (G : Graph) : ∃ C, IsMinVC G C :=
  G.vertexCoverNum_mem_VertexCover

private lemma graph_vertexCoverNum_le_card {G : Graph}
    {C : Finset {v // v ∈ G.vertices}}
    (hC : G.induced.IsVertexCover (C : Set {v // v ∈ G.vertices})) :
    G.vertexCoverNum ≤ C.card :=
  G.vertexCoverNum_le_of_mem_VertexCover ⟨C, hC, rfl⟩

private lemma cits_mono {α β : Type} {f : α → β} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {t₁ s₁ t₂ s₂ : α → ℕ} (h : ComputableInTimeAndSpace f encA encB t₁ s₁)
    (ht : ∀ a, t₁ a ≤ t₂ a) (hs : ∀ a, s₁ a ≤ s₂ a) :
    ComputableInTimeAndSpace f encA encB t₂ s₂ := by
  obtain ⟨k, S, hfin, tm, htm⟩ := h
  exact ⟨k, S, hfin, tm, fun a => ⟨(htm a).1, (htm a).2.1.mono (ht a), (htm a).2.2.mono (hs a)⟩⟩

/-! ### Part 2: FPT Turing Machines and `Cslib.Complexity.FPT` Memberships -/

/-- Boolean decider for `Cslib.Complexity.VertexCover` from `Graph.vertexCoverNum`. -/
@[expose] def decideVertexCoverFromNum (x : VertexCoverInstance) (vc : ℕ) : Bool :=
  decide (vc ≤ x.k) && decide (x.k ≤ x.graph.distinctVertices.length)

lemma decideVertexCoverFromNum_spec (x : VertexCoverInstance) (vc : ℕ) :
    decideVertexCoverFromNum x vc = true ↔ vc ≤ x.k ∧ x.k ≤ x.graph.distinctVertices.length := by
  simp [decideVertexCoverFromNum, Bool.and_eq_true]
lemma decideVertexCoverFromNum_eq_true_iff (x : VertexCoverInstance) :
    decideVertexCoverFromNum x x.graph.vertexCoverNum = true ↔ x ∈ VertexCover := by
  rcases x with ⟨G, k⟩
  rw [decideVertexCoverFromNum_spec, Graph.length_distinctVertices]
  refine ⟨fun ⟨hvc, hk⟩ => ?_, ?_⟩
  · classical
    obtain ⟨C, hC_cov, hC_card⟩ := exists_isMinVC G
    refine (mem_VertexCover_iff_exists_card_le (x := ⟨G, k⟩)).mpr
      ⟨hk, C.map ⟨Subtype.val, Subtype.val_injective⟩,
        fun v hv => by obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2,
        fun u hu v hv hadj => (hC_cov (show G.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj)).imp
          (Finset.mem_map_of_mem _) (Finset.mem_map_of_mem _),
        by rwa [Finset.card_map, hC_card]⟩
  · intro hmem
    exact ⟨G.vertexCoverNum_le_of_mem_VertexCover hmem,
      (mem_VertexCover_iff_exists_card_le.mp hmem).1⟩

/-- Compose a poly-time preprocessing step before an exponential-in-parameter computation and a
poly-time postprocessing step into a single deterministic multi-tape Turing machine. -/
private lemma wrap_exp_tm {α β γ δ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {encD : δ ↪ List Bool}
    {pre : α → β} {core : β → γ} {post : α × γ → δ} {κ : β → ℕ}
    {C₁ C₂ C₃ : ℕ} (_ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (_ : 1 ≤ C₃)
    (hpre : ComputableInPolyTime pre encA encB)
    (hcore : ComputableInTimeAndSpace core encB encC
      (fun b => C₁ * 2 ^ (C₂ * κ b) * ((encB b).length + 1) ^ C₃)
      (fun b => C₁ * 2 ^ (C₂ * κ b) * ((encB b).length + 1) ^ C₃))
    (hpost : ComputableInPolyTime post (encPair encA encC) encD) :
    ∃ K₁ K₂ K₃ : ℕ, 1 ≤ K₁ ∧ 1 ≤ K₂ ∧ 1 ≤ K₃ ∧
      ComputableInTimeAndSpace (fun a => post (a, core (pre a))) encA encD
        (fun a => K₁ * 2 ^ (K₂ * κ (pre a)) * ((encA a).length + 1) ^ K₃)
        (fun a => K₁ * 2 ^ (K₂ * κ (pre a)) * ((encA a).length + 1) ^ K₃) := by
  obtain ⟨c₁, d₁, k₁, S₁, _, tm₁, h₁⟩ := Internal.NormalForm.polyTime (id'.prod hpre)
  obtain ⟨Cc, hCc, kc, Sc, _, tmc, hc⟩ := Internal.NormalForm.exactBounds hcore
  obtain ⟨c₂, d₂, k₂, S₂, _, tm₂, h₂⟩ := Internal.NormalForm.polyTime hpost
  obtain ⟨cs, ds, ks, Ss, _, tms, hs⟩ := Internal.NormalForm.polyTime (snd encA encB)
  let Kc := cs + Cc * (C₁ + 1) + 6 * max ks kc + 30
  have hcs : ComputableInTimeAndSpace (fun p : α × β => core p.2) (encPair encA encB) encC
      (fun p => Kc * 2 ^ (C₂ * κ p.2) * ((encPair encA encB p).length + 1) ^ (ds + C₃))
      (fun p => Kc * 2 ^ (C₂ * κ p.2) * ((encPair encA encB p).length + 1) ^ (ds + C₃)) := by
    refine ⟨_, _, inferInstance, tmc.comp tms true, fun p => ?_⟩
    let L := (encPair encA encB p).length; let P := 2 ^ (C₂ * κ p.2)
    let Q := P * (L + 1) ^ (ds + C₃); have hP1 : 1 ≤ P := Nat.one_le_two_pow
    have hbL : (encB p.2).length ≤ L := by simp [L, length_encPair]
    have hbC : ((encB p.2).length + 1) ^ C₃ ≤ (L + 1) ^ (ds + C₃) :=
      (Nat.pow_le_pow_left (Nat.succ_le_succ hbL) C₃).trans
        (Nat.pow_le_pow_right (Nat.succ_pos L) (Nat.le_add_left _ _))
    have h1Q : 1 ≤ Q := Nat.mul_pos hP1 (Nat.one_le_pow _ _ (Nat.succ_pos L))
    have ht1 : cs * (L + 1) ^ ds ≤ cs * Q :=
      (Nat.mul_le_mul_left cs (Nat.pow_le_pow_right (Nat.succ_pos L) (Nat.le_add_right _ _))).trans
        (Nat.mul_le_mul_left cs (Nat.le_mul_of_pos_left _ hP1))
    have ht2 : Cc * (C₁ * P * ((encB p.2).length + 1) ^ C₃ + 1) ≤ Cc * (C₁ + 1) * Q :=
      (Nat.mul_le_mul_left Cc (add_le_add
        ((Nat.mul_le_mul_left (C₁ * P) hbC).trans_eq (mul_assoc _ _ _)) h1Q)).trans_eq (by ring)
    have hbQ : (encB p.2).length ≤ Q := (hbL.trans (Nat.le_succ L)).trans
      ((Nat.le_self_pow (by omega) (L + 1)).trans (Nat.le_mul_of_pos_left _ hP1))
    have hctrl : 6 * max ks kc + 25 ≤ (6 * max ks kc + 25) * Q := Nat.le_mul_of_pos_right _ h1Q
    have hKQ : Kc * P * (L + 1) ^ (ds + C₃) =
        cs * Q + Cc * (C₁ + 1) * Q + 5 * Q + (6 * max ks kc + 25) * Q := by dsimp [Kc, Q]; ring
    have hrc := ((hs p).comp (hc p.2) true).computesInTimeAndSpace
    refine ⟨hrc.1, hrc.2.1.mono ?_, hrc.2.2.mono ?_⟩
    · calc cs * (L + 1) ^ ds + Cc * (C₁ * P * ((encB p.2).length + 1) ^ C₃ + 1) +
            4 * (encB p.2).length + 9
          ≤ cs * Q + Cc * (C₁ + 1) * Q + 5 * Q + (6 * max ks kc + 25) * Q :=
            add_le_add (add_le_add (add_le_add ht1 ht2)
              (by calc 4 * (encB p.2).length ≤ 4 * Q := Nat.mul_le_mul_left 4 hbQ
                    _ ≤ 5 * Q := Nat.mul_le_mul_right Q (by decide)))
              ((show 9 ≤ 6 * max ks kc + 25 by omega).trans hctrl)
        _ = Kc * P * (L + 1) ^ (ds + C₃) := hKQ.symm
    · calc cs * (L + 1) ^ ds + Cc * (C₁ * P * ((encB p.2).length + 1) ^ C₃ + 1) +
            5 * (encB p.2).length + (6 * max ks kc + 20)
          ≤ cs * Q + Cc * (C₁ + 1) * Q + 5 * Q + (6 * max ks kc + 25) * Q :=
            add_le_add (add_le_add (add_le_add ht1 ht2) (Nat.mul_le_mul_left 5 hbQ))
              ((show 6 * max ks kc + 20 ≤ 6 * max ks kc + 25 by omega).trans hctrl)
        _ = Kc * P * (L + 1) ^ (ds + C₃) := hKQ.symm
  -- Frame `fst` and attach `core ∘ snd` via `appendTM`!
  obtain ⟨cfr, dfr, kfr, Sfr, _, tmfr, hfr⟩ :=
    Internal.NormalForm.polyTime (ComputableInPolyTime.frame.comp
      ((fst encA encB).of_enc_eq (encD := encBits) fun _ => rfl))
  obtain ⟨Ccs, hCcs, kcs, Scs, _, tmcs, hcs_t⟩ := Internal.NormalForm.exactBounds hcs
  let C_p := cfr + Ccs * (Kc + 1) + 2 * max kfr kcs + 1
  let D_p := dfr + ds + C₃
  have hpair : ∀ p : α × β,
      (appendTM tmfr tmcs).ComputesTidilyInTimeAndSpace (encPair encA encB p)
        (encPair encA encC (p.1, core p.2))
        (C_p * 2 ^ (C₂ * κ p.2) * ((encPair encA encB p).length + 1) ^ D_p)
        (C_p * 2 ^ (C₂ * κ p.2) * ((encPair encA encB p).length + 1) ^ D_p) := by
    intro p
    have happ := (hfr p).append (hcs_t p)
    let L := (encPair encA encB p).length
    let P := 2 ^ (C₂ * κ p.2)
    let Q := P * (L + 1) ^ D_p
    have hP1 : 1 ≤ P := Nat.one_le_two_pow
    have hM1 : 1 ≤ (L + 1) ^ D_p := Nat.one_le_pow _ _ (by omega)
    have hd1 : (L + 1) ^ dfr ≤ (L + 1) ^ D_p :=
      Nat.pow_le_pow_right (by omega) (by dsimp [D_p]; omega)
    have hd2 : (L + 1) ^ (ds + C₃) ≤ (L + 1) ^ D_p :=
      Nat.pow_le_pow_right (by omega) (by dsimp [D_p]; omega)
    have ht1 : cfr * (L + 1) ^ dfr ≤ cfr * Q :=
      (Nat.mul_le_mul_left _ hd1).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hP1))
    have ht2 : Ccs * (Kc * P * (L + 1) ^ (ds + C₃) + 1) ≤ Ccs * (Kc + 1) * Q := by
      have hm1 : Kc * P * (L + 1) ^ (ds + C₃) ≤ Kc * Q :=
        (Nat.mul_le_mul_left _ hd2).trans_eq (by dsimp [Q]; ring)
      have hm2 : 1 ≤ Q := Nat.mul_pos hP1 hM1
      calc Ccs * (Kc * P * (L + 1) ^ (ds + C₃) + 1)
          ≤ Ccs * (Kc * Q + Q) := Nat.mul_le_mul_left Ccs (add_le_add hm1 hm2)
        _ = Ccs * (Kc + 1) * Q := by ring
    have hmk : 2 * max kfr kcs ≤ (2 * max kfr kcs) * Q :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos hP1 hM1)
    have hCpQ : C_p * P * (L + 1) ^ D_p =
        cfr * Q + Ccs * (Kc + 1) * Q + (2 * max kfr kcs) * Q + Q := by dsimp [C_p, Q]; ring
    refine happ.mono ?_ ?_
    · calc cfr * (L + 1) ^ dfr + Ccs * (Kc * P * (L + 1) ^ (ds + C₃) + 1)
          ≤ cfr * Q + Ccs * (Kc + 1) * Q + (2 * max kfr kcs) * Q + Q :=
            (Nat.le_add_right_of_le (Nat.le_add_right_of_le (add_le_add ht1 ht2)))
        _ = C_p * P * (L + 1) ^ D_p := hCpQ.symm
    · calc cfr * (L + 1) ^ dfr + Ccs * (Kc * P * (L + 1) ^ (ds + C₃) + 1) + 2 * max kfr kcs
          ≤ cfr * Q + Ccs * (Kc + 1) * Q + (2 * max kfr kcs) * Q + Q :=
            Nat.le_add_right_of_le (add_le_add (add_le_add ht1 ht2) hmk)
        _ = C_p * P * (L + 1) ^ D_p := hCpQ.symm
  let tm_all := (tm₂.comp (appendTM tmfr tmcs) true).comp tm₁ true
  let K₂ := C₂ * (d₂ + 1)
  let K₃ := (d₁ + 1) * (D_p + 1) * (d₂ + 1)
  let Kctrl := 6 * max (max kfr kcs) k₂ + 6 * max k₁ (max (max kfr kcs) k₂ + 2) + 64
  let B_p := C_p * (c₁ + 1) ^ D_p
  let B_2 := c₂ * (B_p + 1) ^ d₂
  let K₁ := 12 * c₁ + 12 * B_p + 12 * B_2 + Kctrl + 1
  refine ⟨K₁, K₂, K₃, by dsimp [K₁]; omega,
    Nat.mul_pos hC₂ (Nat.succ_pos _),
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _),
    _, _, inferInstance, tm_all, fun a => ?_⟩
  have hpm' := hpair (a, pre a)
  have hrun := ((h₁ a).comp (hpm'.comp (h₂ (a, core (pre a))) true) true).computesInTimeAndSpace
  let La := (encA a).length
  let P := 2 ^ (C₂ * κ (pre a))
  let Q := 2 ^ (K₂ * κ (pre a)) * (La + 1) ^ K₃
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hLp : (encPair encA encB (a, pre a)).length + 1 ≤ (c₁ + 1) * (La + 1) ^ d₁ := by
    rw [add_mul, one_mul]
    exact add_le_add (h₁ a).length_output_le (Nat.one_le_pow _ _ (Nat.succ_pos La))
  have hBp : C_p * P * ((encPair encA encB (a, pre a)).length + 1) ^ D_p ≤
      B_p * P * (La + 1) ^ (d₁ * D_p) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLp D_p)).trans_eq (by
      dsimp [B_p]; rw [Nat.mul_pow, ← pow_mul]; ring)
  have hLout : (encPair encA encC (a, core (pre a))).length + 1 ≤
      (B_p + 1) * P * (La + 1) ^ (d₁ * D_p) := by
    have h0 := hpm'.length_output_le.trans hBp
    have h1 : 1 ≤ P * (La + 1) ^ (d₁ * D_p) :=
      Nat.mul_pos hP1 (Nat.one_le_pow _ _ (Nat.succ_pos La))
    calc (encPair encA encC (a, core (pre a))).length + 1
        ≤ B_p * P * (La + 1) ^ (d₁ * D_p) + P * (La + 1) ^ (d₁ * D_p) := add_le_add h0 h1
      _ = (B_p + 1) * P * (La + 1) ^ (d₁ * D_p) := by ring
  have hd_le_K₃ : d₁ * D_p * d₂ ≤ K₃ :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ d₁) (Nat.le_succ D_p)) (Nat.le_succ d₂)
  have hB2 : c₂ * ((encPair encA encC (a, core (pre a))).length + 1) ^ d₂ ≤ B_2 * Q := by
    have hPd : 2 ^ (C₂ * κ (pre a) * d₂) ≤ 2 ^ (K₂ * κ (pre a)) :=
      Nat.pow_le_pow_right (by decide) (by
        have h : K₂ * κ (pre a) = C₂ * κ (pre a) * (d₂ + 1) := by dsimp [K₂]; ring
        rw [h]; exact Nat.mul_le_mul_left _ (Nat.le_succ d₂))
    have hLd : (La + 1) ^ (d₁ * D_p * d₂) ≤ (La + 1) ^ K₃ :=
      Nat.pow_le_pow_right (by omega) hd_le_K₃
    calc c₂ * ((encPair encA encC (a, core (pre a))).length + 1) ^ d₂
        ≤ c₂ * (((B_p + 1) * P * (La + 1) ^ (d₁ * D_p)) ^ d₂) :=
          Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hLout d₂)
      _ = B_2 * (P ^ d₂ * (La + 1) ^ (d₁ * D_p * d₂)) := by
          dsimp [B_2]; rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul]; ring
      _ ≤ B_2 * Q := by
          refine Nat.mul_le_mul_left B_2 (Nat.mul_le_mul ?_ hLd)
          dsimp [P]; rw [← pow_mul]; exact hPd
  have hPK : P ≤ 2 ^ (K₂ * κ (pre a)) :=
    Nat.pow_le_pow_right (by decide) (by
      have h : K₂ * κ (pre a) = C₂ * κ (pre a) * (d₂ + 1) := by dsimp [K₂]; ring
      rw [h]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos d₂))
  have h1K : 1 ≤ Q := Nat.mul_pos (hP1.trans hPK) (Nat.one_le_pow _ _ (by omega))
  have hBp' : C_p * P * ((encPair encA encB (a, pre a)).length + 1) ^ D_p ≤ B_p * Q := by
    have hd12 : d₁ * D_p ≤ K₃ :=
      (Nat.mul_le_mul (Nat.le_succ d₁) (Nat.le_succ D_p)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos d₂))
    calc C_p * P * ((encPair encA encB (a, pre a)).length + 1) ^ D_p
        ≤ B_p * P * (La + 1) ^ (d₁ * D_p) := hBp
      _ = B_p * (P * (La + 1) ^ (d₁ * D_p)) := mul_assoc _ _ _
      _ ≤ B_p * Q := Nat.mul_le_mul_left B_p
          (Nat.mul_le_mul hPK (Nat.pow_le_pow_right (Nat.succ_pos La) hd12))
  have hB1 : c₁ * (La + 1) ^ d₁ ≤ c₁ * Q := by
    have hd1K : d₁ ≤ K₃ :=
      (Nat.le_succ d₁).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos D_p)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos d₂)))
    exact (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right (by omega) hd1K)).trans
      (Nat.mul_le_mul_left c₁ (Nat.le_mul_of_pos_left _ (hP1.trans hPK)))
  have hLp_raw : (encPair encA encB (a, pre a)).length ≤ c₁ * Q :=
    (h₁ a).length_output_le.trans hB1
  have hLo_raw : (encPair encA encC (a, core (pre a))).length ≤ B_p * Q :=
    hpm'.length_output_le.trans hBp'
  have hK1Q : K₁ * 2 ^ (K₂ * κ (pre a)) * (La + 1) ^ K₃ =
      12 * (c₁ * Q) + 12 * (B_p * Q) + 12 * (B_2 * Q) + Kctrl * Q + Q := by
    dsimp [K₁, Q]; ring
  set t1 := c₁ * (La + 1) ^ d₁
  set tp := C_p * P * ((encPair encA encB (a, pre a)).length + 1) ^ D_p
  set t2 := c₂ * ((encPair encA encC (a, core (pre a))).length + 1) ^ d₂
  set lp := (encPair encA encB (a, pre a)).length
  set lo := (encPair encA encC (a, core (pre a))).length
  have h1s : t1 ≤ c₁ * Q := hB1
  have hps : tp ≤ B_p * Q := hBp'
  have h2s : t2 ≤ B_2 * Q := hB2
  have hlps : lp ≤ c₁ * Q := hLp_raw
  have hlos : lo ≤ B_p * Q := hLo_raw
  set M1 := max (max kfr kcs) k₂
  set M2 := max k₁ (M1 + 2)
  have hKc1 : 6 * M1 + 6 * M2 + 64 ≤ Kctrl * Q := Nat.le_mul_of_pos_right Kctrl h1K
  refine ⟨hrun.1, hrun.2.1.mono ?_, hrun.2.2.mono ?_⟩
  · change t1 + (tp + t2 + 4 * lo + 9) + 4 * lp + 9 ≤ K₁ * 2 ^ (K₂ * κ (pre a)) * (La + 1) ^ K₃
    rw [hK1Q]; set cQ := c₁ * Q; set bpQ := B_p * Q; set b2Q := B_2 * Q; set kQ := Kctrl * Q; omega
  · change t1 + (tp + t2 + 5 * lo + (6 * M1 + 20)) + 5 * lp + (6 * M2 + 20) ≤
      K₁ * 2 ^ (K₂ * κ (pre a)) * (La + 1) ^ K₃
    rw [hK1Q]; set cQ := c₁ * Q; set bpQ := B_p * Q; set b2Q := B_2 * Q; set kQ := Kctrl * Q; omega

/-- **Dominance + Treewidth Vertex Cover Optimization Turing Machine**:
a single deterministic multi-tape Turing machine computes `Graph.vertexCoverNum` in time and space
`≤ C₁ * 2 ^ (C₂ * (dominanceResidual G).induced.treewidth) * (|encGraph G| + 1) ^ C₃`. -/
theorem exists_tm_vertexCoverNum_after_dominance :
    ∃ C₁ C₂ C₃ : ℕ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ 1 ≤ C₃ ∧
      ComputableInTimeAndSpace Graph.vertexCoverNum encGraph encNat
        (fun G => C₁ * 2 ^ (C₂ * (dominanceResidual G).induced.treewidth) *
          ((encGraph G).length + 1) ^ C₃)
        (fun G => C₁ * 2 ^ (C₂ * (dominanceResidual G).induced.treewidth) *
          ((encGraph G).length + 1) ^ C₃) := by
  obtain ⟨C₁, C₂, C₃, h1, h2, h3, hvc⟩ := exists_tm_vertexCoverNum_treewidth
  have hpost : ComputableInPolyTime
      (fun p : Graph × ℕ => (orderedDominantList p.1).length + p.2)
      (encPair encGraph encNat) encNat := by
    have hp := id' (encIn := encPair encGraph encNat)
    have hdom := unary_to_binary.comp ((length_list encNat).comp
      (computableInPolyTime_orderedDominantList.comp hp.fst'))
    exact binary_add' hdom hp.snd'
  obtain ⟨K₁, K₂, K₃, hk1, hk2, hk3, htm⟩ := wrap_exp_tm h1 h2 h3
    computableInPolyTime_dominanceResidual hvc hpost
  have heq : (fun G : Graph => (orderedDominantList G).length +
      (dominanceResidual G).vertexCoverNum) = Graph.vertexCoverNum :=
    funext fun G => (dominanceResidual_vertexCover_sound G).1.symm
  rw [heq] at htm
  exact ⟨K₁, K₂, K₃, hk1, hk2, hk3, htm⟩

private lemma computableInPolyTime_decideVC :
    ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => decideVertexCoverFromNum p.1 p.2)
      (encPair encVertexCoverInstance encNat) encBool := by
  unfold decideVertexCoverFromNum
  have hp := id' (encIn := encPair encVertexCoverInstance encNat)
  have hk : ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => p.1.k)
      (encPair encVertexCoverInstance encNat) encNat := by fun_prop
  have hdv : ComputableInPolyTime
      (fun p : VertexCoverInstance × ℕ => p.1.graph.distinctVertices)
      (encPair encVertexCoverInstance encNat) (encList encNat) := by fun_prop
  have hn := unary_to_binary.comp ((length_list encNat).comp hdv)
  exact bool_and' (binary_le.comp (hp.snd'.prod hk)) (binary_le.comp (hk.prod hn))

/-- **Single-Exponential Treewidth Decision Turing Machine for `Cslib.Complexity.VertexCover`**. -/
theorem exists_tm_decide_vertexCover_treewidth :
    ∃ C₁ C₂ C₃ : ℕ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ 1 ≤ C₃ ∧
      DecidableInTimeAndSpace VertexCover encVertexCoverInstance
        (fun x => C₁ * 2 ^ (C₂ * x.graph.induced.treewidth) *
          ((encVertexCoverInstance x).length + 1) ^ C₃)
        (fun x => C₁ * 2 ^ (C₂ * x.graph.induced.treewidth) *
          ((encVertexCoverInstance x).length + 1) ^ C₃) := by
  obtain ⟨C₁, C₂, C₃, h1, h2, h3, hvc⟩ := exists_tm_vertexCoverNum_treewidth
  obtain ⟨K₁, K₂, K₃, hk1, hk2, hk3, htm⟩ := wrap_exp_tm h1 h2 h3
    (by fun_prop : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph)
    hvc computableInPolyTime_decideVC
  exact ⟨K₁, K₂, K₃, hk1, hk2, hk3, decidableInTimeAndSpace_iff.mpr
    ⟨_, htm, fun x => (decideVertexCoverFromNum_eq_true_iff x).symm⟩⟩

/-- **`VertexCover` is Fixed-Parameter Tractable parameterized by treewidth** in `CslibFrontier`'s
canonical class `Cslib.Complexity.FPT`. -/
theorem vertexCover_mem_FPT_treewidth :
    VertexCover ∈ FPT encVertexCoverInstance (fun x => x.graph.induced.treewidth) := by
  obtain ⟨C₁, C₂, C₃, h1, h2, h3, hvc⟩ := exists_tm_vertexCoverNum_treewidth
  obtain ⟨K₁, K₂, K₃, _, _, _, htm⟩ := wrap_exp_tm h1 h2 h3
    (by fun_prop : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph)
    hvc computableInPolyTime_decideVC
  exact mem_FPT_iff_computableInFPTTime.mpr
    ⟨_, htm.computableInFPTTime (F := fun k => K₁ * 2 ^ (K₂ * k)),
      fun x => (decideVertexCoverFromNum_eq_true_iff x).symm⟩

/-- **Dominance + Treewidth Decision Turing Machine for `Cslib.Complexity.VertexCover`**. -/
theorem exists_tm_decide_vertexCover_after_dominance :
    ∃ C₁ C₂ C₃ : ℕ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ 1 ≤ C₃ ∧
      DecidableInTimeAndSpace VertexCover encVertexCoverInstance
        (fun x => C₁ * 2 ^ (C₂ * (dominanceResidual x.graph).induced.treewidth) *
          ((encVertexCoverInstance x).length + 1) ^ C₃)
        (fun x => C₁ * 2 ^ (C₂ * (dominanceResidual x.graph).induced.treewidth) *
          ((encVertexCoverInstance x).length + 1) ^ C₃) := by
  obtain ⟨C₁, C₂, C₃, h1, h2, h3, hvc⟩ := exists_tm_vertexCoverNum_after_dominance
  obtain ⟨K₁, K₂, K₃, hk1, hk2, hk3, htm⟩ := wrap_exp_tm h1 h2 h3
    (by fun_prop : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph)
    hvc computableInPolyTime_decideVC
  exact ⟨K₁, K₂, K₃, hk1, hk2, hk3, decidableInTimeAndSpace_iff.mpr
    ⟨_, htm, fun x => (decideVertexCoverFromNum_eq_true_iff x).symm⟩⟩

/-- **`VertexCover` is Fixed-Parameter Tractable parameterized by post-dominance treewidth**. -/
theorem vertexCover_mem_FPT_dominance_treewidth :
    VertexCover ∈ FPT encVertexCoverInstance
      (fun x => (dominanceResidual x.graph).induced.treewidth) := by
  obtain ⟨C₁, C₂, C₃, h1, h2, h3, hvc⟩ := exists_tm_vertexCoverNum_after_dominance
  obtain ⟨K₁, K₂, K₃, _, _, _, htm⟩ := wrap_exp_tm h1 h2 h3
    (by fun_prop : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph)
    hvc computableInPolyTime_decideVC
  exact mem_FPT_iff_computableInFPTTime.mpr
    ⟨_, htm.computableInFPTTime (F := fun k => K₁ * 2 ^ (K₂ * k)),
      fun x => (decideVertexCoverFromNum_eq_true_iff x).symm⟩

/-! ### Part 3: Self-Reduction Turing Machine Constructing an Explicit Minimum Vertex Cover -/

/-- Delete a single vertex `v` and all incident edges from `G`. -/
@[expose] def deleteVertex (G : Graph) (v : ℕ) : Graph :=
  { vertices := G.vertices.filter fun u => decide (u ≠ v)
    edges := G.edges.filter fun e => decide (e.1 ≠ v) && decide (e.2 ≠ v) }

@[fun_prop]
private lemma computableInPolyTime_deleteVertex :
    ComputableInPolyTime (fun p : Graph × ℕ => deleteVertex p.1 p.2)
      (encPair encGraph encNat) encGraph := by
  unfold deleteVertex
  have hv : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.vertices.filter fun u => decide (u ≠ p.2))
      (encPair encGraph encNat) (encList encNat) := by fun_prop
  have he : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.edges.filter fun e => decide (e.1 ≠ p.2) && decide (e.2 ≠ p.2))
      (encPair encGraph encNat) (encList (encPair encNat encNat)) := by fun_prop
  exact encGraph_mk_polyTime hv he

private lemma length_encGraph_deleteVertex_le (G : Graph) (v : ℕ) :
    (encGraph (deleteVertex G v)).length ≤ (encGraph G).length := by
  have hv := length_encList_sublist encNat
    (List.filter_sublist (p := fun u => decide (u ≠ v)) (l := G.vertices))
  have he := length_encList_sublist (encPair encNat encNat)
    (List.filter_sublist (p := fun e : ℕ × ℕ => decide (e.1 ≠ v) && decide (e.2 ≠ v))
      (l := G.edges))
  simp only [encGraph_apply, deleteVertex, length_encPair]
  omega

private lemma deleteVertex_adj_iff {G : Graph} {v a b : ℕ}
    (ha : a ∈ (deleteVertex G v).vertices) (hb : b ∈ (deleteVertex G v).vertices) :
    (deleteVertex G v).toSimpleGraph.Adj a b ↔ G.toSimpleGraph.Adj a b := by
  have hav : a ≠ v := of_decide_eq_true (List.mem_filter.mp ha).2
  have hbv : b ≠ v := of_decide_eq_true (List.mem_filter.mp hb).2
  simp [deleteVertex, Graph.toSimpleGraph_adj, hav, hbv]

private lemma treewidth_deleteVertex_le (G : Graph) (v : ℕ) :
    (deleteVertex G v).induced.treewidth ≤ G.induced.treewidth := by
  classical
  obtain ⟨n, R, hR⟩ := (SimpleGraph.treewidth_le_iff_exists_rooted (G := G.induced)).mp le_rfl
  rw [RootedTreeDecomposition.width_le_iff] at hR
  let inc : {u // u ∈ (deleteVertex G v).vertices} ↪ {u // u ∈ G.vertices} :=
    ⟨fun u => ⟨u.1, (List.mem_filter.mp u.2).1⟩,
      fun a b h => Subtype.ext (Subtype.mk.inj h)⟩
  let R' : (deleteVertex G v).induced.RootedTreeDecomposition n :=
    { parent := R.parent
      parent_zero := R.parent_zero
      parent_lt := R.parent_lt
      bag := fun i => Finset.univ.filter fun u => inc u ∈ R.bag i
      exists_mem_bag := fun u => by
        obtain ⟨i, hi⟩ := R.exists_mem_bag (inc u)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hi⟩⟩
      exists_adj_mem_bag := fun u w huw => by
        have hadj : G.induced.Adj (inc u) (inc w) := (deleteVertex_adj_iff u.2 w.2).mp huw
        obtain ⟨i, h1, h2⟩ := R.exists_adj_mem_bag hadj
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
      top_unique := fun u i j hi hti hj htj =>
        R.top_unique (inc u) i j (Finset.mem_filter.mp hi).2
          (hti.imp_right fun hn hm => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
          (Finset.mem_filter.mp hj).2
          (htj.imp_right fun hn hm => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)) }
  rw [SimpleGraph.treewidth_le_iff_exists_rooted]
  refine ⟨n, R', (RootedTreeDecomposition.width_le_iff (R := R')).mpr fun i => ?_⟩
  have hsub : (R'.bag i).map inc ⊆ R.bag i := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    exact (Finset.mem_filter.mp hu).2
  exact (Finset.card_map inc).symm.trans_le ((Finset.card_le_card hsub).trans (hR i))

private lemma vertexCoverNum_deleteVertex_add_one_eq_iff (G : Graph) {v : ℕ} (hv : v ∈ G.vertices) :
    (deleteVertex G v).vertexCoverNum + 1 = G.vertexCoverNum ↔
      ∃ C : Finset {u // u ∈ G.vertices}, IsMinVC G C ∧ ⟨v, hv⟩ ∈ C := by
  classical
  let inc : {u // u ∈ (deleteVertex G v).vertices} ↪ {u // u ∈ G.vertices} :=
    ⟨fun u => ⟨u.1, (List.mem_filter.mp u.2).1⟩,
      fun a b h => Subtype.ext (Subtype.mk.inj h)⟩
  have hlift : ∀ D : Finset {u // u ∈ (deleteVertex G v).vertices},
      (deleteVertex G v).induced.IsVertexCover (D : Set _) →
      G.induced.IsVertexCover ((insert ⟨v, hv⟩ (D.map inc) : Finset _) : Set _) ∧
        (insert ⟨v, hv⟩ (D.map inc)).card = D.card + 1 := by
    intro D hD
    have hnot : (⟨v, hv⟩ : {u // u ∈ G.vertices}) ∉ D.map inc := by
      intro hm; obtain ⟨u, _, he⟩ := Finset.mem_map.mp hm
      have hv_eq : u.1 = v := congrArg Subtype.val he
      exact of_decide_eq_true (List.mem_filter.mp u.2).2 hv_eq
    refine ⟨fun a b hab => ?_, by rw [Finset.card_insert_of_notMem hnot, Finset.card_map]⟩
    by_cases hav : a.1 = v
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl (Subtype.ext hav))))
    · by_cases hbv : b.1 = v
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl (Subtype.ext hbv))))
      · have ha' : a.1 ∈ (deleteVertex G v).vertices :=
          List.mem_filter.mpr ⟨a.2, decide_eq_true hav⟩
        have hb' : b.1 ∈ (deleteVertex G v).vertices :=
          List.mem_filter.mpr ⟨b.2, decide_eq_true hbv⟩
        have hab' : (deleteVertex G v).induced.Adj ⟨a.1, ha'⟩ ⟨b.1, hb'⟩ :=
          (deleteVertex_adj_iff ha' hb').mpr hab
        exact (hD hab').imp
          (fun h => Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, h, rfl⟩)))
          (fun h => Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, h, rfl⟩)))
  obtain ⟨D, hD_vc, hD_eq⟩ := exists_isMinVC (deleteVertex G v)
  obtain ⟨hD_cov, hD_card⟩ := hlift D hD_vc
  have hle_ub : G.vertexCoverNum ≤ (deleteVertex G v).vertexCoverNum + 1 :=
    (graph_vertexCoverNum_le_card hD_cov).trans_eq (hD_card.trans (by rw [hD_eq]))
  constructor
  · intro heq
    exact ⟨insert ⟨v, hv⟩ (D.map inc),
      ⟨hD_cov, hD_card.trans (by rw [hD_eq, heq])⟩, Finset.mem_insert_self _ _⟩
  · rintro ⟨C, ⟨hC_cov, hC_eq⟩, hvC⟩
    refine le_antisymm ?_ hle_ub
    let D' : Finset {u // u ∈ (deleteVertex G v).vertices} :=
      Finset.univ.filter fun u => inc u ∈ C
    have hD'_cov : (deleteVertex G v).induced.IsVertexCover (D' : Set _) := fun a b hab =>
      (hC_cov (show G.induced.Adj (inc a) (inc b) from (deleteVertex_adj_iff a.2 b.2).mp hab)).imp
        (fun h => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        (fun h => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hmap_eq : D'.map inc = C.erase ⟨v, hv⟩ := by
      ext w; simp only [D', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, Subtype.ext_iff, inc]
      exact ⟨fun ⟨u, huC, he⟩ =>
          ⟨fun h => of_decide_eq_true (List.mem_filter.mp u.2).2
            (he.trans (congrArg Subtype.val h)), Subtype.ext he ▸ huC⟩,
        fun ⟨hne, hwC⟩ =>
          ⟨⟨w.1, List.mem_filter.mpr ⟨w.2, decide_eq_true fun h => hne (Subtype.ext h)⟩⟩,
            hwC, rfl⟩⟩
    have hcard' : D'.card + 1 = G.vertexCoverNum := by
      rw [← Finset.card_map inc, hmap_eq, Finset.card_erase_add_one hvC, hC_eq]
    have := graph_vertexCoverNum_le_card hD'_cov
    omega

/-- State `((curG, chosen), remaining)` of the Vertex Cover self-reduction. -/
abbrev VCSearchState : Type := (Graph × List ℕ) × List ℕ

/-- Binary encoding of `VCSearchState`. -/
def encVCSearch : VCSearchState ↪ List Bool :=
  encPair (encPair encGraph (encList encNat)) (encList encNat)

/-- One self-reduction step on `((H, chosen), rem)`. -/
noncomputable def vcSearchStep (st : VCSearchState) : Option VCSearchState :=
  match st.2 with
  | [] => none
  | v :: rest =>
    let H := st.1.1
    let H' := deleteVertex H v
    if decide (H'.vertexCoverNum + 1 = H.vertexCoverNum) then
      some ((H', st.1.2 ++ [v]), rest)
    else
      some ((H, st.1.2), rest)

/-- Option-lifted self-reduction step. -/
noncomputable def vcSearchStepOpt (o : Option VCSearchState) : Option VCSearchState :=
  o.bind vcSearchStep

/-- Explicit minimum vertex cover of `G` computed by tie-broken dominance reduction followed by
treewidth-guided vertex-deletion self-reduction on `dominanceResidual G`. -/
noncomputable def minVertexCoverList (G : Graph) : List ℕ :=
  let H₀ := dominanceResidual G
  let init : VCSearchState := ((H₀, []), H₀.distinctVertices)
  let finOpt := vcSearchStepOpt^[H₀.distinctVertices.length] (some init)
  orderedDominantList G ++ (finOpt.elim [] fun st => st.1.2)

/-- **Correctness of `minVertexCoverList`**: outputs a duplicate-free minimum-cardinality vertex
cover of `G` for every graph `G`. -/
theorem minVertexCoverList_spec (G : Graph) :
    (minVertexCoverList G).Nodup ∧
      (∀ v ∈ minVertexCoverList G, v ∈ G.vertices) ∧
      VertexCover.isCover G (minVertexCoverList G) = true ∧
      (minVertexCoverList G).length = G.vertexCoverNum ∧
      let H₀ := dominanceResidual G
      let init : VCSearchState := ((H₀, []), H₀.distinctVertices)
      let r := H₀.distinctVertices.length
      IsLeast {i : ℕ | encOption encVCSearch (vcSearchStepOpt^[i + 1] (some init)) = []} r ∧
        ∀ i ≤ r, ∃ st : VCSearchState,
          vcSearchStepOpt^[i] (some init) = some st ∧
          st.1.1.induced.treewidth ≤ H₀.induced.treewidth ∧
          (encOption encVCSearch (some st)).length ≤ 16 * ((encGraph H₀).length + 1) ^ 2 := by
  classical
  set H₀ := dominanceResidual G
  have hH₀_nd : H₀.vertices.Nodup := dominanceResidual_vertices_nodup G
  -- Loop invariant across `rem`:
  -- `H` is the induced subgraph of `H₀` on `H₀.vertices \ chosen`,
  -- `chosen ⊆ processed`, `H.vertexCoverNum + chosen.length = H₀.vertexCoverNum`, and
  -- for every `u ∈ H.vertices \ rem`, NO minimum vertex cover of `H` contains `u`!
  have hloop : ∀ (rem : List ℕ) (H : Graph) (chosen : List ℕ),
      rem.Nodup → (∀ v ∈ rem, v ∈ H.vertices) →
      H.vertices.Nodup → (∀ v ∈ H.vertices, v ∈ H₀.vertices ∧ v ∉ chosen) →
      (∀ v ∈ H₀.vertices, v ∈ H.vertices ∨ v ∈ chosen) →
      (∀ a (ha : a ∈ H.vertices) b (hb : b ∈ H.vertices),
        H.toSimpleGraph.Adj a b ↔ H₀.toSimpleGraph.Adj a b) →
      chosen.Nodup → (∀ v ∈ chosen, v ∈ H₀.vertices) →
      H.vertexCoverNum + chosen.length = H₀.vertexCoverNum →
      (∀ u (hu : u ∈ H.vertices), u ∉ rem →
        ∀ C : Finset {w // w ∈ H.vertices}, IsMinVC H C → ⟨u, hu⟩ ∉ C) →
      H.induced.treewidth ≤ H₀.induced.treewidth →
      (encGraph H).length ≤ (encGraph H₀).length →
      (encList encNat rem).length ≤ (encList encNat H₀.distinctVertices).length →
      ∃ fin : VCSearchState,
        vcSearchStepOpt^[rem.length] (some ((H, chosen), rem)) = some fin ∧
        fin.2 = [] ∧ fin.1.2.Nodup ∧ (∀ v ∈ fin.1.2, v ∈ H₀.vertices) ∧
        VertexCover.isCover H₀ fin.1.2 = true ∧ fin.1.2.length = H₀.vertexCoverNum ∧
        ∀ i ≤ rem.length, ∃ st : VCSearchState,
          vcSearchStepOpt^[i] (some ((H, chosen), rem)) = some st ∧
          st.1.1.induced.treewidth ≤ H₀.induced.treewidth ∧
          (encOption encVCSearch (some st)).length ≤ 16 * ((encGraph H₀).length + 1) ^ 2 := by
    intro rem; induction rem with
    | nil =>
      intro H chosen _ _ hH_nd hH_sub hH_part hH_adj hc_nd hc_sub hvc hno htw hH_enc hrem_enc
      obtain ⟨C₀, hC₀_cov, hC₀_eq⟩ := exists_isMinVC H
      have hC₀_emp : C₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
        hno u.1 u.2 (fun h => nomatch h) C₀ ⟨hC₀_cov, hC₀_eq⟩ hu
      have hvc0 : H.vertexCoverNum = 0 := by rw [← hC₀_eq, hC₀_emp, Finset.card_empty]
      have hcov : VertexCover.isCover H₀ chosen = true :=
        VertexCover.isCover_eq_true_iff.mpr fun a ha b hb hab => by
          rcases hH_part a ha with haH | haC
          · rcases hH_part b hb with hbH | hbC
            · have habH : H.induced.Adj ⟨a, haH⟩ ⟨b, hbH⟩ := (hH_adj a haH b hbH).mpr hab
              rcases hC₀_cov habH with h1 | h2
              · simp [hC₀_emp] at h1
              · simp [hC₀_emp] at h2
            · exact Or.inr hbC
          · exact Or.inl haC
      have hsz : (encOption encVCSearch (some ((H, chosen), []))).length ≤
          16 * ((encGraph H₀).length + 1) ^ 2 := by
        set L := (encGraph H₀).length
        have hVL : (encList encNat H₀.vertices).length ≤ L := by
          have := encGraph_vertices_length_le H₀; omega
        have hVl : H₀.vertices.length ≤ L := (length_le_length_encList encNat H₀.vertices).trans hVL
        have hcL : (encList encNat chosen).length ≤ L * (2 * L + 2) :=
          (length_encList_le_of_nodup_subset encNat hc_nd hc_sub).trans
            (Nat.mul_le_mul hVl (by omega))
        simp only [encOption_some, List.length_cons, encVCSearch, length_encPair, encList_nil,
          List.length_nil]
        nlinarith
      refine ⟨((H, chosen), []), rfl, rfl, hc_nd, hc_sub, hcov, by dsimp only; omega,
        fun i hi => ?_⟩
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      exact ⟨_, rfl, htw, hsz⟩
    | cons v rest ih =>
      intro H chosen hrem_nd hrem_sub hH_nd hH_sub hH_part hH_adj hc_nd hc_sub hvc hno
        htw hH_enc hrem_enc
      obtain ⟨hv_not_rest, hrest_nd⟩ := List.nodup_cons.mp hrem_nd
      have hvH : v ∈ H.vertices := hrem_sub v List.mem_cons_self
      have hrest_sub : ∀ u ∈ rest, u ∈ H.vertices :=
        fun u hu => hrem_sub u (List.mem_cons_of_mem _ hu)
      have hrest_enc : (encList encNat rest).length ≤ (encList encNat H₀.distinctVertices).length :=
        (length_encList_sublist encNat (List.sublist_cons_self v rest)).trans hrem_enc
      have hsz0 : (encOption encVCSearch (some ((H, chosen), v :: rest))).length ≤
          16 * ((encGraph H₀).length + 1) ^ 2 := by
        set L := (encGraph H₀).length
        have hVL : (encList encNat H₀.vertices).length ≤ L := by
          have := encGraph_vertices_length_le H₀; omega
        have hVl : H₀.vertices.length ≤ L := (length_le_length_encList encNat H₀.vertices).trans hVL
        have hcL : (encList encNat chosen).length ≤ L * (2 * L + 2) :=
          (length_encList_le_of_nodup_subset encNat hc_nd hc_sub).trans
            (Nat.mul_le_mul hVl (by omega))
        have hdL : (encList encNat H₀.distinctVertices).length ≤ L * (2 * L + 2) :=
          (length_encList_le_of_nodup_subset encNat H₀.nodup_distinctVertices
            fun w hw => H₀.mem_distinctVertices.mp hw).trans (Nat.mul_le_mul hVl (by omega))
        simp only [encOption_some, List.length_cons, encVCSearch, length_encPair]
        nlinarith
      set H' := deleteVertex H v
      by_cases htake : H'.vertexCoverNum + 1 = H.vertexCoverNum
      · have hst : vcSearchStep ((H, chosen), v :: rest) = some ((H', chosen ++ [v]), rest) := by
          simp [vcSearchStep, H', htake]
        have hv_not_c : v ∉ chosen := (hH_sub v hvH).2
        have hc'_nd : (chosen ++ [v]).Nodup := List.nodup_append.mpr
          ⟨hc_nd, List.nodup_singleton v, fun a ha b hb he =>
            hv_not_c ((List.mem_singleton.mp hb) ▸ he ▸ ha)⟩
        have hno' : ∀ u (hu : u ∈ H'.vertices), u ∉ rest →
            ∀ C' : Finset {w // w ∈ H'.vertices}, IsMinVC H' C' → ⟨u, hu⟩ ∉ C' := by
          intro u hu hur C' ⟨hC'_cov, hC'_eq⟩ huC'
          have huH : u ∈ H.vertices := (List.mem_filter.mp hu).1
          have huv : u ≠ v := of_decide_eq_true (List.mem_filter.mp hu).2
          have hu_not_vr : u ∉ v :: rest := fun hm => (List.mem_cons.mp hm).elim huv hur
          let inc : {w // w ∈ H'.vertices} ↪ {w // w ∈ H.vertices} :=
            ⟨fun w => ⟨w.1, (List.mem_filter.mp w.2).1⟩,
              fun a b h => Subtype.ext (Subtype.mk.inj h)⟩
          let C : Finset {w // w ∈ H.vertices} := insert ⟨v, hvH⟩ (C'.map inc)
          have hnot : (⟨v, hvH⟩ : {w // w ∈ H.vertices}) ∉ C'.map inc := by
            intro hm; obtain ⟨w, _, he⟩ := Finset.mem_map.mp hm
            exact of_decide_eq_true (List.mem_filter.mp w.2).2 (congrArg Subtype.val he)
          have hC_cov : H.induced.IsVertexCover (C : Set _) := fun a b hab => by
            by_cases hav : a.1 = v
            · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl (Subtype.ext hav))))
            · by_cases hbv : b.1 = v
              · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl (Subtype.ext hbv))))
              · have ha' : a.1 ∈ H'.vertices := List.mem_filter.mpr ⟨a.2, decide_eq_true hav⟩
                have hb' : b.1 ∈ H'.vertices := List.mem_filter.mpr ⟨b.2, decide_eq_true hbv⟩
                have hab' : H'.induced.Adj ⟨a.1, ha'⟩ ⟨b.1, hb'⟩ :=
                  (deleteVertex_adj_iff ha' hb').mpr hab
                exact (hC'_cov hab').imp
                  (fun h => Finset.mem_coe.mpr
                    (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, h, rfl⟩)))
                  (fun h => Finset.mem_coe.mpr
                    (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, h, rfl⟩)))
          have hC_min : IsMinVC H C :=
            ⟨hC_cov, by rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hC'_eq, htake]⟩
          exact hno u huH hu_not_vr C hC_min
            (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, huC', rfl⟩))
        obtain ⟨fin, hfin, hf2, hfnd, hfsub, hfcov, hflen, hall⟩ :=
          ih H' (chosen ++ [v]) hrest_nd
            (fun u hu => List.mem_filter.mpr
              ⟨hrest_sub u hu, decide_eq_true fun he => hv_not_rest (he ▸ hu)⟩)
            (hH_nd.filter _)
            (fun u hu => by
              obtain ⟨huH, huv⟩ := List.mem_filter.mp hu
              exact ⟨(hH_sub u huH).1, fun hm => (List.mem_append.mp hm).elim (hH_sub u huH).2
                fun hs => of_decide_eq_true huv (List.mem_singleton.mp hs)⟩)
            (fun u hu => (hH_part u hu).elim
              (fun huH => if huv : u = v then Or.inr (List.mem_append_right _ (by simp [huv]))
                else Or.inl (List.mem_filter.mpr ⟨huH, decide_eq_true huv⟩))
              (fun huc => Or.inr (List.mem_append_left _ huc)))
            (fun a ha b hb => (deleteVertex_adj_iff ha hb).trans
              (hH_adj a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1))
            hc'_nd
            (fun u hu => (List.mem_append.mp hu).elim (hc_sub u)
              fun hs => (List.mem_singleton.mp hs) ▸ (hH_sub v hvH).1)
            (by simp; omega) hno'
            ((treewidth_deleteVertex_le H v).trans htw)
            ((length_encGraph_deleteVertex_le H v).trans hH_enc) hrest_enc
        have hit : ∀ j, vcSearchStepOpt^[j + 1] (some ((H, chosen), v :: rest)) =
            vcSearchStepOpt^[j] (some ((H', chosen ++ [v]), rest)) := fun j => by
          rw [Function.iterate_succ_apply]; simp [vcSearchStepOpt, hst]
        refine ⟨fin, by simp only [List.length_cons, hit, hfin], hf2, hfnd, hfsub, hfcov, hflen,
          fun i hi => ?_⟩
        rcases i with _ | j
        · exact ⟨_, rfl, htw, hsz0⟩
        · rw [hit]; exact hall j (by simp at hi; omega)
      · have hst : vcSearchStep ((H, chosen), v :: rest) = some ((H, chosen), rest) := by
          simp [vcSearchStep, H', htake]
        have hv_no : ∀ C : Finset {w // w ∈ H.vertices}, IsMinVC H C →
            ⟨v, hvH⟩ ∉ C := fun C hC hvC =>
          htake ((vertexCoverNum_deleteVertex_add_one_eq_iff H hvH).mpr ⟨C, hC, hvC⟩)
        obtain ⟨fin, hfin, hf2, hfnd, hfsub, hfcov, hflen, hall⟩ :=
          ih H chosen hrest_nd hrest_sub hH_nd hH_sub hH_part hH_adj hc_nd hc_sub hvc
            (fun u hu hur C hC => by
              by_cases huv : u = v
              · subst huv; exact hv_no C hC
              · exact hno u hu (fun hm => (List.mem_cons.mp hm).elim huv hur) C hC)
            htw hH_enc hrest_enc
        have hit : ∀ j, vcSearchStepOpt^[j + 1] (some ((H, chosen), v :: rest)) =
            vcSearchStepOpt^[j] (some ((H, chosen), rest)) := fun j => by
          rw [Function.iterate_succ_apply]; simp [vcSearchStepOpt, hst]
        refine ⟨fin, by simp only [List.length_cons, hit, hfin], hf2, hfnd, hfsub, hfcov, hflen,
          fun i hi => ?_⟩
        rcases i with _ | j
        · exact ⟨_, rfl, htw, hsz0⟩
        · rw [hit]; exact hall j (by simp at hi; omega)
  have hdv_enc : (encList encNat H₀.distinctVertices).length ≤
      (encList encNat H₀.distinctVertices).length := le_rfl
  obtain ⟨fin, hfin, hf2, hfnd, hfsub, hfcov, hflen, hall⟩ :=
    hloop H₀.distinctVertices H₀ [] H₀.nodup_distinctVertices
      (fun _ h => H₀.mem_distinctVertices.mp h) hH₀_nd
      (fun _ h => ⟨h, fun hm => nomatch hm⟩) (fun _ h => Or.inl h)
      (fun _ _ _ _ => Iff.rfl) List.nodup_nil (fun _ h => nomatch h) (by simp)
      (fun u hu hn => absurd (H₀.mem_distinctVertices.mpr hu) hn) le_rfl le_rfl hdv_enc
  obtain ⟨hvc_sound, hlift_sound⟩ := dominanceResidual_vertexCover_sound G
  obtain ⟨hres_nd, hres_sub, hres_cov⟩ := hlift_sound fin.1.2 hfnd hfsub hfcov
  have hres_eq : minVertexCoverList G = orderedDominantList G ++ fin.1.2 := by
    unfold minVertexCoverList; change orderedDominantList G ++
      (vcSearchStepOpt^[H₀.distinctVertices.length] (some ((H₀, []), H₀.distinctVertices))).elim
        [] (fun st => st.1.2) = _
    rw [hfin]; rfl
  rw [hres_eq]
  refine ⟨hres_nd, hres_sub, hres_cov, by rw [List.length_append, hflen, hvc_sound], ?_, hall⟩
  refine ⟨?_, fun j hj => ?_⟩
  · change encOption encVCSearch
      (vcSearchStepOpt^[H₀.distinctVertices.length + 1] (some ((H₀, []), H₀.distinctVertices))) = []
    rw [Function.iterate_succ_apply', hfin]; simp [vcSearchStepOpt, vcSearchStep, hf2]
  · by_contra hlt
    obtain ⟨st, hst, _, _⟩ := hall (j + 1) (by omega)
    change encOption encVCSearch
      (vcSearchStepOpt^[j + 1] (some ((H₀, []), H₀.distinctVertices))) = [] at hj
    rw [hst, encOption_some] at hj; cases hj

private def encOptVC : Option VCSearchState ↪ List Bool :=
  encOption encVCSearch

private def encOptVCNat : Option VCSearchState × ℕ ↪ List Bool :=
  encPair encOptVC encNat

private def encFinIn : Option VCSearchState × (ℕ × ℕ) ↪ List Bool :=
  encPair encOptVC (encPair encNat encNat)

private def encFin1 : (Option VCSearchState × (ℕ × ℕ)) × VCSearchState ↪ List Bool :=
  encPair encFinIn encVCSearch

private def delState (st : VCSearchState) : Graph :=
  deleteVertex st.1.1 (st.2.headD 0)

private lemma computableInPolyTime_delState :
    ComputableInPolyTime delState encVCSearch encGraph := by
  unfold delState
  have hst : ComputableInPolyTime id encVCSearch
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) := id' (encIn := encVCSearch)
  exact computableInPolyTime_deleteVertex.comp
    (hst.fst'.fst'.prod ((headD (encA := encNat) 0).comp hst.snd'))

private lemma computableInPolyTime_delOpt :
    ComputableInPolyTime (fun o : Option VCSearchState => o.elim ⟨[], []⟩ delState)
      (encOption encVCSearch) encGraph :=
  optionElimWithInput (body := fun _ st => delState st)
    (id' (encIn := encOption encVCSearch)) (const (encOut := encGraph) ⟨[], []⟩)
    (computableInPolyTime_delState.comp (snd (encOption encVCSearch) encVCSearch))

private lemma computableInPolyTime_delG :
    ComputableInPolyTime
      (fun p : Option VCSearchState × ℕ =>
        p.1.elim ⟨[], []⟩ fun st => deleteVertex st.1.1 (st.2.headD 0))
      (encPair (encOption encVCSearch) encNat) encGraph :=
  have heq : (fun p : Option VCSearchState × ℕ =>
      p.1.elim ⟨[], []⟩ fun st => deleteVertex st.1.1 (st.2.headD 0)) =
      (fun o => o.elim ⟨[], []⟩ delState) ∘ Prod.fst := funext fun ⟨o, _⟩ => by cases o <;> rfl
  heq ▸ computableInPolyTime_delOpt.comp (fst (encOption encVCSearch) encNat)

private lemma computableInPolyTime_optConst :
    ComputableInPolyTime (fun p : Option VCSearchState × ℕ => p.1.elim 0 fun _ => p.2)
      (encPair (encOption encVCSearch) encNat) encNat := by
  have hp := id' (encIn := encPair (encOption encVCSearch) encNat)
  have hr := id' (encIn := encPair (encPair (encOption encVCSearch) encNat) encVCSearch)
  exact optionElimWithInput (body := fun p _ => p.2) hp.fst'
    (const (encOut := encNat) 0) hr.fst'.snd'

private lemma computableInPolyTime_delPost :
    ComputableInPolyTime
      (fun q : (Option VCSearchState × ℕ) × ℕ => (q.1.1.elim 0 fun _ => q.2, q.1.2))
      (encPair (encPair (encOption encVCSearch) encNat) encNat) (encPair encNat encNat) := by
  change ComputableInPolyTime _ (encPair encOptVCNat encNat) (encPair encNat encNat)
  have hq := id' (encIn := encPair encOptVCNat encNat)
  have hq1 : ComputableInPolyTime Prod.fst (encPair encOptVCNat encNat)
      (encPair (encOption encVCSearch) encNat) := hq.fst'
  exact (computableInPolyTime_optConst.comp (hq1.fst'.prod hq.snd')).prod hq1.snd'

private lemma computableInPolyTime_vcFinish :
    ComputableInPolyTime
      (fun q : Option VCSearchState × (ℕ × ℕ) =>
        q.1.elim none fun st => st.2.head?.elim none fun v =>
          if decide (q.2.1 + 1 = q.2.2) then
            some ((deleteVertex st.1.1 v, st.1.2 ++ [v]), st.2.tail)
          else some ((st.1.1, st.1.2), st.2.tail))
      (encPair (encOption encVCSearch) (encPair encNat encNat)) (encOption encVCSearch) := by
  change ComputableInPolyTime _ encFinIn (encOption encVCSearch)
  have hq : ComputableInPolyTime id encFinIn
      (encPair (encOption encVCSearch) (encPair encNat encNat)) := id' (encIn := encFinIn)
  have h1st : ComputableInPolyTime Prod.snd encFin1
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) :=
    (show ComputableInPolyTime id encFin1 (encPair encFinIn encVCSearch) from
      id' (encIn := encFin1)).snd'
  have h2' := id' (encIn := encPair encFin1 encNat)
  have h2f : ComputableInPolyTime Prod.fst (encPair encFin1 encNat)
      (encPair encFinIn encVCSearch) := h2'.fst'
  have hst : ComputableInPolyTime (fun x => x.1.2) (encPair encFin1 encNat)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) := h2f.snd'
  have hnums := (show ComputableInPolyTime (fun x => x.1.1) (encPair encFin1 encNat)
      (encPair (encOption encVCSearch) (encPair encNat encNat)) from h2f.fst').snd'
  have hcond := (binary_add' hnums.fst' (const (encOut := encNat) 1)).decide_eq' hnums.snd'
  have hdel := computableInPolyTime_deleteVertex.comp (hst.fst'.fst'.prod h2'.snd')
  have happ := hst.fst'.snd'.listAppend' (h2'.snd'.cons' (const (encOut := encList encNat) []))
  have hrest := (listTail encNat).comp hst.snd'
  have hyes := (optionSome encVCSearch).comp
    (show ComputableInPolyTime _ _ encVCSearch from (hdel.prod happ).prod hrest)
  have hno := (optionSome encVCSearch).comp
    (show ComputableInPolyTime _ _ encVCSearch from hst.fst'.prod hrest)
  have hinner := optionElimWithInput
    (body := fun (r : (Option VCSearchState × (ℕ × ℕ)) × VCSearchState) (v : ℕ) =>
      if decide (r.1.2.1 + 1 = r.1.2.2) then
        some ((deleteVertex r.2.1.1 v, r.2.1.2 ++ [v]), r.2.2.tail)
      else some (r.2.1, r.2.2.tail))
    ((head? encNat).comp h1st.snd') (const (encOut := encOption encVCSearch) none)
    (hcond.ite hyes hno)
  exact optionElimWithInput
    (body := fun (q : Option VCSearchState × (ℕ × ℕ)) (st : VCSearchState) =>
      st.2.head?.elim none fun v =>
        if decide (q.2.1 + 1 = q.2.2) then
          some ((deleteVertex st.1.1 v, st.1.2 ++ [v]), st.2.tail)
        else some (st.1, st.2.tail))
    hq.fst' (const (encOut := encOption encVCSearch) none) hinner

/-- **Dominance + Treewidth Minimum Vertex Cover Construction Turing Machine**:
there exists a single deterministic multi-tape Turing machine outputting an explicit
duplicate-free minimum-cardinality vertex cover `minVertexCoverList G : List ℕ` in time and space
`≤ C₁ * 2 ^ (C₂ * (dominanceResidual G).induced.treewidth) * (|encGraph G| + 1) ^ C₃`. -/
theorem exists_tm_minVertexCover_after_dominance :
    ∃ C₁ C₂ C₃ : ℕ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ 1 ≤ C₃ ∧
      (∀ G : Graph, (minVertexCoverList G).Nodup ∧
        (∀ v ∈ minVertexCoverList G, v ∈ G.vertices) ∧
        VertexCover.isCover G (minVertexCoverList G) = true ∧
        (minVertexCoverList G).length = G.vertexCoverNum) ∧
      ComputableInTimeAndSpace minVertexCoverList encGraph (encList encNat)
        (fun G => C₁ * 2 ^ (C₂ * (dominanceResidual G).induced.treewidth) *
          ((encGraph G).length + 1) ^ C₃)
        (fun G => C₁ * 2 ^ (C₂ * (dominanceResidual G).induced.treewidth) *
          ((encGraph G).length + 1) ^ C₃) := by
  obtain ⟨C₁, C₂, C₃, h1, h2, h3, hvc⟩ := exists_tm_vertexCoverNum_treewidth
  -- Step 1: `vcSearchStepOpt` is computable in time & space
  -- `≤ Ks * 2 ^ (Ds₂ * tw(st.1.1)) * (|enc o| + 1) ^ Ds₃`.
  let twOpt : Option VCSearchState → ℕ := fun o => o.elim 0 fun st => st.1.1.induced.treewidth
  have hvc_cur : ∃ a₁ a₂ a₃ : ℕ, 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ 1 ≤ a₃ ∧
      ComputableInTimeAndSpace
        (fun o : Option VCSearchState => o.elim 0 fun st => st.1.1.vertexCoverNum)
        (encOption encVCSearch) encNat
        (fun o => a₁ * 2 ^ (a₂ * twOpt o) * ((encOption encVCSearch o).length + 1) ^ a₃)
        (fun o => a₁ * 2 ^ (a₂ * twOpt o) * ((encOption encVCSearch o).length + 1) ^ a₃) := by
    let curG (o : Option VCSearchState) : Graph := o.elim ⟨[], []⟩ fun st => st.1.1
    have hcurG : ComputableInPolyTime curG (encOption encVCSearch) encGraph := by
      have hr := id' (encIn := encPair (encOption encVCSearch) encVCSearch)
      have hst : ComputableInPolyTime Prod.snd
          (encPair (encOption encVCSearch) encVCSearch)
          (encPair (encPair encGraph (encList encNat)) (encList encNat)) := hr.snd'
      exact optionElimWithInput (body := fun _ st => st.1.1)
        (id' (encIn := encOption encVCSearch)) (const (encOut := encGraph) ⟨[], []⟩) hst.fst'.fst'
    obtain ⟨K₁, K₂, K₃, hk1, hk2, hk3, htm⟩ :=
      wrap_exp_tm h1 h2 h3 hcurG hvc computableInPolyTime_optConst
    have heq : (fun o : Option VCSearchState => o.elim 0 fun _ => (curG o).vertexCoverNum) =
        fun o => o.elim 0 fun st => st.1.1.vertexCoverNum := by funext o; cases o <;> rfl
    have htw : ∀ o, (curG o).induced.treewidth ≤ twOpt o := by
      intro o; cases o with
      | none =>
        exact (treewidth_induced_le_length_distinctVertices ⟨[], []⟩).trans (by
          rw [Graph.length_distinctVertices]; simp)
      | some st => exact le_rfl
    rw [heq] at htm
    exact ⟨K₁, K₂, K₃, hk1, hk2, hk3, cits_mono htm
      (fun o => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (htw o)))))
      (fun o => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (htw o)))))⟩
  have hvc_del : ∃ b₁ b₂ b₃ : ℕ, 1 ≤ b₁ ∧ 1 ≤ b₂ ∧ 1 ≤ b₃ ∧
      ComputableInTimeAndSpace
        (fun p : Option VCSearchState × ℕ =>
          (p.1.elim 0 fun st => (deleteVertex st.1.1 (st.2.headD 0)).vertexCoverNum, p.2))
        (encPair (encOption encVCSearch) encNat) (encPair encNat encNat)
        (fun p => b₁ * 2 ^ (b₂ * twOpt p.1) *
          ((encPair (encOption encVCSearch) encNat p).length + 1) ^ b₃)
        (fun p => b₁ * 2 ^ (b₂ * twOpt p.1) *
          ((encPair (encOption encVCSearch) encNat p).length + 1) ^ b₃) := by
    let delG (p : Option VCSearchState × ℕ) : Graph :=
      p.1.elim ⟨[], []⟩ fun st => deleteVertex st.1.1 (st.2.headD 0)
    obtain ⟨K₁, K₂, K₃, hk1, hk2, hk3, htm⟩ := wrap_exp_tm h1 h2 h3
      computableInPolyTime_delG hvc computableInPolyTime_delPost
    have heq : (fun p : Option VCSearchState × ℕ =>
        (p.1.elim 0 fun _ => (delG p).vertexCoverNum, p.2)) =
        fun p => (p.1.elim 0 fun st =>
          (deleteVertex st.1.1 (st.2.headD 0)).vertexCoverNum, p.2) := by
      funext ⟨o, m⟩; cases o <;> rfl
    have htw : ∀ p : Option VCSearchState × ℕ, (delG p).induced.treewidth ≤ twOpt p.1 := by
      rintro ⟨_ | st, _⟩
      · exact (treewidth_induced_le_length_distinctVertices ⟨[], []⟩).trans (by
          rw [Graph.length_distinctVertices]; simp)
      · exact treewidth_deleteVertex_le st.1.1 _
    rw [heq] at htm
    exact ⟨K₁, K₂, K₃, hk1, hk2, hk3, cits_mono htm
      (fun p => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (htw p)))))
      (fun p => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (htw p)))))⟩
  have hstep_tm : ∃ s₁ s₂ s₃ : ℕ, 1 ≤ s₁ ∧ 1 ≤ s₂ ∧ 1 ≤ s₃ ∧
      ∃ (ks : ℕ) (Ss : Type) (_ : Finite Ss) (tms : Turing.MultiTapeTM ks Bool Ss),
        ∀ o : Option VCSearchState,
          tms.ComputesTidilyInTimeAndSpace
            (encOption encVCSearch o) (encOption encVCSearch (vcSearchStepOpt o))
            (s₁ * 2 ^ (s₂ * twOpt o) * ((encOption encVCSearch o).length + 1) ^ s₃)
            (s₁ * 2 ^ (s₂ * twOpt o) * ((encOption encVCSearch o).length + 1) ^ s₃) := by
    obtain ⟨a₁, a₂, a₃, ha1, ha2, ha3, ha⟩ := hvc_cur
    obtain ⟨b₁, b₂, b₃, hb1, hb2, hb3, hb⟩ := hvc_del
    obtain ⟨p₁, p₂, p₃, hp1, hp2, hp3, hpair1⟩ := wrap_exp_tm ha1 ha2 ha3 id' ha id'
    obtain ⟨Cc, hCc, hboth⟩ := computableInTimeAndSpace_comp hpair1 hb
    let finish (q : Option VCSearchState × (ℕ × ℕ)) : Option VCSearchState :=
      q.1.elim none fun st =>
        st.2.head?.elim none fun v =>
          let rest := st.2.tail
          if decide (q.2.1 + 1 = q.2.2) then
            some ((deleteVertex st.1.1 v, st.1.2 ++ [v]), rest)
          else
            some ((st.1.1, st.1.2), rest)
    have hfinish : ComputableInPolyTime finish
        (encPair (encOption encVCSearch) (encPair encNat encNat)) (encOption encVCSearch) :=
      computableInPolyTime_vcFinish
    -- Simplify `hboth`'s bound into `m₁ * 2 ^ (m₂ * twOpt o) * (L + 1) ^ m₃`!
    have hboth_clean : ∃ m₁ m₂ m₃ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ m₃ ∧
        ComputableInTimeAndSpace
          (fun o : Option VCSearchState =>
            (o.elim 0 fun st => (deleteVertex st.1.1 (st.2.headD 0)).vertexCoverNum,
              o.elim 0 fun st => st.1.1.vertexCoverNum))
          (encOption encVCSearch) (encPair encNat encNat)
          (fun o => m₁ * 2 ^ (m₂ * twOpt o) * ((encOption encVCSearch o).length + 1) ^ m₃)
          (fun o => m₁ * 2 ^ (m₂ * twOpt o) * ((encOption encVCSearch o).length + 1) ^ m₃) := by
      let m₂ := p₂ + b₂; let m₃ := p₃ + b₃ + b₃; let m₁ := Cc * (2 * p₁ + b₁ * 4 ^ b₃ + 2)
      have hbd_both : ∀ o : Option VCSearchState,
          let L := (encOption encVCSearch o).length; let k := twOpt o
          let p := (o, o.elim 0 fun st => st.1.1.vertexCoverNum)
          p₁ * 2 ^ (p₂ * k) * (L + 1) ^ p₃ + p₁ * 2 ^ (p₂ * k) * (L + 1) ^ p₃ +
            b₁ * 2 ^ (b₂ * k) * ((encPair (encOption encVCSearch) encNat p).length + 1) ^ b₃ + 1 ≤
          (2 * p₁ + b₁ * 4 ^ b₃ + 2) * (2 ^ (m₂ * k) * (L + 1) ^ m₃) := fun o => by
        let L := (encOption encVCSearch o).length; let k := twOpt o
        have hvc_len : (encNat (o.elim 0 fun st => st.1.1.vertexCoverNum)).length ≤ L := by
          cases o with
          | none => simp
          | some st =>
            have h1 : st.1.1.vertexCoverNum ≤ st.1.1.vertices.length :=
              (st.1.1.vertexCoverNum_eq_card_sub_indepNum ▸ Nat.sub_le _ _).trans
                (List.toFinset_card_le _)
            have h2 := (length_le_length_encList encNat st.1.1.vertices).trans
              (encGraph_vertices_length_le st.1.1)
            have hle : st.1.1.vertexCoverNum ≤ L := by
              dsimp only [L]; simp only [encOption_some, List.length_cons, encVCSearch,
                length_encPair]; omega
            rw [encNat_apply, Nat.size_eq_bits_len]
            exact Nat.size_le.mpr (hle.trans_lt Nat.lt_two_pow_self)
        have hp_len : (encPair (encOption encVCSearch) encNat
            (o, o.elim 0 fun st => st.1.1.vertexCoverNum)).length + 1 ≤ 4 * (L + 1) := by
          simp only [length_encPair]; omega
        have hp_pow := (Nat.pow_le_pow_left hp_len b₃).trans ((by rw [Nat.mul_pow] : _ ≤ _).trans
          (Nat.mul_le_mul_left (4 ^ b₃) (Nat.pow_le_pow_right (Nat.succ_pos L)
            (by dsimp [m₃]; omega : b₃ ≤ m₃))))
        let Q := 2 ^ (m₂ * k) * (L + 1) ^ m₃
        have ht1 : p₁ * 2 ^ (p₂ * k) * (L + 1) ^ p₃ ≤ p₁ * Q :=
          (Nat.mul_le_mul (Nat.mul_le_mul_left p₁ (Nat.pow_le_pow_right (by decide)
            (Nat.mul_le_mul_right k (Nat.le_add_right p₂ b₂))))
            (Nat.pow_le_pow_right (Nat.succ_pos L)
              (by dsimp [m₃]; omega))).trans_eq (mul_assoc _ _ _)
        have ht2 : b₁ * 2 ^ (b₂ * k) * ((encPair (encOption encVCSearch) encNat
            (o, o.elim 0 fun st => st.1.1.vertexCoverNum)).length + 1) ^ b₃ ≤ b₁ * 4 ^ b₃ * Q :=
          (Nat.mul_le_mul (Nat.mul_le_mul_left b₁ (Nat.pow_le_pow_right (by decide)
            (Nat.mul_le_mul_right k (Nat.le_add_left b₂ p₂)))) hp_pow).trans_eq (by dsimp [Q]; ring)
        have h1m : 1 ≤ Q := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ _ (Nat.succ_pos L))
        calc p₁ * 2 ^ (p₂ * k) * (L + 1) ^ p₃ + p₁ * 2 ^ (p₂ * k) * (L + 1) ^ p₃ +
              b₁ * 2 ^ (b₂ * k) * ((encPair (encOption encVCSearch) encNat
                (o, o.elim 0 fun st => st.1.1.vertexCoverNum)).length + 1) ^ b₃ + 1
            ≤ p₁ * Q + p₁ * Q + b₁ * 4 ^ b₃ * Q + Q + Q :=
              Nat.le_add_right_of_le (add_le_add (add_le_add (add_le_add ht1 ht1) ht2) h1m)
          _ = (2 * p₁ + b₁ * 4 ^ b₃ + 2) * Q := by ring
      refine ⟨m₁, m₂, m₃, Nat.mul_pos hCc (by omega), by dsimp [m₂]; omega, by dsimp [m₃]; omega,
        cits_mono hboth
          (fun o => (Nat.mul_le_mul_left Cc ((add_le_add (add_le_add
            (Nat.le_add_right _ _) le_rfl) le_rfl).trans (hbd_both o))).trans_eq
            (by dsimp [m₁]; ring))
          (fun o => (Nat.mul_le_mul_left Cc (hbd_both o)).trans_eq (by dsimp [m₁]; ring))⟩
    obtain ⟨m₁, m₂, m₃, hm1, hm2, hm3, hbc⟩ := hboth_clean
    obtain ⟨q₁, q₂, q₃, hq1, hq2, hq3, hstep0⟩ := wrap_exp_tm hm1 hm2 hm3 id' hbc hfinish
    have hstep_eq : (fun o : Option VCSearchState =>
        finish (o, (o.elim 0 fun st => (deleteVertex st.1.1 (st.2.headD 0)).vertexCoverNum,
          o.elim 0 fun st => st.1.1.vertexCoverNum))) = vcSearchStepOpt := by
      funext o; rcases o with _ | ⟨⟨H, ch⟩, _ | ⟨v, rs⟩⟩ <;> rfl
    rw [hstep_eq] at hstep0
    obtain ⟨Ct, hCt, ks, Ss, _, tms, htms⟩ := Internal.NormalForm.exactBounds hstep0
    refine ⟨Ct * (q₁ + 1), q₂, q₃, Nat.mul_pos hCt (Nat.succ_pos _), hq2, hq3, ks, Ss,
      inferInstance, tms, fun o => ?_⟩
    let Q := 2 ^ (q₂ * twOpt o) * ((encOption encVCSearch o).length + 1) ^ q₃
    have h1Q : 1 ≤ Q := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow q₃ _ (Nat.succ_pos _))
    have hbd : Ct * (q₁ * Q + 1) ≤ Ct * (q₁ + 1) * 2 ^ (q₂ * twOpt o) *
        ((encOption encVCSearch o).length + 1) ^ q₃ :=
      (Nat.mul_le_mul_left Ct (add_le_add le_rfl h1Q)).trans_eq (by dsimp [Q]; ring)
    exact (htms o).mono (by simpa only [Q, mul_assoc] using hbd)
      (by simpa only [Q, mul_assoc] using hbd)
  -- Step 2: Iterate `tms` via `iterateWhile` on `H₀ := dominanceResidual G`, returning `chosen`!
  obtain ⟨s₁, s₂, s₃, hs1, hs2, hs3, ks, Ss, _, tms, htms⟩ := hstep_tm
  let searchCore (H₀ : Graph) : List ℕ :=
    (vcSearchStepOpt^[H₀.distinctVertices.length]
      (some ((H₀, []), H₀.distinctVertices))).elim [] fun st => st.1.2
  have hsearch_tm : ∃ u₁ u₂ u₃ : ℕ, 1 ≤ u₁ ∧ 1 ≤ u₂ ∧ 1 ≤ u₃ ∧
      ComputableInTimeAndSpace
        (fun G : Graph => orderedDominantList G ++ searchCore (dominanceResidual G))
        encGraph (encList encNat)
        (fun G => u₁ * 2 ^ (u₂ * (dominanceResidual G).induced.treewidth) *
          ((encGraph G).length + 1) ^ u₃)
        (fun G => u₁ * 2 ^ (u₂ * (dominanceResidual G).induced.treewidth) *
          ((encGraph G).length + 1) ^ u₃) := by
    let initS (H₀ : Graph) : Option VCSearchState := some ((H₀, []), H₀.distinctVertices)
    have hinitS : ComputableInPolyTime initS encGraph (encOption encVCSearch) := by
      unfold initS
      have hdv : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) := by
        fun_prop
      have hs_vc : ComputableInPolyTime _ encGraph encVCSearch :=
        ((id' (encIn := encGraph)).prod (const (encOut := encList encNat) [])).prod hdv
      exact (optionSome encVCSearch).comp hs_vc
    let extS (o : Option VCSearchState) : List ℕ := o.elim [] fun st => st.1.2
    have hextS : ComputableInPolyTime extS (encOption encVCSearch) (encList encNat) := by
      have hr := id' (encIn := encPair (encOption encVCSearch) encVCSearch)
      have hst : ComputableInPolyTime Prod.snd
          (encPair (encOption encVCSearch) encVCSearch)
          (encPair (encPair encGraph (encList encNat)) (encList encNat)) := hr.snd'
      exact optionElimWithInput (body := fun _ st => st.1.2)
        (id' (encIn := encOption encVCSearch)) (const (encOut := encList encNat) []) hst.fst'.snd'
    obtain ⟨c₁, d₁, k₁, S₁, _, tm₁, h₁⟩ := Internal.NormalForm.polyTime hinitS
    obtain ⟨c₂, d₂, k₂, S₂, _, tm₂, h₂⟩ := Internal.NormalForm.polyTime hextS
    obtain ⟨ciw, hciw⟩ : ∃ c : ℕ, c = 2 * (ks + 3) * (6 * ks + 54) + (4 * ks + 42) := ⟨_, rfl⟩
    let D' := max d₁ (max (2 * s₃ + 1) (2 * d₂))
    let Kctrl := 6 * max (ks + 3) k₂ + 6 * max k₁ (max (ks + 3) k₂ + 2) + 64
    let A_t := s₁ * 17 ^ s₃ + ciw * 17; let A_s := ciw * (s₁ * 17 ^ s₃ + 17); let A_2 :=
      c₂ * 17 ^ d₂
    let C' := 6 * c₁ + A_t + A_s + A_2 + 85 + Kctrl + 1
    let ResG := {H₀ : Graph // ∃ G : Graph, H₀ = dominanceResidual G}
    let encRG : ResG ↪ List Bool := ⟨fun h => encGraph h.1, fun _ _ h =>
      Subtype.ext (encGraph.injective h)⟩
    have hcore_rg : ComputableInTimeAndSpace (fun h : ResG => searchCore h.1) encRG (encList encNat)
        (fun h => C' * 2 ^ (s₂ * h.1.induced.treewidth) * ((encRG h).length + 1) ^ D')
        (fun h => C' * 2 ^ (s₂ * h.1.induced.treewidth) * ((encRG h).length + 1) ^ D') := by
      refine ⟨_, _, inferInstance, (tm₂.comp (tms.iterateWhile true) true).comp tm₁ true,
        fun ⟨_, G, hH₀⟩ => ?_⟩
      subst hH₀
      let H₀ := dominanceResidual G; let r := H₀.distinctVertices.length
      let L := (encGraph H₀).length; let M := 16 * (L + 1) ^ 2
      let P := 2 ^ (s₂ * H₀.induced.treewidth); let Q := P * (L + 1) ^ D'
      obtain ⟨_, _, _, _, hleast, hall⟩ := minVertexCoverList_spec G
      have hts_bd : ∀ i ≤ r,
          s₁ * 2 ^ (s₂ * twOpt (vcSearchStepOpt^[i] (initS H₀))) *
            ((encOption encVCSearch (vcSearchStepOpt^[i] (initS H₀))).length + 1) ^ s₃ ≤
          s₁ * P * (M + 1) ^ s₃ := fun i hi => by
        obtain ⟨st, hst, htw, hlen⟩ := hall i hi; dsimp only [initS]; rw [hst]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ htw)))
          (Nat.pow_le_pow_left (Nat.succ_le_succ hlen) s₃)
      have hlen_bd : ∀ i ≤ r,
          (encOption encVCSearch (vcSearchStepOpt^[i] (initS H₀))).length ≤ M := fun i hi => by
        obtain ⟨st, hst, _, hlen⟩ := hall i hi
        dsimp only [initS]; rw [hst]; exact hlen
      have hraw := computesTidily_iterateWhile
        (w := fun i => encOption encVCSearch (vcSearchStepOpt^[i] (initS H₀))) (r := r)
        (fun i hi => by
          simpa only [Function.iterate_succ_apply'] using
            (htms (vcSearchStepOpt^[i] (initS H₀))).mono (hts_bd i hi) (hts_bd i hi))
        hlen_bd (fun i hi hnil => absurd (hleast.2 hnil) (Nat.not_le_of_gt hi)) hleast.1 true
      have hloop_t : (tms.iterateWhile true).ComputesTidilyInTimeAndSpace
          (encOption encVCSearch (initS H₀))
          (encOption encVCSearch (vcSearchStepOpt^[r] (initS H₀)))
          ((r + 1) * (s₁ * P * (M + 1) ^ s₃ + ciw * (M + 1)))
          (ciw * (s₁ * P * (M + 1) ^ s₃ + M + 1)) := by
        subst hciw
        exact TransformsTapes.mono hraw (by ring_nf; omega) (by ring_nf; omega)
      have hrun := ((h₁ H₀).comp
        (hloop_t.comp (h₂ (vcSearchStepOpt^[r] (initS H₀))) true) true).computesInTimeAndSpace
      have hP1 : 1 ≤ P := Nat.one_le_two_pow
      have h2D : 2 ≤ D' := (show 2 ≤ 2 * s₃ + 1 by omega).trans
        ((le_max_left _ _).trans (le_max_right _ _))
      have h1D : 1 ≤ (L + 1) ^ D' := Nat.one_le_pow _ _ (Nat.succ_pos L)
      have hM1 : M + 1 ≤ 17 * (L + 1) ^ 2 := by
        dsimp [M]; have := Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L); omega
      have hMQ : M ≤ 17 * Q :=
        ((Nat.le_succ M).trans hM1).trans
          ((Nat.mul_le_mul_left 17 (Nat.pow_le_pow_right (Nat.succ_pos L) h2D)).trans
            (Nat.mul_le_mul_left 17 (Nat.le_mul_of_pos_left _ hP1)))
      have hrL : r + 1 ≤ L + 1 := Nat.succ_le_succ (Graph.length_distinctVertices_le H₀)
      have ht_lp : (r + 1) * (s₁ * P * (M + 1) ^ s₃ + ciw * (M + 1)) ≤ A_t * Q := by
        have hMs : (M + 1) ^ s₃ ≤ 17 ^ s₃ * (L + 1) ^ (2 * s₃) :=
          (Nat.pow_le_pow_left hM1 s₃).trans_eq (by rw [Nat.mul_pow, ← pow_mul])
        have h2s : (L + 1) ^ 2 ≤ (L + 1) ^ (2 * s₃) :=
          Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)
        have ha : s₁ * P * (M + 1) ^ s₃ ≤ s₁ * 17 ^ s₃ * (P * (L + 1) ^ (2 * s₃)) :=
          (Nat.mul_le_mul_left (s₁ * P) hMs).trans_eq (by ring)
        have hb : ciw * (M + 1) ≤ ciw * 17 * (P * (L + 1) ^ (2 * s₃)) :=
          ((Nat.mul_le_mul_left ciw (hM1.trans (Nat.mul_le_mul_left 17 h2s))).trans
            (Nat.mul_le_mul_left ciw (Nat.mul_le_mul_left 17
              (Nat.le_mul_of_pos_left _ hP1)))).trans_eq (by ring)
        have hLD : (L + 1) ^ (2 * s₃ + 1) ≤ (L + 1) ^ D' :=
          Nat.pow_le_pow_right (Nat.succ_pos L) ((le_max_left _ _).trans (le_max_right _ _))
        calc (r + 1) * (s₁ * P * (M + 1) ^ s₃ + ciw * (M + 1))
            ≤ (L + 1) * (A_t * (P * (L + 1) ^ (2 * s₃))) :=
              Nat.mul_le_mul hrL ((add_le_add ha hb).trans_eq (by dsimp [A_t]; ring))
          _ = A_t * (P * (L + 1) ^ (2 * s₃ + 1)) := by rw [pow_succ]; ring
          _ ≤ A_t * Q := Nat.mul_le_mul_left A_t (Nat.mul_le_mul_left P hLD)
      have hs_lp : ciw * (s₁ * P * (M + 1) ^ s₃ + M + 1) ≤ A_s * Q := by
        have hMs : (M + 1) ^ s₃ ≤ 17 ^ s₃ * (L + 1) ^ D' :=
          ((Nat.pow_le_pow_left hM1 s₃).trans_eq (by rw [Nat.mul_pow, ← pow_mul])).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos L)
              ((Nat.le_succ _).trans ((le_max_left _ _).trans (le_max_right _ _)))))
        have ha : s₁ * P * (M + 1) ^ s₃ ≤ s₁ * 17 ^ s₃ * Q :=
          (Nat.mul_le_mul_left (s₁ * P) hMs).trans_eq (by dsimp [Q]; ring)
        have hMD : M + 1 ≤ 17 * Q :=
          (hM1.trans (Nat.mul_le_mul_left 17 (Nat.pow_le_pow_right (Nat.succ_pos L) h2D))).trans
            (Nat.mul_le_mul_left 17 (Nat.le_mul_of_pos_left _ hP1))
        exact (Nat.mul_le_mul_left ciw (by
          rw [add_assoc]; exact (add_le_add ha hMD).trans_eq (by ring))).trans_eq
          (mul_assoc _ _ _).symm
      have ht1 : c₁ * (L + 1) ^ d₁ ≤ c₁ * Q :=
        (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right (Nat.succ_pos L) (le_max_left _ _))).trans
          (Nat.mul_le_mul_left c₁ (Nat.le_mul_of_pos_left _ hP1))
      have hinit_q : (encOption encVCSearch (initS H₀)).length ≤ c₁ * Q :=
        (h₁ H₀).length_output_le.trans ht1
      have hfin_q : (encOption encVCSearch (vcSearchStepOpt^[r] (initS H₀))).length ≤ 17 * Q :=
        (hlen_bd r le_rfl).trans hMQ
      have ht2 : c₂ * ((encOption encVCSearch (vcSearchStepOpt^[r] (initS H₀))).length + 1) ^ d₂ ≤
          A_2 * Q := by
        have h1 : ((encOption encVCSearch (vcSearchStepOpt^[r] (initS H₀))).length + 1) ^ d₂ ≤
            17 ^ d₂ * (L + 1) ^ D' :=
          ((Nat.pow_le_pow_left ((Nat.succ_le_succ (hlen_bd r le_rfl)).trans hM1) d₂).trans_eq
            (by rw [Nat.mul_pow, ← pow_mul])).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos L)
              ((le_max_right _ _).trans (le_max_right _ _))))
        exact ((Nat.mul_le_mul_left c₂ h1).trans
          (Nat.mul_le_mul_left c₂ (Nat.mul_le_mul_left _
            (Nat.le_mul_of_pos_left _ hP1)))).trans_eq (by dsimp [A_2, Q]; ring)
      have hKc : Kctrl ≤ Kctrl * Q := Nat.le_mul_of_pos_right Kctrl (Nat.mul_pos hP1 h1D)
      have hCQ : C' * P * (L + 1) ^ D' =
          6 * (c₁ * Q) + A_t * Q + A_s * Q + A_2 * Q + 5 * (17 * Q) + Kctrl * Q + Q := by
        dsimp [C', Q]; ring
      refine ⟨hrun.1, hrun.2.1.mono ?_, hrun.2.2.mono ?_⟩
      · calc c₁ * (L + 1) ^ d₁ + ((r + 1) * (s₁ * P * (M + 1) ^ s₃ + ciw * (M + 1)) +
              c₂ * ((encOption encVCSearch (vcSearchStepOpt^[r] (initS H₀))).length + 1) ^ d₂ +
              4 * (encOption encVCSearch (vcSearchStepOpt^[r] (initS H₀))).length + 9) +
              4 * (encOption encVCSearch (initS H₀)).length + 9
            ≤ c₁ * Q + (A_t * Q + A_2 * Q + 4 * (17 * Q) + 9) + 4 * (c₁ * Q) + 9 :=
              add_le_add (add_le_add (add_le_add ht1 (add_le_add (add_le_add
                (add_le_add ht_lp ht2) (Nat.mul_le_mul_left 4 hfin_q)) le_rfl))
                (Nat.mul_le_mul_left 4 hinit_q)) le_rfl
          _ ≤ 6 * (c₁ * Q) + A_t * Q + A_s * Q + A_2 * Q + 5 * (17 * Q) + Kctrl * Q + Q := by
              have h18 : 18 ≤ Kctrl * Q := (show 18 ≤ Kctrl by dsimp [Kctrl]; omega).trans hKc
              set x1 := c₁ * Q; set x2 := A_t * Q; set x3 := A_s * Q; set x4 := A_2 * Q
              set x5 := 17 * Q; set x6 := Kctrl * Q; omega
          _ = C' * P * (L + 1) ^ D' := hCQ.symm
      · calc c₁ * (L + 1) ^ d₁ + (ciw * (s₁ * P * (M + 1) ^ s₃ + M + 1) +
              c₂ * ((encOption encVCSearch (vcSearchStepOpt^[r] (initS H₀))).length + 1) ^ d₂ +
              5 * (encOption encVCSearch (vcSearchStepOpt^[r] (initS H₀))).length +
              (6 * max (ks + 3) k₂ + 20)) +
              5 * (encOption encVCSearch (initS H₀)).length +
              (6 * max k₁ (max (ks + 3) k₂ + 2) + 20)
            ≤ c₁ * Q + (A_s * Q + A_2 * Q + 5 * (17 * Q) + (6 * max (ks + 3) k₂ + 20)) +
              5 * (c₁ * Q) + (6 * max k₁ (max (ks + 3) k₂ + 2) + 20) :=
              add_le_add (add_le_add (add_le_add ht1 (add_le_add (add_le_add
                (add_le_add hs_lp ht2) (Nat.mul_le_mul_left 5 hfin_q)) le_rfl))
                (Nat.mul_le_mul_left 5 hinit_q)) le_rfl
          _ ≤ 6 * (c₁ * Q) + A_t * Q + A_s * Q + A_2 * Q + 5 * (17 * Q) + Kctrl * Q + Q := by
              have hctrl_le : (6 * max (ks + 3) k₂ + 20) +
                  (6 * max k₁ (max (ks + 3) k₂ + 2) + 20) ≤ Kctrl * Q :=
                (show _ ≤ Kctrl by dsimp [Kctrl]; omega).trans hKc
              set x1 := c₁ * Q; set x2 := A_t * Q; set x3 := A_s * Q; set x4 := A_2 * Q
              set x5 := 17 * Q; set x6 := Kctrl * Q
              set y1 := 6 * max (ks + 3) k₂ + 20
              set y2 := 6 * max k₁ (max (ks + 3) k₂ + 2) + 20; omega
          _ = C' * P * (L + 1) ^ D' := hCQ.symm
    have hpre_rg : ComputableInPolyTime
        (fun G : Graph => (⟨dominanceResidual G, G, rfl⟩ : ResG)) encGraph encRG :=
      computableInPolyTime_dominanceResidual
    have hpost_rg : ComputableInPolyTime
        (fun p : Graph × List ℕ => orderedDominantList p.1 ++ p.2)
        (encPair encGraph (encList encNat)) (encList encNat) := by
      have hp := id' (encIn := encPair encGraph (encList encNat))
      exact (computableInPolyTime_orderedDominantList.comp hp.fst').listAppend' hp.snd'
    have hD'_pos : 1 ≤ D' := by
      dsimp [D']
      have h0 : 1 ≤ 2 * s₃ + 1 := by omega
      exact h0.trans ((le_max_left _ _).trans (le_max_right _ _))
    exact wrap_exp_tm (by dsimp [C']; omega) hs2 hD'_pos hpre_rg hcore_rg hpost_rg
  obtain ⟨u₁, u₂, u₃, hu1, hu2, hu3, htm⟩ := hsearch_tm
  exact ⟨u₁, u₂, u₃, hu1, hu2, hu3, fun G =>
    ⟨(minVertexCoverList_spec G).1, (minVertexCoverList_spec G).2.1,
      (minVertexCoverList_spec G).2.2.1, (minVertexCoverList_spec G).2.2.2.1⟩, htm⟩

end Papers.arxiv_1904_12503

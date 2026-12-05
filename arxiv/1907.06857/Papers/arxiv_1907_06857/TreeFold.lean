module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Filtser, Lee-Ad Gottlieb, Robert
   Krauthgamer, "Labelings vs. Embeddings: On Distributed Representations of Distances",
   arXiv:1907.06857, https://arxiv.org/abs/1907.06857. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 (Helpers): Tree Paths, Balanced Separators, Gluing, and Two-Terminal Folding

This module provides the weighted-tree primitives used in `Trees.lean` to prove **Lemma 4.1**
(`lem:terminalTree`) and **Theorem 4.2** (`thm:TreePriorLinfty`) of Filtser, Gottlieb, and
Krauthgamer (`arXiv:1907.06857`):

1. Unique tree paths, shortest-path additivity, and distance preservation along injective
   weight-preserving homomorphisms (`vertexDist_map_of_injective_hom_isTree`).
2. Balanced `2/3`-separator of a finite weighted tree via the 1-median potential
   (`exists_balanced_split`), natively handling the case where the separator vertex is itself a
   terminal without zero-weight dummy edges.
3. Gluing two weighted trees at distinguished root vertices (`glueTrees`).
4. The `k = 2` terminal folding lemma (`lem_terminal_tree_two`), folding the unique path between
   two terminals `t₁ ≠ t₂` around their (possibly virtual) midpoint onto a strictly positive-weight
   spine tree.
-/

namespace Papers.arxiv_1907_06857

public section

open SimpleGraph

/-! ### Section 1: Unique tree paths, distances, and homomorphisms -/

/-- The unique simple path between `u` and `v` in a tree `G`. -/
noncomputable def treePath {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (u v : V) :
    G.Walk u v :=
  (hT.existsUnique_path u v).choose

theorem treePath_isPath {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (u v : V) :
    (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

theorem treePath_unique {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : p = treePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

theorem treePath_self {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (u : V) :
    treePath hT u u = .nil :=
  (treePath_unique hT SimpleGraph.Walk.IsPath.nil).symm

theorem treePath_reverse {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (u v : V) :
    (treePath hT u v).reverse = treePath hT v u :=
  treePath_unique hT (treePath_isPath hT u v).reverse

/-- In a finite weighted tree, `vertexDist` equals the `walkLength` of the unique tree path. -/
theorem vertexDist_eq_walkLength_treePath {V : Type*} [Finite V]
    (W : WeightedGraph V) (hT : W.graph.IsTree) (u v : V) :
    vertexDist W.graph W.weight u v = walkLength W.weight (treePath hT u v) := by
  obtain ⟨p, hp, hlen⟩ := exists_isPath_walkLength_eq_vertexDist
    (fun _ _ h ↦ W.weight_nonneg h) (W.connected u v)
  rw [← hlen, treePath_unique hT hp]

/-- Distance additivity along any vertex lying on the unique tree path between `u` and `v`. -/
theorem vertexDist_eq_add_of_mem_support {V : Type*} [Finite V]
    (W : WeightedGraph V) (hT : W.graph.IsTree) {u v s : V}
    (hs : s ∈ (treePath hT u v).support) :
    vertexDist W.graph W.weight u v =
      vertexDist W.graph W.weight u s + vertexDist W.graph W.weight s v := by
  classical
  rw [vertexDist_eq_walkLength_treePath W hT u v,
    vertexDist_eq_walkLength_treePath W hT u s,
    vertexDist_eq_walkLength_treePath W hT s v]
  have hp := treePath_isPath hT u v
  have h1 : (treePath hT u v).takeUntil s hs = treePath hT u s :=
    treePath_unique hT (hp.takeUntil hs)
  have h2 : (treePath hT u v).dropUntil s hs = treePath hT s v :=
    treePath_unique hT (hp.dropUntil hs)
  rw [← h1, ← h2, ← walkLength_append, SimpleGraph.Walk.take_spec]

private lemma walkLength_map {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {w₁ : Sym2 V₁ → ℝ} {w₂ : Sym2 V₂ → ℝ} (φ : G₁ →g G₂)
    (hw : ∀ ⦃a b : V₁⦄, G₁.Adj a b → w₂ s(φ a, φ b) = w₁ s(a, b))
    {u v : V₁} (p : G₁.Walk u v) :
    walkLength w₂ (p.map φ) = walkLength w₁ p := by
  induction p with
  | nil => simp [walkLength_nil]
  | cons hadj rest ih =>
      simp only [SimpleGraph.Walk.map_cons, walkLength_cons, hw hadj, ih]

/-- Any injective weight-preserving graph homomorphism between finite weighted trees is an exact
isometry for `vertexDist`. -/
theorem vertexDist_map_of_injective_hom_isTree {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (W₁ : WeightedGraph V₁) (hT₁ : W₁.graph.IsTree)
    (W₂ : WeightedGraph V₂) (hT₂ : W₂.graph.IsTree)
    (φ : W₁.graph →g W₂.graph) (hinj : Function.Injective φ)
    (hw : ∀ ⦃a b : V₁⦄, W₁.graph.Adj a b → W₂.weight s(φ a, φ b) = W₁.weight s(a, b))
    (u v : V₁) :
    vertexDist W₂.graph W₂.weight (φ u) (φ v) = vertexDist W₁.graph W₁.weight u v := by
  rw [vertexDist_eq_walkLength_treePath W₂ hT₂ (φ u) (φ v),
    vertexDist_eq_walkLength_treePath W₁ hT₁ u v]
  have hmap_path : ((treePath hT₁ u v).map φ).IsPath :=
    (SimpleGraph.Walk.isPath_map_iff_of_injective hinj).mpr (treePath_isPath hT₁ u v)
  rw [← treePath_unique hT₂ hmap_path, walkLength_map φ hw]

/-- Transport a weighted graph along a bijection of its vertex type. -/
def weightedGraphEquiv {V₁ V₂ : Type*} (W : WeightedGraph V₁) (e : V₁ ≃ V₂) :
    WeightedGraph V₂ where
  graph := W.graph.comap e.symm
  weight := fun s ↦ W.weight (s.map e.symm)
  weight_pos := fun _ _ hadj ↦ W.weight_pos hadj
  connected := by
    let iso : W.graph ≃g W.graph.comap e.symm :=
      { toEquiv := e
        map_rel_iff' := by intro a b; simp [SimpleGraph.comap_adj] }
    exact iso.connected_iff.mp W.connected

theorem weightedGraphEquiv_isTree {V₁ V₂ : Type*} (W : WeightedGraph V₁) (hT : W.graph.IsTree)
    (e : V₁ ≃ V₂) : (weightedGraphEquiv W e).graph.IsTree := by
  let iso : W.graph ≃g (weightedGraphEquiv W e).graph :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [weightedGraphEquiv, SimpleGraph.comap_adj] }
  exact iso.isTree_iff.mp hT

theorem weightedGraphEquiv_vertexDist {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (W : WeightedGraph V₁) (hT : W.graph.IsTree) (e : V₁ ≃ V₂) (u v : V₁) :
    vertexDist (weightedGraphEquiv W e).graph (weightedGraphEquiv W e).weight (e u) (e v) =
      vertexDist W.graph W.weight u v := by
  let φ : W.graph →g (weightedGraphEquiv W e).graph :=
    { toFun := e
      map_rel' := by intro a b hab; simpa [weightedGraphEquiv, SimpleGraph.comap_adj] using hab }
  exact vertexDist_map_of_injective_hom_isTree W hT (weightedGraphEquiv W e)
    (weightedGraphEquiv_isTree W hT e) φ e.injective
    (fun a b _ ↦ by change W.weight (Sym2.map e.symm s(e a, e b)) = W.weight s(a, b); simp)
    u v

/-! ### Section 2: Tree branches, induced subtrees, and balanced `2/3`-separator -/

/-- The branch of tree `G` at `s` in the direction of `u`: all vertices `x` whose unique path from
`s` passes through `u`. -/
private noncomputable def branch {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hT : G.IsTree) (s u : V) : Finset V :=
  Finset.univ.filter fun x ↦ u ∈ (treePath hT s x).support

private lemma mem_branch_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hT : G.IsTree) (s u x : V) :
    x ∈ branch hT s u ↔ u ∈ (treePath hT s x).support := by
  simp [branch]

private lemma notMem_branch_self {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hT : G.IsTree) {s u : V} (hadj : G.Adj s u) : s ∉ branch hT s u := by
  rw [mem_branch_iff, treePath_self]
  simp [hadj.ne.symm]

private lemma mem_branch_iff_snd {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hT : G.IsTree) {s u : V} (hadj : G.Adj s u) (x : V) :
    x ∈ branch hT s u ↔ x ≠ s ∧ (treePath hT s x).snd = u := by
  rw [mem_branch_iff]
  constructor
  · intro hmem
    have hne : x ≠ s := by
      rintro rfl
      rw [treePath_self] at hmem
      simp [hadj.ne.symm] at hmem
    exact ⟨hne, (hT.isAcyclic.eq_snd_of_adj_start (treePath_isPath hT s x) hadj hmem).symm⟩
  · rintro ⟨hne, hsnd⟩
    cases hp : treePath hT s x with
    | nil => exact absurd rfl hne
    | cons h1 rest =>
        simp only [hp, SimpleGraph.Walk.snd_cons] at hsnd
        subst hsnd
        exact List.mem_cons_of_mem _ rest.start_mem_support

private lemma treePath_cons_of_mem_branch {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hT : G.IsTree) {u v x : V} (hadj : G.Adj u v)
    (hx : x ∈ branch hT u v) :
    treePath hT u x = .cons hadj (treePath hT v x) := by
  have h1 : v ∈ (treePath hT u x).support := (mem_branch_iff hT u v x).mp hx
  have hne : x ≠ u := by
    rintro rfl
    exact notMem_branch_self hT hadj hx
  have hnot : u ∉ (treePath hT v x).support := by
    have hrev := hT.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
      (treePath_isPath hT x u) (treePath_isPath hT x v) hadj (by
        rw [← treePath_reverse hT u x, SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact h1)
    rwa [← treePath_reverse hT v x, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hrev
  have hpath : (SimpleGraph.Walk.cons hadj (treePath hT v x)).IsPath :=
    (treePath_isPath hT v x).cons hnot
  exact (treePath_unique hT hpath).symm

private lemma mem_branch_or_symm {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hT : G.IsTree) {u v : V} (hadj : G.Adj u v) (x : V) :
    x ∈ branch hT u v ↔ x ∉ branch hT v u := by
  rw [mem_branch_iff, mem_branch_iff]
  constructor
  · intro hv hu
    have h1 : v ∈ (treePath hT x u).support := by
      rw [← treePath_reverse hT u x, SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hv
    have h2 : u ∈ (treePath hT x v).support := by
      rw [← treePath_reverse hT v x, SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hu
    exact hT.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
      (treePath_isPath hT x u) (treePath_isPath hT x v) hadj h1 h2
  · intro hnot
    have hnot' : u ∉ (treePath hT x v).support := by
      rwa [← treePath_reverse hT v x, SimpleGraph.Walk.support_reverse, List.mem_reverse]
    have h1 := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
      (treePath_isPath hT x u) (treePath_isPath hT x v) hadj hnot'
    rwa [← treePath_reverse hT u x, SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1

private lemma mem_support_of_diff_branch {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) {s x y : V}
    (hdiff : x = s ∨ y = s ∨ (treePath hT s x).snd ≠ (treePath hT s y).snd) :
    s ∈ (treePath hT x y).support := by
  classical
  rcases hdiff with rfl | rfl | hne
  · exact (treePath hT x y).start_mem_support
  · exact (treePath hT x y).end_mem_support
  · by_cases hxs : x = s
    · subst hxs; exact (treePath hT x y).start_mem_support
    by_cases hys : y = s
    · subst hys; exact (treePath hT x y).end_mem_support
    let p₁ := treePath hT x s
    let p₂ := treePath hT s y
    have hpath : (p₁.append p₂).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      refine List.nodup_append.mpr ⟨(treePath_isPath hT x s).support_nodup,
        (treePath_isPath hT s y).support_nodup.tail, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_⟩
      subst hEq
      have hz_p2 : z₁ ∈ p₂.support := List.mem_of_mem_tail hz₂
      have hzs : z₁ ≠ s := by
        intro hEq
        have hnod := (treePath_isPath hT s y).support_nodup
        have hcons : p₂.support = s :: p₂.support.tail := by
          cases p₂ with
          | nil => rfl
          | cons _ _ => rfl
        rw [hcons, List.nodup_cons] at hnod
        exact hnod.1 (hEq ▸ hz₂)
      have hz_sx : z₁ ∈ (treePath hT s x).support := by
        rwa [← treePath_reverse hT x s, SimpleGraph.Walk.support_reverse, List.mem_reverse]
      have htake_x : (treePath hT s x).takeUntil z₁ hz_sx = treePath hT s z₁ :=
        treePath_unique hT ((treePath_isPath hT s x).takeUntil hz_sx)
      have htake_y : (treePath hT s y).takeUntil z₁ hz_p2 = treePath hT s z₁ :=
        treePath_unique hT ((treePath_isPath hT s y).takeUntil hz_p2)
      have hsnd_x : (treePath hT s x).snd = (treePath hT s z₁).snd := by
        cases hpx : treePath hT s x with
        | nil => exact absurd rfl (Ne.symm hxs)
        | cons h rest =>
            have hz_rest : z₁ ∈ rest.support := by
              rw [hpx, SimpleGraph.Walk.support_cons, List.mem_cons] at hz_sx
              exact hz_sx.resolve_left hzs
            have ht := SimpleGraph.Walk.takeUntil_cons hz_rest hzs.symm h
            have hcopy : (treePath hT s x).takeUntil z₁ hz_sx =
                .cons h (rest.takeUntil z₁ hz_rest) := by
              simpa [hpx] using ht
            rw [hcopy] at htake_x
            rw [← htake_x]
            simp
      have hsnd_y : (treePath hT s y).snd = (treePath hT s z₁).snd := by
        cases hpy : treePath hT s y with
        | nil => exact absurd rfl (Ne.symm hys)
        | cons h rest =>
            have hz_rest : z₁ ∈ rest.support := by
              dsimp only [p₂] at hz_p2
              rw [hpy, SimpleGraph.Walk.support_cons, List.mem_cons] at hz_p2
              exact hz_p2.resolve_left hzs
            have ht := SimpleGraph.Walk.takeUntil_cons hz_rest hzs.symm h
            have hcopy : (treePath hT s y).takeUntil z₁ hz_p2 =
                .cons h (rest.takeUntil z₁ hz_rest) := by
              simpa [hpy] using ht
            rw [hcopy] at htake_y
            rw [← htake_y]
            simp
      exact hne (hsnd_x.trans hsnd_y.symm)
    rw [← treePath_unique hT hpath, SimpleGraph.Walk.support_append]
    exact List.mem_append_left _ p₁.end_mem_support

private lemma liftWalk_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ S) :
    (G.induce S).Reachable ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj rest ih =>
      have hu : _ ∈ S := hp _ (List.mem_cons_self ..)
      have hrest : ∀ z ∈ rest.support, z ∈ S := fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)
      have hv : _ ∈ S := hrest _ rest.start_mem_support
      exact (SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨_, hu⟩ ⟨_, hv⟩ from hadj)).trans
        (ih hrest)

private lemma isTree_induce_union_branches {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hT : G.IsTree) (s : V) (S : Finset V)
    (hS : ∀ u ∈ S, G.Adj s u) :
    let V₁ : Finset V := insert s (S.biUnion fun u ↦ branch hT s u)
    (G.induce (V₁ : Set V)).IsTree := by
  intro V₁
  refine ⟨?_, hT.isAcyclic.induce _⟩
  have : Nonempty ↥(V₁ : Set V) := ⟨⟨s, Finset.mem_insert_self _ _⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
  have hreach_s : ∀ (a : V) (ha : a ∈ V₁),
      (G.induce (V₁ : Set V)).Reachable ⟨s, Finset.mem_insert_self _ _⟩ ⟨a, ha⟩ := by
    intro a ha
    have hsupp : ∀ z ∈ (treePath hT s a).support, z ∈ (V₁ : Set V) := by
      intro z hz
      rcases eq_or_ne z s with rfl | hzs
      · exact Finset.mem_insert_self _ _
      · have ha_ne : a ≠ s := by
          rintro rfl
          rw [treePath_self] at hz
          exact hzs (List.mem_singleton.mp hz)
        have ha_mem : a ∈ S.biUnion (fun u ↦ branch hT s u) :=
          (Finset.mem_insert.mp ha).resolve_left ha_ne
        rcases Finset.mem_biUnion.mp ha_mem with ⟨u, huS, hau⟩
        have hsnd_a : (treePath hT s a).snd = u :=
          ((mem_branch_iff_snd hT (hS u huS) a).mp hau).2
        have htake : (treePath hT s a).takeUntil z hz = treePath hT s z :=
          treePath_unique hT ((treePath_isPath hT s a).takeUntil hz)
        have hsnd_z : (treePath hT s z).snd = u := by
          cases hpa : treePath hT s a with
          | nil => exact absurd rfl ha_ne
          | cons h rest =>
              have hz_rest : z ∈ rest.support := by
                rw [hpa, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                exact hz.resolve_left hzs
              have ht := SimpleGraph.Walk.takeUntil_cons hz_rest hzs.symm h
              have hcopy : (treePath hT s a).takeUntil z hz =
                  .cons h (rest.takeUntil z hz_rest) := by
                simpa [hpa] using ht
              rw [hcopy] at htake
              rw [← htake, ← hsnd_a, hpa]
              simp
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, huS,
          (mem_branch_iff_snd hT (hS u huS) z).mpr ⟨hzs, hsnd_z⟩⟩)
    exact liftWalk_induce (treePath hT s a) hsupp
  exact (hreach_s x hx).symm.trans (hreach_s y hy)

/-- Balanced `2/3`-separator of a finite weighted tree `W` with respect to a terminal set `K` of
size `≥ 3`, without introducing zero-weight dummy edges even when the separator vertex `s ∈ K`. -/
theorem exists_balanced_split {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) (hT : W.graph.IsTree) (K : Finset V) (hK : 3 ≤ K.card) :
    ∃ (s : V) (V₁ V₂ K₁ K₂ : Finset V),
      s ∈ V₁ ∧ s ∈ V₂ ∧ V₁ ∪ V₂ = Finset.univ ∧ V₁ ∩ V₂ = {s} ∧
      K₁ ⊆ V₁ ∧ K₂ ⊆ V₂ ∧ K₁ ∪ K₂ = K ∧ Disjoint K₁ K₂ ∧
      1 ≤ K₁.card ∧ 3 * K₁.card ≤ 2 * K.card ∧
      1 ≤ K₂.card ∧ 3 * K₂.card ≤ 2 * K.card ∧
      (W.graph.induce (V₁ : Set V)).IsTree ∧
      (W.graph.induce (V₂ : Set V)).IsTree ∧
      (∀ x ∈ V₁, ∀ y ∈ V₂,
        vertexDist W.graph W.weight x y =
          vertexDist W.graph W.weight x s + vertexDist W.graph W.weight s y) := by
  classical
  -- Step 1: Pick a 1-median `s` minimizing `Φ(u) = ∑ x ∈ K, (treePath hT u x).length`.
  let Φ (u : V) : ℕ := ∑ x ∈ K, (treePath hT u x).length
  have huniv_ne : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr hT.connected.nonempty
  obtain ⟨s, -, hs_min⟩ := Finset.exists_min_image Finset.univ Φ huniv_ne
  let bwt (u v : V) : ℕ := (K ∩ branch hT u v).card
  -- Every neighbor `v` of `s` has `2 * bwt s v ≤ K.card`.
  have hbwt_half : ∀ v : V, W.graph.Adj s v → 2 * bwt s v ≤ K.card := by
    intro v hsv
    have hsplit_K : K = (K ∩ branch hT s v) ∪ (K ∩ branch hT v s) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hx
        by_cases h1 : x ∈ branch hT s v
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, by
            have := (mem_branch_or_symm hT hsv.symm x).mpr h1
            exact this⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj_K : Disjoint (K ∩ branch hT s v) (K ∩ branch hT v s) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact ((mem_branch_or_symm hT hsv x).mp (Finset.mem_inter.mp hx1).2)
        (Finset.mem_inter.mp hx2).2
    have hsum_card : bwt s v + bwt v s = K.card := by
      dsimp only [bwt]
      rw [← Finset.card_union_of_disjoint hdisj_K, ← hsplit_K]
    have hΦ_s : Φ s = (∑ x ∈ K ∩ branch hT s v, (treePath hT s x).length) +
        (∑ x ∈ K ∩ branch hT v s, (treePath hT s x).length) := by
      dsimp only [Φ]
      conv_lhs => rw [hsplit_K]
      exact Finset.sum_union hdisj_K
    have hΦ_v : Φ v = (∑ x ∈ K ∩ branch hT s v, (treePath hT v x).length) +
        (∑ x ∈ K ∩ branch hT v s, (treePath hT v x).length) := by
      dsimp only [Φ]
      conv_lhs => rw [hsplit_K]
      exact Finset.sum_union hdisj_K
    have hlen1 : ∑ x ∈ K ∩ branch hT s v, (treePath hT s x).length =
        (∑ x ∈ K ∩ branch hT s v, (treePath hT v x).length) + bwt s v := by
      have h1 : ∀ x ∈ K ∩ branch hT s v,
          (treePath hT s x).length = (treePath hT v x).length + 1 := fun x hx ↦ by
        rw [treePath_cons_of_mem_branch hT hsv (Finset.mem_inter.mp hx).2]
        simp
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hlen2 : ∑ x ∈ K ∩ branch hT v s, (treePath hT v x).length =
        (∑ x ∈ K ∩ branch hT v s, (treePath hT s x).length) + bwt v s := by
      have h2 : ∀ x ∈ K ∩ branch hT v s,
          (treePath hT v x).length = (treePath hT s x).length + 1 := fun x hx ↦ by
        rw [treePath_cons_of_mem_branch hT hsv.symm (Finset.mem_inter.mp hx).2]
        simp
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hle := hs_min v (Finset.mem_univ v)
    omega
  -- Step 2: Partition `N := neighborFinset s` into `S₁` and `S₂ = N \ S₁` so that
  -- `lo ≤ ∑ v ∈ S₁, bwt s v ≤ hi` with `lo = (K.card + 2) / 3`, `hi = 2 * K.card / 3`.
  let N : Finset V := Finset.univ.filter fun u ↦ W.graph.Adj s u
  have hN_adj : ∀ u ∈ N, W.graph.Adj s u := fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hbranch_disj : Set.PairwiseDisjoint (N : Set V) (fun u ↦ branch hT s u) := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint (branch hT s u₁) (branch hT s u₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := ((mem_branch_iff_snd hT (hN_adj u₁ hu₁) x).mp hx1).2
    have h2 := ((mem_branch_iff_snd hT (hN_adj u₂ hu₂) x).mp hx2).2
    exact hne (h1.symm.trans h2)
  have hbranch_cov : ∀ x : V, x ≠ s → ∃ u ∈ N, x ∈ branch hT s u := by
    intro x hxs
    cases hpx : treePath hT s x with
    | nil => exact absurd rfl hxs.symm
    | cons hadj rest =>
        refine ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
        rw [mem_branch_iff, hpx, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ rest.start_mem_support
  have hN_sum : ∑ u ∈ N, bwt s u = (K.erase s).card := by
    have hdisjK : Set.PairwiseDisjoint (N : Set V) (fun u ↦ K ∩ branch hT s u) := by
      intro u₁ hu₁ u₂ hu₂ hne
      exact (hbranch_disj hu₁ hu₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [show (∑ u ∈ N, bwt s u) = (N.biUnion fun u ↦ K ∩ branch hT s u).card from
      (Finset.card_biUnion hdisjK).symm]
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨u, huN, hxK, hxB⟩
      exact ⟨fun hxs ↦ by subst hxs; exact notMem_branch_self hT (hN_adj u huN) hxB, hxK⟩
    · rintro ⟨hxs, hxK⟩
      obtain ⟨u, huN, hxB⟩ := hbranch_cov x hxs
      exact ⟨u, huN, hxK, hxB⟩
  have hN_sum_ge : K.card - 1 ≤ ∑ u ∈ N, bwt s u := by
    rw [hN_sum]
    have := Finset.card_erase_le (s := K) (a := s)
    by_cases hsK : s ∈ K
    · rw [Finset.card_erase_of_mem hsK]
    · rw [Finset.erase_eq_of_notMem hsK]; omega
  let lo : ℕ := (K.card + 2) / 3
  let hi : ℕ := 2 * K.card / 3
  have hS1_ex : ∃ S₁ : Finset V, S₁ ⊆ N ∧ lo ≤ ∑ u ∈ S₁, bwt s u ∧ ∑ u ∈ S₁, bwt s u ≤ hi := by
    by_cases hbig : ∃ u ∈ N, lo ≤ bwt s u
    · obtain ⟨u, huN, hulo⟩ := hbig
      have huhalf := hbwt_half u (hN_adj u huN)
      refine ⟨{u}, Finset.singleton_subset_iff.mpr huN, by simpa using hulo, ?_⟩
      simp only [Finset.sum_singleton]
      omega
    · push Not at hbig
      -- Greedily build a subset `S₁ ⊆ N` by induction on `N`.
      have hgreedy : ∀ T : Finset V, T ⊆ N → lo ≤ ∑ u ∈ T, bwt s u →
          ∃ S₁ ⊆ T, lo ≤ ∑ u ∈ S₁, bwt s u ∧ ∑ u ∈ S₁, bwt s u ≤ hi := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _ h0; simp at h0; omega
        | @insert a T ha ih =>
            intro hTN hsum
            by_cases hTlo : lo ≤ ∑ u ∈ T, bwt s u
            · obtain ⟨S₁, hS₁T, h1, h2⟩ := ih ((Finset.subset_insert a T).trans hTN) hTlo
              exact ⟨S₁, hS₁T.trans (Finset.subset_insert a T), h1, h2⟩
            · refine ⟨insert a T, Finset.Subset.refl _, hsum, ?_⟩
              rw [Finset.sum_insert ha]
              have ha_lt := hbig a (hTN (Finset.mem_insert_self a T))
              omega
      exact hgreedy N (Finset.Subset.refl N) (by omega)
  obtain ⟨S₁, hS₁N, hS₁_lo, hS₁_hi⟩ := hS1_ex
  let S₂ : Finset V := N \ S₁
  let V₁ : Finset V := insert s (S₁.biUnion fun u ↦ branch hT s u)
  let V₂ : Finset V := insert s (S₂.biUnion fun u ↦ branch hT s u)
  let K₁ : Finset V := K ∩ (S₁.biUnion fun u ↦ branch hT s u)
  let K₂ : Finset V := K \ K₁
  have hK1_card : K₁.card = ∑ u ∈ S₁, bwt s u := by
    have hdisjK : Set.PairwiseDisjoint (S₁ : Set V) (fun u ↦ K ∩ branch hT s u) := fun u₁ hu₁ u₂ hu₂
      hne ↦ (hbranch_disj (hS₁N hu₁) (hS₁N hu₂) hne).mono Finset.inter_subset_right
        Finset.inter_subset_right
    have heq : K₁ = S₁.biUnion (fun u ↦ K ∩ branch hT s u) := by
      ext x
      simp only [K₁, Finset.mem_inter, Finset.mem_biUnion]
      exact ⟨fun ⟨hxK, u, hu, hxu⟩ ↦ ⟨u, hu, hxK, hxu⟩, fun ⟨u, hu, hxK, hxu⟩ ↦ ⟨hxK, u, hu, hxu⟩⟩
    rw [heq, Finset.card_biUnion hdisjK]
  have hK1_sub_K : K₁ ⊆ K := Finset.inter_subset_left
  have hK2_card : K₂.card = K.card - K₁.card := Finset.card_sdiff_of_subset hK1_sub_K
  have hV12_union : V₁ ∪ V₂ = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, V₁, V₂, Finset.mem_insert,
      Finset.mem_biUnion]
    by_cases hxs : x = s
    · exact Or.inl (Or.inl hxs)
    · obtain ⟨u, huN, hxB⟩ := hbranch_cov x hxs
      by_cases hu1 : u ∈ S₁
      · exact Or.inl (Or.inr ⟨u, hu1, hxB⟩)
      · exact Or.inr (Or.inr ⟨u, Finset.mem_sdiff.mpr ⟨huN, hu1⟩, hxB⟩)
  have hV12_inter : V₁ ∩ V₂ = {s} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, V₁, V₂, Finset.mem_insert,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨h1 | ⟨u₁, hu₁, hx₁⟩, h2 | ⟨u₂, hu₂, hx₂⟩⟩
      · exact h1
      · exact h1
      · exact h2
      · have hne : u₁ ≠ u₂ := fun h ↦ (Finset.mem_sdiff.mp hu₂).2 (h ▸ hu₁)
        have hdisj := hbranch_disj (hS₁N hu₁) (Finset.mem_sdiff.mp hu₂).1 hne
        exact absurd hx₂ (Finset.disjoint_left.mp hdisj hx₁)
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hK2_sub_V2 : K₂ ⊆ V₂ := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rcases eq_or_ne x s with rfl | hxs
    · exact Finset.mem_insert_self _ _
    · obtain ⟨u, huN, hxB⟩ := hbranch_cov x hxs
      have hu_not1 : u ∉ S₁ := fun hu1 ↦
        hx.2 (Finset.mem_inter.mpr ⟨hx.1, Finset.mem_biUnion.mpr ⟨u, hu1, hxB⟩⟩)
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨u, Finset.mem_sdiff.mpr ⟨huN, hu_not1⟩, hxB⟩)
  refine ⟨s, V₁, V₂, K₁, K₂, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _,
    hV12_union, hV12_inter,
    Finset.inter_subset_right.trans (Finset.subset_insert _ _), hK2_sub_V2,
    Finset.union_sdiff_of_subset hK1_sub_K, Finset.disjoint_sdiff,
    by omega, by omega, by omega, by omega,
    isTree_induce_union_branches hT s S₁ (fun u hu ↦ hN_adj u (hS₁N hu)),
    isTree_induce_union_branches hT s S₂ (fun u hu ↦ hN_adj u (Finset.mem_sdiff.mp hu).1), ?_⟩
  intro x hx y hy
  refine vertexDist_eq_add_of_mem_support W hT (mem_support_of_diff_branch hT ?_)
  rcases Finset.mem_insert.mp hx with rfl | hx1
  · exact Or.inl rfl
  rcases Finset.mem_insert.mp hy with rfl | hy2
  · exact Or.inr (Or.inl rfl)
  right; right
  rcases Finset.mem_biUnion.mp hx1 with ⟨u₁, hu₁, hxu₁⟩
  rcases Finset.mem_biUnion.mp hy2 with ⟨u₂, hu₂, hyu₂⟩
  rw [((mem_branch_iff_snd hT (hN_adj u₁ (hS₁N hu₁)) x).mp hxu₁).2,
    ((mem_branch_iff_snd hT (hN_adj u₂ (Finset.mem_sdiff.mp hu₂).1) y).mp hyu₂).2]
  exact fun h ↦ (Finset.mem_sdiff.mp hu₂).2 (h ▸ hu₁)

/-! ### Section 3: Gluing two weighted trees at root vertices -/

/-- Glue two finite weighted trees `W₁` (on `Fin m₁`) and `W₂` (on `Fin m₂`) by identifying
distinguished roots `r₁` and `r₂`. -/
theorem glueTrees {m₁ m₂ : ℕ}
    (W₁ : WeightedGraph (Fin m₁)) (hT₁ : W₁.graph.IsTree) (r₁ : Fin m₁)
    (W₂ : WeightedGraph (Fin m₂)) (hT₂ : W₂.graph.IsTree) (r₂ : Fin m₂) :
    ∃ (m : ℕ) (W : WeightedGraph (Fin m)) (_ : W.graph.IsTree)
      (ι₁ : Fin m₁ → Fin m) (ι₂ : Fin m₂ → Fin m),
      ι₁ r₁ = ι₂ r₂ ∧
      (∀ x y : Fin m₁, vertexDist W.graph W.weight (ι₁ x) (ι₁ y) =
        vertexDist W₁.graph W₁.weight x y) ∧
      (∀ x y : Fin m₂, vertexDist W.graph W.weight (ι₂ x) (ι₂ y) =
        vertexDist W₂.graph W₂.weight x y) ∧
      (∀ (x : Fin m₁) (y : Fin m₂), vertexDist W.graph W.weight (ι₁ x) (ι₂ y) ≤
        vertexDist W₁.graph W₁.weight x r₁ + vertexDist W₂.graph W₂.weight r₂ y) := by
  classical
  let V := Fin m₁ ⊕ {y : Fin m₂ // y ≠ r₂}
  let ι₁ : Fin m₁ → V := Sum.inl
  let ι₂ : Fin m₂ → V := fun y ↦ if hy : y = r₂ then .inl r₁ else .inr ⟨y, hy⟩
  have hι₁_inj : Function.Injective ι₁ := Sum.inl_injective
  have hι₂_inj : Function.Injective ι₂ := by
    intro a b hab
    dsimp only [ι₂] at hab
    by_cases ha : a = r₂ <;> by_cases hb : b = r₂
    · exact ha.trans hb.symm
    · simp only [ha, hb, ↓reduceDIte] at hab; cases hab
    · simp only [ha, hb, ↓reduceDIte] at hab; cases hab
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact congrArg Subtype.val (Sum.inr.inj hab)
  have hι_root : ι₁ r₁ = ι₂ r₂ := by simp [ι₁, ι₂]
  let adj : V → V → Prop := fun a b ↦
    match a, b with
    | .inl x, .inl x' => W₁.graph.Adj x x'
    | .inr y, .inr y' => W₂.graph.Adj y.1 y'.1
    | .inl x, .inr y => x = r₁ ∧ W₂.graph.Adj r₂ y.1
    | .inr y, .inl x => x = r₁ ∧ W₂.graph.Adj y.1 r₂
  let G : SimpleGraph V :=
    { Adj := adj
      symm := ⟨by
        intro a b h
        cases a <;> cases b <;> dsimp only [adj] at h ⊢
        · exact h.symm
        · exact ⟨h.1, h.2.symm⟩
        · exact ⟨h.1, h.2.symm⟩
        · exact h.symm⟩
      loopless := ⟨by
        intro a h
        cases a <;> dsimp only [adj] at h
        · exact W₁.graph.loopless.irrefl _ h
        · exact W₂.graph.loopless.irrefl _ h⟩ }
  let w : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦
    match a, b with
    | .inl x, .inl x' => W₁.weight s(x, x')
    | .inr y, .inr y' => W₂.weight s(y.1, y'.1)
    | .inl _, .inr y => W₂.weight s(r₂, y.1)
    | .inr y, .inl _ => W₂.weight s(y.1, r₂), by
    intro a b
    cases a <;> cases b <;> simp [Sym2.eq_swap]⟩
  have hw_pos : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b) := by
    intro a b h
    cases a <;> cases b <;> dsimp only [G, adj] at h
    · exact W₁.weight_pos h
    · exact W₂.weight_pos h.2
    · exact W₂.weight_pos h.2
    · exact W₂.weight_pos h
  let φ₁ : W₁.graph →g G :=
    { toFun := ι₁
      map_rel' := fun h ↦ h }
  let φ₂ : W₂.graph →g G :=
    { toFun := ι₂
      map_rel' := by
        intro a b h
        dsimp only [ι₂]
        split_ifs with ha hb hb
        · exact absurd (ha.trans hb.symm) h.ne
        · exact ⟨rfl, ha ▸ h⟩
        · exact ⟨rfl, hb ▸ h⟩
        · exact h }
  have hconn : G.Connected := by
    have : Nonempty V := ⟨.inl r₁⟩
    have hto_root : ∀ v : V, G.Reachable v (.inl r₁) := by
      intro v
      cases v with
      | inl x => exact (W₁.connected x r₁).map φ₁
      | inr y =>
          have h := (W₂.connected y.1 r₂).map φ₂
          simpa [φ₂, ι₂, y.2] using h
    exact SimpleGraph.Connected.mk fun u v ↦ (hto_root u).trans (hto_root v).symm
  -- Prove `G.IsTree` via `isTree_iff_connected_and_card`.
  have hT : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    let fEdge : W₁.graph.edgeSet ⊕ W₂.graph.edgeSet → G.edgeSet := fun s ↦
      match s with
      | .inl ⟨e, he⟩ => ⟨e.map ι₁, by
          induction e using Sym2.ind with | _ a b => exact he⟩
      | .inr ⟨e, he⟩ => ⟨e.map ι₂, by
          induction e using Sym2.ind with | _ a b => exact φ₂.map_rel he⟩
    have hf_bij : Function.Bijective fEdge := by
      constructor
      · intro s₁ s₂ hs
        have hval := congrArg Subtype.val hs
        cases s₁ with
        | inl e₁ =>
          cases s₂ with
          | inl e₂ =>
            rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
            congr 1; exact Subtype.ext (Sym2.map.injective hι₁_inj hval)
          | inr e₂ =>
            rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
            induction e₁ using Sym2.ind with | _ a₁ b₁ =>
            induction e₂ using Sym2.ind with | _ a₂ b₂ =>
            change s(ι₁ a₁, ι₁ b₁) = s(ι₂ a₂, ι₂ b₂) at hval
            have hne₂ : a₂ ≠ b₂ := W₂.graph.ne_of_adj he₂
            have hor : a₂ ≠ r₂ ∨ b₂ ≠ r₂ := by
              by_cases ha : a₂ = r₂
              · right; rwa [← ha, ne_comm]
              · exact Or.inl ha
            have hmem : ∀ z ∈ s(ι₁ a₁, ι₁ b₁), ∃ x, z = Sum.inl x := by
              intro z hz
              rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact ⟨_, rfl⟩
            rcases hor with ha | hb
            · have hm : ι₂ a₂ ∈ s(ι₁ a₁, ι₁ b₁) := hval ▸ Sym2.mem_mk_left _ _
              rcases hmem _ hm with ⟨x, hx⟩
              simp [ι₂, ha] at hx
            · have hm : ι₂ b₂ ∈ s(ι₁ a₁, ι₁ b₁) := hval ▸ Sym2.mem_mk_right _ _
              rcases hmem _ hm with ⟨x, hx⟩
              simp [ι₂, hb] at hx
        | inr e₁ =>
          cases s₂ with
          | inl e₂ =>
            rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
            induction e₁ using Sym2.ind with | _ a₁ b₁ =>
            induction e₂ using Sym2.ind with | _ a₂ b₂ =>
            change s(ι₂ a₁, ι₂ b₁) = s(ι₁ a₂, ι₁ b₂) at hval
            have hne₁ : a₁ ≠ b₁ := W₂.graph.ne_of_adj he₁
            have hor : a₁ ≠ r₂ ∨ b₁ ≠ r₂ := by
              by_cases ha : a₁ = r₂
              · right; rwa [← ha, ne_comm]
              · exact Or.inl ha
            have hmem : ∀ z ∈ s(ι₁ a₂, ι₁ b₂), ∃ x, z = Sum.inl x := by
              intro z hz
              rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact ⟨_, rfl⟩
            rcases hor with ha | hb
            · have hm : ι₂ a₁ ∈ s(ι₁ a₂, ι₁ b₂) := hval.symm ▸ Sym2.mem_mk_left _ _
              rcases hmem _ hm with ⟨x, hx⟩
              simp [ι₂, ha] at hx
            · have hm : ι₂ b₁ ∈ s(ι₁ a₂, ι₁ b₂) := hval.symm ▸ Sym2.mem_mk_right _ _
              rcases hmem _ hm with ⟨x, hx⟩
              simp [ι₂, hb] at hx
          | inr e₂ =>
            rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
            congr 1; exact Subtype.ext (Sym2.map.injective hι₂_inj hval)
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
        cases u with
        | inl x =>
          cases v with
          | inl x' => exact ⟨.inl ⟨s(x, x'), he⟩, rfl⟩
          | inr y =>
            dsimp only [G, adj] at he
            refine ⟨.inr ⟨s(r₂, y.1), he.2⟩, Subtype.ext ?_⟩
            simp [fEdge, ι₂, y.2, he.1]
        | inr y =>
          cases v with
          | inl x =>
            dsimp only [G, adj] at he
            refine ⟨.inr ⟨s(y.1, r₂), he.2⟩, Subtype.ext ?_⟩
            simp [fEdge, ι₂, y.2, he.1]
          | inr y' =>
            dsimp only [G, adj] at he
            refine ⟨.inr ⟨s(y.1, y'.1), he⟩, Subtype.ext ?_⟩
            simp [fEdge, ι₂, y.2, y'.2]
    have hcard_e : Nat.card G.edgeSet =
        Nat.card W₁.graph.edgeSet + Nat.card W₂.graph.edgeSet := by
      rw [← Nat.card_congr (Equiv.ofBijective fEdge hf_bij), Nat.card_sum]
    have hc1 := (SimpleGraph.isTree_iff_connected_and_card.mp hT₁).2
    have hc2 := (SimpleGraph.isTree_iff_connected_and_card.mp hT₂).2
    have hV_card : Nat.card V = m₁ + (m₂ - 1) := by
      have hsub : Nat.card {y : Fin m₂ // y ≠ r₂} = m₂ - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_subtype_eq]
      rw [Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_fin, hsub]
    have hm1 : 1 ≤ m₁ := Fin.pos r₁
    have hm2 : 1 ≤ m₂ := Fin.pos r₂
    rw [Nat.card_fin] at hc1 hc2
    omega
  let W_v : WeightedGraph V := ⟨G, w, hw_pos, hconn⟩
  have hd1 : ∀ x y, vertexDist W_v.graph W_v.weight (ι₁ x) (ι₁ y) =
      vertexDist W₁.graph W₁.weight x y :=
    fun x y ↦ vertexDist_map_of_injective_hom_isTree W₁ hT₁ W_v hT φ₁ hι₁_inj
      (fun _ _ _ ↦ rfl) x y
  have hd2 : ∀ x y, vertexDist W_v.graph W_v.weight (ι₂ x) (ι₂ y) =
      vertexDist W₂.graph W₂.weight x y :=
    fun x y ↦ vertexDist_map_of_injective_hom_isTree W₂ hT₂ W_v hT φ₂ hι₂_inj (by
      intro a b hab
      change w s(ι₂ a, ι₂ b) = W₂.weight s(a, b)
      dsimp only [ι₂, w]
      split_ifs with ha hb hb
      · exact absurd (ha.trans hb.symm) hab.ne
      · subst ha; rfl
      · subst hb; rfl
      · rfl) x y
  let eFin : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨Fintype.card V, weightedGraphEquiv W_v eFin, weightedGraphEquiv_isTree W_v hT eFin,
    eFin ∘ ι₁, eFin ∘ ι₂, by simp [hι_root], ?_, ?_, ?_⟩
  · intro x y
    simp only [Function.comp_apply, weightedGraphEquiv_vertexDist W_v hT eFin]
    exact hd1 x y
  · intro x y
    simp only [Function.comp_apply, weightedGraphEquiv_vertexDist W_v hT eFin]
    exact hd2 x y
  · intro x y
    simp only [Function.comp_apply, weightedGraphEquiv_vertexDist W_v hT eFin]
    have htri := vertexDist_triangle (fun _ _ h ↦ W_v.weight_nonneg h)
      (hconn (ι₁ x) (ι₁ r₁)) (hconn (ι₁ r₁) (ι₂ y))
    rw [hd1 x r₁, hι_root, hd2 r₂ y] at htri
    exact htri

end

end Papers.arxiv_1907_06857

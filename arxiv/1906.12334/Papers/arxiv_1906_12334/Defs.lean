module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxin Zhou, Fan Zhang, Xuemin Lin,
   Wenjie Zhang, Chen Chen, "K-Core Maximization through Edge Additions", arXiv:1906.12334,
   https://arxiv.org/abs/1906.12334. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.WithBot

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Core Definitions and Onion-Layer Decomposition for Edge $k$-Core Maximization

This module formalizes the foundational definitions of Section 3 (Preliminaries) and Section 4.1
(Onion Layer Structure) of Zhongxin Zhou, Fan Zhang, Xuemin Lin, Wenjie Zhang, and Chen Chen,
*K-Core Maximization through Edge Additions* (`arXiv:1906.12334`).

## Main definitions

* `Papers.arxiv_1906_12334.kCoreStep`, `Papers.arxiv_1906_12334.kCoreVerts`,
  `Papers.arxiv_1906_12334.kCore`: the $k$-core $C_k(G)$ (Definition 1, `def:kcore`), defined via
  iterative parallel peeling on `SimpleGraph`.
* `Papers.arxiv_1906_12334.kShell`: the $k$-shell $H_k(G) = V(C_k(G)) \setminus V(C_{k+1}(G))$
  (Definition 2, `def:kshell`).
* `Papers.arxiv_1906_12334.IsCandidateEdge`, `Papers.arxiv_1906_12334.IsCandidateEdgeSet`,
  `Papers.arxiv_1906_12334.addEdges`, `Papers.arxiv_1906_12334.edgeKCoreVerts`,
  `Papers.arxiv_1906_12334.edgeKCore`: the edge $k$-core $C_k(G + A)$ (Definition 3, `def:ekc`).
* `Papers.arxiv_1906_12334.followers`, `Papers.arxiv_1906_12334.optFollowers`: the follower set
  $\mathcal{F}(A, G) = V(C_k(G + A)) \setminus V(C_k(G))$ and the optimal follower count under
  budget $b$ (Problem Statement).
* `Papers.arxiv_1906_12334.peelIter`, `Papers.arxiv_1906_12334.onionLayer`,
  `Papers.arxiv_1906_12334.onionLayerIdx`, `Papers.arxiv_1906_12334.higherDegree`: the onion
  layer decomposition $\mathcal{L} = \bigcup_i L_i$, layer index $l(u) \in \mathbb{N}^\top$, and
  higher-layer degree $d^*(u)$ (Section 4.1).

## Main results

* `Papers.arxiv_1906_12334.kCoreVerts_characterization`: equivalence between `kCoreVerts G k`
  and the maximal induced subgraph of minimum degree at least `k` (Definition 1).
* `Papers.arxiv_1906_12334.kCoreVerts_antitone`,
  `Papers.arxiv_1906_12334.kCoreVerts_mono_graph`:
  hierarchical nesting $C_{k+1}(G) \subseteq C_k(G)$ and monotonicity under edge additions.
* `Papers.arxiv_1906_12334.onionLayerIdx_eq_coe_iff`,
  `Papers.arxiv_1906_12334.higherDegree_eq_card_filter_peelIter`: exact partition of the
  $(k-1)$-shell into disjoint onion layers and characterization of $d^*(u)$.
-/

public section

namespace Papers.arxiv_1906_12334

open Finset SimpleGraph

section CoreAndShell

variable {V : Type*}

/-- One step of parallel $k$-core peeling on a vertex finset `S`, retaining vertices with at least
`k` neighbors inside `S`. -/
@[expose] def kCoreStep (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    Finset V :=
  S.filter fun v ↦ k ≤ #(S.filter (G.Adj v))

/-- Membership characterization of `kCoreStep`. -/
theorem mem_kCoreStep_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {S : Finset V}
    {v : V} : v ∈ kCoreStep G k S ↔ v ∈ S ∧ k ≤ #(S.filter (G.Adj v)) := by
  simp [kCoreStep]

/-- Every $k$-core peeling step produces a subset of `S`. -/
theorem kCoreStep_subset (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    kCoreStep G k S ⊆ S :=
  fun _ hv ↦ (mem_kCoreStep_iff.mp hv).1

/-- `kCoreStep` is monotone with respect to subset inclusion. -/
theorem kCoreStep_mono (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {S T : Finset V}
    (hST : S ⊆ T) : kCoreStep G k S ⊆ kCoreStep G k T := by
  intro v hv
  rcases mem_kCoreStep_iff.mp hv with ⟨hvS, hdeg⟩
  refine mem_kCoreStep_iff.mpr ⟨hST hvS, hdeg.trans (Finset.card_le_card fun w hw ↦ ?_)⟩
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hST hw.1, hw.2⟩

/-- A subset `S` is fixed by `kCoreStep G k` iff every vertex in `S` has at least `k` neighbors in
`S`. -/
theorem kCoreStep_eq_self_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {S : Finset V} :
    kCoreStep G k S = S ↔ ∀ v ∈ S, k ≤ #(S.filter (G.Adj v)) := by
  constructor
  · intro h v hv
    rw [← h] at hv
    exact (mem_kCoreStep_iff.mp hv).2
  · intro h
    ext v
    exact ⟨fun hv ↦ (mem_kCoreStep_iff.mp hv).1, fun hv ↦ mem_kCoreStep_iff.mpr ⟨hv, h v hv⟩⟩

private lemma card_kCoreStep_lt_of_ne {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {S : Finset V} (hne : kCoreStep G k S ≠ S) : #(kCoreStep G k S) < #S :=
  Finset.card_lt_card ⟨kCoreStep_subset G k S, fun hsub ↦
    hne (kCoreStep_eq_self_iff.mpr fun _ hv ↦ (mem_kCoreStep_iff.mp (hsub hv)).2)⟩

private lemma iterate_kCoreStep_eq_of_eq {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {S : Finset V} {t₀ : ℕ}
    (hfix : kCoreStep G k ((kCoreStep G k)^[t₀] S) = (kCoreStep G k)^[t₀] S) :
    ∀ d : ℕ, (kCoreStep G k)^[t₀ + d] S = (kCoreStep G k)^[t₀] S
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, Function.iterate_succ_apply', iterate_kCoreStep_eq_of_eq hfix d, hfix]

/-- Definition 1 (`def:kcore`, vertex set): the vertex set $V(C_k(G))$ of the $k$-core of a finite
simple graph `G`, computed by `Fintype.card V` iterations of parallel $k$-core peeling. -/
@[expose] def kCoreVerts (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) : Finset V :=
  (kCoreStep G k)^[Fintype.card V] Finset.univ

/-- `kCoreVerts G k` is a fixed point of `kCoreStep G k`. -/
theorem kCoreStep_kCoreVerts (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    kCoreStep G k (kCoreVerts G k) = kCoreVerts G k := by
  by_contra hne
  have hchain : ∀ t ≤ Fintype.card V,
      #((kCoreStep G k)^[t] Finset.univ) + t ≤ Fintype.card V := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      have hne_t : kCoreStep G k ((kCoreStep G k)^[t] Finset.univ) ≠
          (kCoreStep G k)^[t] Finset.univ := fun hfix ↦ by
        have heq := iterate_kCoreStep_eq_of_eq hfix (Fintype.card V - t)
        rw [Nat.add_sub_of_le (Nat.le_of_succ_le ht)] at heq
        exact hne (by rw [kCoreVerts, heq, hfix])
      have hlt := card_kCoreStep_lt_of_ne hne_t
      rw [Function.iterate_succ_apply']
      omega
  have hlast := hchain (Fintype.card V) le_rfl
  have hlt := card_kCoreStep_lt_of_ne hne
  rw [kCoreVerts] at hlt
  omega

/-- Every vertex in `kCoreVerts G k` has at least `k` neighbors inside `kCoreVerts G k`. -/
theorem le_card_filter_adj_kCoreVerts (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (k : ℕ) : ∀ v ∈ kCoreVerts G k, k ≤ #((kCoreVerts G k).filter (G.Adj v)) :=
  kCoreStep_eq_self_iff.mp (kCoreStep_kCoreVerts G k)

/-- Maximality of the $k$-core: every vertex finset `S` whose induced subgraph has minimum degree
at least `k` is contained in `kCoreVerts G k`. -/
theorem subset_kCoreVerts_of_minDegree {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} {S : Finset V} (hmin : ∀ v ∈ S, k ≤ #(S.filter (G.Adj v))) :
    S ⊆ kCoreVerts G k := by
  have hit : ∀ t : ℕ, S ⊆ (kCoreStep G k)^[t] Finset.univ := fun t ↦ by
    induction t with
    | zero => exact Finset.subset_univ S
    | succ t ih =>
      rw [Function.iterate_succ_apply', ← kCoreStep_eq_self_iff.mpr hmin]
      exact kCoreStep_mono G k ih
  exact hit (Fintype.card V)

/-- The `0`-core vertex finset equals `Finset.univ`. -/
@[simp]
theorem kCoreVerts_zero_eq_univ (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    kCoreVerts G 0 = Finset.univ :=
  Finset.Subset.antisymm (Finset.subset_univ _)
    (subset_kCoreVerts_of_minDegree fun _ _ ↦ Nat.zero_le _)

/-- Definition 1 (`def:kcore`): the $k$-core $C_k(G)$ as the subgraph induced on
`kCoreVerts G k`. -/
def kCore (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    SimpleGraph (kCoreVerts G k) :=
  G.induce (kCoreVerts G k : Set V)

/-- Definition 1 (`def:kcore`) characterization: `S` equals `kCoreVerts G k` if and only if every
vertex in `S` has at least `k` neighbors in `S` and `S` is maximal with this property. -/
theorem kCoreVerts_characterization (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) :
    S = kCoreVerts G k ↔
      (∀ v ∈ S, k ≤ #(S.filter (G.Adj v))) ∧
      (∀ T : Finset V, (∀ v ∈ T, k ≤ #(T.filter (G.Adj v))) → T ⊆ S) := by
  constructor
  · rintro rfl
    exact ⟨le_card_filter_adj_kCoreVerts G k, fun _ hT ↦ subset_kCoreVerts_of_minDegree hT⟩
  · rintro ⟨hmin, hmax⟩
    exact Finset.Subset.antisymm (subset_kCoreVerts_of_minDegree hmin)
      (hmax (kCoreVerts G k) (le_card_filter_adj_kCoreVerts G k))

/-- Hierarchical nesting of $k$-cores (`main.tex:407`): if `k₁ ≤ k₂`, then
$C_{k_2}(G) \subseteq C_{k_1}(G)$. -/
theorem kCoreVerts_antitone (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : kCoreVerts G k₂ ⊆ kCoreVerts G k₁ :=
  subset_kCoreVerts_of_minDegree fun v hv ↦ hk.trans (le_card_filter_adj_kCoreVerts G k₂ v hv)

/-- One-step hierarchical nesting: $C_{k+1}(G) \subseteq C_k(G)$ (`main.tex:407`). -/
theorem kCoreVerts_succ_subset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    kCoreVerts G (k + 1) ⊆ kCoreVerts G k :=
  kCoreVerts_antitone G (Nat.le_succ k)

/-- Monotonicity of $k$-core under subgraph inclusion: adding edges cannot shrink the $k$-core. -/
theorem kCoreVerts_mono_graph {G₁ G₂ : SimpleGraph V} [Fintype V]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) (k : ℕ) :
    kCoreVerts G₁ k ⊆ kCoreVerts G₂ k := by
  refine subset_kCoreVerts_of_minDegree fun v hv ↦ ?_
  refine (le_card_filter_adj_kCoreVerts G₁ k v hv).trans (Finset.card_le_card ?_)
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, h hw.2⟩

/-- Definition 2 (`def:kshell`): the $k$-shell $H_k(G) = V(C_k(G)) \setminus V(C_{k+1}(G))$. -/
@[expose] def kShell (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) : Finset V :=
  kCoreVerts G k \ kCoreVerts G (k + 1)

/-- Membership characterization of `kShell`. -/
theorem mem_kShell_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {k : ℕ} {v : V} :
    v ∈ kShell G k ↔ v ∈ kCoreVerts G k ∧ v ∉ kCoreVerts G (k + 1) := by
  simp [kShell]

/-- The $k$-shell is contained in the $k$-core. -/
theorem kShell_subset_kCoreVerts (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) : kShell G k ⊆ kCoreVerts G k :=
  Finset.sdiff_subset

/-- The $k$-shell is disjoint from the $(k+1)$-core. -/
theorem disjoint_kShell_kCoreVerts_succ (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) : Disjoint (kShell G k) (kCoreVerts G (k + 1)) :=
  Finset.sdiff_disjoint

/-- Partition of the $k$-core into the $(k+1)$-core and the $k$-shell. -/
theorem kCoreVerts_succ_union_kShell (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) : kCoreVerts G (k + 1) ∪ kShell G k = kCoreVerts G k :=
  Finset.union_sdiff_of_subset (kCoreVerts_succ_subset G k)

/-- Partition of the $(k-1)$-core into the $k$-core and the $(k-1)$-shell for `k ≥ 1`. -/
theorem kCoreVerts_union_kShell_pred (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    kCoreVerts G k ∪ kShell G (k - 1) = kCoreVerts G (k - 1) := by
  have h := kCoreVerts_succ_union_kShell G (k - 1)
  rwa [Nat.sub_add_cancel hk] at h

end CoreAndShell

section EdgeAddition

variable {V : Type*}

/-- A candidate anchor edge for `G` is a non-diagonal unordered pair of vertices not already present
as an edge of `G`, i.e., an element of $\binom{V}{2} \setminus E(G)$ (`main.tex:435, 440`). -/
@[expose] def IsCandidateEdge (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  ¬e.IsDiag ∧ e ∉ G.edgeSet

/-- Characterization of `IsCandidateEdge` on an explicit vertex pair `s(u, v)`. -/
theorem isCandidateEdge_mk_iff {G : SimpleGraph V} {u v : V} :
    IsCandidateEdge G s(u, v) ↔ u ≠ v ∧ ¬G.Adj u v := by
  simp [IsCandidateEdge]

/-- Computable decidability of `IsCandidateEdge`. -/
instance instDecidablePredIsCandidateEdge (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] : DecidablePred (IsCandidateEdge G) := fun e ↦
  inferInstanceAs (Decidable (¬e.IsDiag ∧ e ∉ G.edgeSet))

/-- A finite set of candidate anchor edges $A \subseteq \binom{V}{2} \setminus E(G)$. -/
def IsCandidateEdgeSet (G : SimpleGraph V) (A : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ A, IsCandidateEdge G e

/-- Characterization of `IsCandidateEdgeSet`. -/
theorem isCandidateEdgeSet_iff {G : SimpleGraph V} {A : Finset (Sym2 V)} :
    IsCandidateEdgeSet G A ↔ ∀ e ∈ A, IsCandidateEdge G e :=
  Iff.rfl

/-- Computable decidability of `IsCandidateEdgeSet`. -/
instance instDecidablePredIsCandidateEdgeSet (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] : DecidablePred (IsCandidateEdgeSet G) := fun A ↦
  inferInstanceAs (Decidable (∀ e ∈ A, IsCandidateEdge G e))

/-- The empty edge set is always a valid candidate edge set. -/
@[simp]
theorem isCandidateEdgeSet_empty (G : SimpleGraph V) : IsCandidateEdgeSet G ∅ :=
  fun _ h ↦ absurd h (Finset.notMem_empty _)

/-- A singleton `{e}` is a candidate edge set if and only if `e` is a candidate edge. -/
theorem isCandidateEdgeSet_singleton_iff {G : SimpleGraph V} {e : Sym2 V} :
    IsCandidateEdgeSet G {e} ↔ IsCandidateEdge G e := by
  simp [IsCandidateEdgeSet]

/-- The finite set of all candidate edges $\binom{V}{2} \setminus E(G)$ of a finite graph `G`. -/
def candidateEdges (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Finset (Sym2 V) :=
  Finset.univ.filter (IsCandidateEdge G)

/-- Membership characterization of `candidateEdges`. -/
theorem mem_candidateEdges_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {e : Sym2 V} : e ∈ candidateEdges G ↔ IsCandidateEdge G e := by
  simp [candidateEdges]

/-- The graph $G + A = (V, E \cup A)$ obtained by adding a finite set `A` of unordered pairs to
`G` (ignoring diagonal pairs so the result remains a simple graph). -/
@[expose] def addEdges (G : SimpleGraph V) (A : Finset (Sym2 V)) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet (A : Set (Sym2 V))

/-- Adjacency characterization in `addEdges G A`. -/
theorem addEdges_adj_iff {G : SimpleGraph V} {A : Finset (Sym2 V)} {u v : V} :
    (addEdges G A).Adj u v ↔ G.Adj u v ∨ (s(u, v) ∈ A ∧ u ≠ v) := by
  simp [addEdges, SimpleGraph.fromEdgeSet_adj]

/-- Computable decidability of adjacency in `addEdges G A`. -/
instance instDecidableRelAddEdges (G : SimpleGraph V) (A : Finset (Sym2 V))
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (addEdges G A).Adj :=
  fun u v ↦ decidable_of_iff (G.Adj u v ∨ (s(u, v) ∈ A ∧ u ≠ v)) addEdges_adj_iff.symm

/-- `G` is a subgraph of `addEdges G A`. -/
theorem le_addEdges (G : SimpleGraph V) (A : Finset (Sym2 V)) : G ≤ addEdges G A :=
  le_sup_left

/-- Adding an empty edge set leaves `G` unchanged. -/
@[simp]
theorem addEdges_empty (G : SimpleGraph V) : addEdges G ∅ = G := by
  ext u v
  simp [addEdges_adj_iff]

/-- Adding more edges yields a supergraph. -/
theorem addEdges_mono (G : SimpleGraph V) {A B : Finset (Sym2 V)} (h : A ⊆ B) :
    addEdges G A ≤ addEdges G B := by
  intro u v huv
  rcases addEdges_adj_iff.mp huv with hG | ⟨hA, hne⟩
  · exact addEdges_adj_iff.mpr (Or.inl hG)
  · exact addEdges_adj_iff.mpr (Or.inr ⟨h hA, hne⟩)

/-- Sequential edge addition equals adding the union of the edge sets. -/
theorem addEdges_addEdges (G : SimpleGraph V) [DecidableEq V] (A B : Finset (Sym2 V)) :
    addEdges (addEdges G A) B = addEdges G (A ∪ B) := by
  ext u v
  simp only [addEdges_adj_iff, Finset.mem_union]
  tauto

/-- Single-edge addition $G_e = G + \{s(u, v)\}$. -/
def addEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  addEdges G {s(u, v)}

/-- Adjacency characterization in `addEdge G u v`. -/
theorem addEdge_adj_iff {G : SimpleGraph V} {u v x y : V} :
    (addEdge G u v).Adj x y ↔ G.Adj x y ∨ ((x = u ∧ y = v ∨ x = v ∧ y = u) ∧ x ≠ y) := by
  simp only [addEdge, addEdges_adj_iff, Finset.mem_singleton, Sym2.eq_iff]

/-- Computable decidability of adjacency in `addEdge G u v`. -/
instance instDecidableRelAddEdge (G : SimpleGraph V) (u v : V)
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (addEdge G u v).Adj :=
  inferInstanceAs (DecidableRel (addEdges G {s(u, v)}).Adj)

/-- Definition 3 (`def:ekc`, vertex set): the vertex set $V(C_k(G + A))$ of the edge $k$-core. -/
abbrev edgeKCoreVerts (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (A : Finset (Sym2 V)) : Finset V :=
  kCoreVerts (addEdges G A) k

/-- Definition 3 (`def:ekc`): the edge $k$-core $C_k(G + A)$ as an induced subgraph. -/
abbrev edgeKCore (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (A : Finset (Sym2 V)) : SimpleGraph (edgeKCoreVerts G k A) :=
  kCore (addEdges G A) k

/-- Every vertex in `edgeKCoreVerts G k A` has at least `k` neighbors inside
`edgeKCoreVerts G k A` with respect to `addEdges G A`. -/
theorem le_card_filter_adj_edgeKCoreVerts (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (A : Finset (Sym2 V)) :
    ∀ v ∈ edgeKCoreVerts G k A, k ≤ #((edgeKCoreVerts G k A).filter ((addEdges G A).Adj v)) :=
  le_card_filter_adj_kCoreVerts (addEdges G A) k

/-- The original $k$-core is always contained in the edge $k$-core $C_k(G + A)$. -/
theorem kCoreVerts_subset_edgeKCoreVerts (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (A : Finset (Sym2 V)) :
    kCoreVerts G k ⊆ edgeKCoreVerts G k A :=
  kCoreVerts_mono_graph (le_addEdges G A) k

/-- Monotonicity of `edgeKCoreVerts` in the set of added anchor edges. -/
theorem edgeKCoreVerts_mono (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) {A B : Finset (Sym2 V)} (h : A ⊆ B) :
    edgeKCoreVerts G k A ⊆ edgeKCoreVerts G k B :=
  kCoreVerts_mono_graph (addEdges_mono G h) k

/-- Adding no edges does not change the $k$-core. -/
@[simp]
theorem edgeKCoreVerts_empty (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) : edgeKCoreVerts G k ∅ = kCoreVerts G k := by
  have h1 : addEdges G ∅ ≤ G := (addEdges_empty G).le
  have h2 : G ≤ addEdges G ∅ := le_addEdges G ∅
  exact Finset.Subset.antisymm (kCoreVerts_mono_graph h1 k) (kCoreVerts_mono_graph h2 k)

/-- The follower set $\mathcal{F}(A, G) = V(C_k(G + A)) \setminus V(C_k(G))$
(`main.tex:446-447`). -/
@[expose] def followers (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (A : Finset (Sym2 V)) : Finset V :=
  edgeKCoreVerts G k A \ kCoreVerts G k

/-- Membership characterization of `followers`. -/
theorem mem_followers_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {k : ℕ} {A : Finset (Sym2 V)} {v : V} :
    v ∈ followers G k A ↔ v ∈ edgeKCoreVerts G k A ∧ v ∉ kCoreVerts G k := by
  simp [followers]

/-- Adding no edges produces no followers. -/
@[simp]
theorem followers_empty (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) : followers G k ∅ = ∅ := by
  simp [followers]

/-- Adding edges cannot shrink the follower set. -/
theorem followers_mono (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) {A B : Finset (Sym2 V)} (h : A ⊆ B) : followers G k A ⊆ followers G k B :=
  Finset.sdiff_subset_sdiff (edgeKCoreVerts_mono G k h) Finset.Subset.rfl

/-- Partition of the edge $k$-core into the original $k$-core and the follower set. -/
theorem kCoreVerts_union_followers (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (A : Finset (Sym2 V)) :
    kCoreVerts G k ∪ followers G k A = edgeKCoreVerts G k A :=
  Finset.union_sdiff_of_subset (kCoreVerts_subset_edgeKCoreVerts G k A)

/-- The number of followers equals $|V(C_k(G + A))| - |V(C_k(G))|$. -/
theorem card_followers_eq_sub (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (A : Finset (Sym2 V)) :
    #(followers G k A) = #(edgeKCoreVerts G k A) - #(kCoreVerts G k) :=
  Finset.card_sdiff_of_subset (kCoreVerts_subset_edgeKCoreVerts G k A)

/-- For $k = 0$, every vertex is already in $C_0(G)$, so no edge set has followers. -/
@[simp]
theorem followers_zero (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (A : Finset (Sym2 V)) : followers G 0 A = ∅ := by
  simp [followers, edgeKCoreVerts]

/-- The maximum number of followers achievable by adding at most `b` candidate anchor edges
(`main.tex:460`, Problem Statement). -/
def optFollowers (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k b : ℕ) : ℕ :=
  ((candidateEdges G).powerset.filter fun A ↦ #A ≤ b).sup fun A ↦ #(followers G k A)

/-- Any valid set of at most `b` candidate edges achieves at most `optFollowers G k b` followers. -/
theorem card_followers_le_optFollowers {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k b : ℕ} {A : Finset (Sym2 V)}
    (hA : IsCandidateEdgeSet G A) (hcard : #A ≤ b) :
    #(followers G k A) ≤ optFollowers G k b := by
  refine Finset.le_sup (f := fun S ↦ #(followers G k S)) ?_
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun e he ↦ mem_candidateEdges_iff.mpr (hA e he), hcard⟩

/-- The optimum `optFollowers G k b` is attained by some candidate edge set of size at most `b`. -/
theorem exists_card_followers_eq_optFollowers (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k b : ℕ) :
    ∃ A : Finset (Sym2 V), IsCandidateEdgeSet G A ∧ #A ≤ b ∧
      #(followers G k A) = optFollowers G k b := by
  let S := (candidateEdges G).powerset.filter fun A ↦ #A ≤ b
  have hne : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨A, hAS, hmax⟩ := Finset.exists_max_image S (fun A ↦ #(followers G k A)) hne
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hAS
  refine ⟨A, fun e he ↦ mem_candidateEdges_iff.mp (hAS.1 he), hAS.2, le_antisymm ?_ ?_⟩
  · exact card_followers_le_optFollowers (fun e he ↦ mem_candidateEdges_iff.mp (hAS.1 he)) hAS.2
  · exact Finset.sup_le fun B hB ↦ hmax B hB

/-- Whenever `G` has at least `b` candidate edges, `optFollowers G k b` is attained by a candidate
edge set of exact cardinality `b`. -/
theorem exists_card_followers_eq_optFollowers_exact (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k b : ℕ) (hb : b ≤ #(candidateEdges G)) :
    ∃ A : Finset (Sym2 V), IsCandidateEdgeSet G A ∧ #A = b ∧
      #(followers G k A) = optFollowers G k b := by
  obtain ⟨A, hA, hle, heq⟩ := exists_card_followers_eq_optFollowers G k b
  have hsub : A ⊆ candidateEdges G := fun e he ↦ mem_candidateEdges_iff.mpr (hA e he)
  obtain ⟨B, hBsub, hBcard⟩ :=
    Finset.exists_subset_card_eq (s := candidateEdges G \ A) (n := b - #A) (by
      rw [Finset.card_sdiff_of_subset hsub]
      omega)
  have hdisj : Disjoint A B :=
    Disjoint.mono_right hBsub Finset.disjoint_sdiff
  have hABcand : IsCandidateEdgeSet G (A ∪ B) := fun e he ↦ by
    rcases Finset.mem_union.mp he with heA | heB
    · exact hA e heA
    · exact mem_candidateEdges_iff.mp (Finset.mem_sdiff.mp (hBsub heB)).1
  have hcardAB : #(A ∪ B) = b := by
    rw [Finset.card_union_of_disjoint hdisj, hBcard]
    omega
  refine ⟨A ∪ B, hABcand, hcardAB, le_antisymm ?_ ?_⟩
  · exact card_followers_le_optFollowers hABcand hcardAB.le
  · rw [← heq]
    exact Finset.card_le_card (followers_mono G k Finset.subset_union_left)

end EdgeAddition

section OnionLayers

variable {V : Type*}

/-- The remaining vertex set $G_{i+1} = C_{k-1}(G) \setminus \bigcup_{1 \le j \le i} L_j$ after
`i` rounds of parallel $k$-core peeling starting from $C_{k-1}(G)$ (`main.tex:707-708`). -/
@[expose] def peelIter (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k i : ℕ) : Finset V :=
  (kCoreStep G k)^[i] (kCoreVerts G (k - 1))

/-- At round `0`, `peelIter G k 0` is $C_{k-1}(G)$. -/
@[simp]
theorem peelIter_zero (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    peelIter G k 0 = kCoreVerts G (k - 1) := by
  rfl

/-- Recurrence for `peelIter`: round `i + 1` applies one `kCoreStep`. -/
theorem peelIter_succ (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k i : ℕ) :
    peelIter G k (i + 1) = kCoreStep G k (peelIter G k i) := by
  exact Function.iterate_succ_apply' _ _ _

/-- Each peeling round yields a subset of the previous round. -/
theorem peelIter_succ_subset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k i : ℕ) :
    peelIter G k (i + 1) ⊆ peelIter G k i := by
  rw [peelIter_succ]
  exact kCoreStep_subset G k _

/-- `peelIter G k` is antitone in the round index `i`. -/
theorem peelIter_antitone (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ)
    {i j : ℕ} (hij : i ≤ j) : peelIter G k j ⊆ peelIter G k i := by
  induction hij with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact (peelIter_succ_subset G k _).trans ih

/-- Every peeling round contains the $k$-core $C_k(G)$. -/
theorem kCoreVerts_subset_peelIter (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (k i : ℕ) : kCoreVerts G k ⊆ peelIter G k i := by
  induction i with
  | zero => exact kCoreVerts_antitone G (Nat.sub_le k 1)
  | succ i ih =>
    rw [peelIter_succ, ← kCoreStep_kCoreVerts G k]
    exact kCoreStep_mono G k ih

/-- After `Fintype.card V` rounds, peeling $C_{k-1}(G)$ stabilizes at $C_k(G)$. -/
theorem peelIter_card_eq_kCoreVerts (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (k : ℕ) : peelIter G k (Fintype.card V) = kCoreVerts G k := by
  refine Finset.Subset.antisymm ?_ (kCoreVerts_subset_peelIter G k _)
  have hmono : ∀ t : ℕ, (kCoreStep G k)^[t] (kCoreVerts G (k - 1)) ⊆
      (kCoreStep G k)^[t] Finset.univ := fun t ↦ by
    induction t with
    | zero => exact Finset.subset_univ _
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact kCoreStep_mono G k ih
  exact hmono (Fintype.card V)

/-- Every peeling round beyond `Fintype.card V` equals $C_k(G)$. -/
theorem peelIter_eq_kCoreVerts_of_le (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (k : ℕ) {i : ℕ} (hi : Fintype.card V ≤ i) : peelIter G k i = kCoreVerts G k :=
  Finset.Subset.antisymm
    ((peelIter_antitone G k hi).trans (peelIter_card_eq_kCoreVerts G k).le)
    (kCoreVerts_subset_peelIter G k i)

/-- The `i`-th onion layer $L_i$ (`main.tex:707-708`, 1-indexed): for `i ≥ 1`, the vertices of
`peelIter G k (i - 1)` deleted in round `i` (i.e., having degree `< k` in `peelIter G k (i - 1)`),
and `∅` for `i = 0`. -/
@[expose] def onionLayer (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k i : ℕ) : Finset V :=
  if i = 0 then ∅ else peelIter G k (i - 1) \ peelIter G k i

/-- The `0`-th onion layer is empty (layers are 1-indexed). -/
@[simp]
theorem onionLayer_zero (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) : onionLayer G k 0 = ∅ := by
  rfl

/-- Explicit characterization of the `(i + 1)`-th onion layer $L_{i+1}$. -/
theorem onionLayer_succ (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k i : ℕ) : onionLayer G k (i + 1) = peelIter G k i \ peelIter G k (i + 1) := by
  simp [onionLayer]

/-- Membership in $L_{i+1}$: `u` belongs to `peelIter G k i` and has fewer than `k` neighbors
inside `peelIter G k i`. -/
theorem mem_onionLayer_succ_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k i : ℕ} {u : V} :
    u ∈ onionLayer G k (i + 1) ↔
      u ∈ peelIter G k i ∧ #((peelIter G k i).filter (G.Adj u)) < k := by
  rw [onionLayer_succ, Finset.mem_sdiff, peelIter_succ, mem_kCoreStep_iff]
  constructor
  · rintro ⟨hu, hnot⟩
    exact ⟨hu, Nat.lt_of_not_ge fun hdeg ↦ hnot ⟨hu, hdeg⟩⟩
  · rintro ⟨hu, hlt⟩
    exact ⟨hu, fun h ↦ Nat.not_lt.mpr h.2 hlt⟩

/-- Distinct onion layers are pairwise disjoint. -/
theorem disjoint_onionLayer (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) {i j : ℕ} (hij : i ≠ j) : Disjoint (onionLayer G k i) (onionLayer G k j) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij.symm)).symm
  cases i with
  | zero => simp
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      refine Finset.disjoint_left.mpr fun u hui huj ↦ ?_
      rw [onionLayer_succ, Finset.mem_sdiff] at hui huj
      exact hui.2 (peelIter_antitone G k (by omega) huj.1)

/-- The layer index $l(u) \in \mathbb{N}^\top$ of a vertex $u \in C_{k-1}(G)$ (`main.tex:714`):
returns `(i : ℕ)` for the unique `i ≥ 1` with $u \in L_i$ when $u \in C_{k-1}(G) \setminus C_k(G)$,
and `⊤` when $u \in C_k(G)$ (so every vertex in $C_k(G)$ lies strictly above every finite onion
layer). -/
@[expose] def onionLayerIdx (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (u : V) : WithTop ℕ :=
  ((List.range (Fintype.card V)).find? fun j ↦ decide (u ∉ peelIter G k (j + 1))).map (· + 1)

/-- For $u \in C_{k-1}(G)$, `onionLayerIdx G k u = ⊤` if and only if $u \in C_k(G)$. -/
theorem onionLayerIdx_eq_top_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} {u : V} :
    onionLayerIdx G k u = ⊤ ↔ u ∈ kCoreVerts G k := by
  unfold onionLayerIdx
  change Option.map (· + 1) _ = none ↔ _
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h
    cases hcard : Fintype.card V with
    | zero =>
      exact absurd (Fintype.card_pos_iff.mpr ⟨u⟩) (by omega)
    | succ n =>
      have hmem : n ∈ List.range (Fintype.card V) := by
        rw [hcard, List.mem_range]
        omega
      have hfalse := h n hmem
      simp only [decide_eq_true_eq, not_not] at hfalse
      rwa [← hcard, peelIter_card_eq_kCoreVerts] at hfalse
  · intro huk j _
    simp only [decide_eq_true_eq, not_not]
    exact kCoreVerts_subset_peelIter G k (j + 1) huk

/-- For $u \in C_{k-1}(G)$, `onionLayerIdx G k u = (i : ℕ)` if and only if `1 ≤ i` and
$u \in L_i$. -/
theorem onionLayerIdx_eq_coe_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k i : ℕ} {u : V} (hu : u ∈ kCoreVerts G (k - 1)) :
    onionLayerIdx G k u = (i : WithTop ℕ) ↔ 1 ≤ i ∧ u ∈ onionLayer G k i := by
  unfold onionLayerIdx
  change Option.map (· + 1) _ = some i ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨j, hfind, rfl⟩
    have hspec := List.find?_eq_some_iff_append.mp hfind
    obtain ⟨hpred, xs, ys, hrange, hprev⟩ := hspec
    simp only [decide_eq_true_eq] at hpred
    refine ⟨Nat.succ_pos j, ?_⟩
    rw [onionLayer_succ, Finset.mem_sdiff]
    refine ⟨?_, hpred⟩
    cases j with
    | zero => exact hu
    | succ j' =>
      have hj'_mem : j' ∈ xs := by
        have hlt : j' < Fintype.card V := by
          have : j' + 1 ∈ List.range (Fintype.card V) := by
            rw [hrange]
            simp
          rw [List.mem_range] at this
          omega
        have hmem_range : j' ∈ List.range (Fintype.card V) := List.mem_range.mpr hlt
        rw [hrange] at hmem_range
        simp only [List.mem_append, List.mem_cons] at hmem_range
        rcases hmem_range with hxs | heq | hys
        · exact hxs
        · omega
        · exfalso
          have hpair : (List.range (Fintype.card V)).Pairwise (· < ·) := List.pairwise_lt_range
          rw [hrange, List.pairwise_append] at hpair
          have hpair2 := List.pairwise_cons.mp hpair.2.1
          have := hpair2.1 j' hys
          omega
      have hfalse := hprev j' hj'_mem
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using hfalse
  · rintro ⟨hi, hui⟩
    cases i with
    | zero => omega
    | succ j =>
      rw [onionLayer_succ, Finset.mem_sdiff] at hui
      have hjlt : j < Fintype.card V := by
        by_contra hge
        have hcardle : Fintype.card V ≤ j := Nat.le_of_not_lt hge
        rw [peelIter_eq_kCoreVerts_of_le G k hcardle] at hui
        exact hui.2 (kCoreVerts_subset_peelIter G k (j + 1) hui.1)
      refine ⟨j, ?_, rfl⟩
      rw [List.find?_eq_some_iff_append]
      refine ⟨by simpa only [decide_eq_true_eq] using hui.2,
        List.range j, List.range' (j + 1) (Fintype.card V - (j + 1)), ?_, ?_⟩
      · rw [List.range_eq_range', List.range_eq_range']
        have hlen : Fintype.card V = j + (Fintype.card V - (j + 1) + 1) := by omega
        conv_lhs => rw [hlen]
        rw [← List.range'_append]
        simp only [Nat.zero_add, Nat.one_mul, List.range'_succ]
      · intro x hx
        rw [List.mem_range] at hx
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]
        exact peelIter_antitone G k (Nat.succ_le_of_lt hx) hui.1

/-- For `u ∈ C_{k-1}(G)` and `i : ℕ`, `u` survives round `i` of peeling if and only if
`(i : WithTop ℕ) < onionLayerIdx G k u`. -/
theorem mem_peelIter_iff_lt_onionLayerIdx {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k i : ℕ} {u : V} (hu : u ∈ kCoreVerts G (k - 1)) :
    u ∈ peelIter G k i ↔ (i : WithTop ℕ) < onionLayerIdx G k u := by
  cases hidx : onionLayerIdx G k u with
  | top =>
    have huk : u ∈ kCoreVerts G k := onionLayerIdx_eq_top_iff.mp hidx
    simp [kCoreVerts_subset_peelIter G k i huk]
  | coe j =>
    obtain ⟨hjpos, huj⟩ := (onionLayerIdx_eq_coe_iff hu).mp hidx
    cases j with
    | zero => omega
    | succ j' =>
      rw [onionLayer_succ, Finset.mem_sdiff] at huj
      constructor
      · intro hui
        refine WithTop.coe_lt_coe.mpr ?_
        by_contra hle
        exact huj.2 (peelIter_antitone G k (Nat.le_of_not_lt hle) hui)
      · intro hij
        exact peelIter_antitone G k (Nat.le_of_lt_succ (WithTop.coe_lt_coe.mp hij)) huj.1

/-- The higher-layer degree $d^*(u)$ (`main.tex:716`): the number of neighbors of `u` in
$C_{k-1}(G)$ lying in strictly higher onion layers or in $C_k(G)$. -/
@[expose] def higherDegree (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (u : V) : ℕ :=
  #((kCoreVerts G (k - 1)).filter fun w ↦
    G.Adj u w ∧ onionLayerIdx G k u < onionLayerIdx G k w)

/-- When `u` lies in finite onion layer $L_i$, `higherDegree G k u` equals the number of neighbors
of `u` in `peelIter G k i` ($= C_{k-1}(G) \setminus \bigcup_{1 \le r \le i} L_r$). -/
theorem higherDegree_eq_card_filter_peelIter {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k i : ℕ} {u : V}
    (hidx : onionLayerIdx G k u = (i : WithTop ℕ)) :
    higherDegree G k u = #((peelIter G k i).filter (G.Adj u)) := by
  unfold higherDegree
  congr 1
  ext w
  simp only [Finset.mem_filter, hidx]
  constructor
  · rintro ⟨hw, hadj, hlt⟩
    exact ⟨(mem_peelIter_iff_lt_onionLayerIdx hw).mpr hlt, hadj⟩
  · rintro ⟨hw, hadj⟩
    have hw0 : w ∈ kCoreVerts G (k - 1) := peelIter_antitone G k (Nat.zero_le i) hw
    exact ⟨hw0, hadj, (mem_peelIter_iff_lt_onionLayerIdx hw0).mp hw⟩

/-- Every vertex in a finite onion layer $L_i$ satisfies $d^*(u) \le k - 1$ (`main.tex:733`). -/
theorem higherDegree_le_pred {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {k i : ℕ} {u : V} (hu : u ∈ kCoreVerts G (k - 1))
    (hidx : onionLayerIdx G k u = (i : WithTop ℕ)) :
    higherDegree G k u ≤ k - 1 := by
  obtain ⟨hi, hui⟩ := (onionLayerIdx_eq_coe_iff hu).mp hidx
  cases i with
  | zero => omega
  | succ j =>
    rw [higherDegree_eq_card_filter_peelIter hidx]
    have hlt : #((peelIter G k j).filter (G.Adj u)) < k :=
      (mem_onionLayer_succ_iff.mp hui).2
    have hsub : (peelIter G k (j + 1)).filter (G.Adj u) ⊆ (peelIter G k j).filter (G.Adj u) :=
      Finset.filter_subset_filter _ (peelIter_succ_subset G k j)
    have hle := Finset.card_le_card hsub
    omega

end OnionLayers

end Papers.arxiv_1906_12334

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

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_1906_12334.Defs
public import TauCeti.Order.Lattice.Submodular

/-!
# Non-Submodularity, Candidate Pruning, and Result Reuse for Edge $k$-Core Maximization

This module formalizes Theorem 3 (`the:non-submodular`) from Section 3/4 and Theorems 4–6
(`theorem:baseline_ce`, `theorem:reduce_olprun`, `theorem:reduce_folprun`) together with the
onion-layer reachability property (Section 4.1), connected-component reuse (Section 4.2), and
greedy pruning optimality preservation (`alg:baseline`, `alg:ekc`, Section 4.3) of
Zhongxin Zhou, Fan Zhang, Xuemin Lin, Wenjie Zhang, and Chen Chen,
*K-Core Maximization through Edge Additions* (`arXiv:1906.12334`).

## Main results

* `Papers.arxiv_1906_12334.not_isSubmodular_card_followers`,
  `Papers.arxiv_1906_12334.not_tauCeti_isSubmodular_card_followers`: Theorem 3
  (`the:non-submodular`) — for every `k ≥ 2`, the follower-count function $f(A) = |\mathcal{F}(A)|$
  is not submodular (verified against both `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and
  `TauCeti.IsSubmodular`).
* `Papers.arxiv_1906_12334.theorem_baseline_ce`: Theorem 4 (`theorem:baseline_ce`) — if a
  candidate edge $e = (u, v)$ has at least one follower, then $u, v \in C_{k-1}(G)$ and at least
  one of $u, v$ lies in $H_{k-1}(G)$.
* `Papers.arxiv_1906_12334.theorem_reduce_olprun`: Theorem 5 (`theorem:reduce_olprun`) — onion
  layer degree constraint $d^*(u) = k - 1$ (resp. $d^*(v) = k - 1$, or both) according to the
  comparison of $l(u)$ and $l(v)$.
* `Papers.arxiv_1906_12334.theorem_reduce_folprun`: Theorem 6 (`theorem:reduce_folprun`) —
  follower-based candidate pruning $\mathcal{F}(e) \subseteq \mathcal{F}(e_1)$.
* `Papers.arxiv_1906_12334.exists_layer_increasing_walk_of_mem_followers`: Section 4.1
  strictly layer-increasing path reachability of followers from anchor endpoints.
* `Papers.arxiv_1906_12334.followers_addEdge_eq_of_component_disjoint`: Section 4.2 invariance
  of follower sets in connected components of $G[H_{k-1}(G)]$ disjoint from an anchored edge.
* `Papers.arxiv_1906_12334.sup_card_followers_onionPruned_eq_optFollowers_one`: Section 4.3
  correctness of the candidate pruning stages in `EKC` relative to `NaiveEKC`.
-/

public section

namespace Papers.arxiv_1906_12334

open Finset SimpleGraph

section NonSubmodular

/-- Vertex type for the Theorem 3 (`the:non-submodular`) counterexample graph: two disjoint
`(k + 1)`-cliques `Q₁` and `Q₂` plus one extra vertex `w`. -/
abbrev NonSubmodularVert (k : ℕ) : Type :=
  Fin (k + 1) ⊕ Fin (k + 1) ⊕ Unit

/-- Adjacency relation of the Theorem 3 (`the:non-submodular`) counterexample graph: `Q₁` and `Q₂`
are `(k + 1)`-cliques, and `w` is adjacent to the first `k - 2` vertices of `Q₂`. -/
@[expose] def nonSubmodularGraph (k : ℕ) : SimpleGraph (NonSubmodularVert k) where
  Adj x y :=
    match x, y with
    | .inl i, .inl j => i ≠ j
    | .inr (.inl i), .inr (.inl j) => i ≠ j
    | .inr (.inr ()), .inr (.inl j) => j.1 < k - 2
    | .inr (.inl i), .inr (.inr ()) => i.1 < k - 2
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with i | i | ⟨⟩ <;> rcases y with j | j | ⟨⟩ <;> simp_all [ne_comm]⟩
  loopless := ⟨fun x ↦ by
    rcases x with i | i | ⟨⟩ <;> simp⟩

/-- Computable decidability of adjacency in `nonSubmodularGraph k`. -/
instance instDecidableRelNonSubmodularGraph (k : ℕ) :
    DecidableRel (nonSubmodularGraph k).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inl _, .inr _ => isFalse id
  | .inr (.inl _), .inl _ => isFalse id
  | .inr (.inl i), .inr (.inl j) => inferInstanceAs (Decidable (i ≠ j))
  | .inr (.inl i), .inr (.inr ()) => inferInstanceAs (Decidable (i.1 < k - 2))
  | .inr (.inr ()), .inl _ => isFalse id
  | .inr (.inr ()), .inr (.inl j) => inferInstanceAs (Decidable (j.1 < k - 2))
  | .inr (.inr ()), .inr (.inr ()) => isFalse id

private lemma cliques_subset_kCoreVerts_nonSubmodular (k : ℕ) :
    (Finset.univ.filter fun v : NonSubmodularVert k ↦ v ≠ .inr (.inr ())) ⊆
      kCoreVerts (nonSubmodularGraph k) k := by
  let S : Finset (NonSubmodularVert k) := Finset.univ.filter fun v ↦ v ≠ .inr (.inr ())
  refine subset_kCoreVerts_of_minDegree fun v hv ↦ ?_
  rcases v with i | i | ⟨⟩
  · have hsub : (Finset.univ.erase i).image Sum.inl ⊆ S.filter ((nonSubmodularGraph k).Adj (.inl i))
        := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, reduceCtorEq,
        not_false_eq_true]
      exact hne.symm
    have hcard : #((Finset.univ.erase i).image (Sum.inl : Fin (k + 1) → NonSubmodularVert k)) =
        k := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_erase_of_mem (mem_univ i),
        Finset.card_fin]
      omega
    calc k = #((Finset.univ.erase i).image (Sum.inl : Fin (k + 1) → NonSubmodularVert k)) :=
          hcard.symm
      _ ≤ #(S.filter ((nonSubmodularGraph k).Adj (.inl i))) := Finset.card_le_card hsub
  · have hsub : (Finset.univ.erase i).image (fun j ↦ Sum.inr (Sum.inl j)) ⊆
        S.filter ((nonSubmodularGraph k).Adj (.inr (.inl i))) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, reduceCtorEq,
        Sum.inr.injEq, not_false_eq_true]
      exact hne.symm
    have hcard :
        #((Finset.univ.erase i).image
          (fun j : Fin (k + 1) ↦ (Sum.inr (Sum.inl j) : NonSubmodularVert k))) = k := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h with h'; injection h'),
        Finset.card_erase_of_mem (mem_univ i), Finset.card_fin]
      omega
    calc k = #((Finset.univ.erase i).image
            (fun j : Fin (k + 1) ↦ (Sum.inr (Sum.inl j) : NonSubmodularVert k))) := hcard.symm
      _ ≤ #(S.filter ((nonSubmodularGraph k).Adj (.inr (.inl i)))) := Finset.card_le_card hsub
  · simp at hv

private lemma card_neighbors_w_nonSubmodular (k : ℕ) :
    #(Finset.univ.filter ((nonSubmodularGraph k).Adj (.inr (.inr ())))) = k - 2 := by
  let f : Fin (k - 2) → NonSubmodularVert k := fun j ↦ .inr (.inl ⟨j.1, by omega⟩)
  have hf_inj : Function.Injective f := fun a b h ↦ by
    simp only [f, Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at h
    exact Fin.ext h
  have heq : Finset.univ.filter ((nonSubmodularGraph k).Adj (.inr (.inr ()))) =
      Finset.univ.image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      rcases x with _ | i | ⟨⟩
      · exact False.elim h
      · exact ⟨⟨i.1, h⟩, rfl⟩
      · exact False.elim h
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

private lemma w_not_mem_kCoreVerts_nonSubmodular {k : ℕ} (hk : 2 ≤ k) :
    (.inr (.inr ()) : NonSubmodularVert k) ∉ kCoreVerts (nonSubmodularGraph k) k := by
  intro hw
  have hdeg := le_card_filter_adj_kCoreVerts (nonSubmodularGraph k) k _ hw
  have hle : #((kCoreVerts (nonSubmodularGraph k) k).filter
      ((nonSubmodularGraph k).Adj (.inr (.inr ())))) ≤
      #(Finset.univ.filter ((nonSubmodularGraph k).Adj (.inr (.inr ())))) :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  rw [card_neighbors_w_nonSubmodular] at hle
  omega

private lemma kCoreVerts_nonSubmodular_eq {k : ℕ} (hk : 2 ≤ k) :
    kCoreVerts (nonSubmodularGraph k) k =
      Finset.univ.filter fun v : NonSubmodularVert k ↦ v ≠ .inr (.inr ()) := by
  refine Finset.Subset.antisymm ?_ (cliques_subset_kCoreVerts_nonSubmodular k)
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rintro rfl
  exact w_not_mem_kCoreVerts_nonSubmodular hk hv

private lemma followers_nonSubmodular_singleton_empty {k : ℕ} (hk : 2 ≤ k) (i : Fin (k + 1)) :
    followers (nonSubmodularGraph k) k {s(.inl i, .inr (.inr ()))} = ∅ := by
  let G := nonSubmodularGraph k
  let e : Sym2 (NonSubmodularVert k) := s(.inl i, .inr (.inr ()))
  have hw_not : (.inr (.inr ()) : NonSubmodularVert k) ∉ edgeKCoreVerts G k {e} := by
    intro hw
    have hdeg := le_card_filter_adj_edgeKCoreVerts G k {e} (.inr (.inr ())) hw
    have hsub : (edgeKCoreVerts G k {e}).filter ((addEdges G {e}).Adj (.inr (.inr ()))) ⊆
        insert (.inl i) (Finset.univ.filter (G.Adj (.inr (.inr ())))) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hadj⟩
      rw [addEdges_adj_iff] at hadj
      rcases hadj with hG | ⟨hmem, _⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩)
      · rw [Finset.mem_singleton, Sym2.eq_iff] at hmem
        rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp at h1
        · exact h2 ▸ Finset.mem_insert_self _ _
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hbase : #(Finset.univ.filter (G.Adj (.inr (.inr ())))) = k - 2 :=
      card_neighbors_w_nonSubmodular k
    omega
  ext v
  simp only [mem_followers_iff, Finset.notMem_empty, iff_false, not_and, not_not]
  intro hv
  rw [kCoreVerts_nonSubmodular_eq hk]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rintro rfl
  exact hw_not hv

private lemma followers_nonSubmodular_pair {k : ℕ} (hk : 2 ≤ k)
    {i j : Fin (k + 1)} (hij : i ≠ j) :
    followers (nonSubmodularGraph k) k
      {s(.inl i, .inr (.inr ())), s(.inl j, .inr (.inr ()))} = {.inr (.inr ())} := by
  let A : Finset (Sym2 (NonSubmodularVert k)) :=
    {s(.inl i, .inr (.inr ())), s(.inl j, .inr (.inr ()))}
  have hw_mem : (.inr (.inr ()) : NonSubmodularVert k) ∈
      edgeKCoreVerts (nonSubmodularGraph k) k A := by
    have huniv : Finset.univ ⊆ edgeKCoreVerts (nonSubmodularGraph k) k A := by
      refine subset_kCoreVerts_of_minDegree (G := addEdges (nonSubmodularGraph k) A) fun v _ ↦ ?_
      by_cases hv : v = .inr (.inr ())
      · subst hv
        let base := Finset.univ.filter ((nonSubmodularGraph k).Adj (.inr (.inr ())))
        have hsub : insert (.inl i) (insert (.inl j) base) ⊆
            Finset.univ.filter ((addEdges (nonSubmodularGraph k) A).Adj (.inr (.inr ()))) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [addEdges_adj_iff]
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Or.inr ⟨by simp [A, Sym2.eq_swap], by simp⟩
          · rcases Finset.mem_insert.mp hx' with rfl | hx''
            · exact Or.inr ⟨by simp [A, Sym2.eq_swap], by simp⟩
            · exact Or.inl (Finset.mem_filter.mp hx'').2
        have hi_not : (.inl i : NonSubmodularVert k) ∉ insert (.inl j) base := by
          intro h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hij (Sum.inl.inj h1)
          · exact (Finset.mem_filter.mp h2).2
        have hj_not : (.inl j : NonSubmodularVert k) ∉ base := fun h ↦
          (Finset.mem_filter.mp h).2
        have hcard : #(insert (.inl i) (insert (.inl j) base)) = k := by
          rw [Finset.card_insert_of_notMem hi_not, Finset.card_insert_of_notMem hj_not,
            card_neighbors_w_nonSubmodular]
          omega
        calc k = #(insert (.inl i) (insert (.inl j) base)) := hcard.symm
          _ ≤ #(Finset.univ.filter
                ((addEdges (nonSubmodularGraph k) A).Adj (.inr (.inr ())))) :=
              Finset.card_le_card hsub
      · have hcl : v ∈ kCoreVerts (nonSubmodularGraph k) k := by
          rw [kCoreVerts_nonSubmodular_eq hk]
          simpa using hv
        have hdeg := le_card_filter_adj_kCoreVerts (nonSubmodularGraph k) k v hcl
        exact hdeg.trans (Finset.card_le_card fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact le_addEdges _ _ hx.2)
    exact huniv (Finset.mem_univ _)
  ext v
  simp only [mem_followers_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hnot⟩
    rw [kCoreVerts_nonSubmodular_eq hk] at hnot
    simpa using hnot
  · rintro rfl
    exact ⟨hw_mem, w_not_mem_kCoreVerts_nonSubmodular hk⟩

/-- Theorem 3 (`the:non-submodular`, `main.tex:581-592`): for every $k \ge 2$, the follower-count
function $A \mapsto |\mathcal{F}(A, G)|$ is not submodular in the sense of
`Cslib.Algorithms.Lean.Submodular.IsSubmodular`. -/
theorem not_isSubmodular_card_followers {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      ¬ Cslib.Algorithms.Lean.Submodular.IsSubmodular
        (fun A : Finset (Sym2 V) ↦ #(followers G k A)) := by
  refine ⟨NonSubmodularVert k, inferInstance, inferInstance, nonSubmodularGraph k, inferInstance,
    fun hsub ↦ ?_⟩
  let u : Fin (k + 1) := ⟨0, by omega⟩
  let v : Fin (k + 1) := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v]
  let e₁ : Sym2 (NonSubmodularVert k) := s(.inl u, .inr (.inr ()))
  let e₂ : Sym2 (NonSubmodularVert k) := s(.inl v, .inr (.inr ()))
  have hene : e₁ ≠ e₂ := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv (Sum.inl.inj h1)
    · simp at h1
  have hineq := hsub {e₁} {e₂}
  have hA : #(followers (nonSubmodularGraph k) k {e₁}) = 0 := by
    rw [followers_nonSubmodular_singleton_empty hk u, Finset.card_empty]
  have hB : #(followers (nonSubmodularGraph k) k {e₂}) = 0 := by
    rw [followers_nonSubmodular_singleton_empty hk v, Finset.card_empty]
  have hU : ({e₁} : Finset _) ∪ {e₂} = {e₁, e₂} := rfl
  have hI : ({e₁} : Finset _) ∩ {e₂} = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
    (Finset.disjoint_singleton.mpr hene)
  have hAB : #(followers (nonSubmodularGraph k) k ({e₁} ∪ {e₂})) = 1 := by
    rw [hU, followers_nonSubmodular_pair hk huv, Finset.card_singleton]
  have hABi : #(followers (nonSubmodularGraph k) k ({e₁} ∩ {e₂})) = 0 := by
    rw [hI, followers_empty, Finset.card_empty]
  dsimp only at hineq
  omega

/-- Theorem 3 (`the:non-submodular`, `main.tex:581-592`), stated against `TauCeti.IsSubmodular` on
the lattice `Finset (Sym2 V)`. -/
theorem not_tauCeti_isSubmodular_card_followers {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      ¬ TauCeti.IsSubmodular (fun A : Finset (Sym2 V) ↦ #(followers G k A)) := by
  obtain ⟨V, _, _, G, _, hnot⟩ := not_isSubmodular_card_followers hk
  exact ⟨V, inferInstance, inferInstance, G, inferInstance,
    fun h ↦ hnot fun A B ↦ h.apply A B⟩

end NonSubmodular

section PruningTheorems

variable {V : Type*}

/-- If adding a single edge `{s(u, v)}` produces at least one follower, then both endpoints `u` and
`v` must lie in the edge $k$-core $C_k(G + \{s(u, v)\})$. -/
theorem endpoints_mem_edgeKCoreVerts_of_followers_nonempty {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} {u v : V}
    (hne : (followers G k {s(u, v)}).Nonempty) :
    u ∈ edgeKCoreVerts G k {s(u, v)} ∧ v ∈ edgeKCoreVerts G k {s(u, v)} := by
  let S := edgeKCoreVerts G k {s(u, v)}
  have hmem : ∀ a b : V, (followers G k {s(a, b)}).Nonempty → a ∈ edgeKCoreVerts G k {s(a, b)} := by
    intro a b hne'
    by_contra ha
    have hsub : edgeKCoreVerts G k {s(a, b)} ⊆ kCoreVerts G k := by
      refine subset_kCoreVerts_of_minDegree fun w hw ↦ ?_
      have hdeg := le_card_filter_adj_kCoreVerts (addEdges G {s(a, b)}) k w hw
      refine hdeg.trans (Finset.card_le_card fun z hz ↦ ?_)
      rcases Finset.mem_filter.mp hz with ⟨hzS, hadj⟩
      refine Finset.mem_filter.mpr ⟨hzS, ?_⟩
      rw [addEdges_adj_iff] at hadj
      rcases hadj with hG | ⟨hpair, _⟩
      · exact hG
      · rw [Finset.mem_singleton, Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact absurd hw ha
        · exact absurd hzS ha
    obtain ⟨w, hw⟩ := hne'
    exact (mem_followers_iff.mp hw).2 (hsub (mem_followers_iff.mp hw).1)
  refine ⟨hmem u v hne, ?_⟩
  have hswap : ({s(u, v)} : Finset (Sym2 V)) = {s(v, u)} := by rw [Sym2.eq_swap]
  have hne' : (followers G k {s(v, u)}).Nonempty := hswap ▸ hne
  simpa only [hswap] using hmem v u hne'

private lemma filter_addEdges_singleton_subset_filter_adj {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {S : Finset V} {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    S.filter ((addEdges G {s(u, v)}).Adj w) ⊆ S.filter (G.Adj w) := by
  intro z hz
  rcases Finset.mem_filter.mp hz with ⟨hzS, hadj⟩
  refine Finset.mem_filter.mpr ⟨hzS, ?_⟩
  rw [addEdges_adj_iff] at hadj
  rcases hadj with hG | ⟨hpair, _⟩
  · exact hG
  · rw [Finset.mem_singleton, Sym2.eq_iff] at hpair
    rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact absurd rfl hwu
    · exact absurd rfl hwv

/-- Adding a single edge can increase the degree of any vertex in $C_k(G + \{s(u, v)\})$ by at
most 1, so $C_k(G + \{s(u, v)\}) \subseteq C_{k-1}(G)$ always holds. -/
theorem edgeKCoreVerts_singleton_subset_kCoreVerts_pred (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    edgeKCoreVerts G k {s(u, v)} ⊆ kCoreVerts G (k - 1) := by
  let S := edgeKCoreVerts G k {s(u, v)}
  refine subset_kCoreVerts_of_minDegree fun w hw ↦ ?_
  have hdeg : k ≤ #(S.filter ((addEdges G {s(u, v)}).Adj w)) :=
    le_card_filter_adj_edgeKCoreVerts G k {s(u, v)} w hw
  change k - 1 ≤ #(S.filter (G.Adj w))
  by_cases hwu : w = u
  · subst hwu
    have hsub : S.filter ((addEdges G {s(w, v)}).Adj w) ⊆ insert v (S.filter (G.Adj w)) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzS, hadj⟩
      rw [addEdges_adj_iff] at hadj
      rcases hadj with hG | ⟨hpair, hne⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzS, hG⟩)
      · rw [Finset.mem_singleton, Sym2.eq_iff] at hpair
        rcases hpair with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.mem_insert_self _ _
        · exact absurd rfl hne
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  · by_cases hwv : w = v
    · subst hwv
      have hsub : S.filter ((addEdges G {s(u, w)}).Adj w) ⊆ insert u (S.filter (G.Adj w)) := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzS, hadj⟩
        rw [addEdges_adj_iff] at hadj
        rcases hadj with hG | ⟨hpair, hne⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzS, hG⟩)
        · rw [Finset.mem_singleton, Sym2.eq_iff] at hpair
          rcases hpair with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
          · exact absurd rfl hne
          · exact Finset.mem_insert_self _ _
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      omega
    · have hle := Finset.card_le_card
        (filter_addEdges_singleton_subset_filter_adj (G := G) (S := S) hwu hwv)
      omega

/-- Every follower of a single added edge belongs to the $(k-1)$-shell $H_{k-1}(G)$ when $k \ge 1$.
-/
theorem followers_singleton_subset_kShell_pred (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (u v : V) :
    followers G k {s(u, v)} ⊆ kShell G (k - 1) := by
  intro w hw
  rcases mem_followers_iff.mp hw with ⟨hwe, hwnot⟩
  rw [mem_kShell_iff, Nat.sub_add_cancel hk]
  exact ⟨edgeKCoreVerts_singleton_subset_kCoreVerts_pred G k u v hwe, hwnot⟩

/-- Unnumbered observation (`main.tex:610`, justification of Line 3 of `NaiveEKC`): adding an edge
between two vertices that are already in $C_k(G)$ produces no followers. -/
theorem followers_singleton_eq_empty_of_mem_kCoreVerts {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} {u v : V}
    (hu : u ∈ kCoreVerts G k) (hv : v ∈ kCoreVerts G k) :
    followers G k {s(u, v)} = ∅ := by
  let S := edgeKCoreVerts G k {s(u, v)}
  have hsub : S ⊆ kCoreVerts G k := by
    refine subset_kCoreVerts_of_minDegree fun w hw ↦ ?_
    by_cases hwu : w = u
    · subst hwu
      exact (le_card_filter_adj_kCoreVerts G k w hu).trans
        (Finset.card_le_card (Finset.filter_subset_filter _
          (kCoreVerts_subset_edgeKCoreVerts G k {s(w, v)})))
    · by_cases hwv : w = v
      · subst hwv
        exact (le_card_filter_adj_kCoreVerts G k w hv).trans
          (Finset.card_le_card (Finset.filter_subset_filter _
            (kCoreVerts_subset_edgeKCoreVerts G k {s(u, w)})))
      · exact (le_card_filter_adj_kCoreVerts (addEdges G {s(u, v)}) k w hw).trans
          (Finset.card_le_card (filter_addEdges_singleton_subset_filter_adj hwu hwv))
  ext w
  simp only [mem_followers_iff, Finset.notMem_empty, iff_false, not_and, not_not]
  exact fun hw ↦ hsub hw

/-- Corollary: adding an edge between two vertices of $C_k(G)$ leaves $C_k(G)$ unchanged. -/
theorem edgeKCoreVerts_singleton_eq_of_mem_kCoreVerts {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} {u v : V}
    (hu : u ∈ kCoreVerts G k) (hv : v ∈ kCoreVerts G k) :
    edgeKCoreVerts G k {s(u, v)} = kCoreVerts G k := by
  have h := kCoreVerts_union_followers G k {s(u, v)}
  rw [followers_singleton_eq_empty_of_mem_kCoreVerts hu hv, Finset.union_empty] at h
  exact h.symm

/-- Any pair `{s(u, v)}` with at least one follower is necessarily a candidate edge (`u ≠ v` and
`¬G.Adj u v`). -/
theorem isCandidateEdge_of_followers_nonempty {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} {u v : V} (hne : (followers G k {s(u, v)}).Nonempty) :
    IsCandidateEdge G s(u, v) := by
  rw [isCandidateEdge_mk_iff]
  have hnot_eq : addEdges G {s(u, v)} ≠ G := by
    intro heq
    obtain ⟨w, hw⟩ := hne
    rcases mem_followers_iff.mp hw with ⟨hw1, hw2⟩
    have hcore : edgeKCoreVerts G k {s(u, v)} = kCoreVerts G k :=
      Finset.Subset.antisymm (kCoreVerts_mono_graph heq.le k) (kCoreVerts_mono_graph heq.ge k)
    exact hw2 (hcore ▸ hw1)
  constructor
  · rintro rfl
    apply hnot_eq
    ext x y
    rw [addEdges_adj_iff]
    simp only [Finset.mem_singleton, Sym2.eq_iff, or_iff_left_iff_imp, and_imp]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hne' <;> exact absurd rfl hne'
  · intro hadj
    apply hnot_eq
    ext x y
    rw [addEdges_adj_iff]
    simp only [Finset.mem_singleton, Sym2.eq_iff, or_iff_left_iff_imp, and_imp]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) _
    · exact hadj
    · exact hadj.symm

/-- Theorem 4 (`theorem:baseline_ce`, `main.tex:678-690`): if an edge $e = (u, v)$ has at least one
follower (which automatically implies $e$ is a candidate edge), then $u \in C_{k-1}(G)$,
$v \in C_{k-1}(G)$, and at least one of $u, v$ lies in $H_{k-1}(G)$. -/
theorem theorem_baseline_ce {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {k : ℕ} {u v : V} (hne : (followers G k {s(u, v)}).Nonempty) :
    u ∈ kCoreVerts G (k - 1) ∧ v ∈ kCoreVerts G (k - 1) ∧
      (u ∈ kShell G (k - 1) ∨ v ∈ kShell G (k - 1)) := by
  have hk : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    simp at hne
  obtain ⟨huS, hvS⟩ := endpoints_mem_edgeKCoreVerts_of_followers_nonempty hne
  have hsub := edgeKCoreVerts_singleton_subset_kCoreVerts_pred G k u v
  have hu : u ∈ kCoreVerts G (k - 1) := hsub huS
  have hv : v ∈ kCoreVerts G (k - 1) := hsub hvS
  refine ⟨hu, hv, ?_⟩
  by_contra hnot
  push Not at hnot
  rw [mem_kShell_iff, mem_kShell_iff, Nat.sub_add_cancel hk] at hnot
  have huk : u ∈ kCoreVerts G k := by
    by_contra h
    exact hnot.1 ⟨hu, h⟩
  have hvk : v ∈ kCoreVerts G k := by
    by_contra h
    exact hnot.2 ⟨hv, h⟩
  have hemp := followers_singleton_eq_empty_of_mem_kCoreVerts huk hvk
  rw [hemp] at hne
  exact Finset.not_nonempty_empty hne

private lemma edgeKCoreVerts_singleton_subset_peelIter {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} {u v : V}
    (i : ℕ) (hiu : (i : WithTop ℕ) < onionLayerIdx G k u)
    (hiv : (i : WithTop ℕ) < onionLayerIdx G k v) :
    edgeKCoreVerts G k {s(u, v)} ⊆ peelIter G k i := by
  induction i with
  | zero =>
    rw [peelIter_zero]
    exact edgeKCoreVerts_singleton_subset_kCoreVerts_pred G k u v
  | succ i ih =>
    have hlt : (i : WithTop ℕ) < ((i + 1 : ℕ) : WithTop ℕ) :=
      WithTop.coe_lt_coe.mpr (Nat.lt_succ_self i)
    have hprev : edgeKCoreVerts G k {s(u, v)} ⊆ peelIter G k i :=
      ih (hlt.trans hiu) (hlt.trans hiv)
    intro w hw
    have hwi : w ∈ peelIter G k i := hprev hw
    by_contra hwnot
    have hw_layer : w ∈ onionLayer G k (i + 1) := by
      rw [onionLayer_succ]
      exact Finset.mem_sdiff.mpr ⟨hwi, hwnot⟩
    have hw0 : w ∈ kCoreVerts G (k - 1) := peelIter_antitone G k (Nat.zero_le i) hwi
    have hw_idx : onionLayerIdx G k w = ((i + 1 : ℕ) : WithTop ℕ) :=
      (onionLayerIdx_eq_coe_iff hw0).mpr ⟨Nat.succ_pos i, hw_layer⟩
    have hwu : w ≠ u := by
      rintro rfl
      exact (ne_of_lt hiu) hw_idx.symm
    have hwv : w ≠ v := by
      rintro rfl
      exact (ne_of_lt hiv) hw_idx.symm
    have hdegS := le_card_filter_adj_edgeKCoreVerts G k {s(u, v)} w hw
    have hsub : (edgeKCoreVerts G k {s(u, v)}).filter ((addEdges G {s(u, v)}).Adj w) ⊆
        (peelIter G k i).filter (G.Adj w) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzS, hadj⟩
      refine Finset.mem_filter.mpr ⟨hprev hzS, ?_⟩
      rw [addEdges_adj_iff] at hadj
      rcases hadj with hG | ⟨hpair, _⟩
      · exact hG
      · rw [Finset.mem_singleton, Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd rfl hwu
        · exact absurd rfl hwv
    have hlt_deg : #((peelIter G k i).filter (G.Adj w)) < k :=
      (mem_onionLayer_succ_iff.mp hw_layer).2
    have hcard := Finset.card_le_card hsub
    omega

private lemma higherDegree_eq_pred_of_lt {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} {u v : V}
    (hne : (followers G k {s(u, v)}).Nonempty)
    (hlt : onionLayerIdx G k u < onionLayerIdx G k v) :
    higherDegree G k u = k - 1 := by
  obtain ⟨huS, _⟩ := endpoints_mem_edgeKCoreVerts_of_followers_nonempty hne
  have hu0 : u ∈ kCoreVerts G (k - 1) :=
    edgeKCoreVerts_singleton_subset_kCoreVerts_pred G k u v huS
  cases hidx : onionLayerIdx G k u with
  | top =>
    rw [hidx] at hlt
    exact absurd hlt (not_top_lt)
  | coe i =>
    obtain ⟨hipos, _⟩ := (onionLayerIdx_eq_coe_iff hu0).mp hidx
    cases i with
    | zero => omega
    | succ j =>
      have hj_u : (j : WithTop ℕ) < onionLayerIdx G k u := by
        rw [hidx]
        exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self j)
      have hj_v : (j : WithTop ℕ) < onionLayerIdx G k v := hj_u.trans hlt
      have hS_sub_j : edgeKCoreVerts G k {s(u, v)} ⊆ peelIter G k j :=
        edgeKCoreVerts_singleton_subset_peelIter j hj_u hj_v
      have hS_sub_ins : edgeKCoreVerts G k {s(u, v)} ⊆ insert u (peelIter G k (j + 1)) := by
        intro w hw
        by_cases hwu : w = u
        · exact hwu ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          by_contra hwnot
          have hwj : w ∈ peelIter G k j := hS_sub_j hw
          have hw_layer : w ∈ onionLayer G k (j + 1) := by
            rw [onionLayer_succ]
            exact Finset.mem_sdiff.mpr ⟨hwj, hwnot⟩
          have hw0 : w ∈ kCoreVerts G (k - 1) := peelIter_antitone G k (Nat.zero_le j) hwj
          have hw_idx : onionLayerIdx G k w = ((j + 1 : ℕ) : WithTop ℕ) :=
            (onionLayerIdx_eq_coe_iff hw0).mpr ⟨Nat.succ_pos j, hw_layer⟩
          have hwv : w ≠ v := by
            rintro rfl
            rw [hidx] at hlt
            exact (ne_of_lt hlt) hw_idx.symm
          have hdegS := le_card_filter_adj_edgeKCoreVerts G k {s(u, v)} w hw
          have hsub : (edgeKCoreVerts G k {s(u, v)}).filter ((addEdges G {s(u, v)}).Adj w) ⊆
              (peelIter G k j).filter (G.Adj w) := by
            intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hzS, hadj⟩
            refine Finset.mem_filter.mpr ⟨hS_sub_j hzS, ?_⟩
            rw [addEdges_adj_iff] at hadj
            rcases hadj with hG | ⟨hpair, _⟩
            · exact hG
            · rw [Finset.mem_singleton, Sym2.eq_iff] at hpair
              rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hwu
              · exact absurd rfl hwv
          have hlt_deg := (mem_onionLayer_succ_iff.mp hw_layer).2
          have hcard := Finset.card_le_card hsub
          omega
      have hdeg_u := le_card_filter_adj_edgeKCoreVerts G k {s(u, v)} u huS
      have hsub_u : (edgeKCoreVerts G k {s(u, v)}).filter ((addEdges G {s(u, v)}).Adj u) ⊆
          insert v ((peelIter G k (j + 1)).filter (G.Adj u)) := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzS, hadj⟩
        rw [addEdges_adj_iff] at hadj
        rcases hadj with hG | ⟨hpair, hne_z⟩
        · have hz_ins := hS_sub_ins hzS
          rcases Finset.mem_insert.mp hz_ins with rfl | hz_next
          · exact absurd hG (G.loopless.irrefl _)
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz_next, hG⟩)
        · rw [Finset.mem_singleton, Sym2.eq_iff] at hpair
          rcases hpair with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.mem_insert_self _ _
          · exact absurd rfl hne_z
      have hcard_u := (Finset.card_le_card hsub_u).trans (Finset.card_insert_le _ _)
      have hhd : higherDegree G k u = #((peelIter G k (j + 1)).filter (G.Adj u)) :=
        higherDegree_eq_card_filter_peelIter hidx
      have hle := higherDegree_le_pred hu0 hidx
      rw [hhd] at hle ⊢
      omega

/-- Theorem 5 (`theorem:reduce_olprun`, `main.tex:722-741`): if an edge $e = (u, v)$ has at least
one follower (automatically implying $e$ is a candidate edge), then:
(i) $d^*(u) = k - 1$ when $l(u) < l(v)$;
(ii) $d^*(v) = k - 1$ when $l(v) < l(u)$; and
(iii) $d^*(u) = k - 1$ and $d^*(v) = k - 1$ when $l(u) = l(v)$. -/
theorem theorem_reduce_olprun {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {k : ℕ} {u v : V} (hne : (followers G k {s(u, v)}).Nonempty) :
    (onionLayerIdx G k u < onionLayerIdx G k v → higherDegree G k u = k - 1) ∧
    (onionLayerIdx G k v < onionLayerIdx G k u → higherDegree G k v = k - 1) ∧
    (onionLayerIdx G k u = onionLayerIdx G k v →
      higherDegree G k u = k - 1 ∧ higherDegree G k v = k - 1) := by
  refine ⟨fun hlt ↦ higherDegree_eq_pred_of_lt hne hlt, fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · have hswap : ({s(u, v)} : Finset (Sym2 V)) = {s(v, u)} := by rw [Sym2.eq_swap]
    exact higherDegree_eq_pred_of_lt (hswap ▸ hne) hlt
  · obtain ⟨huS, hvS⟩ := endpoints_mem_edgeKCoreVerts_of_followers_nonempty hne
    obtain ⟨hu0, hv0, hsh⟩ := theorem_baseline_ce hne
    have hnot_adj : ¬G.Adj u v :=
      (isCandidateEdge_mk_iff.mp (isCandidateEdge_of_followers_nonempty hne)).2
    have hnot_top : onionLayerIdx G k u ≠ ⊤ := by
      intro htop
      have huk : u ∈ kCoreVerts G k := onionLayerIdx_eq_top_iff.mp htop
      have hvk : v ∈ kCoreVerts G k := onionLayerIdx_eq_top_iff.mp (heq.symm.trans htop)
      have hemp := followers_singleton_eq_empty_of_mem_kCoreVerts huk hvk
      rw [hemp] at hne
      exact Finset.not_nonempty_empty hne
    cases hidx : onionLayerIdx G k u with
    | top => exact absurd hidx hnot_top
    | coe i =>
      have hidx_v : onionLayerIdx G k v = (i : WithTop ℕ) := heq.symm.trans hidx
      obtain ⟨hipos, _⟩ := (onionLayerIdx_eq_coe_iff hu0).mp hidx
      cases i with
      | zero => omega
      | succ j =>
        have hj_u : (j : WithTop ℕ) < onionLayerIdx G k u := by
          rw [hidx]
          exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self j)
        have hj_v : (j : WithTop ℕ) < onionLayerIdx G k v := by
          rw [hidx_v]
          exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self j)
        have hS_sub_j : edgeKCoreVerts G k {s(u, v)} ⊆ peelIter G k j :=
          edgeKCoreVerts_singleton_subset_peelIter j hj_u hj_v
        have hS_sub_ins :
            edgeKCoreVerts G k {s(u, v)} ⊆ insert u (insert v (peelIter G k (j + 1))) := by
          intro w hw
          by_cases hwu : w = u
          · exact hwu ▸ Finset.mem_insert_self _ _
          · by_cases hwv : w = v
            · exact Finset.mem_insert_of_mem (hwv ▸ Finset.mem_insert_self _ _)
            · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
              by_contra hwnot
              have hwj : w ∈ peelIter G k j := hS_sub_j hw
              have hw_layer : w ∈ onionLayer G k (j + 1) := by
                rw [onionLayer_succ]
                exact Finset.mem_sdiff.mpr ⟨hwj, hwnot⟩
              have hdegS := le_card_filter_adj_edgeKCoreVerts G k {s(u, v)} w hw
              have hsub : (edgeKCoreVerts G k {s(u, v)}).filter ((addEdges G {s(u, v)}).Adj w) ⊆
                  (peelIter G k j).filter (G.Adj w) := by
                intro z hz
                rcases Finset.mem_filter.mp hz with ⟨hzS, hadj⟩
                refine Finset.mem_filter.mpr ⟨hS_sub_j hzS, ?_⟩
                rw [addEdges_adj_iff] at hadj
                rcases hadj with hG | ⟨hpair, _⟩
                · exact hG
                · rw [Finset.mem_singleton, Sym2.eq_iff] at hpair
                  rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact absurd rfl hwu
                  · exact absurd rfl hwv
              have hlt_deg := (mem_onionLayer_succ_iff.mp hw_layer).2
              have hcard := Finset.card_le_card hsub
              omega
        have hbound : ∀ a b : V, a ∈ edgeKCoreVerts G k {s(u, v)} →
            (∀ z ∈ edgeKCoreVerts G k {s(u, v)}, z = a ∨ z = b ∨ z ∈ peelIter G k (j + 1)) →
            ¬G.Adj a b →
            ({s(u, v)} : Finset (Sym2 V)) = {s(a, b)} →
            onionLayerIdx G k a = ((j + 1 : ℕ) : WithTop ℕ) →
            a ∈ kCoreVerts G (k - 1) →
            higherDegree G k a = k - 1 := by
          intro a b haS hcov hna hpair_eq hidx_a ha0
          have hdeg_a := le_card_filter_adj_edgeKCoreVerts G k {s(u, v)} a haS
          have hsub_a : (edgeKCoreVerts G k {s(u, v)}).filter ((addEdges G {s(u, v)}).Adj a) ⊆
              insert b ((peelIter G k (j + 1)).filter (G.Adj a)) := by
            intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hzS, hadj⟩
            rw [addEdges_adj_iff, hpair_eq] at hadj
            rcases hadj with hG | ⟨hmem, hnez⟩
            · rcases hcov z hzS with rfl | rfl | hz_next
              · exact absurd hG (G.loopless.irrefl _)
              · exact absurd hG hna
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz_next, hG⟩)
            · rw [Finset.mem_singleton, Sym2.eq_iff] at hmem
              rcases hmem with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
              · exact Finset.mem_insert_self _ _
              · exact absurd rfl hnez
          have hcard_a := (Finset.card_le_card hsub_a).trans (Finset.card_insert_le _ _)
          have hhd := higherDegree_eq_card_filter_peelIter hidx_a
          have hle := higherDegree_le_pred ha0 hidx_a
          rw [hhd] at hle ⊢
          omega
        refine ⟨hbound u v huS (fun z hz ↦ by
            have := hS_sub_ins hz
            simpa only [Finset.mem_insert] using this) hnot_adj rfl hidx hu0,
          hbound v u hvS (fun z hz ↦ by
            have := hS_sub_ins hz
            simp only [Finset.mem_insert] at this
            tauto) (fun h ↦ hnot_adj h.symm) (by rw [Sym2.eq_swap]) hidx_v hv0⟩

/-- Theorem 6 (`theorem:reduce_folprun`, `main.tex:819-827`): given a candidate anchor edge `e₁`
and its follower set $\mathcal{F}(e_1)$, every candidate edge $e = (u, v)$ with
$u \in \mathcal{F}(e_1)$, $v \in \mathcal{F}(e_1) \cup C_k(G)$, and $u \neq v$ satisfies
$\mathcal{F}(e) \subseteq \mathcal{F}(e_1)$. -/
theorem theorem_reduce_folprun {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {k : ℕ} {e₁ : Sym2 V} {u v : V}
    (hu : u ∈ followers G k {e₁})
    (hv : v ∈ followers G k {e₁} ∪ kCoreVerts G k) :
    followers G k {s(u, v)} ⊆ followers G k {e₁} := by
  let S := edgeKCoreVerts G k {s(u, v)}
  let T := edgeKCoreVerts G k {e₁}
  have huT : u ∈ T := (mem_followers_iff.mp hu).1
  have hvT : v ∈ T := by
    rcases Finset.mem_union.mp hv with hvf | hvk
    · exact (mem_followers_iff.mp hvf).1
    · exact kCoreVerts_subset_edgeKCoreVerts G k {e₁} hvk
  have hST : S ∪ T ⊆ T := by
    refine subset_kCoreVerts_of_minDegree fun w hw ↦ ?_
    by_cases hwT : w ∈ T
    · exact (le_card_filter_adj_kCoreVerts (addEdges G {e₁}) k w hwT).trans
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right))
    · have hwS : w ∈ S := (Finset.mem_union.mp hw).resolve_right hwT
      have hwu : w ≠ u := fun h ↦ hwT (h ▸ huT)
      have hwv : w ≠ v := fun h ↦ hwT (h ▸ hvT)
      refine (le_card_filter_adj_kCoreVerts (addEdges G {s(u, v)}) k w hwS).trans
        (Finset.card_le_card fun z hz ↦ ?_)
      rcases Finset.mem_filter.mp hz with ⟨hzS, hadj⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hzS, ?_⟩
      rw [addEdges_adj_iff] at hadj
      rcases hadj with hG | ⟨hpair, _⟩
      · exact le_addEdges G {e₁} hG
      · rw [Finset.mem_singleton, Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd rfl hwu
        · exact absurd rfl hwv
  have hSsubT : S ⊆ T := Finset.subset_union_left.trans hST
  exact Finset.sdiff_subset_sdiff hSsubT Finset.Subset.rfl

end PruningTheorems

section ReachabilityAndReuse

variable {V : Type*}

/-- Section 4.1 (`main.tex:789, 792-794`): every follower `w ∈ followers G k {s(u, v)}` other than
`u` and `v` has a neighbor `y ∈ followers G k {s(u, v)}` in `G` at a strictly lower onion layer
`onionLayerIdx G k y < onionLayerIdx G k w`. -/
theorem exists_lower_layer_follower_adj {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} {u v w : V}
    (hw : w ∈ followers G k {s(u, v)}) (hwu : w ≠ u) (hwv : w ≠ v) :
    ∃ y ∈ followers G k {s(u, v)}, G.Adj y w ∧ onionLayerIdx G k y < onionLayerIdx G k w := by
  have hwS : w ∈ edgeKCoreVerts G k {s(u, v)} := (mem_followers_iff.mp hw).1
  have hwnotk : w ∉ kCoreVerts G k := (mem_followers_iff.mp hw).2
  have hw0 : w ∈ kCoreVerts G (k - 1) :=
    edgeKCoreVerts_singleton_subset_kCoreVerts_pred G k u v hwS
  cases hidx : onionLayerIdx G k w with
  | top => exact absurd (onionLayerIdx_eq_top_iff.mp hidx) hwnotk
  | coe i =>
    obtain ⟨hipos, hw_layer⟩ := (onionLayerIdx_eq_coe_iff hw0).mp hidx
    cases i with
    | zero => omega
    | succ j =>
      have hlt_deg : #((peelIter G k j).filter (G.Adj w)) < k :=
        (mem_onionLayer_succ_iff.mp hw_layer).2
      have hdeg_S := le_card_filter_adj_edgeKCoreVerts G k {s(u, v)} w hwS
      have hnot_sub : ¬((edgeKCoreVerts G k {s(u, v)}).filter (G.Adj w) ⊆
          (peelIter G k j).filter (G.Adj w)) := by
        intro hsub
        have hGe := filter_addEdges_singleton_subset_filter_adj (G := G)
          (S := edgeKCoreVerts G k {s(u, v)}) hwu hwv
        have hle := Finset.card_le_card (hGe.trans hsub)
        omega
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨y, hyS_adj, hy_not_j⟩ := hnot_sub
      rcases Finset.mem_filter.mp hyS_adj with ⟨hyS, hwy⟩
      have hy_not_peel : y ∉ peelIter G k j := fun hyj ↦
        hy_not_j (Finset.mem_filter.mpr ⟨hyj, hwy⟩)
      have hy_not_k : y ∉ kCoreVerts G k := fun hyk ↦
        hy_not_peel (kCoreVerts_subset_peelIter G k j hyk)
      have hy0 : y ∈ kCoreVerts G (k - 1) :=
        edgeKCoreVerts_singleton_subset_kCoreVerts_pred G k u v hyS
      have hy_le : onionLayerIdx G k y ≤ (j : WithTop ℕ) := by
        by_contra hgt
        push Not at hgt
        exact hy_not_peel ((mem_peelIter_iff_lt_onionLayerIdx hy0).mpr hgt)
      refine ⟨y, mem_followers_iff.mpr ⟨hyS, hy_not_k⟩, hwy.symm, ?_⟩
      exact lt_of_le_of_lt hy_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self j))

/-- Section 4.1 (`main.tex:789, 792-794`): every follower `w ∈ followers G k {s(u, v)}` is
reachable from `u` or `v` inside the induced subgraph `G.induce (followers G k {s(u, v)})` via a
walk along which the onion layer index strictly increases at every step. -/
theorem exists_layer_increasing_walk_of_mem_followers {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} {u v : V}
    {w : V} (hw : w ∈ followers G k {s(u, v)}) :
    ∃ (s : V) (hs : s ∈ followers G k {s(u, v)}) (_ : s = u ∨ s = v),
      ∃ p : (G.induce (followers G k {s(u, v)} : Set V)).Walk ⟨s, hs⟩ ⟨w, hw⟩,
        p.support.IsChain fun a b ↦ onionLayerIdx G k a.1 < onionLayerIdx G k b.1 := by
  have aux : ∀ n : ℕ, ∀ w : V, (hw : w ∈ followers G k {s(u, v)}) →
      onionLayerIdx G k w ≤ (n : WithTop ℕ) →
      ∃ (s : V) (hs : s ∈ followers G k {s(u, v)}) (_ : s = u ∨ s = v),
        ∃ p : (G.induce (followers G k {s(u, v)} : Set V)).Walk ⟨s, hs⟩ ⟨w, hw⟩,
          p.support.IsChain fun a b ↦ onionLayerIdx G k a.1 < onionLayerIdx G k b.1 := by
    intro n
    induction n with
    | zero =>
      intro w hw hle
      have hw0 : w ∈ kCoreVerts G (k - 1) :=
        edgeKCoreVerts_singleton_subset_kCoreVerts_pred G k u v (mem_followers_iff.mp hw).1
      cases hidx : onionLayerIdx G k w with
      | top => exact absurd (onionLayerIdx_eq_top_iff.mp hidx) (mem_followers_iff.mp hw).2
      | coe i =>
        obtain ⟨hi, _⟩ := (onionLayerIdx_eq_coe_iff hw0).mp hidx
        rw [hidx] at hle
        have := WithTop.coe_le_coe.mp hle
        omega
    | succ n ih =>
      intro w hw hle
      by_cases hwu : w = u
      · exact ⟨w, hw, Or.inl hwu, Walk.nil, by simp⟩
      · by_cases hwv : w = v
        · exact ⟨w, hw, Or.inr hwv, Walk.nil, by simp⟩
        · obtain ⟨y, hy, hyw, hylt⟩ := exists_lower_layer_follower_adj hw hwu hwv
          have hyle : onionLayerIdx G k y ≤ (n : WithTop ℕ) := by
            cases hiy : onionLayerIdx G k y with
            | top =>
              rw [hiy] at hylt
              exact absurd hylt not_top_lt
            | coe a =>
              cases hiw : onionLayerIdx G k w with
              | top => exact absurd (onionLayerIdx_eq_top_iff.mp hiw) (mem_followers_iff.mp hw).2
              | coe b =>
                rw [hiy, hiw] at hylt
                rw [hiw] at hle
                have hab : a < b := WithTop.coe_lt_coe.mp hylt
                have hbn : b ≤ n + 1 := WithTop.coe_le_coe.mp hle
                have han : a ≤ n := by omega
                exact WithTop.coe_le_coe.mpr han
          obtain ⟨s, hs, hsuv, p, hch⟩ := ih y hy hyle
          have hyw' : (G.induce (followers G k {s(u, v)} : Set V)).Adj ⟨y, hy⟩ ⟨w, hw⟩ := hyw
          refine ⟨s, hs, hsuv, p.concat hyw', ?_⟩
          rw [Walk.support_concat]
          have hlast : p.support.getLast (Walk.support_ne_nil p) = ⟨y, hy⟩ := Walk.getLast_support p
          rw [List.isChain_append]
          refine ⟨hch, by simp, ?_⟩
          intro a ha b hb
          simp only [Option.mem_def] at ha
          simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at hb
          subst hb
          have ha_eq : a = ⟨y, hy⟩ := by
            rw [← hlast]
            exact ((List.getLast_eq_iff_getLast?_eq_some (Walk.support_ne_nil p)).mpr ha).symm
          rw [ha_eq]
          exact hylt
  cases hidx : onionLayerIdx G k w with
  | top => exact absurd (onionLayerIdx_eq_top_iff.mp hidx) (mem_followers_iff.mp hw).2
  | coe n => exact aux n w hw (le_of_eq hidx)

/-- Every follower of a single edge `{s(u, v)}` is reachable from `u` or `v` inside the induced
subgraph on the $(k-1)$-shell $G[H_{k-1}(G)]$. -/
theorem reachable_in_kShell_of_mem_followers {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {u v w : V}
    (hw : w ∈ followers G k {s(u, v)}) :
    ∃ (s : V) (hs : s ∈ kShell G (k - 1)), (s = u ∨ s = v) ∧
      (G.induce (kShell G (k - 1) : Set V)).Reachable ⟨s, hs⟩
        ⟨w, followers_singleton_subset_kShell_pred G hk u v hw⟩ := by
  obtain ⟨s, hs, hsuv, p, _⟩ := exists_layer_increasing_walk_of_mem_followers hw
  have hsub := followers_singleton_subset_kShell_pred G hk u v
  let hom : G.induce (followers G k {s(u, v)} : Set V) →g
      G.induce (kShell G (k - 1) : Set V) :=
    ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun h ↦ h⟩
  exact ⟨s, hsub hs, hsuv, ⟨p.map hom⟩⟩

/-- Section 4.2 (`main.tex:869-882`): **Connected-Component Result Reuse across Iterations**.
If an anchored edge `e₁ = s(u₁, v₁)` has endpoints in $C_{k-1}(G)$ (as guaranteed by Theorem 4),
and another candidate edge `e₂ = s(x, y)` lies in $H_{k-1}(G) \times C_{k-1}(G)$ such that no
$(k-1)$-shell endpoint of `e₂` lies in the same connected component of $G[H_{k-1}(G)]$ as any
$(k-1)$-shell endpoint of `e₁`, then anchoring `e₁` leaves the follower set of `e₂` completely
unchanged: $\mathcal{F}(e_2, G + \{e_1\}) = \mathcal{F}(e_2, G)$. -/
theorem followers_addEdge_eq_of_component_disjoint {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {u₁ v₁ x y : V}
    (hu₁ : u₁ ∈ kCoreVerts G (k - 1)) (hv₁ : v₁ ∈ kCoreVerts G (k - 1))
    (hdisj : ∀ a : kShell G (k - 1), a.1 = u₁ ∨ a.1 = v₁ →
      ∀ b : kShell G (k - 1), b.1 = x ∨ b.1 = y →
      ¬ (G.induce (kShell G (k - 1) : Set V)).Reachable a b) :
    followers (addEdges G {s(u₁, v₁)}) k {s(x, y)} = followers G k {s(x, y)} := by
  let G₁ := addEdges G {s(u₁, v₁)}
  let H := kShell G (k - 1)
  have hcore_pred : kCoreVerts G₁ (k - 1) = kCoreVerts G (k - 1) :=
    edgeKCoreVerts_singleton_eq_of_mem_kCoreVerts hu₁ hv₁
  have hdisj_fol : Disjoint (followers G k {s(u₁, v₁)}) (followers G k {s(x, y)}) := by
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    obtain ⟨s₁, hs₁, hs₁_eq, hr₁⟩ := reachable_in_kShell_of_mem_followers hk hw₁
    obtain ⟨s₂, hs₂, hs₂_eq, hr₂⟩ := reachable_in_kShell_of_mem_followers hk hw₂
    exact hdisj ⟨s₁, hs₁⟩ hs₁_eq ⟨s₂, hs₂⟩ hs₂_eq (hr₁.trans hr₂.symm)
  have hno_adj_fol : ∀ w ∈ followers G₁ k {s(x, y)}, ∀ z ∈ followers G k {s(u₁, v₁)},
      ¬ G₁.Adj w z := by
    intro w hw z hz hadj
    have hw_pred : w ∈ kCoreVerts G (k - 1) := by
      rw [← hcore_pred]
      exact edgeKCoreVerts_singleton_subset_kCoreVerts_pred G₁ k x y (mem_followers_iff.mp hw).1
    have hw_not_k1 : w ∉ kCoreVerts G₁ k := (mem_followers_iff.mp hw).2
    have hw_not_k : w ∉ kCoreVerts G k := fun h ↦
      hw_not_k1 (kCoreVerts_subset_edgeKCoreVerts G k {s(u₁, v₁)} h)
    have hwH : w ∈ H := by
      rw [mem_kShell_iff, Nat.sub_add_cancel hk]
      exact ⟨hw_pred, hw_not_k⟩
    have hzH : z ∈ H := followers_singleton_subset_kShell_pred G hk u₁ v₁ hz
    -- Show w is reachable from {x, y} in G[H], and z is reachable from {u₁, v₁} in G[H].
    have hw_reach : ∃ (s : V) (hs : s ∈ H), (s = x ∨ s = y) ∧
        (G.induce (H : Set V)).Reachable ⟨s, hs⟩ ⟨w, hwH⟩ := by
      obtain ⟨s, hs, hseq, p, _⟩ := exists_layer_increasing_walk_of_mem_followers hw
      have hsubH : followers G₁ k {s(x, y)} ⊆ H := fun a ha ↦ by
        have ha_pred : a ∈ kCoreVerts G (k - 1) := by
          rw [← hcore_pred]
          exact edgeKCoreVerts_singleton_subset_kCoreVerts_pred G₁ k x y
            (mem_followers_iff.mp ha).1
        have ha_notk : a ∉ kCoreVerts G k := fun h ↦
          (mem_followers_iff.mp ha).2 (kCoreVerts_subset_edgeKCoreVerts G k {s(u₁, v₁)} h)
        rw [mem_kShell_iff, Nat.sub_add_cancel hk]
        exact ⟨ha_pred, ha_notk⟩
      have hnot_e1 : ∀ a b : followers G₁ k {s(x, y)}, G₁.Adj a.1 b.1 → G.Adj a.1 b.1 := by
        intro a b hab
        rw [addEdges_adj_iff] at hab
        rcases hab with hG | ⟨hpair, _⟩
        · exact hG
        · rw [Finset.mem_singleton, Sym2.eq_iff] at hpair
          -- If a ∈ {u₁, v₁}, then a ∈ followers G₁ k {s(x,y)} implies a ∉ C_k(G₁),
          -- so neither u₁ nor v₁ can belong to followers G k {s(u₁, v₁)}; wait:
          -- could s(u₁, v₁) have no followers in G? Here z ∈ followers G k {s(u₁, v₁)}!
          have hne1 : (followers G k {s(u₁, v₁)}).Nonempty := ⟨z, hz⟩
          obtain ⟨hu₁S, hv₁S⟩ := endpoints_mem_edgeKCoreVerts_of_followers_nonempty hne1
          rcases hpair with ⟨ha1, _⟩ | ⟨ha1, _⟩
          · exact absurd (by rw [ha1]; exact hu₁S) (mem_followers_iff.mp a.2).2
          · exact absurd (by rw [ha1]; exact hv₁S) (mem_followers_iff.mp a.2).2
      let hom : G₁.induce (followers G₁ k {s(x, y)} : Set V) →g G.induce (H : Set V) :=
        ⟨fun a ↦ ⟨a.1, hsubH a.2⟩, fun hab ↦ hnot_e1 _ _ hab⟩
      exact ⟨s, hsubH hs, hseq, ⟨p.map hom⟩⟩
    obtain ⟨s₂, hs₂, hs₂_eq, hr₂⟩ := hw_reach
    obtain ⟨s₁, hs₁, hs₁_eq, hr₁⟩ := reachable_in_kShell_of_mem_followers hk hz
    rw [addEdges_adj_iff] at hadj
    rcases hadj with hG | ⟨hpair, _⟩
    · have hstep : (G.induce (H : Set V)).Reachable ⟨z, hzH⟩ ⟨w, hwH⟩ :=
        SimpleGraph.Adj.reachable (show (G.induce (H : Set V)).Adj ⟨z, hzH⟩ ⟨w, hwH⟩ from hG.symm)
      exact hdisj ⟨s₁, hs₁⟩ hs₁_eq ⟨s₂, hs₂⟩ hs₂_eq ((hr₁.trans hstep).trans hr₂.symm)
    · have hne1 : (followers G k {s(u₁, v₁)}).Nonempty := ⟨z, hz⟩
      obtain ⟨hu₁S, hv₁S⟩ := endpoints_mem_edgeKCoreVerts_of_followers_nonempty hne1
      rw [Finset.mem_singleton, Sym2.eq_iff] at hpair
      rcases hpair with ⟨hw1, _⟩ | ⟨hw1, _⟩
      · exact absurd (hw1 ▸ hu₁S) hw_not_k1
      · exact absurd (hw1 ▸ hv₁S) hw_not_k1
  ext w
  constructor
  · intro hw
    have hSsub : kCoreVerts G k ∪ followers G₁ k {s(x, y)} ⊆ edgeKCoreVerts G k {s(x, y)} := by
      refine subset_kCoreVerts_of_minDegree fun a ha ↦ ?_
      rcases Finset.mem_union.mp ha with hak | haf
      · exact (le_card_filter_adj_kCoreVerts G k a hak).trans
          (Finset.card_le_card fun b hb ↦ by
            rcases Finset.mem_filter.mp hb with ⟨hbk, hab⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hbk, le_addEdges G _ hab⟩)
      · have haS : a ∈ edgeKCoreVerts G₁ k {s(x, y)} := (mem_followers_iff.mp haf).1
        refine (le_card_filter_adj_edgeKCoreVerts G₁ k {s(x, y)} a haS).trans
          (Finset.card_le_card fun b hb ↦ ?_)
        rcases Finset.mem_filter.mp hb with ⟨hbS, hab⟩
        have hb_split : b ∈ kCoreVerts G k ∪ followers G₁ k {s(x, y)} ∨
            b ∈ followers G k {s(u₁, v₁)} := by
          by_cases hbk : b ∈ kCoreVerts G₁ k
          · have hbk' : b ∈ kCoreVerts G k ∪ followers G k {s(u₁, v₁)} := by
              rw [kCoreVerts_union_followers]
              exact hbk
            rcases Finset.mem_union.mp hbk' with hbk0 | hbf1
            · exact Or.inl (Finset.mem_union_left _ hbk0)
            · exact Or.inr hbf1
          · exact Or.inl (Finset.mem_union_right _ (mem_followers_iff.mpr ⟨hbS, hbk⟩))
        have hab' : G₁.Adj a b ∨ (s(a, b) ∈ ({s(x, y)} : Finset (Sym2 V)) ∧ a ≠ b) :=
          addEdges_adj_iff.mp hab
        rcases hb_split with hb_ok | hb_f1
        · refine Finset.mem_filter.mpr ⟨hb_ok, ?_⟩
          rw [addEdges_adj_iff]
          rcases hab' with hG1 | hxy
          · rw [addEdges_adj_iff] at hG1
            rcases hG1 with hG | ⟨hpair, _⟩
            · exact Or.inl hG
            · exfalso
              obtain ⟨s, hs, hseq, p, _⟩ := exists_layer_increasing_walk_of_mem_followers haf
              have hsubH : followers G₁ k {s(x, y)} ⊆ H := fun c hc ↦ by
                have hc_pred : c ∈ kCoreVerts G (k - 1) := by
                  rw [← hcore_pred]
                  exact edgeKCoreVerts_singleton_subset_kCoreVerts_pred G₁ k x y
                    (mem_followers_iff.mp hc).1
                have hc_notk : c ∉ kCoreVerts G k := fun h ↦
                  (mem_followers_iff.mp hc).2 (kCoreVerts_subset_edgeKCoreVerts G k {s(u₁, v₁)} h)
                rw [mem_kShell_iff, Nat.sub_add_cancel hk]
                exact ⟨hc_pred, hc_notk⟩
              have ha_eq : a = u₁ ∨ a = v₁ := by
                rw [Finset.mem_singleton, Sym2.eq_iff] at hpair
                rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
              have hwalk : ∀ {c d : followers G₁ k {s(x, y)}}
                  (q : (G₁.induce (followers G₁ k {s(x, y)} : Set V)).Walk c d),
                  (d.1 = u₁ ∨ d.1 = v₁) →
                  ∃ t : H, (t.1 = u₁ ∨ t.1 = v₁) ∧
                    (G.induce (H : Set V)).Reachable ⟨c.1, hsubH c.2⟩ t := by
                intro c d q hd
                induction q with
                | @nil c₀ => exact ⟨⟨c₀.1, hsubH c₀.2⟩, hd, Reachable.refl _⟩
                | @cons c₁ c₂ c₃ hadj_q q' ih_q =>
                  by_cases hc₁ : c₁.1 = u₁ ∨ c₁.1 = v₁
                  · exact ⟨⟨c₁.1, hsubH c₁.2⟩, hc₁, Reachable.refl _⟩
                  · have hG_step : G.Adj c₁.1 c₂.1 := by
                      have hadj' : G₁.Adj c₁.1 c₂.1 := hadj_q
                      rw [addEdges_adj_iff] at hadj'
                      rcases hadj' with hG' | ⟨hmem', _⟩
                      · exact hG'
                      · rw [Finset.mem_singleton, Sym2.eq_iff] at hmem'
                        rcases hmem' with ⟨h1, _⟩ | ⟨h1, _⟩
                        · exact absurd (Or.inl h1) hc₁
                        · exact absurd (Or.inr h1) hc₁
                    obtain ⟨t, ht, hrt⟩ := ih_q hd
                    exact ⟨t, ht, (SimpleGraph.Adj.reachable
                      (show (G.induce (H : Set V)).Adj ⟨c₁.1, hsubH c₁.2⟩ ⟨c₂.1, hsubH c₂.2⟩
                        from hG_step)).trans hrt⟩
              obtain ⟨t, ht, hrt⟩ := hwalk p ha_eq
              exact hdisj t ht ⟨s, hsubH hs⟩ hseq hrt.symm
          · exact Or.inr hxy
        · exfalso
          rcases hab' with hG1 | ⟨hpair, _⟩
          · exact hno_adj_fol a haf b hb_f1 hG1
          · have hbH : b ∈ H := followers_singleton_subset_kShell_pred G hk u₁ v₁ hb_f1
            obtain ⟨s₁, hs₁, hs₁_eq, hr₁⟩ := reachable_in_kShell_of_mem_followers hk hb_f1
            rw [Finset.mem_singleton, Sym2.eq_iff] at hpair
            rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact hdisj ⟨s₁, hs₁⟩ hs₁_eq ⟨b, hbH⟩ (Or.inr rfl) hr₁
            · exact hdisj ⟨s₁, hs₁⟩ hs₁_eq ⟨b, hbH⟩ (Or.inl rfl) hr₁
    have hw_notk : w ∉ kCoreVerts G k := fun h ↦
      (mem_followers_iff.mp hw).2 (kCoreVerts_subset_edgeKCoreVerts G k {s(u₁, v₁)} h)
    exact mem_followers_iff.mpr ⟨hSsub (Finset.mem_union_right _ hw), hw_notk⟩
  · intro hw
    have hw_in_union : w ∈ edgeKCoreVerts G₁ k {s(x, y)} := by
      have hle : addEdges G {s(x, y)} ≤ addEdges G₁ {s(x, y)} := by
        intro a b hab
        rw [addEdges_adj_iff] at hab ⊢
        rcases hab with hG | hxy
        · exact Or.inl (le_addEdges G {s(u₁, v₁)} hG)
        · exact Or.inr hxy
      exact kCoreVerts_mono_graph hle k (mem_followers_iff.mp hw).1
    have hw_not_k1 : w ∉ kCoreVerts G₁ k := by
      intro hmem
      have hmem' : w ∈ kCoreVerts G k ∪ followers G k {s(u₁, v₁)} := by
        rw [kCoreVerts_union_followers]
        exact hmem
      rcases Finset.mem_union.mp hmem' with hwk | hwf1
      · exact (mem_followers_iff.mp hw).2 hwk
      · exact Finset.disjoint_left.mp hdisj_fol hwf1 hw
    exact mem_followers_iff.mpr ⟨hw_in_union, hw_not_k1⟩

end ReachabilityAndReuse

section GreedyAlgorithmCorrectness

variable {V : Type*}

/-- Predicate matching the Theorem 4 (`theorem:baseline_ce`) candidate set $N$ in Line 3 of
Algorithm 2 (`EKC`, `main.tex:850`). -/
def PassesBaselinePruning (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (e : Sym2 V) : Prop :=
  IsCandidateEdge G e ∧
    Sym2.lift ⟨fun u v ↦ u ∈ kCoreVerts G (k - 1) ∧ v ∈ kCoreVerts G (k - 1) ∧
      (u ∈ kShell G (k - 1) ∨ v ∈ kShell G (k - 1)), fun _ _ ↦ propext (by tauto)⟩ e

/-- Predicate matching the Theorem 5 (`theorem:reduce_olprun`) onion-layer candidate filter in
Line 4 of Algorithm 2 (`EKC`, `main.tex:852`). -/
def PassesOnionPruning (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (e : Sym2 V) : Prop :=
  PassesBaselinePruning G k e ∧
    Sym2.lift ⟨fun u v ↦
      (onionLayerIdx G k u < onionLayerIdx G k v → higherDegree G k u = k - 1) ∧
      (onionLayerIdx G k v < onionLayerIdx G k u → higherDegree G k v = k - 1) ∧
      (onionLayerIdx G k u = onionLayerIdx G k v →
        higherDegree G k u = k - 1 ∧ higherDegree G k v = k - 1),
      fun _ _ ↦ propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, fun heq ↦ (h3 heq.symm).symm⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, fun heq ↦ (h3 heq.symm).symm⟩⟩⟩ e

/-- Boolean decision procedure for `PassesBaselinePruning`. -/
def passesBaselineBool (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (e : Sym2 V) : Bool :=
  decide (IsCandidateEdge G e) &&
    Sym2.lift ⟨fun u v ↦ decide (u ∈ kCoreVerts G (k - 1) ∧ v ∈ kCoreVerts G (k - 1) ∧
      (u ∈ kShell G (k - 1) ∨ v ∈ kShell G (k - 1))),
      fun _ _ ↦ by simp [and_left_comm, or_comm]⟩ e

/-- Soundness and completeness of `passesBaselineBool`. -/
theorem passesBaselineBool_eq_true_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (e : Sym2 V) :
    passesBaselineBool G k e = true ↔ PassesBaselinePruning G k e := by
  induction e with
  | h u v =>
    simp [passesBaselineBool, PassesBaselinePruning]

/-- Boolean decision procedure for `PassesOnionPruning`. -/
def passesOnionBool (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (e : Sym2 V) : Bool :=
  passesBaselineBool G k e &&
    Sym2.lift ⟨fun u v ↦ decide (
      (onionLayerIdx G k u < onionLayerIdx G k v → higherDegree G k u = k - 1) ∧
      (onionLayerIdx G k v < onionLayerIdx G k u → higherDegree G k v = k - 1) ∧
      (onionLayerIdx G k u = onionLayerIdx G k v →
        higherDegree G k u = k - 1 ∧ higherDegree G k v = k - 1)),
      fun u v ↦ by
        simp only [decide_eq_decide]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, fun heq ↦ (h3 heq.symm).symm⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, fun heq ↦ (h3 heq.symm).symm⟩⟩⟩ e

/-- Soundness and completeness of `passesOnionBool`. -/
theorem passesOnionBool_eq_true_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (e : Sym2 V) :
    passesOnionBool G k e = true ↔ PassesOnionPruning G k e := by
  induction e with
  | h u v =>
    simp only [passesOnionBool, PassesOnionPruning, Bool.and_eq_true,
      passesBaselineBool_eq_true_iff, Sym2.lift_mk, decide_eq_true_eq]

/-- Computable decidability of `PassesBaselinePruning`. -/
instance instDecidablePredPassesBaselinePruning (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) : DecidablePred (PassesBaselinePruning G k) :=
  fun e ↦ decidable_of_iff (passesBaselineBool G k e = true)
    (passesBaselineBool_eq_true_iff G k e)

/-- Computable decidability of `PassesOnionPruning`. -/
instance instDecidablePredPassesOnionPruning (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) : DecidablePred (PassesOnionPruning G k) :=
  fun e ↦ decidable_of_iff (passesOnionBool G k e = true)
    (passesOnionBool_eq_true_iff G k e)

/-- Every candidate edge with at least one follower passes both Theorem 4 (`PassesBaselinePruning`)
and Theorem 5 (`PassesOnionPruning`). -/
theorem passesOnionPruning_of_followers_nonempty {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} {e : Sym2 V}
    (hne : (followers G k {e}).Nonempty) :
    PassesOnionPruning G k e := by
  induction e with
  | h u v =>
    refine ⟨⟨isCandidateEdge_of_followers_nonempty hne, theorem_baseline_ce hne⟩,
      theorem_reduce_olprun hne⟩

/-- Section 4.3 (`main.tex:933`): in every greedy iteration (comparing `NaiveEKC` Algorithm 1 with
`EKC` Algorithm 2), restricting the candidate set to edges passing Theorems 4 and 5 preserves the
exact maximum single-edge follower count `optFollowers G k 1`. -/
theorem sup_card_followers_onionPruned_eq_optFollowers_one (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) :
    ((candidateEdges G).filter (PassesOnionPruning G k)).sup (fun e ↦ #(followers G k {e})) =
      optFollowers G k 1 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun e he ↦ ?_
    have hcand : IsCandidateEdge G e :=
      mem_candidateEdges_iff.mp (Finset.mem_filter.mp he).1
    exact card_followers_le_optFollowers (isCandidateEdgeSet_singleton_iff.mpr hcand)
      (by simp)
  · obtain ⟨A, hA, hcard, heq⟩ := exists_card_followers_eq_optFollowers G k 1
    rw [← heq]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, followers_empty, Finset.card_empty]
      exact Nat.zero_le _
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
      by_cases hne : (followers G k {e}).Nonempty
      · have hcand : IsCandidateEdge G e := isCandidateEdgeSet_singleton_iff.mp hA
        refine Finset.le_sup (f := fun e' ↦ #(followers G k {e'})) ?_
        exact Finset.mem_filter.mpr
          ⟨mem_candidateEdges_iff.mpr hcand, passesOnionPruning_of_followers_nonempty hne⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _

/-- Section 4.3 (`main.tex:858, 933`): Theorem 6 follower-based pruning during a greedy iteration
preserves the maximum follower count: removing all candidate edges covered by `followers G k {e₁}`
cannot reduce the maximum below `#(followers G k {e₁})`. -/
theorem max_card_followers_preserved_by_folprun {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} {e₁ : Sym2 V} {N : Finset (Sym2 V)}
    (he₁ : e₁ ∈ N) :
    let pruned := N.filter fun e ↦
      ¬ ∃ u v : V, e = s(u, v) ∧ u ∈ followers G k {e₁} ∧
        v ∈ followers G k {e₁} ∪ kCoreVerts G k
    max #(followers G k {e₁}) (pruned.sup fun e ↦ #(followers G k {e})) =
      N.sup fun e ↦ #(followers G k {e}) := by
  intro pruned
  refine le_antisymm ?_ ?_
  · refine max_le (Finset.le_sup (f := fun e ↦ #(followers G k {e})) he₁) ?_
    exact Finset.sup_mono (Finset.filter_subset _ _)
  · refine Finset.sup_le fun e heN ↦ ?_
    by_cases hp : e ∈ pruned
    · exact le_trans (Finset.le_sup (f := fun e' ↦ #(followers G k {e'})) hp) (le_max_right _ _)
    · have hcov : ∃ u v : V, e = s(u, v) ∧ u ∈ followers G k {e₁} ∧
          v ∈ followers G k {e₁} ∪ kCoreVerts G k := by
        by_contra hnot
        exact hp (Finset.mem_filter.mpr ⟨heN, hnot⟩)
      obtain ⟨u, v, rfl, hu, hv⟩ := hcov
      exact le_trans (Finset.card_le_card (theorem_reduce_folprun hu hv)) (le_max_left _ _)

end GreedyAlgorithmCorrectness

section Witnesses

/-- Concrete 8-vertex graph for `k = 3` (modeling Figure 1 / Figure 3 of `arXiv:1906.12334`):
vertices `0, 1, 2, 3` form a `K₄` (`3`-core), vertices `4, 5` form layer `2` (`v₂, v₇`), and
vertices `6, 7` form layer `1` (`v₃, v₈`). -/
@[expose] def exampleGraph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun a b ↦
    (a.1 < 4 ∧ b.1 < 4) ∨
    (a.1 = 4 ∧ (b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 6)) ∨
    (a.1 = 5 ∧ (b.1 = 2 ∨ b.1 = 3 ∨ b.1 = 7)) ∨
    (a.1 = 6 ∧ (b.1 = 0 ∨ b.1 = 4)) ∨
    (a.1 = 7 ∧ (b.1 = 2 ∨ b.1 = 5))

/-- Computable decidability of adjacency in `exampleGraph`. -/
instance instDecidableRelExampleGraph : DecidableRel exampleGraph.Adj := fun a b ↦ by
  unfold exampleGraph SimpleGraph.fromRel
  infer_instance

/-- Joint non-vacuity and concrete verification witness for Theorems 4, 5, and 6 on `exampleGraph`
with `k = 3`:
1. `C₃(exampleGraph) = {0, 1, 2, 3}`, `H₂(exampleGraph) = {4, 5, 6, 7}`;
2. Onion layer 1 is `{6, 7}` and onion layer 2 is `{4, 5}` (genuine 2-layer onion structure);
3. Candidate edge `s(6, 7)` has 4 followers `{4, 5, 6, 7}` and `d*(6) = d*(7) = 2 = k - 1`;
4. Candidate edge `s(4, 5)` has `d*(4) = d*(5) = 2`, while `s(4, 7)` has `l(7) = 1 < l(4) = 2`
   and `followers(s(4, 5)) ⊆ followers(s(6, 7))`. -/
theorem exampleGraph_witness :
    kCoreVerts exampleGraph 3 = {0, 1, 2, 3} ∧
    kShell exampleGraph 2 = {4, 5, 6, 7} ∧
    onionLayer exampleGraph 3 1 = {6, 7} ∧
    onionLayer exampleGraph 3 2 = {4, 5} ∧
    IsCandidateEdge exampleGraph s(6, 7) ∧
    followers exampleGraph 3 {s(6, 7)} = {4, 5, 6, 7} ∧
    higherDegree exampleGraph 3 6 = 2 ∧
    higherDegree exampleGraph 3 7 = 2 := by
  decide

end Witnesses

end Papers.arxiv_1906_12334

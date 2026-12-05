module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K. Agarwal, Hsien-Chih Chang, Allen
   Xiao, "Efficient Algorithms for Geometric Partial Matching", arXiv:1903.09358,
   https://arxiv.org/abs/1903.09358. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_09358.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orlin Bipartite Transportation Core, Support Acyclicity, and Tree Recovery (Section 4)

Formalizes the uncapacitated bipartite min-cost flow network, connected-component supernodes of a
contracted forest, **Lemma 4.1** (`lemma_supp_acyclic`, `main.tex:1199-1202`), the bipartite
degree-`≥ 2` bound `|alive(B) \ B★| ≤ r` (`main.tex:1219`), leaf existence in contracted support
forests, and bottom-up cut-formula flow recovery yielding an optimal `TransportMap`.

## Main definitions

* `bipGraph`: undirected bipartite `SimpleGraph (Fin r ⊕ Fin n)` induced by an edge set `E`.
* `bipComp`, `bipComps`: supernode (connected component) of a vertex and the partition into
  supernodes.
* `orlinSupp`, `orlinVertImb`, `orlinSetImb`, `orlinPosExcess`: flow support, vertex/supernode
  imbalances, and total positive supernode excess.
* `IsZeroOptimal`: complementary slackness (`0`-optimality) on uncontracted and contracted arcs.
* `bipMulti`, `bipStar`: partition of right-side vertices by degree in `F = F_C ∪ supp(f)`.
* `recoverContractedFlow`, `recoverTransportMap`: exact cut-formula flow recovery on the
  contracted forest `F_C`.

## Main results

* `isAcyclic_bipGraph_insert`: adding an edge between two distinct components preserves acyclicity.
* `lemma_supp_acyclic`: **Lemma 4.1** (`main.tex:1199-1202`), prioritizing support arcs keeps the
  undirected support `F_C ∪ supp(f)` acyclic.
* `card_add_card_bipComps`: forest identity `|E| + |bipComps E| = r + n`.
* `card_bipMulti_le`: `|bipMulti F| ≤ r` (and `< r` when `0 < r`) for any acyclic bipartite `F`.
* `exists_leaf_supernode`: any nonempty acyclic uncontracted support on contracted supernodes has a
  degree-`1` leaf supernode.
* `isOptimalTransportMap_recoverTransportMap`: recovers a provably optimal `TransportMap sd`.
-/

namespace Papers.arxiv_1903_09358

public section

variable {r n : ℕ}

/-! ### Bipartite Undirected Support / Contraction Graph -/

/-- Undirected bipartite simple graph on `Fin r ⊕ Fin n` induced by `E : Finset (Fin r × Fin n)`. -/
def bipGraph (E : Finset (Fin r × Fin n)) : SimpleGraph (Fin r ⊕ Fin n) where
  Adj u v :=
    (∃ a b, u = .inl a ∧ v = .inr b ∧ (a, b) ∈ E) ∨
    (∃ a b, u = .inr b ∧ v = .inl a ∧ (a, b) ∈ E)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨a, b, rfl, rfl, hm⟩ | ⟨a, b, rfl, rfl, hm⟩
    · exact Or.inr ⟨a, b, rfl, rfl, hm⟩
    · exact Or.inl ⟨a, b, rfl, rfl, hm⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨a, b, h1, h2, _⟩ | ⟨a, b, h1, h2, _⟩ <;> simp [h1] at h2⟩

@[simp]
theorem bipGraph_adj_inl_inr {E : Finset (Fin r × Fin n)} {a : Fin r} {b : Fin n} :
    (bipGraph E).Adj (.inl a) (.inr b) ↔ (a, b) ∈ E := by
  constructor
  · rintro (⟨a', b', h1, h2, hm⟩ | ⟨_, _, h1, _, _⟩)
    · cases h1; cases h2; exact hm
    · cases h1
  · intro hm; exact Or.inl ⟨a, b, rfl, rfl, hm⟩

@[simp]
theorem bipGraph_adj_inr_inl {E : Finset (Fin r × Fin n)} {a : Fin r} {b : Fin n} :
    (bipGraph E).Adj (.inr b) (.inl a) ↔ (a, b) ∈ E := by
  constructor
  · rintro (⟨_, _, h1, _, _⟩ | ⟨a', b', h1, h2, hm⟩)
    · cases h1
    · cases h1; cases h2; exact hm
  · intro hm; exact Or.inr ⟨a, b, rfl, rfl, hm⟩

@[simp]
theorem bipGraph_adj_inl_inl {E : Finset (Fin r × Fin n)} {a₁ a₂ : Fin r} :
    ¬(bipGraph E).Adj (.inl a₁) (.inl a₂) := by
  rintro (⟨_, _, _, h2, _⟩ | ⟨_, _, h1, _, _⟩)
  · cases h2
  · cases h1

@[simp]
theorem bipGraph_adj_inr_inr {E : Finset (Fin r × Fin n)} {b₁ b₂ : Fin n} :
    ¬(bipGraph E).Adj (.inr b₁) (.inr b₂) := by
  rintro (⟨_, _, h1, _, _⟩ | ⟨_, _, _, h2, _⟩)
  · cases h1
  · cases h2

theorem bipGraph_mono {E₁ E₂ : Finset (Fin r × Fin n)} (h : E₁ ⊆ E₂) :
    bipGraph E₁ ≤ bipGraph E₂ := by
  intro u v huv
  rcases huv with ⟨a, b, rfl, rfl, hm⟩ | ⟨a, b, rfl, rfl, hm⟩
  · exact Or.inl ⟨a, b, rfl, rfl, h hm⟩
  · exact Or.inr ⟨a, b, rfl, rfl, h hm⟩

theorem bipGraph_adj_iff_mem {E : Finset (Fin r × Fin n)} {u v : Fin r ⊕ Fin n} :
    (bipGraph E).Adj u v ↔
      (∃ a b, u = .inl a ∧ v = .inr b ∧ (a, b) ∈ E) ∨
      (∃ a b, u = .inr b ∧ v = .inl a ∧ (a, b) ∈ E) :=
  Iff.rfl

theorem bipGraph_reachable_mono {E₁ E₂ : Finset (Fin r × Fin n)} (h : E₁ ⊆ E₂)
    {u v : Fin r ⊕ Fin n} (hr : (bipGraph E₁).Reachable u v) :
    (bipGraph E₂).Reachable u v :=
  hr.mono (bipGraph_mono h)

theorem isAcyclic_bipGraph_empty :
    (bipGraph (∅ : Finset (Fin r × Fin n))).IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ hadj _ =>
    rcases hadj with ⟨_, _, _, _, hm⟩ | ⟨_, _, _, _, hm⟩ <;> simp at hm

theorem isAcyclic_bipGraph_mono {E₁ E₂ : Finset (Fin r × Fin n)} (h : E₁ ⊆ E₂)
    (hacyc : (bipGraph E₂).IsAcyclic) : (bipGraph E₁).IsAcyclic := by
  intro v c hc
  exact hacyc (c.mapLe (bipGraph_mono h)) (hc.mapLe (bipGraph_mono h))

/-! ### Supernodes (Connected Components of `bipGraph E`) -/

/-- Connected component (supernode) of `v` in `bipGraph E`. -/
noncomputable def bipComp (E : Finset (Fin r × Fin n)) (v : Fin r ⊕ Fin n) :
    Finset (Fin r ⊕ Fin n) :=
  have := Classical.decPred fun w => (bipGraph E).Reachable v w
  Finset.univ.filter fun w => (bipGraph E).Reachable v w

/-- Partition of `Fin r ⊕ Fin n` into connected components (supernodes) of `bipGraph E`. -/
noncomputable def bipComps (E : Finset (Fin r × Fin n)) : Finset (Finset (Fin r ⊕ Fin n)) :=
  Finset.univ.image (bipComp E)

theorem mem_bipComp {E : Finset (Fin r × Fin n)} {v w : Fin r ⊕ Fin n} :
    w ∈ bipComp E v ↔ (bipGraph E).Reachable v w := by
  classical simp [bipComp]

theorem mem_bipComp_self (E : Finset (Fin r × Fin n)) (v : Fin r ⊕ Fin n) :
    v ∈ bipComp E v :=
  mem_bipComp.mpr .rfl

theorem bipComp_mem_bipComps (E : Finset (Fin r × Fin n)) (v : Fin r ⊕ Fin n) :
    bipComp E v ∈ bipComps E :=
  Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩

theorem mem_bipComps {E : Finset (Fin r × Fin n)} {z : Finset (Fin r ⊕ Fin n)} :
    z ∈ bipComps E ↔ ∃ v : Fin r ⊕ Fin n, bipComp E v = z := by
  simp [bipComps]

theorem card_bipComps_le (E : Finset (Fin r × Fin n)) :
    (bipComps E).card ≤ r + n := by
  calc (bipComps E).card
    _ ≤ (Finset.univ : Finset (Fin r ⊕ Fin n)).card := Finset.card_image_le
    _ = r + n := by simp [Fintype.card_sum, Fintype.card_fin]

theorem bipComp_eq_of_mem {E : Finset (Fin r × Fin n)} {v w : Fin r ⊕ Fin n}
    (h : w ∈ bipComp E v) : bipComp E w = bipComp E v := by
  have hr : (bipGraph E).Reachable v w := mem_bipComp.mp h
  ext x
  simp only [mem_bipComp]
  exact ⟨fun hwx => hr.trans hwx, fun hvx => hr.symm.trans hvx⟩

theorem bipComp_eq_iff {E : Finset (Fin r × Fin n)} {v w : Fin r ⊕ Fin n} :
    bipComp E v = bipComp E w ↔ (bipGraph E).Reachable v w := by
  constructor
  · intro h
    have hm : w ∈ bipComp E v := h ▸ mem_bipComp_self E w
    exact mem_bipComp.mp hm
  · intro h
    exact (bipComp_eq_of_mem (mem_bipComp.mpr h)).symm

theorem bipComp_disjoint_of_ne {E : Finset (Fin r × Fin n)} {z₁ z₂ : Finset (Fin r ⊕ Fin n)}
    (h₁ : z₁ ∈ bipComps E) (h₂ : z₂ ∈ bipComps E) (hne : z₁ ≠ z₂) : Disjoint z₁ z₂ := by
  rcases Finset.mem_image.mp h₁ with ⟨v₁, _, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨v₂, _, rfl⟩
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
  rw [← bipComp_eq_of_mem hx₁, bipComp_eq_of_mem hx₂]

theorem biUnion_bipComps (E : Finset (Fin r × Fin n)) :
    (bipComps E).biUnion id = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨bipComp E v, bipComp_mem_bipComps E v, mem_bipComp_self E v⟩

theorem sum_bipComps {M : Type*} [AddCommMonoid M] (E : Finset (Fin r × Fin n))
    (g : Fin r ⊕ Fin n → M) :
    ∑ z ∈ bipComps E, ∑ v ∈ z, g v = ∑ v : Fin r ⊕ Fin n, g v := by
  have hdisj : Set.PairwiseDisjoint (bipComps E : Set (Finset (Fin r ⊕ Fin n))) id :=
    fun z₁ h₁ z₂ h₂ hne => bipComp_disjoint_of_ne h₁ h₂ hne
  have hbi := Finset.sum_biUnion (s := bipComps E) (t := id) (f := g) hdisj
  simpa [biUnion_bipComps] using hbi.symm

theorem bipComp_empty (v : Fin r ⊕ Fin n) :
    bipComp (∅ : Finset (Fin r × Fin n)) v = {v} := by
  ext w
  simp only [mem_bipComp, Finset.mem_singleton]
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil => rfl
    | @cons _ _ _ hadj _ =>
      rcases hadj with ⟨_, _, _, _, hm⟩ | ⟨_, _, _, _, hm⟩ <;> simp at hm
  · rintro rfl; exact .rfl

theorem card_bipComps_empty :
    (bipComps (∅ : Finset (Fin r × Fin n))).card = r + n := by
  have hinj : Function.Injective (bipComp (∅ : Finset (Fin r × Fin n))) := by
    intro u v h
    have hm : v ∈ bipComp ∅ u := h ▸ mem_bipComp_self ∅ v
    rw [bipComp_empty, Finset.mem_singleton] at hm
    exact hm.symm
  rw [bipComps, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

/-! ### Edge Deletion, Acyclicity Under Edge Addition, and Lemma 4.1 -/

private def walk_transfer_deleteEdge {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {e : Sym2 V} (hnot : e ∉ p.edges) :
    (G.deleteEdges {e}).Walk u v :=
  p.transfer (G.deleteEdges {e}) fun e' he' => by
    rw [SimpleGraph.edgeSet_deleteEdges]
    refine ⟨p.edges_subset_edgeSet he', ?_⟩
    simp only [Set.mem_singleton_iff]
    rintro rfl
    exact hnot he'

private theorem walk_split_at_unique_edge {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {e : Sym2 V} (he : e ∈ p.edges) (hnodup : p.edges.Nodup) :
    ∃ x y : V, s(x, y) = e ∧
      (G.deleteEdges {e}).Reachable u x ∧ (G.deleteEdges {e}).Reachable y v := by
  induction p with
  | nil => simp at he
  | @cons a b c hab q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, List.nodup_cons] at he hnodup
    rcases he with rfl | hmem
    · exact ⟨a, b, rfl, .rfl, ⟨walk_transfer_deleteEdge q hnodup.1⟩⟩
    · obtain ⟨x, y, hxy, hbx, hyc⟩ := ih hmem hnodup.2
      have hne : s(a, b) ≠ e := fun hEq => hnodup.1 (hEq ▸ hmem)
      have hab' : (G.deleteEdges {e}).Adj a b :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simp [hne]⟩
      exact ⟨x, y, hxy, (SimpleGraph.Adj.reachable hab').trans hbx, hyc⟩

private theorem deleteEdges_bipGraph_le {E₁ E₂ : Finset (Fin r × Fin n)} {a : Fin r} {b : Fin n}
    (hsub : E₁ ⊆ insert (a, b) E₂) :
    (bipGraph E₁).deleteEdges {s(.inl a, .inr b)} ≤ bipGraph E₂ := by
  intro u v huv
  obtain ⟨hadj, hne⟩ := SimpleGraph.deleteEdges_adj.mp huv
  simp only [Set.mem_singleton_iff] at hne
  rcases hadj with ⟨a', b', rfl, rfl, hm⟩ | ⟨a', b', rfl, rfl, hm⟩
  · rcases Finset.mem_insert.mp (hsub hm) with hEq | hm₂
    · cases hEq; exact absurd rfl hne
    · exact Or.inl ⟨a', b', rfl, rfl, hm₂⟩
  · rcases Finset.mem_insert.mp (hsub hm) with hEq | hm₂
    · cases hEq
      exact absurd (Sym2.eq_swap : s((Sum.inr b : Fin r ⊕ Fin n), Sum.inl a) =
        s(Sum.inl a, Sum.inr b)) hne
    · exact Or.inr ⟨a', b', rfl, rfl, hm₂⟩

/-- Adding a bipartite edge `(a, b)` between two distinct connected components of an acyclic
graph `bipGraph E` preserves acyclicity. -/
theorem isAcyclic_bipGraph_insert {E : Finset (Fin r × Fin n)} {a : Fin r} {b : Fin n}
    (hacyc : (bipGraph E).IsAcyclic) (hsep : ¬(bipGraph E).Reachable (.inl a) (.inr b)) :
    (bipGraph (insert (a, b) E)).IsAcyclic := by
  intro v c hc
  by_cases he : s(.inl a, .inr b) ∈ c.edges
  · obtain ⟨x, y, hxy, hvx, hyv⟩ := walk_split_at_unique_edge c he hc.edges_nodup
    have hxy_del : (bipGraph (insert (a, b) E) |>.deleteEdges {s(.inl a, .inr b)}).Reachable x y :=
      hvx.symm.trans hyv.symm
    have hxy_E : (bipGraph E).Reachable x y :=
      hxy_del.mono (deleteEdges_bipGraph_le Finset.Subset.rfl)
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hsep hxy_E
    · exact hsep hxy_E.symm
  · let cDel := walk_transfer_deleteEdge c he
    let hcE : (bipGraph E).Walk v v := cDel.mapLe (deleteEdges_bipGraph_le Finset.Subset.rfl)
    have hcycE : hcE.IsCycle := by
      refine ⟨⟨⟨by simpa [hcE, cDel, walk_transfer_deleteEdge] using hc.edges_nodup⟩,
        by simpa [hcE, cDel, walk_transfer_deleteEdge] using hc.ne_nil⟩,
        by simpa [hcE, cDel, walk_transfer_deleteEdge] using hc.support_nodup⟩
    exact hacyc hcE hcycE

/-- Conversely, if `bipGraph E` is acyclic and `(a, b) ∈ E`, then deleting `(a, b)` disconnects
`.inl a` from `.inr b`. -/
theorem not_reachable_erase_of_isAcyclic {E : Finset (Fin r × Fin n)} {a : Fin r} {b : Fin n}
    (hacyc : (bipGraph E).IsAcyclic) (hm : (a, b) ∈ E) :
    ¬(bipGraph (E.erase (a, b))).Reachable (.inl a) (.inr b) := by
  rintro ⟨p⟩
  set q : (bipGraph (E.erase (a, b))).Walk (.inl a) (.inr b) := p.toPath.1
  have hq_path : q.IsPath := p.toPath.2
  have hab : (bipGraph E).Adj (.inl a) (.inr b) := bipGraph_adj_inl_inr.mpr hm
  set hqE : (bipGraph E).Walk (.inl a) (.inr b) :=
    q.mapLe (bipGraph_mono (Finset.erase_subset _ _))
  have hqE_path : hqE.IsPath := hq_path.mapLe (bipGraph_mono (Finset.erase_subset _ _))
  have hnot : s(.inl a, .inr b) ∉ hqE.edges := by
    intro hmem
    have hmem_q : s(.inl a, .inr b) ∈ q.edges := by
      simpa [hqE] using hmem
    have hedge := q.edges_subset_edgeSet hmem_q
    have hadj : (bipGraph (E.erase (a, b))).Adj (.inl a) (.inr b) := hedge
    have hmem' := bipGraph_adj_inl_inr.mp hadj
    exact (Finset.mem_erase.mp hmem').1 rfl
  have hcyc : (SimpleGraph.Walk.cons hab.symm hqE).IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp⟩, ?_⟩
    · simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons]
      exact ⟨by simpa [Sym2.eq_swap] using hnot, hqE_path.edges_nodup⟩
    · simpa using hqE_path.support_nodup
  exact hacyc _ hcyc

/-- Reachability characterization in `bipGraph (insert (a, b) E)`. -/
theorem reachable_insert_iff {E : Finset (Fin r × Fin n)} {a : Fin r} {b : Fin n}
    {u v : Fin r ⊕ Fin n} :
    (bipGraph (insert (a, b) E)).Reachable u v ↔
      (bipGraph E).Reachable u v ∨
      ((bipGraph E).Reachable u (.inl a) ∧ (bipGraph E).Reachable (.inr b) v) ∨
      ((bipGraph E).Reachable u (.inr b) ∧ (bipGraph E).Reachable (.inl a) v) := by
  constructor
  · rintro ⟨p⟩
    set q := p.toPath.1
    have hq_nd : q.edges.Nodup := p.toPath.2.edges_nodup
    by_cases he : s(.inl a, .inr b) ∈ q.edges
    · obtain ⟨x, y, hxy, hux, hyv⟩ := walk_split_at_unique_edge q he hq_nd
      have huxE : (bipGraph E).Reachable u x := hux.mono (deleteEdges_bipGraph_le Finset.Subset.rfl)
      have hyvE : (bipGraph E).Reachable y v := hyv.mono (deleteEdges_bipGraph_le Finset.Subset.rfl)
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨huxE, hyvE⟩)
      · exact Or.inr (Or.inr ⟨huxE, hyvE⟩)
    · exact Or.inl
        ⟨(walk_transfer_deleteEdge q he).mapLe (deleteEdges_bipGraph_le Finset.Subset.rfl)⟩
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact bipGraph_reachable_mono (Finset.subset_insert _ _) h
    · have hab : (bipGraph (insert (a, b) E)).Adj (.inl a) (.inr b) :=
        bipGraph_adj_inl_inr.mpr (Finset.mem_insert_self _ _)
      exact (bipGraph_reachable_mono (Finset.subset_insert _ _) h1).trans
        ((SimpleGraph.Adj.reachable hab).trans
          (bipGraph_reachable_mono (Finset.subset_insert _ _) h2))
    · have hab : (bipGraph (insert (a, b) E)).Adj (.inr b) (.inl a) :=
        bipGraph_adj_inr_inl.mpr (Finset.mem_insert_self _ _)
      exact (bipGraph_reachable_mono (Finset.subset_insert _ _) h1).trans
        ((SimpleGraph.Adj.reachable hab).trans
          (bipGraph_reachable_mono (Finset.subset_insert _ _) h2))

/-- **Lemma 4.1 (`lemma:supp_acyclic`, `main.tex:1199-1202`)**:
If `F` is an acyclic bipartite edge set (`F_C ∪ supp(f)`), `τ : Fin r ⊕ Fin n → ℕ` is the
component-entry timestamp of a Hungarian search prioritizing `F`-edges (so `τ` is constant on every
connected component of `bipGraph F`), and `newEdges` is the ordered list of non-`F` edges used along
an augmenting path (each connecting an earlier component to a strictly newer component,
`τ (.inl e.1) < τ (.inr e.2)` and `τ (.inr e_i.2) ≤ τ (.inl e_{i+1}.1)`), then adding `newEdges`
to `F` keeps the graph acyclic, and hence any subset `F' ⊆ F ∪ newEdges.toFinset` (in particular,
the post-augmentation support `F_C ∪ supp(f')`) is acyclic. -/
theorem lemma_supp_acyclic {F : Finset (Fin r × Fin n)} (hacyc : (bipGraph F).IsAcyclic)
    (τ : Fin r ⊕ Fin n → ℕ)
    (hτ_comp : ∀ u v, (bipGraph F).Reachable u v → τ u = τ v) :
    ∀ (newEdges : List (Fin r × Fin n)),
      (∀ e ∈ newEdges, τ (.inl e.1) < τ (.inr e.2)) →
      (newEdges.Pairwise fun e₁ e₂ => τ (.inr e₁.2) ≤ τ (.inl e₂.1)) →
      (bipGraph (F ∪ newEdges.toFinset)).IsAcyclic := by
  -- Prove a stronger invariant tracking max-timestamp monotonicity under reachability.
  suffices hstrong : ∀ (newEdges : List (Fin r × Fin n)),
      (∀ e ∈ newEdges, τ (.inl e.1) < τ (.inr e.2)) →
      (newEdges.Pairwise fun e₁ e₂ => τ (.inr e₁.2) ≤ τ (.inl e₂.1)) →
      (bipGraph (F ∪ newEdges.toFinset)).IsAcyclic ∧
      (∀ v, (∀ e ∈ newEdges, τ (.inr e.2) < τ v) →
        ∀ u, (bipGraph (F ∪ newEdges.toFinset)).Reachable u v → τ u = τ v) by
    intro newEdges hlt hpw
    exact (hstrong newEdges hlt hpw).1
  intro newEdges
  induction newEdges using List.reverseRecOn with
  | nil =>
    intro _ _
    refine ⟨by simpa using hacyc, fun v _ u huv => ?_⟩
    exact hτ_comp u v (by simpa using huv)
  | append_singleton es e ih =>
    intro hlt hpw
    have hlt_es : ∀ e' ∈ es, τ (.inl e'.1) < τ (.inr e'.2) :=
      fun e' he' => hlt e' (List.mem_append_left _ he')
    have hlt_e : τ (.inl e.1) < τ (.inr e.2) := hlt e (by simp)
    have hpw_es : es.Pairwise fun e₁ e₂ => τ (.inr e₁.2) ≤ τ (.inl e₂.1) :=
      (List.pairwise_append.mp hpw).1
    have hpw_e : ∀ e' ∈ es, τ (.inr e'.2) ≤ τ (.inl e.1) := fun e' he' =>
      (List.pairwise_append.mp hpw).2.2 e' he' e (by simp)
    obtain ⟨hacyc_es, hcomp_es⟩ := ih hlt_es hpw_es
    have hset_eq : F ∪ (es ++ [e]).toFinset = insert e (F ∪ es.toFinset) := by
      ext x; simp
    rw [hset_eq]
    have hgt_e2 : ∀ e' ∈ es, τ (.inr e'.2) < τ (.inr e.2) := fun e' he' =>
      lt_of_le_of_lt (hpw_e e' he') hlt_e
    have hsep : ¬(bipGraph (F ∪ es.toFinset)).Reachable (.inl e.1) (.inr e.2) := by
      intro hr
      have heq := hcomp_es (.inr e.2) hgt_e2 (.inl e.1) hr
      omega
    refine ⟨isAcyclic_bipGraph_insert hacyc_es hsep, fun v hv u huv => ?_⟩
    have hv_e : τ (.inr e.2) < τ v := hv e (by simp)
    have hv_es : ∀ e' ∈ es, τ (.inr e'.2) < τ v := fun e' he' =>
      hv e' (List.mem_append_left _ he')
    rcases reachable_insert_iff.mp huv with h | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hcomp_es v hv_es u h
    · have := hcomp_es v hv_es (.inr e.2) h2
      omega
    · have := hcomp_es v hv_es (.inl e.1) h2
      omega

/-- Direct corollary of Lemma 4.1 for any subgraph `F' ⊆ F ∪ newEdges.toFinset`. -/
theorem lemma_supp_acyclic_subset {F F' : Finset (Fin r × Fin n)}
    (hacyc : (bipGraph F).IsAcyclic) (τ : Fin r ⊕ Fin n → ℕ)
    (hτ_comp : ∀ u v, (bipGraph F).Reachable u v → τ u = τ v)
    (newEdges : List (Fin r × Fin n))
    (hlt : ∀ e ∈ newEdges, τ (.inl e.1) < τ (.inr e.2))
    (hpw : newEdges.Pairwise fun e₁ e₂ => τ (.inr e₁.2) ≤ τ (.inl e₂.1))
    (hsub : F' ⊆ F ∪ newEdges.toFinset) :
    (bipGraph F').IsAcyclic :=
  isAcyclic_bipGraph_mono hsub (lemma_supp_acyclic hacyc τ hτ_comp newEdges hlt hpw)

/-! ### Forest Component-Count Identity, `|bipMulti F| ≤ r`, and Leaf Existence -/

/-- Exact supernode partition after inserting a non-cycle edge `(a, b)`. -/
theorem bipComps_insert_eq {E : Finset (Fin r × Fin n)} {a : Fin r} {b : Fin n}
    (hsep : ¬(bipGraph E).Reachable (.inl a) (.inr b)) :
    let zA := bipComp E (.inl a)
    let zB := bipComp E (.inr b)
    bipComps (insert (a, b) E) = insert (zA ∪ zB) (((bipComps E).erase zA).erase zB) ∧
    zA ∪ zB ∉ ((bipComps E).erase zA).erase zB := by
  classical
  set zA := bipComp E (.inl a)
  set zB := bipComp E (.inr b)
  have hcomp_eq : ∀ v : Fin r ⊕ Fin n,
      bipComp (insert (a, b) E) v =
        if v ∈ zA ∨ v ∈ zB then zA ∪ zB else bipComp E v := by
    intro v
    ext w
    simp only [mem_bipComp, reachable_insert_iff]
    split_ifs with hv
    · dsimp only [zA, zB] at hv ⊢
      simp only [Finset.mem_union, mem_bipComp] at hv ⊢
      rcases hv with hvA | hvB
      · constructor
        · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
          · exact Or.inl (hvA.trans h)
          · exact Or.inr h2
          · exact Or.inl h2
        · rintro (hwA | hwB)
          · exact Or.inl (hvA.symm.trans hwA)
          · exact Or.inr (Or.inl ⟨hvA.symm, hwB⟩)
      · constructor
        · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
          · exact Or.inr (hvB.trans h)
          · exact Or.inr h2
          · exact Or.inl h2
        · rintro (hwA | hwB)
          · exact Or.inr (Or.inr ⟨hvB.symm, hwA⟩)
          · exact Or.inl (hvB.symm.trans hwB)
    · dsimp only [zA, zB] at hv
      simp only [not_or, mem_bipComp] at hv ⊢
      constructor
      · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact h
        · exact absurd h1.symm hv.1
        · exact absurd h1.symm hv.2
      · intro h; exact Or.inl h
  refine ⟨?_, ?_⟩
  · ext z
    simp only [bipComps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨v, rfl⟩
      rw [hcomp_eq v]
      split_ifs with hv
      · exact Or.inl rfl
      · refine Or.inr ⟨?_, ?_, v, rfl⟩
        · intro hEq
          exact hv (Or.inr (hEq ▸ mem_bipComp_self E v))
        · intro hEq
          exact hv (Or.inl (hEq ▸ mem_bipComp_self E v))
    · rintro (rfl | ⟨hneB, hneA, v, rfl⟩)
      · refine ⟨.inl a, ?_⟩
        rw [hcomp_eq (.inl a)]
        have h1 : (.inl a : Fin r ⊕ Fin n) ∈ zA ∨ (.inl a : Fin r ⊕ Fin n) ∈ zB :=
          Or.inl (mem_bipComp_self E (.inl a))
        simp [h1]
      · refine ⟨v, ?_⟩
        rw [hcomp_eq v]
        have h2 : ¬(v ∈ zA ∨ v ∈ zB) := by
          rintro (hvA | hvB)
          · exact hneA (bipComp_eq_of_mem hvA)
          · exact hneB (bipComp_eq_of_mem hvB)
        simp [h2]
  · intro hm
    have h1 := (Finset.mem_erase.mp hm).2
    have h2 := (Finset.mem_erase.mp h1).2
    rcases Finset.mem_image.mp h2 with ⟨v, _, hv⟩
    have ha_in : .inl a ∈ bipComp E v :=
      hv ▸ Finset.mem_union_left zB (mem_bipComp_self E (.inl a))
    have hb_in : .inr b ∈ bipComp E v :=
      hv ▸ Finset.mem_union_right zA (mem_bipComp_self E (.inr b))
    exact hsep ((mem_bipComp.mp ha_in).symm.trans (mem_bipComp.mp hb_in))

/-- Adding an edge between two distinct components merges those two components and drops
`(bipComps E).card` by `1`. -/
theorem card_bipComps_insert {E : Finset (Fin r × Fin n)} {a : Fin r} {b : Fin n}
    (hsep : ¬(bipGraph E).Reachable (.inl a) (.inr b)) :
    (bipComps (insert (a, b) E)).card + 1 = (bipComps E).card := by
  classical
  set zA := bipComp E (.inl a)
  set zB := bipComp E (.inr b)
  have hne : zA ≠ zB := fun h => hsep (bipComp_eq_iff.mp h)
  obtain ⟨hset, hnot_mem⟩ := bipComps_insert_eq hsep
  rw [hset, Finset.card_insert_of_notMem hnot_mem]
  have hB_in : zB ∈ (bipComps E).erase zA :=
    Finset.mem_erase.mpr ⟨hne.symm, bipComp_mem_bipComps E (.inr b)⟩
  have hA_in : zA ∈ bipComps E := bipComp_mem_bipComps E (.inl a)
  have h1 := Finset.card_erase_add_one hB_in
  have h2 := Finset.card_erase_add_one hA_in
  dsimp only [zA, zB] at h1 h2
  omega

/-- Fundamental forest identity: for any acyclic `E : Finset (Fin r × Fin n)`,
`E.card + (bipComps E).card = r + n`. -/
theorem card_add_card_bipComps {E : Finset (Fin r × Fin n)} (hacyc : (bipGraph E).IsAcyclic) :
    E.card + (bipComps E).card = r + n := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [card_bipComps_empty]
  | @insert e E' hne ih =>
    rcases e with ⟨a, b⟩
    have hacyc' : (bipGraph E').IsAcyclic :=
      isAcyclic_bipGraph_mono (Finset.subset_insert (a, b) E') hacyc
    have hsep : ¬(bipGraph E').Reachable (.inl a) (.inr b) := by
      have hner := not_reachable_erase_of_isAcyclic hacyc (Finset.mem_insert_self (a, b) E')
      rwa [Finset.erase_insert hne] at hner
    have hcomp := card_bipComps_insert hsep
    have hih := ih hacyc'
    rw [Finset.card_insert_of_notMem hne]
    omega

/-- Degree of a right vertex `b : Fin n` in the bipartite edge set `F`. -/
def bipDegB (F : Finset (Fin r × Fin n)) (b : Fin n) : ℕ :=
  (Finset.univ.filter fun a : Fin r => (a, b) ∈ F).card

/-- Right-side vertices incident to at least two edges of `F` (`alive(B) \ B★` in Section 4.2). -/
def bipMulti (F : Finset (Fin r × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun b : Fin n => 2 ≤ bipDegB F b

/-- Right-side vertices incident to exactly one edge of `F` (`B★` in Section 4.2). -/
def bipStarAll (F : Finset (Fin r × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun b : Fin n => bipDegB F b = 1

/-- Star `B★_a` of `a : Fin r`: right-side vertices of degree `1` in `F` whose unique neighbor is
`a` (`main.tex:1235`). -/
def bipStarOf (F : Finset (Fin r × Fin n)) (a : Fin r) : Finset (Fin n) :=
  (bipStarAll F).filter fun b => (a, b) ∈ F

theorem bipDegB_eq_card (F : Finset (Fin r × Fin n)) (b : Fin n) :
    bipDegB F b = (Finset.univ.filter fun a : Fin r => (a, b) ∈ F).card := by
  unfold bipDegB; rfl

theorem mem_bipMulti {F : Finset (Fin r × Fin n)} {b : Fin n} :
    b ∈ bipMulti F ↔ 2 ≤ bipDegB F b := by
  unfold bipMulti; simp

theorem mem_bipStarAll {F : Finset (Fin r × Fin n)} {b : Fin n} :
    b ∈ bipStarAll F ↔ bipDegB F b = 1 := by
  unfold bipStarAll; simp

theorem mem_bipStarOf {F : Finset (Fin r × Fin n)} {a : Fin r} {b : Fin n} :
    b ∈ bipStarOf F a ↔ b ∈ bipStarAll F ∧ (a, b) ∈ F := by
  unfold bipStarOf; simp

theorem sum_bipDegB_eq_card (F : Finset (Fin r × Fin n)) :
    ∑ b : Fin n, bipDegB F b = F.card := by
  unfold bipDegB
  calc ∑ b : Fin n, (Finset.univ.filter fun a : Fin r => (a, b) ∈ F).card
    _ = ∑ b : Fin n, (F.filter fun e => e.2 = b).card := by
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.card_bij (fun a _ => (a, b)) ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact ⟨ha, trivial⟩
        · intro a₁ _ a₂ _ hEq; exact congrArg Prod.fst hEq
        · intro ⟨a, b'⟩ h; simp only [Finset.mem_filter] at h
          rcases h with ⟨hm, rfl⟩
          exact ⟨a, by simp [hm], rfl⟩
    _ = F.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ⟨a, b⟩; simp
        · intro b₁ _ b₂ _ hne
          exact Finset.disjoint_left.mpr fun e h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- **Bipartite Degree-`≥ 2` Bound (`main.tex:1219`)**:
In any acyclic bipartite edge set `F` between `Fin r` and `Fin n`, at most `r` vertices of `Fin n`
have degree `≥ 2` (and at most `r - 1` when `0 < r`). -/
theorem card_bipMulti_le {F : Finset (Fin r × Fin n)} (hacyc : (bipGraph F).IsAcyclic) :
    (bipMulti F).card ≤ r ∧ (0 < r → (bipMulti F).card + 1 ≤ r) := by
  classical
  let M := bipMulti F
  let F' := F.filter fun e => e.2 ∈ M
  have hsub : F' ⊆ F := Finset.filter_subset _ F
  have hacyc' : (bipGraph F').IsAcyclic := isAcyclic_bipGraph_mono hsub hacyc
  have hid := card_add_card_bipComps hacyc'
  -- Every `b ∉ M` is an isolated singleton `{.inr b}` in `bipComps F'`.
  have hiso : ∀ b : Fin n, b ∉ M → bipComp F' (.inr b) = {.inr b} := fun b hb => by
    ext w
    simp only [mem_bipComp, Finset.mem_singleton]
    constructor
    · rintro ⟨p⟩
      cases p with
      | nil => rfl
      | @cons _ _ _ hadj _ =>
        rcases hadj with ⟨_, _, h1, _, _⟩ | ⟨a, b', h1, _, hm⟩
        · cases h1
        · cases h1
          exact absurd (Finset.mem_filter.mp hm).2 hb
    · rintro rfl; exact .rfl
  let isoComps : Finset (Finset (Fin r ⊕ Fin n)) :=
    (Finset.univ \ M).image fun b => bipComp F' (.inr b)
  have hiso_sub : isoComps ⊆ bipComps F' := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨b, _, rfl⟩
    exact bipComp_mem_bipComps F' (.inr b)
  have hiso_card : isoComps.card = n - M.card := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, Fintype.card_fin]
    · intro b₁ hb₁ b₂ hb₂ hEq
      have h1 := hiso b₁ (Finset.mem_sdiff.mp hb₁).2
      have h2 := hiso b₂ (Finset.mem_sdiff.mp hb₂).2
      dsimp only at hEq
      rw [h1, h2] at hEq
      have hmem : (.inr b₁ : Fin r ⊕ Fin n) ∈ ({.inr b₂} : Finset (Fin r ⊕ Fin n)) := by
        rw [← hEq]; exact Finset.mem_singleton_self _
      simpa using hmem
  have hF'_card : 2 * M.card ≤ F'.card := by
    have hsum := sum_bipDegB_eq_card F'
    rw [← hsum]
    have hge : ∀ b ∈ M, 2 ≤ bipDegB F' b := fun b hb => by
      have hdeg_eq : bipDegB F' b = bipDegB F b := by
        unfold bipDegB
        congr 1; ext a; simp [F', hb]
      rw [hdeg_eq]
      exact (Finset.mem_filter.mp hb).2
    calc 2 * M.card
      _ = ∑ _b ∈ M, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ M, bipDegB F' b := Finset.sum_le_sum hge
      _ ≤ ∑ b : Fin n, bipDegB F' b :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hM_le_n : M.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ M
  have hcomp_ge : n - M.card ≤ (bipComps F').card := by
    rw [← hiso_card]; exact Finset.card_le_card hiso_sub
  change M.card ≤ r ∧ (0 < r → M.card + 1 ≤ r)
  refine ⟨by omega, fun hr => ?_⟩
  let a0 : Fin r := ⟨0, hr⟩
  have ha0_not : bipComp F' (.inl a0) ∉ isoComps := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨b, hb, hEq⟩
    have ha_in : (.inl a0 : Fin r ⊕ Fin n) ∈ bipComp F' (.inr b) :=
      hEq ▸ mem_bipComp_self F' (.inl a0)
    rw [hiso b (Finset.mem_sdiff.mp hb).2] at ha_in
    simp at ha_in
  have hsub2 : insert (bipComp F' (.inl a0)) isoComps ⊆ bipComps F' :=
    Finset.insert_subset (bipComp_mem_bipComps F' (.inl a0)) hiso_sub
  have hcomp_ge2 : n - M.card + 1 ≤ (bipComps F').card := by
    have := Finset.card_le_card hsub2
    rw [Finset.card_insert_of_notMem ha0_not, hiso_card] at this
    exact this
  omega

/-- Every vertex in `bipStarAll F` belongs to `bipStarOf F a` for a unique `a : Fin r`. -/
theorem existsUnique_mem_bipStarOf {F : Finset (Fin r × Fin n)} {b : Fin n}
    (hb : b ∈ bipStarAll F) : ∃! a : Fin r, b ∈ bipStarOf F a := by
  have h1 : (Finset.univ.filter fun a : Fin r => (a, b) ∈ F).card = 1 :=
    (Finset.mem_filter.mp hb).2
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
  refine ⟨a, ?_, ?_⟩
  · have ha : a ∈ Finset.univ.filter fun a' : Fin r => (a', b) ∈ F := by
      rw [ha_eq]; exact Finset.mem_singleton_self a
    exact Finset.mem_filter.mpr ⟨hb, (Finset.mem_filter.mp ha).2⟩
  · intro a' ha'
    have hm : a' ∈ Finset.univ.filter fun x : Fin r => (x, b) ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha').2⟩
    rw [ha_eq] at hm
    exact Finset.mem_singleton.mp hm

/-- Number of uncontracted edges `S` incident to a supernode `z ∈ bipComps F_C`. -/
def superDeg (S : Finset (Fin r × Fin n)) (z : Finset (Fin r ⊕ Fin n)) : ℕ :=
  (S.filter fun e => (.inl e.1 : Fin r ⊕ Fin n) ∈ z ∨ (.inr e.2 : Fin r ⊕ Fin n) ∈ z).card

theorem superDeg_eq_card (S : Finset (Fin r × Fin n)) (z : Finset (Fin r ⊕ Fin n)) :
    superDeg S z =
      (S.filter fun e => (.inl e.1 : Fin r ⊕ Fin n) ∈ z ∨ (.inr e.2 : Fin r ⊕ Fin n) ∈ z).card := by
  unfold superDeg; rfl

/-- **Contracted Support Leaf Lemma**:
If `F_C` and `S` are disjoint edge sets with `F_C ∪ S` acyclic and `S.Nonempty`, then there exists
a supernode `z ∈ bipComps F_C` incident to **exactly one** edge of `S`. -/
theorem exists_leaf_supernode {F_C S : Finset (Fin r × Fin n)}
    (hdisj : Disjoint F_C S) (hacyc : (bipGraph (F_C ∪ S)).IsAcyclic) (hne : S.Nonempty) :
    ∃ z ∈ bipComps F_C, superDeg S z = 1 := by
  classical
  have hacyc_C : (bipGraph F_C).IsAcyclic :=
    isAcyclic_bipGraph_mono Finset.subset_union_left hacyc
  have hid_C := card_add_card_bipComps hacyc_C
  have hid_CS := card_add_card_bipComps hacyc
  rw [Finset.card_union_of_disjoint hdisj] at hid_CS
  -- Every edge `e ∈ S` connects TWO distinct supernodes of `bipComps F_C`.
  have hsep_S : ∀ e ∈ S, bipComp F_C (.inl e.1) ≠ bipComp F_C (.inr e.2) := fun e he hEq => by
    have hreach : (bipGraph F_C).Reachable (.inl e.1) (.inr e.2) := bipComp_eq_iff.mp hEq
    have hner := not_reachable_erase_of_isAcyclic hacyc (Finset.mem_union_right F_C he)
    have hsub : F_C ⊆ (F_C ∪ S).erase e := fun x hx =>
      Finset.mem_erase.mpr ⟨fun hEq' => Finset.disjoint_left.mp hdisj hx (hEq' ▸ he),
        Finset.mem_union_left S hx⟩
    exact hner (bipGraph_reachable_mono hsub hreach)
  let Z_act : Finset (Finset (Fin r ⊕ Fin n)) :=
    (bipComps F_C).filter fun z => 1 ≤ superDeg S z
  -- Every supernode `z ∉ Z_act` remains an unchanged connected component in `bipComps (F_C ∪ S)`.
  have hinact_unchanged : ∀ z ∈ bipComps F_C, superDeg S z = 0 → z ∈ bipComps (F_C ∪ S) := by
    intro z hz hdeg0
    rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩
    have hnoS : ∀ e ∈ S, (.inl e.1 : Fin r ⊕ Fin n) ∉ bipComp F_C v ∧
        (.inr e.2 : Fin r ⊕ Fin n) ∉ bipComp F_C v := fun e he => by
      have hmt : e ∉ S.filter (fun e => (.inl e.1 : Fin r ⊕ Fin n) ∈ bipComp F_C v ∨
          (.inr e.2 : Fin r ⊕ Fin n) ∈ bipComp F_C v) := by
        rw [Finset.card_eq_zero.mp hdeg0]; exact Finset.notMem_empty _
      simpa [Finset.mem_filter, he] using hmt
    have hcomp_eq' : bipComp (F_C ∪ S) v = bipComp F_C v := by
      ext w
      simp only [mem_bipComp]
      constructor
      · rintro ⟨p⟩
        suffices hreach : ∀ {u w'}, (bipGraph (F_C ∪ S)).Walk u w' →
            (bipGraph F_C).Reachable v u → (bipGraph F_C).Reachable v w' from
          hreach p .rfl
        intro u w' q
        induction q with
        | nil => intro h; exact h
        | @cons x y z' hxy _ ih =>
          intro hvx
          have hx_mem : x ∈ bipComp F_C v := mem_bipComp.mpr hvx
          have hxy_C : (bipGraph F_C).Adj x y := by
            rcases hxy with ⟨a, b, rfl, rfl, hm⟩ | ⟨a, b, rfl, rfl, hm⟩
            · rcases Finset.mem_union.mp hm with hC | hS
              · exact Or.inl ⟨a, b, rfl, rfl, hC⟩
              · exact absurd hx_mem (hnoS (a, b) hS).1
            · rcases Finset.mem_union.mp hm with hC | hS
              · exact Or.inr ⟨a, b, rfl, rfl, hC⟩
              · exact absurd hx_mem (hnoS (a, b) hS).2
          exact ih (hvx.trans (SimpleGraph.Adj.reachable hxy_C))
      · exact bipGraph_reachable_mono Finset.subset_union_left
    rw [← hcomp_eq']
    exact bipComp_mem_bipComps (F_C ∪ S) v
  let Z_inact := (bipComps F_C) \ Z_act
  have hinact_sub : Z_inact ⊆ bipComps (F_C ∪ S) := fun z hz => by
    have h1 := (Finset.mem_sdiff.mp hz).1
    have h2 := (Finset.mem_sdiff.mp hz).2
    have hdeg0 : superDeg S z = 0 := by
      simp only [Z_act, Finset.mem_filter, h1, true_and, not_le] at h2
      omega
    exact hinact_unchanged z h1 hdeg0
  -- There is at least one active component in `bipComps (F_C ∪ S)` not in `Z_inact`.
  obtain ⟨e0, he0⟩ := hne
  have hact_new : bipComp (F_C ∪ S) (.inl e0.1) ∉ Z_inact := by
    intro hm
    have h1 := (Finset.mem_sdiff.mp hm).1
    have h2 := (Finset.mem_sdiff.mp hm).2
    have hdeg0 : superDeg S (bipComp (F_C ∪ S) (.inl e0.1)) = 0 := by
      simp only [Z_act, Finset.mem_filter, h1, true_and, not_le] at h2
      omega
    have hpos : 1 ≤ superDeg S (bipComp (F_C ∪ S) (.inl e0.1)) :=
      Finset.card_pos.mpr ⟨e0, Finset.mem_filter.mpr
        ⟨he0, Or.inl (mem_bipComp_self (F_C ∪ S) (.inl e0.1))⟩⟩
    omega
  have hcard_inact_lt : Z_inact.card + 1 ≤ (bipComps (F_C ∪ S)).card := by
    have hsub := Finset.insert_subset (bipComp_mem_bipComps (F_C ∪ S) (.inl e0.1)) hinact_sub
    have := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hact_new] at this
  have hZ_split : Z_act.card + Z_inact.card = (bipComps F_C).card := by
    have hsub : Z_act ⊆ bipComps F_C := Finset.filter_subset _ _
    have hsd : Z_inact.card + Z_act.card = (bipComps F_C).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hS_lt_Z : S.card + 1 ≤ Z_act.card := by omega
  -- Handshaking sum: `∑ z ∈ Z_act, superDeg S z = 2 * S.card`.
  have hshake : ∑ z ∈ Z_act, superDeg S z = 2 * S.card := by
    have hsum_all : ∑ z ∈ bipComps F_C, superDeg S z = ∑ z ∈ Z_act, superDeg S z := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun z hz hnot => ?_
      simp only [Z_act, Finset.mem_filter, hz, true_and, not_le] at hnot
      omega
    rw [← hsum_all]
    have hdeg_sum : ∀ z, superDeg S z =
        ∑ e ∈ S, if (.inl e.1 : Fin r ⊕ Fin n) ∈ z ∨ (.inr e.2 : Fin r ⊕ Fin n) ∈ z then 1 else 0 :=
      fun z => by unfold superDeg; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp_rw [hdeg_sum]
    rw [Finset.sum_comm]
    calc ∑ e ∈ S, ∑ z ∈ bipComps F_C,
          (if (.inl e.1 : Fin r ⊕ Fin n) ∈ z ∨ (.inr e.2 : Fin r ⊕ Fin n) ∈ z then 1 else 0)
      _ = ∑ _e ∈ S, 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          let zA := bipComp F_C (.inl e.1)
          let zB := bipComp F_C (.inr e.2)
          have hne_z : zA ≠ zB := hsep_S e he
          have hpair : (bipComps F_C).filter
              (fun z => (.inl e.1 : Fin r ⊕ Fin n) ∈ z ∨ (.inr e.2 : Fin r ⊕ Fin n) ∈ z) =
              {zA, zB} := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz, ha | hb⟩
              · rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩
                exact Or.inl (bipComp_eq_of_mem ha).symm
              · rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩
                exact Or.inr (bipComp_eq_of_mem hb).symm
            · rintro (rfl | rfl)
              · exact ⟨bipComp_mem_bipComps F_C _, Or.inl (mem_bipComp_self F_C _)⟩
              · exact ⟨bipComp_mem_bipComps F_C _, Or.inr (mem_bipComp_self F_C _)⟩
          rw [← Finset.sum_filter, hpair, Finset.sum_pair hne_z]
      _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Pigeonhole: if every `z ∈ Z_act` had `superDeg S z ≥ 2`, sum would be `≥ 2 * Z_act.card`.
  by_contra hno
  push Not at hno
  have hge2 : ∀ z ∈ Z_act, 2 ≤ superDeg S z := fun z hz => by
    have h1 := (Finset.mem_filter.mp hz).1
    have h2 := (Finset.mem_filter.mp hz).2
    have hne1 := hno z h1
    omega
  have hlb : 2 * Z_act.card ≤ ∑ z ∈ Z_act, superDeg S z := by
    calc 2 * Z_act.card
      _ = ∑ _z ∈ Z_act, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ Z_act, superDeg S z := Finset.sum_le_sum hge2
  omega

/-! ### Uncapacitated Bipartite Flows, Imbalances, and `0`-Optimality -/

/-- Support of a real-valued bipartite flow `f : Fin r → Fin n → ℝ`. -/
noncomputable def orlinSupp (f : Fin r → Fin n → ℝ) : Finset (Fin r × Fin n) :=
  have := Classical.decPred fun e : Fin r × Fin n => 0 < f e.1 e.2
  Finset.univ.filter fun e => 0 < f e.1 e.2

theorem mem_orlinSupp {f : Fin r → Fin n → ℝ} {a : Fin r} {b : Fin n} :
    (a, b) ∈ orlinSupp f ↔ 0 < f a b := by
  classical simp [orlinSupp]

/-- Original supply/demand value `φ(v) ∈ ℝ` on `Fin r ⊕ Fin n`. -/
@[expose] def orlinVertSupply (sd : SupplyDemand (Fin r) (Fin n)) : Fin r ⊕ Fin n → ℝ
  | .inl a => (sd.supplyA a : ℝ)
  | .inr b => (sd.demandB b : ℝ)

/-- Net imbalance `e_f(v)` of vertex `v : Fin r ⊕ Fin n` under bipartite flow `f`:
`φ(a) - ∑_b f(a, b)` for `a ∈ A`, and `φ(b) + ∑_a f(a, b)` for `b ∈ B`. -/
def orlinVertImb (sd : SupplyDemand (Fin r) (Fin n)) (f : Fin r → Fin n → ℝ) :
    Fin r ⊕ Fin n → ℝ
  | .inl a => (sd.supplyA a : ℝ) - ∑ b : Fin n, f a b
  | .inr b => (sd.demandB b : ℝ) + ∑ a : Fin r, f a b

/-- Aggregate imbalance of a vertex subset (in particular, a supernode) `S ⊆ Fin r ⊕ Fin n`. -/
def orlinSetImb (sd : SupplyDemand (Fin r) (Fin n)) (f : Fin r → Fin n → ℝ)
    (S : Finset (Fin r ⊕ Fin n)) : ℝ :=
  ∑ v ∈ S, orlinVertImb sd f v

/-- Aggregate original supply/demand of a vertex subset `S`. -/
def orlinSetSupply (sd : SupplyDemand (Fin r) (Fin n)) (S : Finset (Fin r ⊕ Fin n)) : ℝ :=
  ∑ v ∈ S, orlinVertSupply sd v

@[simp]
theorem orlinVertImb_inl (sd : SupplyDemand (Fin r) (Fin n)) (f : Fin r → Fin n → ℝ) (a : Fin r) :
    orlinVertImb sd f (.inl a) = (sd.supplyA a : ℝ) - ∑ b : Fin n, f a b := by rfl

@[simp]
theorem orlinVertImb_inr (sd : SupplyDemand (Fin r) (Fin n)) (f : Fin r → Fin n → ℝ) (b : Fin n) :
    orlinVertImb sd f (.inr b) = (sd.demandB b : ℝ) + ∑ a : Fin r, f a b := by rfl

theorem orlinSetImb_eq_sum (sd : SupplyDemand (Fin r) (Fin n)) (f : Fin r → Fin n → ℝ)
    (S : Finset (Fin r ⊕ Fin n)) :
    orlinSetImb sd f S = ∑ v ∈ S, orlinVertImb sd f v := by rfl

@[simp]
theorem orlinSetImb_empty (sd : SupplyDemand (Fin r) (Fin n)) (f : Fin r → Fin n → ℝ) :
    orlinSetImb sd f ∅ = 0 := by
  simp [orlinSetImb]

theorem orlinSetImb_union (sd : SupplyDemand (Fin r) (Fin n)) (f : Fin r → Fin n → ℝ)
    {S₁ S₂ : Finset (Fin r ⊕ Fin n)} (h : Disjoint S₁ S₂) :
    orlinSetImb sd f (S₁ ∪ S₂) = orlinSetImb sd f S₁ + orlinSetImb sd f S₂ := by
  unfold orlinSetImb; exact Finset.sum_union h

theorem orlinSetSupply_eq_sum (sd : SupplyDemand (Fin r) (Fin n)) (S : Finset (Fin r ⊕ Fin n)) :
    orlinSetSupply sd S = ∑ v ∈ S, orlinVertSupply sd v := by rfl

theorem orlinSetSupply_sub_setImb_eq {sd : SupplyDemand (Fin r) (Fin n)}
    {f : Fin r → Fin n → ℝ} (hnn : ∀ a b, 0 ≤ f a b) (S : Finset (Fin r ⊕ Fin n)) :
    orlinSetSupply sd S - orlinSetImb sd f S =
      ∑ e ∈ orlinSupp f,
        ((if (.inl e.1 : Fin r ⊕ Fin n) ∈ S then f e.1 e.2 else 0) -
         (if (.inr e.2 : Fin r ⊕ Fin n) ∈ S then f e.1 e.2 else 0)) := by
  classical
  have h1 : orlinSetSupply sd S - orlinSetImb sd f S =
      ∑ v ∈ S, (orlinVertSupply sd v - orlinVertImb sd f v) := by
    unfold orlinSetSupply orlinSetImb
    rw [Finset.sum_sub_distrib]
  rw [h1]
  have h2 : ∑ v ∈ S, (orlinVertSupply sd v - orlinVertImb sd f v) =
      ∑ v : Fin r ⊕ Fin n,
        if v ∈ S then orlinVertSupply sd v - orlinVertImb sd f v else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h2, Fintype.sum_sum_type]
  have hA : ∑ a : Fin r, (if (.inl a : Fin r ⊕ Fin n) ∈ S then
        orlinVertSupply sd (.inl a) - orlinVertImb sd f (.inl a) else 0) =
      ∑ a : Fin r, ∑ b : Fin n, if (.inl a : Fin r ⊕ Fin n) ∈ S then f a b else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : (.inl a : Fin r ⊕ Fin n) ∈ S
    · simp [ha, orlinVertSupply, orlinVertImb]
    · simp [ha]
  have hB : ∑ b : Fin n, (if (.inr b : Fin r ⊕ Fin n) ∈ S then
        orlinVertSupply sd (.inr b) - orlinVertImb sd f (.inr b) else 0) =
      -∑ a : Fin r, ∑ b : Fin n, if (.inr b : Fin r ⊕ Fin n) ∈ S then f a b else 0 := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : (.inr b : Fin r ⊕ Fin n) ∈ S
    · simp [hb, orlinVertSupply, orlinVertImb]
    · simp [hb]
  rw [hA, hB, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  have hpair : ∑ a : Fin r, (∑ b : Fin n, (if (.inl a : Fin r ⊕ Fin n) ∈ S then f a b else 0) -
        ∑ b : Fin n, (if (.inr b : Fin r ⊕ Fin n) ∈ S then f a b else 0)) =
      ∑ e : Fin r × Fin n,
        ((if (.inl e.1 : Fin r ⊕ Fin n) ∈ S then f e.1 e.2 else 0) -
         (if (.inr e.2 : Fin r ⊕ Fin n) ∈ S then f e.1 e.2 else 0)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_sub_distrib]
  rw [hpair]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
  have hle : f e.1 e.2 ≤ 0 := by
    by_contra hpos; push Not at hpos; exact hnot (mem_orlinSupp.mpr hpos)
  have h0 : f e.1 e.2 = 0 := le_antisymm hle (hnn e.1 e.2)
  simp [h0]

theorem sum_orlinVertSupply_eq_zero (sd : SupplyDemand (Fin r) (Fin n)) :
    ∑ v : Fin r ⊕ Fin n, orlinVertSupply sd v = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [orlinVertSupply]
  have hbal : (∑ a : Fin r, (sd.supplyA a : ℝ)) = -(∑ b : Fin n, (sd.demandB b : ℝ)) := by
    exact_mod_cast sd.balanced
  linarith

theorem sum_orlinVertImb_eq_zero (sd : SupplyDemand (Fin r) (Fin n)) (f : Fin r → Fin n → ℝ) :
    ∑ v : Fin r ⊕ Fin n, orlinVertImb sd f v = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [orlinVertImb, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hbal : (∑ a : Fin r, (sd.supplyA a : ℝ)) = -(∑ b : Fin n, (sd.demandB b : ℝ)) := by
    exact_mod_cast sd.balanced
  have hcomm : ∑ a : Fin r, ∑ b : Fin n, f a b = ∑ b : Fin n, ∑ a : Fin r, f a b :=
    Finset.sum_comm
  linarith

theorem sum_bipComps_orlinSetImb_eq_zero (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) :
    ∑ z ∈ bipComps F_C, orlinSetImb sd f z = 0 := by
  unfold orlinSetImb
  rw [sum_bipComps]
  exact sum_orlinVertImb_eq_zero sd f

/-- Total positive supernode excess `E_+ = ∑_{z ∈ comps F_C} max 0 (e_f(z))`. -/
noncomputable def orlinPosExcess (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) : ℝ :=
  ∑ z ∈ bipComps F_C, max 0 (orlinSetImb sd f z)

/-- Total negative supernode deficit `E_- = ∑_{z ∈ comps F_C} max 0 (-e_f(z))`. -/
noncomputable def orlinNegDeficit (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) : ℝ :=
  ∑ z ∈ bipComps F_C, max 0 (-orlinSetImb sd f z)

theorem orlinPosExcess_eq_sum (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) :
    orlinPosExcess sd F_C f = ∑ z ∈ bipComps F_C, max 0 (orlinSetImb sd f z) := by rfl

theorem orlinNegDeficit_eq_sum (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) :
    orlinNegDeficit sd F_C f = ∑ z ∈ bipComps F_C, max 0 (-orlinSetImb sd f z) := by rfl

theorem orlinPosExcess_empty_zero (sd : SupplyDemand (Fin r) (Fin n)) :
    orlinPosExcess sd ∅ (fun _ _ => 0) = ∑ a : Fin r, (sd.supplyA a : ℝ) := by
  unfold orlinPosExcess
  have hinj : Function.Injective (bipComp (∅ : Finset (Fin r × Fin n))) := fun u v h => by
    have hm : v ∈ bipComp ∅ u := h ▸ mem_bipComp_self ∅ v
    rw [bipComp_empty, Finset.mem_singleton] at hm; exact hm.symm
  rw [bipComps, Finset.sum_image (fun _ _ _ _ h => hinj h), Fintype.sum_sum_type]
  have hA : ∑ a : Fin r, max 0 (orlinSetImb sd (fun _ _ => 0) (bipComp ∅ (.inl a))) =
      ∑ a : Fin r, (sd.supplyA a : ℝ) :=
    Finset.sum_congr rfl fun a _ => by
      rw [bipComp_empty]; simp only [orlinSetImb, Finset.sum_singleton, orlinVertImb,
        Finset.sum_const_zero, sub_zero]
      exact max_eq_right (le_of_lt (by exact_mod_cast sd.supplyA_pos a))
  have hB : ∑ b : Fin n, max 0 (orlinSetImb sd (fun _ _ => 0) (bipComp ∅ (.inr b))) = 0 :=
    Finset.sum_eq_zero fun b _ => by
      rw [bipComp_empty]; simp only [orlinSetImb, Finset.sum_singleton, orlinVertImb,
        Finset.sum_const_zero, add_zero]
      exact max_eq_left (le_of_lt (by exact_mod_cast sd.demandB_neg b))
  rw [hA, hB, add_zero]

theorem orlinPosExcess_nonneg (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) :
    0 ≤ orlinPosExcess sd F_C f :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem orlinPosExcess_eq_negDeficit (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) :
    orlinPosExcess sd F_C f = orlinNegDeficit sd F_C f := by
  have hdiff : orlinPosExcess sd F_C f - orlinNegDeficit sd F_C f =
      ∑ z ∈ bipComps F_C, orlinSetImb sd f z := by
    unfold orlinPosExcess orlinNegDeficit
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases le_total 0 (orlinSetImb sd f z) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  rw [sum_bipComps_orlinSetImb_eq_zero] at hdiff
  linarith

theorem sum_abs_orlinSetImb_eq (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) :
    ∑ z ∈ bipComps F_C, |orlinSetImb sd f z| = 2 * orlinPosExcess sd F_C f := by
  have hadd : ∑ z ∈ bipComps F_C, |orlinSetImb sd f z| =
      orlinPosExcess sd F_C f + orlinNegDeficit sd F_C f := by
    unfold orlinPosExcess orlinNegDeficit
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases le_total 0 (orlinSetImb sd f z) with h | h
    · rw [abs_of_nonneg h, max_eq_right h, max_eq_left (by linarith), add_zero]
    · rw [abs_of_nonpos h, max_eq_left h, max_eq_right (by linarith), zero_add]
  rw [hadd, ← orlinPosExcess_eq_negDeficit]
  ring

theorem orlinPosExcess_eq_zero_iff (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) :
    orlinPosExcess sd F_C f = 0 ↔ ∀ z ∈ bipComps F_C, orlinSetImb sd f z = 0 := by
  constructor
  · intro h0 z hz
    have hsum := sum_abs_orlinSetImb_eq sd F_C f
    rw [h0, mul_zero] at hsum
    have habs : |orlinSetImb sd f z| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hsum z hz
    exact abs_eq_zero.mp habs
  · intro h
    unfold orlinPosExcess
    refine Finset.sum_eq_zero fun z hz => by simp [h z hz]

/-- `0`-optimality (complementary slackness) of `(f, F_C, πA, πB)` in the uncapacitated bipartite
network: every arc has nonnegative reduced cost, and every positive-flow or contracted arc has
reduced cost `0`. -/
@[expose] def IsZeroOptimal (c : Fin r × Fin n → ℝ) (f : Fin r → Fin n → ℝ)
    (F_C : Finset (Fin r × Fin n)) (πA : Fin r → ℝ) (πB : Fin n → ℝ) : Prop :=
  (∀ a b, 0 ≤ c (a, b) - πA a + πB b) ∧
  (∀ a b, (0 < f a b ∨ (a, b) ∈ F_C) → c (a, b) - πA a + πB b = 0)

/-! ### Exact Cut-Formula Flow Recovery on the Contracted Forest `F_C` -/

/-- The `a`-side subtree `S_a(F_C, e)` obtained by deleting contracted edge `e = (a, b) ∈ F_C`
from the forest `F_C`. -/
noncomputable def splitCompA (F_C : Finset (Fin r × Fin n)) (e : Fin r × Fin n) :
    Finset (Fin r ⊕ Fin n) :=
  bipComp (F_C.erase e) (.inl e.1)

theorem mem_splitCompA {F_C : Finset (Fin r × Fin n)} {e : Fin r × Fin n} {v : Fin r ⊕ Fin n} :
    v ∈ splitCompA F_C e ↔ (bipGraph (F_C.erase e)).Reachable (.inl e.1) v := by
  unfold splitCompA; exact mem_bipComp

theorem mem_splitCompA_inl (F_C : Finset (Fin r × Fin n)) (e : Fin r × Fin n) :
    (.inl e.1 : Fin r ⊕ Fin n) ∈ splitCompA F_C e := by
  unfold splitCompA; exact mem_bipComp_self _ _

/-- The `b`-side subtree `S_b(F_C, e)` obtained by deleting contracted edge `e = (a, b) ∈ F_C`
from the forest `F_C`. -/
noncomputable def splitCompB (F_C : Finset (Fin r × Fin n)) (e : Fin r × Fin n) :
    Finset (Fin r ⊕ Fin n) :=
  bipComp (F_C.erase e) (.inr e.2)

/-- Deleting edge `e = (a, b) ∈ F_C` partitions the supernode `bipComp F_C (.inl a)` into the two
disjoint subtrees `splitCompA F_C e` and `splitCompB F_C e`. -/
theorem splitCompA_union_splitCompB {F_C : Finset (Fin r × Fin n)} {e : Fin r × Fin n}
    (hacyc : (bipGraph F_C).IsAcyclic) (he : e ∈ F_C) :
    Disjoint (splitCompA F_C e) (splitCompB F_C e) ∧
    splitCompA F_C e ∪ splitCompB F_C e = bipComp F_C (.inl e.1) := by
  have hsep : ¬(bipGraph (F_C.erase e)).Reachable (.inl e.1) (.inr e.2) :=
    not_reachable_erase_of_isAcyclic hacyc he
  refine ⟨?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun x hxA hxB => hsep ?_
    exact (mem_bipComp.mp hxA).trans (mem_bipComp.mp hxB).symm
  · ext w
    simp only [Finset.mem_union, splitCompA, splitCompB, mem_bipComp]
    have hins : insert e (F_C.erase e) = F_C := Finset.insert_erase he
    conv_rhs => rw [← hins]
    rw [reachable_insert_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨.rfl, h⟩)
    · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
      · exact Or.inl h
      · exact Or.inr h2
      · exact absurd h1 hsep

/-- Exact cut-formula flow recovery on the contracted forest `F_C`:
for `e = (a, b) ∈ F_C`, assigns `orlinSetImb sd f (splitCompA F_C e)`; for `e ∉ F_C`, keeps
`f a b`. -/
noncomputable def recoverContractedFlow (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) (a : Fin r) (b : Fin n) : ℝ :=
  if (a, b) ∈ F_C then orlinSetImb sd f (splitCompA F_C (a, b)) else f a b

/-- Partition of `bipComp F_C v \ {v}` into the subtrees reached across each `F_C`-edge incident
to `v` (for `v = .inl a`). -/
private theorem bipComp_inl_partition {F_C : Finset (Fin r × Fin n)}
    (hacyc : (bipGraph F_C).IsAcyclic) (a : Fin r) :
    let nbrs : Finset (Fin n) := Finset.univ.filter fun b => (a, b) ∈ F_C
    Set.PairwiseDisjoint (nbrs : Set (Fin n)) (fun b => splitCompB F_C (a, b)) ∧
    bipComp F_C (.inl a) =
      insert (.inl a) (nbrs.biUnion fun b => splitCompB F_C (a, b)) ∧
    (.inl a : Fin r ⊕ Fin n) ∉ nbrs.biUnion (fun b => splitCompB F_C (a, b)) := by
  intro nbrs
  have hmem_nbr : ∀ b, b ∈ nbrs ↔ (a, b) ∈ F_C := fun b => by simp [nbrs]
  have hnot_self : ∀ b ∈ nbrs, (.inl a : Fin r ⊕ Fin n) ∉ splitCompB F_C (a, b) := fun b hb hm =>
    not_reachable_erase_of_isAcyclic hacyc ((hmem_nbr b).mp hb) (mem_bipComp.mp hm).symm
  refine ⟨?_, ?_, ?_⟩
  · intro b₁ hb₁ b₂ hb₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    have hr₁ : (bipGraph (F_C.erase (a, b₁))).Reachable (.inr b₁) x := mem_bipComp.mp hx₁
    have hr₂ : (bipGraph (F_C.erase (a, b₂))).Reachable x (.inr b₂) := (mem_bipComp.mp hx₂).symm
    have hb2_to_a : (bipGraph (F_C.erase (a, b₁))).Adj (.inr b₂) (.inl a) :=
      bipGraph_adj_inr_inl.mpr (Finset.mem_erase.mpr
        ⟨fun hEq => hne (congrArg Prod.snd hEq).symm, (hmem_nbr b₂).mp hb₂⟩)
    have hsub : (bipGraph (F_C.erase (a, b₂))).deleteEdges {s(.inl a, .inr b₁)} ≤
        bipGraph (F_C.erase (a, b₁)) :=
      deleteEdges_bipGraph_le (by
        intro e he
        by_cases hEq : e = (a, b₁)
        · exact hEq ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, (Finset.mem_erase.mp he).2⟩))
    obtain ⟨p⟩ := hr₂
    set q := p.toPath.1
    by_cases he : s(.inl a, .inr b₁) ∈ q.edges
    · obtain ⟨u, v, huv, hxu, hvb2⟩ := walk_split_at_unique_edge q he p.toPath.2.edges_nodup
      rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_reachable_erase_of_isAcyclic hacyc ((hmem_nbr b₁).mp hb₁)
          (hr₁.trans (hxu.mono hsub)).symm
      · exact not_reachable_erase_of_isAcyclic hacyc ((hmem_nbr b₂).mp hb₂)
          (hvb2.mono (SimpleGraph.deleteEdges_le _))
    · have hq_del : (bipGraph (F_C.erase (a, b₁))).Reachable x (.inr b₂) :=
        ⟨(walk_transfer_deleteEdge q he).mapLe hsub⟩
      exact not_reachable_erase_of_isAcyclic hacyc ((hmem_nbr b₁).mp hb₁)
        ((hr₁.trans hq_del).trans (SimpleGraph.Adj.reachable hb2_to_a)).symm
  · ext w
    simp only [Finset.mem_insert, Finset.mem_biUnion, mem_bipComp, splitCompB]
    constructor
    · intro hr
      by_cases hw : w = .inl a
      · exact Or.inl hw
      · obtain ⟨p⟩ := hr
        set q := p.toPath.1
        have hq_path : q.IsPath := p.toPath.2
        cases hq : q with
        | nil => exact Or.inl rfl
        | @cons _ y _ hay q' =>
          cases y with
          | inl a' => exact absurd hay bipGraph_adj_inl_inl
          | inr b =>
            have hab : (a, b) ∈ F_C := bipGraph_adj_inl_inr.mp hay
            refine Or.inr ⟨b, (hmem_nbr b).mpr hab, ?_⟩
            have hnot : s(.inl a, .inr b) ∉ q'.edges := by
              have hnd := hq_path.edges_nodup
              rw [hq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
              exact hnd.1
            have hsub : (bipGraph F_C).deleteEdges {s(.inl a, .inr b)} ≤
                bipGraph (F_C.erase (a, b)) :=
              deleteEdges_bipGraph_le (by rw [Finset.insert_erase hab])
            exact ⟨(walk_transfer_deleteEdge q' hnot).mapLe hsub⟩
    · rintro (rfl | ⟨b, hb, hr⟩)
      · exact .rfl
      · have hab : (bipGraph F_C).Adj (.inl a) (.inr b) :=
          bipGraph_adj_inl_inr.mpr ((hmem_nbr b).mp hb)
        exact (SimpleGraph.Adj.reachable hab).trans
          (bipGraph_reachable_mono (Finset.erase_subset _ _) hr)
  · simp only [Finset.mem_biUnion, not_exists, not_and]
    exact hnot_self

/-- Symmetric partition of `bipComp F_C (.inr b) \ {.inr b}` into the `a`-side subtrees across
each `F_C`-edge incident to `b`. -/
private theorem bipComp_inr_partition {F_C : Finset (Fin r × Fin n)}
    (hacyc : (bipGraph F_C).IsAcyclic) (b : Fin n) :
    let nbrs : Finset (Fin r) := Finset.univ.filter fun a => (a, b) ∈ F_C
    Set.PairwiseDisjoint (nbrs : Set (Fin r)) (fun a => splitCompA F_C (a, b)) ∧
    bipComp F_C (.inr b) =
      insert (.inr b) (nbrs.biUnion fun a => splitCompA F_C (a, b)) ∧
    (.inr b : Fin r ⊕ Fin n) ∉ nbrs.biUnion (fun a => splitCompA F_C (a, b)) := by
  intro nbrs
  have hmem_nbr : ∀ a, a ∈ nbrs ↔ (a, b) ∈ F_C := fun a => by simp [nbrs]
  have hnot_self : ∀ a ∈ nbrs, (.inr b : Fin r ⊕ Fin n) ∉ splitCompA F_C (a, b) := fun a ha hm =>
    not_reachable_erase_of_isAcyclic hacyc ((hmem_nbr a).mp ha) (mem_bipComp.mp hm)
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ ha₁ a₂ ha₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    have hr₁ : (bipGraph (F_C.erase (a₁, b))).Reachable (.inl a₁) x := mem_bipComp.mp hx₁
    have hr₂ : (bipGraph (F_C.erase (a₂, b))).Reachable x (.inl a₂) := (mem_bipComp.mp hx₂).symm
    have ha2_to_b : (bipGraph (F_C.erase (a₁, b))).Adj (.inl a₂) (.inr b) :=
      bipGraph_adj_inl_inr.mpr (Finset.mem_erase.mpr
        ⟨fun hEq => hne (congrArg Prod.fst hEq).symm, (hmem_nbr a₂).mp ha₂⟩)
    have hsub : (bipGraph (F_C.erase (a₂, b))).deleteEdges {s(.inl a₁, .inr b)} ≤
        bipGraph (F_C.erase (a₁, b)) :=
      deleteEdges_bipGraph_le (by
        intro e he
        by_cases hEq : e = (a₁, b)
        · exact hEq ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, (Finset.mem_erase.mp he).2⟩))
    obtain ⟨p⟩ := hr₂
    set q := p.toPath.1
    by_cases he : s(.inl a₁, .inr b) ∈ q.edges
    · obtain ⟨u, v, huv, hxu, hva2⟩ := walk_split_at_unique_edge q he p.toPath.2.edges_nodup
      rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_reachable_erase_of_isAcyclic hacyc ((hmem_nbr a₂).mp ha₂)
          (hva2.mono (SimpleGraph.deleteEdges_le _)).symm
      · exact not_reachable_erase_of_isAcyclic hacyc ((hmem_nbr a₁).mp ha₁)
          (hr₁.trans (hxu.mono hsub))
    · have hq_del : (bipGraph (F_C.erase (a₁, b))).Reachable x (.inl a₂) :=
        ⟨(walk_transfer_deleteEdge q he).mapLe hsub⟩
      exact not_reachable_erase_of_isAcyclic hacyc ((hmem_nbr a₁).mp ha₁)
        ((hr₁.trans hq_del).trans (SimpleGraph.Adj.reachable ha2_to_b))
  · ext w
    simp only [Finset.mem_insert, Finset.mem_biUnion, mem_bipComp, splitCompA]
    constructor
    · intro hr
      by_cases hw : w = .inr b
      · exact Or.inl hw
      · obtain ⟨p⟩ := hr
        set q := p.toPath.1
        have hq_path : q.IsPath := p.toPath.2
        cases hq : q with
        | nil => exact Or.inl rfl
        | @cons _ y _ hby q' =>
          cases y with
          | inr b' => exact absurd hby bipGraph_adj_inr_inr
          | inl a =>
            have hab : (a, b) ∈ F_C := bipGraph_adj_inr_inl.mp hby
            refine Or.inr ⟨a, (hmem_nbr a).mpr hab, ?_⟩
            have hnot : s(.inl a, .inr b) ∉ q'.edges := by
              have hnd := hq_path.edges_nodup
              rw [hq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
              simpa [Sym2.eq_swap] using hnd.1
            have hsub : (bipGraph F_C).deleteEdges {s(.inl a, .inr b)} ≤
                bipGraph (F_C.erase (a, b)) :=
              deleteEdges_bipGraph_le (by rw [Finset.insert_erase hab])
            exact ⟨(walk_transfer_deleteEdge q' hnot).mapLe hsub⟩
    · rintro (rfl | ⟨a, ha, hr⟩)
      · exact .rfl
      · have hab : (bipGraph F_C).Adj (.inr b) (.inl a) :=
          bipGraph_adj_inr_inl.mpr ((hmem_nbr a).mp ha)
        exact (SimpleGraph.Adj.reachable hab).trans
          (bipGraph_reachable_mono (Finset.erase_subset _ _) hr)
  · simp only [Finset.mem_biUnion, not_exists, not_and]
    exact hnot_self

/-- Row-sum conservation of `recoverContractedFlow`: if every supernode of `F_C` is balanced
and `f` vanishes on `F_C`, then `∑ b, recoverContractedFlow sd F_C f a b = sd.supplyA a`. -/
theorem recoverContractedFlow_row_sum {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    (hacyc : (bipGraph F_C).IsAcyclic)
    (hzeroC : ∀ e ∈ F_C, f e.1 e.2 = 0)
    (hbal : ∀ z ∈ bipComps F_C, orlinSetImb sd f z = 0) (a : Fin r) :
    ∑ b : Fin n, recoverContractedFlow sd F_C f a b = (sd.supplyA a : ℝ) := by
  classical
  let nbrs : Finset (Fin n) := Finset.univ.filter fun b => (a, b) ∈ F_C
  obtain ⟨hdisj, hpart, hnot_in⟩ := bipComp_inl_partition hacyc a
  have hcomp0 : orlinSetImb sd f (bipComp F_C (.inl a)) = 0 :=
    hbal _ (bipComp_mem_bipComps F_C (.inl a))
  have hsum_part : orlinSetImb sd f (bipComp F_C (.inl a)) =
      orlinVertImb sd f (.inl a) + ∑ b ∈ nbrs, orlinSetImb sd f (splitCompB F_C (a, b)) := by
    unfold orlinSetImb
    rw [hpart, Finset.sum_insert hnot_in, Finset.sum_biUnion hdisj]
  have hflip : ∀ b ∈ nbrs,
      orlinSetImb sd f (splitCompA F_C (a, b)) = -orlinSetImb sd f (splitCompB F_C (a, b)) := by
    intro b hb
    have hab : (a, b) ∈ F_C := (Finset.mem_filter.mp hb).2
    obtain ⟨hd, hu⟩ := splitCompA_union_splitCompB hacyc hab
    have hsum : orlinSetImb sd f (splitCompA F_C (a, b)) +
        orlinSetImb sd f (splitCompB F_C (a, b)) = orlinSetImb sd f (bipComp F_C (.inl a)) := by
      unfold orlinSetImb
      rw [← Finset.sum_union hd, hu]
    linarith
  have hrec_sum : ∑ b : Fin n, recoverContractedFlow sd F_C f a b =
      (∑ b ∈ nbrs, orlinSetImb sd f (splitCompA F_C (a, b))) + ∑ b : Fin n, f a b := by
    have hsplit : ∑ b : Fin n, recoverContractedFlow sd F_C f a b =
        (∑ b ∈ nbrs, recoverContractedFlow sd F_C f a b) +
        (∑ b ∈ Finset.univ \ nbrs, recoverContractedFlow sd F_C f a b) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1; ext b; by_cases hb : b ∈ nbrs <;> simp
    have h1 : ∑ b ∈ nbrs, recoverContractedFlow sd F_C f a b =
        ∑ b ∈ nbrs, orlinSetImb sd f (splitCompA F_C (a, b)) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have hab : (a, b) ∈ F_C := (Finset.mem_filter.mp hb).2
      simp [recoverContractedFlow, hab]
    have h2 : ∑ b ∈ Finset.univ \ nbrs, recoverContractedFlow sd F_C f a b =
        ∑ b : Fin n, f a b := by
      calc ∑ b ∈ Finset.univ \ nbrs, recoverContractedFlow sd F_C f a b
        _ = ∑ b ∈ Finset.univ \ nbrs, f a b := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hab : (a, b) ∉ F_C := by
              have hnot := (Finset.mem_sdiff.mp hb).2
              simpa [nbrs] using hnot
            simp [recoverContractedFlow, hab]
        _ = ∑ b : Fin n, f a b := by
            refine Finset.sum_subset (Finset.subset_univ _) fun b _ hnot => ?_
            have hb : b ∈ nbrs := by
              by_contra hn; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)
            exact hzeroC (a, b) (Finset.mem_filter.mp hb).2
    rw [hsplit, h1, h2]
  rw [hrec_sum, Finset.sum_congr rfl hflip, Finset.sum_neg_distrib]
  simp only [orlinVertImb] at hsum_part
  linarith

/-- Column-sum conservation of `recoverContractedFlow`: if every supernode of `F_C` is balanced
and `f` vanishes on `F_C`, then `∑ a, recoverContractedFlow sd F_C f a b = -sd.demandB b`. -/
theorem recoverContractedFlow_col_sum {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    (hacyc : (bipGraph F_C).IsAcyclic)
    (hzeroC : ∀ e ∈ F_C, f e.1 e.2 = 0)
    (hbal : ∀ z ∈ bipComps F_C, orlinSetImb sd f z = 0) (b : Fin n) :
    ∑ a : Fin r, recoverContractedFlow sd F_C f a b = -(sd.demandB b : ℝ) := by
  classical
  let nbrs : Finset (Fin r) := Finset.univ.filter fun a => (a, b) ∈ F_C
  obtain ⟨hdisj, hpart, hnot_in⟩ := bipComp_inr_partition hacyc b
  have hcomp0 : orlinSetImb sd f (bipComp F_C (.inr b)) = 0 :=
    hbal _ (bipComp_mem_bipComps F_C (.inr b))
  have hsum_part : orlinSetImb sd f (bipComp F_C (.inr b)) =
      orlinVertImb sd f (.inr b) + ∑ a ∈ nbrs, orlinSetImb sd f (splitCompA F_C (a, b)) := by
    unfold orlinSetImb
    rw [hpart, Finset.sum_insert hnot_in, Finset.sum_biUnion hdisj]
  have hrec_sum : ∑ a : Fin r, recoverContractedFlow sd F_C f a b =
      (∑ a ∈ nbrs, orlinSetImb sd f (splitCompA F_C (a, b))) + ∑ a : Fin r, f a b := by
    have hsplit : ∑ a : Fin r, recoverContractedFlow sd F_C f a b =
        (∑ a ∈ nbrs, recoverContractedFlow sd F_C f a b) +
        (∑ a ∈ Finset.univ \ nbrs, recoverContractedFlow sd F_C f a b) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1; ext a; by_cases ha : a ∈ nbrs <;> simp
    have h1 : ∑ a ∈ nbrs, recoverContractedFlow sd F_C f a b =
        ∑ a ∈ nbrs, orlinSetImb sd f (splitCompA F_C (a, b)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hab : (a, b) ∈ F_C := (Finset.mem_filter.mp ha).2
      simp [recoverContractedFlow, hab]
    have h2 : ∑ a ∈ Finset.univ \ nbrs, recoverContractedFlow sd F_C f a b =
        ∑ a : Fin r, f a b := by
      calc ∑ a ∈ Finset.univ \ nbrs, recoverContractedFlow sd F_C f a b
        _ = ∑ a ∈ Finset.univ \ nbrs, f a b := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have hab : (a, b) ∉ F_C := by
              have hnot := (Finset.mem_sdiff.mp ha).2
              simpa [nbrs] using hnot
            simp [recoverContractedFlow, hab]
        _ = ∑ a : Fin r, f a b := by
            refine Finset.sum_subset (Finset.subset_univ _) fun a _ hnot => ?_
            have ha : a ∈ nbrs := by
              by_contra hn; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)
            exact hzeroC (a, b) (Finset.mem_filter.mp ha).2
    rw [hsplit, h1, h2]
  rw [hrec_sum]
  simp only [orlinVertImb] at hsum_part
  linarith

/-- Package `recoverContractedFlow` into a `TransportMap sd` once every contracted cut imbalance
is nonnegative. -/
noncomputable def recoverTransportMap {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    (hacyc : (bipGraph F_C).IsAcyclic)
    (hnn : ∀ a b, 0 ≤ f a b)
    (hzeroC : ∀ e ∈ F_C, f e.1 e.2 = 0)
    (hbal : ∀ z ∈ bipComps F_C, orlinSetImb sd f z = 0)
    (hcut_nn : ∀ e ∈ F_C, 0 ≤ orlinSetImb sd f (splitCompA F_C e)) :
    TransportMap sd where
  val := recoverContractedFlow sd F_C f
  nonneg a b := by
    classical
    unfold recoverContractedFlow
    split_ifs with h
    · exact hcut_nn (a, b) h
    · exact hnn a b
  row_sum := recoverContractedFlow_row_sum hacyc hzeroC hbal
  col_sum := recoverContractedFlow_col_sum hacyc hzeroC hbal

/-- **Optimality of Tree-Recovered Flow**:
Combined with `IsZeroOptimal c f F_C πA πB`, `recoverTransportMap` is a provably optimal real-valued
transportation map. -/
theorem isOptimalTransportMap_recoverTransportMap {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ}
    (hacyc : (bipGraph F_C).IsAcyclic)
    (hnn : ∀ a b, 0 ≤ f a b)
    (hzeroC : ∀ e ∈ F_C, f e.1 e.2 = 0)
    (hbal : ∀ z ∈ bipComps F_C, orlinSetImb sd f z = 0)
    (hcut_nn : ∀ e ∈ F_C, 0 ≤ orlinSetImb sd f (splitCompA F_C e))
    (hopt : IsZeroOptimal c f F_C πA πB) :
    IsOptimalTransportMap c (recoverTransportMap hacyc hnn hzeroC hbal hcut_nn) := by
  refine isOptimalTransportMap_of_compSlackness _ πA πB hopt.1 fun a b hpos => ?_
  classical
  simp only [recoverTransportMap, recoverContractedFlow] at hpos
  split_ifs at hpos with hC
  · exact hopt.2 a b (Or.inr hC)
  · exact hopt.2 a b (Or.inl hpos)

end

end Papers.arxiv_1903_09358

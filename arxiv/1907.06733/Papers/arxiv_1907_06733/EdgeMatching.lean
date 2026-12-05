module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Bonini, Conor Carroll, Uyen Dinh,
   Sydney Dye, Joshua Frederick, Erin Pearse, "Condensed Ricci Curvature of Complete and Strongly
   Regular Graphs", arXiv:1907.06733 (arXiv:1907.06733v1; Involve 13 (2020) 559-576, DOI
   https://doi.org/10.2140/involve.2020.13.559), https://arxiv.org/abs/1907.06733v1. Original paper
   copyright (c) 2019 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card

/-!
# Edge Matchings, Bipartite Subgraphs, and Alternating Paths

Formalization of finite edge matchings, maximum and perfect matchings between disjoint vertex sets,
bipartite neighbor sets, and alternating and augmenting walks and paths from Section 4 of Bonini,
Carroll, Dinh, Dye, Frederick, and Pearse, *Condensed Ricci Curvature of Complete and Strongly
Regular Graphs* (`arXiv:1907.06733v1`, `CompleteSRGraphRicci.tex`),
verified under standard Lean axioms on canonical `SimpleGraph.IsMatchingSet`,
`SimpleGraph.between`, `SimpleGraph.setNeighborSet`, `SimpleGraph.finsetNeighborFinset`, and
`SimpleGraph.Subgraph.IsPerfectMatching` carriers.

## Main declarations

- **Canonical matching API and bipartite cardinality bounds**:
  `Papers.arxiv_1907_06733.between_coe_eq_self`,
  `Papers.arxiv_1907_06733.isMatchingSet_coe_iff`,
  `Papers.arxiv_1907_06733.existsUnique_partner_of_isMatchingSet`,
  `Papers.arxiv_1907_06733.exists_equiv_matched_of_isMatchingSet`,
  `Papers.arxiv_1907_06733.card_filter_matched_left_eq`,
  `Papers.arxiv_1907_06733.card_filter_matched_right_eq`,
  `Papers.arxiv_1907_06733.card_le_left_of_isMatchingSet`,
  `Papers.arxiv_1907_06733.card_le_right_of_isMatchingSet`.
- **Maximum matchings, bipartite neighbors, and perfect bipartite matchings**:
  `Papers.arxiv_1907_06733.IsMaxEdgeMatching`,
  `Papers.arxiv_1907_06733.exists_isMaxEdgeMatching`,
  `Papers.arxiv_1907_06733.bipartiteNeighbors`,
  `Papers.arxiv_1907_06733.coe_bipartiteNeighbors`,
  `Papers.arxiv_1907_06733.bipartiteNeighbors_eq_inter_finsetNeighborFinset`,
  `Papers.arxiv_1907_06733.IsPerfectEdgeMatchingBetween`,
  `Papers.arxiv_1907_06733.IsPerfectEdgeMatchingBetween.exists_subgraph_isPerfectMatching`.
- **Alternating and augmenting walks and paths**:
  `Papers.arxiv_1907_06733.IsAlternatingWalk`,
  `Papers.arxiv_1907_06733.IsAlternatingPath`,
  `Papers.arxiv_1907_06733.IsAugmentingPath`,
  `Papers.arxiv_1907_06733.IsAlternatingPath.even_edge_notMem`,
  `Papers.arxiv_1907_06733.IsAlternatingPath.odd_edge_mem`,
  `Papers.arxiv_1907_06733.IsAlternatingPath.takeUntil`,
  `Papers.arxiv_1907_06733.IsAlternatingPath.concat`,
  `Papers.arxiv_1907_06733.IsAlternatingPath.concat_of_even_length`,
  `Papers.arxiv_1907_06733.IsAlternatingPath.concat_of_odd_length`.

## Source correspondence

- `CompleteSRGraphRicci.tex`:
  - Section 4 (, , , lines 353–369).
  - Subsection 4.1 (, bipartite neighbor set $\Gamma_T(W)$, lines 493–496).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1907_06733

open Finset SimpleGraph
open scoped BigOperators

/-! ### 1. Canonical Matching API, Bipartite Subgraphs, and Maximum/Perfect Matchings -/

section EdgeMatching

variable {V : Type*}

/-- If all edges of `H` run between `S` and `T`, then `H.between S T = H`. -/
theorem between_coe_eq_self {H : SimpleGraph V} {S T : Finset V}
    (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) :
    H.between (S : Set V) (T : Set V) = H := by
  ext u v; simp only [between_adj, SetLike.mem_coe]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hbip u v h⟩⟩

/-- Elementwise characterization of `G.IsMatchingSet (M : Set (Sym2 V))` for a `Finset (Sym2 V)`.
-/
theorem isMatchingSet_coe_iff (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    G.IsMatchingSet (M : Set (Sym2 V)) ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
        ∀ v : V, ∀ e₁ ∈ M, ∀ e₂ ∈ M, v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := by
  rw [SimpleGraph.isMatchingSet_iff]
  refine and_congr (by simp [Set.subset_def]) ⟨fun hp v e₁ h₁ e₂ h₂ hv₁ hv₂ ↦ ?_,
    fun h e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · by_contra hne
    exact Set.disjoint_left.mp (hp h₁ h₂ hne) hv₁ hv₂
  · exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (h v e₁ he₁ e₂ he₂ hv₁ hv₂)

theorem mem_edgeSet_of_isMatchingSet {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) {e : Sym2 V} (he : e ∈ M) : e ∈ G.edgeSet :=
  hM.1 he

theorem eq_of_mem_of_isMatchingSet {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) {v : V} {e₁ e₂ : Sym2 V}
    (h₁ : e₁ ∈ M) (h₂ : e₂ ∈ M) (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (hM.2 h₁ h₂ hne) hv₁ hv₂

theorem isMatchingSet_coe_subset {G : SimpleGraph V} {M₁ M₂ : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M₂ : Set (Sym2 V))) (hsub : M₁ ⊆ M₂) :
    G.IsMatchingSet (M₁ : Set (Sym2 V)) :=
  hM.mono (Finset.coe_subset.mpr hsub)

theorem isMatchingSet_coe_mono {G₁ G₂ : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G₁.IsMatchingSet (M : Set (Sym2 V))) (hle : G₁ ≤ G₂) :
    G₂.IsMatchingSet (M : Set (Sym2 V)) :=
  hM.of_le hle

theorem adj_of_mem_of_isMatchingSet {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) {u v : V} (h : s(u, v) ∈ M) : G.Adj u v :=
  hM.1 h

theorem ne_of_mem_of_isMatchingSet {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) {u v : V} (h : s(u, v) ∈ M) : u ≠ v :=
  (adj_of_mem_of_isMatchingSet hM h).ne

theorem eq_of_mk_mem_of_isMatchingSet {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) {v w₁ w₂ : V}
    (h₁ : s(v, w₁) ∈ M) (h₂ : s(v, w₂) ∈ M) : w₁ = w₂ :=
  Sym2.congr_right.mp (eq_of_mem_of_isMatchingSet hM h₁ h₂
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))

theorem exists_mk_mem_iff_exists_mem {M : Finset (Sym2 V)} {v : V} :
    (∃ e ∈ M, v ∈ e) ↔ ∃ w : V, s(v, w) ∈ M := by
  refine ⟨fun ⟨e, he, hve⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ⟨s(v, w), hw, Sym2.mem_mk_left v w⟩⟩
  rcases e with ⟨x, y⟩
  exact (Sym2.mem_iff.mp hve).elim (fun h ↦ ⟨y, h ▸ he⟩) (fun h ↦ ⟨x, Sym2.eq_swap ▸ h ▸ he⟩)

/-- In a matching, every matched vertex has a unique matching partner. -/
theorem existsUnique_partner_of_isMatchingSet {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) {v : V} (hv : ∃ e ∈ M, v ∈ e) :
    ∃! w : V, s(v, w) ∈ M :=
  let ⟨w, hw⟩ := exists_mk_mem_iff_exists_mem.mp hv
  ⟨w, hw, fun _ hw' ↦ eq_of_mk_mem_of_isMatchingSet hM hw' hw⟩

private noncomputable def matchedFilter (M : Finset (Sym2 V)) (U : Finset V) : Finset V := by
  classical exact U.filter fun v ↦ ∃ e ∈ M, v ∈ e

private lemma mem_matchedFilter {M : Finset (Sym2 V)} {U : Finset V} {v : V} :
    v ∈ matchedFilter M U ↔ v ∈ U ∧ ∃ e ∈ M, v ∈ e := by
  classical simp [matchedFilter]

private noncomputable def bipartitePartner {H : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (hdisj : Disjoint S T)
    (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
    (hM : H.IsMatchingSet (M : Set (Sym2 V))) (x : matchedFilter M S) : matchedFilter M T :=
  let huniq := existsUnique_partner_of_isMatchingSet hM (mem_matchedFilter.mp x.2).2
  have hyT : huniq.choose ∈ T :=
    (hbip x.1 huniq.choose (adj_of_mem_of_isMatchingSet hM huniq.choose_spec.1)).elim
      (·.2) (fun h ↦ (Finset.disjoint_left.mp hdisj (mem_matchedFilter.mp x.2).1 h.1).elim)
  ⟨huniq.choose, mem_matchedFilter.mpr
    ⟨hyT, s(x.1, huniq.choose), huniq.choose_spec.1, Sym2.mem_mk_right _ _⟩⟩

private lemma bipartitePartner_mk_mem {H : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (hdisj : Disjoint S T)
    (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
    (hM : H.IsMatchingSet (M : Set (Sym2 V))) (x : matchedFilter M S) :
    s(x.1, (bipartitePartner hdisj hbip hM x).1) ∈ M :=
  (existsUnique_partner_of_isMatchingSet hM (mem_matchedFilter.mp x.2).2).choose_spec.1

/-- An edge matching in a bipartite graph induces a bijection between the matched vertices of
the two parts. -/
theorem exists_equiv_matched_of_isMatchingSet {H : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (hdisj : Disjoint S T)
    (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
    (hM : H.IsMatchingSet (M : Set (Sym2 V))) :
    ∃ f : (by classical exact S.filter fun v ↦ ∃ e ∈ M, v ∈ e : Finset V) ≃
        (by classical exact T.filter fun v ↦ ∃ e ∈ M, v ∈ e : Finset V),
      ∀ x, s(x.1, (f x).1) ∈ M := by
  have hbip' : ∀ u v, H.Adj u v → (u ∈ T ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ T) :=
    fun _ _ h ↦ (hbip _ _ h).symm
  let toF := bipartitePartner hdisj hbip hM
  let invF := bipartitePartner hdisj.symm hbip' hM
  refine ⟨⟨toF, invF, fun x ↦ Subtype.ext (eq_of_mk_mem_of_isMatchingSet hM
      (bipartitePartner_mk_mem hdisj.symm hbip' hM (toF x))
      (Sym2.eq_swap ▸ bipartitePartner_mk_mem hdisj hbip hM x)),
    fun y ↦ Subtype.ext (eq_of_mk_mem_of_isMatchingSet hM
      (bipartitePartner_mk_mem hdisj hbip hM (invF y))
      (Sym2.eq_swap ▸ bipartitePartner_mk_mem hdisj.symm hbip' hM y))⟩,
    bipartitePartner_mk_mem hdisj hbip hM⟩

/-- In a bipartite graph on disjoint parts `S` and `T`, the number of matched vertices in `S`
equals the number of edges in the matching. -/
theorem card_filter_matched_left_eq {H : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (hdisj : Disjoint S T)
    (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
    (hM : H.IsMatchingSet (M : Set (Sym2 V))) :
    (by classical exact S.filter fun v ↦ ∃ e ∈ M, v ∈ e : Finset V).card = M.card := by
  classical
  change (matchedFilter M S).card = M.card
  obtain ⟨f, hf⟩ := exists_equiv_matched_of_isMatchingSet hdisj hbip hM
  refine Finset.card_bij (fun v hv ↦ s(v, (f ⟨v, hv⟩).1)) (fun _ hv ↦ hf ⟨_, hv⟩) ?_ ?_
  · intro v₁ hv₁ v₂ hv₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact (Finset.disjoint_left.mp hdisj (mem_matchedFilter.mp hv₁).1
        (h ▸ (mem_matchedFilter.mp (f ⟨v₂, hv₂⟩).2).1)).elim
  · intro e he; rcases e with ⟨u, v⟩
    rcases hbip u v (adj_of_mem_of_isMatchingSet hM he) with ⟨huS, _⟩ | ⟨_, hvS⟩
    · have huM : u ∈ matchedFilter M S :=
        mem_matchedFilter.mpr ⟨huS, s(u, v), he, Sym2.mem_mk_left u v⟩
      exact ⟨u, huM, by rw [eq_of_mk_mem_of_isMatchingSet hM (hf ⟨u, huM⟩) he]⟩
    · have he' : s(v, u) ∈ M := Sym2.eq_swap ▸ he
      have hvM : v ∈ matchedFilter M S :=
        mem_matchedFilter.mpr ⟨hvS, s(v, u), he', Sym2.mem_mk_left v u⟩
      exact ⟨v, hvM, by rw [eq_of_mk_mem_of_isMatchingSet hM (hf ⟨v, hvM⟩) he', Sym2.eq_swap]⟩

/-- In a bipartite graph on disjoint parts `S` and `T`, the number of matched vertices in `T`
equals the number of edges in the matching. -/
theorem card_filter_matched_right_eq {H : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (hdisj : Disjoint S T)
    (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
    (hM : H.IsMatchingSet (M : Set (Sym2 V))) :
    (by classical exact T.filter fun v ↦ ∃ e ∈ M, v ∈ e : Finset V).card = M.card :=
  card_filter_matched_left_eq hdisj.symm (fun u v h ↦ (hbip u v h).symm) hM

/-- In a bipartite graph on disjoint parts `S` and `T`, every edge matching has size at most
`S.card`. -/
theorem card_le_left_of_isMatchingSet {H : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (hdisj : Disjoint S T)
    (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
    (hM : H.IsMatchingSet (M : Set (Sym2 V))) : M.card ≤ S.card := by
  classical
  rw [← card_filter_matched_left_eq hdisj hbip hM]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- In a bipartite graph on disjoint parts `S` and `T`, every edge matching has size at most
`T.card`. -/
theorem card_le_right_of_isMatchingSet {H : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (hdisj : Disjoint S T)
    (hbip : ∀ u v, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
    (hM : H.IsMatchingSet (M : Set (Sym2 V))) : M.card ≤ T.card :=
  card_le_left_of_isMatchingSet hdisj.symm (fun u v h ↦ (hbip u v h).symm) hM

/-- An edge matching `M` of `G` is a maximum edge matching if every edge matching of `G` has
cardinality at most `M.card`. -/
def IsMaxEdgeMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  G.IsMatchingSet (M : Set (Sym2 V)) ∧
    ∀ M' : Finset (Sym2 V), G.IsMatchingSet (M' : Set (Sym2 V)) → M'.card ≤ M.card

theorem isMaxEdgeMatching_def (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsMaxEdgeMatching G M ↔
      G.IsMatchingSet (M : Set (Sym2 V)) ∧
        ∀ M' : Finset (Sym2 V), G.IsMatchingSet (M' : Set (Sym2 V)) → M'.card ≤ M.card :=
  Iff.rfl

theorem IsMaxEdgeMatching.isMatchingSet {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMaxEdgeMatching G M) : G.IsMatchingSet (M : Set (Sym2 V)) := hM.1

theorem IsMaxEdgeMatching.card_le {G : SimpleGraph V} {M M' : Finset (Sym2 V)}
    (hM : IsMaxEdgeMatching G M) (hM' : G.IsMatchingSet (M' : Set (Sym2 V))) :
    M'.card ≤ M.card :=
  hM.2 M' hM'

/-- Every finite simple graph has a maximum edge matching. -/
theorem exists_isMaxEdgeMatching [Finite V] (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), IsMaxEdgeMatching G M := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image G.matchingFinsets Finset.card
    ⟨∅, G.empty_mem_matchingFinsets⟩
  exact ⟨M, (G.mem_matchingFinsets M).mp hM,
    fun M' hM' ↦ hmax M' ((G.mem_matchingFinsets M').mpr hM')⟩

/-- The finset of vertices in `T` adjacent in `H` to at least one vertex in `W`. -/
noncomputable def bipartiteNeighbors (H : SimpleGraph V) (T W : Finset V) : Finset V := by
  classical exact T.filter fun v ↦ ∃ w ∈ W, H.Adj v w

@[simp, grind =] theorem mem_bipartiteNeighbors {H : SimpleGraph V} {T W : Finset V} {v : V} :
    v ∈ bipartiteNeighbors H T W ↔ v ∈ T ∧ ∃ w ∈ W, H.Adj v w := by
  classical simp [bipartiteNeighbors]

theorem bipartiteNeighbors_subset {H : SimpleGraph V} {T W : Finset V} :
    bipartiteNeighbors H T W ⊆ T := fun _ hv ↦ (mem_bipartiteNeighbors.mp hv).1

@[simp] theorem bipartiteNeighbors_empty_left (H : SimpleGraph V) (W : Finset V) :
    bipartiteNeighbors H ∅ W = ∅ := by ext v; simp

@[simp] theorem bipartiteNeighbors_empty_right (H : SimpleGraph V) (T : Finset V) :
    bipartiteNeighbors H T ∅ = ∅ := by ext v; simp

theorem bipartiteNeighbors_mono {H : SimpleGraph V} {T W₁ W₂ : Finset V} (hsub : W₁ ⊆ W₂) :
    bipartiteNeighbors H T W₁ ⊆ bipartiteNeighbors H T W₂ := fun _ hv ↦ by
  obtain ⟨hvT, w, hw, hadj⟩ := mem_bipartiteNeighbors.mp hv
  exact mem_bipartiteNeighbors.mpr ⟨hvT, w, hsub hw, hadj⟩

@[simp, norm_cast] theorem coe_bipartiteNeighbors (H : SimpleGraph V) (T W : Finset V) :
    (bipartiteNeighbors H T W : Set V) = (T : Set V) ∩ H.setNeighborSet (W : Set V) := by
  ext v
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_bipartiteNeighbors, mem_setNeighborSet]
  exact ⟨fun ⟨hvT, w, hwW, hvw⟩ ↦ ⟨hvT, w, hwW, hvw.symm⟩,
    fun ⟨hvT, w, hwW, hwv⟩ ↦ ⟨hvT, w, hwW, hwv.symm⟩⟩

theorem bipartiteNeighbors_eq_inter_finsetNeighborFinset [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (T W : Finset V) :
    bipartiteNeighbors H T W = T ∩ H.finsetNeighborFinset W := by
  rw [← Finset.coe_inj, coe_bipartiteNeighbors, Finset.coe_inter, coe_finsetNeighborFinset]

/-- An edge set `M` is a perfect edge matching of `G` between disjoint vertex subsets `S` and `T`
if `M` is a matching set of `G.between (S : Set V) (T : Set V)` covering every vertex of `S` and
`T`. -/
def IsPerfectEdgeMatchingBetween (G : SimpleGraph V) (S T : Finset V)
    (M : Finset (Sym2 V)) : Prop :=
  Disjoint S T ∧ (G.between (S : Set V) (T : Set V)).IsMatchingSet (M : Set (Sym2 V)) ∧
    (∀ s ∈ S, ∃ e ∈ M, s ∈ e) ∧ (∀ t ∈ T, ∃ e ∈ M, t ∈ e)

theorem isPerfectEdgeMatchingBetween_def (G : SimpleGraph V) (S T : Finset V)
    (M : Finset (Sym2 V)) :
    IsPerfectEdgeMatchingBetween G S T M ↔
      Disjoint S T ∧ (G.between (S : Set V) (T : Set V)).IsMatchingSet (M : Set (Sym2 V)) ∧
        (∀ s ∈ S, ∃ e ∈ M, s ∈ e) ∧ (∀ t ∈ T, ∃ e ∈ M, t ∈ e) := Iff.rfl

theorem IsPerfectEdgeMatchingBetween.disjoint {G : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (h : IsPerfectEdgeMatchingBetween G S T M) : Disjoint S T := h.1

theorem IsPerfectEdgeMatchingBetween.isMatchingSet_between {G : SimpleGraph V}
    {S T : Finset V} {M : Finset (Sym2 V)} (h : IsPerfectEdgeMatchingBetween G S T M) :
    (G.between (S : Set V) (T : Set V)).IsMatchingSet (M : Set (Sym2 V)) := h.2.1

theorem IsPerfectEdgeMatchingBetween.isMatchingSet {G : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (h : IsPerfectEdgeMatchingBetween G S T M) :
    G.IsMatchingSet (M : Set (Sym2 V)) :=
  h.2.1.of_le between_le

theorem IsPerfectEdgeMatchingBetween.matched_left {G : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (h : IsPerfectEdgeMatchingBetween G S T M) {s : V} (hs : s ∈ S) :
    ∃ e ∈ M, s ∈ e := h.2.2.1 s hs

theorem IsPerfectEdgeMatchingBetween.matched_right {G : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (h : IsPerfectEdgeMatchingBetween G S T M) {t : V} (ht : t ∈ T) :
    ∃ e ∈ M, t ∈ e := h.2.2.2 t ht

theorem IsPerfectEdgeMatchingBetween.card_eq_left {G : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (h : IsPerfectEdgeMatchingBetween G S T M) : M.card = S.card := by
  classical
  have hcard := card_filter_matched_left_eq h.disjoint (fun _ _ hadj ↦ (between_adj.mp hadj).2)
    h.isMatchingSet_between
  have hfilt : (S.filter fun v ↦ ∃ e ∈ M, v ∈ e) = S := by
    ext s; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact h.matched_left
  rw [hfilt] at hcard; exact hcard.symm

theorem IsPerfectEdgeMatchingBetween.card_eq_right {G : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (h : IsPerfectEdgeMatchingBetween G S T M) : M.card = T.card := by
  classical
  have hcard := card_filter_matched_right_eq h.disjoint (fun _ _ hadj ↦ (between_adj.mp hadj).2)
    h.isMatchingSet_between
  have hfilt : (T.filter fun v ↦ ∃ e ∈ M, v ∈ e) = T := by
    ext t; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact h.matched_right
  rw [hfilt] at hcard; exact hcard.symm

theorem IsPerfectEdgeMatchingBetween.card_left_eq_right {G : SimpleGraph V} {S T : Finset V}
    {M : Finset (Sym2 V)} (h : IsPerfectEdgeMatchingBetween G S T M) : S.card = T.card :=
  h.card_eq_left.symm.trans h.card_eq_right

theorem IsPerfectEdgeMatchingBetween.isMaxEdgeMatching_between {G : SimpleGraph V}
    {S T : Finset V} {M : Finset (Sym2 V)} (h : IsPerfectEdgeMatchingBetween G S T M) :
    IsMaxEdgeMatching (G.between (S : Set V) (T : Set V)) M :=
  ⟨h.isMatchingSet_between, fun _ hM' ↦ h.card_eq_left.symm ▸
    card_le_left_of_isMatchingSet h.disjoint (fun _ _ hadj ↦ (between_adj.mp hadj).2) hM'⟩

/-- A `IsPerfectEdgeMatchingBetween G S T M` yields a canonical Mathlib
`SimpleGraph.Subgraph.IsPerfectMatching` on `(G.between S T).induce (S ∪ T)`. -/
theorem IsPerfectEdgeMatchingBetween.exists_subgraph_isPerfectMatching {G : SimpleGraph V}
    {S T : Finset V} {M : Finset (Sym2 V)} (h : IsPerfectEdgeMatchingBetween G S T M) :
    ∃ K : ((G.between (S : Set V) (T : Set V)).induce (S ∪ T : Set V)).Subgraph,
      K.IsPerfectMatching := by
  refine ⟨{
    verts := Set.univ
    Adj := fun u v ↦ s(u.1, v.1) ∈ M
    adj_sub := fun {u v} huv ↦ SimpleGraph.induce_adj.mpr
      (adj_of_mem_of_isMatchingSet h.isMatchingSet_between huv)
    edge_vert := fun _ ↦ Set.mem_univ _
    symm.symm := fun {u v} huv ↦ by rwa [Sym2.eq_swap] }, ?_⟩
  rw [Subgraph.isPerfectMatching_iff]
  rintro ⟨u, hu⟩
  have hum : ∃ e ∈ M, u ∈ e := hu.elim h.matched_left h.matched_right
  obtain ⟨w, hw, huniq⟩ := existsUnique_partner_of_isMatchingSet h.isMatchingSet_between hum
  have hwST : w ∈ (S ∪ T : Set V) := by
    rcases (between_adj.mp (adj_of_mem_of_isMatchingSet h.isMatchingSet_between hw)).2 with
      ⟨_, hwT⟩ | ⟨_, hwS⟩
    · exact Or.inr hwT
    · exact Or.inl hwS
  exact ⟨⟨w, hwST⟩, hw, fun ⟨y, _⟩ hy ↦ Subtype.ext (huniq y hy)⟩

end EdgeMatching

/-! ### 2. Alternating and Augmenting Walks and Paths -/

section AlternatingPaths

variable {V : Type*} {G : SimpleGraph V}

/-- A walk `p : G.Walk u v` is `M`-alternating if consecutive edges along `p` alternate between
`M` and `Mᶜ`. -/
def IsAlternatingWalk {u v : V} (M : Finset (Sym2 V)) (p : G.Walk u v) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < p.edges.length) → (p.edges[i + 1] ∈ M ↔ p.edges[i] ∉ M)

theorem isAlternatingWalk_def {u v : V} (M : Finset (Sym2 V)) (p : G.Walk u v) :
    IsAlternatingWalk M p ↔
      ∀ i : ℕ, (hi : i + 1 < p.edges.length) → (p.edges[i + 1] ∈ M ↔ p.edges[i] ∉ M) := Iff.rfl

@[simp] theorem isAlternatingWalk_nil (u : V) (M : Finset (Sym2 V)) :
    IsAlternatingWalk M (Walk.nil : G.Walk u u) := fun _ hi ↦ by simp at hi

theorem IsAlternatingWalk.of_adj {u v : V} {M : Finset (Sym2 V)} (hadj : G.Adj u v) :
    IsAlternatingWalk M hadj.toWalk := fun _ hi ↦ by simp at hi

/-- A walk `p : G.Walk u v` is an `M`-alternating path if it is a path, its initial vertex `u`
is unmatched by `M`, and consecutive edges along `p` alternate between `M` and `Mᶜ`. -/
def IsAlternatingPath {u v : V} (M : Finset (Sym2 V)) (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ¬ (∃ e ∈ M, u ∈ e) ∧ IsAlternatingWalk M p

theorem isAlternatingPath_def {u v : V} (M : Finset (Sym2 V)) (p : G.Walk u v) :
    IsAlternatingPath M p ↔ p.IsPath ∧ ¬ (∃ e ∈ M, u ∈ e) ∧ IsAlternatingWalk M p := Iff.rfl

theorem isAlternatingPath_iff {u v : V} (M : Finset (Sym2 V)) (p : G.Walk u v) :
    IsAlternatingPath M p ↔ p.IsPath ∧ ¬ (∃ e ∈ M, u ∈ e) ∧
      ∀ i : ℕ, (hi : i + 1 < p.edges.length) → (p.edges[i + 1] ∈ M ↔ p.edges[i] ∉ M) := Iff.rfl

theorem IsAlternatingPath.isPath {u v : V} {M : Finset (Sym2 V)} {p : G.Walk u v}
    (hp : IsAlternatingPath M p) : p.IsPath := hp.1

theorem IsAlternatingPath.not_matched_start {u v : V} {M : Finset (Sym2 V)} {p : G.Walk u v}
    (hp : IsAlternatingPath M p) : ¬ (∃ e ∈ M, u ∈ e) := hp.2.1

theorem IsAlternatingPath.isAlternatingWalk {u v : V} {M : Finset (Sym2 V)} {p : G.Walk u v}
    (hp : IsAlternatingPath M p) : IsAlternatingWalk M p := hp.2.2

theorem IsAlternatingPath.step {u v : V} {M : Finset (Sym2 V)} {p : G.Walk u v}
    (hp : IsAlternatingPath M p) (i : ℕ) (hi : i + 1 < p.edges.length) :
    p.edges[i + 1] ∈ M ↔ p.edges[i] ∉ M := hp.2.2 i hi

/-- An `M`-augmenting path is an `M`-alternating path whose terminal vertex is also unmatched
by `M`. -/
def IsAugmentingPath {u v : V} (M : Finset (Sym2 V)) (p : G.Walk u v) : Prop :=
  IsAlternatingPath M p ∧ ¬ (∃ e ∈ M, v ∈ e)

theorem isAugmentingPath_def {u v : V} (M : Finset (Sym2 V)) (p : G.Walk u v) :
    IsAugmentingPath M p ↔ IsAlternatingPath M p ∧ ¬ (∃ e ∈ M, v ∈ e) := Iff.rfl

theorem IsAugmentingPath.isAlternatingPath {u v : V} {M : Finset (Sym2 V)} {p : G.Walk u v}
    (hp : IsAugmentingPath M p) : IsAlternatingPath M p := hp.1

theorem IsAugmentingPath.not_matched_end {u v : V} {M : Finset (Sym2 V)} {p : G.Walk u v}
    (hp : IsAugmentingPath M p) : ¬ (∃ e ∈ M, v ∈ e) := hp.2

@[simp] theorem isAlternatingPath_nil_iff {u : V} {M : Finset (Sym2 V)} :
    IsAlternatingPath M (Walk.nil : G.Walk u u) ↔ ¬ (∃ e ∈ M, u ∈ e) := by
  simp [isAlternatingPath_def]

theorem IsAlternatingPath.nil {u : V} {M : Finset (Sym2 V)}
    (hu : ¬ (∃ e ∈ M, u ∈ e)) : IsAlternatingPath M (Walk.nil : G.Walk u u) :=
  ⟨Walk.IsPath.nil, hu, isAlternatingWalk_nil u M⟩

@[simp] theorem isAugmentingPath_nil_iff {u : V} {M : Finset (Sym2 V)} :
    IsAugmentingPath M (Walk.nil : G.Walk u u) ↔ ¬ (∃ e ∈ M, u ∈ e) := by
  simp [isAugmentingPath_def]

theorem IsAugmentingPath.nil {u : V} {M : Finset (Sym2 V)}
    (hu : ¬ (∃ e ∈ M, u ∈ e)) : IsAugmentingPath M (Walk.nil : G.Walk u u) :=
  ⟨IsAlternatingPath.nil hu, hu⟩

theorem IsAlternatingPath.of_adj {u v : V} {M : Finset (Sym2 V)} (hadj : G.Adj u v)
    (hu : ¬ (∃ e ∈ M, u ∈ e)) : IsAlternatingPath M hadj.toWalk :=
  ⟨Walk.IsPath.of_adj hadj, hu, IsAlternatingWalk.of_adj hadj⟩

theorem IsAugmentingPath.of_adj {u v : V} {M : Finset (Sym2 V)} (hadj : G.Adj u v)
    (hu : ¬ (∃ e ∈ M, u ∈ e)) (hv : ¬ (∃ e ∈ M, v ∈ e)) :
    IsAugmentingPath M hadj.toWalk :=
  ⟨IsAlternatingPath.of_adj hadj hu, hv⟩

/-- The first edge of a nontrivial alternating path does not belong to the matching. -/
theorem IsAlternatingPath.first_edge_notMem {u v : V} {p : G.Walk u v}
    {M : Finset (Sym2 V)} (hp : IsAlternatingPath M p) (h0 : 0 < p.edges.length) :
    p.edges[0] ∉ M := fun hmem ↦ by
  have hedge : p.edges[0] = s(u, p.getVert 1) := by
    simpa [Walk.getVert_zero] using p.getElem_edges h0
  exact hp.2.1 ⟨p.edges[0], hmem, hedge ▸ Sym2.mem_mk_left u (p.getVert 1)⟩

/-- Along an alternating path, the `i`-th edge lies in `M` if and only if `i` is odd. -/
theorem IsAlternatingPath.getElem_mem_iff_odd {u v : V} {p : G.Walk u v}
    {M : Finset (Sym2 V)} (hp : IsAlternatingPath M p) {i : ℕ} (hi : i < p.edges.length) :
    p.edges[i] ∈ M ↔ Odd i := by
  induction i with
  | zero => simpa using hp.first_edge_notMem hi
  | succ i ih =>
    rw [hp.2.2 i hi, ih (Nat.lt_of_succ_lt hi), Nat.not_odd_iff_even, Nat.odd_add_one,
      Nat.not_odd_iff_even]

/-- Every even-indexed edge along an alternating path is outside the matching. -/
theorem IsAlternatingPath.even_edge_notMem {u v : V} {p : G.Walk u v}
    {M : Finset (Sym2 V)} (hp : IsAlternatingPath M p) {i : ℕ} (hi : i < p.edges.length)
    (heven : Even i) : p.edges[i] ∉ M := by
  rw [hp.getElem_mem_iff_odd hi, Nat.not_odd_iff_even]; exact heven

/-- Every odd-indexed edge along an alternating path belongs to the matching. -/
theorem IsAlternatingPath.odd_edge_mem {u v : V} {p : G.Walk u v}
    {M : Finset (Sym2 V)} (hp : IsAlternatingPath M p) {i : ℕ} (hi : i < p.edges.length)
    (hodd : Odd i) : p.edges[i] ∈ M := (hp.getElem_mem_iff_odd hi).mpr hodd

/-- Any prefix `p.takeUntil w hw` of an alternating path `p` is again an alternating path. -/
theorem IsAlternatingPath.takeUntil [DecidableEq V] {u v w : V} {p : G.Walk u v}
    {M : Finset (Sym2 V)} (hp : IsAlternatingPath M p) (hw : w ∈ p.support) :
    IsAlternatingPath M (p.takeUntil w hw) := by
  have hpre := p.edges_takeUntil_prefix_edges hw
  refine ⟨Walk.IsPath.mk' ((p.support_takeUntil_prefix_support hw).nodup hp.1.support_nodup),
    hp.2.1, fun i hi ↦ ?_⟩
  rw [hpre.getElem hi, hpre.getElem (Nat.lt_of_succ_lt hi)]
  exact hp.2.2 i (lt_of_lt_of_le hi hpre.length_le)

/-- Extending an alternating path `p` by an edge `hadj : G.Adj v w` to a vertex `w ∉ p.support`
yields an alternating path whenever `s(v, w) ∈ M` alternates with the last edge of `p`. -/
theorem IsAlternatingPath.concat {u v w : V} {p : G.Walk u v} {M : Finset (Sym2 V)}
    (hp : IsAlternatingPath M p) (hadj : G.Adj v w) (hw : w ∉ p.support)
    (halt : ∀ h : 0 < p.edges.length,
      s(v, w) ∈ M ↔ p.edges[p.edges.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) ∉ M) :
    IsAlternatingPath M (p.concat hadj) := by
  refine ⟨hp.1.concat hw hadj, hp.2.1, fun i hi ↦ ?_⟩
  have hlen : (p.concat hadj).edges.length = p.edges.length + 1 := by simp
  have hi_lt : i < p.edges.length := by omega
  have hconcat_eq : (p.concat hadj).edges = p.edges ++ [s(v, w)] := by simp [Walk.edges_concat]
  by_cases hi1 : i + 1 < p.edges.length
  · simp only [hconcat_eq, List.getElem_append_left hi1, List.getElem_append_left hi_lt]
    exact hp.2.2 i hi1
  · have hpos : 0 < p.edges.length := Nat.zero_lt_of_lt hi_lt
    have hlast_lt : p.edges.length - 1 < p.edges.length := Nat.sub_lt hpos Nat.zero_lt_one
    have hieq : i = p.edges.length - 1 := by omega
    have hisucc : i + 1 = p.edges.length := by omega
    have h1 : (p.concat hadj).edges[i + 1]'hi = s(v, w) := by simp [hconcat_eq, hisucc]
    have h2 : (p.concat hadj).edges[i]'(Nat.lt_of_succ_lt hi) =
        p.edges[p.edges.length - 1]'hlast_lt := by
      simp only [hconcat_eq, hieq]; exact List.getElem_append_left hlast_lt
    rw [h1, h2]; exact halt hpos

/-- Extending an even-length alternating path in an edge matching by an edge to a fresh vertex
always yields an alternating path. -/
theorem IsAlternatingPath.concat_of_even_length {u v w : V} {p : G.Walk u v}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hp : IsAlternatingPath M p) (hadj : G.Adj v w) (hw : w ∉ p.support)
    (heven : Even p.length) :
    IsAlternatingPath M (p.concat hadj) := by
  refine hp.concat hadj hw fun hpos ↦ ?_
  have hlen : p.edges.length = p.length := p.length_edges
  have hlt : p.edges.length - 1 < p.edges.length := Nat.sub_lt hpos Nat.zero_lt_one
  have hodd : Odd (p.edges.length - 1) := by
    rw [hlen]; rcases heven with ⟨k, hk⟩; have : 0 < k := by rw [hlen] at hpos; omega
    exact ⟨k - 1, by omega⟩
  have hlast : p.edges[p.edges.length - 1]'hlt ∈ M := hp.odd_edge_mem hlt hodd
  have hnot : s(v, w) ∉ M := fun hmem ↦ by
    have hedge : p.edges[p.edges.length - 1]'hlt = s(p.penultimate, v) := by
      have h1 : p.length - 1 + 1 = p.length := by rw [← hlen]; omega
      rw [p.getElem_edges hlt]; simp [Walk.penultimate, hlen, h1]
    have hne : p.penultimate ≠ w := fun h ↦ hw (h ▸ p.getVert_mem_support (p.length - 1))
    exact hne (eq_of_mk_mem_of_isMatchingSet hM (Sym2.eq_swap ▸ (hedge ▸ hlast)) hmem)
  exact iff_of_false hnot (not_not.mpr hlast)

/-- Extending an odd-length alternating path by a matching edge to a fresh vertex yields an
alternating path. -/
theorem IsAlternatingPath.concat_of_odd_length {u v w : V} {p : G.Walk u v}
    {M : Finset (Sym2 V)} (hp : IsAlternatingPath M p) (hadj : G.Adj v w)
    (hw : w ∉ p.support) (hodd : Odd p.length) (hmem : s(v, w) ∈ M) :
    IsAlternatingPath M (p.concat hadj) := by
  refine hp.concat hadj hw fun hpos ↦ ?_
  have hlt : p.edges.length - 1 < p.edges.length := Nat.sub_lt hpos Nat.zero_lt_one
  have heven : Even (p.edges.length - 1) := by
    rw [p.length_edges]; rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  exact iff_of_true hmem (hp.even_edge_notMem hlt heven)

/-- Along a simple path `p`, vertex `p.getVert j` (`j ≤ p.length`) lies in the `i`-th edge
`p.edges[i]` if and only if `j = i` or `j = i + 1`. -/
theorem mem_getElem_edges_iff_of_isPath {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i < p.edges.length) (hj : j ≤ p.length) :
    p.getVert j ∈ p.edges[i] ↔ j = i ∨ j = i + 1 := by
  rw [p.getElem_edges hi, Sym2.mem_iff]
  have hi0 : i ≤ p.length := le_of_lt (p.length_edges ▸ hi)
  have hi1 : i + 1 ≤ p.length := p.length_edges ▸ hi
  exact ⟨fun h ↦ h.imp (hp.getVert_injOn hj hi0) (hp.getVert_injOn hj hi1),
    fun h ↦ h.elim (· ▸ Or.inl rfl) (· ▸ Or.inr rfl)⟩

end AlternatingPaths

end Papers.arxiv_1907_06733

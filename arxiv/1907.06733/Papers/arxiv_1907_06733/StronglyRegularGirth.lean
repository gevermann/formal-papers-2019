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
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.ConferenceGraph
public import Papers.arxiv_1907_06733.MooreGirthFive
public import Papers.arxiv_1907_06733.StronglyRegularMatching

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular

/-!
# Condensed Ricci Curvature of Strongly Regular Graphs of Girths 4 and 5, and Conference Graphs

Formalization of the explicit condensed Ricci curvature formulas for strongly regular graphs of
girth `5` and girth `4`, the classification of nonnegatively curved strongly regular graphs of
girth `5` (`cycleGraph 5` and `petersenGraph`), and the conference-graph conjecture and
perfect-matching reduction (connecting `condensedRicci` to the canonical
`SimpleGraph.ConferenceGraphRicciConjectureAt` and `SimpleGraph.ConferenceGraphRicciConjecture`)
from Section 1 and Subsection 4.1 of Bonini,
Carroll, Dinh, Dye, Frederick, and Pearse, *Condensed Ricci Curvature of Complete and Strongly
Regular Graphs* (`arXiv:1907.06733v1`), proved under standard Lean axioms.

## Main declarations

- **Girth-`5` curvature formula and nonnegative-curvature classification**:
  `Papers.arxiv_1907_06733.isMaxEdgeMatching_empty_of_girth_five`,
  `Papers.arxiv_1907_06733.altReachable_exclNeighborRight_eq_self_of_girth_five`,
  `Papers.arxiv_1907_06733.altReachable_exclNeighborLeft_eq_empty_of_girth_five`,
  `Papers.arxiv_1907_06733.condensedRicci_of_girth_five`,
  `Papers.arxiv_1907_06733.condensedRicci_cycleGraph_five`,
  `Papers.arxiv_1907_06733.condensedRicci_petersenGraph`,
  `Papers.arxiv_1907_06733.nonneg_condensedRicci_of_girth_five_iff`.
- **Girth-`4` perfect matchings and curvature formula**:
  `Papers.arxiv_1907_06733.exists_isPerfectEdgeMatchingBetween_of_girth_four`,
  `Papers.arxiv_1907_06733.condensedRicci_of_girth_four`,
  `Papers.arxiv_1907_06733.condensedRicci_pos_of_girth_four`.
- **Conference-graph conjecture equivalences and perfect-matching reduction**:
  `Papers.arxiv_1907_06733.conferenceGraphRicciConjectureAt_iff_condensedRicci`,
  `Papers.arxiv_1907_06733.conferenceGraphRicciConjecture_iff_condensedRicci`,
  `Papers.arxiv_1907_06733.condensedRicci_conference_of_perfectMatching`,
  `Papers.arxiv_1907_06733.half_lt_condensedRicci_conference_of_perfectMatching`,
  `Papers.arxiv_1907_06733.half_lt_condensedRicci_of_conferenceGraphRicciConjecture`,
  `Papers.arxiv_1907_06733.condensedRicci_pos_of_conferenceGraphRicciConjecture`.

## Source correspondence

- `CompleteSRGraphRicci.tex`:
  - Section 1 (, ,
    lines 108–121) and Subsection 4.1 (, lines 479–491):
    `isMaxEdgeMatching_empty_of_girth_five`,
    `altReachable_exclNeighborRight_eq_self_of_girth_five`,
    `altReachable_exclNeighborLeft_eq_empty_of_girth_five`,
    `condensedRicci_of_girth_five`, `condensedRicci_cycleGraph_five`,
    `condensedRicci_petersenGraph`, `nonneg_condensedRicci_of_girth_five_iff`.
  - Section 1 (, lines 122–129) and Subsection 4.1
    (, lines 505–518):
    `exists_isPerfectEdgeMatchingBetween_of_girth_four`,
    `condensedRicci_of_girth_four`, `condensedRicci_pos_of_girth_four`.
  - Section 1 (, lines 132–139):
    `conferenceGraphRicciConjectureAt_iff_condensedRicci`,
    `conferenceGraphRicciConjecture_iff_condensedRicci`,
    `condensedRicci_conference_of_perfectMatching`,
    `half_lt_condensedRicci_conference_of_perfectMatching`,
    `half_lt_condensedRicci_of_conferenceGraphRicciConjecture`,
    `condensedRicci_pos_of_conferenceGraphRicciConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1907_06733

open Finset SimpleGraph
open scoped BigOperators

/-! ### 1. Strongly Regular Graphs of Girth 5 and Nonnegative-Curvature Classification -/

section GirthFive

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma not_adj_exclNeighbor_of_girth_five (hg : G.egirth = 5) {x y u v : V}
    (hxy : G.Adj x y) (hu : u ∈ exclNeighborLeft G x y) (hv : v ∈ exclNeighborRight G x y) :
    ¬ G.Adj u v := fun hadj ↦ by
  have hxu : G.Adj x u := ((mem_exclNeighborLeft_iff G).1 hu).1
  have huy_ne : u ≠ y := ((mem_exclNeighborLeft_iff G).1 hu).2.2
  have hyv : G.Adj y v := ((mem_exclNeighborRight_iff G).1 hv).1
  have hvx_ne : v ≠ x := ((mem_exclNeighborRight_iff G).1 hv).2.2
  have huv_ne : u ≠ v := hadj.ne
  let c : G.Walk x x := .cons hxu (.cons hadj (.cons hyv.symm (.cons hxy.symm .nil)))
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp [Walk.isPath_def, hxu.ne.symm, huv_ne, hyv.ne.symm, hxy.ne.symm, hvx_ne, huy_ne]
    · simp [hxu.ne, hvx_ne.symm, hxy.ne, huy_ne]
  have hle : (5 : ℕ∞) ≤ 4 := hg.ge.trans (by simpa [c] using hc.egirth_le_length)
  exact absurd hle (by decide)

/-- Across any edge `G.Adj x y` of a graph with extended girth `5`, there are no edges between
`exclNeighborLeft G x y` and `exclNeighborRight G x y`, so `∅` is a maximum edge matching. -/
theorem isMaxEdgeMatching_empty_of_girth_five (hg : G.egirth = 5) {x y : V} (hxy : G.Adj x y) :
    IsMaxEdgeMatching (G.between (exclNeighborLeft G x y : Set V)
      (exclNeighborRight G x y : Set V)) ∅ := by
  refine (isMaxEdgeMatching_def _ ∅).mpr
    ⟨Finset.coe_empty.symm ▸ SimpleGraph.isMatchingSet_empty _, fun M' hM' ↦ ?_⟩
  have hemp : M' = ∅ := by
    ext e; simp only [Finset.notMem_empty, iff_false]; intro he; rcases e with ⟨u, v⟩
    have hadj := between_adj.mp (adj_of_mem_of_isMatchingSet hM' he)
    simp only [SetLike.mem_coe] at hadj
    rcases hadj.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact not_adj_exclNeighbor_of_girth_five hg hxy hu hv hadj.1
    · exact not_adj_exclNeighbor_of_girth_five hg hxy hv hu hadj.1.symm
  simp [hemp]

/-- In a graph of extended girth `5`, every vertex of `N_y` is unmatched by `∅`, so
`A_{N_y}(N_y) = N_y`. -/
theorem altReachable_exclNeighborRight_eq_self_of_girth_five {x y : V} :
    altReachable (G.between (exclNeighborLeft G x y : Set V) (exclNeighborRight G x y : Set V))
      ∅ (exclNeighborRight G x y) (exclNeighborRight G x y) = exclNeighborRight G x y := by
  ext z; refine ⟨fun h ↦ altReachable_subset h, fun hz ↦ ?_⟩
  exact mem_altReachable.mpr ⟨hz, z, hz, Walk.nil, IsAlternatingPath.nil (by simp)⟩

/-- In a graph of extended girth `5`, there are no edges between `N_x` and `N_y`, so
`A_{N_y}(N_x) = ∅` across any edge `G.Adj x y`. -/
theorem altReachable_exclNeighborLeft_eq_empty_of_girth_five (hg : G.egirth = 5) {x y : V}
    (hxy : G.Adj x y) :
    altReachable (G.between (exclNeighborLeft G x y : Set V) (exclNeighborRight G x y : Set V))
      ∅ (exclNeighborRight G x y) (exclNeighborLeft G x y) = ∅ := by
  ext z; simp only [mem_altReachable, Finset.notMem_empty, iff_false, not_and]
  rintro hzNx ⟨u, huNy, p, _⟩
  cases p with
  | nil =>
    exact Finset.disjoint_left.mp (disjoint_exclNeighborLeft_exclNeighborRight G x y) hzNx huNy
  | @cons _ w _ hadj _ =>
    have hadj' := between_adj.mp hadj
    simp only [SetLike.mem_coe] at hadj'
    rcases hadj'.2 with ⟨huNx, _⟩ | ⟨_, hwNx⟩
    · exact Finset.disjoint_left.mp (disjoint_exclNeighborLeft_exclNeighborRight G x y) huNx huNy
    · exact not_adj_exclNeighbor_of_girth_five hg hxy hwNx huNy hadj'.1.symm

/-- **Condensed Ricci curvature of strongly regular graphs of girth `5`**:
every edge `G.Adj x y` of a strongly regular graph with parameters `(n, d, α, β)`, `1 ≤ β`, and
extended girth `5` has condensed Ricci curvature `condensedRicci G x y = 3 / d - 1`. -/
theorem condensedRicci_of_girth_five {n d α β : ℕ} (hG : G.IsSRGWith n d α β)
    (hβ : 1 ≤ β) (hg : G.egirth = 5) {x y : V} (hxy : G.Adj x y) :
    condensedRicci G x y = 3 / (d : ℝ) - 1 := by
  obtain ⟨rfl, _, hd2, _, _, _⟩ := params_of_girth_five hG hβ hg
  rw [condensedRicci_eq_of_isMaxEdgeMatching hG hβ hxy
      (isMaxEdgeMatching_empty_of_girth_five hg hxy),
    card_exclNeighborLeft hG hxy, Finset.card_empty]
  have hd_real : (0 : ℝ) < d := by positivity
  have hsub : ((d - 0 - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.sub_zero, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [hsub]; push_cast; field_simp [hd_real.ne']; ring

/-- Along every edge of the `5`-cycle `cycleGraph 5`, the condensed Ricci curvature is `1 / 2`. -/
theorem condensedRicci_cycleGraph_five {x y : Fin 5} (hxy : (cycleGraph 5).Adj x y) :
    condensedRicci (cycleGraph 5) x y = 1 / 2 := by
  rw [condensedRicci_of_girth_five isSRGWith_cycleGraph_five le_rfl egirth_cycleGraph_five hxy]
  norm_num

/-- Along every edge of `petersenGraph`, the condensed Ricci curvature is `0`. -/
theorem condensedRicci_petersenGraph {x y : Fin 5 × Bool} (hxy : petersenGraph.Adj x y) :
    condensedRicci petersenGraph x y = 0 := by
  rw [condensedRicci_of_girth_five isSRGWith_petersenGraph le_rfl egirth_petersenGraph hxy]
  norm_num

/-- **Classification of nonnegatively curved strongly regular graphs of girth `5`**:
a strongly regular graph `G` with parameters `(n, d, α, β)`, `1 ≤ β`, and extended girth `5` has
nonnegative condensed Ricci curvature along every edge if and only if `G` is isomorphic to
`cycleGraph 5` or `petersenGraph`. -/
theorem nonneg_condensedRicci_of_girth_five_iff {n d α β : ℕ}
    (hG : G.IsSRGWith n d α β) (hβ : 1 ≤ β) (hg : G.egirth = 5) :
    (∀ x y : V, G.Adj x y → 0 ≤ condensedRicci G x y) ↔
      Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g petersenGraph) := by
  obtain ⟨_, _, hd2, _, _, _⟩ := params_of_girth_five hG hβ hg
  constructor
  · intro hnn
    have hnot_acyc : ¬ G.IsAcyclic := fun ha ↦ by
      rw [ha.egirth_eq_top] at hg; exact absurd hg.symm (by simp)
    obtain ⟨a, c, hc, _⟩ := exists_egirth_eq_length.mpr hnot_acyc
    have hadj : G.Adj (c.getVert 0) (c.getVert 1) :=
      c.adj_getVert_succ (Nat.lt_of_lt_of_le (by decide : 0 < 3) hc.three_le_length)
    have hcurv := hnn _ _ hadj
    rw [condensedRicci_of_girth_five hG hβ hg hadj] at hcurv
    have hd_pos : (0 : ℝ) < d := by positivity
    have hd_le_three : d ≤ 3 := by
      have hmul : (d : ℝ) ≤ 3 := by rw [sub_nonneg, le_div_iff₀ hd_pos] at hcurv; linarith
      exact_mod_cast hmul
    exact iso_cycleGraph_five_or_petersenGraph_of_girth_five_of_degree_le_three hG hβ hg
      hd_le_three
  · intro hiso x y hxy
    cases hiso with
    | inl h5 =>
      obtain ⟨φ⟩ := h5
      have hd_eq : d = 2 := by
        have h1 := hG.regular x; rw [← φ.degree_eq x, cycleGraph_degree_three_le] at h1
        exact h1.symm
      rw [condensedRicci_of_girth_five hG hβ hg hxy, hd_eq]; norm_num
    | inr hp =>
      obtain ⟨φ⟩ := hp
      have hd_eq : d = 3 := by
        have h1 := hG.regular x; rw [← φ.degree_eq x, isRegularOfDegree_petersenGraph (φ x)] at h1
        exact h1.symm
      rw [condensedRicci_of_girth_five hG hβ hg hxy, hd_eq]; norm_num

end GirthFive

/-! ### 2. Strongly Regular Graphs of Girth 4 -/

section GirthFour

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma card_exclNeighbor_inter_eq_sub_one_of_triangleFree {n d β : ℕ}
    (hG : G.IsSRGWith n d 0 β) {x y u : V} (hxy : G.Adj x y)
    (hu : u ∈ exclNeighborLeft G x y) :
    (G.neighborFinset u ∩ exclNeighborRight G x y).card = β - 1 := by
  obtain ⟨hxu, hnyu, huy_ne⟩ := (mem_exclNeighborLeft_iff G).1 hu
  have hcommon : (G.neighborFinset u ∩ G.neighborFinset y).card = β := by
    rw [G.card_neighborFinset_inter_eq_card_commonNeighbors,
      hG.of_not_adj huy_ne (fun hadj ↦ hnyu hadj.symm)]
  have htri_empty : triangleSet G x y = ∅ := Finset.card_eq_zero.mp (card_triangleSet hG hxy)
  have hny_eq : G.neighborFinset y = insert x (exclNeighborRight G x y) := by
    rw [neighborFinset_eq_exclNeighborRight_union G hxy, htri_empty, Finset.union_empty]
    ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, or_comm]
  have hx_mem_u : x ∈ G.neighborFinset u := (G.mem_neighborFinset u x).mpr hxu.symm
  have hinter : G.neighborFinset u ∩ G.neighborFinset y =
      insert x (G.neighborFinset u ∩ exclNeighborRight G x y) := by
    rw [hny_eq, Finset.inter_insert_of_mem hx_mem_u]
  have hx_not_inter : x ∉ G.neighborFinset u ∩ exclNeighborRight G x y :=
    fun h ↦ (by simp : x ∉ exclNeighborRight G x y) (Finset.mem_inter.mp h).2
  rw [hinter, Finset.card_insert_of_notMem hx_not_inter] at hcommon; omega

/-- Across any edge `G.Adj x y` of a strongly regular graph of extended girth `4` with `1 ≤ β`,
there exists a perfect edge matching between `exclNeighborLeft G x y` and
`exclNeighborRight G x y`. -/
theorem exists_isPerfectEdgeMatchingBetween_of_girth_four {n d α β : ℕ}
    (hG : G.IsSRGWith n d α β) (hβ : 1 ≤ β) (hg : G.egirth = 4) {x y : V} (hxy : G.Adj x y) :
    ∃ M : Finset (Sym2 V),
      IsPerfectEdgeMatchingBetween G (exclNeighborLeft G x y) (exclNeighborRight G x y) M := by
  obtain ⟨rfl, h2β, _, _, _⟩ := params_of_girth_four hG hβ hg
  let Nx := exclNeighborLeft G x y; let Ny := exclNeighborRight G x y
  let H := G.between (Nx : Set V) (Ny : Set V)
  have hdisj : Disjoint Nx Ny := disjoint_exclNeighborLeft_exclNeighborRight G x y
  have hbip : ∀ u v, H.Adj u v → (u ∈ Nx ∧ v ∈ Ny) ∨ (u ∈ Ny ∧ v ∈ Nx) :=
    fun _ _ h ↦ by simpa only [SetLike.mem_coe] using (between_adj.mp h).2
  have hcard : Nx.card = Ny.card := card_exclNeighborLeft_eq_right hG.regular hxy
  have hdeg_left : ∀ u ∈ Nx, (G.neighborFinset u ∩ Ny).card = β - 1 :=
    fun u hu ↦ card_exclNeighbor_inter_eq_sub_one_of_triangleFree hG hxy hu
  have hdeg_right : ∀ v ∈ Ny, (G.neighborFinset v ∩ Nx).card = β - 1 := fun v hv ↦ by
    have hv' : v ∈ exclNeighborLeft G y x := by
      rwa [← exclNeighborRight_eq_exclNeighborLeft_swap G]
    have h := card_exclNeighbor_inter_eq_sub_one_of_triangleFree hG hxy.symm hv'
    rwa [exclNeighborRight_eq_exclNeighborLeft_swap G] at h
  have hhall : ∀ W ⊆ Nx, W.card ≤ (bipartiteNeighbors H Ny W).card := fun W hWNx ↦ by
    let Y := bipartiteNeighbors H Ny W
    have hY_sub : Y ⊆ Ny := bipartiteNeighbors_subset
    have hlhs : ∑ u ∈ W, (Y.filter (G.Adj u ·)).card = W.card * (β - 1) := by
      have hcongr : ∀ u ∈ W, (Y.filter (G.Adj u ·)) = G.neighborFinset u ∩ Ny := fun u hu ↦ by
        ext v; simp only [Finset.mem_filter, Y, mem_bipartiteNeighbors, H, between_adj,
          SetLike.mem_coe, Finset.mem_inter, mem_neighborFinset]
        exact ⟨fun ⟨⟨hvNy, _⟩, huv⟩ ↦ ⟨huv, hvNy⟩,
          fun ⟨huv, hvNy⟩ ↦ ⟨⟨hvNy, u, hu, huv.symm, Or.inr ⟨hvNy, hWNx hu⟩⟩, huv⟩⟩
      calc ∑ u ∈ W, (Y.filter (G.Adj u ·)).card
          = ∑ u ∈ W, (G.neighborFinset u ∩ Ny).card :=
            Finset.sum_congr rfl fun u hu ↦ congrArg Finset.card (hcongr u hu)
        _ = ∑ _u ∈ W, (β - 1) := Finset.sum_congr rfl fun u hu ↦ hdeg_left u (hWNx hu)
        _ = W.card * (β - 1) := by simp
    have hswap : ∑ u ∈ W, (Y.filter (G.Adj u ·)).card =
        ∑ v ∈ Y, (W.filter (G.Adj v ·)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [adj_comm]
    have hrhs : ∑ v ∈ Y, (W.filter (G.Adj v ·)).card ≤ Y.card * (β - 1) := by
      calc ∑ v ∈ Y, (W.filter (G.Adj v ·)).card
          ≤ ∑ v ∈ Y, (G.neighborFinset v ∩ Nx).card :=
            Finset.sum_le_sum fun v _ ↦ Finset.card_le_card fun u hu ↦ by
              obtain ⟨huW, hvu⟩ := Finset.mem_filter.mp hu
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr hvu, hWNx huW⟩
        _ = ∑ _v ∈ Y, (β - 1) := Finset.sum_congr rfl fun v hv ↦ hdeg_right v (hY_sub hv)
        _ = Y.card * (β - 1) := by simp
    exact Nat.le_of_mul_le_mul_right (by omega : W.card * (β - 1) ≤ Y.card * (β - 1))
      (by omega : 0 < β - 1)
  obtain ⟨M, hperf, hmax, _⟩ := exists_isPerfectEdgeMatchingBetween_of_hall hdisj hbip hcard hhall
  exact ⟨M, (isPerfectEdgeMatchingBetween_def G Nx Ny M).mpr
    ⟨hdisj, hmax.isMatchingSet, fun _ hs ↦ hperf.matched_left hs,
      fun _ ht ↦ hperf.matched_right ht⟩⟩

/-- **Condensed Ricci curvature of strongly regular graphs of girth `4`**:
every edge `G.Adj x y` of a strongly regular graph with parameters `(n, d, α, β)`, `1 ≤ β`, and
extended girth `4` has condensed Ricci curvature `condensedRicci G x y = 2 / d`. -/
theorem condensedRicci_of_girth_four {n d α β : ℕ} (hG : G.IsSRGWith n d α β)
    (hβ : 1 ≤ β) (hg : G.egirth = 4) {x y : V} (hxy : G.Adj x y) :
    condensedRicci G x y = 2 / (d : ℝ) := by
  obtain ⟨rfl, _, _, _, _⟩ := params_of_girth_four hG hβ hg
  obtain ⟨M, hM⟩ := exists_isPerfectEdgeMatchingBetween_of_girth_four hG hβ hg hxy
  simpa using condensedRicci_eq_of_isPerfectEdgeMatchingBetween hG hβ hxy hM

/-- Every strongly regular graph with `1 ≤ β` and extended girth `4` has strictly positive
condensed Ricci curvature along all edges. -/
theorem condensedRicci_pos_of_girth_four {n d α β : ℕ} (hG : G.IsSRGWith n d α β)
    (hβ : 1 ≤ β) (hg : G.egirth = 4) {x y : V} (hxy : G.Adj x y) :
    0 < condensedRicci G x y := by
  obtain ⟨_, _, hd2, _, _⟩ := params_of_girth_four hG hβ hg
  rw [condensedRicci_of_girth_four hG hβ hg hxy]
  positivity

end GirthFour

/-! ### 3. Conference-Graph Conjecture and Perfect-Matching Reduction -/

section ConferenceGraphs

/-- Equivalence between the canonical object-level predicate
`SimpleGraph.ConferenceGraphRicciConjectureAt G β` and the `condensedRicci` formulation on `G`. -/
theorem conferenceGraphRicciConjectureAt_iff_condensedRicci {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℕ) :
    G.ConferenceGraphRicciConjectureAt β ↔
      (G.IsSRGWith (4 * β + 1) (2 * β) (β - 1) β →
        ∀ x y : V, G.Adj x y → condensedRicci G x y = 1 / 2 + 1 / (2 * (β : ℝ))) := by
  rw [SimpleGraph.conferenceGraphRicciConjectureAt_iff]
  refine forall_congr' fun hG ↦ forall_congr' fun x ↦ forall_congr' fun y ↦
    forall_congr' fun hxy ↦ ?_
  have hdeg : 0 < 2 * β := hG.regular x ▸ G.degree_pos_of_adj hxy
  have hconn : G.Connected := connected_of_isSRGWith_of_adj hG (by omega) hxy
  rw [condensedRicci_eq_linLuYauRicci G hconn hxy]

/-- Universe-polymorphic equivalence between the canonical
`SimpleGraph.ConferenceGraphRicciConjecture` and the `condensedRicci` formulation across all
finite vertex types `V : Type u`. -/
theorem conferenceGraphRicciConjecture_iff_condensedRicci.{u} :
    SimpleGraph.ConferenceGraphRicciConjecture ↔
      ∀ ⦃V : Type u⦄ [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (β : ℕ), 2 ≤ β → G.IsSRGWith (4 * β + 1) (2 * β) (β - 1) β →
        ∀ x y : V, G.Adj x y → condensedRicci G x y = 1 / 2 + 1 / (2 * (β : ℝ)) := by
  rw [SimpleGraph.conferenceGraphRicciConjecture_iff_forall_fintype.{u}]
  constructor
  · intro h V _ _ G _ β hβ
    exact (conferenceGraphRicciConjectureAt_iff_condensedRicci G β).mp (h G β hβ)
  · intro h V _ G _ β hβ
    classical
    exact (conferenceGraphRicciConjectureAt_iff_condensedRicci G β).mpr (h G β hβ)

section ConferenceReduction

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Perfect-matching reduction for conference graphs**:
if `G` is a strongly regular conference graph with parameters `(4 * β + 1, 2 * β, β - 1, β)` and
`1 ≤ β`, and the exclusive neighborhoods across `G.Adj x y` admit a perfect edge matching `M`,
then `condensedRicci G x y = 1 / 2 + 1 / (2 * β)`. -/
theorem condensedRicci_conference_of_perfectMatching {β : ℕ}
    (hG : G.IsSRGWith (4 * β + 1) (2 * β) (β - 1) β) (hβ : 1 ≤ β) {x y : V} (hxy : G.Adj x y)
    {M : Finset (Sym2 V)}
    (hM : IsPerfectEdgeMatchingBetween G (exclNeighborLeft G x y) (exclNeighborRight G x y) M) :
    condensedRicci G x y = 1 / 2 + 1 / (2 * (β : ℝ)) := by
  rw [condensedRicci_eq_of_isPerfectEdgeMatchingBetween hG hβ hxy hM]
  have hβ_pos : (0 : ℝ) < β := Nat.cast_pos.2 hβ
  rw [Nat.cast_sub hβ, Nat.cast_one]
  push_cast; field_simp [hβ_pos.ne']; ring

/-- Whenever a conference graph with `1 ≤ β` admits a perfect edge matching between the exclusive
neighborhoods of an edge `G.Adj x y`, its condensed Ricci curvature satisfies
`1 / 2 < condensedRicci G x y`. -/
theorem half_lt_condensedRicci_conference_of_perfectMatching {β : ℕ}
    (hG : G.IsSRGWith (4 * β + 1) (2 * β) (β - 1) β) (hβ : 1 ≤ β) {x y : V} (hxy : G.Adj x y)
    {M : Finset (Sym2 V)}
    (hM : IsPerfectEdgeMatchingBetween G (exclNeighborLeft G x y) (exclNeighborRight G x y) M) :
    1 / 2 < condensedRicci G x y := by
  rw [condensedRicci_conference_of_perfectMatching hG hβ hxy hM]
  have hβ_pos : (0 : ℝ) < β := Nat.cast_pos.2 hβ
  have hdiv_pos : 0 < 1 / (2 * (β : ℝ)) := by positivity
  linarith

/-- Assuming `SimpleGraph.ConferenceGraphRicciConjecture`, every strongly regular conference graph
with `2 ≤ β` has condensed Ricci curvature strictly greater than `1 / 2` along all edges. -/
theorem half_lt_condensedRicci_of_conferenceGraphRicciConjecture
    (hconj : SimpleGraph.ConferenceGraphRicciConjecture) {β : ℕ} (hβ : 2 ≤ β)
    (hG : G.IsSRGWith (4 * β + 1) (2 * β) (β - 1) β) {x y : V} (hxy : G.Adj x y) :
    1 / 2 < condensedRicci G x y := by
  have hconn : G.Connected := connected_of_isSRGWith_of_adj hG (by omega) hxy
  rw [condensedRicci_eq_linLuYauRicci G hconn hxy]
  exact hG.half_lt_linLuYauRicci_of_conferenceGraphRicciConjecture hconj hβ hxy

/-- Assuming `SimpleGraph.ConferenceGraphRicciConjecture`, every strongly regular conference graph
with `2 ≤ β` has strictly positive condensed Ricci curvature along all edges. -/
theorem condensedRicci_pos_of_conferenceGraphRicciConjecture
    (hconj : SimpleGraph.ConferenceGraphRicciConjecture) {β : ℕ} (hβ : 2 ≤ β)
    (hG : G.IsSRGWith (4 * β + 1) (2 * β) (β - 1) β) {x y : V} (hxy : G.Adj x y) :
    0 < condensedRicci G x y := by
  linarith [half_lt_condensedRicci_of_conferenceGraphRicciConjecture hconj hβ hG hxy]

end ConferenceReduction

end ConferenceGraphs

end Papers.arxiv_1907_06733

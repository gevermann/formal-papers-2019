module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1910_09208.PackagedContainer
public import Papers.arxiv_1910_09208.SupersaturatedStability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Container Lemma and Approximate Structure for Clique-Free Graphs

This module formalizes Sections 6.1, 6.2, and 6.3 of
Balogh and Samotij, *An efficient container lemma* (`arXiv:1910.09208v2`):

1. **Clique-encoding uniform hypergraph** (`OffDiagSym2`, `graphToEdges`, `edgesToGraph`,
   `cliqueEdgeFinset`, `cliqueHypergraph`): encodes copies of `K_{r+1}` in `K_n` as the edges of a
   `((r + 1).choose 2)`-uniform simple hypergraph on the `n.choose 2` unordered non-diagonal vertex
   pairs of `Fin n`, identifying `K_{r+1}`-free graphs with independent sets, induced hypergraph
   edge counts with `#(G.cliqueFinset (r + 1))`, and proving the codegree upper bound
   `Δ_t(H) ≤ (n - ℓ).choose (r + 1 - ℓ) ≤ n ^ (r + 1 - ℓ)` for `(ℓ - 1).choose 2 < t ≤ ℓ.choose 2`.
2. **Container lemma for `K_{r+1}`-free graphs** (`prop_containers_clique_free`,
   Proposition 6.1): applies `thm_main_packaged` to `cliqueHypergraph n r`
   for `2 ≤ r ≤ log n / (120 log log n)` (which covers v2's `121` denominator) to cover all
   `K_{r+1}`-free graphs on `Fin n` by at most `exp (n ^ (2 - 1 / (8 * r)))` containers, each
   either having `< n ^ 2 / 8` edges or containing a subgraph `G' ≤ G` with
   `e(G') ≥ e(G) - n ^ (2 - 1 / (8 * r))` and `< n ^ (r + 1 / 2)` copies of `K_{r+1}`.
3. **Approximate structure of `K_{r+1}`-free graphs** (`farCliqueFreeGraphs`,
   `thm_almost_all_almost_partite`, Theorem 6.2): combines
   `prop_containers_clique_free` with `supersaturated_stability_minMonoEdges`
   (Lemma 6.3) to show that for `2 ≤ r ≤ log n / (121 log log n)`, at most
   `2 ^ (SimpleGraph.turanNumber n r - n)` `K_{r+1}`-free graphs on `Fin n` are
   `(8 log n) ^ (-15) * n ^ 2`-far from being `r`-partite.

## Main declarations

- `Papers.arxiv_1910_09208.OffDiagSym2`, `Papers.arxiv_1910_09208.graphToEdges`,
  `Papers.arxiv_1910_09208.edgesToGraph`: unordered non-diagonal pairs in `Fin n` and order-
  preserving bijection between `SimpleGraph (Fin n)` and `Finset (OffDiagSym2 n)`.
- `Papers.arxiv_1910_09208.cliqueEdgeFinset`, `Papers.arxiv_1910_09208.cliqueHypergraph`:
  `((r + 1).choose 2)`-uniform hypergraph of `(r + 1)`-cliques in `K_n`, with independence,
  induced-edge, and maximum-degree characterizations.
- `Papers.arxiv_1910_09208.prop_containers_clique_free`: efficient container lemma for
  `K_{r+1}`-free graphs (Proposition 6.1).
- `Papers.arxiv_1910_09208.farCliqueFreeGraphs`,
  `Papers.arxiv_1910_09208.thm_almost_all_almost_partite`: upper bound on `K_{r+1}`-free graphs
  far from `r`-partite (Theorem 6.2).

## Source correspondence

Corresponds to `balogh2020.tex`
(`arXiv:1910.09208v2`):
- Section 6.2 / Proposition 6.1 →
  `Papers.arxiv_1910_09208.cliqueHypergraph`,
  `Papers.arxiv_1910_09208.prop_containers_clique_free`
- Section 6.3 / Theorem 6.2 →
  `Papers.arxiv_1910_09208.farCliqueFreeGraphs`,
  `Papers.arxiv_1910_09208.thm_almost_all_almost_partite`

-/

@[expose] public section

namespace Papers.arxiv_1910_09208

open Finset SimpleGraph

/-! ### 1. Encoding `K_{r+1}`-Cliques as a Uniform Hypergraph -/

section CliqueHypergraph

/-- Unordered non-diagonal pairs of vertices in `Fin n`, representing the edges of `K_n`. -/
abbrev OffDiagSym2 (n : ℕ) : Type :=
  {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- The number of non-diagonal unordered pairs in `Fin n` is `n.choose 2`. -/
theorem card_offDiagSym2 (n : ℕ) : Fintype.card (OffDiagSym2 n) = n.choose 2 := by
  have hbij : (Finset.univ : Finset (OffDiagSym2 n)).card =
      (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
    refine Finset.card_bij (fun e _ ↦ e.1) (fun e _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · rw [SimpleGraph.mem_edgeFinset]
      induction e1 : e.1 using Sym2.ind with | _ u v =>
      have hnd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := e1 ▸ e.2
      exact (Sym2.mk_isDiag_iff.not.mp hnd)
    · intro e he
      have hnd : ¬ e.IsDiag := (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeFinset he
      exact ⟨⟨e, hnd⟩, Finset.mem_univ _, rfl⟩
  rw [← Finset.card_univ, hbij, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- Maps a simple graph `G` on `Fin n` to its finset of edges in `OffDiagSym2 n`. -/
noncomputable def graphToEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (OffDiagSym2 n) :=
  @Finset.filter (OffDiagSym2 n) (fun e ↦ e.1 ∈ G.edgeSet) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `graphToEdges`. -/
lemma graphToEdges_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphToEdges G =
      @Finset.filter (OffDiagSym2 n) (fun e ↦ e.1 ∈ G.edgeSet) (Classical.decPred _)
        Finset.univ :=
  rfl

/-- Membership characterization for `graphToEdges`. -/
@[simp, grind =]
lemma mem_graphToEdges_iff {n : ℕ} (G : SimpleGraph (Fin n)) (e : OffDiagSym2 n) :
    e ∈ graphToEdges G ↔ e.1 ∈ G.edgeSet := by
  dsimp only [graphToEdges]
  rw [@Finset.mem_filter _ _ (Classical.decPred _), and_iff_right (Finset.mem_univ e)]

/-- Reconstructs a simple graph on `Fin n` from a finset of non-diagonal edges. -/
def edgesToGraph {n : ℕ} (S : Finset (OffDiagSym2 n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set (OffDiagSym2 n)))

/-- Definitional unfolding of `edgesToGraph`. -/
lemma edgesToGraph_def {n : ℕ} (S : Finset (OffDiagSym2 n)) :
    edgesToGraph S = SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set (OffDiagSym2 n))) :=
  rfl

/-- Adjacency characterization for `edgesToGraph`. -/
@[simp, grind =]
lemma edgesToGraph_adj {n : ℕ} (S : Finset (OffDiagSym2 n)) (u v : Fin n) :
    (edgesToGraph S).Adj u v ↔ ∃ h : u ≠ v, (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ :
      OffDiagSym2 n) ∈ S := by
  rw [edgesToGraph_def, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, heS, he_eq⟩, hne⟩
    rw [Finset.mem_coe] at heS
    refine ⟨hne, ?_⟩
    have hsub : e = ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ := Subtype.ext he_eq
    exact hsub ▸ heS
  · rintro ⟨hne, hmem⟩
    exact ⟨⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩, Finset.mem_coe.mpr hmem, rfl⟩, hne⟩

/-- `edgesToGraph` is a left inverse to `graphToEdges`. -/
@[simp]
lemma edgesToGraph_graphToEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    edgesToGraph (graphToEdges G) = G := by
  ext u v
  rw [edgesToGraph_adj]
  constructor
  · rintro ⟨_, hmem⟩
    exact (mem_graphToEdges_iff G _).mp hmem
  · intro hadj
    exact ⟨G.ne_of_adj hadj, (mem_graphToEdges_iff G _).mpr hadj⟩

/-- `graphToEdges` is a left inverse to `edgesToGraph`. -/
@[simp]
lemma graphToEdges_edgesToGraph {n : ℕ} (S : Finset (OffDiagSym2 n)) :
    graphToEdges (edgesToGraph S) = S := by
  ext e
  rw [mem_graphToEdges_iff]
  induction e using Subtype.rec with | _ s hs =>
  induction s using Sym2.ind with | _ u v =>
  have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp hs
  change (edgesToGraph S).Adj u v ↔ _
  rw [edgesToGraph_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hne, h⟩⟩

/-- `graphToEdges` reflects and preserves the subgraph relation. -/
@[simp]
lemma graphToEdges_subset_iff {n : ℕ} {H G : SimpleGraph (Fin n)} :
    graphToEdges H ⊆ graphToEdges G ↔ H ≤ G := by
  constructor
  · intro hsub u v huv
    have hne : u ≠ v := H.ne_of_adj huv
    have he : (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ : OffDiagSym2 n) ∈ graphToEdges H :=
      (mem_graphToEdges_iff H _).mpr huv
    exact (mem_graphToEdges_iff G _).mp (hsub he)
  · intro hle e he
    rw [mem_graphToEdges_iff] at he ⊢
    exact SimpleGraph.edgeSet_mono hle he

/-- `edgesToGraph` preserves and reflects subset inclusion. -/
@[simp]
lemma edgesToGraph_le_iff {n : ℕ} {S₁ S₂ : Finset (OffDiagSym2 n)} :
    edgesToGraph S₁ ≤ edgesToGraph S₂ ↔ S₁ ⊆ S₂ := by
  rw [← graphToEdges_subset_iff, graphToEdges_edgesToGraph, graphToEdges_edgesToGraph]

/-- `(graphToEdges G).card` equals `G.edgeFinset.card`. -/
theorem card_graphToEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (graphToEdges G).card = G.edgeFinset.card := by
  refine Finset.card_bij (fun e _ ↦ e.1)
    (fun e he ↦ G.mem_edgeFinset.mpr ((mem_graphToEdges_iff G e).mp he))
    (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  intro e he
  exact ⟨⟨e, G.not_isDiag_of_mem_edgeFinset he⟩,
    (mem_graphToEdges_iff G _).mpr (G.mem_edgeFinset.mp he), rfl⟩

/-- `(edgesToGraph S).edgeFinset.card` equals `S.card`. -/
theorem card_edgeFinset_edgesToGraph {n : ℕ} (S : Finset (OffDiagSym2 n))
    [DecidableRel (edgesToGraph S).Adj] :
    (edgesToGraph S).edgeFinset.card = S.card := by
  rw [← card_graphToEdges (edgesToGraph S), graphToEdges_edgesToGraph]

/-- The edge set of the clique on `K ⊆ Fin n`, viewed as a subset of `OffDiagSym2 n`. -/
def cliqueEdgeFinset {n : ℕ} (K : Finset (Fin n)) : Finset (OffDiagSym2 n) :=
  Finset.univ.filter fun e ↦ ∀ x ∈ e.1, x ∈ K

/-- Definitional unfolding of `cliqueEdgeFinset`. -/
lemma cliqueEdgeFinset_def {n : ℕ} (K : Finset (Fin n)) :
    cliqueEdgeFinset K = Finset.univ.filter fun e ↦ ∀ x ∈ e.1, x ∈ K :=
  rfl

/-- Membership characterization for `cliqueEdgeFinset`. -/
@[simp, grind =]
lemma mem_cliqueEdgeFinset_iff {n : ℕ} (K : Finset (Fin n)) (e : OffDiagSym2 n) :
    e ∈ cliqueEdgeFinset K ↔ ∀ x ∈ e.1, x ∈ K := by
  simp [cliqueEdgeFinset]

private lemma sym2_eq_of_toFinset_eq_fin {n : ℕ} {e₁ e₂ : Sym2 (Fin n)}
    (h₁ : ¬ e₁.IsDiag) (h₂ : ¬ e₂.IsDiag) (heq : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  rw [Sym2.mk_isDiag_iff] at h₁ h₂
  have ha : a ∈ ({c, d} : Finset (Fin n)) := by
    rw [← Sym2.toFinset_mk_eq, ← heq, Sym2.toFinset_mk_eq]; simp
  have hb : b ∈ ({c, d} : Finset (Fin n)) := by
    rw [← Sym2.toFinset_mk_eq, ← heq, Sym2.toFinset_mk_eq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rw [Sym2.eq_iff]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

/-- The number of non-diagonal pairs inside `K` equals `K.card.choose 2`. -/
theorem card_cliqueEdgeFinset {n : ℕ} (K : Finset (Fin n)) :
    (cliqueEdgeFinset K).card = K.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 K]
  refine Finset.card_bij (fun e _ ↦ e.1.toFinset) ?_ ?_ ?_
  · intro e he
    rw [mem_cliqueEdgeFinset_iff] at he
    exact Finset.mem_powersetCard.mpr ⟨fun x hx ↦ he x (Sym2.mem_toFinset.mp hx),
      Sym2.card_toFinset_of_not_isDiag e.1 e.2⟩
  · intro e₁ _ e₂ _ heq
    exact Subtype.ext (sym2_eq_of_toFinset_eq_fin e₁.2 e₂.2 heq)
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp ht.2
    have hnd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := Sym2.mk_isDiag_iff.not.mpr huv
    refine ⟨⟨s(u, v), hnd⟩, (mem_cliqueEdgeFinset_iff K _).mpr fun x hx ↦ ?_,
      Sym2.toFinset_mk_eq⟩
    rw [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact ht.1 (Finset.mem_insert_self x {v})
    · exact ht.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))

private lemma cliqueEdgeFinset_inj_of_two_le {n : ℕ} {K₁ K₂ : Finset (Fin n)}
    (h₁ : 2 ≤ K₁.card) (h₂ : 2 ≤ K₂.card) (heq : cliqueEdgeFinset K₁ = cliqueEdgeFinset K₂) :
    K₁ = K₂ := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (lt_of_lt_of_le Nat.one_lt_two h₁) x
    have hnd : ¬ (s(x, y) : Sym2 (Fin n)).IsDiag := Sym2.mk_isDiag_iff.not.mpr hyx.symm
    have hmem : (⟨s(x, y), hnd⟩ : OffDiagSym2 n) ∈ cliqueEdgeFinset K₁ :=
      (mem_cliqueEdgeFinset_iff K₁ _).mpr fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    rw [heq, mem_cliqueEdgeFinset_iff] at hmem
    exact hmem x (Sym2.mem_mk_left x y)
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (lt_of_lt_of_le Nat.one_lt_two h₂) x
    have hnd : ¬ (s(x, y) : Sym2 (Fin n)).IsDiag := Sym2.mk_isDiag_iff.not.mpr hyx.symm
    have hmem : (⟨s(x, y), hnd⟩ : OffDiagSym2 n) ∈ cliqueEdgeFinset K₂ :=
      (mem_cliqueEdgeFinset_iff K₂ _).mpr fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    rw [← heq, mem_cliqueEdgeFinset_iff] at hmem
    exact hmem x (Sym2.mem_mk_left x y)

private lemma cliqueEdgeFinset_subset_graphToEdges_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (K : Finset (Fin n)) :
    cliqueEdgeFinset K ⊆ graphToEdges G ↔ G.IsClique (K : Set (Fin n)) := by
  constructor
  · intro hsub u hu v hv huv
    have hnd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := Sym2.mk_isDiag_iff.not.mpr huv
    have he : (⟨s(u, v), hnd⟩ : OffDiagSym2 n) ∈ cliqueEdgeFinset K :=
      (mem_cliqueEdgeFinset_iff K _).mpr fun x hx ↦ by
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    exact (mem_graphToEdges_iff G _).mp (hsub he)
  · intro hcl e he
    rw [mem_cliqueEdgeFinset_iff] at he
    rw [mem_graphToEdges_iff]
    induction e using Subtype.rec with | _ s hs =>
    induction s using Sym2.ind with | _ u v =>
    exact hcl (he u (Sym2.mem_mk_left u v)) (he v (Sym2.mem_mk_right u v))
      (Sym2.mk_isDiag_iff.not.mp hs)

/-- The `((r + 1).choose 2)`-uniform simple hypergraph on `OffDiagSym2 n` whose edges are the edge
sets `cliqueEdgeFinset K` of all `(r + 1)`-element vertex subsets `K ⊆ Fin n`. -/
def cliqueHypergraph (n r : ℕ) :
    UniformMultiHypergraph ((r + 1).choose 2) (OffDiagSym2 n) :=
  UniformMultiHypergraph.ofSimpleEdges
    (((Finset.univ : Finset (Fin n)).powersetCard (r + 1)).image cliqueEdgeFinset)
    (fun E hE ↦ by
      rcases Finset.mem_image.mp hE with ⟨K, hK, rfl⟩
      rw [card_cliqueEdgeFinset, (Finset.mem_powersetCard.mp hK).2])

/-- Definitional unfolding of `cliqueHypergraph`. -/
lemma cliqueHypergraph_def (n r : ℕ) :
    cliqueHypergraph n r =
      UniformMultiHypergraph.ofSimpleEdges
        (((Finset.univ : Finset (Fin n)).powersetCard (r + 1)).image cliqueEdgeFinset)
        (fun E hE ↦ by
          rcases Finset.mem_image.mp hE with ⟨K, hK, rfl⟩
          rw [card_cliqueEdgeFinset, (Finset.mem_powersetCard.mp hK).2]) :=
  rfl

/-- `graphToEdges G` is independent in `cliqueHypergraph n r` if and only if `G` is
`K_{r+1}`-free. -/
theorem isIndep_cliqueHypergraph_iff {n r : ℕ} (G : SimpleGraph (Fin n)) :
    (cliqueHypergraph n r).IsIndep (graphToEdges G) ↔ G.CliqueFree (r + 1) := by
  rw [cliqueHypergraph_def, UniformMultiHypergraph.isIndep_iff]
  simp only [UniformMultiHypergraph.ofSimpleEdges_mult, Finset.mem_image, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  constructor
  · intro hind K hK
    have hpos : 0 < (if ∃ a : Finset (Fin n), a.card = r + 1 ∧
        cliqueEdgeFinset a = cliqueEdgeFinset K then 1 else 0) := by
      have hex : ∃ a : Finset (Fin n), a.card = r + 1 ∧
          cliqueEdgeFinset a = cliqueEdgeFinset K := ⟨K, hK.card_eq, rfl⟩
      simp [hex]
    exact hind (cliqueEdgeFinset K) hpos
      ((cliqueEdgeFinset_subset_graphToEdges_iff G K).mpr hK.isClique)
  · intro hcf E hpos hsub
    split_ifs at hpos with hex
    · rcases hex with ⟨K, hKcard, rfl⟩
      exact hcf K ⟨(cliqueEdgeFinset_subset_graphToEdges_iff G K).mp hsub, hKcard⟩
    · exact absurd hpos (lt_irrefl 0)

/-- For `r ≥ 1`, the number of edges in `(cliqueHypergraph n r).induce (graphToEdges G)` equals
the number of `(r + 1)`-cliques `(G.cliqueFinset (r + 1)).card` in `G`. -/
theorem induce_cliqueHypergraph_numEdges {n r : ℕ} (hr : 1 ≤ r) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ((cliqueHypergraph n r).induce (graphToEdges G)).numEdges =
      (G.cliqueFinset (r + 1)).card := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard (r + 1)
  have hinj : Set.InjOn cliqueEdgeFinset (P : Set (Finset (Fin n))) := by
    intro K₁ hK₁ K₂ hK₂ heq
    have hc₁ : 2 ≤ K₁.card := by
      rw [(Finset.mem_powersetCard.mp (Finset.mem_coe.mp hK₁)).2]; omega
    have hc₂ : 2 ≤ K₂.card := by
      rw [(Finset.mem_powersetCard.mp (Finset.mem_coe.mp hK₂)).2]; omega
    exact cliqueEdgeFinset_inj_of_two_le hc₁ hc₂ heq
  rw [UniformMultiHypergraph.numEdges_eq_sum_univ]
  have hsum_img : ∑ E : Finset (OffDiagSym2 n),
        ((cliqueHypergraph n r).induce (graphToEdges G)).mult E =
      ∑ E ∈ P.image cliqueEdgeFinset,
        (if E ⊆ graphToEdges G then 1 else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ (P.image cliqueEdgeFinset))]
    · refine Finset.sum_congr rfl fun E hE ↦ ?_
      dsimp only [P] at hE
      rw [UniformMultiHypergraph.induce_mult, cliqueHypergraph_def,
        UniformMultiHypergraph.ofSimpleEdges_mult]
      simp [hE]
    · intro E _ hE
      dsimp only [P] at hE
      rw [UniformMultiHypergraph.induce_mult, cliqueHypergraph_def,
        UniformMultiHypergraph.ofSimpleEdges_mult]
      simp [hE]
  rw [hsum_img, Finset.sum_image hinj]
  have hfilt : ∑ K ∈ P, (if cliqueEdgeFinset K ⊆ graphToEdges G then 1 else 0) =
      (P.filter fun K ↦ cliqueEdgeFinset K ⊆ graphToEdges G).card := by
    rw [Finset.card_filter]
  rw [hfilt]
  congr 1
  ext K
  simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    cliqueEdgeFinset_subset_graphToEdges_iff, G.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
    and_comm]

private lemma choose_sub_mono {n r u ℓ : ℕ} (hℓu : ℓ ≤ u) (hun : u ≤ n) :
    (n - u).choose (r + 1 - u) ≤ (n - ℓ).choose (r + 1 - ℓ) := by
  induction u, hℓu using Nat.le_induction with
  | base => exact le_rfl
  | succ k hℓk ih =>
    have hkn : k < n := lt_of_lt_of_le (Nat.lt_succ_self k) hun
    refine le_trans ?_ (ih hkn.le)
    rcases lt_or_ge (r + 1) (k + 1) with hlt | hge
    · have hzero : r + 1 - (k + 1) = 0 := by omega
      rw [hzero, Nat.choose_zero_right]
      have hzero2 : r + 1 - k = 0 ∨ r + 1 - k = 1 := by omega
      rcases hzero2 with hz | h1
      · rw [hz, Nat.choose_zero_right]
      · rw [h1, Nat.choose_one_right]; omega
    · have hn_eq : n - k = (n - (k + 1)) + 1 := by omega
      have hr_eq : r + 1 - k = (r + 1 - (k + 1)) + 1 := by omega
      rw [hn_eq, hr_eq, Nat.choose_succ_succ]
      exact Nat.le_add_right _ _

/-- Codegree bound for `cliqueHypergraph n r` (Section 6.2,
line 1360): whenever `1 ≤ r` and `(ℓ - 1).choose 2 < t`, every `t` edges of `K_n` span at least `ℓ`
vertices, so `(cliqueHypergraph n r).maxDeg t ≤ (n - ℓ).choose (r + 1 - ℓ)`. -/
theorem cliqueHypergraph_maxDeg_le_choose {n r t ℓ : ℕ} (hr : 1 ≤ r)
    (ht_gt : (ℓ - 1).choose 2 < t) :
    (cliqueHypergraph n r).maxDeg t ≤ (n - ℓ).choose (r + 1 - ℓ) := by
  rw [UniformMultiHypergraph.maxDeg_le_iff]
  intro T hT
  let U : Finset (Fin n) := T.biUnion fun e ↦ e.1.toFinset
  have hT_le_U : t ≤ U.card.choose 2 := by
    rw [← hT, ← Finset.card_powersetCard 2 U]
    refine Finset.card_le_card_of_injOn (fun e ↦ e.1.toFinset) ?_ ?_
    · intro e he
      rw [Finset.mem_coe] at he ⊢
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_biUnion_of_mem (fun x : OffDiagSym2 n ↦ x.1.toFinset) he,
          Sym2.card_toFinset_of_not_isDiag e.1 e.2⟩
    · intro e₁ _ e₂ _ heq
      exact Subtype.ext (sym2_eq_of_toFinset_eq_fin e₁.2 e₂.2 heq)
  have hℓ_le_U : ℓ ≤ U.card := by
    by_contra hlt
    have hle : U.card ≤ ℓ - 1 := by omega
    have hch := Nat.choose_le_choose 2 hle
    omega
  have hU_le_n : U.card ≤ n := by simpa using Finset.card_le_univ U
  let P := (Finset.univ : Finset (Fin n)).powersetCard (r + 1)
  have hinj : Set.InjOn cliqueEdgeFinset (P : Set (Finset (Fin n))) := by
    intro K₁ hK₁ K₂ hK₂ heq
    have hc₁ : 2 ≤ K₁.card := by
      rw [(Finset.mem_powersetCard.mp (Finset.mem_coe.mp hK₁)).2]; omega
    have hc₂ : 2 ≤ K₂.card := by
      rw [(Finset.mem_powersetCard.mp (Finset.mem_coe.mp hK₂)).2]; omega
    exact cliqueEdgeFinset_inj_of_two_le hc₁ hc₂ heq
  have hdeg_eq : (cliqueHypergraph n r).deg T = (P.filter fun K ↦ U ⊆ K).card := by
    rw [UniformMultiHypergraph.deg_eq_sum_univ]
    have hsum_img : ∑ E : Finset (OffDiagSym2 n),
          (if T ⊆ E then (cliqueHypergraph n r).mult E else 0) =
        ∑ E ∈ P.image cliqueEdgeFinset, (if T ⊆ E then 1 else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ (P.image cliqueEdgeFinset))]
      · refine Finset.sum_congr rfl fun E hE ↦ ?_
        dsimp only [P] at hE
        rw [cliqueHypergraph_def, UniformMultiHypergraph.ofSimpleEdges_mult]
        simp [hE]
      · intro E _ hE
        dsimp only [P] at hE
        rw [cliqueHypergraph_def, UniformMultiHypergraph.ofSimpleEdges_mult]
        simp [hE]
    rw [hsum_img, Finset.sum_image hinj, Finset.card_filter]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hiff : T ⊆ cliqueEdgeFinset K ↔ U ⊆ K := by
      constructor
      · intro hTK x hxU
        rcases Finset.mem_biUnion.mp hxU with ⟨e, heT, hxe⟩
        exact (mem_cliqueEdgeFinset_iff K e).mp (hTK heT) x (Sym2.mem_toFinset.mp hxe)
      · intro hUK e heT
        exact (mem_cliqueEdgeFinset_iff K e).mpr fun x hxe ↦
          hUK (Finset.mem_biUnion.mpr ⟨e, heT, Sym2.mem_toFinset.mpr hxe⟩)
    simp only [hiff]
  rw [hdeg_eq]
  rcases lt_or_ge (r + 1) U.card with hgt | hUr
  · have hemp : P.filter (fun K ↦ U ⊆ K) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro K hK
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hK
      have hle := Finset.card_le_card hK.2
      omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · have hbij : (P.filter fun K ↦ U ⊆ K).card =
        ((Finset.univ \ U).powersetCard (r + 1 - U.card)).card := by
      refine Finset.card_bij (fun K _ ↦ K \ U) ?_ ?_ ?_
      · intro K hK
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hK
        exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ K) le_rfl,
          by rw [Finset.card_sdiff_of_subset hK.2, hK.1.2]⟩
      · intro K₁ hK₁ K₂ hK₂ heq
        rw [Finset.mem_filter] at hK₁ hK₂
        rw [← Finset.sdiff_union_of_subset hK₁.2, ← Finset.sdiff_union_of_subset hK₂.2, heq]
      · intro R hR
        rw [Finset.mem_powersetCard] at hR
        have hdisj : Disjoint R U :=
          Disjoint.mono_left hR.1 Finset.sdiff_disjoint
        refine ⟨R ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩,
          Finset.union_sdiff_cancel_right hdisj⟩
        rw [Finset.card_union_of_disjoint hdisj, hR.2]
        omega
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ U),
      Finset.card_univ, Fintype.card_fin]
    exact choose_sub_mono hℓ_le_U hU_le_n

/-- Monomial upper bound `(cliqueHypergraph n r).maxDeg t ≤ n ^ (r + 1 - ℓ)` when
`1 ≤ r` and `(ℓ - 1).choose 2 < t`. -/
theorem cliqueHypergraph_maxDeg_le_pow {n r t ℓ : ℕ} (hr : 1 ≤ r)
    (ht_gt : (ℓ - 1).choose 2 < t) :
    (cliqueHypergraph n r).maxDeg t ≤ n ^ (r + 1 - ℓ) :=
  (cliqueHypergraph_maxDeg_le_choose hr ht_gt).trans
    ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le n ℓ) _))

end CliqueHypergraph

/-! ### 2. Efficient Container Lemma for `K_{r+1}`-Free Graphs
(Proposition 6.1) -/

section ContainersCliqueFree

private noncomputable def cliqueThresholdN₀ : ℕ :=
  Nat.ceil (Real.exp (Real.exp 30)) + 1

private lemma cliqueThreshold_bounds {n : ℕ} (hn : cliqueThresholdN₀ ≤ n) :
    (10 : ℝ) ^ 9 ≤ Real.log n ∧ 30 ≤ Real.log (Real.log n) ∧ 4 ≤ n := by
  have hexp30_le_n : Real.exp (Real.exp 30) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by unfold cliqueThresholdN₀ at hn; omega :
      Nat.ceil (Real.exp (Real.exp 30)) ≤ n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hexp30_le_n
  have hlog_ge_exp30 : Real.exp 30 ≤ Real.log n :=
    (Real.le_log_iff_exp_le hn_pos).mpr hexp30_le_n
  have hloglog_ge30 : 30 ≤ Real.log (Real.log n) :=
    (Real.le_log_iff_exp_le (Real.exp_pos 30 |>.trans_le hlog_ge_exp30)).mpr hlog_ge_exp30
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h10_9_le_exp30 : (10 : ℝ) ^ 9 ≤ Real.exp 30 := by
    calc (10 : ℝ) ^ 9 ≤ (2 : ℝ) ^ 30 := by norm_num
      _ ≤ (Real.exp 1) ^ 30 := pow_le_pow_left₀ zero_le_two h2_le_exp1 30
      _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog_ge_10_9 : (10 : ℝ) ^ 9 ≤ Real.log n := h10_9_le_exp30.trans hlog_ge_exp30
  have hn4 : 4 ≤ n := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by
      calc (4 : ℝ) ≤ (10 : ℝ) ^ 9 + 1 := by norm_num
        _ ≤ Real.log n + 1 := by linarith
        _ ≤ Real.exp (Real.log n) := Real.add_one_le_exp _
        _ = (n : ℝ) := Real.exp_log hn_pos
    exact_mod_cast h4
  exact ⟨hlog_ge_10_9, hloglog_ge30, hn4⟩

private lemma log_pow_fifteen_le_rpow_gamma {n r : ℕ}
    (hlog_pos : 0 < Real.log n) (hloglog_pos : 0 < Real.log (Real.log n))
    (hr2 : 2 ≤ r) (hr_ub : (r : ℝ) ≤ Real.log n / (120 * Real.log (Real.log n))) :
    (Real.log n) ^ 15 ≤ (n : ℝ) ^ (1 / (8 * (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : n = 0 := by
      have : n ≤ 0 := by exact_mod_cast hle
      omega
    subst hn0; simp at hlog_pos
  have hmul : (8 * (r : ℝ)) * (15 * Real.log (Real.log n)) ≤ Real.log n := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 120 * Real.log (Real.log n))).mp hr_ub
    linarith
  have hdiv : 15 * Real.log (Real.log n) ≤ Real.log n / (8 * (r : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  calc (Real.log n) ^ 15
      = Real.exp ((15 : ℕ) * Real.log (Real.log n)) := by
          rw [Real.exp_nat_mul, Real.exp_log hlog_pos]
    _ = Real.exp (15 * Real.log (Real.log n)) := by norm_num
    _ ≤ Real.exp (Real.log n / (8 * (r : ℝ))) := Real.exp_le_exp.mpr hdiv
    _ = (n : ℝ) ^ (1 / (8 * (r : ℝ))) := by
          rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring

private lemma exists_ell_interval {r t : ℕ} (hr2 : 2 ≤ r) (ht2 : 2 ≤ t)
    (hts : t ≤ (r + 1).choose 2) :
    ∃ ℓ : ℕ, 3 ≤ ℓ ∧ ℓ ≤ r + 1 ∧ (ℓ - 1).choose 2 < t ∧ t ≤ ℓ.choose 2 := by
  let P : ℕ → Prop := fun ℓ ↦ 3 ≤ ℓ ∧ t ≤ ℓ.choose 2
  have hex : ∃ ℓ, P ℓ := ⟨r + 1, by omega, hts⟩
  classical
  let ℓ := Nat.find hex
  have hP : P ℓ := Nat.find_spec hex
  refine ⟨ℓ, hP.1, Nat.find_min' hex ⟨by omega, hts⟩, ?_, hP.2⟩
  by_cases hℓ3 : ℓ = 3
  · rw [hℓ3]; norm_num; omega
  · have hlt : ℓ - 1 < ℓ := by omega
    have hnot := Nat.find_min hex hlt
    rw [not_and, not_le] at hnot
    exact hnot (by omega)

/-- **Proposition 6.1:** For all sufficiently large `n` and all
`r` with `2 ≤ r ≤ log n / (120 * log (log n))`, there exists a family `𝒢` of at most
`exp (n ^ (2 - 1 / (8 * r)))` simple graphs on `Fin n` covering all `K_{r+1}`-free graphs on
`Fin n`, such that each `G ∈ 𝒢` either has fewer than `n ^ 2 / 8` edges or contains a subgraph
`G' ≤ G` with `e(G') ≥ e(G) - n ^ (2 - 1 / (8 * r))` and fewer than `n ^ (r + 1 / 2)` copies of
`K_{r+1}`. -/
theorem prop_containers_clique_free :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ r : ℕ,
      2 ≤ r → (r : ℝ) ≤ Real.log n / (120 * Real.log (Real.log n)) →
      ∃ 𝒢 : Finset (SimpleGraph (Fin n)),
        (𝒢.card : ℝ) ≤ Real.exp ((n : ℝ) ^ ((2 : ℝ) - 1 / (8 * (r : ℝ)))) ∧
        (∀ H : SimpleGraph (Fin n), H.CliqueFree (r + 1) → ∃ G ∈ 𝒢, H ≤ G) ∧
        (∀ G ∈ 𝒢, ∀ [DecidableRel G.Adj],
          (G.edgeFinset.card : ℝ) < (n : ℝ) ^ 2 / 8 ∨
          ∃ G' : SimpleGraph (Fin n),
            G' ≤ G ∧
            ∀ [DecidableRel G'.Adj],
              (G.edgeFinset.card : ℝ) - (n : ℝ) ^ ((2 : ℝ) - 1 / (8 * (r : ℝ))) ≤
                (G'.edgeFinset.card : ℝ) ∧
              ((G'.cliqueFinset (r + 1)).card : ℝ) < (n : ℝ) ^ ((r : ℝ) + 1 / 2)) := by
  refine ⟨cliqueThresholdN₀, fun n hn r hr2 hr_ub ↦ ?_⟩
  classical
  obtain ⟨hlog_ge, hloglog_ge, hn4⟩ := cliqueThreshold_bounds hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlog_ge
  have hloglog_pos : 0 < Real.log (Real.log n) := lt_of_lt_of_le (by positivity) hloglog_ge
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_le_log : (r : ℝ) ≤ Real.log n :=
    hr_ub.trans (div_le_self hlog_pos.le (by linarith))
  have hr1_le_n : r + 1 ≤ n := by
    have h1 : (r : ℝ) + 1 ≤ (n : ℝ) := by
      linarith [Real.add_one_le_exp (Real.log n), Real.exp_log hn_pos]
    exact_mod_cast h1
  set s : ℕ := (r + 1).choose 2
  have hs3 : 3 ≤ s :=
    (by decide : 3 ≤ (2 + 1 : ℕ).choose 2).trans (Nat.choose_le_choose 2 (by omega))
  have hs1 : 1 ≤ s := by omega
  have hs_le_r2 : (s : ℝ) ≤ (r : ℝ) ^ 2 := by
    have hnat : 2 * s ≤ 2 * r ^ 2 := by
      have h2s : 2 * s = (r + 1) * r := by
        dsimp only [s]
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (r + 1)).two_dvd
      nlinarith
    have hcast : 2 * (s : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  have hs_le_log2 : (s : ℝ) ≤ (Real.log n) ^ 2 :=
    hs_le_r2.trans (pow_le_pow_left₀ hr_pos.le hr_le_log 2)
  set γ : ℝ := 1 / (8 * (r : ℝ))
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_le : γ ≤ 1 / 16 := by
    dsimp only [γ]
    refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  have hnγ_ge : (Real.log n) ^ 15 ≤ (n : ℝ) ^ γ :=
    log_pow_fifteen_le_rpow_gamma hlog_pos hloglog_pos hr2 hr_ub
  let H := cliqueHypergraph n r
  have hV_card : Fintype.card (OffDiagSym2 n) = n.choose 2 := card_offDiagSym2 n
  have hV_le_n2 : (Fintype.card (OffDiagSym2 n) : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [hV_card]
    have h2 : 2 * n.choose 2 ≤ n ^ 2 := by
      have hc : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have hle : n * (n - 1) ≤ n ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
      omega
    have hcast : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h2
    nlinarith
  have hV_ge_quarter : (n : ℝ) ^ 2 / 4 ≤ (Fintype.card (OffDiagSym2 n) : ℝ) := by
    rw [hV_card]
    have h2 : n ^ 2 ≤ n.choose 2 * 4 := by
      have hc : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have h4c : n.choose 2 * 4 = 2 * (2 * n.choose 2) := by ring
      rw [h4c, hc]
      zify [show 1 ≤ n by omega]
      nlinarith
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast h2
  have hH_ne : H.IsNonempty := by
    dsimp only [H]
    rw [UniformMultiHypergraph.isNonempty_iff, cliqueHypergraph_def,
      UniformMultiHypergraph.numEdges_ofSimpleEdges, Finset.card_pos, Finset.image_nonempty,
      Finset.powersetCard_nonempty]
    simpa using hr1_le_n
  set α : ℝ := 1 / 4
  set β : ℝ := (n : ℝ) ^ (-γ)
  set q : ℝ := (n : ℝ) ^ (-3 * γ)
  set E : ℝ := (n : ℝ) ^ ((r : ℝ) + 1 / 2)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hn_pos _
  have hβ_lt : β < 1 := Real.rpow_lt_one_of_one_lt_of_neg hn_gt1 (by linarith)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hn_pos _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hn_gt1 (by linarith)
  have hVE : (Fintype.card (OffDiagSym2 n) : ℝ) ≤ E := by
    refine hV_le_n2.trans ?_
    rw [← Real.rpow_natCast (n : ℝ) 2]
    refine Real.rpow_le_rpow_of_exponent_le hn_gt1.le ?_
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  have hαβq : 10 ^ 9 * (s : ℝ) ^ 7 ≤ α * β * q * (Fintype.card (OffDiagSym2 n) : ℝ) := by
    have hs7 : 10 ^ 9 * (s : ℝ) ^ 7 ≤ (Real.log n) ^ 15 := by
      calc 10 ^ 9 * (s : ℝ) ^ 7
          ≤ 10 ^ 9 * ((Real.log n) ^ 2) ^ 7 := by gcongr
        _ = (10 : ℝ) ^ 9 * (Real.log n) ^ 14 := by ring
        _ ≤ Real.log n * (Real.log n) ^ 14 := by gcongr
        _ = (Real.log n) ^ 15 := by ring
    have hn_quarter : (Real.log n) ^ 15 ≤ (1 / 16 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 4 * γ) := by
      have h16 : (16 : ℝ) * (Real.log n) ^ 15 ≤ (Real.log n) ^ 16 := by
        have : (16 : ℝ) ≤ Real.log n := le_trans (by norm_num) hlog_ge
        calc (16 : ℝ) * (Real.log n) ^ 15 ≤ Real.log n * (Real.log n) ^ 15 := by gcongr
          _ = (Real.log n) ^ 16 := by ring
      have hlog30 : (Real.log n) ^ 16 ≤ ((Real.log n) ^ 15) ^ 2 := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (le_trans (by norm_num) hlog_ge) (by norm_num)
      have hn2γ : ((Real.log n) ^ 15) ^ 2 ≤ (n : ℝ) ^ (2 * γ) := by
        calc ((Real.log n) ^ 15) ^ 2 ≤ ((n : ℝ) ^ γ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hnγ_ge 2
          _ = (n : ℝ) ^ (2 * γ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; ring_nf
      have hexp_cmp : 2 * γ ≤ (2 : ℝ) - 4 * γ := by linarith
      have hle := (h16.trans hlog30).trans
        (hn2γ.trans (Real.rpow_le_rpow_of_exponent_le hn_gt1.le hexp_cmp))
      linarith
    have hrhs : (1 / 16 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 4 * γ) ≤
        α * β * q * (Fintype.card (OffDiagSym2 n) : ℝ) := by
      calc (1 / 16 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 4 * γ)
          = (1 / 4 : ℝ) * (n : ℝ) ^ (-4 * γ) * ((n : ℝ) ^ 2 / 4) := by
              have hpow : (n : ℝ) ^ ((2 : ℝ) - 4 * γ) =
                  (n : ℝ) ^ (-4 * γ) * (n : ℝ) ^ (2 : ℝ) := by
                rw [← Real.rpow_add hn_pos]; ring_nf
              rw [hpow, Real.rpow_ofNat]; ring
        _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-4 * γ) * (Fintype.card (OffDiagSym2 n) : ℝ) :=
              mul_le_mul_of_nonneg_left hV_ge_quarter (by positivity)
        _ = α * β * q * (Fintype.card (OffDiagSym2 n) : ℝ) := by
              dsimp only [α, β, q]
              have hbq : (n : ℝ) ^ (-γ) * (n : ℝ) ^ (-3 * γ) = (n : ℝ) ^ (-4 * γ) := by
                rw [← Real.rpow_add hn_pos]; ring_nf
              rw [← hbq]; ring
    exact hs7.trans (hn_quarter.trans hrhs)
  have hqβ : 10 ^ 4 * (s : ℝ) ^ 5 * q ≤ β := by
    have hs5 : 10 ^ 4 * (s : ℝ) ^ 5 ≤ (n : ℝ) ^ (2 * γ) := by
      have h1 : 10 ^ 4 * (s : ℝ) ^ 5 ≤ (Real.log n) ^ 15 := by
        calc 10 ^ 4 * (s : ℝ) ^ 5 ≤ 10 ^ 4 * ((Real.log n) ^ 2) ^ 5 := by gcongr
          _ = (10 : ℝ) ^ 4 * (Real.log n) ^ 10 := by ring
          _ ≤ Real.log n * (Real.log n) ^ 10 := by
                gcongr; exact le_trans (by norm_num) hlog_ge
          _ = (Real.log n) ^ 11 := by ring
          _ ≤ (Real.log n) ^ 15 := pow_le_pow_right₀ (le_trans (by norm_num) hlog_ge) (by norm_num)
      have h2 : (n : ℝ) ^ γ ≤ (n : ℝ) ^ (2 * γ) :=
        Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
      exact h1.trans (hnγ_ge.trans h2)
    calc 10 ^ 4 * (s : ℝ) ^ 5 * q
        ≤ (n : ℝ) ^ (2 * γ) * (n : ℝ) ^ (-3 * γ) :=
          mul_le_mul_of_nonneg_right hs5 hq_pos.le
      _ = (n : ℝ) ^ (-γ) := by rw [← Real.rpow_add hn_pos]; ring_nf
  have hDelta : ∀ t : ℕ, 2 ≤ t → t ≤ s →
      (H.maxDeg t : ℝ) ≤
        (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * E / (Fintype.card (OffDiagSym2 n) : ℝ) := by
    intro t ht2 hts
    obtain ⟨ℓ, hℓ3, hℓr, ht_gt, ht_le⟩ := exists_ell_interval hr2 ht2 hts
    have hdeg_nat := cliqueHypergraph_maxDeg_le_pow (n := n) (by omega : 1 ≤ r) ht_gt
    have hdeg_R : (H.maxDeg t : ℝ) ≤ (n : ℝ) ^ ((r : ℝ) + 1 - (ℓ : ℝ)) := by
      have hc : (H.maxDeg t : ℝ) ≤ ((n ^ (r + 1 - ℓ) : ℕ) : ℝ) := Nat.cast_le.mpr hdeg_nat
      rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_sub hℓr, Nat.cast_add, Nat.cast_one] at hc
      exact hc
    have ht_le_prod : t - 1 ≤ r * (ℓ - 2) := by
      have h2c : 2 * (ℓ.choose 2 - 1) = (ℓ + 1) * (ℓ - 2) := by
        have hc : 2 * ℓ.choose 2 = ℓ * (ℓ - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd
        zify [show 1 ≤ ℓ.choose 2 by
          exact (by decide : 1 ≤ (3 : ℕ).choose 2).trans (Nat.choose_le_choose 2 hℓ3),
          show 1 ≤ ℓ by omega, show 2 ≤ ℓ by omega] at hc ⊢
        linarith
      have hℓ1_le : ℓ + 1 ≤ 2 * r := by omega
      have hmul : 2 * (t - 1) ≤ 2 * (r * (ℓ - 2)) := by
        calc 2 * (t - 1)
            ≤ 2 * (ℓ.choose 2 - 1) :=
                Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right ht_le 1)
          _ = (ℓ + 1) * (ℓ - 2) := h2c
          _ ≤ (2 * r) * (ℓ - 2) := Nat.mul_le_mul_right _ hℓ1_le
          _ = 2 * (r * (ℓ - 2)) := by ring
      omega
    have hbase_lt1 : q / (10 ^ 6 * (s : ℝ) ^ 5) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hs5_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ 5 :=
        one_le_pow₀ (by exact_mod_cast hs1 : (1 : ℝ) ≤ (s : ℝ))
      linarith
    have hpow_mono : (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (r * (ℓ - 2)) ≤
        (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) :=
      pow_le_pow_of_le_one (by positivity) hbase_lt1 ht_le_prod
    have hEV_ge : (n : ℝ) ^ ((r : ℝ) - 3 / 2) ≤ E / (Fintype.card (OffDiagSym2 n) : ℝ) := by
      have hV_pos : 0 < (Fintype.card (OffDiagSym2 n) : ℝ) :=
        lt_of_lt_of_le (by positivity) hV_ge_quarter
      calc (n : ℝ) ^ ((r : ℝ) - 3 / 2)
          = E / (n : ℝ) ^ 2 := by
              dsimp only [E]
              rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
              congr 1; push_cast; ring
        _ ≤ E / (Fintype.card (OffDiagSym2 n) : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hV_pos hV_le_n2
    have h1_le_ratio : 1 ≤ q / (10 ^ 6 * (s : ℝ) ^ 5) * (n : ℝ) ^ (4 * γ) := by
      have hrew : q * (n : ℝ) ^ (4 * γ) = (n : ℝ) ^ γ := by
        dsimp only [q]; rw [← Real.rpow_add hn_pos]; ring_nf
      rw [div_mul_eq_mul_div, hrew, one_le_div (by positivity)]
      have h1 : 10 ^ 6 * (s : ℝ) ^ 5 ≤ (Real.log n) ^ 15 := by
        calc 10 ^ 6 * (s : ℝ) ^ 5 ≤ 10 ^ 6 * ((Real.log n) ^ 2) ^ 5 := by gcongr
          _ = (10 : ℝ) ^ 6 * (Real.log n) ^ 10 := by ring
          _ ≤ Real.log n * (Real.log n) ^ 10 := by
                gcongr; exact le_trans (by norm_num) hlog_ge
          _ = (Real.log n) ^ 11 := by ring
          _ ≤ (Real.log n) ^ 15 := pow_le_pow_right₀ (le_trans (by norm_num) hlog_ge) (by norm_num)
      exact h1.trans hnγ_ge
    have hpow_ge1 : 1 ≤ (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (r * (ℓ - 2)) *
        ((n : ℝ) ^ (4 * γ)) ^ (r * (ℓ - 2)) := by
      rw [← mul_pow]
      exact one_le_pow₀ h1_le_ratio
    have hn4γ_pow : ((n : ℝ) ^ (4 * γ)) ^ (r * (ℓ - 2)) ≤ (n : ℝ) ^ ((ℓ : ℝ) - 5 / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hn_gt1.le ?_
      have hℓ3_r : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
      have hsub : ((ℓ - 2 : ℕ) : ℝ) = (ℓ : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ ℓ)]; norm_num
      dsimp only [γ]
      rw [Nat.cast_mul, hsub]
      have hsimp : 4 * (1 / (8 * (r : ℝ))) * ((r : ℝ) * ((ℓ : ℝ) - 2)) = ((ℓ : ℝ) - 2) / 2 := by
        field_simp [hr_pos.ne']; ring
      rw [hsimp]
      linarith
    calc (H.maxDeg t : ℝ)
        ≤ (n : ℝ) ^ ((r : ℝ) + 1 - (ℓ : ℝ)) := hdeg_R
      _ ≤ (n : ℝ) ^ ((r : ℝ) + 1 - (ℓ : ℝ)) *
            ((q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (r * (ℓ - 2)) *
              ((n : ℝ) ^ (4 * γ)) ^ (r * (ℓ - 2))) :=
          le_mul_of_one_le_right (by positivity) hpow_ge1
      _ ≤ (n : ℝ) ^ ((r : ℝ) + 1 - (ℓ : ℝ)) *
            ((q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * (n : ℝ) ^ ((ℓ : ℝ) - 5 / 2)) := by
          gcongr
      _ = (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * (n : ℝ) ^ ((r : ℝ) - 3 / 2) := by
          rw [mul_comm ((q / _) ^ _), ← mul_assoc, ← Real.rpow_add hn_pos]
          ring_nf
      _ ≤ (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * (E / (Fintype.card (OffDiagSym2 n) : ℝ)) :=
          mul_le_mul_of_nonneg_left hEV_ge (by positivity)
      _ = (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * E / (Fintype.card (OffDiagSym2 n) : ℝ) :=
          (mul_div_assoc _ _ _).symm
  rcases thm_main_packaged hs1 hH_ne (by norm_num : 0 < α) (by norm_num : α < 1)
      hβ_pos hβ_lt hq_pos hq_lt hVE hαβq hqβ hDelta with
    ⟨𝒞, h𝒞_card, h𝒞_cov, h𝒞_good⟩
  let 𝒢 : Finset (SimpleGraph (Fin n)) := 𝒞.image edgesToGraph
  refine ⟨𝒢, ?_, ?_, ?_⟩
  · have h𝒢_le_𝒞 : (𝒢.card : ℝ) ≤ (𝒞.card : ℝ) := by exact_mod_cast Finset.card_image_le
    refine h𝒢_le_𝒞.trans (h𝒞_card.trans (Real.exp_le_exp.mpr ?_))
    have hlog_ea : Real.log (Real.exp 1 / α) ≤ 3 := by
      dsimp only [α]
      rw [show Real.exp 1 / (1 / 4 : ℝ) = Real.exp 1 * 4 by ring,
        Real.log_mul (Real.exp_pos 1).ne' (by norm_num), Real.log_exp]
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; linarith [Real.log_two_lt_d9]
      linarith
    have hlog_eq : Real.log (Real.exp 1 / q) ≤ 2 * Real.log n := by
      dsimp only [q]
      rw [Real.log_div (Real.exp_pos 1).ne' hq_pos.ne', Real.log_exp,
        Real.log_rpow hn_pos]
      have h3γ : 3 * γ ≤ 1 := by linarith
      have h1_le_log : 1 ≤ Real.log n := le_trans (by norm_num) hlog_ge
      nlinarith
    have hβ_inv_q : β⁻¹ * q = (n : ℝ) ^ (-2 * γ) := by
      dsimp only [β, q]
      rw [← Real.rpow_neg hn_pos.le, neg_neg, ← Real.rpow_add hn_pos]
      ring_nf
    have hcoef_le_nγ : 6 * 10 ^ 4 * (Real.log n) ^ 11 ≤ (n : ℝ) ^ γ := by
      have h1 : 6 * 10 ^ 4 * (Real.log n) ^ 11 ≤ (Real.log n) ^ 15 := by
        calc 6 * 10 ^ 4 * (Real.log n) ^ 11
            ≤ Real.log n * (Real.log n) ^ 11 := by
                gcongr; exact le_trans (by norm_num) hlog_ge
          _ = (Real.log n) ^ 12 := by ring
          _ ≤ (Real.log n) ^ 15 := pow_le_pow_right₀ (le_trans (by norm_num) hlog_ge) (by norm_num)
      exact h1.trans hnγ_ge
    have hs5_log : (s : ℝ) ^ 5 ≤ (Real.log n) ^ 10 := by
      calc (s : ℝ) ^ 5 ≤ ((Real.log n) ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) hs_le_log2 5
        _ = (Real.log n) ^ 10 := by ring
    have hlog_ea_nn : 0 ≤ Real.log (Real.exp 1 / α) :=
      Real.log_nonneg (by dsimp only [α]; linarith [Real.exp_one_gt_d9])
    have hlog_eq_nn : 0 ≤ Real.log (Real.exp 1 / q) :=
      Real.log_nonneg ((one_le_div hq_pos).mpr (hq_lt.le.trans (by linarith [Real.exp_one_gt_d9])))
    calc 10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * Real.log (Real.exp 1 / α) *
            q * Real.log (Real.exp 1 / q) * (Fintype.card (OffDiagSym2 n) : ℝ)
        = (10 ^ 4 * (s : ℝ) ^ 5 * Real.log (Real.exp 1 / α) * Real.log (Real.exp 1 / q)) *
            (β⁻¹ * q) * (Fintype.card (OffDiagSym2 n) : ℝ) := by ring
      _ ≤ (10 ^ 4 * (Real.log n) ^ 10 * 3 * (2 * Real.log n)) *
            (n : ℝ) ^ (-2 * γ) * (n : ℝ) ^ 2 := by
            rw [hβ_inv_q]
            refine mul_le_mul ?_ hV_le_n2 (Nat.cast_nonneg _) (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left hs5_log (by norm_num)) hlog_ea
                hlog_ea_nn (by positivity))
              hlog_eq hlog_eq_nn (by positivity)
      _ = (6 * 10 ^ 4 * (Real.log n) ^ 11) * ((n : ℝ) ^ (-2 * γ) * (n : ℝ) ^ 2) := by ring
      _ ≤ (n : ℝ) ^ γ * ((n : ℝ) ^ (-2 * γ) * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef_le_nγ (by positivity)
      _ = (n : ℝ) ^ ((2 : ℝ) - γ) := by
            rw [← mul_assoc, ← Real.rpow_add hn_pos, ← Real.rpow_natCast (n : ℝ) 2,
              ← Real.rpow_add hn_pos]
            congr 1; push_cast; ring
  · intro H_gr hcf
    have hind : H.IsIndep (graphToEdges H_gr) := (isIndep_cliqueHypergraph_iff H_gr).mpr hcf
    rcases h𝒞_cov (graphToEdges H_gr) hind with ⟨C, hC_mem, hsub⟩
    refine ⟨edgesToGraph C, Finset.mem_image_of_mem _ hC_mem, ?_⟩
    rw [← edgesToGraph_graphToEdges H_gr, edgesToGraph_le_iff]
    exact hsub
  · intro G hG
    rcases Finset.mem_image.mp hG with ⟨C, hC_mem, rfl⟩
    intro _
    rcases h𝒞_good C hC_mem with hsmall | ⟨W, hWC, hW_card, hW_edges⟩
    · left
      rw [card_edgeFinset_edgesToGraph C]
      have hV_strict : (Fintype.card (OffDiagSym2 n) : ℝ) < (n : ℝ) ^ 2 / 2 := by
        rw [hV_card]
        have hc : 2 * n.choose 2 = n * (n - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
        have hlt_nat : 2 * n.choose 2 < n ^ 2 := by
          rw [hc, sq]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        have hlt_R : 2 * (n.choose 2 : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hlt_nat
        linarith
      dsimp only [α] at hsmall
      linarith
    · right
      let G' := edgesToGraph W
      refine ⟨G', edgesToGraph_le_iff.mpr hWC, ?_⟩
      intro _
      refine ⟨?_, ?_⟩
      · rw [card_edgeFinset_edgesToGraph C, card_edgeFinset_edgesToGraph W]
        have hC_le_n2 : (C.card : ℝ) ≤ (n : ℝ) ^ 2 :=
          (Nat.cast_le.mpr (Finset.card_le_univ C)).trans hV_le_n2
        have hβC_le : β * (C.card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) - γ) := by
          calc β * (C.card : ℝ) ≤ (n : ℝ) ^ (-γ) * (n : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hC_le_n2 hβ_pos.le
            _ = (n : ℝ) ^ ((2 : ℝ) - γ) := by
                rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
                congr 1; push_cast; ring
        linarith
      · have hcl : ((G'.cliqueFinset (r + 1)).card : ℝ) = ((H.induce W).numEdges : ℝ) := by
          have heq := induce_cliqueHypergraph_numEdges (by omega : 1 ≤ r) G'
          rw [graphToEdges_edgesToGraph W] at heq
          exact_mod_cast heq.symm
        rwa [hcl]

end ContainersCliqueFree

/-! ### 3. Almost All `K_{r+1}`-Free Graphs Are Almost `r`-Partite (Theorem 6.2) -/

section AlmostAllAlmostPartite

/-- The finite family `ℱ` of `K_{r+1}`-free simple graphs on `Fin n` that are
`(8 * Real.log n) ^ (-15) * n ^ 2`-far from being `r`-partite (Theorem 6.2). -/
noncomputable def farCliqueFreeGraphs (n r : ℕ) : Finset (SimpleGraph (Fin n)) :=
  @Finset.filter (SimpleGraph (Fin n))
    (fun G ↦ G.CliqueFree (r + 1) ∧
      @IsFarFromPartiteReal (Fin n) _ G (Classical.decRel G.Adj) r
        ((8 * Real.log n) ^ (-(15 : ℝ)) * (n : ℝ) ^ 2))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `farCliqueFreeGraphs`. -/
lemma farCliqueFreeGraphs_def (n r : ℕ) :
    farCliqueFreeGraphs n r =
      @Finset.filter (SimpleGraph (Fin n))
        (fun G ↦ G.CliqueFree (r + 1) ∧
          @IsFarFromPartiteReal (Fin n) _ G (Classical.decRel G.Adj) r
            ((8 * Real.log n) ^ (-(15 : ℝ)) * (n : ℝ) ^ 2))
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `farCliqueFreeGraphs`. -/
@[simp, grind =]
lemma mem_farCliqueFreeGraphs_iff {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G ∈ farCliqueFreeGraphs n r ↔
      G.CliqueFree (r + 1) ∧
        IsFarFromPartiteReal G r ((8 * Real.log n) ^ (-(15 : ℝ)) * (n : ℝ) ^ 2) := by
  dsimp only [farCliqueFreeGraphs]
  rw [@Finset.mem_filter _ _ (Classical.decPred _), and_iff_right (Finset.mem_univ G)]
  refine and_congr_right fun _ ↦ forall_congr' fun c ↦ ?_
  have heq : @monoEdgeFinset (Fin n) _ G (Classical.decRel G.Adj) r c = monoEdgeFinset G c := by
    ext e; induction e using Sym2.ind with | _ u v =>
    rw [@mem_monoEdgeFinset_iff (Fin n) _ G (Classical.decRel G.Adj), mem_monoEdgeFinset_iff]
  rw [heq]

/-- For all sufficiently large `n` and all `r` with `2 ≤ r ≤ log n / (121 * log (log n))`, the
number of `K_{r+1}`-free subgraphs of `K_n` that are `(8 * log n) ^ (-15) * n ^ 2`-far from being
`r`-partite is at most `2 ^ (SimpleGraph.turanNumber n r - n)` (Theorem 6.2). -/
theorem thm_almost_all_almost_partite :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ r : ℕ,
      2 ≤ r → (r : ℝ) ≤ Real.log n / (121 * Real.log (Real.log n)) →
      ((farCliqueFreeGraphs n r).card : ℝ) ≤
        (2 : ℝ) ^ ((SimpleGraph.turanNumber n r : ℝ) - (n : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := prop_containers_clique_free
  refine ⟨max N₁ (max cliqueThresholdN₀ (Nat.ceil (Real.exp (Real.exp 400)) + 1)),
    fun n hn r hr2 hr_ub121 ↦ ?_⟩
  classical
  have hn_th : cliqueThresholdN₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_400 : Nat.ceil (Real.exp (Real.exp 400)) + 1 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  obtain ⟨hlog_ge, hloglog_ge, hn4⟩ := cliqueThreshold_bounds hn_th
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlog_ge
  have hloglog_pos : 0 < Real.log (Real.log n) := lt_of_lt_of_le (by positivity) hloglog_ge
  have hr_ub : (r : ℝ) ≤ Real.log n / (120 * Real.log (Real.log n)) :=
    hr_ub121.trans (div_le_div_of_nonneg_left hlog_pos.le (by positivity) (by linarith))
  obtain ⟨𝒢, h𝒢_card, h𝒢_cov, h𝒢_prop⟩ :=
    hN₁ n (le_trans (le_max_left _ _) hn) r hr2 hr_ub
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  set γ : ℝ := 1 / (8 * (r : ℝ))
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_le : γ ≤ 1 / 16 := by
    dsimp only [γ]
    refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  have hnγ_ge : (Real.log n) ^ 15 ≤ (n : ℝ) ^ γ :=
    log_pow_fifteen_le_rpow_gamma hlog_pos hloglog_pos hr2 hr_ub
  have hnγ_ge121 : (Real.log n) ^ (121 / 8 : ℝ) ≤ (n : ℝ) ^ γ := by
    have hmul : (8 * (r : ℝ)) * ((121 / 8 : ℝ) * Real.log (Real.log n)) ≤ Real.log n := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 121 * Real.log (Real.log n))).mp hr_ub121
      linarith
    have hdiv : (121 / 8 : ℝ) * Real.log (Real.log n) ≤ Real.log n / (8 * (r : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    calc (Real.log n) ^ (121 / 8 : ℝ)
        = Real.exp (Real.log (Real.log n) * (121 / 8 : ℝ)) := Real.rpow_def_of_pos hlog_pos _
      _ ≤ Real.exp (Real.log n / (8 * (r : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ) ^ γ := by dsimp only [γ]; rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  set δ : ℝ := (8 * Real.log n) ^ (-(15 : ℝ))
  let 𝒢₂ := 𝒢.filter fun G ↦
    (G.edgeFinset.card : ℝ) <
      (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - 2 * (n : ℝ) ^ ((2 : ℝ) - γ)
  -- Step 1: Every graph in `farCliqueFreeGraphs n r` is covered by `𝒢₂`.
  have h5_le_δ : 5 * (n : ℝ) ^ ((2 : ℝ) - γ) ≤ δ * (n : ℝ) ^ 2 := by
    have hδ_eq : δ = ((8 * Real.log n) ^ 15)⁻¹ := by
      dsimp only [δ]
      rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
    have hlog_ge_e400 : Real.exp 400 ≤ Real.log n := by
      have hexp400 : Real.exp (Real.exp 400) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans
          (by exact_mod_cast (by omega : Nat.ceil (Real.exp (Real.exp 400)) ≤ n))
      exact (Real.le_log_iff_exp_le hn_pos).mpr hexp400
    have h58_le : 5 * (8 : ℝ) ^ 15 ≤ (Real.log n) ^ (1 / 8 : ℝ) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow8 : (5 * (8 : ℝ) ^ 15) ^ (8 : ℝ) ≤ Real.log n := by
        calc (5 * (8 : ℝ) ^ 15) ^ (8 : ℝ)
            = (5 * (8 : ℝ) ^ 15) ^ (8 : ℕ) := Real.rpow_natCast _ 8
          _ ≤ (2 ^ 50 : ℝ) ^ (8 : ℕ) := by gcongr; norm_num
          _ = (2 : ℝ) ^ (400 : ℕ) := by rw [← pow_mul]
          _ ≤ (Real.exp 1) ^ (400 : ℕ) := pow_le_pow_left₀ zero_le_two h2e 400
          _ = Real.exp 400 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.log n := hlog_ge_e400
      calc 5 * (8 : ℝ) ^ 15
          = ((5 * (8 : ℝ) ^ 15) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (Real.log n) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hpow8 (by norm_num)
    have hmul : 5 * (8 * Real.log n) ^ 15 ≤ (Real.log n) ^ (121 / 8 : ℝ) := by
      calc 5 * (8 * Real.log n) ^ 15
          = (5 * (8 : ℝ) ^ 15) * (Real.log n) ^ 15 := by ring
        _ ≤ (Real.log n) ^ (1 / 8 : ℝ) * (Real.log n) ^ (15 : ℝ) := by
              rw [Real.rpow_ofNat]; exact mul_le_mul_of_nonneg_right h58_le (by positivity)
        _ = (Real.log n) ^ (121 / 8 : ℝ) := by
              rw [← Real.rpow_add hlog_pos]; norm_num
    have h5nγ : 5 ≤ δ * (n : ℝ) ^ γ := by
      rw [hδ_eq, le_inv_mul_iff₀ (by positivity)]
      linarith [hmul.trans hnγ_ge121]
    calc 5 * (n : ℝ) ^ ((2 : ℝ) - γ)
        = 5 * ((n : ℝ) ^ (-γ) * (n : ℝ) ^ 2) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
            congr 2; push_cast; ring
      _ ≤ (δ * (n : ℝ) ^ γ) * ((n : ℝ) ^ (-γ) * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h5nγ (by positivity)
      _ = δ * ((n : ℝ) ^ γ * (n : ℝ) ^ (-γ)) * (n : ℝ) ^ 2 := by ring
      _ = δ * (n : ℝ) ^ 2 := by
            rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hcov₂ : ∀ H ∈ farCliqueFreeGraphs n r, ∃ G ∈ 𝒢₂, H ≤ G := by
    intro H hH
    rw [mem_farCliqueFreeGraphs_iff] at hH
    obtain ⟨G, hG_mem, hHG⟩ := h𝒢_cov H hH.1
    refine ⟨G, Finset.mem_filter.mpr ⟨hG_mem, ?_⟩, hHG⟩
    by_contra hnot_lt
    push Not at hnot_lt
    have hG_gt_eighth : (n : ℝ) ^ 2 / 8 ≤ (G.edgeFinset.card : ℝ) := by
      have h1r : (1 / 2 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
        have hle_half : 1 / (r : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast hr2)
        linarith
      have h2n : 2 * (n : ℝ) ^ ((2 : ℝ) - γ) ≤ (n : ℝ) ^ 2 / 8 := by
        have h16 : (16 : ℝ) ≤ (Real.log n) ^ 15 :=
          (by norm_num : (16 : ℝ) ≤ ((10 : ℝ) ^ 9) ^ 15).trans
            (pow_le_pow_left₀ (by positivity) hlog_ge 15)
        have h16_nγ : (16 : ℝ) ≤ (n : ℝ) ^ γ := h16.trans hnγ_ge
        have hpow : (n : ℝ) ^ ((2 : ℝ) - γ) = (n : ℝ) ^ 2 / (n : ℝ) ^ γ := by
          rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_ofNat, Real.rpow_neg hn_pos.le,
            div_eq_mul_inv]
        rw [hpow]
        have hdiv : (n : ℝ) ^ 2 / (n : ℝ) ^ γ ≤ (n : ℝ) ^ 2 / 16 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h16_nγ
        linarith
      have hquarter : (n : ℝ) ^ 2 / 4 ≤ (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) := by nlinarith
      linarith
    rcases h𝒢_prop G hG_mem with hlt8 | ⟨G', hG'_le, hG'_spec⟩
    · linarith
    · obtain ⟨hG'_edges, hG'_cliques⟩ := hG'_spec
      have hexp_fac : Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ) ≤ (n : ℝ) ^ (1 / 60 : ℝ) := by
        have hrfac : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by
          exact_mod_cast Nat.factorial_le_pow r
        have hr_le_log : (r : ℝ) ≤ Real.log n :=
          hr_ub.trans (div_le_self hlog_pos.le (by linarith))
        have hlogr : Real.log r ≤ Real.log (Real.log n) := Real.log_le_log hr_pos hr_le_log
        have hpow_r : (r : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log r) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos, mul_comm]
        have hexp_arg : 2 * (r : ℝ) + (r : ℝ) * Real.log r ≤ Real.log n / 60 := by
          have h1 : 2 + Real.log r ≤ 2 * Real.log (Real.log n) := by linarith
          calc 2 * (r : ℝ) + (r : ℝ) * Real.log r
              = (r : ℝ) * (2 + Real.log r) := by ring
            _ ≤ (Real.log n / (120 * Real.log (Real.log n))) * (2 * Real.log (Real.log n)) :=
                  mul_le_mul hr_ub h1 (by positivity) (by positivity)
            _ = Real.log n / 60 := by field_simp [hloglog_pos.ne']; ring
        calc Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ)
            ≤ Real.exp (2 * (r : ℝ)) * Real.exp ((r : ℝ) * Real.log r) := by
                rw [← hpow_r]
                exact mul_le_mul_of_nonneg_left hrfac (Real.exp_pos _).le
          _ = Real.exp (2 * (r : ℝ) + (r : ℝ) * Real.log r) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (Real.log n / 60) := Real.exp_le_exp.mpr hexp_arg
          _ = (n : ℝ) ^ (1 / 60 : ℝ) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
      have hstab := supersaturated_stability_minMonoEdges G'
        (by rw [Fintype.card_fin]; omega) hr1
      rw [Fintype.card_fin] at hstab
      have hcl_lt := hstab.trans_lt hG'_cliques
      have hden_pos : 0 < Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ) :=
        mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos r))
      have hexcess_lt :
          (G'.edgeFinset.card : ℝ) + (minMonoEdges G' r hr1 : ℝ) -
            (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) < (n : ℝ) ^ (7 / 4 : ℝ) := by
        have hmul_lt : ((n : ℝ) ^ (r - 1)) * ((G'.edgeFinset.card : ℝ) +
            (minMonoEdges G' r hr1 : ℝ) - (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2)) <
            (n : ℝ) ^ ((r : ℝ) + 1 / 2) * (Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ)) := by
          rwa [div_mul_eq_mul_div, div_lt_iff₀ hden_pos] at hcl_lt
        have hrhs_le : (n : ℝ) ^ ((r : ℝ) + 1 / 2) *
            (Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ)) ≤
            ((n : ℝ) ^ (r - 1)) * (n : ℝ) ^ (7 / 4 : ℝ) := by
          calc (n : ℝ) ^ ((r : ℝ) + 1 / 2) * (Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ))
              ≤ (n : ℝ) ^ ((r : ℝ) + 1 / 2) * (n : ℝ) ^ (1 / 60 : ℝ) :=
                  mul_le_mul_of_nonneg_left hexp_fac (by positivity)
            _ = (n : ℝ) ^ ((r : ℝ) + 1 / 2 + 1 / 60) := (Real.rpow_add hn_pos _ _).symm
            _ ≤ (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) + 7 / 4) := by
                  refine Real.rpow_le_rpow_of_exponent_le hn_gt1.le ?_
                  rw [Nat.cast_sub hr1]; push_cast; linarith
            _ = ((n : ℝ) ^ (r - 1)) * (n : ℝ) ^ (7 / 4 : ℝ) := by
                  rw [Real.rpow_add hn_pos, Real.rpow_natCast]
        exact lt_of_mul_lt_mul_left (hmul_lt.trans_le hrhs_le) (by positivity)
      have hn74_le : (n : ℝ) ^ (7 / 4 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) - γ) :=
        Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
      obtain ⟨c, hc⟩ := exists_coloring_card_eq_minMonoEdges G' r hr1
      have hmono_H : ((monoEdgeFinset H c).card : ℝ) ≤
          (minMonoEdges G' r hr1 : ℝ) + ((G.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ)) := by
        have hsub_m :
            monoEdgeFinset H c ⊆ monoEdgeFinset G' c ∪ (G.edgeFinset \ G'.edgeFinset) := by
          intro e he
          induction e using Sym2.ind with | _ u v =>
          rw [mem_monoEdgeFinset_iff] at he
          by_cases hadj' : G'.Adj u v
          · exact Finset.mem_union_left _ ((mem_monoEdgeFinset_iff G' c u v).mpr ⟨hadj', he.2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
              ⟨G.mem_edgeFinset.mpr (hHG he.1), fun hm ↦ hadj' (G'.mem_edgeFinset.mp hm)⟩)
        have hcard_nat : (monoEdgeFinset H c).card ≤
            (monoEdgeFinset G' c).card + (G.edgeFinset.card - G'.edgeFinset.card) := by
          calc (monoEdgeFinset H c).card
              ≤ (monoEdgeFinset G' c ∪ (G.edgeFinset \ G'.edgeFinset)).card :=
                  Finset.card_le_card hsub_m
            _ ≤ (monoEdgeFinset G' c).card + (G.edgeFinset \ G'.edgeFinset).card :=
                  Finset.card_union_le _ _
            _ = (monoEdgeFinset G' c).card + (G.edgeFinset.card - G'.edgeFinset.card) := by
                  rw [Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono hG'_le)]
        rw [hc] at hcard_nat
        have hle_e : G'.edgeFinset.card ≤ G.edgeFinset.card :=
          Finset.card_le_card (SimpleGraph.edgeFinset_mono hG'_le)
        have hcast : ((monoEdgeFinset H c).card : ℝ) ≤
            (minMonoEdges G' r hr1 : ℝ) + ((G.edgeFinset.card - G'.edgeFinset.card : ℕ) : ℝ) :=
          by exact_mod_cast hcard_nat
        rwa [Nat.cast_sub hle_e] at hcast
      have hmono_le_5 : ((monoEdgeFinset H c).card : ℝ) ≤ 5 * (n : ℝ) ^ ((2 : ℝ) - γ) := by
        linarith
      have hfar_c := hH.2 c
      linarith
  -- Step 2: Sum `2 ^ e(G)` over `G ∈ 𝒢₂`.
  let subOf : SimpleGraph (Fin n) → Finset (SimpleGraph (Fin n)) :=
    fun G ↦ Finset.univ.filter (· ≤ G)
  have hsub_union : farCliqueFreeGraphs n r ⊆ 𝒢₂.biUnion subOf := by
    intro H hH
    obtain ⟨G, hG, hHG⟩ := hcov₂ H hH
    exact Finset.mem_biUnion.mpr ⟨G, hG, Finset.mem_filter.mpr ⟨Finset.mem_univ H, hHG⟩⟩
  have hsubOf_card : ∀ G : SimpleGraph (Fin n),
      ((subOf G).card : ℝ) = (2 : ℝ) ^ (G.edgeFinset.card : ℝ) := by
    intro G
    have hbij : (subOf G).card = (graphToEdges G).powerset.card := by
      refine Finset.card_bij (fun H _ ↦ graphToEdges H)
        (fun H hH ↦ Finset.mem_powerset.mpr
          (graphToEdges_subset_iff.mpr (Finset.mem_filter.mp hH).2))
        (fun H₁ _ H₂ _ h ↦ by
          rw [← edgesToGraph_graphToEdges H₁, ← edgesToGraph_graphToEdges H₂, h])
        fun S hS ↦ ⟨edgesToGraph S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          graphToEdges_edgesToGraph S⟩
      rw [← edgesToGraph_graphToEdges G, edgesToGraph_le_iff]
      exact Finset.mem_powerset.mp hS
    rw [hbij, Finset.card_powerset, card_graphToEdges G, Nat.cast_pow, Nat.cast_ofNat,
      Real.rpow_natCast]
  have hturan_low := sub_le_turanNumber_real n r hr1
  have hterm_le : ∀ G ∈ 𝒢₂,
      ((subOf G).card : ℝ) ≤
        (2 : ℝ) ^ ((SimpleGraph.turanNumber n r : ℝ) + (n : ℝ) - 2 * (n : ℝ) ^ ((2 : ℝ) - γ)) := by
    intro G hG
    rw [hsubOf_card G]
    have hlt := (Finset.mem_filter.mp hG).2
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    linarith
  have hsum_nat : (farCliqueFreeGraphs n r).card ≤ ∑ G ∈ 𝒢₂, (subOf G).card :=
    (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
  have h𝒢₂_le_𝒢 : (𝒢₂.card : ℝ) ≤ (𝒢.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  have hexp_to_2 : Real.exp ((n : ℝ) ^ ((2 : ℝ) - γ)) ≤
      (2 : ℝ) ^ ((3 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - γ)) := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    refine Real.exp_le_exp.mpr ?_
    have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
    have hnn : 0 ≤ (n : ℝ) ^ ((2 : ℝ) - γ) := by positivity
    nlinarith
  have hn_dom : 4 * (n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) - γ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - γ) := by
      have h1 : (4 : ℝ) ≤ (n : ℝ) ^ γ :=
        (by norm_num : (4 : ℝ) ≤ ((10 : ℝ) ^ 9) ^ 15).trans
          ((pow_le_pow_left₀ (by positivity) hlog_ge 15).trans hnγ_ge)
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith))
    calc 4 * (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - γ) * (n : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h4 hn_pos.le
      _ = (n : ℝ) ^ ((2 : ℝ) - γ) := by rw [← Real.rpow_add hn_pos]; ring_nf
  calc ((farCliqueFreeGraphs n r).card : ℝ)
      ≤ ∑ G ∈ 𝒢₂, ((subOf G).card : ℝ) := by exact_mod_cast hsum_nat
    _ ≤ ∑ _G ∈ 𝒢₂,
          (2 : ℝ) ^ ((SimpleGraph.turanNumber n r : ℝ) + (n : ℝ) -
            2 * (n : ℝ) ^ ((2 : ℝ) - γ)) :=
          Finset.sum_le_sum hterm_le
    _ = (𝒢₂.card : ℝ) *
          (2 : ℝ) ^ ((SimpleGraph.turanNumber n r : ℝ) + (n : ℝ) -
            2 * (n : ℝ) ^ ((2 : ℝ) - γ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - γ)) *
          (2 : ℝ) ^ ((SimpleGraph.turanNumber n r : ℝ) + (n : ℝ) -
            2 * (n : ℝ) ^ ((2 : ℝ) - γ)) :=
          mul_le_mul_of_nonneg_right (h𝒢₂_le_𝒢.trans (h𝒢_card.trans hexp_to_2))
            (Real.rpow_nonneg zero_le_two _)
    _ = (2 : ℝ) ^ ((3 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - γ) +
          ((SimpleGraph.turanNumber n r : ℝ) + (n : ℝ) - 2 * (n : ℝ) ^ ((2 : ℝ) - γ))) :=
          (Real.rpow_add zero_lt_two _ _).symm
    _ ≤ (2 : ℝ) ^ ((SimpleGraph.turanNumber n r : ℝ) - (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

end AlmostAllAlmostPartite

end Papers.arxiv_1910_09208

end

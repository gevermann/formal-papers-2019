module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanveer Iqbal, Syed Ahtsham Ul Haq Bokhary,
   "Paired domination and 2- distance Paired domination of the flower graph $f_{n\times m}$",
   arXiv:1907.01210 (v1), https://arxiv.org/abs/1907.01210. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.Lattice.Nat

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Paired Domination and Distance Paired Domination Foundations

Foundational definitions, structural characterizations, existence and attainment theorems, parity
properties, and comparison bounds for dominating sets (`IsDominatingSet`), $k$-distance dominating
sets (`IsDistDominatingSet`), paired dominating sets (`IsPairedDominatingSet`), $k$-distance paired
dominating sets (`IsDistPairedDominatingSet`), the paired domination number $\gamma_p(G)$
(`pairedDomNum`), and the $k$-distance paired domination number $\gamma_p^k(G)$
(`distPairedDomNum`) on canonical `SimpleGraph` carriers under standard Lean axioms.

## Main declarations

- **Induced perfect matchings and disjoint-edge covers**: `HasInducedPerfectMatching`,
  `hasInducedPerfectMatching_def`, `hasInducedPerfectMatching_iff`,
  `hasInducedPerfectMatching_empty`, `IsDisjointEdgeCover`, `isDisjointEdgeCover_def`,
  `isDisjointEdgeCover_iff`, `IsDisjointEdgeCover.card_eq_two_mul`,
  `IsDisjointEdgeCover.hasInducedPerfectMatching`,
  `HasInducedPerfectMatching.exists_isDisjointEdgeCover`,
  `hasInducedPerfectMatching_coe_iff_exists_isDisjointEdgeCover`,
  `HasInducedPerfectMatching.even_card`, `isDisjointEdgeCover_singleton`,
  `exists_adj_eq_pair_of_hasInducedPerfectMatching_of_card_eq_two`.
- **Domination, paired, and $k$-distance paired dominating sets**: `IsDominatingSet`,
  `IsDistDominatingSet`, `IsPairedDominatingSet`, `isPairedDominatingSet_def`,
  `isPairedDominatingSet_iff`, `IsDistPairedDominatingSet`, `isDistPairedDominatingSet_def`,
  `isDistPairedDominatingSet_iff`, `isDistPairedDominatingSet_one_iff`,
  `isDistPairedDominatingSet_iff_compl`, `IsDistPairedDominatingSet.mono_dist`,
  `IsPairedDominatingSet.isDistPairedDominatingSet`, `isPairedDominatingSet_image_iff`,
  `isDistPairedDominatingSet_image_iff`, `isDistPairedDominatingSet_of_isDisjointEdgeCover`,
  `IsDistPairedDominatingSet.exists_isDisjointEdgeCover`.
- **Domination, paired, and $k$-distance paired domination numbers**: `dominationNumber`,
  `distDomNum`, `pairedDomNum`, `distPairedDomNum`, `pairedDomNum_def`, `distPairedDomNum_def`,
  `distPairedDomNum_one`, `pairedDomNum_le_of_isPairedDominatingSet`,
  `distPairedDomNum_le_of_isDistPairedDominatingSet`,
  `exists_isPairedDominatingSet_of_hasNoIsolatedVertices`,
  `exists_isPairedDominatingSet_card_eq_pairedDomNum`,
  `exists_isDistPairedDominatingSet_card_eq_distPairedDomNum`,
  `le_pairedDomNum_iff`, `le_distPairedDomNum_iff`, `even_pairedDomNum`, `even_distPairedDomNum`,
  `dominationNumber_le_pairedDomNum`, `totalDominationNumber_le_pairedDomNum`,
  `distDomNum_le_distPairedDomNum`, `distPairedDomNum_anti`, `distPairedDomNum_le_pairedDomNum`,
  `pairedDomNum_eq_of_iso`, `distPairedDomNum_eq_of_iso`, `pairedDomNum_top_fin_three`,
  `pairedDomNum_pathGraph_five`, `distPairedDomNum_two_pathGraph_five`.

## Source correspondence

Formalizes the definitions and foundational properties of paired domination and $k$-distance paired
domination in `arXiv:1907.01210v1`, Abstract and Section 1
(`Paired_domination_and_2_paired_domination_of_flower_graph.tex`, lines 60–87).
-/

@[expose] public section

namespace Papers.arxiv_1907_01210

/-! ### 1. Induced Perfect Matchings and Disjoint-Edge Covers -/

/-- A vertex subset `D : Set V` of a simple graph `G` has an **induced perfect matching** if the
induced subgraph `G.induce D` admits a perfect matching (`SimpleGraph.Subgraph.IsPerfectMatching`).
-/
def HasInducedPerfectMatching {V : Type*} (G : SimpleGraph V) (D : Set V) : Prop :=
  ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching

/-- Definitional expansion of `HasInducedPerfectMatching`. -/
theorem hasInducedPerfectMatching_def {V : Type*} (G : SimpleGraph V) (D : Set V) :
    HasInducedPerfectMatching G D = ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching := rfl

/-- Logical characterization of `HasInducedPerfectMatching`. -/
@[grind =]
theorem hasInducedPerfectMatching_iff {V : Type*} {G : SimpleGraph V} {D : Set V} :
    HasInducedPerfectMatching G D ↔ ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching := Iff.rfl

/-- The empty vertex set always admits an induced perfect matching. -/
@[simp]
theorem hasInducedPerfectMatching_empty {V : Type*} (G : SimpleGraph V) :
    HasInducedPerfectMatching G (∅ : Set V) :=
  ⟨⊥, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun v ↦ False.elim v.2⟩

/-- Adding edges to `G` preserves `HasInducedPerfectMatching`. -/
theorem HasInducedPerfectMatching.of_le {V : Type*} {G H : SimpleGraph V} {D : Set V}
    (h : HasInducedPerfectMatching G D) (hle : G ≤ H) : HasInducedPerfectMatching H D := by
  obtain ⟨M, hM⟩ := h
  have hle' : G.induce D ≤ H.induce D := fun _ _ hadj ↦ hle hadj
  refine ⟨M.map (SimpleGraph.Hom.ofLE hle'), hM.1.map_ofLE hle', fun v ↦ ?_⟩
  simp only [SimpleGraph.Subgraph.map_verts, SimpleGraph.Hom.coe_ofLE, id_eq, Set.image_id']
  exact hM.2 v

private def iso_induce {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set V) : G.induce D ≃g H.induce (e '' D) where
  toFun x := ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    obtain ⟨x, hx, hxe⟩ := y.2
    have hxy : e.symm y.1 = x := e.symm_apply_eq.mpr hxe.symm
    exact hxy ▸ hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

private lemma hasPerfectMatching_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂) {M : G₁.Subgraph} (hM : M.IsPerfectMatching) :
    ∃ N : G₂.Subgraph, N.IsPerfectMatching :=
  ⟨M.map f.toHom, (SimpleGraph.Subgraph.Iso.isMatching_map f).mpr hM.1, fun y ↦
    ⟨f.symm y, hM.2 (f.symm y), f.apply_symm_apply y⟩⟩

/-- Graph isomorphisms preserve and reflect `HasInducedPerfectMatching`. -/
theorem hasInducedPerfectMatching_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set V) :
    HasInducedPerfectMatching H (e '' D) ↔ HasInducedPerfectMatching G D :=
  ⟨fun ⟨_, hN⟩ ↦ hasPerfectMatching_of_iso (iso_induce e D).symm hN,
    fun ⟨_, hM⟩ ↦ hasPerfectMatching_of_iso (iso_induce e D) hM⟩

/-- A finite edge set `E : Finset (Sym2 V)` is a **disjoint-edge cover** of a vertex finset
`D : Finset V` in `G` if every element of `E` is an edge of `G`, the edges in `E` are pairwise
vertex-disjoint, and `D` equals the union of the endpoints of edges in `E`. -/
def IsDisjointEdgeCover {V : Type*} (G : SimpleGraph V) (E : Finset (Sym2 V)) (D : Finset V) :
    Prop :=
  (∀ e ∈ E, e ∈ G.edgeSet) ∧
    (E : Set (Sym2 V)).Pairwise (fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V)) ∧
    (D : Set V) = ⋃ e ∈ E, (e : Set V)

/-- Definitional expansion of `IsDisjointEdgeCover`. -/
theorem isDisjointEdgeCover_def {V : Type*} (G : SimpleGraph V) (E : Finset (Sym2 V))
    (D : Finset V) :
    IsDisjointEdgeCover G E D =
      ((∀ e ∈ E, e ∈ G.edgeSet) ∧
        (E : Set (Sym2 V)).Pairwise (fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V)) ∧
        (D : Set V) = ⋃ e ∈ E, (e : Set V)) := rfl

/-- Logical characterization of `IsDisjointEdgeCover`. -/
@[grind =]
theorem isDisjointEdgeCover_iff {V : Type*} {G : SimpleGraph V} {E : Finset (Sym2 V)}
    {D : Finset V} :
    IsDisjointEdgeCover G E D ↔
      (∀ e ∈ E, e ∈ G.edgeSet) ∧
        (E : Set (Sym2 V)).Pairwise (fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V)) ∧
        (D : Set V) = ⋃ e ∈ E, (e : Set V) := Iff.rfl

/-- The empty edge set is a disjoint-edge cover of the empty vertex finset. -/
@[simp]
theorem isDisjointEdgeCover_empty {V : Type*} (G : SimpleGraph V) :
    IsDisjointEdgeCover G ∅ ∅ := by
  simp [IsDisjointEdgeCover]

/-- Membership in `D` under `IsDisjointEdgeCover G E D` holds iff the vertex belongs to some edge
in `E`. -/
theorem IsDisjointEdgeCover.mem_iff {V : Type*} {G : SimpleGraph V} {E : Finset (Sym2 V)}
    {D : Finset V} (h : IsDisjointEdgeCover G E D) (v : V) :
    v ∈ D ↔ ∃ e ∈ E, v ∈ e := by
  have hv := Set.ext_iff.mp h.2.2 v
  simpa using hv

/-- Adding edges to `G` preserves `IsDisjointEdgeCover`. -/
theorem IsDisjointEdgeCover.of_le {V : Type*} {G H : SimpleGraph V} {E : Finset (Sym2 V)}
    {D : Finset V} (h : IsDisjointEdgeCover G E D) (hle : G ≤ H) : IsDisjointEdgeCover H E D :=
  ⟨fun e he ↦ SimpleGraph.edgeSet_mono hle (h.1 e he), h.2.1, h.2.2⟩

/-- A single edge `s(u, v)` of `G` forms a disjoint-edge cover of `{u, v}`. -/
theorem isDisjointEdgeCover_singleton {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : IsDisjointEdgeCover G {s(u, v)} {u, v} := by
  refine ⟨fun e he ↦ ?_, by simp [Set.pairwise_singleton], ?_⟩
  · rw [Finset.mem_singleton.mp he]
    exact G.mem_edgeSet.mpr huv
  · ext x
    simp

/-- Every vertex finset `D` admitting a disjoint-edge cover `E` in `G` has `D.card = 2 * E.card`. -/
theorem IsDisjointEdgeCover.card_eq_two_mul {V : Type*} {G : SimpleGraph V} {E : Finset (Sym2 V)}
    {D : Finset V} (h : IsDisjointEdgeCover G E D) : D.card = 2 * E.card := by
  classical
  have hD : D = E.biUnion Sym2.toFinset := by
    ext v
    simpa [Finset.mem_biUnion, Sym2.mem_toFinset] using h.mem_iff v
  have hdisj : (E : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := fun _ he₁ _ he₂ hne ↦
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ Set.disjoint_left.mp (h.2.1 he₁ he₂ hne)
      (Sym2.mem_toFinset.mp hx₁) (Sym2.mem_toFinset.mp hx₂)
  have hcard : ∀ e ∈ E, e.toFinset.card = 2 := by
    intro e he
    have hnd : ¬ e.IsDiag := by
      induction e with
      | h a b =>
        rw [Sym2.mk_isDiag_iff]
        exact (G.mem_edgeSet.mp (h.1 _ he)).ne
    exact Sym2.card_toFinset_of_not_isDiag e hnd
  rw [hD, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    mul_comm]

/-- A disjoint-edge cover of `D` in `G` induces a perfect matching on `G.induce D`. -/
theorem IsDisjointEdgeCover.hasInducedPerfectMatching {V : Type*} {G : SimpleGraph V}
    {E : Finset (Sym2 V)} {D : Finset V} (h : IsDisjointEdgeCover G E D) :
    HasInducedPerfectMatching G (D : Set V) := by
  refine ⟨{
    verts := Set.univ
    Adj := fun a b ↦ s((a : V), (b : V)) ∈ E
    adj_sub := fun hab ↦ G.mem_edgeSet.mp (h.1 _ hab)
    edge_vert := fun _ ↦ Set.mem_univ _
    symm := ⟨fun _ _ hab ↦ by rwa [Sym2.eq_swap]⟩
  }, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun a ↦ ?_⟩
  obtain ⟨e, heE, hae⟩ := (h.mem_iff a.1).mp a.2
  have hex : ∃ w : V, e = s(a.1, w) := by
    induction e with
    | h x y =>
      rcases Sym2.mem_iff.mp hae with rfl | rfl
      · exact ⟨y, rfl⟩
      · exact ⟨x, Sym2.eq_swap⟩
  obtain ⟨w, rfl⟩ := hex
  have hwD : w ∈ D := (h.mem_iff w).mpr ⟨s(a.1, w), heE, Sym2.mem_mk_right a.1 w⟩
  have hadj : G.Adj a.1 w := G.mem_edgeSet.mp (h.1 _ heE)
  refine ⟨⟨w, hwD⟩, heE, fun b hbE ↦ Subtype.ext ?_⟩
  have heq_edge : s(a.1, b.1) = s(a.1, w) := by
    by_contra hne
    have hdisj := Set.disjoint_left.mp (h.2.1 hbE heE hne)
    exact hdisj (Sym2.mem_mk_left a.1 b.1) (Sym2.mem_mk_left a.1 w)
  rcases Sym2.eq_iff.mp heq_edge with ⟨-, hbw⟩ | ⟨haw, -⟩
  · exact hbw
  · exact absurd haw hadj.ne

/-- Every finite vertex set `D` with an induced perfect matching in `G` admits a disjoint-edge
cover in `G`. -/
theorem HasInducedPerfectMatching.exists_isDisjointEdgeCover {V : Type*} {G : SimpleGraph V}
    {D : Finset V} (h : HasInducedPerfectMatching G (D : Set V)) :
    ∃ E : Finset (Sym2 V), IsDisjointEdgeCover G E D := by
  classical
  obtain ⟨M, hM⟩ := h
  let E₀ : Finset (Sym2 (D : Set V)) := (Set.toFinite M.edgeSet).toFinset
  let E : Finset (Sym2 V) := E₀.image (Sym2.map Subtype.val)
  have hmemE : ∀ e : Sym2 V, e ∈ E ↔ ∃ a b : (D : Set V), M.Adj a b ∧ s(a.1, b.1) = e := by
    intro e
    simp only [E, E₀, Finset.mem_image, Set.Finite.mem_toFinset]
    refine ⟨fun ⟨e₀, he₀, hmap⟩ ↦ ?_, fun ⟨a, b, hab, heq⟩ ↦ ⟨s(a, b), hab, heq⟩⟩
    induction e₀ with
    | h a b => exact ⟨a, b, he₀, hmap⟩
  refine ⟨E, fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_, ?_⟩
  · obtain ⟨a, b, hab, rfl⟩ := (hmemE e).mp he
    exact G.mem_edgeSet.mpr (M.adj_sub hab)
  · obtain ⟨a₁, b₁, hab₁, rfl⟩ := (hmemE e₁).mp he₁
    obtain ⟨a₂, b₂, hab₂, rfl⟩ := (hmemE e₂).mp he₂
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    apply hne
    have hmatch₁ : ∃ c₁ : (D : Set V), c₁.1 = v ∧ ∃ d₁ : (D : Set V),
        M.Adj c₁ d₁ ∧ s(a₁.1, b₁.1) = s(c₁.1, d₁.1) := by
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
      · exact ⟨a₁, rfl, b₁, hab₁, rfl⟩
      · exact ⟨b₁, rfl, a₁, hab₁.symm, Sym2.eq_swap⟩
    have hmatch₂ : ∃ c₂ : (D : Set V), c₂.1 = v ∧ ∃ d₂ : (D : Set V),
        M.Adj c₂ d₂ ∧ s(a₂.1, b₂.1) = s(c₂.1, d₂.1) := by
      rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
      · exact ⟨a₂, rfl, b₂, hab₂, rfl⟩
      · exact ⟨b₂, rfl, a₂, hab₂.symm, Sym2.eq_swap⟩
    obtain ⟨c₁, hc₁, d₁, hd₁, heq₁⟩ := hmatch₁
    obtain ⟨c₂, hc₂, d₂, hd₂, heq₂⟩ := hmatch₂
    have hc : c₁ = c₂ := Subtype.ext (hc₁.trans hc₂.symm)
    have hd : d₁ = d₂ := hM.1.eq_of_adj_left hd₁ (hc ▸ hd₂)
    rw [heq₁, heq₂, hc, hd]
  · ext v
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
    refine ⟨fun hv ↦ ?_, fun ⟨e, he, hve⟩ ↦ ?_⟩
    · obtain ⟨b, hab, -⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM) ⟨v, hv⟩
      exact ⟨s(v, b.1), (hmemE _).mpr ⟨⟨v, hv⟩, b, hab, rfl⟩, Sym2.mem_mk_left v b.1⟩
    · obtain ⟨a, b, -, rfl⟩ := (hmemE e).mp he
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact a.2
      · exact b.2

/-- A finite vertex set `D : Finset V` has an induced perfect matching in `G` if and only if `D`
admits a disjoint-edge cover in `G`. -/
theorem hasInducedPerfectMatching_coe_iff_exists_isDisjointEdgeCover {V : Type*}
    {G : SimpleGraph V} {D : Finset V} :
    HasInducedPerfectMatching G (D : Set V) ↔ ∃ E : Finset (Sym2 V), IsDisjointEdgeCover G E D :=
  ⟨HasInducedPerfectMatching.exists_isDisjointEdgeCover, fun ⟨_, hE⟩ ↦ hE.hasInducedPerfectMatching⟩

/-- Every finite vertex set admitting an induced perfect matching has even cardinality. -/
theorem HasInducedPerfectMatching.even_card {V : Type*} {G : SimpleGraph V} {D : Finset V}
    (h : HasInducedPerfectMatching G (D : Set V)) : Even D.card := by
  obtain ⟨E, hE⟩ := h.exists_isDisjointEdgeCover
  exact ⟨E.card, by rw [hE.card_eq_two_mul, two_mul]⟩

/-- Any pair of adjacent vertices in `G` admits an induced perfect matching. -/
theorem hasInducedPerfectMatching_pair {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : HasInducedPerfectMatching G ({u, v} : Set V) := by
  classical
  have hcoe : (({u, v} : Finset V) : Set V) = {u, v} := by simp
  rw [← hcoe]
  exact (isDisjointEdgeCover_singleton huv).hasInducedPerfectMatching

/-- A finset `D` of cardinality `2` with an induced perfect matching in `G` consists of two
adjacent vertices of `G`. -/
theorem exists_adj_eq_pair_of_hasInducedPerfectMatching_of_card_eq_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {D : Finset V} (h : HasInducedPerfectMatching G (D : Set V))
    (hcard : D.card = 2) : ∃ u v : V, G.Adj u v ∧ D = {u, v} := by
  obtain ⟨E, hE⟩ := h.exists_isDisjointEdgeCover
  have hEcard : E.card = 1 := by
    have hmul := hE.card_eq_two_mul
    omega
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hEcard
  have he : e ∈ G.edgeSet := hE.1 e (Finset.mem_singleton_self e)
  induction e with
  | h u v =>
    refine ⟨u, v, G.mem_edgeSet.mp he, ?_⟩
    ext x
    simpa [Sym2.mem_iff] using hE.mem_iff x

/-! ### 2. Dominating, Paired, and `k`-Distance Paired Dominating Sets -/

/-- A vertex subset `D : Set V` is a **dominating set** of `G` if every vertex outside `D` is
adjacent to at least one vertex in `D`. -/
def IsDominatingSet {V : Type*} (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ v : V, v ∉ D → ∃ w ∈ D, G.Adj v w

/-- A vertex subset `D : Set V` is a **`k`-distance dominating set** of `G` if every vertex of `G`
lies within extended graph distance `k` of at least one vertex in `D`. -/
def IsDistDominatingSet {V : Type*} (G : SimpleGraph V) (k : ℕ) (D : Set V) : Prop :=
  ∀ v : V, ∃ u ∈ D, G.edist v u ≤ k

/-- The **domination number** $\gamma(G)$ of a finite simple graph `G`: the minimum cardinality of
a dominating set of `G`. -/
noncomputable def dominationNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {c : ℕ | c ≤ Fintype.card V ∧
    ∃ D : Finset V, IsDominatingSet G (D : Set V) ∧ D.card = c}

/-- The **`k`-distance domination number** $\gamma^k(G)$ of a finite simple graph `G`: the minimum
cardinality of a `k`-distance dominating set of `G`. -/
noncomputable def distDomNum {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {c : ℕ | c ≤ Fintype.card V ∧
    ∃ D : Finset V, IsDistDominatingSet G k (D : Set V) ∧ D.card = c}

private lemma isDominatingSet_empty_iff {V : Type*} (G : SimpleGraph V) :
    IsDominatingSet G (∅ : Set V) ↔ IsEmpty V :=
  ⟨fun h ↦ ⟨fun v ↦ by simpa using h v⟩, fun h v _ ↦ h.elim v⟩

private lemma isDistDominatingSet_empty_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsDistDominatingSet G k (∅ : Set V) ↔ IsEmpty V :=
  ⟨fun h ↦ ⟨fun v ↦ by simpa using h v⟩, fun h v ↦ h.elim v⟩

private lemma isDominatingSet_of_le {V : Type*} {G H : SimpleGraph V} {D : Set V}
    (h : IsDominatingSet G D) (hle : G ≤ H) : IsDominatingSet H D := fun v hv ↦ by
  obtain ⟨w, hw, hadj⟩ := h v hv
  exact ⟨w, hw, hle hadj⟩

private lemma edist_le_of_le {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) (v u : V) :
    H.edist v u ≤ G.edist v u :=
  le_iInf fun p ↦ by
    induction p with
    | nil => simp
    | @cons x y z hxy r ih =>
      calc H.edist x z
          ≤ H.edist x y + H.edist y z := SimpleGraph.edist_triangle
        _ ≤ 1 + (r.length : ℕ∞) :=
            add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr (hle hxy)).le ih
        _ = ((SimpleGraph.Walk.cons hxy r).length : ℕ∞) := by
            rw [add_comm]; simp

private lemma isDistDominatingSet_of_le {V : Type*} {G H : SimpleGraph V} {k : ℕ} {D : Set V}
    (h : IsDistDominatingSet G k D) (hle : G ≤ H) : IsDistDominatingSet H k D := fun v ↦ by
  obtain ⟨u, hu, hdist⟩ := h v
  exact ⟨u, hu, (edist_le_of_le hle v u).trans hdist⟩

private lemma edist_iso_le {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ≃g G₂) (x y : V₁) : G₂.edist (f x) (f y) ≤ G₁.edist x y := by
  refine le_iInf fun p ↦ ?_
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    calc G₂.edist (f a) (f c)
        ≤ G₂.edist (f a) (f b) + G₂.edist (f b) (f c) := SimpleGraph.edist_triangle
      _ ≤ 1 + (q.length : ℕ∞) :=
          add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr (f.map_adj_iff.mpr hab)).le ih
      _ = ((SimpleGraph.Walk.cons hab q).length : ℕ∞) := by
          rw [add_comm]; simp

private lemma edist_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.edist (e u) (e v) = G.edist u v := by
  refine le_antisymm (edist_iso_le e u v) ?_
  have hge := edist_iso_le e.symm (e u) (e v)
  rw [e.symm_apply_apply, e.symm_apply_apply] at hge
  exact hge

private lemma isDominatingSet_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set V) :
    IsDominatingSet H (e '' D) ↔ IsDominatingSet G D := by
  constructor
  · intro h v hv
    have hev : e v ∉ e '' D := by
      rintro ⟨x, hx, hxe⟩
      exact hv (e.toEquiv.injective hxe ▸ hx)
    obtain ⟨_, ⟨u, hu, rfl⟩, hadj⟩ := h (e v) hev
    exact ⟨u, hu, e.map_adj_iff.mp hadj⟩
  · intro h y hy
    have hsy : e.symm y ∉ D := fun hmem ↦ hy ⟨e.symm y, hmem, e.apply_symm_apply y⟩
    obtain ⟨u, hu, hadj⟩ := h (e.symm y) hsy
    refine ⟨e u, ⟨u, hu, rfl⟩, ?_⟩
    rw [← e.apply_symm_apply y]
    exact e.map_adj_iff.mpr hadj

private lemma isDistDominatingSet_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (D : Set V) :
    IsDistDominatingSet H k (e '' D) ↔ IsDistDominatingSet G k D := by
  constructor
  · intro h v
    obtain ⟨_, ⟨u, hu, rfl⟩, hdist⟩ := h (e v)
    rw [edist_iso e] at hdist
    exact ⟨u, hu, hdist⟩
  · intro h y
    obtain ⟨u, hu, hdist⟩ := h (e.symm y)
    refine ⟨e u, ⟨u, hu, rfl⟩, ?_⟩
    rw [← e.apply_symm_apply y, edist_iso e]
    exact hdist

private lemma isDistDominatingSet_one_iff {V : Type*} (G : SimpleGraph V) (D : Set V) :
    IsDistDominatingSet G 1 D ↔ IsDominatingSet G D := by
  constructor
  · intro h v hv
    obtain ⟨u, hu, hdist⟩ := h v
    have hne : v ≠ u := fun heq ↦ hv (heq ▸ hu)
    have hfin : G.edist v u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top 1) hdist
    lift G.edist v u to ℕ using hfin with d hd
    have hd1 : d ≤ 1 := Nat.cast_le.mp hdist
    have hd0 : d ≠ 0 := fun h0 ↦ hne (SimpleGraph.edist_eq_zero_iff.mp (by
      rw [← hd, h0]; exact Nat.cast_zero))
    have hdeq : d = 1 := by omega
    have heq1 : G.edist v u = 1 := by rw [← hd, hdeq]; exact Nat.cast_one
    exact ⟨u, hu, SimpleGraph.edist_eq_one_iff_adj.mp heq1⟩
  · intro h v
    by_cases hv : v ∈ D
    · exact ⟨v, hv, by simp⟩
    · obtain ⟨u, hu, hadj⟩ := h v hv
      exact ⟨u, hu, by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj, Nat.cast_one]⟩

private lemma isDistDominatingSet_mono_dist {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    {D : Set V} (h : IsDistDominatingSet G k₁ D) (hk : k₁ ≤ k₂) :
    IsDistDominatingSet G k₂ D := fun v ↦ by
  obtain ⟨u, hu, hdist⟩ := h v
  exact ⟨u, hu, hdist.trans (Nat.cast_le.mpr hk)⟩

private lemma distDomNum_le_of_isDistDominatingSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {D : Finset V} (h : IsDistDominatingSet G k (D : Set V)) :
    distDomNum G k ≤ D.card :=
  Nat.sInf_le ⟨D.card_le_univ, D, h, rfl⟩

private lemma distDomNum_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    distDomNum G 1 = dominationNumber G := by
  simp only [distDomNum, dominationNumber, isDistDominatingSet_one_iff]

/-- A vertex subset `D : Set V` is a **paired dominating set** of `G` if `D` is a dominating set of
`G` and the induced subgraph `G.induce D` admits a perfect matching. -/
def IsPairedDominatingSet {V : Type*} (G : SimpleGraph V) (D : Set V) : Prop :=
  IsDominatingSet G D ∧ HasInducedPerfectMatching G D

/-- Definitional expansion of `IsPairedDominatingSet`. -/
theorem isPairedDominatingSet_def {V : Type*} (G : SimpleGraph V) (D : Set V) :
    IsPairedDominatingSet G D = (IsDominatingSet G D ∧ HasInducedPerfectMatching G D) := rfl

/-- Logical characterization of `IsPairedDominatingSet`. -/
@[grind =]
theorem isPairedDominatingSet_iff {V : Type*} {G : SimpleGraph V} {D : Set V} :
    IsPairedDominatingSet G D ↔ IsDominatingSet G D ∧ HasInducedPerfectMatching G D := Iff.rfl

/-- Extract domination from `IsPairedDominatingSet`. -/
theorem IsPairedDominatingSet.isDominatingSet {V : Type*} {G : SimpleGraph V} {D : Set V}
    (h : IsPairedDominatingSet G D) : IsDominatingSet G D := h.1

/-- Extract the induced perfect matching from `IsPairedDominatingSet`. -/
theorem IsPairedDominatingSet.hasInducedPerfectMatching {V : Type*} {G : SimpleGraph V} {D : Set V}
    (h : IsPairedDominatingSet G D) : HasInducedPerfectMatching G D := h.2

/-- A simple graph `G` has no isolated vertices if every vertex has at least one neighbor. -/
def HasNoIsolatedVertices {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ w : V, G.Adj v w

/-- A vertex subset `D : Set V` is a **total dominating set** of `G` if every vertex of `G` is
adjacent to at least one vertex in `D`. -/
def IsTotalDominatingSet {V : Type*} (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ v : V, ∃ w ∈ D, G.Adj v w

/-- The **total domination number** $\gamma_t(G)$ of a finite simple graph `G`: the minimum
cardinality of a total dominating set of `G`. -/
noncomputable def totalDominationNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {c : ℕ | c ≤ Fintype.card V ∧
    ∃ D : Finset V, IsTotalDominatingSet G (D : Set V) ∧ D.card = c}

/-- Every paired dominating set of `G` is a total dominating set of `G`. -/
theorem IsPairedDominatingSet.isTotalDominatingSet {V : Type*} {G : SimpleGraph V} {D : Set V}
    (h : IsPairedDominatingSet G D) : IsTotalDominatingSet G D := by
  intro v
  by_cases hv : v ∈ D
  · obtain ⟨M, hM⟩ := h.2
    obtain ⟨w, hvw, -⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM) ⟨v, hv⟩
    exact ⟨w.1, w.2, M.adj_sub hvw⟩
  · exact h.1 v hv

/-- Existence of any paired dominating set implies `HasNoIsolatedVertices G`. -/
theorem IsPairedDominatingSet.hasNoIsolatedVertices {V : Type*} {G : SimpleGraph V} {D : Set V}
    (h : IsPairedDominatingSet G D) : HasNoIsolatedVertices G := fun v ↦ by
  obtain ⟨w, -, hadj⟩ := h.isTotalDominatingSet v
  exact ⟨w, hadj⟩

/-- The empty set is paired dominating in `G` if and only if `V` is empty. -/
@[simp]
theorem isPairedDominatingSet_empty_iff {V : Type*} (G : SimpleGraph V) :
    IsPairedDominatingSet G (∅ : Set V) ↔ IsEmpty V := by
  simp [IsPairedDominatingSet, isDominatingSet_empty_iff]

/-- Adding edges to `G` preserves `IsPairedDominatingSet`. -/
theorem IsPairedDominatingSet.of_le {V : Type*} {G H : SimpleGraph V} {D : Set V}
    (h : IsPairedDominatingSet G D) (hle : G ≤ H) : IsPairedDominatingSet H D :=
  ⟨isDominatingSet_of_le h.1 hle, h.2.of_le hle⟩

/-- A vertex subset `D : Set V` is a **`k`-distance paired dominating set** of `G` if `D` is a
`k`-distance dominating set of `G` and the induced subgraph `G.induce D` admits a perfect matching.
-/
def IsDistPairedDominatingSet {V : Type*} (G : SimpleGraph V) (k : ℕ) (D : Set V) : Prop :=
  IsDistDominatingSet G k D ∧ HasInducedPerfectMatching G D

/-- Definitional expansion of `IsDistPairedDominatingSet`. -/
theorem isDistPairedDominatingSet_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    IsDistPairedDominatingSet G k D =
      (IsDistDominatingSet G k D ∧ HasInducedPerfectMatching G D) := rfl

/-- Logical characterization of `IsDistPairedDominatingSet`. -/
@[grind =]
theorem isDistPairedDominatingSet_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {D : Set V} :
    IsDistPairedDominatingSet G k D ↔
      IsDistDominatingSet G k D ∧ HasInducedPerfectMatching G D := Iff.rfl

/-- Extract `k`-distance domination from `IsDistPairedDominatingSet`. -/
theorem IsDistPairedDominatingSet.isDistDominatingSet {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {D : Set V} (h : IsDistPairedDominatingSet G k D) : IsDistDominatingSet G k D := h.1

/-- Extract the induced perfect matching from `IsDistPairedDominatingSet`. -/
theorem IsDistPairedDominatingSet.hasInducedPerfectMatching {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {D : Set V} (h : IsDistPairedDominatingSet G k D) : HasInducedPerfectMatching G D :=
  h.2

/-- The empty set is `k`-distance paired dominating in `G` if and only if `V` is empty. -/
@[simp]
theorem isDistPairedDominatingSet_empty_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsDistPairedDominatingSet G k (∅ : Set V) ↔ IsEmpty V := by
  simp [IsDistPairedDominatingSet, isDistDominatingSet_empty_iff]

/-- `1`-distance paired domination coincides with paired domination. -/
@[simp]
theorem isDistPairedDominatingSet_one_iff {V : Type*} (G : SimpleGraph V) (D : Set V) :
    IsDistPairedDominatingSet G 1 D ↔ IsPairedDominatingSet G D := by
  simp [IsDistPairedDominatingSet, IsPairedDominatingSet, isDistDominatingSet_one_iff]

/-- Equivalence of `IsDistPairedDominatingSet` with the `V \ D` formulation: every vertex outside
`D` lies within extended graph distance `k` of some vertex in `D`, and `D` admits an induced
perfect matching. -/
theorem isDistPairedDominatingSet_iff_compl {V : Type*} (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    IsDistPairedDominatingSet G k D ↔
      (∀ v, v ∉ D → ∃ u ∈ D, G.edist v u ≤ k) ∧ HasInducedPerfectMatching G D := by
  refine and_congr ⟨fun h v _ ↦ h v, fun h v ↦ ?_⟩ Iff.rfl
  by_cases hv : v ∈ D
  · exact ⟨v, hv, by simp⟩
  · exact h v hv

/-- Upward monotonicity of `IsDistPairedDominatingSet` in the distance threshold `k`. -/
theorem IsDistPairedDominatingSet.mono_dist {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    {D : Set V} (h : IsDistPairedDominatingSet G k₁ D) (hk : k₁ ≤ k₂) :
    IsDistPairedDominatingSet G k₂ D :=
  ⟨isDistDominatingSet_mono_dist h.1 hk, h.2⟩

/-- Every paired dominating set is a `k`-distance paired dominating set for all `k ≥ 1`. -/
theorem IsPairedDominatingSet.isDistPairedDominatingSet {V : Type*} {G : SimpleGraph V}
    {D : Set V} (h : IsPairedDominatingSet G D) {k : ℕ} (hk : 1 ≤ k) :
    IsDistPairedDominatingSet G k D :=
  ((isDistPairedDominatingSet_one_iff G D).mpr h).mono_dist hk

/-- Adding edges to `G` preserves `IsDistPairedDominatingSet`. -/
theorem IsDistPairedDominatingSet.of_le {V : Type*} {G H : SimpleGraph V} {k : ℕ} {D : Set V}
    (h : IsDistPairedDominatingSet G k D) (hle : G ≤ H) : IsDistPairedDominatingSet H k D :=
  ⟨isDistDominatingSet_of_le h.1 hle, h.2.of_le hle⟩

/-- Graph isomorphisms preserve and reflect paired dominating sets. -/
theorem isPairedDominatingSet_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set V) :
    IsPairedDominatingSet H (e '' D) ↔ IsPairedDominatingSet G D :=
  and_congr (isDominatingSet_image_iff e D) (hasInducedPerfectMatching_image_iff e D)

/-- Graph isomorphisms preserve and reflect `k`-distance paired dominating sets. -/
theorem isDistPairedDominatingSet_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (D : Set V) :
    IsDistPairedDominatingSet H k (e '' D) ↔ IsDistPairedDominatingSet G k D :=
  and_congr (isDistDominatingSet_image_iff e k D) (hasInducedPerfectMatching_image_iff e D)

/-- Construct `IsDistPairedDominatingSet` from a disjoint-edge cover `E` of `D` whose endpoints
`k`-dominate every vertex of `G`. -/
theorem isDistPairedDominatingSet_of_isDisjointEdgeCover {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {E : Finset (Sym2 V)} {D : Finset V} (hcov : IsDisjointEdgeCover G E D)
    (hdom : ∀ v : V, ∃ e ∈ E, ∃ u ∈ e, G.edist v u ≤ k) :
    IsDistPairedDominatingSet G k (D : Set V) := by
  refine ⟨fun v ↦ ?_, hcov.hasInducedPerfectMatching⟩
  obtain ⟨e, heE, u, hue, hle⟩ := hdom v
  exact ⟨u, Finset.mem_coe.mpr ((hcov.mem_iff u).mpr ⟨e, heE, hue⟩), hle⟩

/-- Extract a disjoint-edge cover and edgewise distance-domination witness from a finite
`k`-distance paired dominating set. -/
theorem IsDistPairedDominatingSet.exists_isDisjointEdgeCover {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {D : Finset V} (h : IsDistPairedDominatingSet G k (D : Set V)) :
    ∃ E : Finset (Sym2 V),
      IsDisjointEdgeCover G E D ∧ (∀ v : V, ∃ e ∈ E, ∃ u ∈ e, G.edist v u ≤ k) := by
  obtain ⟨E, hcov⟩ := h.2.exists_isDisjointEdgeCover
  refine ⟨E, hcov, fun v ↦ ?_⟩
  obtain ⟨u, huD, hle⟩ := h.1 v
  obtain ⟨e, heE, hue⟩ := (hcov.mem_iff u).mp (Finset.mem_coe.mp huD)
  exact ⟨e, heE, u, hue, hle⟩

/-- Every finite paired dominating set has even cardinality. -/
theorem IsPairedDominatingSet.even_card {V : Type*} {G : SimpleGraph V} {D : Finset V}
    (h : IsPairedDominatingSet G (D : Set V)) : Even D.card :=
  h.2.even_card

/-- Every finite `k`-distance paired dominating set has even cardinality. -/
theorem IsDistPairedDominatingSet.even_card {V : Type*} {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    (h : IsDistPairedDominatingSet G k (D : Set V)) : Even D.card :=
  h.2.even_card

/-! ### 3. Paired Domination Number and `k`-Distance Paired Domination Number -/

/-- The **paired domination number** $\gamma_p(G)$ of a finite simple graph `G`: the minimum
cardinality of a paired dominating set of `G`. When `G` has no isolated vertices
(`HasNoIsolatedVertices G`), a paired dominating set exists and attains this minimum (note: if no
paired dominating set exists, the `ℕ` infimum over `∅` defaults to `0`). -/
noncomputable def pairedDomNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {c : ℕ | c ≤ Fintype.card V ∧
    ∃ D : Finset V, IsPairedDominatingSet G (D : Set V) ∧ D.card = c}

/-- The **`k`-distance paired domination number** $\gamma_p^k(G)$ of a finite simple graph `G`: the
minimum cardinality of a `k`-distance paired dominating set of `G`. When `G` has no isolated
vertices and `1 ≤ k`, a `k`-distance paired dominating set exists and attains this minimum (note:
if no `k`-distance paired dominating set exists, the `ℕ` infimum over `∅` defaults to `0`). -/
noncomputable def distPairedDomNum {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {c : ℕ | c ≤ Fintype.card V ∧
    ∃ D : Finset V, IsDistPairedDominatingSet G k (D : Set V) ∧ D.card = c}

/-- Definitional simplification of `pairedDomNum` removing the redundant `≤ Fintype.card V` bound.
-/
theorem pairedDomNum_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    pairedDomNum G =
      sInf {c : ℕ | ∃ D : Finset V, IsPairedDominatingSet G (D : Set V) ∧ D.card = c} := by
  rw [pairedDomNum]
  congr 1
  ext c
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨D, hD, hc⟩ ↦ ⟨hc ▸ D.card_le_univ, D, hD, hc⟩⟩

/-- Definitional simplification of `distPairedDomNum` removing the redundant `≤ Fintype.card V`
bound. -/
theorem distPairedDomNum_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    distPairedDomNum G k =
      sInf {c : ℕ | ∃ D : Finset V, IsDistPairedDominatingSet G k (D : Set V) ∧ D.card = c} := by
  rw [distPairedDomNum]
  congr 1
  ext c
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨D, hD, hc⟩ ↦ ⟨hc ▸ D.card_le_univ, D, hD, hc⟩⟩

/-- For `k = 1`, `distPairedDomNum G 1` equals `pairedDomNum G`. -/
@[simp]
theorem distPairedDomNum_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    distPairedDomNum G 1 = pairedDomNum G := by
  simp [distPairedDomNum_def, pairedDomNum_def]

/-- Every finite paired dominating set bounds `pairedDomNum G` from above. -/
theorem pairedDomNum_le_of_isPairedDominatingSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D : Finset V} (h : IsPairedDominatingSet G (D : Set V)) : pairedDomNum G ≤ D.card := by
  rw [pairedDomNum_def]
  exact Nat.sInf_le ⟨D, h, rfl⟩

/-- Every finite `k`-distance paired dominating set bounds `distPairedDomNum G k` from above. -/
theorem distPairedDomNum_le_of_isDistPairedDominatingSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    (h : IsDistPairedDominatingSet G k (D : Set V)) : distPairedDomNum G k ≤ D.card := by
  rw [distPairedDomNum_def]
  exact Nat.sInf_le ⟨D, h, rfl⟩

/-- **Haynes–Slater Existence Theorem**: every finite simple graph without isolated vertices admits
a paired dominating set (obtained as the endpoint set of a maximum-cardinality matching). -/
theorem exists_isPairedDominatingSet_of_hasNoIsolatedVertices {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : HasNoIsolatedVertices G) :
    ∃ D : Finset V, IsPairedDominatingSet G (D : Set V) := by
  classical
  cases nonempty_fintype V
  let MSet : Finset (Finset (Sym2 V)) :=
    G.edgeFinset.powerset.filter fun E ↦
      (E : Set (Sym2 V)).Pairwise (fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V))
  have hne : MSet.Nonempty := ⟨∅, by simp [MSet]⟩
  obtain ⟨E, hE, hmax⟩ := Finset.exists_max_image MSet Finset.card hne
  obtain ⟨hE_sub, hE_pw⟩ := Finset.mem_filter.mp hE
  have hE_edges : ∀ e ∈ E, e ∈ G.edgeSet := fun e he ↦
    G.mem_edgeFinset.mp (Finset.mem_powerset.mp hE_sub he)
  let D : Finset V := E.biUnion Sym2.toFinset
  have hcov : IsDisjointEdgeCover G E D := by
    refine ⟨hE_edges, hE_pw, ?_⟩
    ext x
    simp [D, Sym2.mem_toFinset]
  refine ⟨D, fun v hv ↦ ?_, hcov.hasInducedPerfectMatching⟩
  have hv' : ∀ e ∈ E, v ∉ e := fun e he hve ↦
    hv (Finset.mem_coe.mpr ((hcov.mem_iff v).mpr ⟨e, he, hve⟩))
  obtain ⟨w, hadj⟩ := hG v
  refine ⟨w, ?_, hadj⟩
  by_contra hw
  have hw' : ∀ e ∈ E, w ∉ e := fun e he hwe ↦
    hw (Finset.mem_coe.mpr ((hcov.mem_iff w).mpr ⟨e, he, hwe⟩))
  have hnotMem : s(v, w) ∉ E := fun hmem ↦ hv' s(v, w) hmem (Sym2.mem_mk_left v w)
  have hdisj : ∀ e ∈ E, Disjoint (s(v, w) : Set V) (e : Set V) := by
    intro e he
    rw [Set.disjoint_left]
    intro x hxe₁ hxe₂
    rcases Sym2.mem_iff.mp hxe₁ with rfl | rfl
    · exact hv' e he hxe₂
    · exact hw' e he hxe₂
  have hins : insert s(v, w) E ∈ MSet := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | heE
      · exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)
      · exact Finset.mem_powerset.mp hE_sub heE
    · rw [Finset.coe_insert]
      exact hE_pw.insert fun e he _ ↦ ⟨hdisj e he, (hdisj e he).symm⟩
  have hle := hmax (insert s(v, w) E) hins
  rw [Finset.card_insert_of_notMem hnotMem] at hle
  omega

/-- Every finite simple graph without isolated vertices admits a `k`-distance paired dominating set
for all `k ≥ 1`. -/
theorem exists_isDistPairedDominatingSet_of_hasNoIsolatedVertices {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : HasNoIsolatedVertices G) {k : ℕ} (hk : 1 ≤ k) :
    ∃ D : Finset V, IsDistPairedDominatingSet G k (D : Set V) := by
  obtain ⟨D, hD⟩ := exists_isPairedDominatingSet_of_hasNoIsolatedVertices hG
  exact ⟨D, hD.isDistPairedDominatingSet hk⟩

/-- Every finite simple graph without isolated vertices admits a paired dominating finset realizing
`pairedDomNum G`. -/
theorem exists_isPairedDominatingSet_card_eq_pairedDomNum {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : HasNoIsolatedVertices G) :
    ∃ D : Finset V, IsPairedDominatingSet G (D : Set V) ∧ D.card = pairedDomNum G := by
  rw [pairedDomNum_def]
  obtain ⟨D₀, hD₀⟩ := exists_isPairedDominatingSet_of_hasNoIsolatedVertices hG
  exact Nat.sInf_mem
    (s := {c : ℕ | ∃ D : Finset V, IsPairedDominatingSet G (D : Set V) ∧ D.card = c})
    ⟨D₀.card, D₀, hD₀, rfl⟩

/-- Every finite simple graph without isolated vertices admits a `k`-distance paired dominating
finset realizing `distPairedDomNum G k` for all `k ≥ 1`. -/
theorem exists_isDistPairedDominatingSet_card_eq_distPairedDomNum {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : HasNoIsolatedVertices G) {k : ℕ} (hk : 1 ≤ k) :
    ∃ D : Finset V, IsDistPairedDominatingSet G k (D : Set V) ∧
      D.card = distPairedDomNum G k := by
  rw [distPairedDomNum_def]
  obtain ⟨D₀, hD₀⟩ := exists_isDistPairedDominatingSet_of_hasNoIsolatedVertices hG hk
  exact Nat.sInf_mem
    (s := {c : ℕ | ∃ D : Finset V, IsDistPairedDominatingSet G k (D : Set V) ∧ D.card = c})
    ⟨D₀.card, D₀, hD₀, rfl⟩

/-- Lower-bound criterion for `distPairedDomNum G k` on isolate-free finite graphs (`k ≥ 1`). -/
theorem le_distPairedDomNum_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasNoIsolatedVertices G) {k b : ℕ} (hk : 1 ≤ k) :
    b ≤ distPairedDomNum G k ↔
      ∀ D : Finset V, IsDistPairedDominatingSet G k (D : Set V) → b ≤ D.card := by
  refine ⟨fun hb D hD ↦ hb.trans (distPairedDomNum_le_of_isDistPairedDominatingSet hD), fun h ↦ ?_⟩
  obtain ⟨D, hD, hcard⟩ := exists_isDistPairedDominatingSet_card_eq_distPairedDomNum hG hk
  exact hcard ▸ h D hD

/-- Lower-bound criterion for `pairedDomNum G` on isolate-free finite graphs. -/
theorem le_pairedDomNum_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasNoIsolatedVertices G) {b : ℕ} :
    b ≤ pairedDomNum G ↔ ∀ D : Finset V, IsPairedDominatingSet G (D : Set V) → b ≤ D.card := by
  simpa using le_distPairedDomNum_iff hG (k := 1) (b := b) le_rfl

/-- The `k`-distance paired domination number `distPairedDomNum G k` is always even. -/
theorem even_distPairedDomNum {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Even (distPairedDomNum G k) := by
  rw [distPairedDomNum_def]
  let S : Set ℕ := {c : ℕ | ∃ D : Finset V, IsDistPairedDominatingSet G k (D : Set V) ∧ D.card = c}
  by_cases hne : S.Nonempty
  · obtain ⟨D, hD, hcard⟩ := Nat.sInf_mem hne
    change Even (sInf S)
    rw [← hcard]
    exact hD.even_card
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    change Even (sInf S)
    rw [hne, Nat.sInf_empty]
    exact Even.zero

/-- The paired domination number `pairedDomNum G` is always even. -/
theorem even_pairedDomNum {V : Type*} [Fintype V] (G : SimpleGraph V) : Even (pairedDomNum G) := by
  rw [← distPairedDomNum_one]
  exact even_distPairedDomNum G 1

/-- On an empty vertex type, `distPairedDomNum G k = 0`. -/
@[simp]
theorem distPairedDomNum_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V)
    (k : ℕ) : distPairedDomNum G k = 0 :=
  Nat.eq_zero_of_le_zero <|
    (distPairedDomNum_le_of_isDistPairedDominatingSet (D := ∅)
      (by simpa using ‹IsEmpty V›)).trans_eq Finset.card_empty

/-- On an empty vertex type, `pairedDomNum G = 0`. -/
@[simp]
theorem pairedDomNum_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    pairedDomNum G = 0 := by
  rw [← distPairedDomNum_one]
  exact distPairedDomNum_of_isEmpty G 1

/-- Every nonempty isolate-free finite graph satisfies `2 ≤ distPairedDomNum G k` for `k ≥ 1`. -/
theorem two_le_distPairedDomNum_of_nonempty {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : HasNoIsolatedVertices G) {k : ℕ} (hk : 1 ≤ k) :
    2 ≤ distPairedDomNum G k := by
  obtain ⟨D, hD, hcard⟩ := exists_isDistPairedDominatingSet_card_eq_distPairedDomNum hG hk
  rw [← hcard]
  obtain ⟨m, hm⟩ := hD.even_card
  have hne : D.card ≠ 0 := by
    intro h0
    have hemp : D = ∅ := Finset.card_eq_zero.mp h0
    subst hemp
    rw [Finset.coe_empty] at hD
    exact not_isEmpty_of_nonempty V ((isDistPairedDominatingSet_empty_iff G k).mp hD)
  omega

/-- Every nonempty isolate-free finite graph satisfies `2 ≤ pairedDomNum G`. -/
theorem two_le_pairedDomNum_of_nonempty {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : HasNoIsolatedVertices G) : 2 ≤ pairedDomNum G := by
  rw [← distPairedDomNum_one]
  exact two_le_distPairedDomNum_of_nonempty hG le_rfl

/-- For every isolate-free finite graph and `k ≥ 1`, `distPairedDomNum G k ≤ Fintype.card V`. -/
theorem distPairedDomNum_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasNoIsolatedVertices G) {k : ℕ} (hk : 1 ≤ k) :
    distPairedDomNum G k ≤ Fintype.card V := by
  obtain ⟨D, -, hcard⟩ := exists_isDistPairedDominatingSet_card_eq_distPairedDomNum hG hk
  exact hcard ▸ D.card_le_univ

/-- For every isolate-free finite graph, `pairedDomNum G ≤ Fintype.card V`. -/
theorem pairedDomNum_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasNoIsolatedVertices G) : pairedDomNum G ≤ Fintype.card V := by
  rw [← distPairedDomNum_one]
  exact distPairedDomNum_le_card hG le_rfl

/-- For every isolate-free finite graph and `k ≥ 1`, $\gamma^k(G) \le \gamma_p^k(G)$. -/
theorem distDomNum_le_distPairedDomNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasNoIsolatedVertices G) {k : ℕ} (hk : 1 ≤ k) :
    distDomNum G k ≤ distPairedDomNum G k := by
  obtain ⟨D, hD, hcard⟩ := exists_isDistPairedDominatingSet_card_eq_distPairedDomNum hG hk
  exact (distDomNum_le_of_isDistDominatingSet hD.1).trans_eq hcard

/-- For every isolate-free finite graph, $\gamma(G) \le \gamma_p(G)$. -/
theorem dominationNumber_le_pairedDomNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasNoIsolatedVertices G) : dominationNumber G ≤ pairedDomNum G := by
  simpa [distDomNum_one] using distDomNum_le_distPairedDomNum hG (k := 1) le_rfl

/-- For every isolate-free finite graph, $\gamma_t(G) \le \gamma_p(G)$. -/
theorem totalDominationNumber_le_pairedDomNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasNoIsolatedVertices G) : totalDominationNumber G ≤ pairedDomNum G := by
  obtain ⟨D, hD, hcard⟩ := exists_isPairedDominatingSet_card_eq_pairedDomNum hG
  rw [← hcard, totalDominationNumber]
  exact Nat.sInf_le ⟨D.card_le_univ, D, hD.isTotalDominatingSet, rfl⟩

/-- On an isolate-free finite graph, `distPairedDomNum G` is antitone in `k` for `1 ≤ k₁ ≤ k₂`. -/
theorem distPairedDomNum_anti {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasNoIsolatedVertices G) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    distPairedDomNum G k₂ ≤ distPairedDomNum G k₁ := by
  obtain ⟨D, hD, hcard⟩ := exists_isDistPairedDominatingSet_card_eq_distPairedDomNum hG hk₁
  exact (distPairedDomNum_le_of_isDistPairedDominatingSet (hD.mono_dist hk)).trans_eq hcard

/-- On an isolate-free finite graph, $\gamma_p^k(G) \le \gamma_p(G)$ for all `k ≥ 1`. -/
theorem distPairedDomNum_le_pairedDomNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasNoIsolatedVertices G) {k : ℕ} (hk : 1 ≤ k) :
    distPairedDomNum G k ≤ pairedDomNum G := by
  simpa using distPairedDomNum_anti hG le_rfl hk

/-- Graph isomorphisms preserve `distPairedDomNum`. -/
theorem distPairedDomNum_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) : distPairedDomNum G k = distPairedDomNum H k := by
  rw [distPairedDomNum_def, distPairedDomNum_def]
  congr 1
  ext c
  refine ⟨fun ⟨D, hD, hc⟩ ↦ ⟨D.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (isDistPairedDominatingSet_image_iff e k (D : Set V)).mpr hD
  · simpa [Finset.coe_map] using (isDistPairedDominatingSet_image_iff e.symm k (T : Set W)).mpr hT

/-- Graph isomorphisms preserve `pairedDomNum`. -/
theorem pairedDomNum_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : pairedDomNum G = pairedDomNum H := by
  simpa using distPairedDomNum_eq_of_iso e 1

/-! ### 4. Sanity Benchmarks on Complete and Path Graphs -/

private lemma hasNoIsolatedVertices_top {V : Type*} [Nontrivial V] :
    HasNoIsolatedVertices (⊤ : SimpleGraph V) := fun v ↦ by
  obtain ⟨w, hne⟩ := exists_ne v
  exact ⟨w, hne.symm⟩

/-- On any nontrivial complete graph $K_n$ ($n \ge 2$), $\gamma_p^k(K_n) = 2$ for all `k ≥ 1`. -/
theorem distPairedDomNum_top {V : Type*} [Fintype V] [Nontrivial V] {k : ℕ} (hk : 1 ≤ k) :
    distPairedDomNum (⊤ : SimpleGraph V) k = 2 := by
  classical
  refine le_antisymm ?_
    (two_le_distPairedDomNum_of_nonempty hasNoIsolatedVertices_top hk)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hpair : IsPairedDominatingSet (⊤ : SimpleGraph V) (({u, v} : Finset V) : Set V) := by
    refine ⟨fun w hw ↦ ⟨u, by simp, fun heq ↦ hw (by simp [heq])⟩,
      (isDisjointEdgeCover_singleton (G := ⊤) huv).hasInducedPerfectMatching⟩
  exact (distPairedDomNum_le_of_isDistPairedDominatingSet
    (hpair.isDistPairedDominatingSet hk)).trans_eq (Finset.card_pair huv)

/-- On any nontrivial complete graph $K_n$ ($n \ge 2$), $\gamma_p(K_n) = 2$. -/
theorem pairedDomNum_top {V : Type*} [Fintype V] [Nontrivial V] :
    pairedDomNum (⊤ : SimpleGraph V) = 2 := by
  simpa using distPairedDomNum_top (V := V) (k := 1) le_rfl

/-- Concrete benchmark on $K_3$: `pairedDomNum (⊤ : SimpleGraph (Fin 3)) = 2`. -/
theorem pairedDomNum_top_fin_three : pairedDomNum (⊤ : SimpleGraph (Fin 3)) = 2 :=
  pairedDomNum_top

/-- Concrete benchmark on $K_3$: `distPairedDomNum (⊤ : SimpleGraph (Fin 3)) k = 2` for `k ≥ 1`. -/
theorem distPairedDomNum_top_fin_three {k : ℕ} (hk : 1 ≤ k) :
    distPairedDomNum (⊤ : SimpleGraph (Fin 3)) k = 2 :=
  distPairedDomNum_top hk

private lemma hasNoIsolatedVertices_pathGraph_five :
    HasNoIsolatedVertices (SimpleGraph.pathGraph 5) := by
  intro v
  fin_cases v
  · exact ⟨1, SimpleGraph.pathGraph_adj.mpr (by decide)⟩
  · exact ⟨0, SimpleGraph.pathGraph_adj.mpr (by decide)⟩
  · exact ⟨1, SimpleGraph.pathGraph_adj.mpr (by decide)⟩
  · exact ⟨2, SimpleGraph.pathGraph_adj.mpr (by decide)⟩
  · exact ⟨3, SimpleGraph.pathGraph_adj.mpr (by decide)⟩

/-- Concrete separation benchmark on $P_5$: $\gamma_p(P_5) = 4$. -/
theorem pairedDomNum_pathGraph_five : pairedDomNum (SimpleGraph.pathGraph 5) = 4 := by
  refine le_antisymm ?_ ?_
  · let E : Finset (Sym2 (Fin 5)) := {s(0, 1), s(3, 4)}
    let D : Finset (Fin 5) := {0, 1, 3, 4}
    have hcov : IsDisjointEdgeCover (SimpleGraph.pathGraph 5) E D := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_, ?_⟩
      · simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          exact (SimpleGraph.mem_edgeSet _).mpr (SimpleGraph.pathGraph_adj.mpr (by decide))
      · simp only [E, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he₁ he₂
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact hne rfl
        · fin_cases x <;> simp_all
        · fin_cases x <;> simp_all
        · exact hne rfl
      · ext x
        fin_cases x <;> simp [E, D]
    have hdom : IsDominatingSet (SimpleGraph.pathGraph 5) (D : Set (Fin 5)) := by
      intro u hu
      fin_cases u
      · exact absurd (by decide : (0 : Fin 5) ∈ D) hu
      · exact absurd (by decide : (1 : Fin 5) ∈ D) hu
      · exact ⟨1, by decide, SimpleGraph.pathGraph_adj.mpr (by decide)⟩
      · exact absurd (by decide : (3 : Fin 5) ∈ D) hu
      · exact absurd (by decide : (4 : Fin 5) ∈ D) hu
    exact (pairedDomNum_le_of_isPairedDominatingSet ⟨hdom, hcov.hasInducedPerfectMatching⟩).trans_eq
      (by decide)
  · obtain ⟨D, hD, hcard⟩ :=
      exists_isPairedDominatingSet_card_eq_pairedDomNum hasNoIsolatedVertices_pathGraph_five
    have hge2 : 2 ≤ D.card := hcard ▸ two_le_pairedDomNum_of_nonempty
      hasNoIsolatedVertices_pathGraph_five
    obtain ⟨m, hm⟩ := hD.even_card
    by_contra hlt
    have hcard2 : D.card = 2 := by omega
    obtain ⟨u, v, huv, rfl⟩ :=
      exists_adj_eq_pair_of_hasInducedPerfectMatching_of_card_eq_two hD.2 hcard2
    have hdom := hD.1
    simp only [IsDominatingSet, SimpleGraph.pathGraph_adj, Finset.mem_coe] at hdom
    rw [SimpleGraph.pathGraph_adj] at huv
    revert huv hdom
    fin_cases u <;> fin_cases v <;> decide

/-- Concrete separation benchmark on $P_5$: $\gamma_p^2(P_5) = 2 < 4 = \gamma_p(P_5)$. -/
theorem distPairedDomNum_two_pathGraph_five :
    distPairedDomNum (SimpleGraph.pathGraph 5) 2 = 2 := by
  refine le_antisymm ?_
    (two_le_distPairedDomNum_of_nonempty hasNoIsolatedVertices_pathGraph_five (by decide))
  have hcov : IsDisjointEdgeCover (SimpleGraph.pathGraph 5) {s(1, 2)} {1, 2} :=
    isDisjointEdgeCover_singleton (SimpleGraph.pathGraph_adj.mpr (by decide))
  have hdom : ∀ v : Fin 5, ∃ e ∈ ({s(1, 2)} : Finset (Sym2 (Fin 5))),
      ∃ u ∈ e, (SimpleGraph.pathGraph 5).edist v u ≤ 2 := by
    intro v
    refine ⟨s(1, 2), Finset.mem_singleton_self _, ?_⟩
    fin_cases v
    · exact ⟨1, Sym2.mem_mk_left 1 2, (SimpleGraph.edist_eq_one_iff_adj.mpr
        (SimpleGraph.pathGraph_adj.mpr (by decide) :
          (SimpleGraph.pathGraph 5).Adj 0 1)).le.trans (by norm_num)⟩
    · exact ⟨1, Sym2.mem_mk_left 1 2, by simp⟩
    · exact ⟨2, Sym2.mem_mk_right 1 2, by simp⟩
    · exact ⟨2, Sym2.mem_mk_right 1 2, (SimpleGraph.edist_eq_one_iff_adj.mpr
        (SimpleGraph.pathGraph_adj.mpr (by decide) :
          (SimpleGraph.pathGraph 5).Adj 3 2)).le.trans (by norm_num)⟩
    · refine ⟨2, Sym2.mem_mk_right 1 2, ?_⟩
      have h43 : (SimpleGraph.pathGraph 5).Adj 4 3 := SimpleGraph.pathGraph_adj.mpr (by decide)
      have h32 : (SimpleGraph.pathGraph 5).Adj 3 2 := SimpleGraph.pathGraph_adj.mpr (by decide)
      exact (SimpleGraph.Walk.cons h43 (SimpleGraph.Walk.cons h32 SimpleGraph.Walk.nil)).edist_le
  exact (distPairedDomNum_le_of_isDistPairedDominatingSet
    (isDistPairedDominatingSet_of_isDisjointEdgeCover hcov hdom)).trans_eq (by decide)

end Papers.arxiv_1907_01210

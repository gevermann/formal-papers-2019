module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasamin Nazari, "Sparse Hopsets in
   Congested Clique", arXiv:1911.07154, https://arxiv.org/abs/1911.07154. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_07154.HopsetProtocols
public import Papers.arxiv_1911_07154.MPCHopsetMath
public import Papers.arxiv_1911_07154.MPCSpecs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Massively Parallel Hopsets and Multi-Source Shortest Paths (`main.tex:299-318`)

This module formalizes the sublinear-memory MPC hopset construction and end-to-end `(1 + ε)`-MSSP
theorems of Section 6 of Yasamin Nazari, *Sparse Hopsets in Congested Clique*
(`arXiv:1911.07154`, `main.tex:122-124, 309-317`), building on the single-scale Cohen-style
algebra in `MPCHopsetMath.lean` and the `ValidMPC` tree-relaxation engine in `MPCSpecs.lean`.

At each doubling distance scale `κ = 0, 1, ..., alg1ScaleCount n Wmax`, given `(G_κ, w_κ)`:
1. **Phase 1 (LDD cover)**: `T` parallel copies of `mpcTreeRelaxProto G_κ (lddRelaxSpec ...)`
   compute a `(2β + 1)`-limited `W_κ`-neighborhood cover (`lem:MPC_covers`).
2. **Phase 2 (Small-cluster exact cliques)**: For each run `t : Fin T`, `⌊√n⌋` parallel copies of
   `mpcTreeRelaxProto (mpcSmallSubgraph G_κ out t) (bellmanFordRelaxSpec w_κ)` indexed by
   intra-cluster vertex rank (`mpcSmallRankSet`) compute exact `(2β + 1)`-hop distances inside
   every small cluster (`|C| < ⌊√n⌋`).
3. **Phase 3 (Big-cluster stars and big-center clique)**: `|bigCentersOf out| ≤ 3 * T * ⌊√n⌋`
   parallel copies of `mpcTreeRelaxProto G_κ (bellmanFordRelaxSpec w_κ)` for `4β + 1` steps compute
   both big-cluster stars and exact `(4β + 1)`-hop clique weights between all big cluster centers.

## Main definitions

* `mpcSmallSubgraph`, `mpcSmallRankSet`: intra-small-cluster subgraph and rank-indexed source sets.
* `mpcEvalPrefix`, `mpcHopsetPMF`: multi-scale MPC hopset recursion and product distribution.

## Main results

* `mpcSmallClique_exact`: exactness of Phase 2 rank-indexed parallel MPC Bellman–Ford.
* `mpcScale_protocol_exact`: exact 3-phase `ValidMPC (4 * B)` realization per scale.
* `mpc_hopset_construction`: Section 6 MPC hopset construction theorem (`main.tex:311-313`).
* `mpc_mssp_end_to_end`: Section 6 end-to-end MPC `(1 + ε)`-MSSP theorem (`main.tex:315-317`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_1911_07154

universe u

/-! ### Phase-2 Small-Cluster Subgraph & Rank-Indexed Parallel MPC Bellman–Ford -/

/-- Intra-small-cluster subgraph of `G` for LDD repetition `t`: retains only edges `(u, v)` whose
endpoints belong to the same small cluster (`|runCluster out t (out u t)| < ⌊√n⌋`). -/
@[expose]
def mpcSmallSubgraph {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (G : SimpleGraph V) (out : V → Fin T → V) (t : Fin T) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ out u t = out v t ∧
    (runCluster out t (out u t)).card < Nat.sqrt (Fintype.card V)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, h.2.1 ▸ h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- `mpcSmallSubgraph G out t` is a subgraph of `G`. -/
theorem mpcSmallSubgraph_le {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (G : SimpleGraph V) (out : V → Fin T → V) (t : Fin T) :
    mpcSmallSubgraph G out t ≤ G :=
  fun _ _ h ↦ h.1

/-- Edge count of `mpcSmallSubgraph G out t` is at most `edgeCount G`. -/
theorem edgeCount_mpcSmallSubgraph_le {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (G : SimpleGraph V) (out : V → Fin T → V) (t : Fin T) :
    edgeCount (mpcSmallSubgraph G out t) ≤ edgeCount G := by
  rw [edgeCount_eq, edgeCount_eq]
  exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (mpcSmallSubgraph_le G out t))
    (Set.toFinite _)

/-- Rank-`i` source set across all small clusters of run `t`: collects the unique vertex of rank `i`
(in `<` order) from every small cluster of size `> i`. -/
@[expose]
def mpcSmallRankSet {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (out : V → Fin T → V) (t : Fin T) (i : Fin (Nat.sqrt (Fintype.card V))) : Finset V :=
  Finset.univ.filter fun v : V ↦
    (runCluster out t (out v t)).card < Nat.sqrt (Fintype.card V) ∧
    ((runCluster out t (out v t)).filter (· < v)).card = i.val

/-- Intra-cluster `<`-rank of any vertex `v` in a small cluster `C` (`|C| < ⌊√n⌋`) is strictly
less than `⌊√n⌋`. -/
theorem rank_lt_sqrt {V : Type u} [Fintype V] [LinearOrder V]
    {C : Finset V} {v : V} (hv : v ∈ C) (hsm : C.card < Nat.sqrt (Fintype.card V)) :
    (C.filter (· < v)).card < Nat.sqrt (Fintype.card V) := by
  have hsub : C.filter (· < v) ⊂ C := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ C, fun hEq ↦ ?_⟩
    have := hEq ▸ hv
    exact lt_irrefl v (Finset.mem_filter.mp this).2
  exact (Finset.card_lt_card hsub).trans hsm

/-- Two vertices in the same cluster with equal `<`-rank are equal. -/
private theorem eq_of_same_cluster_rank {V : Type u} [LinearOrder V]
    {C : Finset V} {u v : V} (hu : u ∈ C) (hv : v ∈ C)
    (heq : (C.filter (· < u)).card = (C.filter (· < v)).card) : u = v := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hss : C.filter (· < u) ⊂ C.filter (· < v) := by
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
          (Finset.mem_filter.mp hx).2.trans hlt⟩, fun hEq ↦ ?_⟩
      have hu_in : u ∈ C.filter (· < v) := Finset.mem_filter.mpr ⟨hu, hlt⟩
      rw [← hEq] at hu_in
      exact lt_irrefl u (Finset.mem_filter.mp hu_in).2
    exact absurd heq (Finset.card_lt_card hss).ne
  · rfl
  · have hss : C.filter (· < v) ⊂ C.filter (· < u) := by
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
          (Finset.mem_filter.mp hx).2.trans hgt⟩, fun hEq ↦ ?_⟩
      have hv_in : v ∈ C.filter (· < u) := Finset.mem_filter.mpr ⟨hv, hgt⟩
      rw [← hEq] at hv_in
      exact lt_irrefl v (Finset.mem_filter.mp hv_in).2
    exact absurd heq.symm (Finset.card_lt_card hss).ne

/-- Exactness of Phase 2 parallel Bellman–Ford on `mpcSmallSubgraph`: for any small cluster
`C = runCluster out t c` (`|C| < ⌊√n⌋`) and vertices `u, v ∈ C`, the Bellman–Ford copy indexed by
the rank `i` of `v` in `C` computes the exact induced `ℓ`-hop distance
`hopDist (G.induce C) (inducedWeight w) ℓ ⟨u, hu⟩ ⟨v, hv⟩`. -/
theorem mpcSmallClique_exact {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (out : V → Fin T → V) (t : Fin T) (c : V) (ℓ : ℕ)
    (hsm : (runCluster out t c).card < Nat.sqrt (Fintype.card V))
    {u v : V} (hu : u ∈ runCluster out t c) (hv : v ∈ runCluster out t c) :
    let _ : DecidableRel (mpcSmallSubgraph G out t).Adj := Classical.decRel _
    let i : Fin (Nat.sqrt (Fintype.card V)) :=
      ⟨((runCluster out t c).filter (· < v)).card, rank_lt_sqrt hv hsm⟩
    ((bellmanFordRelaxSpec w).step (mpcSmallSubgraph G out t))^[ℓ]
      (fun x ↦ if x ∈ mpcSmallRankSet out t i then (0 : ℝ≥0∞) else ⊤) u =
    hopDist (G.induce (runCluster out t c : Set V))
      (inducedWeight (C := (runCluster out t c : Set V)) w) ℓ ⟨u, hu⟩ ⟨v, hv⟩ := by
  intro _ i
  classical
  have hw0' : ∀ ⦃a b : V⦄, (mpcSmallSubgraph G out t).Adj a b → 0 ≤ w s(a, b) :=
    fun _ _ h ↦ hw0 h.1
  rw [bellmanFordRelaxSpec_iter_set hw0' (mpcSmallRankSet out t i) ℓ u]
  have hcu : out u t = c := (Finset.mem_filter.mp hu).2
  have hcv : out v t = c := (Finset.mem_filter.mp hv).2
  have hv_mem : v ∈ mpcSmallRankSet out t i := by
    simp only [mpcSmallRankSet, Finset.mem_filter, Finset.mem_univ, true_and, hcv, i]
    exact ⟨hsm, trivial⟩
  -- Every walk in `mpcSmallSubgraph G out t` preserves `out · t`.
  have hwalk_label : ∀ {a b : V} (p : (mpcSmallSubgraph G out t).Walk a b),
      out a t = out b t ∧ ∀ z ∈ p.support, out z t = out a t := by
    intro a b p
    induction p with
    | nil => exact ⟨rfl, fun z hz ↦ by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst hz; rfl⟩
    | cons hadj r ih =>
      refine ⟨hadj.2.1.trans ih.1, fun z hz ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzr
      · rfl
      · exact (ih.2 z hzr).trans hadj.2.1.symm
  -- In particular, `hopDist (mpcSmallSubgraph G out t) w ℓ u v` equals the induced `hopDist` on
  -- `C`.
  have hdist_eq : hopDist (mpcSmallSubgraph G out t) w ℓ u v =
      hopDist (G.induce (runCluster out t c : Set V))
        (inducedWeight (C := (runCluster out t c : Set V)) w) ℓ ⟨u, hu⟩ ⟨v, hv⟩ := by
    refine le_antisymm ?_ ?_
    · by_cases htop : hopDist (G.induce (runCluster out t c : Set V))
          (inducedWeight (C := (runCluster out t c : Set V)) w) ℓ ⟨u, hu⟩ ⟨v, hv⟩ = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨p, hplen, hpeq⟩ := exists_walk_eq_hopDist (lt_top_iff_ne_top.mpr htop)
        have hl : ∀ {x y : (runCluster out t c : Set V)}
            (q : (G.induce (runCluster out t c : Set V)).Walk x y),
            ∃ q' : (mpcSmallSubgraph G out t).Walk x.1 y.1,
              q'.length = q.length ∧
              SimpleGraph.walkLength w q' =
                SimpleGraph.walkLength (inducedWeight (C := (runCluster out t c : Set V)) w) q := by
          intro x y q
          induction q with
          | nil => exact ⟨.nil, rfl, rfl⟩
          | cons hadj r ih =>
            rename_i x₀ y₀ z₀
            obtain ⟨r', hr'len, hr'wt⟩ := ih
            have hcx : out x₀.1 t = c := (Finset.mem_filter.mp x₀.2).2
            have hcy : out y₀.1 t = c := (Finset.mem_filter.mp y₀.2).2
            have hadjS : (mpcSmallSubgraph G out t).Adj x₀.1 y₀.1 :=
              ⟨hadj, hcx.trans hcy.symm, by rwa [hcx]⟩
            refine ⟨.cons hadjS r', by simp [hr'len], ?_⟩
            rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons, hr'wt, inducedWeight_mk]
        obtain ⟨p', hp'len, hp'wt⟩ := hl p
        rw [← hpeq, ← hp'wt]
        exact hopDist_le_of_walk p' (by omega)
    · by_cases htop : hopDist (mpcSmallSubgraph G out t) w ℓ u v = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨p, hplen, hpeq⟩ := exists_walk_eq_hopDist (lt_top_iff_ne_top.mpr htop)
        have hsupp : ∀ z ∈ p.support, z ∈ runCluster out t c := fun z hz ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, ((hwalk_label p).2 z hz).trans hcu⟩
        have hl : ∀ {x y : V} (q : (mpcSmallSubgraph G out t).Walk x y)
            (hx : x ∈ runCluster out t c) (hy : y ∈ runCluster out t c),
            (∀ z ∈ q.support, z ∈ runCluster out t c) →
            ∃ q' : (G.induce (runCluster out t c : Set V)).Walk ⟨x, hx⟩ ⟨y, hy⟩,
              q'.length = q.length ∧
              SimpleGraph.walkLength (inducedWeight (C := (runCluster out t c : Set V)) w) q' =
                SimpleGraph.walkLength w q := by
          intro x y q
          induction q with
          | nil => intro hx hy _; exact ⟨.nil, rfl, rfl⟩
          | cons hadj r ih =>
            rename_i x₀ y₀ z₀
            intro hx hz hsp
            have hy : y₀ ∈ runCluster out t c := hsp y₀ (by simp)
            obtain ⟨r', hr'len, hr'wt⟩ := ih hy hz (fun z hzm ↦ hsp z (by simp [hzm]))
            have hadjC : (G.induce (runCluster out t c : Set V)).Adj ⟨x₀, hx⟩ ⟨y₀, hy⟩ := hadj.1
            refine ⟨.cons hadjC r', by simp [hr'len], ?_⟩
            rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons, hr'wt, inducedWeight_mk]
        obtain ⟨p', hp'len, hp'wt⟩ := hl p hu hv hsupp
        rw [← hpeq, ← hp'wt]
        exact hopDist_le_of_walk p' (by omega)
  rw [← hdist_eq]
  refine le_antisymm (iInf₂_le v hv_mem) (le_iInf₂ fun s hs ↦ ?_)
  by_cases hcs : out s t = c
  · have hsC : s ∈ runCluster out t c := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hcs⟩
    have hrank_s : ((runCluster out t c).filter (· < s)).card = i.val := by
      have h := (Finset.mem_filter.mp hs).2.2
      rwa [hcs] at h
    have hsv : s = v := eq_of_same_cluster_rank hsC hv hrank_s
    subst hsv; exact le_rfl
  · have htop : hopDist (mpcSmallSubgraph G out t) w ℓ u s = ⊤ := by
      by_contra hne
      obtain ⟨p, _, _⟩ := exists_walk_eq_hopDist (lt_top_iff_ne_top.mpr hne)
      exact hcs ((hwalk_label p).1.symm.trans hcu)
    rw [htop]; exact le_top

/-! ### Exact 3-Phase Per-Scale `ValidMPC (4 * B)` Protocol Realization -/

/-- **Single-Scale 3-Phase MPC Protocol Exactness (`main.tex:309-313`)**:
For any weighted graph `(G_κ, w_κ) = (graphOfAdj A, weightOfAdj A)` with positive weights,
`n = |V| ≥ 2`, `0 < γ ≤ 1`, and hopbound `β ≥ 1`, executing:
- Phase 1: `T` parallel copies of `mpcTreeRelaxProto G_κ (lddRelaxSpec (roundedIntWeight w_κ η) M)`
  (`R₁ = M * (2 * d_κ + 1)` rounds),
- Phase 2: for each `t : Fin T`, `⌊√n⌋` parallel copies of
  `mpcTreeRelaxProto (mpcSmallSubgraph G_κ out t) (bellmanFordRelaxSpec w_κ)`
  (`R₂ t = (2β + 1) * (2 * d_{2,t} + 1)` rounds),
- Phase 3: `|bigCentersOf out|` parallel copies of
  `mpcTreeRelaxProto G_κ (bellmanFordRelaxSpec w_κ)` (`R₃ = (4β + 1) * (2 * d_κ + 1)` rounds),
satisfies `ValidMPC (4 * B)` on all three phases with per-machine memory `4 * B ≤ 4 * n^γ + 8`,
total combined memory `≤ 60 * T * ⌊√n⌋ * (2 * edgeCount G_κ + n + B)`, combined round count
`R₁ + R₂ t + R₃ ≤ 90 * (2β + 1) * (log n + 3) / γ`, and computes every entry needed for
`mpcScaleHopsetAdj A out (2β + 1) (4β + 1) Wcap` verbatim from the MPC protocol outputs. -/
theorem mpcScale_protocol_exact {V : Type u} [Fintype V] [LinearOrder V]
    (hn : 2 ≤ Fintype.card V) {A : V → V → ℝ≥0∞}
    (hwA : ∀ ⦃a b : V⦄, (graphOfAdj A).Adj a b → 0 < weightOfAdj A s(a, b))
    {β T : ℕ} (hβ : 1 ≤ β)
    {W γ : ℝ} (hW : 0 < W) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (rs : Fin T → V → Fin (Nat.ceil (((4 * (2 * β + 1) + 1 : ℕ) : ℝ) *
      (Real.log (Fintype.card V : ℝ) + 3)) + 1)) :
    let n : ℕ := Fintype.card V
    let Gκ := graphOfAdj A
    let _ : DecidableRel Gκ.Adj := Classical.decRel _
    let wκ := weightOfAdj A
    let B : ℕ := mpcBlockSize n γ
    let hB : 2 ≤ B := two_le_mpcBlockSize n γ
    let hn1 : 1 ≤ n := by omega
    let Lκ : ℕ := ((mpcSortedItems Gκ).length + B - 1) / B
    let dκ : ℕ := mpcTreeHeight B Lκ
    let ℓ := 2 * β + 1
    let η : ℝ := W / (ℓ : ℝ)
    let M : ℕ := Nat.ceil (((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3))
    let P₁ := mpcParallelCopy T (mpcTreeRelaxProto Gκ (lddRelaxSpec (roundedIntWeight wκ η) M)
      B hB hn1)
    let inp₁ := mpcCopyInput fun s ↦ mpcTreeInitInput Gκ B fun v ↦
      some (⟨M - (rs s v).val, by omega⟩, v)
    let R₁ : ℕ := M * (2 * dκ + 1)
    let out : V → Fin T → V := fun u s ↦ ((P₁.run inp₁ R₁ s u).map Prod.snd).getD u
    let Bset := bigCentersOf out
    let eB : Fin Bset.card ≃ Bset := (Fintype.equivFinOfCardEq (Fintype.card_coe Bset)).symm
    let P₃ := mpcParallelCopy Bset.card (mpcTreeRelaxProto Gκ (bellmanFordRelaxSpec wκ) B hB hn1)
    let inp₃ := mpcCopyInput fun j ↦ mpcTreeInitInput Gκ B fun v ↦
      if v = (eB j).val then (0 : ℝ≥0∞) else ⊤
    let R₃ : ℕ := (4 * β + 1) * (2 * dκ + 1)
    ((4 * B : ℝ) ≤ 4 * (n : ℝ) ^ γ + 8) ∧
    P₁.ValidMPC (4 * B) inp₁ R₁ ∧
    P₃.ValidMPC (4 * B) inp₃ R₃ ∧
    (out = (multiRunLDD (roundedIntWeight wκ η) M T).run Gκ (fun v s ↦ rs s v) (T * M)) ∧
    (∀ (j : Fin Bset.card) (u : V),
      P₃.run inp₃ R₃ j u = hopDist Gκ wκ (4 * β + 1) u (eB j).val) ∧
    (∀ t : Fin T,
      let Gt := mpcSmallSubgraph Gκ out t
      let _ : DecidableRel Gt.Adj := Classical.decRel _
      let Lt : ℕ := ((mpcSortedItems Gt).length + B - 1) / B
      let dt : ℕ := mpcTreeHeight B Lt
      let P₂ := mpcParallelCopy (Nat.sqrt n)
        (mpcTreeRelaxProto Gt (bellmanFordRelaxSpec wκ) B hB hn1)
      let inp₂ := mpcCopyInput fun i ↦ mpcTreeInitInput Gt B fun v ↦
        if v ∈ mpcSmallRankSet out t i then (0 : ℝ≥0∞) else ⊤
      let R₂ : ℕ := ℓ * (2 * dt + 1)
      P₂.ValidMPC (4 * B) inp₂ R₂ ∧
      ((R₁ + R₂ + R₃ : ℝ) ≤ 90 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) / γ) ∧
      (MPCProtocol.totalMemory (T * mpcTreeMachines B Lκ) (4 * B) +
        T * MPCProtocol.totalMemory (Nat.sqrt n * mpcTreeMachines B Lt) (4 * B) +
        MPCProtocol.totalMemory (Bset.card * mpcTreeMachines B Lκ) (4 * B) ≤
        60 * T * Nat.sqrt n * (2 * edgeCount Gκ + n + B)) ∧
      (∀ (c : V) (hsm : (runCluster out t c).card < Nat.sqrt n) (u v : V)
          (hu : u ∈ runCluster out t c) (hv : v ∈ runCluster out t c),
        P₂.run inp₂ R₂ ⟨((runCluster out t c).filter (· < v)).card, rank_lt_sqrt hv hsm⟩ u =
          hopDist (Gκ.induce (runCluster out t c : Set V))
            (inducedWeight (C := (runCluster out t c : Set V)) wκ) ℓ ⟨u, hu⟩ ⟨v, hv⟩)) := by
  intro n Gκ _ wκ B hB hn1 Lκ dκ ℓ η M P₁ inp₁ R₁ out Bset eB P₃ inp₃ R₃
  classical
  have hS : (4 * B : ℝ) ≤ 4 * (n : ℝ) ^ γ + 8 := by
    have := mpcBlockSize_le n γ; linarith
  have hvalid1 : P₁.ValidMPC (4 * B) inp₁ R₁ :=
    mpcParallelCopy_valid _ (4 * B) _ R₁ fun s ↦ mpcTreeRelaxProto_valid Gκ _ B hB hn1 _ M
  have hvalid3 : P₃.ValidMPC (4 * B) inp₃ R₃ :=
    mpcParallelCopy_valid _ (4 * B) _ R₃ fun j ↦
      mpcTreeRelaxProto_valid Gκ _ B hB hn1 _ (4 * β + 1)
  have hη : 0 < η := div_pos hW (by positivity)
  have hwInt_pos : ∀ ⦃a b : V⦄, Gκ.Adj a b → 1 ≤ roundedIntWeight wκ η s(a, b) :=
    roundedIntWeight_pos hwA hη
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hM_pos : 1 ≤ M := by
    have hgt : (0 : ℝ) < ((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hgt).ne'
  have hout_eq : out =
    (multiRunLDD (roundedIntWeight wκ η) M T).run Gκ (fun v s ↦ rs s v) (T * M) := by
    funext u s
    dsimp only [out]
    rw [mpcParallelCopy_run, mpcTreeRelaxProto_correct,
      lddRelaxSpec_iter_eq_mpxCenter hwInt_pos M (rs s) u,
      multiRunLDD_run_eq hwInt_pos hM_pos T rs u s]
    rfl
  have hwκ0 : ∀ ⦃a b : V⦄, Gκ.Adj a b → 0 ≤ wκ s(a, b) := fun _ _ h ↦ (hwA h).le
  have hP3_eq : ∀ (j : Fin Bset.card) (u : V),
      P₃.run inp₃ R₃ j u = hopDist Gκ wκ (4 * β + 1) u (eB j).val := by
    intro j u
    rw [mpcParallelCopy_run, mpcTreeRelaxProto_correct,
      bellmanFordRelaxSpec_iter hwκ0 (eB j).val (4 * β + 1) u]
  have hd_bound : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      (2 * mpcTreeHeight B (((mpcSortedItems G').length + B - 1) / B) + 1 : ℝ) ≤ 10 / γ := by
    intro G' _
    have hdN := mpcTreeHeight_le_of_blockSize G' hn hγ0
    have hdR : (mpcTreeHeight B (((mpcSortedItems G').length + B - 1) / B) : ℝ) ≤ 2 / γ + 1 :=
      (Nat.cast_le.mpr hdN).trans (Nat.ceil_lt_add_one (by positivity)).le
    have h1_le : (1 : ℝ) ≤ 1 / γ := (one_le_div hγ0).mpr hγ1
    have : 0 < 1 / γ := one_div_pos.mpr hγ0
    nlinarith [show 2 / γ = 2 * (1 / γ) by ring, show 10 / γ = 10 * (1 / γ) by ring]
  have hM_le : (M : ℝ) ≤ 6 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) := by
    have hlt := Nat.ceil_lt_add_one
      (show 0 ≤ ((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) by positivity)
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
    have h41 : ((4 * ℓ + 1 : ℕ) : ℝ) ≤ 5 * (ℓ : ℝ) := by push_cast; linarith
    have hprod : ((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) ≤
        5 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) :=
      mul_le_mul_of_nonneg_right h41 (by linarith)
    nlinarith
  have hR1_le : (R₁ : ℝ) ≤ 60 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) / γ := by
    have hRcast : (R₁ : ℝ) = (M : ℝ) * (2 * (dκ : ℝ) + 1) := by dsimp only [R₁]; push_cast; ring
    rw [hRcast]
    calc (M : ℝ) * (2 * (dκ : ℝ) + 1)
        ≤ (6 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3)) * (10 / γ) :=
          mul_le_mul hM_le (hd_bound Gκ) (by positivity) (by positivity)
      _ = 60 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) / γ := by ring
  have hR3_le : (R₃ : ℝ) ≤ 20 * (ℓ : ℝ) / γ := by
    have h4b : ((4 * β + 1 : ℕ) : ℝ) ≤ 2 * (ℓ : ℝ) := by
      have : 4 * β + 1 ≤ 2 * ℓ := by dsimp only [ℓ]; omega
      exact_mod_cast this
    have hRcast : (R₃ : ℝ) = ((4 * β + 1 : ℕ) : ℝ) * (2 * (dκ : ℝ) + 1) := by
      dsimp only [R₃]; push_cast; ring
    rw [hRcast]
    calc ((4 * β + 1 : ℕ) : ℝ) * (2 * (dκ : ℝ) + 1)
        ≤ (2 * (ℓ : ℝ)) * (10 / γ) :=
          mul_le_mul h4b (hd_bound Gκ) (by positivity) (by positivity)
      _ = 20 * (ℓ : ℝ) / γ := by ring
  refine ⟨hS, hvalid1, hvalid3, hout_eq, hP3_eq, fun t ↦ ?_⟩
  intro Gt _ Lt dt P₂ inp₂ R₂
  have hvalid2 : P₂.ValidMPC (4 * B) inp₂ R₂ :=
    mpcParallelCopy_valid _ (4 * B) _ R₂ fun i ↦ mpcTreeRelaxProto_valid Gt _ B hB hn1 _ ℓ
  have hR2_le : (R₂ : ℝ) ≤ 10 * (ℓ : ℝ) / γ := by
    have hRcast : (R₂ : ℝ) = (ℓ : ℝ) * (2 * (dt : ℝ) + 1) := by dsimp only [R₂]; push_cast; ring
    rw [hRcast]
    calc (ℓ : ℝ) * (2 * (dt : ℝ) + 1)
        ≤ (ℓ : ℝ) * (10 / γ) := mul_le_mul_of_nonneg_left (hd_bound Gt) (Nat.cast_nonneg ℓ)
      _ = 10 * (ℓ : ℝ) / γ := by ring
  have hR_tot : (R₁ + R₂ + R₃ : ℝ) ≤ 90 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) / γ := by
    have h30 : 30 * (ℓ : ℝ) / γ ≤ 30 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) / γ := by
      refine div_le_div_of_nonneg_right ?_ hγ0.le
      nlinarith [show (0 : ℝ) ≤ (ℓ : ℝ) from Nat.cast_nonneg ℓ]
    linarith [show 10 * (ℓ : ℝ) / γ + 20 * (ℓ : ℝ) / γ = 30 * (ℓ : ℝ) / γ by ring,
      show 60 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) / γ +
        30 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) / γ =
        90 * (ℓ : ℝ) * (Real.log (n : ℝ) + 3) / γ by ring]
  have hmem_tot : MPCProtocol.totalMemory (T * mpcTreeMachines B Lκ) (4 * B) +
      T * MPCProtocol.totalMemory (Nat.sqrt n * mpcTreeMachines B Lt) (4 * B) +
      MPCProtocol.totalMemory (Bset.card * mpcTreeMachines B Lκ) (4 * B) ≤
      60 * T * Nat.sqrt n * (2 * edgeCount Gκ + n + B) := by
    have hm1 := mpcParallelCopy_tree_totalMemory_le Gκ T B hB hn1
    have hm2a := mpcParallelCopy_tree_totalMemory_le Gt (Nat.sqrt n) B hB hn1
    have hm2b : edgeCount Gt ≤ edgeCount Gκ := edgeCount_mpcSmallSubgraph_le Gκ out t
    have hm2 : T * MPCProtocol.totalMemory (Nat.sqrt n * mpcTreeMachines B Lt) (4 * B) ≤
        12 * T * Nat.sqrt n * (2 * edgeCount Gκ + n + B) := by
      calc T * MPCProtocol.totalMemory (Nat.sqrt n * mpcTreeMachines B Lt) (4 * B)
          ≤ T * (12 * Nat.sqrt n * (2 * edgeCount Gt + n + B)) := Nat.mul_le_mul_left T hm2a
        _ ≤ T * (12 * Nat.sqrt n * (2 * edgeCount Gκ + n + B)) := by gcongr
        _ = 12 * T * Nat.sqrt n * (2 * edgeCount Gκ + n + B) := by ring
    have hm3a := mpcParallelCopy_tree_totalMemory_le Gκ Bset.card B hB hn1
    have hBcard : Bset.card ≤ 3 * T * Nat.sqrt n := card_bigCentersOf_le hn1 out
    have hm3 : MPCProtocol.totalMemory (Bset.card * mpcTreeMachines B Lκ) (4 * B) ≤
        36 * T * Nat.sqrt n * (2 * edgeCount Gκ + n + B) := by
      calc MPCProtocol.totalMemory (Bset.card * mpcTreeMachines B Lκ) (4 * B)
          ≤ 12 * Bset.card * (2 * edgeCount Gκ + n + B) := hm3a
        _ ≤ 12 * (3 * T * Nat.sqrt n) * (2 * edgeCount Gκ + n + B) := by gcongr
        _ = 36 * T * Nat.sqrt n * (2 * edgeCount Gκ + n + B) := by ring
    have hsqrt1 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn1
    have hm1' : MPCProtocol.totalMemory (T * mpcTreeMachines B Lκ) (4 * B) ≤
        12 * T * Nat.sqrt n * (2 * edgeCount Gκ + n + B) := by
      calc MPCProtocol.totalMemory (T * mpcTreeMachines B Lκ) (4 * B)
          ≤ 12 * T * (2 * edgeCount Gκ + n + B) := hm1
        _ = 12 * T * 1 * (2 * edgeCount Gκ + n + B) := by ring
        _ ≤ 12 * T * Nat.sqrt n * (2 * edgeCount Gκ + n + B) := by gcongr
    have hsum : 12 * T * Nat.sqrt n * (2 * edgeCount Gκ + n + B) +
        12 * T * Nat.sqrt n * (2 * edgeCount Gκ + n + B) +
        36 * T * Nat.sqrt n * (2 * edgeCount Gκ + n + B) =
        60 * T * Nat.sqrt n * (2 * edgeCount Gκ + n + B) := by ring
    omega
  refine ⟨hvalid2, hR_tot, hmem_tot, fun c hsm u v hu hv ↦ ?_⟩
  rw [mpcParallelCopy_run, mpcTreeRelaxProto_correct]
  exact mpcSmallClique_exact hwκ0 out t c ℓ hsm hu hv

/-! ### Multi-Scale MPC Recursion, Distribution, and Main Theorems (`main.tex:309-317`) -/

/-- Recursive multi-scale state `(A_s, H_cum_s)` obtained by iterating `s` scales of the Section 6
MPC hopset construction from input graph `(G, w)` using per-scale LDD random radii `ω`. -/
noncomputable def mpcEvalPrefix {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (Wmax ε : ℝ) (c : ℕ) :
    ∀ s : ℕ, (Fin s → Fin (mpcLddT (Fintype.card V) Wmax c) →
      V → Fin (mpcLddM (Fintype.card V) Wmax ε + 1)) →
      (V → V → ℝ≥0∞) × (V → V → ℝ≥0∞)
  | 0, _ => (adjWeight G w, botAdj V)
  | s + 1, ω =>
    let n := Fintype.card V
    let β := mpcHopBound n Wmax ε
    let M := mpcLddM n Wmax ε
    let T := mpcLddT n Wmax c
    let Wcap := alg1AugWmax n Wmax
    let prev := mpcEvalPrefix G w Wmax ε c s (Fin.init ω)
    let A_s := prev.1
    let Hc_s := prev.2
    let rs := ω (Fin.last s)
    let η := alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ)
    let out := (multiRunLDD (roundedIntWeight (weightOfAdj A_s) η) M T).run
      (graphOfAdj A_s) (fun v t ↦ rs t v) (T * M)
    let H_s := mpcScaleHopsetAdj A_s out (2 * β + 1) (4 * β + 1) Wcap
    (minAdj A_s H_s, minAdj Hc_s H_s)

/-- Product probability distribution over per-scale discrete MPX LDD radii across all
`alg1ScaleCount n Wmax + 1` doubling distance scales of Section 6. -/
noncomputable def mpcHopsetPMF (V : Type u) [Fintype V]
    (Wmax ε : ℝ) (c : ℕ) :
    PMF (Fin (alg1ScaleCount (Fintype.card V) Wmax + 1) →
      Fin (mpcLddT (Fintype.card V) Wmax c) →
      V → Fin (mpcLddM (Fintype.card V) Wmax ε + 1)) :=
  let n := Fintype.card V
  seqPMF (multiRunMPXPMF V (mpcLddAlpha n Wmax ε) (mpcLddAlpha_pos n Wmax ε)
    (mpcLddM n Wmax ε) (mpcLddT n Wmax c)) (alg1ScaleCount n Wmax + 1)

private theorem mpc_pmf_toOuterMeasure_toReal_add_compl {α : Type*} (p : PMF α) (S : Set α) :
    (p.toOuterMeasure S).toReal + (p.toOuterMeasure Sᶜ).toReal = 1 := by
  have h := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal p S
  have h1 : p.toOuterMeasure S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_self_add h.le)
  have h2 : p.toOuterMeasure Sᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_add_self h.le)
  rw [← ENNReal.toReal_add h1 h2, h, ENNReal.toReal_one]

/-- **Section 6 MPC Hopset Construction (`main.tex:311-313`)**:
For any undirected weighted graph `(G, w)` on `n = |V| ≥ 2` vertices with edge weights in
`[1, Wmax]`, accuracy `0 < ε ≤ 1`, failure exponent `c ≥ 1`, and sublinear per-machine memory
exponent `0 < γ ≤ 1`:
- Per-machine memory is `S = 4 * B ≤ 4 * n^γ + 8 = O(n^γ)` (`B = mpcBlockSize n γ`),
- With probability at least `1 - n⁻ᶜ` over `mpcHopsetPMF`:
  1. the cumulative hopset `(H, wH)` is a `(β, ε)`-hopset of `(G, w)` with `IsUnitLowerBounded H wH`
     (`β = mpcHopBound n Wmax ε = O((log n · log(n · Wmax)) / ε)`),
  2. `(edgeCount H : ℝ) ≤ (Rmax + 1) * (T * n^{3/2} + T * n + 9 * T² * n) = Õ(n^{3/2})`,
  3. at every scale `κ < Rmax + 1`, all three MPC phases satisfy `ValidMPC (4 * B)`, run in
     `≤ 90 * (2β + 1) * (log n + 3) / γ` MPC rounds per scale, and use combined total memory
     `≤ 60 * T * ⌊√n⌋ * (2 * (edgeCount G + edgeCount H_κ) + n + B) = Õ(m √n + n²)`. -/
theorem mpc_hopset_construction {V : Type u} [Fintype V] [LinearOrder V]
    (hn2 : 2 ≤ Fintype.card V) (G : SimpleGraph V) (w : Sym2 V → ℝ) {Wmax : ℝ}
    (hu : IsUnitLowerBounded G w) (hW : 1 ≤ Wmax)
    (hWmax : ∀ ⦃a b : V⦄, G.Adj a b → w s(a, b) ≤ Wmax)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {c : ℕ} (hc : 1 ≤ c) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let n := Fintype.card V
    let Rmax := alg1ScaleCount n Wmax
    let S := Rmax + 1
    let T := mpcLddT n Wmax c
    let β := mpcHopBound n Wmax ε
    let B := mpcBlockSize n γ
    let μ := mpcHopsetPMF V Wmax ε c
    ((4 * B : ℝ) ≤ 4 * (n : ℝ) ^ γ + 8) ∧
    (μ.toOuterMeasure
      { ω |
        let res := mpcEvalPrefix G w Wmax ε c S ω
        let H := graphOfAdj res.2
        let wH := weightOfAdj res.2
        IsHopset G w H wH β ε ∧
        IsUnitLowerBounded H wH ∧
        (edgeCount H : ℝ) ≤ ((S : ℕ) : ℝ) *
          ((T : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) + (T : ℝ) * (n : ℝ) + 9 * (T : ℝ) ^ 2 * (n : ℝ)) ∧
        (∀ (κ : Fin S),
          let pref : Fin κ.val → Fin T → V → Fin (mpcLddM n Wmax ε + 1) :=
            fun i ↦ ω ⟨i.val, lt_trans i.isLt κ.isLt⟩
          let Aκ := (mpcEvalPrefix G w Wmax ε c κ.val pref).1
          let _ : DecidableRel (graphOfAdj Aκ).Adj := Classical.decRel _
          let Hcκ := (mpcEvalPrefix G w Wmax ε c κ.val pref).2
          let Lκ := ((mpcSortedItems (graphOfAdj Aκ)).length + B - 1) / B
          let dκ := mpcTreeHeight B Lκ
          let ηκ := alg1CoverRadius n Wmax ε κ.val / ((2 * β + 1 : ℕ) : ℝ)
          let P₁ := mpcParallelCopy T (mpcTreeRelaxProto (graphOfAdj Aκ)
            (lddRelaxSpec (roundedIntWeight (weightOfAdj Aκ) ηκ) (mpcLddM n Wmax ε))
            B (two_le_mpcBlockSize n γ) (by omega))
          let inp₁ := mpcCopyInput fun s ↦ mpcTreeInitInput (graphOfAdj Aκ) B fun v ↦
            some (⟨mpcLddM n Wmax ε - (ω κ s v).val, by omega⟩, v)
          let R₁ := mpcLddM n Wmax ε * (2 * dκ + 1)
          let outκ : V → Fin T → V := fun u s ↦ ((P₁.run inp₁ R₁ s u).map Prod.snd).getD u
          let Bset := bigCentersOf outκ
          let eB : Fin Bset.card ≃ Bset :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe Bset)).symm
          let P₃ := mpcParallelCopy Bset.card
            (mpcTreeRelaxProto (graphOfAdj Aκ) (bellmanFordRelaxSpec (weightOfAdj Aκ))
              B (two_le_mpcBlockSize n γ) (by omega))
          let inp₃ := mpcCopyInput fun j ↦ mpcTreeInitInput (graphOfAdj Aκ) B fun v ↦
            if v = (eB j).val then (0 : ℝ≥0∞) else ⊤
          let R₃ := (4 * β + 1) * (2 * dκ + 1)
          P₁.ValidMPC (4 * B) inp₁ R₁ ∧
          P₃.ValidMPC (4 * B) inp₃ R₃ ∧
          (edgeCount (graphOfAdj Hcκ) : ℝ) ≤ (κ.val : ℝ) *
            ((T : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) + (T : ℝ) * (n : ℝ) +
              9 * (T : ℝ) ^ 2 * (n : ℝ)) ∧
          (∀ t : Fin T,
            let Gt := mpcSmallSubgraph (graphOfAdj Aκ) outκ t
            let _ : DecidableRel Gt.Adj := Classical.decRel _
            let Lt := ((mpcSortedItems Gt).length + B - 1) / B
            let dt := mpcTreeHeight B Lt
            let P₂ := mpcParallelCopy (Nat.sqrt n)
              (mpcTreeRelaxProto Gt (bellmanFordRelaxSpec (weightOfAdj Aκ))
                B (two_le_mpcBlockSize n γ) (by omega))
            let inp₂ := mpcCopyInput fun i ↦ mpcTreeInitInput Gt B fun v ↦
              if v ∈ mpcSmallRankSet outκ t i then (0 : ℝ≥0∞) else ⊤
            let R₂ := (2 * β + 1) * (2 * dt + 1)
            P₂.ValidMPC (4 * B) inp₂ R₂ ∧
            ((R₁ + R₂ + R₃ : ℝ) ≤ 90 * ((2 * β + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) / γ) ∧
            (MPCProtocol.totalMemory (T * mpcTreeMachines B Lκ) (4 * B) +
              T * MPCProtocol.totalMemory (Nat.sqrt n * mpcTreeMachines B Lt) (4 * B) +
              MPCProtocol.totalMemory (Bset.card * mpcTreeMachines B Lκ) (4 * B) ≤
              60 * T * Nat.sqrt n * (2 * (edgeCount G + edgeCount (graphOfAdj Hcκ)) + n +
                B)))) }).toReal ≥
      1 - (n : ℝ)⁻¹ ^ c := by
  classical
  intro n Rmax S T β B μ
  have hS_mem : (4 * B : ℝ) ≤ 4 * (n : ℝ) ^ γ + 8 := by
    have := mpcBlockSize_le n γ; linarith
  refine ⟨hS_mem, ?_⟩
  let ε' := alg1EpsPrime n Wmax ε
  let M := mpcLddM n Wmax ε
  let c_s := mpcScaleFailExp n Wmax c
  let α := mpcLddAlpha n Wmax ε
  let hα := mpcLddAlpha_pos n Wmax ε
  let Wcap := alg1AugWmax n Wmax
  have hn1 : 1 ≤ n := by omega
  have hβ1 : 1 ≤ β := one_le_mpcHopBound n Wmax ε
  have hcs1 : 1 ≤ c_s := hc.trans (le_mpcScaleFailExp n Wmax c)
  let q := multiRunMPXPMF V α hα M T
  let evalPrefix := mpcEvalPrefix G w Wmax ε c
  let edgePerScale : ℝ :=
    (T : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) + (T : ℝ) * (n : ℝ) + 9 * (T : ℝ) ^ 2 * (n : ℝ)
  -- Per-prefix goodness predicate across `s` scales.
  let Good : ∀ s : ℕ, (Fin s → Fin T → V → Fin (M + 1)) → Prop := fun s ω ↦
    ∀ (m : ℕ) (hm : m < s),
      let pref : Fin m → Fin T → V → Fin (M + 1) :=
        fun i ↦ ω ⟨i.val, lt_trans i.isLt hm⟩
      let A_m := (evalPrefix m pref).1
      let η_m := alg1CoverRadius n Wmax ε m / ((2 * β + 1 : ℕ) : ℝ)
      let out_m := (multiRunLDD (roundedIntWeight (weightOfAdj A_m) η_m) M T).run
        (graphOfAdj A_m) (fun v t ↦ ω ⟨m, hm⟩ t v) (T * M)
      IsLimitedNeighborhoodCover (graphOfAdj A_m) (weightOfAdj A_m) (2 * β + 1)
        (alg1CoverRadius n Wmax ε m) (2 * η_m * (M : ℝ)) T (clustersOfMultiCenters out_m)
  -- `Good s ω` implies full invariants at prefix `s`.
  have hGood_state : ∀ (s : ℕ) (hs : s ≤ S) (ω : Fin s → Fin T → V → Fin (M + 1)), Good s ω →
      let A_s := (evalPrefix s ω).1
      let Hc_s := (evalPrefix s ω).2
      MpcScaleInv G w Wmax ε s A_s ∧
      (∀ u v, Hc_s u v = Hc_s v u) ∧
      (∀ u, Hc_s u u = 0) ∧
      (A_s = minAdj (adjWeight G w) Hc_s) ∧
      IsUnitLowerBounded (graphOfAdj Hc_s) (weightOfAdj Hc_s) ∧
      (∀ u v, graphDist G w u v ≤ graphDist (graphOfAdj Hc_s) (weightOfAdj Hc_s) u v) ∧
      (edgeCount (graphOfAdj Hc_s) : ℝ) ≤ (s : ℝ) * edgePerScale := by
    intro s
    induction s with
    | zero =>
      intro _ ω _
      have hbot : graphOfAdj (botAdj V) = ⊥ := graphOfAdj_botAdj V
      refine ⟨mpcScaleInv_zero hn2 hu hW hWmax ε,
        fun u v ↦ botAdj_symm V u v,
        fun u ↦ botAdj_self V u, ?_, ?_, ?_, ?_⟩
      · exact (minAdj_botAdj_right (adjWeight_self G w)).symm
      · intro a b hab
        change (graphOfAdj (botAdj V)).Adj a b at hab
        rw [hbot] at hab
        exact absurd hab (by simp)
      · intro u v
        dsimp only [evalPrefix, mpcEvalPrefix]
        rw [hbot]
        by_cases huv : u = v
        · subst huv; simp [graphDist_self]
        · rw [graphDist_eq_top_of_not_reachable (G := (⊥ : SimpleGraph V)) (by
            rintro ⟨p⟩; cases p with | nil => exact huv rfl | cons h _ => exact h.elim)]
          exact le_top
      · dsimp only [evalPrefix, mpcEvalPrefix]
        rw [hbot, edgeCount_eq, SimpleGraph.edgeSet_bot, Set.ncard_empty]
        simp
    | succ s ih =>
      intro hs ω hgood
      have hgood_init : Good s (Fin.init ω) := fun m hm ↦ hgood m (Nat.lt_succ_of_lt hm)
      obtain ⟨hinv_s, hHsym_s, hHdiag_s, hAmin_s, huH_s, hHdist_s, hHsize_s⟩ :=
        ih (Nat.le_of_succ_le hs) (Fin.init ω) hgood_init
      have hpref_eq : (fun i : Fin s ↦ ω ⟨i.val, lt_trans i.isLt (Nat.lt_succ_self s)⟩) =
          Fin.init ω := funext fun _ ↦ rfl
      have hcov_s : IsLimitedNeighborhoodCover
          (graphOfAdj (evalPrefix s (Fin.init ω)).1)
          (weightOfAdj (evalPrefix s (Fin.init ω)).1)
          (2 * β + 1) (alg1CoverRadius n Wmax ε s)
          (2 * (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ)) * (M : ℝ)) T
          (clustersOfMultiCenters
            ((multiRunLDD (roundedIntWeight
              (weightOfAdj (evalPrefix s (Fin.init ω)).1)
              (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ))) M T).run
              (graphOfAdj (evalPrefix s (Fin.init ω)).1)
              (fun v t ↦ ω (Fin.last s) t v) (T * M))) := by
        have h := hgood s (Nat.lt_succ_self s)
        dsimp only at h
        rw [hpref_eq] at h
        exact h
      have hs_le : s ≤ Rmax := by dsimp only [S] at hs; omega
      have hW_pos_s : 0 < alg1CoverRadius n Wmax ε s := alg1CoverRadius_pos hn2 Wmax hε0 s
      have hη_pos_s : 0 < alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ) := by positivity
      have hDcov_le : 2 * (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ)) * (M : ℝ) ≤
          ε' * (2 : ℝ) ^ s / 16 := by
        have hM_le : (M : ℝ) ≤ 6 * ((2 * β + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) := by
          have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
          have hlt : (M : ℝ) < ((4 * (2 * β + 1) + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) + 1 :=
            Nat.ceil_lt_add_one (by positivity)
          have hℓ1 : (1 : ℝ) ≤ ((2 * β + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * β + 1)
          have h41 : ((4 * (2 * β + 1) + 1 : ℕ) : ℝ) ≤ 5 * ((2 * β + 1 : ℕ) : ℝ) := by
            push_cast; linarith
          have hprod : ((4 * (2 * β + 1) + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) ≤
              5 * ((2 * β + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) :=
            mul_le_mul_of_nonneg_right h41 (by linarith)
          nlinarith
        have h1 : 2 * (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ)) * (M : ℝ) ≤
            12 * alg1CoverRadius n Wmax ε s * (Real.log (n : ℝ) + 3) := by
          have hℓpos : (0 : ℝ) < ((2 * β + 1 : ℕ) : ℝ) := by positivity
          calc 2 * (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ)) * (M : ℝ)
              ≤ 2 * (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ)) *
                (6 * ((2 * β + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3)) :=
                mul_le_mul_of_nonneg_left hM_le (by positivity)
            _ = 12 * alg1CoverRadius n Wmax ε s * (Real.log (n : ℝ) + 3) := by
                field_simp [hℓpos.ne']; ring
        have hlog_pos : 0 < Real.log (n : ℝ) + 3 := by
          have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1); linarith
        have h2 : 12 * alg1CoverRadius n Wmax ε s * (Real.log (n : ℝ) + 3) =
            ε' * (2 : ℝ) ^ s / 32 := by
          dsimp only [ε']; rw [alg1CoverRadius_eq]; field_simp [hlog_pos.ne']; ring
        have hε'0 : 0 < ε' := alg1EpsPrime_pos n Wmax hε0
        linarith [show ε' * (2 : ℝ) ^ s / 32 ≤ ε' * (2 : ℝ) ^ s / 16 by
          have : 0 ≤ ε' * (2 : ℝ) ^ s := by positivity
          linarith]
      obtain ⟨hinv_next, hHdist_step, huH_step, hHsize_step⟩ :=
        mpcScaleStep_invariant hn2 hu hW hε0 hε1 hs_le hinv_s (by positivity) hDcov_le hcov_s
      let A_s := (evalPrefix s (Fin.init ω)).1
      let Hc_s := (evalPrefix s (Fin.init ω)).2
      let out_s := (multiRunLDD (roundedIntWeight (weightOfAdj A_s)
        (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ))) M T).run
        (graphOfAdj A_s) (fun v t ↦ ω (Fin.last s) t v) (T * M)
      let H_s := mpcScaleHopsetAdj A_s out_s (2 * β + 1) (4 * β + 1) Wcap
      have hHsym_step : ∀ u v, H_s u v = H_s v u :=
        mpcScaleHopsetAdj_symm A_s out_s (2 * β + 1) (4 * β + 1) Wcap
      have hHdiag_step : ∀ u, H_s u u = 0 :=
        mpcScaleHopsetAdj_diag A_s out_s (2 * β + 1) (4 * β + 1) Wcap
      have hGcum : graphOfAdj (minAdj Hc_s H_s) = graphOfAdj Hc_s ⊔ graphOfAdj H_s :=
        graphOfAdj_minAdj hHsym_s hHsym_step
      have hwcum : ∀ ⦃a b : V⦄, (graphOfAdj Hc_s ⊔ graphOfAdj H_s).Adj a b →
          weightOfAdj (minAdj Hc_s H_s) s(a, b) =
            unionWeight (graphOfAdj Hc_s) (graphOfAdj H_s)
              (weightOfAdj Hc_s) (weightOfAdj H_s) s(a, b) :=
        weightOfAdj_minAdj_eq_unionWeight hHsym_s hHsym_step
      refine ⟨hinv_next, minAdj_symm hHsym_s hHsym_step, minAdj_diag hHdiag_s hHdiag_step,
        ?_, ?_, ?_, ?_⟩
      · funext u v
        change minAdj A_s H_s u v = minAdj (adjWeight G w) (minAdj Hc_s H_s) u v
        dsimp only [A_s]; rw [hAmin_s, minAdj_assoc]
      · intro a b hab
        change (graphOfAdj (minAdj Hc_s H_s)).Adj a b at hab
        rw [hGcum] at hab
        change 1 ≤ weightOfAdj (minAdj Hc_s H_s) s(a, b)
        rw [hwcum hab]
        rcases unionWeight_cases (graphOfAdj Hc_s) (graphOfAdj H_s)
            (weightOfAdj Hc_s) (weightOfAdj H_s) hab with ⟨h1, hEq⟩ | ⟨h2, hEq⟩
        · rw [hEq]; exact huH_s h1
        · rw [hEq]; exact huH_step h2
      · intro u v
        change graphDist G w u v ≤
          graphDist (graphOfAdj (minAdj Hc_s H_s)) (weightOfAdj (minAdj Hc_s H_s)) u v
        rw [hGcum, graphDist_eq_of_adj_eq hwcum]
        have hw1 : ∀ ⦃a b : V⦄, (graphOfAdj Hc_s).Adj a b → 0 ≤ weightOfAdj Hc_s s(a, b) :=
          fun _ _ h ↦ by linarith [huH_s h]
        have hw2 : ∀ ⦃a b : V⦄, (graphOfAdj H_s).Adj a b → 0 ≤ weightOfAdj H_s s(a, b) :=
          fun _ _ h ↦ by linarith [huH_step h]
        by_cases hr : (graphOfAdj Hc_s ⊔ graphOfAdj H_s).Reachable u v
        · have hwU : ∀ ⦃a b : V⦄, (graphOfAdj Hc_s ⊔ graphOfAdj H_s).Adj a b →
              0 ≤ unionWeight (graphOfAdj Hc_s) (graphOfAdj H_s)
                (weightOfAdj Hc_s) (weightOfAdj H_s) s(a, b) :=
            unionWeight_nonneg hw1 hw2
          obtain ⟨p, _, hp_eq⟩ := exists_isPath_eq_graphDist hwU hr
          rw [← hp_eq]
          have hwalk_ge : ∀ {x y : V} (p : (graphOfAdj Hc_s ⊔ graphOfAdj H_s).Walk x y),
              graphDist G w x y ≤ ENNReal.ofReal (SimpleGraph.walkLength
                (unionWeight (graphOfAdj Hc_s) (graphOfAdj H_s)
                  (weightOfAdj Hc_s) (weightOfAdj H_s)) p) := by
            have hwG0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ by linarith [hu h]
            intro x y p
            induction p with
            | nil => simp [graphDist_self]
            | cons hadj r ih =>
              rename_i x₀ y₀ z₀
              rw [SimpleGraph.walkLength_cons, ENNReal.ofReal_add (hwU hadj)
                (SimpleGraph.walkLength_nonneg _ hwU r)]
              have hedge_ge : graphDist G w x₀ y₀ ≤ ENNReal.ofReal
                  (unionWeight (graphOfAdj Hc_s) (graphOfAdj H_s)
                    (weightOfAdj Hc_s) (weightOfAdj H_s) s(x₀, y₀)) := by
                rcases unionWeight_cases (graphOfAdj Hc_s) (graphOfAdj H_s)
                    (weightOfAdj Hc_s) (weightOfAdj H_s) hadj with ⟨h1, hEq⟩ | ⟨h2, hEq⟩
                · rw [hEq]; exact (hHdist_s x₀ y₀).trans (graphDist_adj_le h1)
                · rw [hEq]; exact (hHdist_step x₀ y₀).trans (graphDist_adj_le h2)
              exact (graphDist_triangle hwG0 x₀ y₀ z₀).trans (add_le_add hedge_ge ih)
          exact hwalk_ge p
        · rw [graphDist_eq_top_of_not_reachable hr]; exact le_top
      · change (edgeCount (graphOfAdj (minAdj Hc_s H_s)) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * edgePerScale
        rw [hGcum]
        have hsup := edgeCount_sup_le (graphOfAdj Hc_s) (graphOfAdj H_s)
        have hcast : (edgeCount (graphOfAdj Hc_s ⊔ graphOfAdj H_s) : ℝ) ≤
            (edgeCount (graphOfAdj Hc_s) : ℝ) + (edgeCount (graphOfAdj H_s) : ℝ) := by
          exact_mod_cast hsup
        push_cast; linarith
  -- Per-scale failure probability `≤ n^{-c_s}` via `congest_limited_neighborhood_cover`!
  have hstep_bad : ∀ (s : ℕ), s < S →
      ∀ (prev : Fin s → Fin T → V → Fin (M + 1)), Good s prev →
        q.toOuterMeasure { cur | ¬ Good (s + 1) (Fin.snoc prev cur) } ≤
          ENNReal.ofReal ((n : ℝ)⁻¹ ^ c_s) := by
    intro s hs prev hgood_prev
    have hst := hGood_state s (Nat.le_of_lt hs) prev hgood_prev
    have hwA_pos : ∀ ⦃a b : V⦄, (graphOfAdj (evalPrefix s prev).1).Adj a b →
        0 < weightOfAdj (evalPrefix s prev).1 s(a, b) :=
      fun _ _ h ↦ by linarith [hst.1.2.2.2.2.1 h]
    have hcov_prob := congest_limited_neighborhood_cover hwA_pos hn2
      (ℓ := 2 * β + 1) (by omega) (W := alg1CoverRadius n Wmax ε s)
      (alg1CoverRadius_pos hn2 Wmax hε0 s) hcs1
    have hgood_sub : { cur | ¬ Good (s + 1) (Fin.snoc prev cur) } ⊆
        { cur | ¬ IsLimitedNeighborhoodCover (graphOfAdj (evalPrefix s prev).1)
            (weightOfAdj (evalPrefix s prev).1) (2 * β + 1)
            (alg1CoverRadius n Wmax ε s)
            (2 * (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ)) * (M : ℝ)) T
            (clustersOfMultiCenters
              ((multiRunLDD (roundedIntWeight (weightOfAdj (evalPrefix s prev).1)
                (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ))) M T).run
                (graphOfAdj (evalPrefix s prev).1) (fun v t ↦ cur t v) (T * M))) } := by
      intro cur hnot hcov_cur
      apply hnot
      intro m hm
      by_cases hms : m < s
      · have hpref : (fun i : Fin m ↦
            Fin.snoc (α := fun _ ↦ Fin T → V → Fin (M + 1)) prev cur
              ⟨i.val, lt_trans i.isLt hm⟩) =
            (fun i : Fin m ↦ prev ⟨i.val, lt_trans i.isLt hms⟩) := by
          funext i
          exact Fin.snoc_castSucc (α := fun _ ↦ Fin T → V → Fin (M + 1))
            cur prev ⟨i.val, lt_trans i.isLt hms⟩
        have hcur_m : Fin.snoc (α := fun _ ↦ Fin T → V → Fin (M + 1)) prev cur ⟨m, hm⟩ =
            prev ⟨m, hms⟩ :=
          Fin.snoc_castSucc (α := fun _ ↦ Fin T → V → Fin (M + 1)) cur prev ⟨m, hms⟩
        simpa only [hpref, hcur_m] using hgood_prev m hms
      · have hmeq : m = s := by omega
        subst hmeq
        have hpref : (fun i : Fin m ↦
            Fin.snoc (α := fun _ ↦ Fin T → V → Fin (M + 1)) prev cur
              ⟨i.val, lt_trans i.isLt hm⟩) = prev := by
          funext i
          exact Fin.snoc_castSucc (α := fun _ ↦ Fin T → V → Fin (M + 1)) cur prev i
        have hcur_m : Fin.snoc (α := fun _ ↦ Fin T → V → Fin (M + 1)) prev cur ⟨m, hm⟩ = cur :=
          Fin.snoc_last (α := fun _ ↦ Fin T → V → Fin (M + 1)) cur prev
        simpa only [hpref, hcur_m] using hcov_cur
    have hbad_real : (q.toOuterMeasure
        { cur | ¬ Good (s + 1) (Fin.snoc prev cur) }).toReal ≤ (n : ℝ)⁻¹ ^ c_s := by
      have hcompl := mpc_pmf_toOuterMeasure_toReal_add_compl q
        { cur | ¬ IsLimitedNeighborhoodCover (graphOfAdj (evalPrefix s prev).1)
            (weightOfAdj (evalPrefix s prev).1) (2 * β + 1)
            (alg1CoverRadius n Wmax ε s)
            (2 * (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ)) * (M : ℝ)) T
            (clustersOfMultiCenters
              ((multiRunLDD (roundedIntWeight (weightOfAdj (evalPrefix s prev).1)
                (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ))) M T).run
                (graphOfAdj (evalPrefix s prev).1) (fun v t ↦ cur t v) (T * M))) }
      have hcov_r : 1 - (n : ℝ)⁻¹ ^ c_s ≤
          (q.toOuterMeasure { cur | IsLimitedNeighborhoodCover
            (graphOfAdj (evalPrefix s prev).1) (weightOfAdj (evalPrefix s prev).1) (2 * β + 1)
            (alg1CoverRadius n Wmax ε s)
            (2 * (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ)) * (M : ℝ)) T
            (clustersOfMultiCenters
              ((multiRunLDD (roundedIntWeight (weightOfAdj (evalPrefix s prev).1)
                (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ))) M T).run
                (graphOfAdj (evalPrefix s prev).1) (fun v t ↦ cur t v) (T * M))) }).toReal :=
        hcov_prob.2.2.2
      have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono q hgood_sub
      have hcompl_eq : ({ cur : Fin T → V → Fin (M + 1) | ¬ IsLimitedNeighborhoodCover
            (graphOfAdj (evalPrefix s prev).1) (weightOfAdj (evalPrefix s prev).1) (2 * β + 1)
            (alg1CoverRadius n Wmax ε s)
            (2 * (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ)) * (M : ℝ)) T
            (clustersOfMultiCenters
              ((multiRunLDD (roundedIntWeight (weightOfAdj (evalPrefix s prev).1)
                (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ))) M T).run
                (graphOfAdj (evalPrefix s prev).1) (fun v t ↦ cur t v) (T * M))) } : Set _)ᶜ =
          { cur : Fin T → V → Fin (M + 1) | IsLimitedNeighborhoodCover
            (graphOfAdj (evalPrefix s prev).1) (weightOfAdj (evalPrefix s prev).1) (2 * β + 1)
            (alg1CoverRadius n Wmax ε s)
            (2 * (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ)) * (M : ℝ)) T
            (clustersOfMultiCenters
              ((multiRunLDD (roundedIntWeight (weightOfAdj (evalPrefix s prev).1)
                (alg1CoverRadius n Wmax ε s / ((2 * β + 1 : ℕ) : ℝ))) M T).run
                (graphOfAdj (evalPrefix s prev).1) (fun v t ↦ cur t v) (T * M))) } := by
        ext cur; simp
      rw [hcompl_eq] at hcompl
      linarith
    have hne_top : q.toOuterMeasure { cur | ¬ Good (s + 1) (Fin.snoc prev cur) } ≠ ⊤ := by
      have hle1 : q.toOuterMeasure { cur | ¬ Good (s + 1) (Fin.snoc prev cur) } ≤ 1 := by
        calc _ ≤ q.toOuterMeasure Set.univ := q.toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ]; exact q.tsum_coe
      exact (lt_of_le_of_lt hle1 ENNReal.one_lt_top).ne
    rw [← ENNReal.ofReal_toReal hne_top]
    exact ENNReal.ofReal_le_ofReal hbad_real
  -- Sequential union bound across `S` scales: `S * n^{-c_s} ≤ n⁻ᶜ`!
  have hbad_all : (μ.toOuterMeasure { ω | ¬ Good S ω }).toReal ≤ (n : ℝ)⁻¹ ^ c := by
    have hub := seqPMF_adaptive_union_bound q Good (ENNReal.ofReal ((n : ℝ)⁻¹ ^ c_s)) S
      (fun _ hm ↦ absurd hm (Nat.not_lt_zero _)) hstep_bad S le_rfl
    have hmul_eq : (S : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹ ^ c_s) =
        ENNReal.ofReal ((S : ℝ) * (n : ℝ)⁻¹ ^ c_s) := by
      rw [← ENNReal.ofReal_natCast S, ← ENNReal.ofReal_mul (Nat.cast_nonneg S)]
    rw [hmul_eq] at hub
    have htoReal : (μ.toOuterMeasure { ω | ¬ Good S ω }).toReal ≤
        (S : ℝ) * (n : ℝ)⁻¹ ^ c_s := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hub
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hS_le_pow : (S : ℝ) ≤ (n : ℝ) ^ (Nat.clog n S) := by
      exact_mod_cast Nat.le_pow_clog (show 1 < n by omega) S
    have hfin_bound : (S : ℝ) * (n : ℝ)⁻¹ ^ c_s ≤ (n : ℝ)⁻¹ ^ c := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hsplit : (n : ℝ)⁻¹ ^ c_s = (n : ℝ)⁻¹ ^ c * (n : ℝ)⁻¹ ^ (Nat.clog n S) := by
        dsimp only [c_s, S, Rmax]; rw [mpcScaleFailExp_eq, pow_add]
      rw [hsplit]
      calc (S : ℝ) * ((n : ℝ)⁻¹ ^ c * (n : ℝ)⁻¹ ^ Nat.clog n S)
          = (n : ℝ)⁻¹ ^ c * ((S : ℝ) * (n : ℝ)⁻¹ ^ Nat.clog n S) := by ring
        _ ≤ (n : ℝ)⁻¹ ^ c * ((n : ℝ) ^ Nat.clog n S * (n : ℝ)⁻¹ ^ Nat.clog n S) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hS_le_pow (by positivity)) (by positivity)
        _ = (n : ℝ)⁻¹ ^ c * 1 := by rw [← mul_pow, mul_inv_cancel₀ hn_pos.ne', one_pow]
        _ = (n : ℝ)⁻¹ ^ c := mul_one _
    exact htoReal.trans hfin_bound
  -- Derive full event from `Good S ω`.
  have hGood_imp : ({ ω | ¬ Good S ω } : Set _)ᶜ ⊆
      { ω |
        let res := evalPrefix S ω
        let H := graphOfAdj res.2
        let wH := weightOfAdj res.2
        IsHopset G w H wH β ε ∧
        IsUnitLowerBounded H wH ∧
        (edgeCount H : ℝ) ≤ ((S : ℕ) : ℝ) * edgePerScale ∧
        (∀ (κ : Fin S),
          let pref : Fin κ.val → Fin T → V → Fin (M + 1) :=
            fun i ↦ ω ⟨i.val, lt_trans i.isLt κ.isLt⟩
          let Aκ := (evalPrefix κ.val pref).1
          let Hcκ := (evalPrefix κ.val pref).2
          let Lκ := ((mpcSortedItems (graphOfAdj Aκ)).length + B - 1) / B
          let dκ := mpcTreeHeight B Lκ
          let ηκ := alg1CoverRadius n Wmax ε κ.val / ((2 * β + 1 : ℕ) : ℝ)
          let P₁ := mpcParallelCopy T (mpcTreeRelaxProto (graphOfAdj Aκ)
            (lddRelaxSpec (roundedIntWeight (weightOfAdj Aκ) ηκ) M)
            B (two_le_mpcBlockSize n γ) (by omega))
          let inp₁ := mpcCopyInput fun s ↦ mpcTreeInitInput (graphOfAdj Aκ) B fun v ↦
            some (⟨M - (ω κ s v).val, by omega⟩, v)
          let R₁ := M * (2 * dκ + 1)
          let outκ : V → Fin T → V := fun u s ↦ ((P₁.run inp₁ R₁ s u).map Prod.snd).getD u
          let Bset := bigCentersOf outκ
          let eB : Fin Bset.card ≃ Bset :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe Bset)).symm
          let P₃ := mpcParallelCopy Bset.card
            (mpcTreeRelaxProto (graphOfAdj Aκ) (bellmanFordRelaxSpec (weightOfAdj Aκ))
              B (two_le_mpcBlockSize n γ) (by omega))
          let inp₃ := mpcCopyInput fun j ↦ mpcTreeInitInput (graphOfAdj Aκ) B fun v ↦
            if v = (eB j).val then (0 : ℝ≥0∞) else ⊤
          let R₃ := (4 * β + 1) * (2 * dκ + 1)
          P₁.ValidMPC (4 * B) inp₁ R₁ ∧
          P₃.ValidMPC (4 * B) inp₃ R₃ ∧
          (edgeCount (graphOfAdj Hcκ) : ℝ) ≤ (κ.val : ℝ) * edgePerScale ∧
          (∀ t : Fin T,
            let Gt := mpcSmallSubgraph (graphOfAdj Aκ) outκ t
            let _ : DecidableRel Gt.Adj := Classical.decRel _
            let Lt := ((mpcSortedItems Gt).length + B - 1) / B
            let dt := mpcTreeHeight B Lt
            let P₂ := mpcParallelCopy (Nat.sqrt n)
              (mpcTreeRelaxProto Gt (bellmanFordRelaxSpec (weightOfAdj Aκ))
                B (two_le_mpcBlockSize n γ) (by omega))
            let inp₂ := mpcCopyInput fun i ↦ mpcTreeInitInput Gt B fun v ↦
              if v ∈ mpcSmallRankSet outκ t i then (0 : ℝ≥0∞) else ⊤
            let R₂ := (2 * β + 1) * (2 * dt + 1)
            P₂.ValidMPC (4 * B) inp₂ R₂ ∧
            ((R₁ + R₂ + R₃ : ℝ) ≤ 90 * ((2 * β + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3) / γ) ∧
            (MPCProtocol.totalMemory (T * mpcTreeMachines B Lκ) (4 * B) +
              T * MPCProtocol.totalMemory (Nat.sqrt n * mpcTreeMachines B Lt) (4 * B) +
              MPCProtocol.totalMemory (Bset.card * mpcTreeMachines B Lκ) (4 * B) ≤
              60 * T * Nat.sqrt n * (2 * (edgeCount G + edgeCount (graphOfAdj Hcκ)) + n +
                B)))) } := by
    intro ω hnot
    have hgoodS : Good S ω := by_contra hnot
    rcases hGood_state S le_rfl ω hgoodS with
      ⟨hinvS, hHsym, _, hAmin, huH, hHdist, hHsize⟩
    rcases hinvS with ⟨_, _, _, _, _, _, _, hstretchS⟩
    let H_cum := (evalPrefix S ω).2
    let A_S := (evalPrefix S ω).1
    let H := graphOfAdj H_cum
    let wH := weightOfAdj H_cum
    have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ by linarith [hu h]
    have hwH0 : ∀ ⦃a b : V⦄, H.Adj a b → 0 ≤ wH s(a, b) := fun _ _ h ↦ by linarith [huH h]
    have hG_A : graphOfAdj A_S = G ⊔ H := by
      dsimp only [A_S, H, H_cum]
      rw [hAmin, graphOfAdj_minAdj (adjWeight_comm G w) hHsym, graphOfAdj_adjWeight]
    have hw_adjG : ∀ ⦃a b : V⦄, G.Adj a b → weightOfAdj (adjWeight G w) s(a, b) = w s(a, b) := by
      intro a b hab
      rw [weightOfAdj_mk, adjWeight_comm G w b a, min_self, adjWeight_of_adj hab,
        ENNReal.toReal_ofReal (hw0 hab)]
    have hw_A : ∀ ⦃a b : V⦄, (G ⊔ H).Adj a b →
        weightOfAdj A_S s(a, b) = unionWeight G H w wH s(a, b) := by
      intro a b hab
      have hab' : (graphOfAdj (adjWeight G w) ⊔ H).Adj a b := by
        rw [graphOfAdj_adjWeight]; exact hab
      dsimp only [A_S, H, wH, H_cum] at hab' ⊢
      rw [hAmin, weightOfAdj_minAdj_eq_unionWeight (adjWeight_comm G w) hHsym hab']
      by_cases hG : G.Adj a b
      · by_cases hH : H.Adj a b
        · rw [unionWeight_of_adj_both _ _ _ _ (by rw [graphOfAdj_adjWeight]; exact hG) hH,
            unionWeight_of_adj_both G H w wH hG hH, hw_adjG hG]
        · rw [unionWeight_of_adj_left_only _ _ _ _ (by rw [graphOfAdj_adjWeight]; exact hG) hH,
            unionWeight_of_adj_left_only G H w wH hG hH, hw_adjG hG]
      · rcases hab with hG' | hH
        · exact absurd hG' hG
        · rw [unionWeight_of_adj_right_only _ _ _ _ (by rw [graphOfAdj_adjWeight]; exact hG) hH,
            unionWeight_of_adj_right_only G H w wH hG hH]
    have hisHopset : IsHopset G w H wH β ε := by
      refine ⟨fun _ _ h ↦ by linarith [huH h], fun u v ↦ ⟨?_, ?_⟩⟩
      · calc graphDist G w u v
            ≤ graphDist (G ⊔ H) (unionWeight G H w wH) u v :=
              graphDist_le_union_of_ge hw0 hwH0
                (fun a b h ↦ (hHdist a b).trans (graphDist_adj_le h)) u v
          _ ≤ hopDist (G ⊔ H) (unionWeight G H w wH) β u v :=
              graphDist_le_hopDist (G ⊔ H) (unionWeight G H w wH) β u v
      · by_cases hr : G.Reachable u v
        · obtain ⟨p, hp_path, hp_eq⟩ := exists_isPath_eq_graphDist hw0 hr
          have hp_len : p.length ≤ n := (hp_path.length_lt).le
          have hp_wt : SimpleGraph.walkLength w p ≤ (n : ℝ) * Wmax := by
            have hwl : ∀ {a b : V} (q : G.Walk a b),
                SimpleGraph.walkLength w q ≤ (q.length : ℝ) * Wmax := by
              intro a b q
              induction q with
              | nil => simp
              | cons hadj r ih =>
                rw [SimpleGraph.walkLength_cons, SimpleGraph.Walk.length_cons]
                push_cast; linarith [hWmax hadj]
            exact (hwl p).trans
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hp_len) (by linarith))
          have hd_le_2S : graphDist G w u v ≤ ENNReal.ofReal ((2 : ℝ) ^ S) := by
            rw [← hp_eq]
            refine ENNReal.ofReal_le_ofReal (hp_wt.trans ?_)
            have h1 : (n : ℝ) * Wmax ≤ (Nat.ceil ((n : ℝ) * Wmax) : ℝ) := Nat.le_ceil _
            have h2 : (Nat.ceil ((n : ℝ) * Wmax) : ℝ) ≤ (2 : ℝ) ^ Rmax := by
              exact_mod_cast Nat.le_pow_clog (b := 2) (by omega) (Nat.ceil ((n : ℝ) * Wmax))
            have h3 : (2 : ℝ) ^ Rmax ≤ (2 : ℝ) ^ S :=
              pow_le_pow_right₀ (by norm_num) (by dsimp only [S]; omega)
            exact h1.trans (h2.trans h3)
          have hst := hstretchS u v hd_le_2S
          rw [hG_A, hopDist_eq_of_adj_eq hw_A] at hst
          exact hst.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (alg1_compound_stretch n Wmax hε0 hε1)) _)
        · rw [graphDist_eq_top_of_not_reachable hr, ENNReal.mul_top]
          · exact le_top
          · exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    refine ⟨hisHopset, huH, hHsize, fun κ ↦ ?_⟩
    let pref : Fin κ.val → Fin T → V → Fin (M + 1) :=
      fun i ↦ ω ⟨i.val, lt_trans i.isLt κ.isLt⟩
    have hgood_κ : Good κ.val pref := fun m hm ↦ hgoodS m (lt_trans hm κ.isLt)
    rcases hGood_state κ.val κ.isLt.le pref hgood_κ with
      ⟨hinv_κ, hHsym_κ, _, hAmin_κ, _, _, hHsize_κ⟩
    have hwA_κ : ∀ ⦃a b : V⦄, (graphOfAdj (evalPrefix κ.val pref).1).Adj a b →
        0 < weightOfAdj (evalPrefix κ.val pref).1 s(a, b) :=
      fun _ _ h ↦ by linarith [hinv_κ.2.2.2.2.1 h]
    have hG_Aκ : graphOfAdj (evalPrefix κ.val pref).1 =
      G ⊔ graphOfAdj (evalPrefix κ.val pref).2 := by
      rw [hAmin_κ, graphOfAdj_minAdj (adjWeight_comm G w) hHsym_κ, graphOfAdj_adjWeight]
    have hedge_Aκ : edgeCount (graphOfAdj (evalPrefix κ.val pref).1) ≤
        edgeCount G + edgeCount (graphOfAdj (evalPrefix κ.val pref).2) := by
      rw [hG_Aκ]; exact edgeCount_sup_le G _
    have hproto := mpcScale_protocol_exact hn2 hwA_κ hβ1
      (alg1CoverRadius_pos hn2 Wmax hε0 κ.val) hγ0 hγ1 (ω κ)
    rcases hproto with ⟨_, hv1, hv3, _, _, hper_t⟩
    refine ⟨hv1, hv3, hHsize_κ, fun t ↦ ?_⟩
    rcases hper_t t with ⟨hv2, hR_t, hmem_t, _⟩
    exact ⟨hv2, hR_t, hmem_t.trans (by gcongr)⟩
  have hcompl := mpc_pmf_toOuterMeasure_toReal_add_compl μ { ω | ¬ Good S ω }
  have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hGood_imp
  linarith

/-- **Section 6 End-to-End MPC `(1 + ε)`-MSSP Theorem (`main.tex:122-124, 315-317`)**:
After running the sublinear-memory MPC hopset preprocessing (`mpc_hopset_construction`, with
per-machine memory `O(n^γ)` and per-scale round complexity `O((β / γ) log n)`), with probability
at least `1 - n⁻ᶜ` the resulting hopset `(H, wH)` has size `Õ(n^{3/2})` and supports arbitrary
`(1 + ε)`-approximate multi-source shortest-path queries from any `k_src` sources
`src : Fin k_src → V` via `k_src` parallel copies of
`mpcTreeRelaxProto (G ⊔ H) (bellmanFordRelaxSpec (unionWeight G H w wH)) B` in
`≤ 10 * β / γ` (`= O(log² n / (γ ε))` for polynomial weights) MPC rounds, satisfying
`ValidMPC (4 * B)` with total query memory
`≤ 12 * k_src * (2 * (edgeCount G + edgeCount H) + n + B)`. -/
theorem mpc_mssp_end_to_end {V : Type u} [Fintype V] [LinearOrder V]
    (hn2 : 2 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    {Wmax : ℝ} (hu : IsUnitLowerBounded G w) (hW : 1 ≤ Wmax)
    (hWmax : ∀ ⦃a b : V⦄, G.Adj a b → w s(a, b) ≤ Wmax)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {c : ℕ} (hc : 1 ≤ c) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let n := Fintype.card V
    let Rmax := alg1ScaleCount n Wmax
    let S := Rmax + 1
    let T := mpcLddT n Wmax c
    let β := mpcHopBound n Wmax ε
    let B := mpcBlockSize n γ
    let μ := mpcHopsetPMF V Wmax ε c
    ((4 * B : ℝ) ≤ 4 * (n : ℝ) ^ γ + 8) ∧
    (μ.toOuterMeasure
      { ω |
        let res := mpcEvalPrefix G w Wmax ε c S ω
        let H := graphOfAdj res.2
        let _ : DecidableRel H.Adj := Classical.decRel _
        let wH := weightOfAdj res.2
        (edgeCount H : ℝ) ≤ ((S : ℕ) : ℝ) *
          ((T : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) + (T : ℝ) * (n : ℝ) + 9 * (T : ℝ) ^ 2 * (n : ℝ)) ∧
        ∀ (k_src : ℕ) (src : Fin k_src → V),
          let G' := G ⊔ H
          let w' := unionWeight G H w wH
          let L := ((mpcSortedItems G').length + B - 1) / B
          let d := mpcTreeHeight B L
          let P := mpcParallelCopy k_src
            (mpcTreeRelaxProto G' (bellmanFordRelaxSpec w') B (two_le_mpcBlockSize n γ) (by omega))
          let inp := mpcCopyInput fun i ↦ mpcTreeInitInput G' B fun v ↦
            if v = src i then (0 : ℝ≥0∞) else ⊤
          let R := β * (2 * d + 1)
          P.ValidMPC (4 * B) inp R ∧
          (MPCProtocol.totalMemory (k_src * mpcTreeMachines B L) (4 * B) ≤
            12 * k_src * (2 * (edgeCount G + edgeCount H) + n + B)) ∧
          ((R : ℝ) ≤ 10 * (β : ℝ) / γ) ∧
          (∀ (i : Fin k_src) (u : V),
            graphDist G w u (src i) ≤ P.run inp R i u ∧
            P.run inp R i u ≤ ENNReal.ofReal (1 + ε) * graphDist G w u (src i)) }).toReal ≥
      1 - (n : ℝ)⁻¹ ^ c := by
  intro n Rmax S T β B μ
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ by linarith [hu h]
  obtain ⟨hS, hprob⟩ := mpc_hopset_construction hn2 G w hu hW hWmax hε0 hε1 hc hγ0 hγ1
  refine ⟨hS, hprob.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun ω hω ↦ ?_)⟩
  rcases hω with ⟨hhop, huH, hsize, _⟩
  let _ : DecidableRel (graphOfAdj (mpcEvalPrefix G w Wmax ε c S ω).2).Adj := Classical.decRel _
  refine ⟨hsize, fun k_src src ↦ ?_⟩
  have hwH0 : ∀ ⦃a b : V⦄, (graphOfAdj (mpcEvalPrefix G w Wmax ε c S ω).2).Adj a b →
      0 ≤ weightOfAdj (mpcEvalPrefix G w Wmax ε c S ω).2 s(a, b) :=
    fun _ _ h ↦ by linarith [huH h]
  have hm := mpc_mssp hw0 hwH0 hn2 hhop hγ0 hγ1 src
  exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩

end Papers.arxiv_1911_07154

end

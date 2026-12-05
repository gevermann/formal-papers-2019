module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Nickerl, "The Minimum Tollbooth
   Problem in Atomic Network Congestion Games with Unsplittable Flows", arXiv:1906.09865,
   https://arxiv.org/abs/1906.09865. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import Papers.arxiv_1906_09865.SeriesParallelAlgo
import Mathlib.Tactic.Linarith

/-!
# Section 4: Series-Parallel State-Implementation MINTB and Reduction from SAT

This module defines the decision problem `SeriesParallelStateMINTB` corresponding to Section 4 /
Theorem 2 of Nickerl (2019) (`main.tex:630-632`) — deciding whether a given strategy profile `S`
in a symmetric atomic network congestion game on a simple two-terminal series-parallel graph can
be implemented as a pure Nash equilibrium with at most `k` tollbooths — and constructs a
polynomial-time reduction `satToSPStateMINTB : CNF ℕ → SeriesParallelStateMINTBInstance` from
`SAT`.

Together with `SeriesParallelGraph.lean`, `SeriesParallelCongestion.lean`,
`SeriesParallelEquiv.lean`, and `SeriesParallelHardness.lean`, this establishes that
`SeriesParallelStateMINTB` is `NP`-hard, proving that the polynomial-time claim of Theorem 2
(`main.tex:630-632`) is irreparably false unless `P = NP`.

## Main definitions

* `Papers.arxiv_1906_09865.SeriesParallelStateMINTBInstance`, `encSPStateMINTB`,
  `SeriesParallelStateMINTB`
* `Papers.arxiv_1906_09865.satSPGame`, `satSPStatePaths`, `satToSPStateMINTB`

## Main results

* `Papers.arxiv_1906_09865.spYesInstance_mem`
* `Papers.arxiv_1906_09865.spNoInstance_not_mem`
* `Papers.arxiv_1906_09865.stripTautologies_satisfiable_iff`
-/

public section

namespace Papers.arxiv_1906_09865

open Cslib.Complexity Cslib.GameTheory Cslib.Logic.PL Turing.MultiTapeTM

private local instance instDecidableRelEncodedAdjSP (g : EncodedNetworkGame) :
    DecidableRel g.toSimpleGraph.Adj :=
  fun _ _ => decidable_of_iff' _ EncodedNetworkGame.toSimpleGraph_adj

/-! ### Decision Problem: State Implementation on Series-Parallel Networks -/

/-- An instance of the Minimum Tollbooth State-Implementation problem on a symmetric two-terminal
series-parallel atomic network congestion game (`main.tex:531-632`). -/
@[ext]
structure SeriesParallelStateMINTBInstance where
  /-- Encoded atomic network congestion game. -/
  game : EncodedNetworkGame
  /-- Global source terminal `s`. -/
  source : ℕ
  /-- Global sink terminal `t`. -/
  sink : ℕ
  /-- Vertex-support lists specifying each player's fixed simple path in the target state `S`. -/
  statePaths : List (List ℕ)
  /-- Budget `k` on the number of tolled edges. -/
  budget : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `SeriesParallelStateMINTBInstance`. -/
@[expose] def encSPStateMINTB : SeriesParallelStateMINTBInstance ↪ List Bool :=
  ⟨fun x =>
    encPair encEncodedNetworkGame
      (encPair (encPair encNat encNat) (encPair (encList (encList encNat)) encNat))
      (x.game, ((x.source, x.sink), (x.statePaths, x.budget))),
   fun x y h => by
    have h' := (encPair encEncodedNetworkGame
      (encPair (encPair encNat encNat) (encPair (encList (encList encNat)) encNat))).injective h
    cases x; cases y; simp_all⟩

theorem computableInPolyTime_spStateMINTB_mk {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → EncodedNetworkGame} {s t b : γ → ℕ} {sp : γ → List (List ℕ)}
    (hg : ComputableInPolyTime g encIn encEncodedNetworkGame)
    (hs : ComputableInPolyTime s encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hsp : ComputableInPolyTime sp encIn (encList (encList encNat)))
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun a => (⟨g a, s a, t a, sp a, b a⟩ : SeriesParallelStateMINTBInstance))
      encIn encSPStateMINTB :=
  (hg.prod ((hs.prod ht).prod (hsp.prod hb))).of_enc_eq fun _ => rfl

/-- The decision language for Theorem 2 (`main.tex:630-632`): symmetric atomic network congestion
games on simple two-terminal series-parallel graphs with a fixed state `S` implementable as a pure
Nash equilibrium using at most `budget` tollbooths. -/
@[expose] def SeriesParallelStateMINTB : Set SeriesParallelStateMINTBInstance :=
  { x | ∃ (hwf : x.game.WellFormed)
      (hs : x.source < x.game.numVertices) (ht : x.sink < x.game.numVertices),
      IsTwoTerminalSeriesParallel x.game.toSimpleGraph ⟨x.source, hs⟩ ⟨x.sink, ht⟩ ∧
      (∀ i : Fin x.game.players.length, x.game.players[i] = (x.source, x.sink)) ∧
      ∃ S : (x.game.toGame hwf).State,
        x.statePaths.length = x.game.players.length ∧
        (∀ i : Fin x.game.players.length,
          (S i).1.support.map Fin.val = x.statePaths.getD i.1 []) ∧
        ∃ θ : TollVector (Fin x.game.numVertices),
          (x.game.toGame hwf).ImplementsState θ S ∧
          (x.game.toGame hwf).tolledCount θ ≤ x.budget }

/-! ### Trivial YES and NO Instances for Degenerate Formulas -/

/-- 2-vertex `K_2` single-player game with 0-latency edge `{0, 1}`. -/
@[expose] def spYesGame : EncodedNetworkGame where
  numVertices := 2
  edges := [⟨0, 1, EncodedLatency.const 0⟩]
  players := [(0, 1)]

/-- Constant YES-instance of `SeriesParallelStateMINTB` (`budget = 0`). -/
@[expose] def spYesInstance : SeriesParallelStateMINTBInstance where
  game := spYesGame
  source := 0
  sink := 1
  statePaths := [[0, 1]]
  budget := 0

/-- 3-vertex `K_3` single-player game where `{0, 1}` costs `10` and `0 - 2 - 1` costs `0`. -/
@[expose] def spNoGame : EncodedNetworkGame where
  numVertices := 3
  edges :=
    [ ⟨0, 1, EncodedLatency.const 10⟩,
      ⟨0, 2, EncodedLatency.const 0⟩,
      ⟨2, 1, EncodedLatency.const 0⟩ ]
  players := [(0, 1)]

/-- Constant NO-instance of `SeriesParallelStateMINTB` (`budget = 0`, requires `≥ 1` toll). -/
@[expose] def spNoInstance : SeriesParallelStateMINTBInstance where
  game := spNoGame
  source := 0
  sink := 1
  statePaths := [[0, 1]]
  budget := 0

theorem spYesInstance_mem : spYesInstance ∈ SeriesParallelStateMINTB := by
  dsimp only [SeriesParallelStateMINTB, spYesInstance]
  have hwf : spYesGame.WellFormed := by
    intro i; fin_cases i
    exact ⟨by decide, by decide,
      SimpleGraph.Adj.reachable
        (by decide : spYesGame.toSimpleGraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩)⟩
  have hsp : IsTwoTerminalSeriesParallel spYesGame.toSimpleGraph
      ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    let e : spYesGame.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2) :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide }
    exact IsTwoTerminalSeriesParallel.edge (by decide) e
  have hadj01 : spYesGame.toSimpleGraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
  refine ⟨hwf, by decide, by decide, hsp, ?_, ?_⟩
  · intro i; fin_cases i; rfl
  · let Γ := spYesGame.toGame hwf
    let S : Γ.State := fun i =>
      pathCast (G := spYesGame.toSimpleGraph)
        (by fin_cases i; rfl) (by fin_cases i; rfl) (edgePath hadj01)
    refine ⟨S, rfl, ?_, TollVector.zero _, ?_, ?_⟩
    · intro i
      exact (congrArg (List.map Fin.val) (pathCast_support _ _ (edgePath hadj01))).trans (by
        have hi : i = ⟨0, by decide⟩ :=
          Fin.ext (by have := i.2; change i.1 < 1 at this; change i.1 = 0; omega)
        subst hi; rfl)
    · change Γ.ImplementsState (TollVector.zero _) S
      rw [implementsState_iff]
      intro i p'
      have hi : i = ⟨0, by decide⟩ :=
        Fin.ext (by have := i.2; change i.1 < 1 at this; change i.1 = 0; omega)
      subst hi
      have hcur : (Γ.withTolls (TollVector.zero _)).playerCost ⟨0, by decide⟩ S = 0 := by
        rw [AtomicNetworkCongestionGame.withTolls_playerCost]
        have he : Γ.pathEdges (S ⟨0, by decide⟩) =
            {s((⟨0, by decide⟩ : Fin spYesGame.numVertices), ⟨1, by decide⟩)} := by
          dsimp only [S]; rw [toGame_pathEdges_pathCast]
          change ([s((⟨0, by decide⟩ : Fin spYesGame.numVertices), ⟨1, by decide⟩)] :
            List _).toFinset = _
          ext e; simp
        rw [he, Finset.sum_singleton]
        change ((spYesGame.lookupLatency s(⟨0, by decide⟩, ⟨1, by decide⟩)).eval _ : ℝ) + 0 = 0
        have hl : spYesGame.lookupLatency s(⟨0, by decide⟩, ⟨1, by decide⟩) =
            EncodedLatency.const 0 := by
          rw [EncodedNetworkGame.lookupLatency_mk]; simp [spYesGame]
        rw [hl]; norm_num
      rw [hcur, AtomicNetworkCongestionGame.playerCost_eq]
      exact Finset.sum_nonneg fun e _ => (Γ.withTolls (TollVector.zero _)).latency_nonneg e _
    · change Γ.tolledCount (TollVector.zero _) ≤ 0
      rw [Γ.tolledCount_eq_card]
      have hempty : Γ.tolledEdges (TollVector.zero _) = ∅ := by
        ext e; simp [Γ.mem_tolledEdges_iff, TollVector.zero_toll]
      rw [hempty, Finset.card_empty]

theorem spNoInstance_not_mem : spNoInstance ∉ SeriesParallelStateMINTB := by
  intro hmem
  dsimp only [SeriesParallelStateMINTB, spNoInstance] at hmem
  rcases hmem with ⟨hwf, _, _, _, _, S, _, hpaths, θ, himp, hbudget⟩
  let Γ := spNoGame.toGame hwf
  have hzero : ∀ e : Fin spNoGame.numVertices × Fin spNoGame.numVertices,
      spNoGame.toSimpleGraph.Adj e.1 e.2 → θ.toll s(e.1, e.2) = 0 := by
    intro ⟨a, b⟩ hadj
    by_contra hne
    have hpos : 0 < θ.toll s(a, b) := lt_of_le_of_ne (θ.nonneg _) (Ne.symm hne)
    have hmem : s(a, b) ∈ Γ.tolledEdges θ := (Γ.mem_tolledEdges_iff).2 ⟨hadj, hpos⟩
    have hcard : 1 ≤ (Γ.tolledEdges θ).card := Finset.card_pos.2 ⟨_, hmem⟩
    change Γ.tolledCount θ ≤ 0 at hbudget
    rw [Γ.tolledCount_eq_card] at hbudget
    omega
  have hp0_sup : (S ⟨0, by decide⟩).1.support.map Fin.val = [0, 1] := hpaths ⟨0, by decide⟩
  have he01_mem : s(⟨0, by decide⟩, ⟨1, by decide⟩) ∈ Γ.pathEdges (S ⟨0, by decide⟩) := by
    rw [AtomicNetworkCongestionGame.mem_pathEdges_iff]
    have hne : (⟨0, by decide⟩ : Fin spNoGame.numVertices) ≠ ⟨1, by decide⟩ := by decide
    let pc := pathCast (show Γ.source ⟨0, by decide⟩ = ⟨0, by decide⟩ from rfl)
      (show Γ.sink ⟨0, by decide⟩ = ⟨1, by decide⟩ from rfl) (S ⟨0, by decide⟩)
    obtain ⟨b, hadj, w1, hw_eq, _⟩ := path_ne_cases hne pc
    have hsup_eq : pc.1.support = (S ⟨0, by decide⟩).1.support := pathCast_support _ _ _
    rw [← hsup_eq, hw_eq, SimpleGraph.Walk.support_cons, List.map_cons] at hp0_sup
    have hb_eq : b = ⟨1, by decide⟩ := by
      cases w1 with
      | nil => rfl
      | cons _ w2 =>
        simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.cons.injEq] at hp0_sup
        have hlen := congrArg List.length hp0_sup.2.2
        simp at hlen
    subst hb_eq
    have hedges : pc.1.edges = (S ⟨0, by decide⟩).1.edges := pathCast_edges _ _ _
    rw [← hedges, hw_eq]
    exact List.mem_cons_self
  have hcur_ge10 : 10 ≤ (Γ.withTolls θ).playerCost ⟨0, by decide⟩ S := by
    have hle := latency_le_playerCost_of_mem (Γ.withTolls θ) S ⟨0, by decide⟩ he01_mem
    have hlat : ∀ k : ℕ, Γ.latency s(⟨0, by decide⟩, ⟨1, by decide⟩) k = 10 := fun k => by
      change ((spNoGame.lookupLatency s(⟨0, by decide⟩, ⟨1, by decide⟩)).eval k : ℝ) = 10
      have hl : spNoGame.lookupLatency s(⟨0, by decide⟩, ⟨1, by decide⟩) =
          EncodedLatency.const 10 := by
        rw [EncodedNetworkGame.lookupLatency_mk]; simp [spNoGame]
      rw [hl]; norm_num
    have ht := θ.nonneg s(⟨0, by decide⟩, ⟨1, by decide⟩)
    change Γ.latency s(⟨0, by decide⟩, ⟨1, by decide⟩) _ +
      θ.toll s(⟨0, by decide⟩, ⟨1, by decide⟩) ≤ _ at hle
    rw [hlat] at hle
    linarith
  have h01ne : (⟨0, by decide⟩ : Fin spNoGame.numVertices) ≠ ⟨1, by decide⟩ := by decide
  let pdev : Γ.Path ⟨0, by decide⟩ :=
    pathCast (G := spNoGame.toSimpleGraph) rfl rfl
      (twoEdgePath (by decide : spNoGame.toSimpleGraph.Adj ⟨0, by decide⟩ ⟨2, by decide⟩)
        (by decide : spNoGame.toSimpleGraph.Adj ⟨2, by decide⟩ ⟨1, by decide⟩) h01ne)
  have hnash := (implementsState_iff Γ θ S).1 himp ⟨0, by decide⟩ pdev
  have hdev_eq0 : (Γ.withTolls θ).playerCost ⟨0, by decide⟩
      (Function.update S ⟨0, by decide⟩ pdev) = 0 := by
    rw [withTolls_playerCost_update]
    have hed : Γ.pathEdges pdev =
        {s((⟨0, by decide⟩ : Fin spNoGame.numVertices), ⟨2, by decide⟩),
         s((⟨2, by decide⟩ : Fin spNoGame.numVertices), ⟨1, by decide⟩)} := by
      dsimp only [pdev]; rw [toGame_pathEdges_pathCast]
      change ([s((⟨0, by decide⟩ : Fin spNoGame.numVertices), ⟨2, by decide⟩),
        s((⟨2, by decide⟩ : Fin spNoGame.numVertices), ⟨1, by decide⟩)] : List _).toFinset = _
      ext e; simp
    rw [hed, Finset.sum_pair (by decide)]
    have hl1 : ∀ k : ℕ, Γ.latency s(⟨0, by decide⟩, ⟨2, by decide⟩) k = 0 := fun k => by
      change ((spNoGame.lookupLatency s(⟨0, by decide⟩, ⟨2, by decide⟩)).eval k : ℝ) = 0
      have hl : spNoGame.lookupLatency s(⟨0, by decide⟩, ⟨2, by decide⟩) =
          EncodedLatency.const 0 := by
        rw [EncodedNetworkGame.lookupLatency_mk]; simp [spNoGame]
      rw [hl]; norm_num
    have hl2 : ∀ k : ℕ, Γ.latency s(⟨2, by decide⟩, ⟨1, by decide⟩) k = 0 := fun k => by
      change ((spNoGame.lookupLatency s(⟨2, by decide⟩, ⟨1, by decide⟩)).eval k : ℝ) = 0
      have hl : spNoGame.lookupLatency s(⟨2, by decide⟩, ⟨1, by decide⟩) =
          EncodedLatency.const 0 := by
        rw [EncodedNetworkGame.lookupLatency_mk]; simp [spNoGame]
      rw [hl]; norm_num
    have ht1 : θ.toll s(⟨0, by decide⟩, ⟨2, by decide⟩) = 0 :=
      hzero (⟨0, by decide⟩, ⟨2, by decide⟩) (by decide)
    have ht2 : θ.toll s(⟨2, by decide⟩, ⟨1, by decide⟩) = 0 :=
      hzero (⟨2, by decide⟩, ⟨1, by decide⟩) (by decide)
    change (Γ.latency _ _ + θ.toll _) + (Γ.latency _ _ + θ.toll _) = 0
    rw [hl1, hl2, ht1, ht2]; norm_num
  linarith

/-! ### Formula Preprocessing Helpers -/

/-- Whether clause `c` is a tautology (contains both `(v, true)` and `(v, false)`). -/
@[expose] def isTautClause (c : Clause ℕ) : Bool :=
  c.any fun l => c.any fun l' => l.1 == l'.1 && l.2 != l'.2

/-- Strip tautological clauses from a CNF formula. -/
@[expose] def stripTautologies (φ : CNF ℕ) : CNF ℕ :=
  φ.filter fun c => !isTautClause c

/-- Whether variable `v` appears positively `(v, true)` in clause `c`. -/
@[expose] def clauseHasPos (c : Clause ℕ) (v : ℕ) : Bool :=
  c.any fun l => l.1 == v && l.2 == true

/-- Whether variable `v` appears negatively `(v, false)` in clause `c`. -/
@[expose] def clauseHasNeg (c : Clause ℕ) (v : ℕ) : Bool :=
  c.any fun l => l.1 == v && l.2 == false

/-- Number of distinct variables from `vars` occurring in clause `c`. -/
@[expose] def clauseEffLen (vars : List ℕ) (c : Clause ℕ) : ℕ :=
  (vars.filter fun v => clauseHasPos c v || clauseHasNeg c v).length

theorem clauseHasPos_eq_true_iff (c : Clause ℕ) (v : ℕ) :
    clauseHasPos c v = true ↔ (v, true) ∈ c := by
  simp only [clauseHasPos, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨v', b'⟩, hmem, rfl, rfl⟩; exact hmem
  · intro h; exact ⟨(v, true), h, rfl, rfl⟩

theorem clauseHasNeg_eq_true_iff (c : Clause ℕ) (v : ℕ) :
    clauseHasNeg c v = true ↔ (v, false) ∈ c := by
  simp only [clauseHasNeg, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨v', b'⟩, hmem, rfl, rfl⟩; exact hmem
  · intro h; exact ⟨(v, false), h, rfl, rfl⟩

theorem clause_eval_of_isTautClause {c : Clause ℕ} (ht : isTautClause c = true) (σ : ℕ → Bool) :
    c.eval σ = true := by
  simp only [isTautClause, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht
  obtain ⟨⟨v, b⟩, h1, ⟨v', b'⟩, h2, hveq, hbne⟩ := ht
  subst hveq
  rw [Clause.eval_eq_true_iff]
  cases hb : σ v <;> cases b <;> cases b'
  · exact ⟨(v, false), h1, hb⟩
  · exact ⟨(v, false), h1, hb⟩
  · exact ⟨(v, false), h2, hb⟩
  · exact absurd rfl hbne
  · exact absurd rfl hbne
  · exact ⟨(v, true), h2, hb⟩
  · exact ⟨(v, true), h1, hb⟩
  · exact ⟨(v, true), h1, hb⟩

theorem not_both_pos_neg_of_not_taut {c : Clause ℕ} (hnt : isTautClause c = false) (v : ℕ) :
    ¬ (clauseHasPos c v = true ∧ clauseHasNeg c v = true) := by
  rintro ⟨hp, hn⟩
  rw [clauseHasPos_eq_true_iff] at hp
  rw [clauseHasNeg_eq_true_iff] at hn
  have ht : isTautClause c = true := by
    simp only [isTautClause, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    exact ⟨(v, true), hp, (v, false), hn, rfl, by simp⟩
  rw [ht] at hnt; exact Bool.noConfusion hnt

theorem stripTautologies_satisfiable_iff (φ : CNF ℕ) :
    (stripTautologies φ).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    rw [CNF.eval_eq_true_iff] at hσ ⊢
    intro c hc
    by_cases ht : isTautClause c = true
    · exact clause_eval_of_isTautClause ht σ
    · have hnt : isTautClause c = false := Bool.eq_false_iff.2 ht
      exact hσ c (List.mem_filter.2 ⟨hc, by simp [hnt]⟩)
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    rw [CNF.eval_eq_true_iff] at hσ ⊢
    intro c hc
    exact hσ c (List.mem_filter.1 hc).1

/-! ### Series-Parallel Gadget Graph `satSPGame` -/

/-- Total vertex count `m + 4 + 5 * n` of the series-parallel gadget graph. -/
abbrev spNumVertices (m n : ℕ) : ℕ := m + 4 + 5 * n

/-- Global source terminal `s = 0`. -/
abbrev spVS : ℕ := 0

/-- Midpoint `vD k = 1 + k` of the `k`-th parallel path in entry block `D` (`0 ≤ k ≤ m`). -/
abbrev spVD (k : ℕ) : ℕ := 1 + k

/-- Spine vertex `u_i = m + 2 + 5 * i` (`0 ≤ i ≤ n`; `u_n = t`). -/
abbrev spVU (m i : ℕ) : ℕ := m + 2 + 5 * i

/-- Mid-block vertex `w_i = m + 2 + 5 * i + 1` separating `A_i` and `B_i`. -/
abbrev spVW (m i : ℕ) : ℕ := m + 2 + 5 * i + 1

/-- Midpoint `α_i = m + 2 + 5 * i + 2` of the threshold parallel path in `A_i`. -/
abbrev spVAlpha (m i : ℕ) : ℕ := m + 2 + 5 * i + 2

/-- Midpoint `β_i = m + 2 + 5 * i + 3` of the threshold parallel path in `B_i`. -/
abbrev spVBeta (m i : ℕ) : ℕ := m + 2 + 5 * i + 3

/-- Midpoint `γ_i = m + 2 + 5 * i + 4` of the unit-cost bypass `V_i` across block `X_i`. -/
abbrev spVGamma (m i : ℕ) : ℕ := m + 2 + 5 * i + 4

/-- Global sink terminal `t = u_n = m + 2 + 5 * n`. -/
abbrev spVT (m n : ℕ) : ℕ := m + 2 + 5 * n

/-- Midpoint `ζ = m + 3 + 5 * n` of the global `n`-cost bypass `Z` from `s` to `t`. -/
abbrev spVZ (m n : ℕ) : ℕ := m + 3 + 5 * n

/-- Overflow penalty `M = n + 10`. -/
abbrev spBigM (n : ℕ) : ℕ := n + 10

/-- Exact load of `α_i` under the target state `S`: `(n - 1)` witness players plus all clause
players not containing `(vars[i], false)`. -/
@[expose] def spCapAlpha (n : ℕ) (ψ : CNF ℕ) (v : ℕ) : ℕ :=
  (n - 1) + (ψ.filter fun c => !clauseHasNeg c v).length

/-- Exact load of `β_i` under the target state `S`: `(n - 1)` witness players plus all clause
players not containing `(vars[i], true)`. -/
@[expose] def spCapBeta (n : ℕ) (ψ : CNF ℕ) (v : ℕ) : ℕ :=
  (n - 1) + (ψ.filter fun c => !clauseHasPos c v).length

/-- Edges of the entry block `D` (`m + 1` parallel 2-edge paths between `s` and `u_0`). -/
@[expose] def spDEdges (vars : List ℕ) (ψ : CNF ℕ) : List EncodedEdge :=
  let n := vars.length
  let m := ψ.length
  let M := spBigM n
  [ ⟨spVS, spVD 0, EncodedLatency.threshold 0 n M⟩,
    ⟨spVD 0, spVU m 0, EncodedLatency.const 0⟩ ] ++
  (List.range m).flatMap fun j =>
    let c := ψ.getD j []
    let baseCost := n + 1 - clauseEffLen vars c
    [ ⟨spVS, spVD (j + 1), EncodedLatency.threshold baseCost 1 M⟩,
      ⟨spVD (j + 1), spVU m 0, EncodedLatency.const 0⟩ ]

/-- Edges of variable block `X_i` (`u_i → u_{i+1}`). -/
@[expose] def spBlockEdges (vars : List ℕ) (ψ : CNF ℕ) (i : ℕ) : List EncodedEdge :=
  let n := vars.length
  let m := ψ.length
  let M := spBigM n
  let v := vars.getD i 0
  let cA := spCapAlpha n ψ v
  let cB := spCapBeta n ψ v
  [ ⟨spVU m i, spVW m i, EncodedLatency.const 0⟩,
    ⟨spVU m i, spVAlpha m i, EncodedLatency.threshold 0 cA M⟩,
    ⟨spVAlpha m i, spVW m i, EncodedLatency.const 0⟩,
    ⟨spVW m i, spVU m (i + 1), EncodedLatency.const 0⟩,
    ⟨spVW m i, spVBeta m i, EncodedLatency.threshold 0 cB M⟩,
    ⟨spVBeta m i, spVU m (i + 1), EncodedLatency.const 0⟩,
    ⟨spVU m i, spVGamma m i, EncodedLatency.const 1⟩,
    ⟨spVGamma m i, spVU m (i + 1), EncodedLatency.const 0⟩ ]

/-- Full encoded network congestion game constructed from `(vars, ψ)`. -/
abbrev satSPGame (vars : List ℕ) (ψ : CNF ℕ) : EncodedNetworkGame where
  numVertices := spNumVertices ψ.length vars.length
  edges :=
    [ ⟨spVS, spVZ ψ.length vars.length, EncodedLatency.const vars.length⟩,
      ⟨spVZ ψ.length vars.length, spVT ψ.length vars.length, EncodedLatency.const 0⟩ ] ++
    spDEdges vars ψ ++
    (List.range vars.length).flatMap (spBlockEdges vars ψ)
  players := List.replicate (vars.length + ψ.length) (spVS, spVT ψ.length vars.length)

/-- Vertex-support tail of witness player `p_k` inside block `X_i` (omitting `u_i`). -/
@[expose] def spWitnessBlockPath (m k i : ℕ) : List ℕ :=
  if i = k then
    [spVGamma m i, spVU m (i + 1)]
  else
    [spVAlpha m i, spVW m i, spVBeta m i, spVU m (i + 1)]

/-- Vertex-support tail of clause player `q_j` inside block `X_i` (omitting `u_i`). -/
@[expose] def spClauseBlockPath (vars : List ℕ) (m : ℕ) (c : Clause ℕ) (i : ℕ) : List ℕ :=
  let v := vars.getD i 0
  let segA := if clauseHasNeg c v then [spVW m i] else [spVAlpha m i, spVW m i]
  let segB := if clauseHasPos c v then [spVU m (i + 1)] else [spVBeta m i, spVU m (i + 1)]
  segA ++ segB

/-- Complete vertex-support list for every player in `satSPGame vars ψ`. -/
@[expose] def satSPStatePaths (vars : List ℕ) (ψ : CNF ℕ) : List (List ℕ) :=
  let n := vars.length
  let m := ψ.length
  ((List.range n).map fun k =>
    [spVS, spVD 0, spVU m 0] ++ (List.range n).flatMap (spWitnessBlockPath m k)) ++
  ((List.range m).map fun j =>
    [spVS, spVD (j + 1), spVU m 0] ++
      (List.range n).flatMap (spClauseBlockPath vars m (ψ.getD j [])))

/-- Polynomial-time reduction from `SAT` to `SeriesParallelStateMINTB`. -/
@[expose] def satToSPStateMINTB (φ : CNF ℕ) : SeriesParallelStateMINTBInstance :=
  let ψ := stripTautologies φ
  if ψ.any List.isEmpty then
    spNoInstance
  else if ψ.isEmpty then
    spYesInstance
  else
    let vars := ψ.distinctVars
    let n := vars.length
    let m := ψ.length
    { game := satSPGame vars ψ
      source := spVS
      sink := spVT m n
      statePaths := satSPStatePaths vars ψ
      budget := n }

theorem isTautClause_eq_any (c : Clause ℕ) :
    isTautClause c = c.any (fun l => c.any fun l' => l.1 == l'.1 && l.2 != l'.2) :=
  rfl

theorem stripTautologies_eq_filter (φ : CNF ℕ) :
    stripTautologies φ = φ.filter (fun c => !isTautClause c) :=
  rfl

theorem clauseHasPos_eq_any (c : Clause ℕ) (v : ℕ) :
    clauseHasPos c v = c.any (fun l => l.1 == v && l.2 == true) :=
  rfl

theorem clauseHasNeg_eq_any (c : Clause ℕ) (v : ℕ) :
    clauseHasNeg c v = c.any (fun l => l.1 == v && l.2 == false) :=
  rfl

theorem clauseEffLen_eq_length_filter (vars : List ℕ) (c : Clause ℕ) :
    clauseEffLen vars c = (vars.filter fun v => clauseHasPos c v || clauseHasNeg c v).length :=
  rfl

theorem spCapAlpha_eq_add_length (n : ℕ) (ψ : CNF ℕ) (v : ℕ) :
    spCapAlpha n ψ v = (n - 1) + (ψ.filter fun c => !clauseHasNeg c v).length :=
  rfl

theorem spCapBeta_eq_add_length (n : ℕ) (ψ : CNF ℕ) (v : ℕ) :
    spCapBeta n ψ v = (n - 1) + (ψ.filter fun c => !clauseHasPos c v).length :=
  rfl

theorem spDEdges_eq_append (vars : List ℕ) (ψ : CNF ℕ) :
    spDEdges vars ψ =
      [ ⟨spVS, spVD 0, EncodedLatency.threshold 0 vars.length (spBigM vars.length)⟩,
        ⟨spVD 0, spVU ψ.length 0, EncodedLatency.const 0⟩ ] ++
      (List.range ψ.length).flatMap (fun j =>
        let c := ψ.getD j []
        let baseCost := vars.length + 1 - clauseEffLen vars c
        [ ⟨spVS, spVD (j + 1), EncodedLatency.threshold baseCost 1 (spBigM vars.length)⟩,
          ⟨spVD (j + 1), spVU ψ.length 0, EncodedLatency.const 0⟩ ]) :=
  rfl

theorem spBlockEdges_eq_list (vars : List ℕ) (ψ : CNF ℕ) (i : ℕ) :
    spBlockEdges vars ψ i =
      [ ⟨spVU ψ.length i, spVW ψ.length i, EncodedLatency.const 0⟩,
        ⟨spVU ψ.length i, spVAlpha ψ.length i,
          EncodedLatency.threshold 0 (spCapAlpha vars.length ψ (vars.getD i 0))
            (spBigM vars.length)⟩,
        ⟨spVAlpha ψ.length i, spVW ψ.length i, EncodedLatency.const 0⟩,
        ⟨spVW ψ.length i, spVU ψ.length (i + 1), EncodedLatency.const 0⟩,
        ⟨spVW ψ.length i, spVBeta ψ.length i,
          EncodedLatency.threshold 0 (spCapBeta vars.length ψ (vars.getD i 0))
            (spBigM vars.length)⟩,
        ⟨spVBeta ψ.length i, spVU ψ.length (i + 1), EncodedLatency.const 0⟩,
        ⟨spVU ψ.length i, spVGamma ψ.length i, EncodedLatency.const 1⟩,
        ⟨spVGamma ψ.length i, spVU ψ.length (i + 1), EncodedLatency.const 0⟩ ] :=
  rfl

theorem spWitnessBlockPath_eq_ite (m k i : ℕ) :
    spWitnessBlockPath m k i =
      if i = k then [spVGamma m i, spVU m (i + 1)]
      else [spVAlpha m i, spVW m i, spVBeta m i, spVU m (i + 1)] :=
  rfl

theorem spClauseBlockPath_eq_append (vars : List ℕ) (m : ℕ) (c : Clause ℕ) (i : ℕ) :
    spClauseBlockPath vars m c i =
      (if clauseHasNeg c (vars.getD i 0) then [spVW m i] else [spVAlpha m i, spVW m i]) ++
      (if clauseHasPos c (vars.getD i 0) then [spVU m (i + 1)]
        else [spVBeta m i, spVU m (i + 1)]) :=
  rfl

theorem satSPStatePaths_eq_append (vars : List ℕ) (ψ : CNF ℕ) :
    satSPStatePaths vars ψ =
      ((List.range vars.length).map fun k =>
        [spVS, spVD 0, spVU ψ.length 0] ++
          (List.range vars.length).flatMap (spWitnessBlockPath ψ.length k)) ++
      ((List.range ψ.length).map fun j =>
        [spVS, spVD (j + 1), spVU ψ.length 0] ++
          (List.range vars.length).flatMap (spClauseBlockPath vars ψ.length (ψ.getD j []))) :=
  rfl

theorem satToSPStateMINTB_eq_ite (φ : CNF ℕ) :
    satToSPStateMINTB φ =
      let ψ := stripTautologies φ
      if ψ.any List.isEmpty then spNoInstance
      else if ψ.isEmpty then spYesInstance
      else
        let vars := ψ.distinctVars
        { game := satSPGame vars ψ
          source := spVS
          sink := spVT ψ.length vars.length
          statePaths := satSPStatePaths vars ψ
          budget := vars.length } :=
  rfl

end Papers.arxiv_1906_09865

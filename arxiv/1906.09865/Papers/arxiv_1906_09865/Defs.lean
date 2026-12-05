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

public import CslibFrontier.GameTheory.Congestion.Basic
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.List
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Atomic MINTB

This module formalizes the foundational definitions of Julian Nickerl's paper
*The Minimum Tollbooth Problem in Atomic Network Congestion Games with Unsplittable Flows*
(`arXiv:1906.09865`):

* **Definition 1** (`main.tex:151-157`): atomic network congestion games with unsplittable flows on
  undirected networks (`AtomicNetworkCongestionGame`), connecting directly to
  `Cslib.GameTheory.CongestionGame` and `Cslib.GameTheory.CostGame`.
* **Definition 2** (`main.tex:159-163`): toll vectors (`TollVector`), tolled games (`withTolls`),
  state implementation (`ImplementsState`), optimal implementation (`OptimallyImplements`), and
  the minimum tollbooth problem (`HasSocialOptimumWithAtMostTolls`).
* **Definitions 3–5** (`main.tex:178-198`): CNF formulas (`CNF`), weighted CNF SAT
  (`WeightedCNFSATInstance`, `WeightedCNFSAT`), and fixed-parameter tractability (`IsFPT`).
* **Encoded decision instances**: concrete binary/unary encodings of atomic network congestion
  games (`EncodedLatency`, `EncodedEdge`, `EncodedNetworkGame`), `AtomicMINTB`,
  `SocialOptimumDecision`, and `HittingSet` for formal `NPHard` and `WHard 2` reductions in
  `Cslib.Complexity`.

## Main definitions

* `Papers.arxiv_1906_09865.AtomicNetworkCongestionGame`
* `Papers.arxiv_1906_09865.TollVector`
* `Papers.arxiv_1906_09865.WeightedCNFSAT`
* `Papers.arxiv_1906_09865.HittingSet`
* `Papers.arxiv_1906_09865.EncodedNetworkGame`
* `Papers.arxiv_1906_09865.AtomicMINTB`
* `Papers.arxiv_1906_09865.SocialOptimumDecision`
-/

public section

namespace Papers.arxiv_1906_09865

open Cslib.GameTheory Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Definition 1: Atomic Network Congestion Games -/

/-- An **atomic network congestion game** with unsplittable flows (`main.tex:151-157`):
an undirected graph `graph` on vertex type `V`, a player set `ι`, nonnegative monotonically
increasing edge cost functions `latency : Sym2 V → ℕ → ℝ`, and terminal pairs `(source i, sink i)`
such that every player has at least one path between its terminals. -/
structure AtomicNetworkCongestionGame (ι V : Type*) where
  /-- Underlying undirected graph `G = (V, E)`. -/
  graph : SimpleGraph V
  /-- Edge latency function `c_e(k)` when `k` players use edge `e`. -/
  latency : Sym2 V → ℕ → ℝ
  /-- Edge latencies are nonnegative. -/
  latency_nonneg : ∀ e k, 0 ≤ latency e k
  /-- Edge latencies are monotonically increasing in congestion. -/
  latency_mono : ∀ e, Monotone (latency e)
  /-- Source vertex `s_i` of player `i`. -/
  source : ι → V
  /-- Sink vertex `t_i` of player `i`. -/
  sink : ι → V
  /-- Every player's source and sink lie in the same connected component. -/
  terminalsConnected : ∀ i, graph.Reachable (source i) (sink i)

namespace AtomicNetworkCongestionGame

variable {ι V : Type*} (Γ : AtomicNetworkCongestionGame ι V)

/-- A strategy for player `i` is a simple undirected path from `source i` to `sink i`. -/
abbrev Path (i : ι) : Type _ :=
  Γ.graph.Path (Γ.source i) (Γ.sink i)

/-- A **state** (strategy profile) `S = (S_1, ..., S_n)` assigns each player `i` a path. -/
abbrev State : Type _ :=
  ∀ i, Γ.Path i

/-- Every player has a nonempty strategy set. -/
theorem nonempty_path (i : ι) : Nonempty (Γ.Path i) := by
  obtain ⟨p, hp⟩ := (Γ.terminalsConnected i).exists_isPath
  exact ⟨⟨p, hp⟩⟩

/-- Finite set of undirected edges traversed by a simple path `p`. -/
@[expose] def pathEdges [DecidableEq V] {i : ι} (p : Γ.Path i) : Finset (Sym2 V) :=
  (p : Γ.graph.Walk (Γ.source i) (Γ.sink i)).edges.toFinset

@[simp]
theorem mem_pathEdges_iff [DecidableEq V] {i : ι} {p : Γ.Path i} {e : Sym2 V} :
    e ∈ Γ.pathEdges p ↔ e ∈ (p : Γ.graph.Walk (Γ.source i) (Γ.sink i)).edges :=
  List.mem_toFinset

/-- Every edge of a path belongs to the edge set of `Γ.graph`. -/
theorem mem_edgeSet_of_mem_pathEdges [DecidableEq V] {i : ι} {p : Γ.Path i} {e : Sym2 V}
    (he : e ∈ Γ.pathEdges p) : e ∈ Γ.graph.edgeSet :=
  SimpleGraph.Walk.edges_subset_edgeSet _ (Γ.mem_pathEdges_iff.1 he)

/-- Finite strategy spaces when `V` is finite. -/
theorem finite_path [Finite V] (i : ι) : Finite (Γ.Path i) :=
  let _ := Fintype.ofFinite V
  Finite.of_injective
    (fun p : Γ.Path i =>
      (⟨(p : Γ.graph.Walk (Γ.source i) (Γ.sink i)).support, p.nodup_support⟩ :
        { l : List V // l.Nodup }))
    fun _ _ h => Subtype.ext (SimpleGraph.Walk.support_injective
      (congrArg (Subtype.val : { l : List V // l.Nodup } → List V) h))

/-- The game is **symmetric** if all players share the same source and sink. -/
@[expose] def IsSymmetric : Prop :=
  ∀ i j : ι, Γ.source i = Γ.source j ∧ Γ.sink i = Γ.sink j

/-- The game is **single-source** if all players share the same source. -/
@[expose] def IsSingleSource : Prop :=
  ∀ i j : ι, Γ.source i = Γ.source j

/-- The game is **single-sink** if all players share the same sink. -/
@[expose] def IsSingleSink : Prop :=
  ∀ i j : ι, Γ.sink i = Γ.sink j

/-- Canonical embedding into `Cslib.GameTheory.CongestionGame`. -/
@[expose] def toCongestionGame [DecidableEq V] : CongestionGame ι Γ.Path (Sym2 V) where
  resources _ p := Γ.pathEdges p
  latency := Γ.latency

/-- Strategic cost game induced by `Γ`. -/
@[expose] def toCostGame [Fintype ι] [DecidableEq V] : CostGame ι Γ.Path :=
  Γ.toCongestionGame.toCostGame

/-- Edge congestion `n_e(S)`: number of players traversing edge `e` in state `S`. -/
@[expose] def congestion [Fintype ι] [DecidableEq V] (S : Γ.State) (e : Sym2 V) : ℕ :=
  Γ.toCongestionGame.load S e

/-- Individual player cost `γ_i(S) = ∑_{e ∈ S_i} c_e(n_e(S))`. -/
@[expose] def playerCost [Fintype ι] [DecidableEq V] (i : ι) (S : Γ.State) : ℝ :=
  Γ.toCostGame.cost i S

/-- Social cost `∑_i γ_i(S)` of state `S`. -/
@[expose] def socialCost [Fintype ι] [DecidableEq V] (S : Γ.State) : ℝ :=
  Γ.toCostGame.socialCost S

/-- State `S` is a **social optimum** if it minimizes social cost among all states. -/
@[expose] def IsSocialOptimum [Fintype ι] [DecidableEq V] (S : Γ.State) : Prop :=
  ∀ S' : Γ.State, Γ.socialCost S ≤ Γ.socialCost S'

/-- State `S` is a **pure Nash equilibrium** if no player can strictly reduce its cost by a
unilateral path deviation. -/
@[expose] def IsPureNash [Fintype ι] [DecidableEq ι] [DecidableEq V] (S : Γ.State) : Prop :=
  Γ.toCostGame.IsPureNash S

theorem playerCost_eq [Fintype ι] [DecidableEq V] (i : ι) (S : Γ.State) :
    Γ.playerCost i S = ∑ e ∈ Γ.pathEdges (S i), Γ.latency e (Γ.congestion S e) := rfl

theorem socialCost_eq_sum_playerCost [Fintype ι] [DecidableEq V] (S : Γ.State) :
    Γ.socialCost S = ∑ i, Γ.playerCost i S := rfl

theorem socialCost_eq_sum_edges [Fintype ι] [Fintype V] [DecidableEq V] (S : Γ.State) :
    Γ.socialCost S = ∑ e : Sym2 V, (Γ.congestion S e : ℝ) * Γ.latency e (Γ.congestion S e) :=
  Γ.toCongestionGame.socialCost_toCostGame S

theorem playerCost_nonneg [Fintype ι] [DecidableEq V] (i : ι) (S : Γ.State) :
    0 ≤ Γ.playerCost i S := by
  rw [playerCost_eq]
  exact Finset.sum_nonneg fun e _ => Γ.latency_nonneg e _

theorem socialCost_nonneg [Fintype ι] [DecidableEq V] (S : Γ.State) :
    0 ≤ Γ.socialCost S := by
  rw [socialCost_eq_sum_playerCost]
  exact Finset.sum_nonneg fun i _ => Γ.playerCost_nonneg i S

/-- Every finite atomic network congestion game admits a pure Nash equilibrium (Rosenthal 1973). -/
theorem exists_isPureNash [Fintype ι] [DecidableEq ι] [Finite V] [DecidableEq V] :
    ∃ S : Γ.State, Γ.IsPureNash S := by
  have : ∀ i, Finite (Γ.Path i) := Γ.finite_path
  have : ∀ i, Nonempty (Γ.Path i) := Γ.nonempty_path
  exact Γ.toCongestionGame.exists_isPureNash

/-- Every finite atomic network congestion game admits a social optimum. -/
theorem exists_isSocialOptimum [Fintype ι] [Finite V] [DecidableEq V] :
    ∃ S : Γ.State, Γ.IsSocialOptimum S := by
  have : ∀ i, Finite (Γ.Path i) := Γ.finite_path
  have : ∀ i, Nonempty (Γ.Path i) := Γ.nonempty_path
  have : Fintype Γ.State := Fintype.ofFinite Γ.State
  obtain ⟨S, -, hmin⟩ := Finset.exists_min_image Finset.univ Γ.socialCost Finset.univ_nonempty
  exact ⟨S, fun S' => hmin S' (Finset.mem_univ S')⟩

end AtomicNetworkCongestionGame

/-! ### Definition 2: Toll Vectors and the Minimum Tollbooth Problem (MINTB) -/

/-- A **toll vector** `θ` assigns a nonnegative real toll `t_e ≥ 0` to each undirected edge
(`main.tex:159-163`). -/
@[ext]
structure TollVector (V : Type*) where
  /-- Nonnegative toll levied on each unordered vertex pair `e : Sym2 V`. -/
  toll : Sym2 V → ℝ
  /-- Every toll is nonnegative (`t_e ∈ ℝ⁺₀`). -/
  nonneg : ∀ e, 0 ≤ toll e

/-- The zero toll vector placing no tolls on any edge. -/
@[expose] def TollVector.zero (V : Type*) : TollVector V where
  toll _ := 0
  nonneg _ := le_rfl

/-- The zero toll vector evaluates to `0` on every edge. -/
theorem TollVector.zero_toll (V : Type*) (e : Sym2 V) :
    (TollVector.zero V).toll e = 0 := rfl

namespace AtomicNetworkCongestionGame

variable {ι V : Type*} (Γ : AtomicNetworkCongestionGame ι V)

/-- The tolled game `Γ^θ` obtained by adding `θ.toll e` to each edge latency `c_e`
(`main.tex:162`). -/
@[expose] def withTolls (θ : TollVector V) : AtomicNetworkCongestionGame ι V where
  graph := Γ.graph
  latency e k := Γ.latency e k + θ.toll e
  latency_nonneg e k := add_nonneg (Γ.latency_nonneg e k) (θ.nonneg e)
  latency_mono e _ _ h := add_le_add_left (Γ.latency_mono e h) (θ.toll e)
  source := Γ.source
  sink := Γ.sink
  terminalsConnected := Γ.terminalsConnected

theorem withTolls_playerCost [Fintype ι] [DecidableEq V] (θ : TollVector V) (i : ι) (S : Γ.State) :
    (Γ.withTolls θ).playerCost i S =
      ∑ e ∈ Γ.pathEdges (S i), (Γ.latency e (Γ.congestion S e) + θ.toll e) := rfl

theorem withTolls_zero_playerCost [Fintype ι] [DecidableEq V] (i : ι) (S : Γ.State) :
    (Γ.withTolls (TollVector.zero V)).playerCost i S = Γ.playerCost i S := by
  simp [withTolls_playerCost, playerCost_eq, TollVector.zero_toll]

/-- The finite set of graph edges receiving a strictly positive toll under `θ`. -/
noncomputable def tolledEdges [Fintype V] (θ : TollVector V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter fun e : Sym2 V => e ∈ Γ.graph.edgeSet ∧ 0 < θ.toll e

theorem mem_tolledEdges_iff [Fintype V] {θ : TollVector V} {e : Sym2 V} :
    e ∈ Γ.tolledEdges θ ↔ e ∈ Γ.graph.edgeSet ∧ 0 < θ.toll e := by
  classical
  simp [tolledEdges]

/-- The number of tolled graph edges under `θ`. -/
noncomputable def tolledCount [Fintype V] (θ : TollVector V) : ℕ :=
  (Γ.tolledEdges θ).card

theorem tolledCount_eq_card [Fintype V] (θ : TollVector V) :
    Γ.tolledCount θ = (Γ.tolledEdges θ).card := by rfl

theorem tolledCount_zero [Fintype V] : Γ.tolledCount (TollVector.zero V) = 0 := by
  classical
  simp [tolledCount, tolledEdges, TollVector.zero]

/-- State `S` is **implemented** by toll vector `θ` in `Γ` if `S` is a pure Nash equilibrium of
`Γ^θ` (`main.tex:162`). -/
@[expose] def ImplementsState [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (θ : TollVector V) (S : Γ.State) : Prop :=
  (Γ.withTolls θ).IsPureNash S

/-- State `S` is **optimally implemented** by `θ` if `θ` implements `S` using the minimum number of
tolled edges (`main.tex:162`). -/
@[expose] def OptimallyImplements [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (θ : TollVector V) (S : Γ.State) : Prop :=
  Γ.ImplementsState θ S ∧ ∀ θ', Γ.ImplementsState θ' S → Γ.tolledCount θ ≤ Γ.tolledCount θ'

/-- Decision predicate for **atomic MINTB** (`main.tex:159-163`): there exists a social optimum `S`
of the untolled game `Γ` and a toll vector `θ` with at most `k` tolled edges implementing `S`. -/
@[expose] def HasSocialOptimumWithAtMostTolls [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (k : ℕ) : Prop :=
  ∃ (S : Γ.State) (θ : TollVector V),
    Γ.IsSocialOptimum S ∧ Γ.ImplementsState θ S ∧ Γ.tolledCount θ ≤ k

end AtomicNetworkCongestionGame

/-! ### Definitions 3–5: CNF, Weighted CNF SAT, and FPT -/

/-- A Boolean formula in **conjunctive normal form (CNF)** (`main.tex:178-180`), reusing
`Cslib.Logic.PL.CNF ℕ`. -/
abbrev CNFFormula : Type :=
  CNF ℕ

/-- An instance `(formula, weight)` of **weighted CNF SAT** (`main.tex:182-192`). -/
@[ext]
structure WeightedCNFSATInstance where
  /-- Boolean formula `F` in CNF. -/
  formula : CNF ℕ
  /-- Target Hamming weight `k` of a satisfying assignment. -/
  weight : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `WeightedCNFSATInstance` as `(encCNF formula, encNat weight)`. -/
@[expose] def encWeightedCNFSAT : WeightedCNFSATInstance ↪ List Bool :=
  ⟨fun x => encPair encCNF encNat (x.formula, x.weight), fun x y h => by
    have h' := (encPair encCNF encNat).injective h
    cases x; cases y; simp_all⟩

/-- Hamming weight of assignment `σ` on the distinct variables appearing in `φ`. -/
@[expose] def hammingWeight (φ : CNF ℕ) (σ : ℕ → Bool) : ℕ :=
  (φ.distinctVars.filter σ).length

theorem hammingWeight_eq_length_filter (φ : CNF ℕ) (σ : ℕ → Bool) :
    hammingWeight φ σ = (φ.distinctVars.filter σ).length := rfl

/-- **Weighted CNF SAT** (`main.tex:182-192`): does CNF formula `φ` admit a satisfying assignment
whose Hamming weight on its variables equals `k`? -/
@[expose] def WeightedCNFSAT : Set WeightedCNFSATInstance :=
  { x | ∃ σ : ℕ → Bool, x.formula.eval σ = true ∧ hammingWeight x.formula σ = x.weight }

theorem mem_WeightedCNFSAT {x : WeightedCNFSATInstance} :
    x ∈ WeightedCNFSAT ↔
      ∃ σ : ℕ → Bool, x.formula.eval σ = true ∧ hammingWeight x.formula σ = x.weight := Iff.rfl

/-- Fixed-parameter tractability (**FPT**, `main.tex:196-198`), directly recalling
`Cslib.Complexity.FPT`. -/
abbrev IsFPT {α : Type*} (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  Cslib.Complexity.FPT enc κ

/-! ### Hitting Set (Monotone Weighted CNF SAT) -/

/-- An instance of **Hitting Set**: universe `{0, ..., numElements - 1}`, a list of subsets
`sets : List (List ℕ)`, and a size bound `bound : ℕ`. -/
@[ext]
structure HittingSetInstance where
  /-- Size `n` of the universe `{0, ..., n - 1}`. -/
  numElements : ℕ
  /-- Collection of subsets to be hit. -/
  sets : List (List ℕ)
  /-- Upper bound `k` on the hitting set size. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `HittingSetInstance`: `numElements` in unary, `sets` as lists of binary naturals,
and `bound` in binary. -/
@[expose] def encHittingSet : HittingSetInstance ↪ List Bool :=
  ⟨fun x => encPair encUnary (encPair (encList (encList encNat)) encNat)
      (x.numElements, (x.sets, x.bound)),
   fun x y h => by
    have h' := (encPair encUnary (encPair (encList (encList encNat)) encNat)).injective h
    cases x; cases y; simp_all⟩

theorem computableInPolyTime_hittingSet_numElements {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → HittingSetInstance} (h : ComputableInPolyTime g encIn encHittingSet) :
    ComputableInPolyTime (fun a => (g a).numElements) encIn encUnary :=
  ((ComputableInDegree.fst' (ComputableInDegree.of_eq (f := fun x : HittingSetInstance =>
    (x.numElements, (x.sets, x.bound))) fun _ => rfl)).computableInPolyTime).comp h

theorem computableInPolyTime_hittingSet_sets {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → HittingSetInstance} (h : ComputableInPolyTime g encIn encHittingSet) :
    ComputableInPolyTime (fun a => (g a).sets) encIn (encList (encList encNat)) :=
  ((ComputableInDegree.fst' (ComputableInDegree.snd'
    (ComputableInDegree.of_eq (f := fun x : HittingSetInstance =>
      (x.numElements, (x.sets, x.bound))) fun _ => rfl))).computableInPolyTime).comp h

theorem computableInPolyTime_hittingSet_bound {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → HittingSetInstance} (h : ComputableInPolyTime g encIn encHittingSet) :
    ComputableInPolyTime (fun a => (g a).bound) encIn encNat :=
  ((ComputableInDegree.snd' (ComputableInDegree.snd'
    (ComputableInDegree.of_eq (f := fun x : HittingSetInstance =>
      (x.numElements, (x.sets, x.bound))) fun _ => rfl))).computableInPolyTime).comp h

theorem computableInPolyTime_hittingSet_mk {γ : Type} {encIn : γ ↪ List Bool}
    {n b : γ → ℕ} {sets : γ → List (List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hsets : ComputableInPolyTime sets encIn (encList (encList encNat)))
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun a => (⟨n a, sets a, b a⟩ : HittingSetInstance))
      encIn encHittingSet :=
  (hn.prod (hsets.prod hb)).of_enc_eq fun _ => rfl

/-- **Hitting Set**: does `{0, ..., numElements - 1}` contain a subset `X` of cardinality at most
`bound` intersecting every set in `sets`? -/
@[expose] def HittingSet : Set HittingSetInstance :=
  { x | ∃ X : Finset ℕ, (∀ u ∈ X, u < x.numElements) ∧
      X.card ≤ x.bound ∧ ∀ C ∈ x.sets, ∃ u ∈ X, u ∈ C }

theorem mem_HittingSet {x : HittingSetInstance} :
    x ∈ HittingSet ↔
      ∃ X : Finset ℕ, (∀ u ∈ X, u < x.numElements) ∧
        X.card ≤ x.bound ∧ ∀ C ∈ x.sets, ∃ u ∈ X, u ∈ C := Iff.rfl

/-! ### Encoded Atomic Network Congestion Games for Complexity Results -/

/-- A finite representation of a nonnegative monotonically increasing latency function `ℕ → ℕ`:
`eval 0 = base` and `eval (k + 1) = eval k + deltas.getD k tailSlope`. -/
@[ext]
structure EncodedLatency where
  /-- Value at load `0`. -/
  base : ℕ
  /-- Nonnegative marginal increments for small loads. -/
  deltas : List ℕ
  /-- Constant marginal slope beyond `deltas.length`. -/
  tailSlope : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate an `EncodedLatency` at load `k : ℕ`. -/
@[expose] def EncodedLatency.eval (L : EncodedLatency) : ℕ → ℕ
  | 0 => L.base
  | k + 1 => L.eval k + L.deltas.getD k L.tailSlope

theorem EncodedLatency.eval_mono (L : EncodedLatency) : Monotone L.eval :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

/-- Constant latency `c`. -/
@[expose] def EncodedLatency.const (c : ℕ) : EncodedLatency :=
  ⟨c, [], 0⟩

@[simp]
theorem EncodedLatency.eval_const (c k : ℕ) : (EncodedLatency.const c).eval k = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [eval, ih]
    simp [const]

/-- Linear latency `a * k`. -/
@[expose] def EncodedLatency.linear (a : ℕ) : EncodedLatency :=
  ⟨0, [], a⟩

@[simp]
theorem EncodedLatency.eval_linear (a k : ℕ) : (EncodedLatency.linear a).eval k = a * k := by
  induction k with
  | zero => simp [eval, linear]
  | succ k ih =>
    rw [eval, ih]
    simp [linear, Nat.mul_succ]

/-- Capacity-1 latency: `0` at load `0`, `c` at load `1`, and `M` at load `≥ 2` (for `c ≤ M`). -/
@[expose] def EncodedLatency.cap1 (c M : ℕ) : EncodedLatency :=
  ⟨0, [c, M - c], 0⟩

theorem EncodedLatency.eval_cap1_zero (c M : ℕ) : (EncodedLatency.cap1 c M).eval 0 = 0 := rfl

theorem EncodedLatency.eval_cap1_one (c M : ℕ) : (EncodedLatency.cap1 c M).eval 1 = c := by
  simp [eval, cap1]

theorem EncodedLatency.eval_cap1_ge_two {c M k : ℕ} (hcM : c ≤ M) (hk : 2 ≤ k) :
    (EncodedLatency.cap1 c M).eval k = M := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction r with
  | zero =>
    change ((EncodedLatency.cap1 c M).eval 1) + ([c, M - c].getD 1 0) = M
    rw [eval_cap1_one]
    simp; omega
  | succ r ih =>
    change (EncodedLatency.cap1 c M).eval (2 + r) + ([c, M - c].getD (2 + r) 0) = M
    rw [ih (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]
    rfl

/-- Threshold latency: `c` for loads `≤ cap`, and `M` for loads `> cap` (for `c ≤ M`). -/
@[expose] def EncodedLatency.threshold (c cap M : ℕ) : EncodedLatency :=
  ⟨c, List.replicate cap 0 ++ [M - c], 0⟩

theorem EncodedLatency.eval_threshold_le {c cap M k : ℕ} (hk : k ≤ cap) :
    (EncodedLatency.threshold c cap M).eval k = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < cap := by omega
    rw [eval, ih (by omega)]
    simp only [threshold, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp only [List.length_replicate]; exact hk')]
    simp [hk']

theorem EncodedLatency.eval_threshold_gt {c cap M k : ℕ} (hcM : c ≤ M) (hk : cap < k) :
    (EncodedLatency.threshold c cap M).eval k = M := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction r with
  | zero =>
    change (EncodedLatency.threshold c cap M).eval cap +
      (List.replicate cap 0 ++ [M - c]).getD cap 0 = M
    rw [eval_threshold_le le_rfl, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)]
    simp; omega
  | succ r ih =>
    change (EncodedLatency.threshold c cap M).eval (cap + 1 + r) +
      (List.replicate cap 0 ++ [M - c]).getD (cap + 1 + r) 0 = M
    rw [ih (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp only [List.length_append, List.length_replicate,
        List.length_cons, List.length_nil]; omega)]
    rfl

/-- Binary encoding of `EncodedLatency`. -/
@[expose] def encEncodedLatency : EncodedLatency ↪ List Bool :=
  ⟨fun L => encPair encNat (encPair (encList encNat) encNat) (L.base, (L.deltas, L.tailSlope)),
   fun x y h => by
    have h' := (encPair encNat (encPair (encList encNat) encNat)).injective h
    cases x; cases y; simp_all⟩

theorem computableInPolyTime_encodedLatency_mk {γ : Type} {encIn : γ ↪ List Bool}
    {b s : γ → ℕ} {d : γ → List ℕ}
    (hb : ComputableInPolyTime b encIn encNat)
    (hd : ComputableInPolyTime d encIn (encList encNat))
    (hs : ComputableInPolyTime s encIn encNat) :
    ComputableInPolyTime (fun a => (⟨b a, d a, s a⟩ : EncodedLatency))
      encIn encEncodedLatency :=
  (hb.prod (hd.prod hs)).of_enc_eq fun _ => rfl

/-- An undirected edge with its encoded latency function. -/
@[ext]
structure EncodedEdge where
  /-- First endpoint index. -/
  u : ℕ
  /-- Second endpoint index. -/
  v : ℕ
  /-- Edge latency function. -/
  lat : EncodedLatency
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `EncodedEdge`. -/
@[expose] def encEncodedEdge : EncodedEdge ↪ List Bool :=
  ⟨fun e => encPair (encPair encNat encNat) encEncodedLatency ((e.u, e.v), e.lat),
   fun x y h => by
    have h' := (encPair (encPair encNat encNat) encEncodedLatency).injective h
    cases x; cases y; simp_all⟩

theorem computableInPolyTime_encodedEdge_mk {γ : Type} {encIn : γ ↪ List Bool}
    {u v : γ → ℕ} {lat : γ → EncodedLatency}
    (hu : ComputableInPolyTime u encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat)
    (hlat : ComputableInPolyTime lat encIn encEncodedLatency) :
    ComputableInPolyTime (fun a => (⟨u a, v a, lat a⟩ : EncodedEdge))
      encIn encEncodedEdge :=
  ((hu.prod hv).prod hlat).of_enc_eq fun _ => rfl

/-- Finite encoding of an atomic network congestion game on vertices `Fin numVertices`. -/
@[ext]
structure EncodedNetworkGame where
  /-- Number of vertices (encoded in unary). -/
  numVertices : ℕ
  /-- Undirected edges with their monotone latency functions. -/
  edges : List EncodedEdge
  /-- Source-sink pairs `(s_i, t_i)` for each player. -/
  players : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `EncodedNetworkGame`. -/
@[expose] def encEncodedNetworkGame : EncodedNetworkGame ↪ List Bool :=
  ⟨fun g => encPair encUnary (encPair (encList encEncodedEdge) (encList (encPair encNat encNat)))
      (g.numVertices, (g.edges, g.players)),
   fun x y h => by
    have h' := (encPair encUnary (encPair (encList encEncodedEdge)
      (encList (encPair encNat encNat)))).injective h
    cases x; cases y; simp_all⟩

theorem computableInPolyTime_encodedNetworkGame_mk {γ : Type} {encIn : γ ↪ List Bool}
    {nv : γ → ℕ} {es : γ → List EncodedEdge} {ps : γ → List (ℕ × ℕ)}
    (hnv : ComputableInPolyTime nv encIn encUnary)
    (hes : ComputableInPolyTime es encIn (encList encEncodedEdge))
    (hps : ComputableInPolyTime ps encIn (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun a => (⟨nv a, es a, ps a⟩ : EncodedNetworkGame))
      encIn encEncodedNetworkGame :=
  (hnv.prod (hes.prod hps)).of_enc_eq fun _ => rfl

namespace EncodedNetworkGame

/-- Simple graph on `Fin g.numVertices` defined by `g.edges`. -/
@[expose] def toSimpleGraph (g : EncodedNetworkGame) : SimpleGraph (Fin g.numVertices) :=
  SimpleGraph.fromRel fun a b =>
    ∃ e ∈ g.edges, (e.u = a.1 ∧ e.v = b.1) ∨ (e.u = b.1 ∧ e.v = a.1)

theorem toSimpleGraph_adj {g : EncodedNetworkGame} {a b : Fin g.numVertices} :
    g.toSimpleGraph.Adj a b ↔
      a ≠ b ∧ ∃ e ∈ g.edges, (e.u = a.1 ∧ e.v = b.1) ∨ (e.u = b.1 ∧ e.v = a.1) := by
  simp only [toSimpleGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · obtain ⟨e, he, h'⟩ := h
      exact ⟨hne, e, he, h'.symm⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

/-- Look up the encoded latency of an undirected pair `e : Sym2 (Fin g.numVertices)`. -/
@[expose] def lookupLatency (g : EncodedNetworkGame) (e : Sym2 (Fin g.numVertices)) :
    EncodedLatency :=
  match g.edges.find? fun ed => decide (s(ed.u, ed.v) = Sym2.map Fin.val e) with
  | some ed => ed.lat
  | none => EncodedLatency.const 0

/-- Evaluation of `lookupLatency` on an unordered vertex pair `s(u, v)`. -/
theorem lookupLatency_mk (g : EncodedNetworkGame) (u v : Fin g.numVertices) :
    g.lookupLatency s(u, v) =
      match g.edges.find? fun ed => decide (s(ed.u, ed.v) = s(u.1, v.1)) with
      | some ed => ed.lat
      | none => EncodedLatency.const 0 := rfl

/-- If an undirected edge appears in `g.edges` and all entries in `g.edges` with the same unordered
endpoints carry the same latency, then `g.lookupLatency` returns that latency. -/
theorem lookupLatency_eq_of_mem_of_unique (g : EncodedNetworkGame)
    (ed : EncodedEdge) (hmem : ed ∈ g.edges)
    (hu : ed.u < g.numVertices) (hv : ed.v < g.numVertices)
    (huniq : ∀ ed' ∈ g.edges, s(ed'.u, ed'.v) = s(ed.u, ed.v) → ed'.lat = ed.lat) :
    g.lookupLatency s(⟨ed.u, hu⟩, ⟨ed.v, hv⟩) = ed.lat := by
  unfold lookupLatency
  have hmap : Sym2.map Fin.val s((⟨ed.u, hu⟩ : Fin g.numVertices), ⟨ed.v, hv⟩) = s(ed.u, ed.v) :=
    rfl
  rw [hmap]
  cases hfind : g.edges.find? (fun ed' => decide (s(ed'.u, ed'.v) = s(ed.u, ed.v))) with
  | none =>
    have hnone := List.find?_eq_none.1 hfind ed hmem
    simp at hnone
  | some ed' =>
    have hmem' := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpred
    exact huniq ed' hmem' hpred

/-- An `EncodedNetworkGame` is **well-formed** if every player's terminals are valid vertices in
`Fin g.numVertices` and are connected in `g.toSimpleGraph`. -/
@[expose] def WellFormed (g : EncodedNetworkGame) : Prop :=
  ∀ i : Fin g.players.length,
    ∃ (hs : (g.players[i]).1 < g.numVertices) (ht : (g.players[i]).2 < g.numVertices),
      g.toSimpleGraph.Reachable ⟨(g.players[i]).1, hs⟩ ⟨(g.players[i]).2, ht⟩

/-- Decode a well-formed `EncodedNetworkGame` into an `AtomicNetworkCongestionGame`. -/
@[expose] noncomputable def toGame (g : EncodedNetworkGame) (hwf : g.WellFormed) :
    AtomicNetworkCongestionGame (Fin g.players.length) (Fin g.numVertices) where
  graph := g.toSimpleGraph
  latency e k := ((g.lookupLatency e).eval k : ℝ)
  latency_nonneg _ _ := Nat.cast_nonneg _
  latency_mono e _ _ h := Nat.cast_le.2 ((g.lookupLatency e).eval_mono h)
  source i := ⟨(g.players[i]).1, (hwf i).choose⟩
  sink i := ⟨(g.players[i]).2, (hwf i).choose_spec.choose⟩
  terminalsConnected i := (hwf i).choose_spec.choose_spec

theorem toGame_latency (g : EncodedNetworkGame) (hwf : g.WellFormed)
    (e : Sym2 (Fin g.numVertices)) (k : ℕ) :
    (g.toGame hwf).latency e k = ((g.lookupLatency e).eval k : ℝ) := rfl

end EncodedNetworkGame

/-- An instance `(game, budget)` of the decision version of **atomic MINTB**. -/
@[ext]
structure AtomicMINTBInstance where
  /-- Encoded atomic network congestion game `Γ`. -/
  game : EncodedNetworkGame
  /-- Upper bound `k` on the number of tolled edges. -/
  budget : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `AtomicMINTBInstance`. -/
@[expose] def encAtomicMINTB : AtomicMINTBInstance ↪ List Bool :=
  ⟨fun x => encPair encEncodedNetworkGame encNat (x.game, x.budget),
   fun x y h => by
    have h' := (encPair encEncodedNetworkGame encNat).injective h
    cases x; cases y; simp_all⟩

theorem computableInPolyTime_atomicMINTB_mk {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → EncodedNetworkGame} {k : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encEncodedNetworkGame)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun a => (⟨g a, k a⟩ : AtomicMINTBInstance))
      encIn encAtomicMINTB :=
  (hg.prod hk).of_enc_eq fun _ => rfl

/-- Decision language for **atomic MINTB** (`main.tex:159-163`, Theorem 1): well-formed atomic
network congestion games having a social optimum implementable with at most `budget` tollbooths. -/
@[expose] def AtomicMINTB : Set AtomicMINTBInstance :=
  { x | ∃ hwf : x.game.WellFormed, (x.game.toGame hwf).HasSocialOptimumWithAtMostTolls x.budget }

/-- An instance `(game, bound)` of the decision version of finding a **social optimum**. -/
@[ext]
structure SocialOptimumInstance where
  /-- Encoded atomic network congestion game `Γ`. -/
  game : EncodedNetworkGame
  /-- Upper bound `B` on the minimum social cost. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `SocialOptimumInstance`. -/
@[expose] def encSocialOptimum : SocialOptimumInstance ↪ List Bool :=
  ⟨fun x => encPair encEncodedNetworkGame encNat (x.game, x.bound),
   fun x y h => by
    have h' := (encPair encEncodedNetworkGame encNat).injective h
    cases x; cases y; simp_all⟩

theorem computableInPolyTime_socialOptimum_mk {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → EncodedNetworkGame} {b : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encEncodedNetworkGame)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun a => (⟨g a, b a⟩ : SocialOptimumInstance))
      encIn encSocialOptimum :=
  (hg.prod hb).of_enc_eq fun _ => rfl

/-- Decision language for **social optimum** (`main.tex:526-528`, Corollary 1): well-formed atomic
network congestion games admitting a state of social cost at most `bound`. -/
@[expose] def SocialOptimumDecision : Set SocialOptimumInstance :=
  { x | ∃ hwf : x.game.WellFormed,
      ∃ S : (x.game.toGame hwf).State, (x.game.toGame hwf).socialCost S ≤ x.bound }

end Papers.arxiv_1906_09865

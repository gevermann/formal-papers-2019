module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Coviello Gonzalez, Marek Chrobak, "A
   Waste-Efficient Algorithm for Single-Droplet Sample Preparation on Microfluidic Chips",
   arXiv:1908.09618, https://arxiv.org/abs/1908.09618. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.Defs
public import Mathlib.Data.Multiset.Sum
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Relation
public import Papers.arxiv_1908_09618.Dyadic

import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixing Graphs, Conservation Laws, and Fundamental Waste Lower Bounds

This module formalizes droplet-based 1-1 microfluidic mixing graphs, configurations, affine
relabeling, complement symmetry, converters, the optimal waste lower bound `γ(t) + 1`
(Section 1 Discussion), and the single- and two-reactant feasibility bounds used in Claim 1
of Coviello Gonzalez and Chrobak (`arXiv:1908.09618`).

## Main definitions

- `Papers.arxiv_1908_09618.Configuration`: a multiset of droplet concentrations (`Multiset ℚ`).
- `Papers.arxiv_1908_09618.MixingGraph`: finite acyclic port-wired DAG of sources (in-degree 0,
  out-degree 1), internal 1-1 micro-mixers (in-degree 2, out-degree 2), and sinks (in-degree 1,
  out-degree 0), bridged to Mathlib's `Digraph`.
- `Papers.arxiv_1908_09618.MixingGraph.relabel` and `complement`: affine and `1 - c` relabeling.
- `Papers.arxiv_1908_09618.IsConverter`: an `(i : α, j : β)`-converter with binary inputs.

## Main results

- `Papers.arxiv_1908_09618.MixingGraph.toDigraph_acyclic`: every mixing graph is strictly
  acyclic as a Mathlib `Digraph`.
- `Papers.arxiv_1908_09618.MixingGraph.sum_outputConfig_eq_sum_inputConfig`: conservation of
  total reactant concentration.
- `Papers.arxiv_1908_09618.MixingGraph.optimal_waste_lower_bound`: every binary-input mixing
  graph producing a dyadic concentration `t ∈ (0, 1)` produces at least `leadingBits t + 1` waste
  droplets.
- `Papers.arxiv_1908_09618.MixingGraph.not_mem_open_half_one_of_count_one_le_one`: a binary-input
  mixing graph with at most one reactant droplet cannot produce any concentration in `(1 / 2, 1)`.
- `Papers.arxiv_1908_09618.MixingGraph.three_le_count_one_of_seven_eighths`: producing `7 / 8`
  requires at least `3` reactant input droplets.
-/

public section

namespace Papers.arxiv_1908_09618

/-- A *configuration* is a multiset of droplet concentrations (Section 2). -/
abbrev Configuration := Multiset ℚ

/-- Output ports of a mixing graph with `s` sources and `m` internal 1-1 micro-mixers:
each source has `1` outlet port and each micro-mixer has `2` outlet ports. -/
inductive OutPort (s m : ℕ) : Type
  /-- The unique outlet port of source `i`. -/
  | source (i : Fin s)
  /-- Outlet port `p ∈ {0, 1}` of internal micro-mixer `u`. -/
  | mixer (u : Fin m) (p : Fin 2)
  deriving DecidableEq

/-- Input ports of a mixing graph with `s` sources and `m` internal 1-1 micro-mixers:
each micro-mixer has `2` inlet ports and each sink has `1` inlet port. -/
inductive InPort (s m : ℕ) : Type
  /-- Inlet port `p ∈ {0, 1}` of internal micro-mixer `u`. -/
  | mixer (u : Fin m) (p : Fin 2)
  /-- The unique inlet port of sink `j`. -/
  | sink (j : Fin s)
  deriving DecidableEq

/-- Vertices of a mixing graph with `s` sources, `m` internal micro-mixers, and `s` sinks. -/
inductive Vertex (s m : ℕ) : Type
  /-- Fluid dispenser (source) vertex. -/
  | source (i : Fin s)
  /-- Internal 1-1 micro-mixer vertex. -/
  | mixer (u : Fin m)
  /-- Fluid collector (sink) vertex. -/
  | sink (j : Fin s)
  deriving DecidableEq

/-- The vertex owning an output port. -/
def OutPort.vertex {s m : ℕ} : OutPort s m → Vertex s m
  | .source i => .source i
  | .mixer u _ => .mixer u

/-- The vertex owning an input port. -/
def InPort.vertex {s m : ℕ} : InPort s m → Vertex s m
  | .mixer u _ => .mixer u
  | .sink j => .sink j

/-- Topological rank of a vertex: sources at `0`, mixers at `u + 1`, sinks at `m + 1`. -/
def Vertex.rank {s m : ℕ} : Vertex s m → ℕ
  | .source _ => 0
  | .mixer u => u.val + 1
  | .sink _ => m + 1

/-- Equivalence between `OutPort s m` and `Fin s ⊕ (Fin m × Fin 2)`. -/
@[expose] def OutPort.equivSum (s m : ℕ) : OutPort s m ≃ Fin s ⊕ (Fin m × Fin 2) where
  toFun
    | .source i => .inl i
    | .mixer u p => .inr (u, p)
  invFun
    | .inl i => .source i
    | .inr (u, p) => .mixer u p
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with i | ⟨u, p⟩ <;> rfl

theorem OutPort.equivSum_source (s m : ℕ) (i : Fin s) :
    OutPort.equivSum s m (.source i) = .inl i := rfl

theorem OutPort.equivSum_mixer (s m : ℕ) (u : Fin m) (p : Fin 2) :
    OutPort.equivSum s m (.mixer u p) = .inr (u, p) := rfl

theorem OutPort.equivSum_symm_inl (s m : ℕ) (i : Fin s) :
    (OutPort.equivSum s m).symm (.inl i) = .source i := rfl

theorem OutPort.equivSum_symm_inr (s m : ℕ) (u : Fin m) (p : Fin 2) :
    (OutPort.equivSum s m).symm (.inr (u, p)) = .mixer u p := rfl

/-- Equivalence between `InPort s m` and `(Fin m × Fin 2) ⊕ Fin s`. -/
@[expose] def InPort.equivSum (s m : ℕ) : InPort s m ≃ (Fin m × Fin 2) ⊕ Fin s where
  toFun
    | .mixer u p => .inl (u, p)
    | .sink j => .inr j
  invFun
    | .inl (u, p) => .mixer u p
    | .inr j => .sink j
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with ⟨u, p⟩ | j <;> rfl

theorem InPort.equivSum_mixer (s m : ℕ) (u : Fin m) (p : Fin 2) :
    InPort.equivSum s m (.mixer u p) = .inl (u, p) := rfl

theorem InPort.equivSum_sink (s m : ℕ) (j : Fin s) :
    InPort.equivSum s m (.sink j) = .inr j := rfl

theorem InPort.equivSum_symm_inl (s m : ℕ) (u : Fin m) (p : Fin 2) :
    (InPort.equivSum s m).symm (.inl (u, p)) = .mixer u p := rfl

theorem InPort.equivSum_symm_inr (s m : ℕ) (j : Fin s) :
    (InPort.equivSum s m).symm (.inr j) = .sink j := rfl

private local instance instFintypeOutPort (s m : ℕ) : Fintype (OutPort s m) :=
  Fintype.ofEquiv _ (OutPort.equivSum s m).symm

/-- A *mixing graph* (Sections 1–2): a finite acyclic directed multigraph whose sources have
in-degree `0` and out-degree `1`, internal micro-mixers have in-degree `2` and out-degree `2`,
and sinks have in-degree `1` and out-degree `0`, with source concentrations `sourceLabel`
and edges given by a bijection `edge : OutPort numSources numMixers ≃ InPort numSources numMixers`
respecting the topological ordering of internal micro-mixers. -/
structure MixingGraph where
  /-- Number of source nodes (also equal to the number of sink nodes). -/
  numSources : ℕ
  /-- Number of internal 1-1 micro-mixer nodes. -/
  numMixers : ℕ
  /-- Concentration label of each source node. -/
  sourceLabel : Fin numSources → ℚ
  /-- Directed channels matching outlet ports bijectively to inlet ports. -/
  edge : OutPort numSources numMixers ≃ InPort numSources numMixers
  /-- Topological acyclicity: every channel between mixers goes from a smaller to a larger index. -/
  acyclic : ∀ (u : Fin numMixers) (p : Fin 2) (v : Fin numMixers) (q : Fin 2),
    edge (.mixer u p) = .mixer v q → u.val < v.val

/-- Multiset count commutes with injective `Multiset.map`. -/
theorem multiset_count_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Multiset α) (f : α → β) (hf : Function.Injective f) (a : α) :
    (s.map f).count (f a) = s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp only [Multiset.map_cons, Multiset.count_cons, ih, hf.eq_iff]

namespace MixingGraph

/-- Number of sink nodes of a mixing graph (always equal to `numSources`). -/
def numSinks (G : MixingGraph) : ℕ := G.numSources

/-- Total number of vertices `|V(G)| = numSources + numMixers + numSinks`. -/
def numVertices (G : MixingGraph) : ℕ := 2 * G.numSources + G.numMixers

/-- Number of waste droplets when producing a single-droplet target: `numSinks - 1`. -/
def waste (G : MixingGraph) : ℕ := G.numSources - 1

theorem numSinks_eq_numSources (G : MixingGraph) : G.numSinks = G.numSources := by rfl

theorem numVertices_eq (G : MixingGraph) : G.numVertices = 2 * G.numSources + G.numMixers := by rfl

theorem waste_eq (G : MixingGraph) : G.waste = G.numSources - 1 := by rfl

/-- The underlying directed graph on `Vertex G.numSources G.numMixers` as a Mathlib `Digraph`. -/
def toDigraph (G : MixingGraph) : Digraph (Vertex G.numSources G.numMixers) where
  Adj x y := ∃ p : OutPort G.numSources G.numMixers, p.vertex = x ∧ (G.edge p).vertex = y

/-- Every directed edge of `G.toDigraph` strictly increases topological vertex rank. -/
theorem rank_lt_of_adj (G : MixingGraph) {x y : Vertex G.numSources G.numMixers}
    (h : G.toDigraph.Adj x y) : x.rank < y.rank := by
  rcases h with ⟨p, rfl, rfl⟩
  cases p with
  | source i =>
    cases G.edge (.source i) with
    | mixer v q => simp [OutPort.vertex, InPort.vertex, Vertex.rank]
    | sink j => simp [OutPort.vertex, InPort.vertex, Vertex.rank]
  | mixer u p =>
    cases hq : G.edge (.mixer u p) with
    | mixer v q =>
      have hlt := G.acyclic u p v q hq
      simp only [OutPort.vertex, InPort.vertex, Vertex.rank]
      omega
    | sink j =>
      simp only [OutPort.vertex, InPort.vertex, Vertex.rank]
      omega

/-- Every mixing graph is strictly acyclic: no vertex has a nonempty directed cycle to itself. -/
theorem toDigraph_acyclic (G : MixingGraph) (x : Vertex G.numSources G.numMixers) :
    ¬ Relation.TransGen G.toDigraph.Adj x x := by
  have hlt : ∀ {a b}, Relation.TransGen G.toDigraph.Adj a b → a.rank < b.rank := by
    intro a b hab
    induction hab with
    | single h => exact G.rank_lt_of_adj h
    | tail _ h ih => exact lt_trans ih (G.rank_lt_of_adj h)
  intro hcyc
  exact (lt_irrefl x.rank) (hlt hcyc)

/-- Concentration label of an internal micro-mixer `u`, computed recursively in topological order
as the average `(a + b) / 2` of the concentrations arriving at its two inlet ports. -/
def mixerLabel (G : MixingGraph) (u : Fin G.numMixers) : ℚ :=
  let c0 := match h0 : G.edge.symm (.mixer u 0) with
    | .source i => G.sourceLabel i
    | .mixer v _ =>
      have : v.val < u.val := G.acyclic v _ u 0 (by rw [← h0, Equiv.apply_symm_apply])
      G.mixerLabel v
  let c1 := match h1 : G.edge.symm (.mixer u 1) with
    | .source i => G.sourceLabel i
    | .mixer v _ =>
      have : v.val < u.val := G.acyclic v _ u 1 (by rw [← h1, Equiv.apply_symm_apply])
      G.mixerLabel v
  (c0 + c1) / 2
termination_by u.val

/-- Concentration flowing out of an output port `p`. -/
def outPortLabel (G : MixingGraph) : OutPort G.numSources G.numMixers → ℚ
  | .source i => G.sourceLabel i
  | .mixer u _ => G.mixerLabel u

/-- Concentration arriving at sink `j`. -/
def sinkLabel (G : MixingGraph) (j : Fin G.numSources) : ℚ :=
  G.outPortLabel (G.edge.symm (.sink j))

/-- Concentration label of every vertex of `G`. -/
def label (G : MixingGraph) : Vertex G.numSources G.numMixers → ℚ
  | .source i => G.sourceLabel i
  | .mixer u => G.mixerLabel u
  | .sink j => G.sinkLabel j

theorem outPortLabel_source (G : MixingGraph) (i : Fin G.numSources) :
    G.outPortLabel (.source i) = G.sourceLabel i := by rfl

theorem outPortLabel_mixer (G : MixingGraph) (u : Fin G.numMixers) (p : Fin 2) :
    G.outPortLabel (.mixer u p) = G.mixerLabel u := by rfl

theorem sinkLabel_eq_outPortLabel (G : MixingGraph) (j : Fin G.numSources) :
    G.sinkLabel j = G.outPortLabel (G.edge.symm (.sink j)) := by rfl

/-- A micro-mixer's label equals the average of the concentrations on its two inlet channels. -/
theorem mixerLabel_eq (G : MixingGraph) (u : Fin G.numMixers) :
    G.mixerLabel u =
      (G.outPortLabel (G.edge.symm (.mixer u 0)) +
        G.outPortLabel (G.edge.symm (.mixer u 1))) / 2 := by
  rw [mixerLabel]
  split <;> split <;> simp_all [outPortLabel]

/-- Input configuration (multiset of source concentration labels). -/
def inputConfig (G : MixingGraph) : Configuration :=
  (Finset.univ : Finset (Fin G.numSources)).val.map G.sourceLabel

/-- Output configuration (multiset of sink concentration labels). -/
def outputConfig (G : MixingGraph) : Configuration :=
  (Finset.univ : Finset (Fin G.numSources)).val.map G.sinkLabel

theorem inputConfig_eq_map (G : MixingGraph) :
    G.inputConfig = (Finset.univ : Finset (Fin G.numSources)).val.map G.sourceLabel := by rfl

theorem outputConfig_eq_map (G : MixingGraph) :
    G.outputConfig = (Finset.univ : Finset (Fin G.numSources)).val.map G.sinkLabel := by rfl

/-- A mixing graph has binary inputs if every source droplet is pure buffer (`0`) or reactant (`1`).
-/
def HasBinaryInputs (G : MixingGraph) : Prop :=
  ∀ i : Fin G.numSources, G.sourceLabel i = 0 ∨ G.sourceLabel i = 1

/-- A mixing graph produces target concentration `t` if `t` appears among its sink labels. -/
def Produces (G : MixingGraph) (t : ℚ) : Prop :=
  t ∈ G.outputConfig

theorem produces_iff (G : MixingGraph) (t : ℚ) : G.Produces t ↔ t ∈ G.outputConfig := by rfl

theorem card_inputConfig (G : MixingGraph) : Multiset.card G.inputConfig = G.numSources := by
  simp [inputConfig]

theorem card_outputConfig (G : MixingGraph) : Multiset.card G.outputConfig = G.numSources := by
  simp [outputConfig]

theorem mem_inputConfig_iff (G : MixingGraph) (x : ℚ) :
    x ∈ G.inputConfig ↔ ∃ i : Fin G.numSources, G.sourceLabel i = x := by
  simp [inputConfig]

theorem mem_outputConfig_iff (G : MixingGraph) (x : ℚ) :
    x ∈ G.outputConfig ↔ ∃ j : Fin G.numSources, G.sinkLabel j = x := by
  simp [outputConfig]

theorem hasBinaryInputs_iff_forall_mem (G : MixingGraph) :
    G.HasBinaryInputs ↔ ∀ x ∈ G.inputConfig, x = 0 ∨ x = 1 := by
  simp [HasBinaryInputs, mem_inputConfig_iff]

/-- A binary-input mixing graph's input multiset equals `{k₀ : 0, k₁ : 1}`. -/
theorem inputConfig_eq_replicate_of_binary {G : MixingGraph} (hbin : G.HasBinaryInputs) :
    G.inputConfig =
      Multiset.replicate (G.inputConfig.count 0) (0 : ℚ) +
        Multiset.replicate (G.inputConfig.count 1) (1 : ℚ) := by
  have hmem := (hasBinaryInputs_iff_forall_mem G).mp hbin
  rw [Multiset.ext]
  intro a
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases ha0 : a = 0
  · subst ha0; norm_num
  · by_cases ha1 : a = 1
    · subst ha1; norm_num
    · have hnot : a ∉ G.inputConfig := by
        intro hm
        rcases hmem a hm with rfl | rfl <;> contradiction
      rw [Multiset.count_eq_zero.mpr hnot]
      have hne0 : (0 : ℚ) ≠ a := Ne.symm ha0
      have hne1 : (1 : ℚ) ≠ a := Ne.symm ha1
      simp [hne0, hne1]

/-- For a binary-input mixing graph, the sum of the `0`- and `1`-input counts equals `numSources`.
-/
theorem count_zero_add_count_one_eq_numSources {G : MixingGraph} (hbin : G.HasBinaryInputs) :
    G.inputConfig.count 0 + G.inputConfig.count 1 = G.numSources := by
  have hcard := congrArg Multiset.card (inputConfig_eq_replicate_of_binary hbin)
  rw [card_inputConfig, Multiset.card_add, Multiset.card_replicate,
    Multiset.card_replicate] at hcard
  exact hcard.symm

/-! ### Topological Cut Execution and Global Invariants -/

private def isProducedBefore {s m : ℕ} (k : ℕ) : OutPort s m → Prop
  | .source _ => True
  | .mixer u _ => u.val < k

private def isConsumedAtOrAfter {s m : ℕ} (k : ℕ) : InPort s m → Prop
  | .mixer v _ => k ≤ v.val
  | .sink _ => True

private instance instDecidableIsProducedBefore {s m : ℕ} (k : ℕ) :
    DecidablePred (isProducedBefore (s := s) (m := m) k) := by
  intro p
  cases p <;> unfold isProducedBefore <;> infer_instance

private instance instDecidableIsConsumedAtOrAfter {s m : ℕ} (k : ℕ) :
    DecidablePred (isConsumedAtOrAfter (s := s) (m := m) k) := by
  intro q
  cases q <;> unfold isConsumedAtOrAfter <;> infer_instance

private def cutOutPorts (G : MixingGraph) (k : ℕ) : Finset (OutPort G.numSources G.numMixers) :=
  Finset.univ.filter fun p => isProducedBefore k p ∧ isConsumedAtOrAfter k (G.edge p)

private def cutConfig (G : MixingGraph) (k : ℕ) : Configuration :=
  (cutOutPorts G k).val.map G.outPortLabel

private theorem cutConfig_zero (G : MixingGraph) : cutConfig G 0 = G.inputConfig := by
  have hcut : cutOutPorts G 0 = Finset.univ.map ⟨OutPort.source, fun _ _ h => by cases h; rfl⟩ := by
    ext p
    simp only [cutOutPorts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hp, _⟩
      cases p with
      | source i => exact ⟨i, rfl⟩
      | mixer u _ => simp [isProducedBefore] at hp
    · rintro ⟨i, rfl⟩
      refine ⟨trivial, ?_⟩
      cases G.edge (.source i) <;> simp [isConsumedAtOrAfter]
  unfold cutConfig inputConfig
  rw [hcut, Finset.map_val, Multiset.map_map]
  rfl

private theorem cutConfig_end (G : MixingGraph) : cutConfig G G.numMixers = G.outputConfig := by
  have hcut : cutOutPorts G G.numMixers =
      Finset.univ.map
        ⟨fun j => G.edge.symm (.sink j), fun _ _ h => by
          have := G.edge.symm.injective h
          cases this; rfl⟩ := by
    ext p
    simp only [cutOutPorts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨_, hcons⟩
      cases hq : G.edge p with
      | mixer v q =>
        rw [hq] at hcons
        simp only [isConsumedAtOrAfter] at hcons
        omega
      | sink j =>
        refine ⟨j, ?_⟩
        change G.edge.symm (.sink j) = p
        rw [← hq, Equiv.symm_apply_apply]
    · rintro ⟨j, rfl⟩
      constructor
      · change isProducedBefore G.numMixers (G.edge.symm (.sink j))
        cases G.edge.symm (.sink j) with
        | source _ => trivial
        | mixer u _ => exact u.isLt
      · change isConsumedAtOrAfter G.numMixers (G.edge (G.edge.symm (.sink j)))
        simp [isConsumedAtOrAfter]
  unfold cutConfig outputConfig
  rw [hcut, Finset.map_val, Multiset.map_map]
  rfl

private theorem exists_step_cutConfig (G : MixingGraph) {k : ℕ} (hk : k < G.numMixers) :
    ∃ (rest : Configuration) (a b : ℚ),
      cutConfig G k = a ::ₘ b ::ₘ rest ∧
        cutConfig G (k + 1) = ((a + b) / 2) ::ₘ ((a + b) / 2) ::ₘ rest := by
  let u : Fin G.numMixers := ⟨k, hk⟩
  let p0 := G.edge.symm (.mixer u 0)
  let p1 := G.edge.symm (.mixer u 1)
  let q0 : OutPort G.numSources G.numMixers := .mixer u 0
  let q1 : OutPort G.numSources G.numMixers := .mixer u 1
  have hpne : p0 ≠ p1 := by
    intro h
    have := G.edge.symm.injective h
    cases this
  have hqne : q0 ≠ q1 := by intro h; simp [q0, q1] at h
  have hp0_mem : p0 ∈ cutOutPorts G k := by
    simp only [cutOutPorts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · cases hp : p0 with
      | source _ => trivial
      | mixer w r =>
        exact G.acyclic w r u 0 (by rw [← hp, Equiv.apply_symm_apply])
    · change isConsumedAtOrAfter k (G.edge (G.edge.symm (.mixer u 0)))
      simp [isConsumedAtOrAfter, u]
  have hp1_mem : p1 ∈ cutOutPorts G k := by
    simp only [cutOutPorts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · cases hp : p1 with
      | source _ => trivial
      | mixer w r =>
        exact G.acyclic w r u 1 (by rw [← hp, Equiv.apply_symm_apply])
    · change isConsumedAtOrAfter k (G.edge (G.edge.symm (.mixer u 1)))
      simp [isConsumedAtOrAfter, u]
  have hq0_not : q0 ∉ cutOutPorts G k := by
    intro h
    rw [cutOutPorts, Finset.mem_filter] at h
    exact lt_irrefl k h.2.1
  have hq1_not : q1 ∉ cutOutPorts G k := by
    intro h
    rw [cutOutPorts, Finset.mem_filter] at h
    exact lt_irrefl k h.2.1
  have hq0_mem : q0 ∈ cutOutPorts G (k + 1) := by
    simp only [cutOutPorts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · simp [isProducedBefore, q0, u]
    · cases he : G.edge q0 with
      | sink _ => trivial
      | mixer v r =>
        have hlt := G.acyclic u 0 v r he
        simp only [u] at hlt
        simp only [isConsumedAtOrAfter]
        omega
  have hq1_mem : q1 ∈ cutOutPorts G (k + 1) := by
    simp only [cutOutPorts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · simp [isProducedBefore, q1, u]
    · cases he : G.edge q1 with
      | sink _ => trivial
      | mixer v r =>
        have hlt := G.acyclic u 1 v r he
        simp only [u] at hlt
        simp only [isConsumedAtOrAfter]
        omega
  let R : Finset (OutPort G.numSources G.numMixers) := (cutOutPorts G k).erase p0 |>.erase p1
  have hp0_not_R : p0 ∉ R := by simp [R]
  have hp1_not_R : p1 ∉ R := by simp [R]
  have hq0_not_R : q0 ∉ R := fun h => hq0_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hq1_not_R : q1 ∉ R := fun h => hq1_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hRk : cutOutPorts G k = insert p0 (insert p1 R) := by
    ext x
    simp only [R, Finset.mem_insert, Finset.mem_erase]
    by_cases hx0 : x = p0
    · subst hx0; simp [hp0_mem]
    · by_cases hx1 : x = p1
      · subst hx1; simp [hp1_mem, hx0]
      · simp [hx0, hx1]
  have hRk1 : cutOutPorts G (k + 1) = insert q0 (insert q1 R) := by
    ext x
    simp only [R, Finset.mem_insert, Finset.mem_erase]
    by_cases hxq0 : x = q0
    · subst hxq0; simp [hq0_mem]
    · by_cases hxq1 : x = q1
      · subst hxq1; simp [hq1_mem, hxq0]
      · simp only [hxq0, hxq1, false_or]
        constructor
        · intro hx
          simp only [cutOutPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hx_ne_p0 : x ≠ p0 := by
            intro h; subst h
            have hcons := hx.2
            change isConsumedAtOrAfter (k + 1) (G.edge (G.edge.symm (.mixer u 0))) at hcons
            simp only [Equiv.apply_symm_apply, isConsumedAtOrAfter, u] at hcons
            omega
          have hx_ne_p1 : x ≠ p1 := by
            intro h; subst h
            have hcons := hx.2
            change isConsumedAtOrAfter (k + 1) (G.edge (G.edge.symm (.mixer u 1))) at hcons
            simp only [Equiv.apply_symm_apply, isConsumedAtOrAfter, u] at hcons
            omega
          refine ⟨hx_ne_p1, hx_ne_p0, ?_, ?_⟩
          · cases x with
            | source _ => trivial
            | mixer w r =>
              have hlt : w.val < k + 1 := hx.1
              have hne : w ≠ u := by
                intro hw; subst hw
                fin_cases r
                · exact hxq0 rfl
                · exact hxq1 rfl
              have hval_ne : w.val ≠ k := fun h => hne (Fin.ext h)
              change w.val < k
              omega
          · cases he : G.edge x with
            | sink _ => trivial
            | mixer v r =>
              rw [he] at hx
              have hge : k + 1 ≤ v.val := hx.2
              change k ≤ v.val
              omega
        · rintro ⟨hx_ne_p1, hx_ne_p0, hx⟩
          simp only [cutOutPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          constructor
          · cases x with
            | source _ => trivial
            | mixer w r =>
              have hlt : w.val < k := hx.1
              change w.val < k + 1
              omega
          · cases he : G.edge x with
            | sink _ => trivial
            | mixer v r =>
              rw [he] at hx
              have hge : k ≤ v.val := hx.2
              have hne_vu : v ≠ u := by
                intro hv; subst hv
                fin_cases r
                · exact hx_ne_p0 (G.edge.injective (by simpa [p0] using he))
                · exact hx_ne_p1 (G.edge.injective (by simpa [p1] using he))
              have hval_ne : v.val ≠ k := fun h => hne_vu (Fin.ext h)
              change k + 1 ≤ v.val
              omega
  refine ⟨R.val.map G.outPortLabel, G.outPortLabel p0, G.outPortLabel p1, ?_, ?_⟩
  · unfold cutConfig
    rw [hRk]
    have hp0_not_ins : p0 ∉ insert p1 R := by simp [hpne, hp0_not_R]
    rw [Finset.insert_val_of_notMem hp0_not_ins, Finset.insert_val_of_notMem hp1_not_R]
    simp
  · unfold cutConfig
    rw [hRk1]
    have hq0_not_ins : q0 ∉ insert q1 R := by simp [hqne, hq0_not_R]
    rw [Finset.insert_val_of_notMem hq0_not_ins, Finset.insert_val_of_notMem hq1_not_R]
    have hqlab0 : G.outPortLabel q0 = (G.outPortLabel p0 + G.outPortLabel p1) / 2 :=
      G.mixerLabel_eq u
    have hqlab1 : G.outPortLabel q1 = (G.outPortLabel p0 + G.outPortLabel p1) / 2 :=
      G.mixerLabel_eq u
    simp [hqlab0, hqlab1]

/-- Generic induction principle along the sequential 1-1 mixing steps of any mixing graph. -/
theorem cut_induction (G : MixingGraph) (P : Configuration → Prop)
    (hinit : P G.inputConfig)
    (hstep : ∀ (rest : Configuration) (a b : ℚ),
      P (a ::ₘ b ::ₘ rest) → P (((a + b) / 2) ::ₘ ((a + b) / 2) ::ₘ rest)) :
    P G.outputConfig := by
  have hcut : ∀ k ≤ G.numMixers, P (cutConfig G k) := by
    intro k hk
    induction k with
    | zero => rwa [cutConfig_zero]
    | succ n ih =>
      rcases exists_step_cutConfig G (k := n) (by omega) with ⟨rest, a, b, h1, h2⟩
      rw [h2]
      apply hstep rest a b
      rw [← h1]
      exact ih (by omega)
  rw [← cutConfig_end]
  exact hcut G.numMixers le_rfl

/-- Reactant conservation: the sum of sink concentrations equals the sum of source concentrations.
-/
theorem sum_outputConfig_eq_sum_inputConfig (G : MixingGraph) :
    G.outputConfig.sum = G.inputConfig.sum := by
  apply G.cut_induction (fun M => M.sum = G.inputConfig.sum) rfl
  intro rest a b ih
  simp only [Multiset.sum_cons] at ih ⊢
  linarith

/-- If every source concentration lies in `[0, 1]`, then every sink concentration lies in `[0, 1]`.
-/
theorem outputConfig_mem_Icc_zero_one (G : MixingGraph)
    (hin : ∀ x ∈ G.inputConfig, 0 ≤ x ∧ x ≤ 1) :
    ∀ x ∈ G.outputConfig, 0 ≤ x ∧ x ≤ 1 := by
  apply G.cut_induction (fun M => ∀ x ∈ M, 0 ≤ x ∧ x ≤ 1) hin
  intro rest a b ih x hx
  have ha := ih a (Multiset.mem_cons_self a _)
  have hb := ih b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b _))
  simp only [Multiset.mem_cons] at hx
  rcases hx with rfl | rfl | hr
  · constructor <;> linarith
  · constructor <;> linarith
  · exact ih x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))

/-- If every source concentration is binary (`0` or `1`), then every sink concentration lies in
`[0, 1]` and is dyadic. -/
theorem outputConfig_dyadic_of_binary {G : MixingGraph} (hbin : G.HasBinaryInputs) :
    ∀ x ∈ G.outputConfig, IsDyadic x ∧ 0 ≤ x ∧ x ≤ 1 := by
  apply G.cut_induction (fun M => ∀ x ∈ M, IsDyadic x ∧ 0 ≤ x ∧ x ≤ 1)
  · intro x hx
    rcases (hasBinaryInputs_iff_forall_mem G).mp hbin x hx with rfl | rfl
    · exact ⟨isDyadic_zero, by norm_num, by norm_num⟩
    · exact ⟨isDyadic_one, by norm_num, by norm_num⟩
  · intro rest a b ih x hx
    have ha := ih a (Multiset.mem_cons_self a _)
    have hb := ih b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b _))
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hr
    · exact ⟨ha.1.avg hb.1, by linarith, by linarith⟩
    · exact ⟨ha.1.avg hb.1, by linarith, by linarith⟩
    · exact ih x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))

/-- Any binary-input mixing graph producing a strictly positive output must have at least one `1`
input droplet. -/
theorem one_le_count_one_of_pos_output {G : MixingGraph} (hbin : G.HasBinaryInputs)
    {t : ℚ} (ht : G.Produces t) (h0 : 0 < t) : 1 ≤ G.inputConfig.count 1 := by
  by_contra hlt
  have hc1 : G.inputConfig.count 1 = 0 := by omega
  have hsum_in : G.inputConfig.sum = 0 := by
    rw [inputConfig_eq_replicate_of_binary hbin, hc1]
    simp
  have hsum_out : G.outputConfig.sum = 0 := by
    rw [sum_outputConfig_eq_sum_inputConfig, hsum_in]
  have hnonneg : ∀ x ∈ G.outputConfig, 0 ≤ x :=
    fun x hx => (outputConfig_dyadic_of_binary hbin x hx).2.1
  have ht0 : t = 0 := by
    have hsplit : ∃ rest, G.outputConfig = t ::ₘ rest := Multiset.exists_cons_of_mem ht
    rcases hsplit with ⟨rest, hrest⟩
    rw [hrest, Multiset.sum_cons] at hsum_out
    have hrest_nonneg : 0 ≤ rest.sum :=
      Multiset.sum_nonneg (fun x hx => hnonneg x (by rw [hrest]; exact Multiset.mem_cons_of_mem hx))
    linarith
  linarith

/-- Buffer-consumption lower bound: in any binary-input mixing graph with `k₀` input droplets of
concentration `0`, every strictly positive output droplet `x` satisfies `1 / 2 ^ k₀ ≤ x`. -/
theorem pow_neg_count_zero_le_of_pos_output {G : MixingGraph} (hbin : G.HasBinaryInputs)
    {x : ℚ} (hx : x ∈ G.outputConfig) (hpos : 0 < x) :
    1 / (2 : ℚ) ^ (G.inputConfig.count 0) ≤ x := by
  set k0 := G.inputConfig.count 0
  have hinv :
      (∀ y ∈ G.outputConfig, 0 ≤ y) ∧
        G.outputConfig.count 0 ≤ k0 ∧
        ∀ y ∈ G.outputConfig, 0 < y → 1 / (2 : ℚ) ^ (k0 - G.outputConfig.count 0) ≤ y := by
    apply G.cut_induction
      (fun M => (∀ y ∈ M, 0 ≤ y) ∧ M.count 0 ≤ k0 ∧
        ∀ y ∈ M, 0 < y → 1 / (2 : ℚ) ^ (k0 - M.count 0) ≤ y)
    · refine ⟨?_, le_rfl, ?_⟩
      · intro y hy
        rcases (hasBinaryInputs_iff_forall_mem G).mp hbin y hy with rfl | rfl <;> norm_num
      · intro y hy hypos
        rcases (hasBinaryInputs_iff_forall_mem G).mp hbin y hy with rfl | rfl
        · linarith
        · simp [k0]
    · intro rest a b ⟨hnn, hle, hlb⟩
      have ha_nn : 0 ≤ a := hnn a (Multiset.mem_cons_self a _)
      have hb_nn : 0 ≤ b := hnn b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b _))
      have hnn' : ∀ y ∈ ((a + b) / 2) ::ₘ ((a + b) / 2) ::ₘ rest, 0 ≤ y := by
        intro y hy
        simp only [Multiset.mem_cons] at hy
        rcases hy with rfl | rfl | hr
        · linarith
        · linarith
        · exact hnn y (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))
      by_cases ha0 : a = 0
      · subst ha0
        by_cases hb0 : b = 0
        · subst hb0
          have hceq :
              (((0 + 0) / 2 : ℚ) ::ₘ ((0 + 0) / 2) ::ₘ rest).count 0 =
                (0 ::ₘ 0 ::ₘ rest).count 0 := by norm_num
          refine ⟨hnn', by omega, ?_⟩
          intro y hy hypos
          rw [hceq]
          simp only [Multiset.mem_cons] at hy
          rcases hy with rfl | rfl | hr
          · norm_num at hypos
          · norm_num at hypos
          · exact hlb y (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr)) hypos
        · have hbpos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
          have hmid_ne : b / 2 ≠ 0 := by linarith
          have hcdrop : (0 ::ₘ b ::ₘ rest).count 0 = rest.count 0 + 1 := by
            simp [Ne.symm hb0]
          have hcnew :
              (((0 + b) / 2) ::ₘ ((0 + b) / 2) ::ₘ rest).count 0 = rest.count 0 := by
            simp [Ne.symm hmid_ne]
          have hsub :
              k0 - (((0 + b) / 2) ::ₘ ((0 + b) / 2) ::ₘ rest).count 0 =
                (k0 - (0 ::ₘ b ::ₘ rest).count 0) + 1 := by omega
          refine ⟨hnn', by omega, ?_⟩
          intro y hy hypos
          rw [hsub, pow_succ]
          have hstep_le : 1 / ((2 : ℚ) ^ (k0 - (0 ::ₘ b ::ₘ rest).count 0) * 2) ≤
              1 / (2 : ℚ) ^ (k0 - (0 ::ₘ b ::ₘ rest).count 0) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [show (0 : ℚ) < (2 : ℚ) ^ (k0 - (0 ::ₘ b ::ₘ rest).count 0) by positivity]
          have hb_lb := hlb b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b _)) hbpos
          have hhalf : 1 / ((2 : ℚ) ^ (k0 - (0 ::ₘ b ::ₘ rest).count 0) * 2) =
              (1 / (2 : ℚ) ^ (k0 - (0 ::ₘ b ::ₘ rest).count 0)) / 2 := by ring
          simp only [Multiset.mem_cons] at hy
          rcases hy with rfl | rfl | hr
          · rw [hhalf]; linarith
          · rw [hhalf]; linarith
          · exact le_trans hstep_le
              (hlb y (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr)) hypos)
      · have hapos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
        by_cases hb0 : b = 0
        · subst hb0
          have hmid_ne : a / 2 ≠ 0 := by linarith
          have hcdrop : (a ::ₘ 0 ::ₘ rest).count 0 = rest.count 0 + 1 := by
            simp [Ne.symm ha0]
          have hcnew :
              (((a + 0) / 2) ::ₘ ((a + 0) / 2) ::ₘ rest).count 0 = rest.count 0 := by
            simp [Ne.symm hmid_ne]
          have hsub :
              k0 - (((a + 0) / 2) ::ₘ ((a + 0) / 2) ::ₘ rest).count 0 =
                (k0 - (a ::ₘ 0 ::ₘ rest).count 0) + 1 := by omega
          refine ⟨hnn', by omega, ?_⟩
          intro y hy hypos
          rw [hsub, pow_succ]
          have hstep_le : 1 / ((2 : ℚ) ^ (k0 - (a ::ₘ 0 ::ₘ rest).count 0) * 2) ≤
              1 / (2 : ℚ) ^ (k0 - (a ::ₘ 0 ::ₘ rest).count 0) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [show (0 : ℚ) < (2 : ℚ) ^ (k0 - (a ::ₘ 0 ::ₘ rest).count 0) by positivity]
          have ha_lb := hlb a (Multiset.mem_cons_self a _) hapos
          have hhalf : 1 / ((2 : ℚ) ^ (k0 - (a ::ₘ 0 ::ₘ rest).count 0) * 2) =
              (1 / (2 : ℚ) ^ (k0 - (a ::ₘ 0 ::ₘ rest).count 0)) / 2 := by ring
          simp only [Multiset.mem_cons] at hy
          rcases hy with rfl | rfl | hr
          · rw [hhalf]; linarith
          · rw [hhalf]; linarith
          · exact le_trans hstep_le
              (hlb y (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr)) hypos)
        · have hbpos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
          have hmid_ne : (a + b) / 2 ≠ 0 := by linarith
          have hceq :
              (((a + b) / 2) ::ₘ ((a + b) / 2) ::ₘ rest).count 0 =
                (a ::ₘ b ::ₘ rest).count 0 := by
            simp [Ne.symm ha0, Ne.symm hb0, Ne.symm hmid_ne]
          refine ⟨hnn', by omega, ?_⟩
          intro y hy hypos
          rw [hceq]
          have ha_lb := hlb a (Multiset.mem_cons_self a _) hapos
          have hb_lb := hlb b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b _)) hbpos
          simp only [Multiset.mem_cons] at hy
          rcases hy with rfl | rfl | hr
          · linarith
          · linarith
          · exact hlb y (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr)) hypos
  have hpow_le : (2 : ℚ) ^ (k0 - G.outputConfig.count 0) ≤ (2 : ℚ) ^ k0 := by
    have hnat : 2 ^ (k0 - G.outputConfig.count 0) ≤ 2 ^ k0 :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    exact_mod_cast hnat
  have hdiv_le : 1 / (2 : ℚ) ^ k0 ≤ 1 / (2 : ℚ) ^ (k0 - G.outputConfig.count 0) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact le_trans hdiv_le (hinv.2.2 x hx hpos)

/-- Single-reactant feasibility bound (used in Claim 1): a binary-input mixing graph with at most
one reactant (`1`) source droplet cannot produce any concentration strictly in `(1 / 2, 1)`. -/
theorem not_mem_open_half_one_of_count_one_le_one {G : MixingGraph} (hbin : G.HasBinaryInputs)
    (hk1 : G.inputConfig.count 1 ≤ 1) {t : ℚ} (ht : t ∈ G.outputConfig) :
    ¬ (1 / 2 < t ∧ t < 1) := by
  have hinv :
      (∀ x ∈ G.outputConfig, x ≤ 1 / 2) ∨
        (G.outputConfig.count 1 ≤ 1 ∧ ∀ x ∈ G.outputConfig, x = 0 ∨ x = 1) := by
    apply G.cut_induction
      (fun M => (∀ x ∈ M, x ≤ 1 / 2) ∨ (M.count 1 ≤ 1 ∧ ∀ x ∈ M, x = 0 ∨ x = 1))
    · exact Or.inr ⟨hk1, (hasBinaryInputs_iff_forall_mem G).mp hbin⟩
    · intro rest a b ih
      rcases ih with hle | ⟨hc1, h01⟩
      · left
        intro x hx
        have ha := hle a (Multiset.mem_cons_self a _)
        have hb := hle b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b _))
        simp only [Multiset.mem_cons] at hx
        rcases hx with rfl | rfl | hr
        · linarith
        · linarith
        · exact hle x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))
      · have ha01 := h01 a (Multiset.mem_cons_self a _)
        have hb01 := h01 b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b _))
        rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl
        · right
          refine ⟨?_, ?_⟩
          · have h1 :
                (((0 + 0) / 2 : ℚ) ::ₘ ((0 + 0) / 2) ::ₘ rest).count 1 =
                  (0 ::ₘ 0 ::ₘ rest).count 1 := by norm_num
            omega
          · intro x hx
            simp only [Multiset.mem_cons] at hx
            rcases hx with rfl | rfl | hr
            · left; norm_num
            · left; norm_num
            · exact h01 x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))
        · left
          have hrest_zero : ∀ x ∈ rest, x = 0 := by
            intro x hx
            rcases h01 x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)) with rfl | rfl
            · rfl
            · exfalso
              have hpos : 1 ≤ rest.count 1 := Multiset.count_pos.mpr hx
              have hadd : (0 ::ₘ 1 ::ₘ rest).count 1 = rest.count 1 + 1 := by simp
              omega
          intro x hx
          simp only [Multiset.mem_cons] at hx
          rcases hx with rfl | rfl | hr
          · norm_num
          · norm_num
          · rw [hrest_zero x hr]; norm_num
        · left
          have hrest_zero : ∀ x ∈ rest, x = 0 := by
            intro x hx
            rcases h01 x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)) with rfl | rfl
            · rfl
            · exfalso
              have hpos : 1 ≤ rest.count 1 := Multiset.count_pos.mpr hx
              have hadd : (1 ::ₘ 0 ::ₘ rest).count 1 = rest.count 1 + 1 := by simp
              omega
          intro x hx
          simp only [Multiset.mem_cons] at hx
          rcases hx with rfl | rfl | hr
          · norm_num
          · norm_num
          · rw [hrest_zero x hr]; norm_num
        · exfalso
          have hadd : (1 ::ₘ 1 ::ₘ rest).count 1 = rest.count 1 + 2 := by simp
          omega
  rintro ⟨hlo, hhi⟩
  rcases hinv with hle | ⟨_, h01⟩
  · linarith [hle t ht]
  · rcases h01 t ht with rfl | rfl <;> linarith

/-! ### Affine Relabeling and Complement Symmetry -/

/-- Affine relabeling of a mixing graph: keeps the exact same vertices and edges while replacing
every concentration label `c` by `a + b * c` (Section 3, `G_{s+1}'` and `G_0'`). -/
def relabel (a b : ℚ) (G : MixingGraph) : MixingGraph where
  numSources := G.numSources
  numMixers := G.numMixers
  sourceLabel := fun i => a + b * G.sourceLabel i
  edge := G.edge
  acyclic := G.acyclic

theorem numSources_relabel (a b : ℚ) (G : MixingGraph) :
    (G.relabel a b).numSources = G.numSources := by rfl

theorem numMixers_relabel (a b : ℚ) (G : MixingGraph) :
    (G.relabel a b).numMixers = G.numMixers := by rfl

theorem numSinks_relabel (a b : ℚ) (G : MixingGraph) :
    (G.relabel a b).numSinks = G.numSinks := by rfl

theorem numVertices_relabel (a b : ℚ) (G : MixingGraph) :
    (G.relabel a b).numVertices = G.numVertices := by rfl

private theorem mixerLabel_relabel (a b : ℚ) (G : MixingGraph) (u : Fin G.numMixers) :
    (G.relabel a b).mixerLabel u = a + b * G.mixerLabel u := by
  induction hn : u.val using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    rw [mixerLabel_eq (G.relabel a b) u, mixerLabel_eq G u]
    have h0 : (G.relabel a b).outPortLabel ((G.relabel a b).edge.symm (.mixer u 0)) =
        a + b * G.outPortLabel (G.edge.symm (.mixer u 0)) := by
      change (G.relabel a b).outPortLabel (G.edge.symm (.mixer u 0)) =
        a + b * G.outPortLabel (G.edge.symm (.mixer u 0))
      cases hp : G.edge.symm (.mixer u 0) with
      | source i => rfl
      | mixer v r =>
        have hlt : v.val < n := by
          rw [← hn]
          exact G.acyclic v r u 0 (by rw [← hp, Equiv.apply_symm_apply])
        exact ih v.val hlt v rfl
    have h1 : (G.relabel a b).outPortLabel ((G.relabel a b).edge.symm (.mixer u 1)) =
        a + b * G.outPortLabel (G.edge.symm (.mixer u 1)) := by
      change (G.relabel a b).outPortLabel (G.edge.symm (.mixer u 1)) =
        a + b * G.outPortLabel (G.edge.symm (.mixer u 1))
      cases hp : G.edge.symm (.mixer u 1) with
      | source i => rfl
      | mixer v r =>
        have hlt : v.val < n := by
          rw [← hn]
          exact G.acyclic v r u 1 (by rw [← hp, Equiv.apply_symm_apply])
        exact ih v.val hlt v rfl
    rw [h0, h1]
    ring

private theorem outPortLabel_relabel (a b : ℚ) (G : MixingGraph)
    (p : OutPort G.numSources G.numMixers) :
    (G.relabel a b).outPortLabel p = a + b * G.outPortLabel p := by
  cases p with
  | source i => rfl
  | mixer u _ => exact mixerLabel_relabel a b G u

private theorem sinkLabel_relabel (a b : ℚ) (G : MixingGraph) (j : Fin G.numSources) :
    (G.relabel a b).sinkLabel j = a + b * G.sinkLabel j :=
  outPortLabel_relabel a b G (G.edge.symm (.sink j))

theorem inputConfig_relabel (a b : ℚ) (G : MixingGraph) :
    (G.relabel a b).inputConfig = G.inputConfig.map (fun c => a + b * c) := by
  simp only [inputConfig, relabel, Multiset.map_map]
  rfl

theorem outputConfig_relabel (a b : ℚ) (G : MixingGraph) :
    (G.relabel a b).outputConfig = G.outputConfig.map (fun c => a + b * c) := by
  simp only [outputConfig, Multiset.map_map]
  congr 1
  ext j
  exact sinkLabel_relabel a b G j

/-- Complement symmetry `c ↦ 1 - c` of a mixing graph (exchanging buffer `0` and reactant `1`). -/
def complement (G : MixingGraph) : MixingGraph :=
  G.relabel 1 (-1)

theorem numSources_complement (G : MixingGraph) : G.complement.numSources = G.numSources := by rfl

theorem numMixers_complement (G : MixingGraph) : G.complement.numMixers = G.numMixers := by rfl

theorem numSinks_complement (G : MixingGraph) : G.complement.numSinks = G.numSinks := by rfl

theorem numVertices_complement (G : MixingGraph) : G.complement.numVertices = G.numVertices := by
  rfl

theorem inputConfig_complement (G : MixingGraph) :
    G.complement.inputConfig = G.inputConfig.map (fun c => 1 - c) := by
  rw [complement, inputConfig_relabel]
  congr 1; ext c; ring

theorem outputConfig_complement (G : MixingGraph) :
    G.complement.outputConfig = G.outputConfig.map (fun c => 1 - c) := by
  rw [complement, outputConfig_relabel]
  congr 1; ext c; ring

theorem hasBinaryInputs_complement {G : MixingGraph} (hbin : G.HasBinaryInputs) :
    G.complement.HasBinaryInputs := by
  intro i
  rcases hbin i with h0 | h1
  · right; simp [complement, relabel, h0]
  · left; simp [complement, relabel, h1]

theorem count_zero_complement (G : MixingGraph) :
    G.complement.inputConfig.count 0 = G.inputConfig.count 1 := by
  rw [inputConfig_complement]
  have h : (G.inputConfig.map fun c => 1 - c).count 0 =
      (G.inputConfig.map fun c => 1 - c).count (1 - 1) := by norm_num
  rw [h]
  exact multiset_count_map_of_injective G.inputConfig (fun c => 1 - c)
    (fun x y hxy => by linarith) 1

theorem count_one_complement (G : MixingGraph) :
    G.complement.inputConfig.count 1 = G.inputConfig.count 0 := by
  rw [inputConfig_complement]
  have h : (G.inputConfig.map fun c => 1 - c).count 1 =
      (G.inputConfig.map fun c => 1 - c).count (1 - 0) := by norm_num
  rw [h]
  exact multiset_count_map_of_injective G.inputConfig (fun c => 1 - c)
    (fun x y hxy => by linarith) 0

/-- Reactant-consumption upper bound (symmetric to `pow_neg_count_zero_le_of_pos_output`):
in any binary-input mixing graph with `k₁` reactant inputs, every output `x < 1` satisfies
`1 / 2 ^ k₁ ≤ 1 - x`. -/
theorem pow_neg_count_one_le_one_sub_of_lt_one {G : MixingGraph} (hbin : G.HasBinaryInputs)
    {x : ℚ} (hx : x ∈ G.outputConfig) (hlt : x < 1) :
    1 / (2 : ℚ) ^ (G.inputConfig.count 1) ≤ 1 - x := by
  have hx' : 1 - x ∈ G.complement.outputConfig := by
    rw [outputConfig_complement]
    exact Multiset.mem_map_of_mem _ hx
  have h := pow_neg_count_zero_le_of_pos_output (hasBinaryInputs_complement hbin) hx' (by linarith)
  rwa [count_zero_complement] at h

/-- Any binary-input mixing graph producing an output strictly less than `1` must have at least
one `0` input droplet. -/
theorem one_le_count_zero_of_lt_one_output {G : MixingGraph} (hbin : G.HasBinaryInputs)
    {t : ℚ} (ht : G.Produces t) (h1 : t < 1) : 1 ≤ G.inputConfig.count 0 := by
  have ht' : G.complement.Produces (1 - t) := by
    unfold Produces
    rw [outputConfig_complement]
    exact Multiset.mem_map_of_mem _ ht
  have h := one_le_count_one_of_pos_output (hasBinaryInputs_complement hbin) ht' (by linarith)
  rwa [count_one_complement] at h

/-- Two-reactant bound (Claim 1, Case 3): any binary-input mixing graph producing `7 / 8`
uses at least `3` reactant (`1`) input droplets. -/
theorem three_le_count_one_of_seven_eighths {G : MixingGraph} (hbin : G.HasBinaryInputs)
    (h78 : (7 / 8 : ℚ) ∈ G.outputConfig) : 3 ≤ G.inputConfig.count 1 := by
  have hlb := pow_neg_count_one_le_one_sub_of_lt_one hbin h78 (by norm_num)
  by_contra hlt
  have hle : G.inputConfig.count 1 ≤ 2 := by omega
  have hpow : (2 : ℚ) ^ (G.inputConfig.count 1) ≤ 4 := by
    have hnat : 2 ^ (G.inputConfig.count 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hle
    have hq : ((2 ^ (G.inputConfig.count 1) : ℕ) : ℚ) ≤ ((2 ^ 2 : ℕ) : ℚ) := by exact_mod_cast hnat
    norm_num at hq
    exact hq
  have hinv : 1 / 4 ≤ 1 / (2 : ℚ) ^ (G.inputConfig.count 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

/-- Optimal waste lower bound (Section 1 Discussion): for every dyadic target `t ∈ (0, 1)`,
any binary-input mixing graph producing `t` uses at least `γ(t) + 2` input droplets and hence
produces at least `γ(t) + 1` waste droplets. -/
theorem optimal_waste_lower_bound {G : MixingGraph} (hbin : G.HasBinaryInputs)
    {t : ℚ} (ht_dy : IsDyadic t) (h0 : 0 < t) (h1 : t < 1) (hprod : G.Produces t) :
    leadingBits t + 2 ≤ G.numSources ∧ leadingBits t + 1 ≤ G.waste := by
  have hc0 : 1 ≤ G.inputConfig.count 0 := one_le_count_zero_of_lt_one_output hbin hprod h1
  have hc1 : 1 ≤ G.inputConfig.count 1 := one_le_count_one_of_pos_output hbin hprod h0
  have htot := count_zero_add_count_one_eq_numSources hbin
  have hsrc : leadingBits t + 2 ≤ G.numSources := by
    rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
    · have hbr := leadingBits_bracket_of_lt_half ht_dy h0 hlt
      have hlb := pow_neg_count_zero_le_of_pos_output hbin hprod h0
      have hpow_lt : (2 : ℚ) ^ leadingBits t < (2 : ℚ) ^ (G.inputConfig.count 0) := by
        have hlt_inv : 1 / (2 : ℚ) ^ (G.inputConfig.count 0) < 1 / (2 : ℚ) ^ leadingBits t :=
          lt_of_le_of_lt hlb hbr.2.2
        rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt_inv
        linarith
      have hnat_lt : 2 ^ leadingBits t < 2 ^ (G.inputConfig.count 0) := by exact_mod_cast hpow_lt
      have hk0 : leadingBits t < G.inputConfig.count 0 :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hnat_lt
      omega
    · rw [leadingBits_half]
      omega
    · have hbr := leadingBits_bracket_of_half_lt ht_dy hgt h1
      have hlb := pow_neg_count_one_le_one_sub_of_lt_one hbin hprod h1
      have hpow_lt : (2 : ℚ) ^ leadingBits t < (2 : ℚ) ^ (G.inputConfig.count 1) := by
        have hlt_inv : 1 / (2 : ℚ) ^ (G.inputConfig.count 1) < 1 / (2 : ℚ) ^ leadingBits t :=
          lt_of_le_of_lt hlb hbr.2.2
        rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt_inv
        linarith
      have hnat_lt : 2 ^ leadingBits t < 2 ^ (G.inputConfig.count 1) := by exact_mod_cast hpow_lt
      have hk1 : leadingBits t < G.inputConfig.count 1 :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hnat_lt
      omega
  refine ⟨hsrc, ?_⟩
  unfold waste
  omega

/-- Helper: `Multiset` of `Fin s` mapped by `f` equals `(List.ofFn f : Multiset ℚ)`. -/
theorem univ_val_map_eq_ofFn {s : ℕ} (f : Fin s → ℚ) :
    (Finset.univ : Finset (Fin s)).val.map f = (List.ofFn f : Multiset ℚ) := by
  have h : (Finset.univ : Finset (Fin s)).val = (List.finRange s : Multiset (Fin s)) := rfl
  rw [h, Multiset.map_coe, List.ofFn_eq_map]

end MixingGraph

/-- An `(i : α, j : β)`-converter (Section 2): a binary-input mixing graph whose output
configuration contains at least `i` droplets of concentration `α` and `j` droplets of
concentration `β`. -/
def IsConverter (G : MixingGraph) (i : ℕ) (α : ℚ) (j : ℕ) (β : ℚ) : Prop :=
  G.HasBinaryInputs ∧ Multiset.replicate i α + Multiset.replicate j β ≤ G.outputConfig

theorem IsConverter.hasBinaryInputs {G : MixingGraph} {i j : ℕ} {α β : ℚ}
    (h : IsConverter G i α j β) : G.HasBinaryInputs := h.1

theorem IsConverter.output_le {G : MixingGraph} {i j : ℕ} {α β : ℚ}
    (h : IsConverter G i α j β) :
    Multiset.replicate i α + Multiset.replicate j β ≤ G.outputConfig := h.2

theorem isConverter_mk {G : MixingGraph} {i j : ℕ} {α β : ℚ}
    (hbin : G.HasBinaryInputs)
    (hle : Multiset.replicate i α + Multiset.replicate j β ≤ G.outputConfig) :
    IsConverter G i α j β := ⟨hbin, hle⟩

theorem IsConverter.le_numSources {G : MixingGraph} {i j : ℕ} {α β : ℚ}
    (h : IsConverter G i α j β) : i + j ≤ G.numSources := by
  have hcard := Multiset.card_le_card h.2
  rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate,
    MixingGraph.card_outputConfig] at hcard
  exact hcard

/-- Number of waste droplets of an `(i : α, j : β)`-converter: `numSinks - (i + j)`. -/
def converterWaste (G : MixingGraph) (i j : ℕ) : ℕ :=
  G.numSources - (i + j)

theorem converterWaste_eq (G : MixingGraph) (i j : ℕ) :
    converterWaste G i j = G.numSources - (i + j) := by rfl

theorem add_converterWaste_eq_numSources {G : MixingGraph} {i j : ℕ} {α β : ℚ}
    (h : IsConverter G i α j β) : i + j + converterWaste G i j = G.numSources := by
  have hle := h.le_numSources
  rw [converterWaste_eq]
  omega

/-- Symmetry of converters under complement `c ↦ 1 - c`: an `(i : α, j : β)`-converter becomes
a `(j : 1 - β, i : 1 - α)`-converter with identical waste and mixer count. -/
theorem isConverter_complement {G : MixingGraph} {i j : ℕ} {α β : ℚ}
    (h : IsConverter G i α j β) :
    IsConverter G.complement j (1 - β) i (1 - α) := by
  refine ⟨MixingGraph.hasBinaryInputs_complement h.1, ?_⟩
  rw [MixingGraph.outputConfig_complement]
  have hmap := Multiset.map_le_map (f := fun c => 1 - c) h.2
  simpa [Multiset.map_add, Multiset.map_replicate, add_comm] using hmap

/-- Number of waste droplets is preserved under complement symmetry. -/
theorem converterWaste_complement (G : MixingGraph) (i j : ℕ) :
    converterWaste G.complement j i = converterWaste G i j := by
  simp [converterWaste, MixingGraph.numSources_complement, add_comm]

end Papers.arxiv_1908_09618

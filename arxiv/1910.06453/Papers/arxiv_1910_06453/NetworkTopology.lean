module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Krug, Volker Mehrmann, Martin
   Schmidt, "Nonlinear Optimization of District Heating Networks", arXiv:1910.06453 (v2),
   https://arxiv.org/abs/1910.06453v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# District Heating Network Topology and Nodal Coupling (`arXiv:1910.06453v2`)

This module formalizes the directed-graph network topology and algebraic nodal coupling conditions
for district heating networks from Section 2 (`model.tex`) and Section 4.2 (`mixing-model-nlp.tex`)
of Krug, Mehrmann, and Schmidt (`arXiv:1910.06453v2`):

1. **District heating network graph (`Network`)**:
   disjoint nonempty forward-flow ($\mathcal{V}_{\mathrm{ff}}$) and backward-flow
   ($\mathcal{V}_{\mathrm{bf}}$) vertex sets, forward-flow pipe arcs ($\mathcal{A}_{\mathrm{ff}}$),
   backward-flow pipe arcs ($\mathcal{A}_{\mathrm{bf}}$), consumer arcs
   ($\mathcal{A}_{\mathrm{c}}$), a unique depot arc ($a_{\mathrm{d}}$), endpoint and looplessness
   invariants, and weak connectivity of the underlying simple graph via
   `Digraph.toSimpleGraphInclusive`.
2. **Derived incidence and flow-direction sets**:
   computable `[DecidableEq]`-free unions `nodes`, `pipeArcs`, and `arcs` via pairwise arc
   disjointness; `toDigraph`, `isLoopless_toDigraph`, and `reachable_toDigraph`; standard
   $\delta$-incidence sets `outEdges`, `inEdges`, and `incEdges` with fiberwise sum reindexing; and
   velocity-dependent `inflowArcs` ($\mathcal{I}(u, t)$) and `outflowArcs` ($\mathcal{O}(u, t)$).
3. **Nodal mass balance, pressure continuity, and Richmann temperature mixing**:
   pipe cross-sectional area `pipeArea` and mass flow `massFlow` / `arcMassFlow`; nodal mass
   balance `IsMassBalancedAt` and `IsMassBalanced`, subset cut conservation across `cutInArcs` and
   `cutOutArcs`, global zero net flow, depot–consumer circulation
   ($q_{a_{\mathrm{d}}} = \sum_{a \in \mathcal{A}_{\mathrm{c}}} q_a$), and inflow/outflow
   reformulation; arc-to-node boundary evaluation `arcNodeVal`; pressure continuity
   `HasPressureContinuity`; and Richmann temperature mixing `HasTemperatureMixingWithCp` and
   `HasTemperatureMixing` with positive-heat-capacity equivalence and inflow-positivity guards.
4. **Concrete benchmark network (`simpleLoopNetwork`)**:
   an explicit 4-node closed-loop district heating network on `Fin 4` witnessing `Nonempty` and
   joint satisfiability of positive nodal inflows, mass balance, pressure continuity, and
   temperature mixing.

## Main declarations

- `Network`, `Network.nodes`, `Network.pipeArcs`,
  `Network.arcs`, `Network.toDigraph`
- `Network.outEdges`, `Network.inEdges`,
  `Network.incEdges`, `Network.inflowArcs`,
  `Network.outflowArcs`
- `pipeArea`, `massFlow`, `arcMassFlow`,
  `arcNodeVal`
- `Network.IsMassBalancedAt`, `Network.IsMassBalanced`,
  `Network.cutInArcs`, `Network.cutOutArcs`,
  `Network.sum_cutInArcs_eq_sum_cutOutArcs`,
  `Network.depotArc_flow_eq_sum_consumerArcs`,
  `Network.isMassBalancedAt_iff_sum_inflowArcs_eq_sum_outflowArcs`
- `Network.HasPressureContinuity`, `Network.nodalInflow`,
  `Network.HasTemperatureMixingWithCpAt`,
  `Network.HasTemperatureMixingWithCp`,
  `Network.HasTemperatureMixingAt`, `Network.HasTemperatureMixing`,
  `Network.hasTemperatureMixingWithCp_iff_hasTemperatureMixing`
- `simpleLoopNetwork`, `nonempty_network_fin_four`,
  `exists_physical_state_simpleLoopNetwork`

## Source correspondence

- `model.tex`:
  -  (lines 4–38): `Network`, `nodes`, `pipeArcs`, `arcs`,
    `toDigraph`, `isLoopless_toDigraph`, `reachable_toDigraph`.
  - ,  (lines 277–305):
    `pipeArea`, `massFlow`, `arcMassFlow`, `outEdges`, `inEdges`, `incEdges`, `IsMassBalancedAt`,
    `IsMassBalanced`, `sum_cutInArcs_eq_sum_cutOutArcs`, `depotArc_flow_eq_sum_consumerArcs`.
  - , ,
     (lines 307–322): `HasPressureContinuity`,
    `hasPressureContinuity_iff_forall_arcs`, `hasPressureContinuity_iff_arcNodeVal`.
  - ,
     (lines 330–420): `inflowArcs`, `outflowArcs`,
    `arcNodeVal`, `nodalInflow`, `HasTemperatureMixingWithCpAt`, `HasTemperatureMixingWithCp`,
    `HasTemperatureMixingAt`, `HasTemperatureMixing`,
    `hasTemperatureMixingWithCpAt_iff_hasTemperatureMixingAt`,
    `hasTemperatureMixingWithCp_iff_hasTemperatureMixing`.
- `mixing-model-nlp.tex`:
  -  (lines 79–100):
    `sum_inEdges_mul_sub_sum_outEdges_mul`, `sum_inEdges_sub_sum_outEdges_eq_inflow_sub_outflow`,
    `isMassBalancedAt_iff_sum_inflowArcs_eq_sum_outflowArcs`, `isMassBalancedAt_arcMassFlow_iff`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_1910_06453

/-! ### 1. District Heating Network Graph -/

/-- A directed graph $(\mathcal{V}, \mathcal{A})$ modeling a district heating network partitioned
into disjoint nonempty forward-flow ($\mathcal{V}_{\mathrm{ff}}$) and backward-flow
($\mathcal{V}_{\mathrm{bf}}$) node sets, loopless forward-flow and backward-flow pipe arcs,
consumer arcs from forward-flow to backward-flow nodes, and a unique depot arc from a backward-flow
node to a forward-flow node, with connected underlying simple graph on $\mathcal{V}$. -/
@[ext]
structure Network (V : Type*) where
  /-- Forward-flow nodes $\mathcal{V}_{\mathrm{ff}}$ supplying hot water to consumers. -/
  forwardNodes : Finset V
  /-- Backward-flow nodes $\mathcal{V}_{\mathrm{bf}}$ returning cooled water to the depot. -/
  backwardNodes : Finset V
  /-- Forward-flow and backward-flow node sets are disjoint. -/
  disjoint_nodes : Disjoint forwardNodes backwardNodes
  /-- Forward-flow pipe arcs $\mathcal{A}_{\mathrm{ff}}$. -/
  forwardArcs : Finset (V × V)
  /-- Backward-flow pipe arcs $\mathcal{A}_{\mathrm{bf}}$. -/
  backwardArcs : Finset (V × V)
  /-- Consumer arcs $\mathcal{A}_{\mathrm{c}}$. -/
  consumerArcs : Finset (V × V)
  /-- The depot arc $a_{\mathrm{d}}$ of the district heating network provider. -/
  depotArc : V × V
  /-- Every forward-flow arc joins two distinct forward-flow nodes. -/
  mem_forwardArcs : ∀ {a : V × V}, a ∈ forwardArcs →
    a.1 ∈ forwardNodes ∧ a.2 ∈ forwardNodes ∧ a.1 ≠ a.2
  /-- Every backward-flow arc joins two distinct backward-flow nodes. -/
  mem_backwardArcs : ∀ {a : V × V}, a ∈ backwardArcs →
    a.1 ∈ backwardNodes ∧ a.2 ∈ backwardNodes ∧ a.1 ≠ a.2
  /-- Every consumer arc goes from a forward-flow node to a backward-flow node. -/
  mem_consumerArcs : ∀ {a : V × V}, a ∈ consumerArcs →
    a.1 ∈ forwardNodes ∧ a.2 ∈ backwardNodes
  /-- The depot arc goes from a backward-flow node to a forward-flow node. -/
  depotArc_endpoints : depotArc.1 ∈ backwardNodes ∧ depotArc.2 ∈ forwardNodes
  /-- Every pair of network vertices is connected in the underlying undirected simple graph. -/
  connected : ∀ u, (u ∈ forwardNodes ∨ u ∈ backwardNodes) →
    ∀ v, (v ∈ forwardNodes ∨ v ∈ backwardNodes) →
      (Digraph.mk fun x y ↦
        (x, y) ∈ forwardArcs ∨ (x, y) ∈ backwardArcs ∨
          (x, y) ∈ consumerArcs ∨ (x, y) = depotArc).toSimpleGraphInclusive.Reachable u v

/-! ### 2. Pipe Area, Mass Flow, and Arc Endpoint Evaluation -/

section PipeQuantities

/-- Cross-sectional area $A = \pi (D / 2)^2$ of a cylindrical pipe of diameter `diam`. -/
noncomputable def pipeArea (diam : ℝ) : ℝ := Real.pi * (diam / 2) ^ 2
/-- Definitional unfolding of `pipeArea`. -/
lemma pipeArea_def (diam : ℝ) : pipeArea diam = Real.pi * (diam / 2) ^ 2 := by rfl

/-- A pipe with positive diameter has strictly positive cross-sectional area. -/
theorem pipeArea_pos {diam : ℝ} (hd : 0 < diam) : 0 < pipeArea diam := by
  rw [pipeArea_def]; positivity

/-- Pipe cross-sectional area is nonnegative for any real parameter `diam`. -/
theorem pipeArea_nonneg (diam : ℝ) : 0 ≤ pipeArea diam := by rw [pipeArea_def]; positivity

@[simp, grind =] theorem pipeArea_zero : pipeArea 0 = 0 := by simp [pipeArea_def]

/-- Mass flow rate $q = A \rho v$ through a cylindrical pipe of diameter `diam`, fluid density
`rho`, and flow velocity `vel`. -/
noncomputable def massFlow (diam rho vel : ℝ) : ℝ := pipeArea diam * rho * vel
/-- Definitional unfolding of `massFlow`. -/
lemma massFlow_def (diam rho vel : ℝ) : massFlow diam rho vel = pipeArea diam * rho * vel := by rfl

@[simp, grind =] theorem massFlow_zero_right (diam rho : ℝ) : massFlow diam rho 0 = 0 := by
  simp [massFlow_def]

/-- Absolute value of `massFlow diam rho vel` for nonnegative fluid density. -/
theorem abs_massFlow (diam : ℝ) {rho : ℝ} (hrho : 0 ≤ rho) (vel : ℝ) :
    |massFlow diam rho vel| = pipeArea diam * rho * |vel| := by
  rw [massFlow_def, abs_mul, abs_of_nonneg (mul_nonneg (pipeArea_nonneg diam) hrho)]

/-- Under positive pipe diameter and density, `0 ≤ massFlow diam rho vel ↔ 0 ≤ vel`. -/
theorem massFlow_nonneg_iff {diam rho vel : ℝ} (hd : 0 < diam) (hrho : 0 < rho) :
    0 ≤ massFlow diam rho vel ↔ 0 ≤ vel :=
  mul_nonneg_iff_of_pos_left (mul_pos (pipeArea_pos hd) hrho)

/-- Under positive pipe diameter and density, `0 < massFlow diam rho vel ↔ 0 < vel`. -/
theorem massFlow_pos_iff {diam rho vel : ℝ} (hd : 0 < diam) (hrho : 0 < rho) :
    0 < massFlow diam rho vel ↔ 0 < vel :=
  mul_pos_iff_of_pos_left (mul_pos (pipeArea_pos hd) hrho)

/-- Under positive pipe diameter and density, `massFlow diam rho vel ≤ 0 ↔ vel ≤ 0`. -/
theorem massFlow_nonpos_iff {diam rho vel : ℝ} (hd : 0 < diam) (hrho : 0 < rho) :
    massFlow diam rho vel ≤ 0 ↔ vel ≤ 0 := by
  rw [← not_lt, massFlow_pos_iff hd hrho, not_lt]

/-- Under positive pipe diameter and density, `massFlow diam rho vel < 0 ↔ vel < 0`. -/
theorem massFlow_neg_iff {diam rho vel : ℝ} (hd : 0 < diam) (hrho : 0 < rho) :
    massFlow diam rho vel < 0 ↔ vel < 0 := by
  rw [← not_le, massFlow_nonneg_iff hd hrho, not_le]

/-- Under positive pipe diameter and density, `massFlow diam rho vel = 0 ↔ vel = 0`. -/
theorem massFlow_eq_zero_iff {diam rho vel : ℝ} (hd : 0 < diam) (hrho : 0 < rho) :
    massFlow diam rho vel = 0 ↔ vel = 0 :=
  ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left (ne_of_gt (mul_pos (pipeArea_pos hd) hrho)),
    fun h ↦ by rw [h, massFlow_zero_right]⟩

/-- Arc-indexed mass flow $q_a = A_a \rho v_a$ across arcs of a vertex type `V`. -/
noncomputable def arcMassFlow {V : Type*} (diam : (V × V) → ℝ) (rho : ℝ)
    (vel : (V × V) → ℝ) (a : V × V) : ℝ :=
  massFlow (diam a) rho (vel a)
/-- Definitional unfolding of `arcMassFlow`. -/
lemma arcMassFlow_def {V : Type*} (diam : (V × V) → ℝ) (rho : ℝ) (vel : (V × V) → ℝ)
    (a : V × V) : arcMassFlow diam rho vel a = massFlow (diam a) rho (vel a) := by rfl

/-- Boundary evaluation $f_{a:u}$ of an arc quantity at node `u`, returning `valStart a` ($x = 0$)
when `a` starts at `u` and `valEnd a` ($x = L_a$) otherwise. -/
noncomputable def arcNodeVal {V : Type*} (valStart valEnd : (V × V) → ℝ) (a : V × V) (u : V) :
    ℝ := by
  classical exact if a.1 = u then valStart a else valEnd a
/-- Definitional unfolding of `arcNodeVal`. -/
lemma arcNodeVal_def {V : Type*} (valStart valEnd : (V × V) → ℝ) (a : V × V) (u : V) :
    arcNodeVal valStart valEnd a u =
      @ite ℝ (a.1 = u) (Classical.propDecidable _) (valStart a) (valEnd a) := by rfl

@[simp, grind =]
theorem arcNodeVal_of_fst_eq {V : Type*} (valStart valEnd : (V × V) → ℝ) {a : V × V} {u : V}
    (h : a.1 = u) : arcNodeVal valStart valEnd a u = valStart a := by simp [arcNodeVal, h]

@[simp, grind =]
theorem arcNodeVal_of_fst_ne {V : Type*} (valStart valEnd : (V × V) → ℝ) {a : V × V} {u : V}
    (h : a.1 ≠ u) : arcNodeVal valStart valEnd a u = valEnd a := by simp [arcNodeVal, h]

end PipeQuantities

/-! ### 3. Derived Graph, Incidence, and Nodal Coupling API -/

namespace Network

section GraphAndIncidence
variable {V : Type*}

/-- Forward-flow nodes do not belong to `backwardNodes`. -/
theorem not_mem_backwardNodes_of_mem_forwardNodes (N : Network V) {u : V}
    (hu : u ∈ N.forwardNodes) : u ∉ N.backwardNodes :=
  Finset.disjoint_left.mp N.disjoint_nodes hu

/-- Backward-flow nodes do not belong to `forwardNodes`. -/
theorem not_mem_forwardNodes_of_mem_backwardNodes (N : Network V) {u : V}
    (hu : u ∈ N.backwardNodes) : u ∉ N.forwardNodes :=
  Finset.disjoint_right.mp N.disjoint_nodes hu

/-- The forward-flow node set is nonempty, witnessed by `N.depotArc.2`. -/
theorem forwardNodes_nonempty (N : Network V) : N.forwardNodes.Nonempty :=
  ⟨N.depotArc.2, N.depotArc_endpoints.2⟩

/-- The backward-flow node set is nonempty, witnessed by `N.depotArc.1`. -/
theorem backwardNodes_nonempty (N : Network V) : N.backwardNodes.Nonempty :=
  ⟨N.depotArc.1, N.depotArc_endpoints.1⟩

/-- Full vertex set $\mathcal{V} = \mathcal{V}_{\mathrm{ff}} \sqcup \mathcal{V}_{\mathrm{bf}}$ of
the district heating network, defined without `[DecidableEq V]`. -/
def nodes (N : Network V) : Finset V :=
  N.forwardNodes.disjUnion N.backwardNodes N.disjoint_nodes
/-- Definitional unfolding of `Network.nodes`. -/
lemma nodes_def (N : Network V) :
    N.nodes = N.forwardNodes.disjUnion N.backwardNodes N.disjoint_nodes := by rfl

@[simp, grind =] theorem mem_nodes_iff (N : Network V) {u : V} :
    u ∈ N.nodes ↔ u ∈ N.forwardNodes ∨ u ∈ N.backwardNodes := Finset.mem_disjUnion

/-- The vertex set of any district heating network is nonempty. -/
theorem nodes_nonempty (N : Network V) : N.nodes.Nonempty :=
  let ⟨u, hu⟩ := N.forwardNodes_nonempty; ⟨u, N.mem_nodes_iff.mpr (.inl hu)⟩

/-- Forward-flow nodes form a subset of `N.nodes`. -/
theorem forwardNodes_subset_nodes (N : Network V) : N.forwardNodes ⊆ N.nodes :=
  fun _ hu ↦ N.mem_nodes_iff.mpr (.inl hu)

/-- Backward-flow nodes form a subset of `N.nodes`. -/
theorem backwardNodes_subset_nodes (N : Network V) : N.backwardNodes ⊆ N.nodes :=
  fun _ hu ↦ N.mem_nodes_iff.mpr (.inr hu)

/-- Forward-flow pipe arcs and backward-flow pipe arcs are disjoint. -/
theorem disjoint_forwardArcs_backwardArcs (N : Network V) :
    Disjoint N.forwardArcs N.backwardArcs :=
  Finset.disjoint_left.mpr fun _ hf hb ↦
    N.not_mem_backwardNodes_of_mem_forwardNodes (N.mem_forwardArcs hf).1 (N.mem_backwardArcs hb).1

/-- Forward-flow pipe arcs and consumer arcs are disjoint. -/
theorem disjoint_forwardArcs_consumerArcs (N : Network V) :
    Disjoint N.forwardArcs N.consumerArcs :=
  Finset.disjoint_left.mpr fun _ hf hc ↦
    N.not_mem_backwardNodes_of_mem_forwardNodes (N.mem_forwardArcs hf).2.1
      (N.mem_consumerArcs hc).2

/-- Backward-flow pipe arcs and consumer arcs are disjoint. -/
theorem disjoint_backwardArcs_consumerArcs (N : Network V) :
    Disjoint N.backwardArcs N.consumerArcs :=
  Finset.disjoint_left.mpr fun _ hb hc ↦
    N.not_mem_forwardNodes_of_mem_backwardNodes (N.mem_backwardArcs hb).1
      (N.mem_consumerArcs hc).1

@[simp] theorem depotArc_not_mem_forwardArcs (N : Network V) : N.depotArc ∉ N.forwardArcs :=
  fun hf ↦ N.not_mem_forwardNodes_of_mem_backwardNodes N.depotArc_endpoints.1
    (N.mem_forwardArcs hf).1

@[simp] theorem depotArc_not_mem_backwardArcs (N : Network V) : N.depotArc ∉ N.backwardArcs :=
  fun hb ↦ N.not_mem_backwardNodes_of_mem_forwardNodes N.depotArc_endpoints.2
    (N.mem_backwardArcs hb).2.1

@[simp] theorem depotArc_not_mem_consumerArcs (N : Network V) : N.depotArc ∉ N.consumerArcs :=
  fun hc ↦ N.not_mem_forwardNodes_of_mem_backwardNodes N.depotArc_endpoints.1
    (N.mem_consumerArcs hc).1

/-- Forward-flow pipe arcs are disjoint from `{N.depotArc}`. -/
theorem disjoint_forwardArcs_singleton_depotArc (N : Network V) :
    Disjoint N.forwardArcs {N.depotArc} :=
  Finset.disjoint_singleton_right.mpr N.depotArc_not_mem_forwardArcs

/-- Backward-flow pipe arcs are disjoint from `{N.depotArc}`. -/
theorem disjoint_backwardArcs_singleton_depotArc (N : Network V) :
    Disjoint N.backwardArcs {N.depotArc} :=
  Finset.disjoint_singleton_right.mpr N.depotArc_not_mem_backwardArcs

/-- Consumer arcs are disjoint from `{N.depotArc}`. -/
theorem disjoint_consumerArcs_singleton_depotArc (N : Network V) :
    Disjoint N.consumerArcs {N.depotArc} :=
  Finset.disjoint_singleton_right.mpr N.depotArc_not_mem_consumerArcs

/-- All pipe arcs $\mathcal{A}_{\mathrm{ff}} \sqcup \mathcal{A}_{\mathrm{bf}}$ of `N`. -/
def pipeArcs (N : Network V) : Finset (V × V) :=
  N.forwardArcs.disjUnion N.backwardArcs N.disjoint_forwardArcs_backwardArcs
/-- Definitional unfolding of `Network.pipeArcs`. -/
lemma pipeArcs_def (N : Network V) :
    N.pipeArcs = N.forwardArcs.disjUnion N.backwardArcs N.disjoint_forwardArcs_backwardArcs := by
  rfl

@[simp, grind =] theorem mem_pipeArcs_iff (N : Network V) {a : V × V} :
    a ∈ N.pipeArcs ↔ a ∈ N.forwardArcs ∨ a ∈ N.backwardArcs := by exact Finset.mem_disjUnion

/-- Forward-flow pipe arcs form a subset of `N.pipeArcs`. -/
theorem forwardArcs_subset_pipeArcs (N : Network V) : N.forwardArcs ⊆ N.pipeArcs :=
  fun _ ha ↦ N.mem_pipeArcs_iff.mpr (.inl ha)

/-- Backward-flow pipe arcs form a subset of `N.pipeArcs`. -/
theorem backwardArcs_subset_pipeArcs (N : Network V) : N.backwardArcs ⊆ N.pipeArcs :=
  fun _ ha ↦ N.mem_pipeArcs_iff.mpr (.inr ha)

/-- Pipe arcs and consumer arcs are disjoint. -/
theorem disjoint_pipeArcs_consumerArcs (N : Network V) : Disjoint N.pipeArcs N.consumerArcs :=
  Finset.disjoint_left.mpr fun _ hp hc ↦
    (N.mem_pipeArcs_iff.mp hp).elim
      (fun hf ↦ Finset.disjoint_left.mp N.disjoint_forwardArcs_consumerArcs hf hc)
      (fun hb ↦ Finset.disjoint_left.mp N.disjoint_backwardArcs_consumerArcs hb hc)

/-- The depot arc does not belong to `N.pipeArcs`. -/
theorem depotArc_not_mem_pipeArcs (N : Network V) : N.depotArc ∉ N.pipeArcs := by simp

/-- Pipe arcs are disjoint from `{N.depotArc}`. -/
theorem disjoint_pipeArcs_singleton_depotArc (N : Network V) :
    Disjoint N.pipeArcs {N.depotArc} :=
  Finset.disjoint_singleton_right.mpr N.depotArc_not_mem_pipeArcs

/-- Full arc set $\mathcal{A} = \mathcal{A}_{\mathrm{ff}} \sqcup \mathcal{A}_{\mathrm{bf}} \sqcup
\mathcal{A}_{\mathrm{c}} \sqcup \{a_{\mathrm{d}}\}$ of `N`, defined without `[DecidableEq V]`. -/
def arcs (N : Network V) : Finset (V × V) :=
  (N.pipeArcs.disjUnion N.consumerArcs N.disjoint_pipeArcs_consumerArcs).disjUnion {N.depotArc}
    (Finset.disjoint_singleton_right.mpr fun h ↦
      (Finset.mem_disjUnion.mp h).elim N.depotArc_not_mem_pipeArcs N.depotArc_not_mem_consumerArcs)
/-- Definitional unfolding of `Network.arcs`. -/
lemma arcs_def (N : Network V) :
    N.arcs =
      (N.pipeArcs.disjUnion N.consumerArcs N.disjoint_pipeArcs_consumerArcs).disjUnion {N.depotArc}
        (Finset.disjoint_singleton_right.mpr fun h ↦
          (Finset.mem_disjUnion.mp h).elim N.depotArc_not_mem_pipeArcs
            N.depotArc_not_mem_consumerArcs) := by rfl

@[simp, grind =] theorem mem_arcs_iff (N : Network V) {a : V × V} :
    a ∈ N.arcs ↔
      a ∈ N.forwardArcs ∨ a ∈ N.backwardArcs ∨ a ∈ N.consumerArcs ∨ a = N.depotArc := by
  simp only [arcs_def, Finset.mem_disjUnion, mem_pipeArcs_iff, Finset.mem_singleton]; tauto

/-- The depot arc belongs to `N.arcs`. -/
theorem depotArc_mem_arcs (N : Network V) : N.depotArc ∈ N.arcs :=
  N.mem_arcs_iff.mpr (.inr (.inr (.inr rfl)))

/-- Pipe arcs form a subset of `N.arcs`. -/
theorem pipeArcs_subset_arcs (N : Network V) : N.pipeArcs ⊆ N.arcs :=
  fun _ ha ↦ N.mem_arcs_iff.mpr ((N.mem_pipeArcs_iff.mp ha).imp id .inl)

/-- Forward-flow pipe arcs form a subset of `N.arcs`. -/
theorem forwardArcs_subset_arcs (N : Network V) : N.forwardArcs ⊆ N.arcs :=
  N.forwardArcs_subset_pipeArcs.trans N.pipeArcs_subset_arcs

/-- Backward-flow pipe arcs form a subset of `N.arcs`. -/
theorem backwardArcs_subset_arcs (N : Network V) : N.backwardArcs ⊆ N.arcs :=
  N.backwardArcs_subset_pipeArcs.trans N.pipeArcs_subset_arcs

/-- Consumer arcs form a subset of `N.arcs`. -/
theorem consumerArcs_subset_arcs (N : Network V) : N.consumerArcs ⊆ N.arcs :=
  fun _ ha ↦ N.mem_arcs_iff.mpr (.inr (.inr (.inl ha)))

/-- Additive decomposition of a sum over `N.arcs` into forward, backward, consumer, and depot
contributions. -/
theorem sum_arcs {M : Type*} [AddCommMonoid M] (N : Network V) (f : (V × V) → M) :
    ∑ a ∈ N.arcs, f a =
      (∑ a ∈ N.forwardArcs, f a) + (∑ a ∈ N.backwardArcs, f a) +
        (∑ a ∈ N.consumerArcs, f a) + f N.depotArc := by
  rw [arcs_def, Finset.sum_disjUnion, Finset.sum_disjUnion, pipeArcs_def, Finset.sum_disjUnion,
    Finset.sum_singleton]

/-- Every arc of `N` connects two distinct vertices in `N.nodes`. -/
theorem mem_arcs_endpoints (N : Network V) {a : V × V} (ha : a ∈ N.arcs) :
    a.1 ∈ N.nodes ∧ a.2 ∈ N.nodes ∧ a.1 ≠ a.2 := by
  rcases N.mem_arcs_iff.mp ha with hf | hb | hc | rfl
  · obtain ⟨h1, h2, hne⟩ := N.mem_forwardArcs hf
    exact ⟨N.forwardNodes_subset_nodes h1, N.forwardNodes_subset_nodes h2, hne⟩
  · obtain ⟨h1, h2, hne⟩ := N.mem_backwardArcs hb
    exact ⟨N.backwardNodes_subset_nodes h1, N.backwardNodes_subset_nodes h2, hne⟩
  · obtain ⟨h1, h2⟩ := N.mem_consumerArcs hc
    exact ⟨N.forwardNodes_subset_nodes h1, N.backwardNodes_subset_nodes h2,
      fun heq ↦ N.not_mem_backwardNodes_of_mem_forwardNodes h1 (heq ▸ h2)⟩
  · obtain ⟨h1, h2⟩ := N.depotArc_endpoints
    exact ⟨N.backwardNodes_subset_nodes h1, N.forwardNodes_subset_nodes h2,
      fun heq ↦ N.not_mem_forwardNodes_of_mem_backwardNodes h1 (heq ▸ h2)⟩

/-- Directed graph `Digraph V` induced by `N.arcs`. -/
def toDigraph (N : Network V) : Digraph V where Adj u v := (u, v) ∈ N.arcs
/-- Definitional unfolding of `Network.toDigraph`. -/
lemma toDigraph_def (N : Network V) : N.toDigraph = ⟨fun u v ↦ (u, v) ∈ N.arcs⟩ := by rfl

@[simp, grind =] theorem toDigraph_adj (N : Network V) (u v : V) :
    N.toDigraph.Adj u v ↔ (u, v) ∈ N.arcs := by rfl

/-- The digraph of any district heating network is loopless. -/
theorem isLoopless_toDigraph (N : Network V) : N.toDigraph.IsLoopless := by
  rw [Digraph.isLoopless_iff]; exact fun _ hv ↦ (N.mem_arcs_endpoints hv).2.2 rfl

/-- Any two vertices in `N.nodes` are reachable from one another in the inclusive underlying simple
graph of `N.toDigraph`. -/
theorem reachable_toDigraph (N : Network V) {u v : V} (hu : u ∈ N.nodes) (hv : v ∈ N.nodes) :
    N.toDigraph.toSimpleGraphInclusive.Reachable u v := by
  have hdig : N.toDigraph = Digraph.mk fun x y ↦
      (x, y) ∈ N.forwardArcs ∨ (x, y) ∈ N.backwardArcs ∨
        (x, y) ∈ N.consumerArcs ∨ (x, y) = N.depotArc := by ext x y; exact N.mem_arcs_iff
  rw [hdig]; exact N.connected u (N.mem_nodes_iff.mp hu) v (N.mem_nodes_iff.mp hv)

/-! ### 4. Standard $\delta$-Incidence and Flow-Direction Sets -/

/-- Outgoing arcs $\delta^{\mathrm{out}}(u) = \{a \in \mathcal{A} \mid a_1 = u\}$ of node `u`. -/
noncomputable def outEdges (N : Network V) (u : V) : Finset (V × V) := by
  classical exact N.arcs.filter fun a ↦ a.1 = u
/-- Set-coercion characterization of `Network.outEdges`. -/
lemma outEdges_def (N : Network V) (u : V) :
    (N.outEdges u : Set (V × V)) = {a | a ∈ N.arcs ∧ a.1 = u} := by
  classical ext a; simp [outEdges]

@[simp, grind =] theorem mem_outEdges_iff (N : Network V) {u : V} {a : V × V} :
    a ∈ N.outEdges u ↔ a ∈ N.arcs ∧ a.1 = u := by classical simp [outEdges]

/-- Outgoing arcs at `u` form a subset of `N.arcs`. -/
theorem outEdges_subset_arcs (N : Network V) (u : V) : N.outEdges u ⊆ N.arcs :=
  fun _ ha ↦ (N.mem_outEdges_iff.mp ha).1

/-- Incoming arcs $\delta^{\mathrm{in}}(u) = \{a \in \mathcal{A} \mid a_2 = u\}$ of node `u`. -/
noncomputable def inEdges (N : Network V) (u : V) : Finset (V × V) := by
  classical exact N.arcs.filter fun a ↦ a.2 = u
/-- Set-coercion characterization of `Network.inEdges`. -/
lemma inEdges_def (N : Network V) (u : V) :
    (N.inEdges u : Set (V × V)) = {a | a ∈ N.arcs ∧ a.2 = u} := by
  classical ext a; simp [inEdges]

@[simp, grind =] theorem mem_inEdges_iff (N : Network V) {u : V} {a : V × V} :
    a ∈ N.inEdges u ↔ a ∈ N.arcs ∧ a.2 = u := by classical simp [inEdges]

/-- Incoming arcs at `u` form a subset of `N.arcs`. -/
theorem inEdges_subset_arcs (N : Network V) (u : V) : N.inEdges u ⊆ N.arcs :=
  fun _ ha ↦ (N.mem_inEdges_iff.mp ha).1

/-- Outgoing and incoming arc sets at any vertex `u` are disjoint because `N` is loopless. -/
theorem disjoint_outEdges_inEdges (N : Network V) (u : V) :
    Disjoint (N.outEdges u) (N.inEdges u) :=
  Finset.disjoint_left.mpr fun _ hout hin ↦
    let ⟨ha, h1⟩ := N.mem_outEdges_iff.mp hout
    let ⟨_, h2⟩ := N.mem_inEdges_iff.mp hin
    (N.mem_arcs_endpoints ha).2.2 (h1.trans h2.symm)

/-- Incident arcs $\delta(u) = \delta^{\mathrm{out}}(u) \sqcup \delta^{\mathrm{in}}(u)$ at `u`. -/
noncomputable def incEdges (N : Network V) (u : V) : Finset (V × V) :=
  (N.outEdges u).disjUnion (N.inEdges u) (N.disjoint_outEdges_inEdges u)
/-- Definitional unfolding of `Network.incEdges`. -/
lemma incEdges_def (N : Network V) (u : V) :
    N.incEdges u = (N.outEdges u).disjUnion (N.inEdges u) (N.disjoint_outEdges_inEdges u) := by rfl

@[simp, grind =] theorem mem_incEdges_iff (N : Network V) {u : V} {a : V × V} :
    a ∈ N.incEdges u ↔ a ∈ N.outEdges u ∨ a ∈ N.inEdges u := Finset.mem_disjUnion

/-- Outgoing arcs at `u` form a subset of `N.incEdges u`. -/
theorem outEdges_subset_incEdges (N : Network V) (u : V) : N.outEdges u ⊆ N.incEdges u :=
  fun _ ha ↦ N.mem_incEdges_iff.mpr (.inl ha)

/-- Incoming arcs at `u` form a subset of `N.incEdges u`. -/
theorem inEdges_subset_incEdges (N : Network V) (u : V) : N.inEdges u ⊆ N.incEdges u :=
  fun _ ha ↦ N.mem_incEdges_iff.mpr (.inr ha)

/-- Incident arcs at `u` form a subset of `N.arcs`. -/
theorem incEdges_subset_arcs (N : Network V) (u : V) : N.incEdges u ⊆ N.arcs :=
  fun _ ha ↦ (N.mem_incEdges_iff.mp ha).elim (N.outEdges_subset_arcs u ·)
    (N.inEdges_subset_arcs u ·)

/-- Fiberwise reindexing of outgoing-arc sums across `N.nodes` to `N.arcs`. -/
theorem sum_nodes_outEdges_eq_sum_arcs {M : Type*} [AddCommMonoid M] (N : Network V)
    (f : (V × V) → M) : ∑ u ∈ N.nodes, ∑ a ∈ N.outEdges u, f a = ∑ a ∈ N.arcs, f a := by
  classical
  refine (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl).trans
    (Finset.sum_fiberwise_of_maps_to (fun a ha ↦ (N.mem_arcs_endpoints ha).1) f)
  ext a; simp [mem_outEdges_iff, eq_comm]

/-- Fiberwise reindexing of incoming-arc sums across `N.nodes` to `N.arcs`. -/
theorem sum_nodes_inEdges_eq_sum_arcs {M : Type*} [AddCommMonoid M] (N : Network V)
    (f : (V × V) → M) : ∑ u ∈ N.nodes, ∑ a ∈ N.inEdges u, f a = ∑ a ∈ N.arcs, f a := by
  classical
  refine (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl).trans
    (Finset.sum_fiberwise_of_maps_to (fun a ha ↦ (N.mem_arcs_endpoints ha).2.1) f)
  ext a; simp [mem_inEdges_iff, eq_comm]

/-- Evaluation of `arcNodeVal` on an outgoing arc `a ∈ N.outEdges u` gives `valStart a`. -/
theorem arcNodeVal_of_mem_outEdges (N : Network V) (valStart valEnd : (V × V) → ℝ)
    {u : V} {a : V × V} (ha : a ∈ N.outEdges u) :
    arcNodeVal valStart valEnd a u = valStart a :=
  arcNodeVal_of_fst_eq valStart valEnd (N.mem_outEdges_iff.mp ha).2

/-- Evaluation of `arcNodeVal` on an incoming arc `a ∈ N.inEdges u` gives `valEnd a`. -/
theorem arcNodeVal_of_mem_inEdges (N : Network V) (valStart valEnd : (V × V) → ℝ)
    {u : V} {a : V × V} (ha : a ∈ N.inEdges u) :
    arcNodeVal valStart valEnd a u = valEnd a := by
  obtain ⟨harcs, h2⟩ := N.mem_inEdges_iff.mp ha
  exact arcNodeVal_of_fst_ne valStart valEnd fun h1 ↦
    (N.mem_arcs_endpoints harcs).2.2 (h1.trans h2.symm)

/-- Flow-dependent inflow arcs $\mathcal{I}(u, t) = \{a \in \delta^{\mathrm{in}}(u) \mid
0 \le v_a\} \cup \{a \in \delta^{\mathrm{out}}(u) \mid v_a \le 0\}$. -/
noncomputable def inflowArcs (N : Network V) (vel : (V × V) → ℝ) (u : V) : Finset (V × V) := by
  classical
  exact (N.inEdges u).filter (fun a ↦ 0 ≤ vel a) ∪ (N.outEdges u).filter (fun a ↦ vel a ≤ 0)
/-- Set-coercion characterization of `Network.inflowArcs`. -/
lemma inflowArcs_def (N : Network V) (vel : (V × V) → ℝ) (u : V) :
    (N.inflowArcs vel u : Set (V × V)) =
      {a | (a ∈ N.inEdges u ∧ 0 ≤ vel a) ∨ (a ∈ N.outEdges u ∧ vel a ≤ 0)} := by
  classical ext a; simp [inflowArcs]

@[simp, grind =] theorem mem_inflowArcs_iff (N : Network V) (vel : (V × V) → ℝ) {u : V}
    {a : V × V} : a ∈ N.inflowArcs vel u ↔
      (a ∈ N.inEdges u ∧ 0 ≤ vel a) ∨ (a ∈ N.outEdges u ∧ vel a ≤ 0) := by
  classical simp [inflowArcs]

/-- Flow-dependent outflow arcs $\mathcal{O}(u, t) = \{a \in \delta^{\mathrm{in}}(u) \mid
v_a < 0\} \cup \{a \in \delta^{\mathrm{out}}(u) \mid 0 < v_a\}$. -/
noncomputable def outflowArcs (N : Network V) (vel : (V × V) → ℝ) (u : V) : Finset (V × V) := by
  classical
  exact (N.inEdges u).filter (fun a ↦ vel a < 0) ∪ (N.outEdges u).filter (fun a ↦ 0 < vel a)
/-- Set-coercion characterization of `Network.outflowArcs`. -/
lemma outflowArcs_def (N : Network V) (vel : (V × V) → ℝ) (u : V) :
    (N.outflowArcs vel u : Set (V × V)) =
      {a | (a ∈ N.inEdges u ∧ vel a < 0) ∨ (a ∈ N.outEdges u ∧ 0 < vel a)} := by
  classical ext a; simp [outflowArcs]

@[simp, grind =] theorem mem_outflowArcs_iff (N : Network V) (vel : (V × V) → ℝ) {u : V}
    {a : V × V} : a ∈ N.outflowArcs vel u ↔
      (a ∈ N.inEdges u ∧ vel a < 0) ∨ (a ∈ N.outEdges u ∧ 0 < vel a) := by
  classical simp [outflowArcs]

/-- Inflow arcs at `u` form a subset of `N.incEdges u`. -/
theorem inflowArcs_subset_incEdges (N : Network V) (vel : (V × V) → ℝ) (u : V) :
    N.inflowArcs vel u ⊆ N.incEdges u :=
  fun _ ha ↦ (N.mem_inflowArcs_iff vel |>.mp ha).elim
    (fun h ↦ N.inEdges_subset_incEdges u h.1) (fun h ↦ N.outEdges_subset_incEdges u h.1)

/-- Outflow arcs at `u` form a subset of `N.incEdges u`. -/
theorem outflowArcs_subset_incEdges (N : Network V) (vel : (V × V) → ℝ) (u : V) :
    N.outflowArcs vel u ⊆ N.incEdges u :=
  fun _ ha ↦ (N.mem_outflowArcs_iff vel |>.mp ha).elim
    (fun h ↦ N.inEdges_subset_incEdges u h.1) (fun h ↦ N.outEdges_subset_incEdges u h.1)

/-- Inflow and outflow arc sets at any vertex `u` are disjoint. -/
theorem disjoint_inflowArcs_outflowArcs (N : Network V) (vel : (V × V) → ℝ) (u : V) :
    Disjoint (N.inflowArcs vel u) (N.outflowArcs vel u) := by
  refine Finset.disjoint_left.mpr fun a hin hout ↦ ?_
  have hdisj := Finset.disjoint_left.mp (N.disjoint_outEdges_inEdges u)
  rcases (N.mem_inflowArcs_iff vel).mp hin with ⟨hain, hge⟩ | ⟨haout, hle⟩ <;>
    rcases (N.mem_outflowArcs_iff vel).mp hout with ⟨hbin, hlt⟩ | ⟨hbout, hgt⟩
  · exact not_lt_of_ge hge hlt
  · exact hdisj hbout hain
  · exact hdisj haout hbin
  · exact not_lt_of_ge hle hgt

/-- Disjoint union of `inflowArcs` and `outflowArcs` recovers `incEdges` without `[DecidableEq V]`.
-/
theorem inflowArcs_disjUnion_outflowArcs_eq_incEdges (N : Network V) (vel : (V × V) → ℝ)
    (u : V) :
    (N.inflowArcs vel u).disjUnion (N.outflowArcs vel u)
      (N.disjoint_inflowArcs_outflowArcs vel u) = N.incEdges u := by
  ext a
  simp only [Finset.mem_disjUnion, mem_inflowArcs_iff, mem_outflowArcs_iff, mem_incEdges_iff]
  refine ⟨?_, ?_⟩
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)); exacts [.inr h, .inl h, .inr h, .inl h]
  · rintro (hout | hin)
    · exact (le_or_gt (vel a) 0).imp (fun h ↦ .inr ⟨hout, h⟩) (fun h ↦ .inr ⟨hout, h⟩)
    · exact (le_or_gt 0 (vel a)).imp (fun h ↦ .inl ⟨hin, h⟩) (fun h ↦ .inl ⟨hin, h⟩)

/-- Under `[DecidableEq V]`, `N.inflowArcs vel u ∪ N.outflowArcs vel u = N.incEdges u`. -/
theorem inflowArcs_union_outflowArcs_eq_incEdges [DecidableEq V] (N : Network V)
    (vel : (V × V) → ℝ) (u : V) :
    N.inflowArcs vel u ∪ N.outflowArcs vel u = N.incEdges u := by
  rw [← Finset.disjUnion_eq_union _ _ (N.disjoint_inflowArcs_outflowArcs vel u),
    N.inflowArcs_disjUnion_outflowArcs_eq_incEdges vel u]

/-- For `a ∈ N.inEdges u`, membership in `N.inflowArcs vel u` is equivalent to `0 ≤ vel a`. -/
theorem mem_inflowArcs_iff_of_mem_inEdges (N : Network V) (vel : (V × V) → ℝ) {u : V} {a : V × V}
    (ha : a ∈ N.inEdges u) : a ∈ N.inflowArcs vel u ↔ 0 ≤ vel a := by
  simp [ha, Finset.disjoint_right.mp (N.disjoint_outEdges_inEdges u) ha]

/-- For `a ∈ N.outEdges u`, membership in `N.inflowArcs vel u` is equivalent to `vel a ≤ 0`. -/
theorem mem_inflowArcs_iff_of_mem_outEdges (N : Network V) (vel : (V × V) → ℝ) {u : V} {a : V × V}
    (ha : a ∈ N.outEdges u) : a ∈ N.inflowArcs vel u ↔ vel a ≤ 0 := by
  simp [ha, Finset.disjoint_left.mp (N.disjoint_outEdges_inEdges u) ha]

/-- For `a ∈ N.inEdges u`, membership in `N.outflowArcs vel u` is equivalent to `vel a < 0`. -/
theorem mem_outflowArcs_iff_of_mem_inEdges (N : Network V) (vel : (V × V) → ℝ) {u : V} {a : V × V}
    (ha : a ∈ N.inEdges u) : a ∈ N.outflowArcs vel u ↔ vel a < 0 := by
  simp [ha, Finset.disjoint_right.mp (N.disjoint_outEdges_inEdges u) ha]

/-- For `a ∈ N.outEdges u`, membership in `N.outflowArcs vel u` is equivalent to `0 < vel a`. -/
theorem mem_outflowArcs_iff_of_mem_outEdges (N : Network V) (vel : (V × V) → ℝ) {u : V} {a : V × V}
    (ha : a ∈ N.outEdges u) : a ∈ N.outflowArcs vel u ↔ 0 < vel a := by
  simp [ha, Finset.disjoint_left.mp (N.disjoint_outEdges_inEdges u) ha]

/-- Intersection of `N.inEdges u` and `N.inflowArcs vel u` as a set. -/
theorem coe_inEdges_inter_inflowArcs (N : Network V) (vel : (V × V) → ℝ) (u : V) :
    (N.inEdges u : Set (V × V)) ∩ N.inflowArcs vel u = {a | a ∈ N.inEdges u ∧ 0 ≤ vel a} := by
  ext a; simp only [Set.mem_inter_iff, mem_coe, Set.mem_ofPred_eq]
  exact and_congr_right (N.mem_inflowArcs_iff_of_mem_inEdges vel)

/-- Intersection of `N.outEdges u` and `N.inflowArcs vel u` as a set. -/
theorem coe_outEdges_inter_inflowArcs (N : Network V) (vel : (V × V) → ℝ) (u : V) :
    (N.outEdges u : Set (V × V)) ∩ N.inflowArcs vel u = {a | a ∈ N.outEdges u ∧ vel a ≤ 0} := by
  ext a; simp only [Set.mem_inter_iff, mem_coe, Set.mem_ofPred_eq]
  exact and_congr_right (N.mem_inflowArcs_iff_of_mem_outEdges vel)

/-- Intersection of `N.inEdges u` and `N.outflowArcs vel u` as a set. -/
theorem coe_inEdges_inter_outflowArcs (N : Network V) (vel : (V × V) → ℝ) (u : V) :
    (N.inEdges u : Set (V × V)) ∩ N.outflowArcs vel u = {a | a ∈ N.inEdges u ∧ vel a < 0} := by
  ext a; simp only [Set.mem_inter_iff, mem_coe, Set.mem_ofPred_eq]
  exact and_congr_right (N.mem_outflowArcs_iff_of_mem_inEdges vel)

/-- Intersection of `N.outEdges u` and `N.outflowArcs vel u` as a set. -/
theorem coe_outEdges_inter_outflowArcs (N : Network V) (vel : (V × V) → ℝ) (u : V) :
    (N.outEdges u : Set (V × V)) ∩ N.outflowArcs vel u = {a | a ∈ N.outEdges u ∧ 0 < vel a} := by
  ext a; simp only [Set.mem_inter_iff, mem_coe, Set.mem_ofPred_eq]
  exact and_congr_right (N.mem_outflowArcs_iff_of_mem_outEdges vel)

/-- Partition of `N.inEdges u` into inflow and outflow intersections under `[DecidableEq V]`. -/
theorem inEdges_inter_inflowArcs_union_inEdges_inter_outflowArcs [DecidableEq V] (N : Network V)
    (vel : (V × V) → ℝ) (u : V) :
    (N.inEdges u ∩ N.inflowArcs vel u) ∪ (N.inEdges u ∩ N.outflowArcs vel u) = N.inEdges u := by
  rw [← Finset.inter_union_distrib_left, N.inflowArcs_union_outflowArcs_eq_incEdges,
    Finset.inter_eq_left.mpr (N.inEdges_subset_incEdges u)]

/-- Partition of `N.outEdges u` into inflow and outflow intersections under `[DecidableEq V]`. -/
theorem outEdges_inter_inflowArcs_union_outEdges_inter_outflowArcs [DecidableEq V] (N : Network V)
    (vel : (V × V) → ℝ) (u : V) :
    (N.outEdges u ∩ N.inflowArcs vel u) ∪ (N.outEdges u ∩ N.outflowArcs vel u) = N.outEdges u := by
  rw [← Finset.inter_union_distrib_left, N.inflowArcs_union_outflowArcs_eq_incEdges,
    Finset.inter_eq_left.mpr (N.outEdges_subset_incEdges u)]

end GraphAndIncidence

/-! ### 5. Nodal Mass Balance and Cut-Flow Conservation -/

section MassBalance
variable {V : Type*}

/-- Nodal mass conservation $\sum_{a \in \delta^{\mathrm{in}}(u)} q_a =
\sum_{a \in \delta^{\mathrm{out}}(u)} q_a$ at vertex `u`. -/
def IsMassBalancedAt (N : Network V) (q : (V × V) → ℝ) (u : V) : Prop :=
  ∑ a ∈ N.inEdges u, q a = ∑ a ∈ N.outEdges u, q a
/-- Definitional unfolding of `Network.IsMassBalancedAt`. -/
lemma isMassBalancedAt_def (N : Network V) (q : (V × V) → ℝ) (u : V) :
    N.IsMassBalancedAt q u = (∑ a ∈ N.inEdges u, q a = ∑ a ∈ N.outEdges u, q a) := by rfl

@[grind =] theorem isMassBalancedAt_iff {N : Network V} {q : (V × V) → ℝ} {u : V} :
    N.IsMassBalancedAt q u ↔ ∑ a ∈ N.inEdges u, q a = ∑ a ∈ N.outEdges u, q a := by rfl

/-- Network-wide mass conservation across all nodes $u \in \mathcal{V}$. -/
def IsMassBalanced (N : Network V) (q : (V × V) → ℝ) : Prop :=
  ∀ u ∈ N.nodes, N.IsMassBalancedAt q u
/-- Definitional unfolding of `Network.IsMassBalanced`. -/
lemma isMassBalanced_def (N : Network V) (q : (V × V) → ℝ) :
    N.IsMassBalanced q = ∀ u ∈ N.nodes, N.IsMassBalancedAt q u := by rfl

@[grind =] theorem isMassBalanced_iff {N : Network V} {q : (V × V) → ℝ} :
    N.IsMassBalanced q ↔ ∀ u ∈ N.nodes, N.IsMassBalancedAt q u := by rfl

/-- Arcs of `N` entering a vertex subset `S` from outside `S`. -/
noncomputable def cutInArcs (N : Network V) (S : Finset V) : Finset (V × V) := by
  classical exact N.arcs.filter fun a ↦ a.1 ∉ S ∧ a.2 ∈ S
/-- Set-coercion characterization of `Network.cutInArcs`. -/
lemma cutInArcs_def (N : Network V) (S : Finset V) :
    (N.cutInArcs S : Set (V × V)) = {a | a ∈ N.arcs ∧ a.1 ∉ S ∧ a.2 ∈ S} := by
  classical ext a; simp [cutInArcs]

@[simp, grind =] theorem mem_cutInArcs_iff (N : Network V) {S : Finset V} {a : V × V} :
    a ∈ N.cutInArcs S ↔ a ∈ N.arcs ∧ a.1 ∉ S ∧ a.2 ∈ S := by classical simp [cutInArcs]

/-- Arcs of `N` leaving a vertex subset `S` to outside `S`. -/
noncomputable def cutOutArcs (N : Network V) (S : Finset V) : Finset (V × V) := by
  classical exact N.arcs.filter fun a ↦ a.1 ∈ S ∧ a.2 ∉ S
/-- Set-coercion characterization of `Network.cutOutArcs`. -/
lemma cutOutArcs_def (N : Network V) (S : Finset V) :
    (N.cutOutArcs S : Set (V × V)) = {a | a ∈ N.arcs ∧ a.1 ∈ S ∧ a.2 ∉ S} := by
  classical ext a; simp [cutOutArcs]

@[simp, grind =] theorem mem_cutOutArcs_iff (N : Network V) {S : Finset V} {a : V × V} :
    a ∈ N.cutOutArcs S ↔ a ∈ N.arcs ∧ a.1 ∈ S ∧ a.2 ∉ S := by classical simp [cutOutArcs]

/-- Divergence theorem on finite vertex subsets: summing nodal net inflows across any `S : Finset V`
equals the net cut flow entering `S` minus the cut flow leaving `S`. -/
theorem sum_inEdges_sub_sum_outEdges_on_finset (N : Network V) (S : Finset V)
    (q : (V × V) → ℝ) :
    ∑ u ∈ S, (∑ a ∈ N.inEdges u, q a - ∑ a ∈ N.outEdges u, q a) =
      ∑ a ∈ N.cutInArcs S, q a - ∑ a ∈ N.cutOutArcs S, q a := by
  classical
  have hin : ∑ u ∈ S, ∑ a ∈ N.inEdges u, q a = ∑ a ∈ N.arcs with a.2 ∈ S, q a := by
    refine (Finset.sum_congr rfl fun u hu ↦ ?_).trans
      (Finset.sum_fiberwise_of_maps_to (s := N.arcs.filter fun a ↦ a.2 ∈ S) (t := S)
        (g := Prod.snd) (fun _ ha ↦ (Finset.mem_filter.mp ha).2) q)
    congr 1; ext a; simp only [mem_inEdges_iff, Finset.mem_filter]
    exact ⟨fun ⟨ha, h2⟩ ↦ ⟨⟨ha, h2.symm ▸ hu⟩, h2⟩, fun ⟨⟨ha, _⟩, h2⟩ ↦ ⟨ha, h2⟩⟩
  have hout : ∑ u ∈ S, ∑ a ∈ N.outEdges u, q a = ∑ a ∈ N.arcs with a.1 ∈ S, q a := by
    refine (Finset.sum_congr rfl fun u hu ↦ ?_).trans
      (Finset.sum_fiberwise_of_maps_to (s := N.arcs.filter fun a ↦ a.1 ∈ S) (t := S)
        (g := Prod.fst) (fun _ ha ↦ (Finset.mem_filter.mp ha).2) q)
    congr 1; ext a; simp only [mem_outEdges_iff, Finset.mem_filter]
    exact ⟨fun ⟨ha, h1⟩ ↦ ⟨⟨ha, h1.symm ▸ hu⟩, h1⟩, fun ⟨⟨ha, _⟩, h1⟩ ↦ ⟨ha, h1⟩⟩
  have hcut_in : N.cutInArcs S = N.arcs.filter fun a ↦ a.1 ∉ S ∧ a.2 ∈ S := by
    ext a; simp [mem_cutInArcs_iff]
  have hcut_out : N.cutOutArcs S = N.arcs.filter fun a ↦ a.1 ∈ S ∧ a.2 ∉ S := by
    ext a; simp [mem_cutOutArcs_iff]
  rw [Finset.sum_sub_distrib, hin, hout, hcut_in, hcut_out]
  have hsplit_in : N.arcs.filter (fun a ↦ a.2 ∈ S) =
      N.arcs.filter (fun a ↦ a.1 ∈ S ∧ a.2 ∈ S) ∪ N.arcs.filter (fun a ↦ a.1 ∉ S ∧ a.2 ∈ S) := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter]; by_cases ha1 : a.1 ∈ S <;> tauto
  have hsplit_out : N.arcs.filter (fun a ↦ a.1 ∈ S) =
      N.arcs.filter (fun a ↦ a.1 ∈ S ∧ a.2 ∈ S) ∪ N.arcs.filter (fun a ↦ a.1 ∈ S ∧ a.2 ∉ S) := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter]; by_cases ha2 : a.2 ∈ S <;> tauto
  rw [hsplit_in, hsplit_out,
    Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1),
    Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2)]
  ring

/-- Cut-flow conservation on any finite vertex set `S`: if `q` is mass-balanced at every `u ∈ S`,
then total flow entering `S` equals total flow leaving `S`. -/
theorem sum_cutInArcs_eq_sum_cutOutArcs (N : Network V) {S : Finset V} {q : (V × V) → ℝ}
    (hbal : ∀ u ∈ S, N.IsMassBalancedAt q u) :
    ∑ a ∈ N.cutInArcs S, q a = ∑ a ∈ N.cutOutArcs S, q a := by
  have hzero : ∑ u ∈ S, (∑ a ∈ N.inEdges u, q a - ∑ a ∈ N.outEdges u, q a) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ sub_eq_zero.mpr (hbal u hu)
  linarith [N.sum_inEdges_sub_sum_outEdges_on_finset S q]

/-- Cut-flow conservation for any node subset `S ⊆ N.nodes` under network-wide mass balance. -/
theorem IsMassBalanced.sum_cutInArcs_eq_sum_cutOutArcs {N : Network V} {q : (V × V) → ℝ}
    (hbal : N.IsMassBalanced q) {S : Finset V} (hS : S ⊆ N.nodes) :
    ∑ a ∈ N.cutInArcs S, q a = ∑ a ∈ N.cutOutArcs S, q a :=
  N.sum_cutInArcs_eq_sum_cutOutArcs fun u hu ↦ hbal u (hS hu)

@[simp, grind =] theorem cutInArcs_nodes (N : Network V) : N.cutInArcs N.nodes = ∅ := by
  ext a; simp only [mem_cutInArcs_iff, Finset.notMem_empty, iff_false, not_and]
  exact fun ha hnot _ ↦ hnot (N.mem_arcs_endpoints ha).1

@[simp, grind =] theorem cutOutArcs_nodes (N : Network V) : N.cutOutArcs N.nodes = ∅ := by
  ext a; simp only [mem_cutOutArcs_iff, Finset.notMem_empty, iff_false, not_and]
  exact fun ha _ hnot ↦ hnot (N.mem_arcs_endpoints ha).2.1

/-- Global zero net flow across the closed district heating network `N.nodes`. -/
theorem sum_nodes_inEdges_sub_outEdges_eq_zero (N : Network V) (q : (V × V) → ℝ) :
    ∑ u ∈ N.nodes, (∑ a ∈ N.inEdges u, q a - ∑ a ∈ N.outEdges u, q a) = 0 := by
  rw [N.sum_inEdges_sub_sum_outEdges_on_finset, N.cutInArcs_nodes, N.cutOutArcs_nodes,
    Finset.sum_empty, sub_self]

@[simp, grind =] theorem cutInArcs_forwardNodes (N : Network V) :
    N.cutInArcs N.forwardNodes = {N.depotArc} := by
  ext a; simp only [mem_cutInArcs_iff, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ h ▸ ⟨N.depotArc_mem_arcs,
    N.not_mem_forwardNodes_of_mem_backwardNodes N.depotArc_endpoints.1,
    N.depotArc_endpoints.2⟩⟩
  rintro ⟨ha, hnot1, h2⟩
  rcases N.mem_arcs_iff.mp ha with hf | hb | hc | hdep
  · exact (hnot1 (N.mem_forwardArcs hf).1).elim
  · exact (N.not_mem_backwardNodes_of_mem_forwardNodes h2 (N.mem_backwardArcs hb).2.1).elim
  · exact (hnot1 (N.mem_consumerArcs hc).1).elim
  · exact hdep

@[simp, grind =] theorem cutOutArcs_forwardNodes (N : Network V) :
    N.cutOutArcs N.forwardNodes = N.consumerArcs := by
  ext a; simp only [mem_cutOutArcs_iff]
  refine ⟨?_, fun hc ↦ ⟨N.consumerArcs_subset_arcs hc, (N.mem_consumerArcs hc).1,
    N.not_mem_forwardNodes_of_mem_backwardNodes (N.mem_consumerArcs hc).2⟩⟩
  rintro ⟨ha, h1, hnot2⟩
  rcases N.mem_arcs_iff.mp ha with hf | hb | hc | rfl
  · exact (hnot2 (N.mem_forwardArcs hf).2.1).elim
  · exact (N.not_mem_backwardNodes_of_mem_forwardNodes h1 (N.mem_backwardArcs hb).1).elim
  · exact hc
  · exact (N.not_mem_backwardNodes_of_mem_forwardNodes h1 N.depotArc_endpoints.1).elim

/-- Forward/backward cut circulation identity: for any mass-balanced flow `q` on `N`, the mass flow
through the depot arc equals the sum of mass flows across all consumer arcs. -/
theorem depotArc_flow_eq_sum_consumerArcs {N : Network V} {q : (V × V) → ℝ}
    (hbal : N.IsMassBalanced q) : q N.depotArc = ∑ a ∈ N.consumerArcs, q a := by
  simpa only [N.cutInArcs_forwardNodes, N.cutOutArcs_forwardNodes, Finset.sum_singleton] using
    hbal.sum_cutInArcs_eq_sum_cutOutArcs N.forwardNodes_subset_nodes

/-- Weighted inflow/outflow sign-splitting identity at node `u` for any flow `q` sign-compatible
with velocity `vel` on `N.incEdges u`. -/
theorem sum_inEdges_mul_sub_sum_outEdges_mul (N : Network V) (vel q w : (V × V) → ℝ) (u : V)
    (hsign : ∀ a ∈ N.incEdges u, (0 ≤ vel a → 0 ≤ q a) ∧ (vel a ≤ 0 → q a ≤ 0)) :
    ∑ a ∈ N.inEdges u, q a * w a - ∑ a ∈ N.outEdges u, q a * w a =
      ∑ a ∈ N.inflowArcs vel u, |q a| * w a - ∑ a ∈ N.outflowArcs vel u, |q a| * w a := by
  classical
  have lhs_in : ∑ a ∈ N.inEdges u, q a * w a =
      (∑ a ∈ N.inEdges u ∩ N.inflowArcs vel u, |q a| * w a) -
        ∑ a ∈ N.inEdges u ∩ N.outflowArcs vel u, |q a| * w a := by
    have hsplit : ∑ a ∈ N.inEdges u, q a * w a =
        (∑ a ∈ N.inEdges u ∩ N.inflowArcs vel u, q a * w a) +
          ∑ a ∈ N.inEdges u ∩ N.outflowArcs vel u, q a * w a := by
      conv_lhs => rw [← N.inEdges_inter_inflowArcs_union_inEdges_inter_outflowArcs vel u]
      exact Finset.sum_union ((N.disjoint_inflowArcs_outflowArcs vel u).mono
        Finset.inter_subset_right Finset.inter_subset_right)
    rw [hsplit, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      obtain ⟨hain, hainf⟩ := Finset.mem_inter.mp ha
      have hge := (N.mem_inflowArcs_iff_of_mem_inEdges vel hain).mp hainf
      rw [abs_of_nonneg ((hsign a (N.inEdges_subset_incEdges u hain)).1 hge)]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      obtain ⟨hain, haoutf⟩ := Finset.mem_inter.mp ha
      have hlt := (N.mem_outflowArcs_iff_of_mem_inEdges vel hain).mp haoutf
      rw [abs_of_nonpos ((hsign a (N.inEdges_subset_incEdges u hain)).2 hlt.le), neg_mul, neg_neg]
  have lhs_out : ∑ a ∈ N.outEdges u, q a * w a =
      -(∑ a ∈ N.outEdges u ∩ N.inflowArcs vel u, |q a| * w a) +
        ∑ a ∈ N.outEdges u ∩ N.outflowArcs vel u, |q a| * w a := by
    have hsplit : ∑ a ∈ N.outEdges u, q a * w a =
        (∑ a ∈ N.outEdges u ∩ N.inflowArcs vel u, q a * w a) +
          ∑ a ∈ N.outEdges u ∩ N.outflowArcs vel u, q a * w a := by
      conv_lhs => rw [← N.outEdges_inter_inflowArcs_union_outEdges_inter_outflowArcs vel u]
      exact Finset.sum_union ((N.disjoint_inflowArcs_outflowArcs vel u).mono
        Finset.inter_subset_right Finset.inter_subset_right)
    rw [hsplit, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      obtain ⟨haout, hainf⟩ := Finset.mem_inter.mp ha
      have hle := (N.mem_inflowArcs_iff_of_mem_outEdges vel haout).mp hainf
      rw [abs_of_nonpos ((hsign a (N.outEdges_subset_incEdges u haout)).2 hle), neg_mul, neg_neg]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      obtain ⟨haout, haoutf⟩ := Finset.mem_inter.mp ha
      have hgt := (N.mem_outflowArcs_iff_of_mem_outEdges vel haout).mp haoutf
      rw [abs_of_nonneg ((hsign a (N.outEdges_subset_incEdges u haout)).1 hgt.le)]
  have rhs_inf : ∑ a ∈ N.inflowArcs vel u, |q a| * w a =
      (∑ a ∈ N.inEdges u ∩ N.inflowArcs vel u, |q a| * w a) +
        ∑ a ∈ N.outEdges u ∩ N.inflowArcs vel u, |q a| * w a := by
    have hunion : (N.inEdges u ∩ N.inflowArcs vel u) ∪ (N.outEdges u ∩ N.inflowArcs vel u) =
        N.inflowArcs vel u := by
      rw [← Finset.union_inter_distrib_right, Finset.union_comm,
        ← Finset.disjUnion_eq_union _ _ (N.disjoint_outEdges_inEdges u), ← N.incEdges_def,
        Finset.inter_eq_right.mpr (N.inflowArcs_subset_incEdges vel u)]
    conv_lhs => rw [← hunion]
    exact Finset.sum_union ((N.disjoint_outEdges_inEdges u).symm.mono
      Finset.inter_subset_left Finset.inter_subset_left)
  have rhs_outf : ∑ a ∈ N.outflowArcs vel u, |q a| * w a =
      (∑ a ∈ N.inEdges u ∩ N.outflowArcs vel u, |q a| * w a) +
        ∑ a ∈ N.outEdges u ∩ N.outflowArcs vel u, |q a| * w a := by
    have hunion : (N.inEdges u ∩ N.outflowArcs vel u) ∪ (N.outEdges u ∩ N.outflowArcs vel u) =
        N.outflowArcs vel u := by
      rw [← Finset.union_inter_distrib_right, Finset.union_comm,
        ← Finset.disjUnion_eq_union _ _ (N.disjoint_outEdges_inEdges u), ← N.incEdges_def,
        Finset.inter_eq_right.mpr (N.outflowArcs_subset_incEdges vel u)]
    conv_lhs => rw [← hunion]
    exact Finset.sum_union ((N.disjoint_outEdges_inEdges u).symm.mono
      Finset.inter_subset_left Finset.inter_subset_left)
  rw [lhs_in, lhs_out, rhs_inf, rhs_outf]; ring

/-- Inflow/outflow nodal mass-balance identity
for any flow `q` sign-compatible with `vel` on `N.incEdges u`. -/
theorem sum_inEdges_sub_sum_outEdges_eq_inflow_sub_outflow (N : Network V)
    (vel q : (V × V) → ℝ) (u : V)
    (hsign : ∀ a ∈ N.incEdges u, (0 ≤ vel a → 0 ≤ q a) ∧ (vel a ≤ 0 → q a ≤ 0)) :
    ∑ a ∈ N.inEdges u, q a - ∑ a ∈ N.outEdges u, q a =
      ∑ a ∈ N.inflowArcs vel u, |q a| - ∑ a ∈ N.outflowArcs vel u, |q a| := by
  simpa only [mul_one] using N.sum_inEdges_mul_sub_sum_outEdges_mul vel q (fun _ ↦ 1) u hsign

/-- Equivalence between nodal mass balance and equality of absolute inflow and outflow sums for
any flow `q` sign-compatible with `vel` on `N.incEdges u`. -/
theorem isMassBalancedAt_iff_sum_inflowArcs_eq_sum_outflowArcs (N : Network V)
    (vel q : (V × V) → ℝ) (u : V)
    (hsign : ∀ a ∈ N.incEdges u, (0 ≤ vel a → 0 ≤ q a) ∧ (vel a ≤ 0 → q a ≤ 0)) :
    N.IsMassBalancedAt q u ↔
      ∑ a ∈ N.inflowArcs vel u, |q a| = ∑ a ∈ N.outflowArcs vel u, |q a| := by
  rw [isMassBalancedAt_iff, ← sub_eq_zero,
    N.sum_inEdges_sub_sum_outEdges_eq_inflow_sub_outflow vel q u hsign, sub_eq_zero]

/-- Inflow/outflow mass-balance difference identity specialized to `arcMassFlow diam rho vel`
under positive fluid density and positive incident pipe diameters. -/
theorem sum_inEdges_arcMassFlow_sub_sum_outEdges (N : Network V)
    (diam : (V × V) → ℝ) {rho : ℝ} (vel : (V × V) → ℝ) (u : V)
    (hrho : 0 < rho) (hdiam : ∀ a ∈ N.incEdges u, 0 < diam a) :
    ∑ a ∈ N.inEdges u, arcMassFlow diam rho vel a -
        ∑ a ∈ N.outEdges u, arcMassFlow diam rho vel a =
      ∑ a ∈ N.inflowArcs vel u, |arcMassFlow diam rho vel a| -
        ∑ a ∈ N.outflowArcs vel u, |arcMassFlow diam rho vel a| :=
  N.sum_inEdges_sub_sum_outEdges_eq_inflow_sub_outflow vel (arcMassFlow diam rho vel) u fun a ha ↦
    ⟨(massFlow_nonneg_iff (hdiam a ha) hrho).mpr, (massFlow_nonpos_iff (hdiam a ha) hrho).mpr⟩

/-- Nodal mass balance for `arcMassFlow diam rho vel` is equivalent to equality of absolute inflow
and outflow mass-flow sums under positive fluid density and positive incident diameters. -/
theorem isMassBalancedAt_arcMassFlow_iff (N : Network V)
    (diam : (V × V) → ℝ) {rho : ℝ} (vel : (V × V) → ℝ) (u : V)
    (hrho : 0 < rho) (hdiam : ∀ a ∈ N.incEdges u, 0 < diam a) :
    N.IsMassBalancedAt (arcMassFlow diam rho vel) u ↔
      ∑ a ∈ N.inflowArcs vel u, |arcMassFlow diam rho vel a| =
        ∑ a ∈ N.outflowArcs vel u, |arcMassFlow diam rho vel a| :=
  N.isMassBalancedAt_iff_sum_inflowArcs_eq_sum_outflowArcs vel (arcMassFlow diam rho vel) u
    fun a ha ↦
      ⟨(massFlow_nonneg_iff (hdiam a ha) hrho).mpr, (massFlow_nonpos_iff (hdiam a ha) hrho).mpr⟩

end MassBalance

/-! ### 6. Nodal Pressure Continuity and Richmann Temperature Mixing -/

section PressureAndMixing
variable {V : Type*}

/-- Nodal pressure continuity: at every node
$u \in \mathcal{V}$, `pNode u = pStart a` ($p_a(0)$) for $a \in \delta^{\mathrm{out}}(u)$ and
`pNode u = pEnd a` ($p_a(L_a)$) for $a \in \delta^{\mathrm{in}}(u)$. -/
def HasPressureContinuity (N : Network V) (pNode : V → ℝ) (pStart pEnd : (V × V) → ℝ) : Prop :=
  ∀ u ∈ N.nodes,
    (∀ a ∈ N.outEdges u, pNode u = pStart a) ∧ (∀ a ∈ N.inEdges u, pNode u = pEnd a)
/-- Definitional unfolding of `Network.HasPressureContinuity`. -/
lemma hasPressureContinuity_def (N : Network V) (pNode : V → ℝ) (pStart pEnd : (V × V) → ℝ) :
    N.HasPressureContinuity pNode pStart pEnd =
      ∀ u ∈ N.nodes,
        (∀ a ∈ N.outEdges u, pNode u = pStart a) ∧ (∀ a ∈ N.inEdges u, pNode u = pEnd a) := by rfl

@[grind =] theorem hasPressureContinuity_iff {N : Network V} {pNode : V → ℝ}
    {pStart pEnd : (V × V) → ℝ} :
    N.HasPressureContinuity pNode pStart pEnd ↔
      ∀ u ∈ N.nodes,
        (∀ a ∈ N.outEdges u, pNode u = pStart a) ∧ (∀ a ∈ N.inEdges u, pNode u = pEnd a) := by rfl

/-- Arc-centric characterization of nodal pressure continuity: every arc $a = (u, v) \in
\mathcal{A}$ satisfies $p_a(0) = p_u$ and $p_a(L_a) = p_v$. -/
theorem hasPressureContinuity_iff_forall_arcs (N : Network V) (pNode : V → ℝ)
    (pStart pEnd : (V × V) → ℝ) :
    N.HasPressureContinuity pNode pStart pEnd ↔
      ∀ a ∈ N.arcs, pStart a = pNode a.1 ∧ pEnd a = pNode a.2 := by
  refine ⟨fun h a ha ↦ ?_, fun h u _ ↦ ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩⟩
  · obtain ⟨h1, h2, _⟩ := N.mem_arcs_endpoints ha
    exact ⟨((h a.1 h1).1 a (N.mem_outEdges_iff.mpr ⟨ha, rfl⟩)).symm,
      ((h a.2 h2).2 a (N.mem_inEdges_iff.mpr ⟨ha, rfl⟩)).symm⟩
  · obtain ⟨harcs, h1⟩ := N.mem_outEdges_iff.mp ha; exact h1 ▸ (h a harcs).1.symm
  · obtain ⟨harcs, h2⟩ := N.mem_inEdges_iff.mp ha; exact h2 ▸ (h a harcs).2.symm

/-- Endpoint-evaluation characterization of nodal pressure continuity via `arcNodeVal` across
`N.incEdges u`. -/
theorem hasPressureContinuity_iff_arcNodeVal (N : Network V) (pNode : V → ℝ)
    (pStart pEnd : (V × V) → ℝ) :
    N.HasPressureContinuity pNode pStart pEnd ↔
      ∀ u ∈ N.nodes, ∀ a ∈ N.incEdges u, arcNodeVal pStart pEnd a u = pNode u := by
  refine ⟨fun h u hu a ha ↦ ?_, fun h u hu ↦ ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩⟩
  · rcases N.mem_incEdges_iff.mp ha with hout | hin
    · rw [N.arcNodeVal_of_mem_outEdges pStart pEnd hout, ((h u hu).1 a hout).symm]
    · rw [N.arcNodeVal_of_mem_inEdges pStart pEnd hin, ((h u hu).2 a hin).symm]
  · have heq := h u hu a (N.outEdges_subset_incEdges u ha)
    rwa [N.arcNodeVal_of_mem_outEdges pStart pEnd ha, eq_comm] at heq
  · have heq := h u hu a (N.inEdges_subset_incEdges u ha)
    rwa [N.arcNodeVal_of_mem_inEdges pStart pEnd ha, eq_comm] at heq

/-- Under `HasPressureContinuity`, `arcNodeVal pStart pEnd a u = pNode u` for every incident arc
`a ∈ N.incEdges u`. -/
theorem HasPressureContinuity.arcNodeVal_eq {N : Network V} {pNode : V → ℝ}
    {pStart pEnd : (V × V) → ℝ} (h : N.HasPressureContinuity pNode pStart pEnd)
    {u : V} {a : V × V} (ha : a ∈ N.incEdges u) :
    arcNodeVal pStart pEnd a u = pNode u := by
  have hu : u ∈ N.nodes := by
    rcases N.mem_incEdges_iff.mp ha with hout | hin
    · obtain ⟨harcs, rfl⟩ := N.mem_outEdges_iff.mp hout; exact (N.mem_arcs_endpoints harcs).1
    · obtain ⟨harcs, rfl⟩ := N.mem_inEdges_iff.mp hin; exact (N.mem_arcs_endpoints harcs).2.1
  exact (N.hasPressureContinuity_iff_arcNodeVal pNode pStart pEnd).mp h u hu a ha

/-- Total absolute mass inflow $\sum_{a \in \mathcal{I}(u, t)} |q_a|$ into node `u`. -/
noncomputable def nodalInflow (N : Network V) (vel q : (V × V) → ℝ) (u : V) : ℝ :=
  ∑ a ∈ N.inflowArcs vel u, |q a|
/-- Definitional unfolding of `Network.nodalInflow`. -/
lemma nodalInflow_def (N : Network V) (vel q : (V × V) → ℝ) (u : V) :
    N.nodalInflow vel q u = ∑ a ∈ N.inflowArcs vel u, |q a| := by rfl

/-- Total absolute mass inflow at any node is nonnegative. -/
theorem nodalInflow_nonneg (N : Network V) (vel q : (V × V) → ℝ) (u : V) :
    0 ≤ N.nodalInflow vel q u :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Nodal inflow at `u` is strictly positive if and only if some inflow arc at `u` carries nonzero
mass flow. -/
theorem nodalInflow_pos_iff {N : Network V} {vel q : (V × V) → ℝ} {u : V} :
    0 < N.nodalInflow vel q u ↔ ∃ a ∈ N.inflowArcs vel u, q a ≠ 0 := by
  rw [nodalInflow_def]
  refine ⟨fun h ↦ ?_, fun ⟨a, ha, hne⟩ ↦
    lt_of_lt_of_le (abs_pos.mpr hne)
      (Finset.single_le_sum (f := fun b ↦ |q b|) (fun _ _ ↦ abs_nonneg _) ha)⟩
  by_contra! hzero
  exact lt_irrefl (0 : ℝ)
    ((Finset.sum_eq_zero fun a ha ↦ abs_eq_zero.mpr (hzero a ha)) ▸ h)

/-- Richmann temperature mixing with specific heat capacity $c_p$ at node `u`, defined at nodes
with strictly positive heat-capacity-weighted inflow. -/
def HasTemperatureMixingWithCpAt (N : Network V) (cp : ℝ) (vel q : (V × V) → ℝ)
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) (u : V) : Prop :=
  0 < (∑ a ∈ N.inflowArcs vel u, |q a| * cp) ∧
    tNode u =
      (∑ a ∈ N.inflowArcs vel u, |q a| * cp * arcNodeVal tStart tEnd a u) /
        (∑ a ∈ N.inflowArcs vel u, |q a| * cp) ∧
    ∀ a ∈ N.outflowArcs vel u, tNode u = arcNodeVal tStart tEnd a u
/-- Definitional unfolding of `Network.HasTemperatureMixingWithCpAt`. -/
lemma hasTemperatureMixingWithCpAt_def (N : Network V) (cp : ℝ) (vel q : (V × V) → ℝ)
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) (u : V) :
    N.HasTemperatureMixingWithCpAt cp vel q tNode tStart tEnd u =
      (0 < (∑ a ∈ N.inflowArcs vel u, |q a| * cp) ∧
        tNode u =
          (∑ a ∈ N.inflowArcs vel u, |q a| * cp * arcNodeVal tStart tEnd a u) /
            (∑ a ∈ N.inflowArcs vel u, |q a| * cp) ∧
        ∀ a ∈ N.outflowArcs vel u, tNode u = arcNodeVal tStart tEnd a u) := by rfl

@[grind =] theorem hasTemperatureMixingWithCpAt_iff {N : Network V} {cp : ℝ}
    {vel q : (V × V) → ℝ} {tNode : V → ℝ} {tStart tEnd : (V × V) → ℝ} {u : V} :
    N.HasTemperatureMixingWithCpAt cp vel q tNode tStart tEnd u ↔
      0 < (∑ a ∈ N.inflowArcs vel u, |q a| * cp) ∧
        tNode u =
          (∑ a ∈ N.inflowArcs vel u, |q a| * cp * arcNodeVal tStart tEnd a u) /
            (∑ a ∈ N.inflowArcs vel u, |q a| * cp) ∧
        ∀ a ∈ N.outflowArcs vel u, tNode u = arcNodeVal tStart tEnd a u := by rfl

/-- Network-wide Richmann temperature mixing with specific heat capacity $c_p$ across `N.nodes`. -/
def HasTemperatureMixingWithCp (N : Network V) (cp : ℝ) (vel q : (V × V) → ℝ)
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) : Prop :=
  ∀ u ∈ N.nodes, N.HasTemperatureMixingWithCpAt cp vel q tNode tStart tEnd u
/-- Definitional unfolding of `Network.HasTemperatureMixingWithCp`. -/
lemma hasTemperatureMixingWithCp_def (N : Network V) (cp : ℝ) (vel q : (V × V) → ℝ)
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) :
    N.HasTemperatureMixingWithCp cp vel q tNode tStart tEnd =
      ∀ u ∈ N.nodes, N.HasTemperatureMixingWithCpAt cp vel q tNode tStart tEnd u := by rfl

@[grind =] theorem hasTemperatureMixingWithCp_iff {N : Network V} {cp : ℝ} {vel q : (V × V) → ℝ}
    {tNode : V → ℝ} {tStart tEnd : (V × V) → ℝ} :
    N.HasTemperatureMixingWithCp cp vel q tNode tStart tEnd ↔
      ∀ u ∈ N.nodes, N.HasTemperatureMixingWithCpAt cp vel q tNode tStart tEnd u := by rfl

/-- Simplified constant-heat-capacity Richmann temperature mixing at node `u`, defined at nodes
with strictly positive nodal inflow `0 < N.nodalInflow vel q u`. -/
def HasTemperatureMixingAt (N : Network V) (vel q : (V × V) → ℝ)
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) (u : V) : Prop :=
  0 < N.nodalInflow vel q u ∧
    tNode u =
      (∑ a ∈ N.inflowArcs vel u, |q a| * arcNodeVal tStart tEnd a u) / N.nodalInflow vel q u ∧
    ∀ a ∈ N.outflowArcs vel u, tNode u = arcNodeVal tStart tEnd a u
/-- Definitional unfolding of `Network.HasTemperatureMixingAt`. -/
lemma hasTemperatureMixingAt_def (N : Network V) (vel q : (V × V) → ℝ)
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) (u : V) :
    N.HasTemperatureMixingAt vel q tNode tStart tEnd u =
      (0 < N.nodalInflow vel q u ∧
        tNode u =
          (∑ a ∈ N.inflowArcs vel u, |q a| * arcNodeVal tStart tEnd a u) / N.nodalInflow vel q u ∧
        ∀ a ∈ N.outflowArcs vel u, tNode u = arcNodeVal tStart tEnd a u) := by rfl

@[grind =] theorem hasTemperatureMixingAt_iff {N : Network V} {vel q : (V × V) → ℝ}
    {tNode : V → ℝ} {tStart tEnd : (V × V) → ℝ} {u : V} :
    N.HasTemperatureMixingAt vel q tNode tStart tEnd u ↔
      0 < N.nodalInflow vel q u ∧
        tNode u =
          (∑ a ∈ N.inflowArcs vel u, |q a| * arcNodeVal tStart tEnd a u) / N.nodalInflow vel q u ∧
        ∀ a ∈ N.outflowArcs vel u, tNode u = arcNodeVal tStart tEnd a u := by rfl

/-- Network-wide constant-heat-capacity Richmann temperature mixing across `N.nodes`. -/
def HasTemperatureMixing (N : Network V) (vel q : (V × V) → ℝ)
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) : Prop :=
  ∀ u ∈ N.nodes, N.HasTemperatureMixingAt vel q tNode tStart tEnd u
/-- Definitional unfolding of `Network.HasTemperatureMixing`. -/
lemma hasTemperatureMixing_def (N : Network V) (vel q : (V × V) → ℝ)
    (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) :
    N.HasTemperatureMixing vel q tNode tStart tEnd =
      ∀ u ∈ N.nodes, N.HasTemperatureMixingAt vel q tNode tStart tEnd u := by rfl

@[grind =] theorem hasTemperatureMixing_iff {N : Network V} {vel q : (V × V) → ℝ}
    {tNode : V → ℝ} {tStart tEnd : (V × V) → ℝ} :
    N.HasTemperatureMixing vel q tNode tStart tEnd ↔
      ∀ u ∈ N.nodes, N.HasTemperatureMixingAt vel q tNode tStart tEnd u := by rfl

/-- For positive specific heat capacity $c_p > 0$, Richmann temperature mixing with $c_p$ at node
`u` simplifies equivalently to `HasTemperatureMixingAt`. -/
theorem hasTemperatureMixingWithCpAt_iff_hasTemperatureMixingAt (N : Network V) {cp : ℝ}
    (hcp : 0 < cp) (vel q : (V × V) → ℝ) (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) (u : V) :
    N.HasTemperatureMixingWithCpAt cp vel q tNode tStart tEnd u ↔
      N.HasTemperatureMixingAt vel q tNode tStart tEnd u := by
  rw [hasTemperatureMixingWithCpAt_iff, hasTemperatureMixingAt_iff, nodalInflow_def]
  have hnum : ∑ a ∈ N.inflowArcs vel u, |q a| * cp * arcNodeVal tStart tEnd a u =
      cp * ∑ a ∈ N.inflowArcs vel u, |q a| * arcNodeVal tStart tEnd a u := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hden : ∑ a ∈ N.inflowArcs vel u, |q a| * cp = cp * ∑ a ∈ N.inflowArcs vel u, |q a| := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hnum, hden, mul_pos_iff_of_pos_left hcp, mul_div_mul_left _ _ (ne_of_gt hcp)]

/-- For positive specific heat capacity $c_p > 0$, network-wide Richmann temperature mixing with
$c_p$ simplifies equivalently to `HasTemperatureMixing`. -/
theorem hasTemperatureMixingWithCp_iff_hasTemperatureMixing (N : Network V) {cp : ℝ}
    (hcp : 0 < cp) (vel q : (V × V) → ℝ) (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) :
    N.HasTemperatureMixingWithCp cp vel q tNode tStart tEnd ↔
      N.HasTemperatureMixing vel q tNode tStart tEnd :=
  forall₂_congr fun u _ ↦
    N.hasTemperatureMixingWithCpAt_iff_hasTemperatureMixingAt hcp vel q tNode tStart tEnd u

/-- Under positive nodal inflow `0 < N.nodalInflow vel q u`, Richmann temperature mixing at `u` is
equivalent to the division-free product balance `tNode u * N.nodalInflow vel q u = ...`. -/
theorem hasTemperatureMixingAt_iff_mul_nodalInflow (N : Network V) {vel q : (V × V) → ℝ}
    {tNode : V → ℝ} {tStart tEnd : (V × V) → ℝ} {u : V} (hin : 0 < N.nodalInflow vel q u) :
    N.HasTemperatureMixingAt vel q tNode tStart tEnd u ↔
      tNode u * N.nodalInflow vel q u =
          ∑ a ∈ N.inflowArcs vel u, |q a| * arcNodeVal tStart tEnd a u ∧
        ∀ a ∈ N.outflowArcs vel u, tNode u = arcNodeVal tStart tEnd a u := by
  rw [hasTemperatureMixingAt_iff, eq_div_iff (ne_of_gt hin)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hin, h⟩⟩

end PressureAndMixing

end Network


/-! ### 7. Concrete 4-Node Benchmark Network (`Fin 4`) -/

/-- Concrete 4-node closed-loop district heating network on `Fin 4` with forward-flow nodes
`{0, 1}`, backward-flow nodes `{2, 3}`, depot arc `(2, 0)`, forward pipe `(0, 1)`, consumer arc
`(1, 3)`, and backward pipe `(3, 2)`. -/
def simpleLoopNetwork : Network (Fin 4) where
  forwardNodes := {0, 1}
  backwardNodes := {2, 3}
  disjoint_nodes := by decide
  forwardArcs := {(0, 1)}
  backwardArcs := {(3, 2)}
  consumerArcs := {(1, 3)}
  depotArc := (2, 0)
  mem_forwardArcs := by intro a ha; rw [Finset.mem_singleton] at ha; subst ha; decide
  mem_backwardArcs := by intro a ha; rw [Finset.mem_singleton] at ha; subst ha; decide
  mem_consumerArcs := by intro a ha; rw [Finset.mem_singleton] at ha; subst ha; decide
  depotArc_endpoints := by decide
  connected := by
    let D : Digraph (Fin 4) := Digraph.mk fun x y ↦
      (x, y) ∈ ({(0, 1)} : Finset (Fin 4 × Fin 4)) ∨
        (x, y) ∈ ({(3, 2)} : Finset (Fin 4 × Fin 4)) ∨
          (x, y) ∈ ({(1, 3)} : Finset (Fin 4 × Fin 4)) ∨ (x, y) = (2, 0)
    have h01 : D.toSimpleGraphInclusive.Adj 0 1 := ⟨by decide, .inl (.inl (by decide))⟩
    have h13 : D.toSimpleGraphInclusive.Adj 1 3 :=
      ⟨by decide, .inl (.inr (.inr (.inl (by decide))))⟩
    have h20 : D.toSimpleGraphInclusive.Adj 2 0 := ⟨by decide, .inl (.inr (.inr (.inr rfl)))⟩
    have hreach0 : ∀ w : Fin 4, D.toSimpleGraphInclusive.Reachable 0 w := by
      intro w; fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h20.symm.reachable
      · exact h01.reachable.trans h13.reachable
    exact fun u _ v _ ↦ (hreach0 u).symm.trans (hreach0 v)

@[simp, grind =] theorem simpleLoopNetwork_forwardNodes :
    simpleLoopNetwork.forwardNodes = {0, 1} := by rfl
@[simp, grind =] theorem simpleLoopNetwork_backwardNodes :
    simpleLoopNetwork.backwardNodes = {2, 3} := by rfl
@[simp, grind =] theorem simpleLoopNetwork_forwardArcs :
    simpleLoopNetwork.forwardArcs = {(0, 1)} := by rfl
@[simp, grind =] theorem simpleLoopNetwork_backwardArcs :
    simpleLoopNetwork.backwardArcs = {(3, 2)} := by rfl
@[simp, grind =] theorem simpleLoopNetwork_consumerArcs :
    simpleLoopNetwork.consumerArcs = {(1, 3)} := by rfl
@[simp, grind =] theorem simpleLoopNetwork_depotArc :
    simpleLoopNetwork.depotArc = (2, 0) := by rfl

/-- `Network (Fin 4)` is inhabited by `simpleLoopNetwork`. -/
instance instInhabitedNetworkFinFour : Inhabited (Network (Fin 4)) := ⟨simpleLoopNetwork⟩

/-- `Network (Fin 4)` is nonempty. -/
theorem nonempty_network_fin_four : Nonempty (Network (Fin 4)) := ⟨simpleLoopNetwork⟩

/-- `simpleLoopNetwork` spans all four vertices of `Fin 4`. -/
theorem simpleLoopNetwork_nodes : simpleLoopNetwork.nodes = {0, 1, 2, 3} := by decide

/-- The pipe arcs of `simpleLoopNetwork` are `{(0, 1), (3, 2)}`. -/
theorem simpleLoopNetwork_pipeArcs : simpleLoopNetwork.pipeArcs = {(0, 1), (3, 2)} := by decide

/-- The full arc set of `simpleLoopNetwork` is `{(0, 1), (3, 2), (1, 3), (2, 0)}`. -/
theorem simpleLoopNetwork_arcs :
    simpleLoopNetwork.arcs = {(0, 1), (3, 2), (1, 3), (2, 0)} := by decide

/-- The cut arcs entering `simpleLoopNetwork.forwardNodes` consist solely of the depot arc
`(2, 0)`. -/
theorem simpleLoopNetwork_cutInArcs_forwardNodes :
    simpleLoopNetwork.cutInArcs simpleLoopNetwork.forwardNodes = {(2, 0)} :=
  simpleLoopNetwork.cutInArcs_forwardNodes

/-- The cut arcs leaving `simpleLoopNetwork.forwardNodes` consist solely of the consumer arc
`(1, 3)`. -/
theorem simpleLoopNetwork_cutOutArcs_forwardNodes :
    simpleLoopNetwork.cutOutArcs simpleLoopNetwork.forwardNodes = {(1, 3)} :=
  simpleLoopNetwork.cutOutArcs_forwardNodes

/-- Joint intended-domain non-vacuity witness on `simpleLoopNetwork`: a steady circulating physical
flow with positive diameter, positive density, positive heat capacity, positive nodal inflows at
all nodes, nodal mass balance, nodal pressure continuity, and Richmann temperature mixing (both with
and without $c_p$). -/
theorem exists_physical_state_simpleLoopNetwork :
    ∃ (diam : (Fin 4 × Fin 4) → ℝ) (rho cp : ℝ) (vel : (Fin 4 × Fin 4) → ℝ)
      (pNode tNode : Fin 4 → ℝ) (pStart pEnd tStart tEnd : (Fin 4 × Fin 4) → ℝ),
      (∀ a ∈ simpleLoopNetwork.arcs, 0 < diam a) ∧
      0 < rho ∧
      0 < cp ∧
      (∀ u ∈ simpleLoopNetwork.nodes,
        0 < simpleLoopNetwork.nodalInflow vel (arcMassFlow diam rho vel) u) ∧
      simpleLoopNetwork.IsMassBalanced (arcMassFlow diam rho vel) ∧
      simpleLoopNetwork.HasPressureContinuity pNode pStart pEnd ∧
      simpleLoopNetwork.HasTemperatureMixingWithCp cp vel (arcMassFlow diam rho vel)
        tNode tStart tEnd ∧
      simpleLoopNetwork.HasTemperatureMixing vel (arcMassFlow diam rho vel)
        tNode tStart tEnd := by
  let diam : (Fin 4 × Fin 4) → ℝ := fun _ ↦ 1
  let rho : ℝ := 1000
  let cp : ℝ := 4180
  let vel : (Fin 4 × Fin 4) → ℝ := fun _ ↦ 1
  let pNode : Fin 4 → ℝ := ![600000, 580000, 400000, 420000]
  let pStart : (Fin 4 × Fin 4) → ℝ := fun a ↦ pNode a.1
  let pEnd : (Fin 4 × Fin 4) → ℝ := fun a ↦ pNode a.2
  let tNode : Fin 4 → ℝ := ![365, 360, 325, 330]
  let tStart : (Fin 4 × Fin 4) → ℝ := fun a ↦ tNode a.1
  let tEnd : (Fin 4 × Fin 4) → ℝ := fun a ↦ tNode a.2
  have hq_const : ∀ a, arcMassFlow diam rho vel a = pipeArea 1 * 1000 := fun a ↦ by
    simp [arcMassFlow_def, massFlow_def, diam, rho, vel]
  have hq_pos : 0 < pipeArea 1 * 1000 := mul_pos (pipeArea_pos one_pos) (by norm_num)
  have hin_singleton : ∀ u : Fin 4, simpleLoopNetwork.inEdges u = {(![2, 0, 3, 1] u, u)} := by
    intro u; ext ⟨i, j⟩
    simp only [Network.mem_inEdges_iff, simpleLoopNetwork_arcs, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    fin_cases u <;> fin_cases i <;> fin_cases j <;> decide
  have hout_singleton : ∀ u : Fin 4, simpleLoopNetwork.outEdges u = {(u, ![1, 3, 0, 2] u)} := by
    intro u; ext ⟨i, j⟩
    simp only [Network.mem_outEdges_iff, simpleLoopNetwork_arcs, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    fin_cases u <;> fin_cases i <;> fin_cases j <;> decide
  have hinf_eq : ∀ u : Fin 4, simpleLoopNetwork.inflowArcs vel u = simpleLoopNetwork.inEdges u := by
    intro u; ext a; simp only [Network.mem_inflowArcs_iff, vel]
    exact ⟨fun h ↦ h.elim And.left (fun ⟨_, hle⟩ ↦ by linarith), fun ha ↦ .inl ⟨ha, zero_le_one⟩⟩
  have houtf_eq : ∀ u : Fin 4,
      simpleLoopNetwork.outflowArcs vel u = simpleLoopNetwork.outEdges u := by
    intro u; ext a; simp only [Network.mem_outflowArcs_iff, vel]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hlt⟩ ↦ by linarith) And.left, fun ha ↦ .inr ⟨ha, zero_lt_one⟩⟩
  have hmix : simpleLoopNetwork.HasTemperatureMixing vel (arcMassFlow diam rho vel)
      tNode tStart tEnd := by
    intro u _
    rw [Network.hasTemperatureMixingAt_iff, Network.nodalInflow_def, hinf_eq u, houtf_eq u,
      hin_singleton u, hout_singleton u]
    refine ⟨?_, ?_, fun a ha ↦ ?_⟩
    · simp only [Finset.sum_singleton, hq_const, abs_of_pos hq_pos]
      exact hq_pos
    · simp only [Finset.sum_singleton]
      have hmem : (![2, 0, 3, 1] u, u) ∈ simpleLoopNetwork.inEdges u := by
        rw [hin_singleton u]; exact Finset.mem_singleton_self _
      rw [simpleLoopNetwork.arcNodeVal_of_mem_inEdges tStart tEnd hmem, hq_const,
        abs_of_pos hq_pos, mul_div_cancel_left₀ _ (ne_of_gt hq_pos)]
    · have hmem : a ∈ simpleLoopNetwork.outEdges u := by rwa [hout_singleton u]
      rw [simpleLoopNetwork.arcNodeVal_of_mem_outEdges tStart tEnd hmem]
      rw [Finset.mem_singleton] at ha; subst ha; rfl
  refine ⟨diam, rho, cp, vel, pNode, tNode, pStart, pEnd, tStart, tEnd,
    fun _ _ ↦ one_pos, by norm_num, by norm_num, ?_, ?_, ?_, ?_, hmix⟩
  · intro u _
    rw [Network.nodalInflow_def, hinf_eq u, hin_singleton u, Finset.sum_singleton, hq_const,
      abs_of_pos hq_pos]
    exact hq_pos
  · intro u _
    rw [Network.isMassBalancedAt_iff, hin_singleton u, hout_singleton u, Finset.sum_singleton,
      Finset.sum_singleton, hq_const, hq_const]
  · rw [simpleLoopNetwork.hasPressureContinuity_iff_forall_arcs]; exact fun _ _ ↦ ⟨rfl, rfl⟩
  · exact (simpleLoopNetwork.hasTemperatureMixingWithCp_iff_hasTemperatureMixing (by norm_num)
      vel (arcMassFlow diam rho vel) tNode tStart tEnd).mpr hmix

end Papers.arxiv_1910_06453

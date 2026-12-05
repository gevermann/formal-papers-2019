module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Krug, Volker Mehrmann, Martin
   Schmidt, "Nonlinear Optimization of District Heating Networks", arXiv:1910.06453 (v2),
   https://arxiv.org/abs/1910.06453v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Forest
public import Papers.arxiv_1910_06453.ContinuousControl
public import Papers.arxiv_1910_06453.MixingModels

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flow Direction Presolve, Bridge Forest, and Mixing Simplifications (`arXiv:1910.06453v2`)

This module formalizes the topological flow-direction preprocessing algorithm, smoothed pipe
friction reformulation, and presolved MPCC/NLP nodal temperature mixing simplifications from
Section 5.3 (`optimization-techniques.tex`) and Section 6 (`numerical-results.tex`) of Krug,
Mehrmann, and Schmidt (`arXiv:1910.06453v2`).

## Main declarations

- `Network.pipeGraph`, `Network.not_isBridge_pipeGraph_of_symm`,
  `Network.isBridge_pipeGraph_iff_forall_cycle_notMem`, `Network.isForest_pipeGraph_bridgeForest`
- `Network.presolvePosArcs`, `Network.presolveNegArcs`,
  `Network.disjoint_presolvePosArcs_presolveNegArcs`,
  `Network.presolvePosArcs_union_presolveNegArcs_eq_arcs_of_isForest`,
  `Network.IsMassBalanced.presolve_flow_signs`,
  `NetworkDesign.IsInstantFeasible.presolve_flow_signs`
- `presolvedFrictionTerm`, `presolvedFrictionTerm_eq_pipeFrictionTerm`,
  `contDiff_presolvedFrictionTerm_of_mem`, `exists_feasible_simpleLoopNetwork_friction_ne_zero`
- `Network.HasPresolvedMPCCMixing`, `Network.HasPresolvedMPCCMixing.hasMPCCMixing`,
  `Network.hasPresolvedMPCCMixing_iff_hasMPCCMixing_of_strict`,
  `Network.HasPresolvedNoAbsTempPropagation`,
  `Network.HasPresolvedNoAbsTempPropagation.hasTempPropagation`,
  `Network.exists_hasPresolvedNoAbsTempPropagation_iff_of_strict`,
  `twoConsumerLoopNetwork`, `exists_stationaryFeasible_not_presolvedMixing`
- `cycleBridgeNetwork`, `cycleBridgeNetwork_presolvePosArcs_eq`,
  `cycleBridgeNetwork_presolveNegArcs_eq`, `cycleBridgeNetwork_presolve_summary`

## Source correspondence

- `optimization-techniques.tex`:
  ,  (lines 205–371).
- `numerical-results.tex`: cycle vs. tree presolve (lines 27–43).

## Formalization Notes

1. **`optimization-techniques.tex` lines 273–282 (friction reformulation display)**: sets the
   three friction expressions equal to `0` instead of defining the replacement friction term, and
   repeats $(\mathcal{A}_{\mathrm{ff}} \cup \mathcal{A}_{\mathrm{bf}}) \cap
   \mathcal{A}_{\mathrm{pos}}$ on line 281 instead of $\cap \mathcal{A}_{\mathrm{neg}}$. Refuted
   on `simpleLoopNetwork` in `exists_feasible_simpleLoopNetwork_friction_ne_zero` and repaired by
   `presolvedFrictionTerm`.
2. **`optimization-techniques.tex` lines 310–325 and 340–363 (zero-flow boundary on presolved
   arcs)**: replacing $0 = \beta_a (T_{a:u} - T_u)$ (or $v_a \Delta T_{a,u} \le 0$) by
   $0 = T_{a:u} - T_u$ on $\delta^{\mathrm{out}}(u) \cap \mathcal{A}_{\mathrm{pos}}$ (and
   $\delta^{\mathrm{in}}(u) \cap \mathcal{A}_{\mathrm{neg}}$) is sound, but strictly stronger when
   a presolved arc carries zero flow ($v_a = 0$). Refuted on `twoConsumerLoopNetwork` in
   `exists_stationaryFeasible_not_presolvedMixing` and repaired with strict-flow hypotheses in
   `hasPresolvedMPCCMixing_iff_hasMPCCMixing_of_strict` and
   `exists_hasPresolvedNoAbsTempPropagation_iff_of_strict`.
-/

public section

open Finset Graph Set
open scoped ContDiff

namespace Papers.arxiv_1910_06453

/-! ### 1. Undirected Pipe Multigraph and 2-Edge-Connected Contraction Forest -/

section PipeMultigraph
variable {V : Type*}

/-- Removing consumer arcs and the depot arc from `N.arcs` leaves `N.pipeArcs` as sets. -/
theorem Network.coe_arcs_sdiff_consumer_depot (N : Network V) :
    (N.arcs : Set (V × V)) \ ((N.consumerArcs : Set (V × V)) ∪ {N.depotArc}) =
      (N.pipeArcs : Set (V × V)) := by
  ext a; simp only [Set.mem_sdiff, Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff,
    N.mem_arcs_iff, N.mem_pipeArcs_iff]
  refine ⟨fun ⟨h, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hf | hb | hc | rfl
    exacts [.inl hf, .inr hb, (hnot (.inl hc)).elim, (hnot (.inr rfl)).elim]
  · rcases h with hf | hb
    exacts [⟨.inl hf, fun hc ↦ hc.elim
        (Finset.disjoint_left.mp N.disjoint_forwardArcs_consumerArcs hf)
        (fun hd ↦ N.depotArc_not_mem_forwardArcs (hd ▸ hf))⟩,
      ⟨.inr (.inl hb), fun hc ↦ hc.elim
        (Finset.disjoint_left.mp N.disjoint_backwardArcs_consumerArcs hb)
        (fun hd ↦ N.depotArc_not_mem_backwardArcs (hd ▸ hb))⟩]

/-- Removing `N.consumerArcs ∪ {N.depotArc}` from `N.arcs` yields `N.pipeArcs`. -/
theorem Network.arcs_sdiff_consumer_depot_eq_pipeArcs [DecidableEq V] (N : Network V) :
    N.arcs \ (N.consumerArcs ∪ {N.depotArc}) = N.pipeArcs := by
  rw [← Finset.coe_inj, Finset.coe_sdiff, Finset.coe_union, Finset.coe_singleton]
  exact N.coe_arcs_sdiff_consumer_depot

/-- Canonical undirected multigraph $\hat{\mathcal{G}} = (\mathcal{V}, \mathcal{A}_{\mathrm{ff}}
\cup \mathcal{A}_{\mathrm{bf}})$ of pipe arcs of `N`. Using `Graph V (V × V)` rather than
`SimpleGraph V` keeps antiparallel pipe arcs $(u, v), (v, u)$ as distinct parallel edges forming a
2-cycle, so neither is a bridge. -/
def Network.pipeGraph (N : Network V) : Graph V (V × V) where
  vertexSet := (N.nodes : Set V)
  edgeSet := (N.pipeArcs : Set (V × V))
  IsLink a x y := a ∈ N.pipeArcs ∧ ((a.1 = x ∧ a.2 = y) ∨ (a.1 = y ∧ a.2 = x))
  isLink_symm _ _ := ⟨fun _ _ ⟨ha, h⟩ ↦ ⟨ha, h.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro a x y v w ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    exacts [.inl h1, .inr h1, .inr h2, .inl h2]
  edge_mem_iff_exists_isLink a :=
    ⟨fun ha ↦ ⟨a.1, a.2, ha, .inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, ha, _⟩ ↦ ha⟩
  left_mem_of_isLink := by
    rintro a x y ⟨ha, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
    exacts [(N.mem_arcs_endpoints (N.pipeArcs_subset_arcs ha)).1,
      (N.mem_arcs_endpoints (N.pipeArcs_subset_arcs ha)).2.1]

/-- The vertex set of `N.pipeGraph` is `(N.nodes : Set V)`. -/
@[simp, grind =] theorem Network.vertexSet_pipeGraph (N : Network V) :
    V(N.pipeGraph) = (N.nodes : Set V) := by rfl

/-- The edge set of `N.pipeGraph` is `(N.pipeArcs : Set (V × V))`. -/
@[simp, grind =] theorem Network.edgeSet_pipeGraph (N : Network V) :
    E(N.pipeGraph) = (N.pipeArcs : Set (V × V)) := by rfl

/-- Incidence characterization of `N.pipeGraph.IsLink`. -/
@[simp, grind =] theorem Network.pipeGraph_isLink_iff (N : Network V) {a : V × V} {x y : V} :
    N.pipeGraph.IsLink a x y ↔
      a ∈ N.pipeArcs ∧ ((a.1 = x ∧ a.2 = y) ∨ (a.1 = y ∧ a.2 = x)) := by rfl

/-- Every pipe arc `a ∈ N.pipeArcs` links `a.1` and `a.2` in `N.pipeGraph`. -/
theorem Network.pipeGraph_isLink_self (N : Network V) {a : V × V} (ha : a ∈ N.pipeArcs) :
    N.pipeGraph.IsLink a a.1 a.2 := N.pipeGraph_isLink_iff.mpr ⟨ha, .inl ⟨rfl, rfl⟩⟩

/-- The pipe multigraph `N.pipeGraph` is loopless. -/
theorem Network.loopless_pipeGraph (N : Network V) : N.pipeGraph.Loopless := by
  rw [Graph.loopless_iff_forall_ne_of_adj]; rintro u v ⟨a, ha⟩
  obtain ⟨hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := N.pipeGraph_isLink_iff.mp ha
  exacts [(N.mem_arcs_endpoints (N.pipeArcs_subset_arcs hp)).2.2,
    (N.mem_arcs_endpoints (N.pipeArcs_subset_arcs hp)).2.2.symm]

/-- Antiparallel pipe arcs `(u, v)` and `(v, u)` in `N.pipeArcs` form parallel links in
`N.pipeGraph`, so neither is a bridge. -/
theorem Network.not_isBridge_pipeGraph_of_symm (N : Network V) {u v : V}
    (ha : (u, v) ∈ N.pipeArcs) (hsym : (v, u) ∈ N.pipeArcs) : ¬ N.pipeGraph.IsBridge (u, v) :=
  (N.pipeGraph_isLink_self ha).not_isBridge_of_isLink_of_ne
    (N.pipeGraph_isLink_self hsym).symm fun heq ↦
      (N.mem_arcs_endpoints (N.pipeArcs_subset_arcs ha)).2.2 (Prod.mk.inj heq).1.symm

private lemma walk_closed_of_pipe {N : Network V} {S : Finset V}
    (hS : ∀ a ∈ N.pipeArcs, a.1 ∈ S ↔ a.2 ∈ S) {H : Graph V (V × V)} (hH : H ≤ N.pipeGraph)
    {u w : V} (p : H.Walk u w) (hu : u ∈ S) : w ∈ S := by
  induction p with
  | nil => exact hu
  | @cons _ _ _ a hlink _ ih =>
    obtain ⟨hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := N.pipeGraph_isLink_iff.mp (hlink.mono hH)
    exacts [ih ((hS a hp).mp hu), ih ((hS a hp).mpr hu)]

/-- Reachability in any subgraph `H ≤ N.pipeGraph` preserves membership in `N.forwardNodes`. -/
theorem Network.mem_forwardNodes_of_reachable_of_le (N : Network V) {H : Graph V (V × V)}
    (hH : H ≤ N.pipeGraph) {u w : V} (hu : u ∈ N.forwardNodes) (hr : H.Reachable u w) :
    w ∈ N.forwardNodes :=
  hr.elim fun p ↦ walk_closed_of_pipe (fun _ ha ↦ (N.mem_pipeArcs_iff.mp ha).elim
    (fun hf ↦ iff_of_true (N.mem_forwardArcs hf).1 (N.mem_forwardArcs hf).2.1)
    (fun hb ↦ iff_of_false
      (fun h ↦ N.not_mem_backwardNodes_of_mem_forwardNodes h (N.mem_backwardArcs hb).1)
      (fun h ↦ N.not_mem_backwardNodes_of_mem_forwardNodes h (N.mem_backwardArcs hb).2.1))) hH p hu

/-- Reachability in any subgraph `H ≤ N.pipeGraph` preserves membership in `N.backwardNodes`. -/
theorem Network.mem_backwardNodes_of_reachable_of_le (N : Network V) {H : Graph V (V × V)}
    (hH : H ≤ N.pipeGraph) {u w : V} (hu : u ∈ N.backwardNodes) (hr : H.Reachable u w) :
    w ∈ N.backwardNodes :=
  hr.elim fun p ↦ walk_closed_of_pipe (fun _ ha ↦ (N.mem_pipeArcs_iff.mp ha).elim
    (fun hf ↦ iff_of_false
      (fun h ↦ N.not_mem_forwardNodes_of_mem_backwardNodes h (N.mem_forwardArcs hf).1)
      (fun h ↦ N.not_mem_forwardNodes_of_mem_backwardNodes h (N.mem_forwardArcs hf).2.1))
    (fun hb ↦ iff_of_true (N.mem_backwardArcs hb).1 (N.mem_backwardArcs hb).2.1)) hH p hu

/-- A pipe arc `a ∈ N.pipeArcs` is a bridge of `N.pipeGraph` if and only if no cycle of
`N.pipeGraph` contains `a`. -/
theorem Network.isBridge_pipeGraph_iff_forall_cycle_notMem (N : Network V) {a : V × V}
    (ha : a ∈ N.pipeArcs) :
    N.pipeGraph.IsBridge a ↔ ∀ ⦃u : V⦄ (p : N.pipeGraph.Walk u u), p.IsCycle → a ∉ p.edges :=
  Graph.isBridge_iff_forall_cycle_notMem (N.edgeSet_pipeGraph.symm ▸ Finset.mem_coe.mpr ha)

/-- Contracting every 2-edge-connected component (`BridgeComponent`) of `N.pipeGraph` produces a
forest `N.pipeGraph.bridgeForest` whose edges are precisely the bridge arcs of `N.pipeGraph`. -/
theorem Network.isForest_pipeGraph_bridgeForest (N : Network V) :
    N.pipeGraph.bridgeForest.IsForest ∧ E(N.pipeGraph.bridgeForest) = N.pipeGraph.bridgeSet :=
  ⟨N.pipeGraph.isForest_bridgeForest, Graph.edgeSet_bridgeForest⟩

end PipeMultigraph

/-! ### 2. Flow Direction Presolve and Cut-Flow Sign Soundness -/

section PresolveAndCutSoundness
variable {V : Type*}

/-- Positive-flow presolved arc set $\mathcal{A}_{\mathrm{pos}}$: consumer arcs, the depot arc,
forward bridge pipes whose tail `a.1` remains reachable from `N.depotArc.2` after deleting `a`,
and backward bridge pipes whose head `a.2` remains reachable from `N.depotArc.1` after deleting
`a`. -/
noncomputable def Network.presolvePosArcs (N : Network V) : Finset (V × V) := by
  classical
  exact N.consumerArcs ∪ {N.depotArc} ∪
    N.forwardArcs.filter (fun a ↦
      N.pipeGraph.IsBridge a ∧ (N.pipeGraph.deleteEdges {a}).Reachable N.depotArc.2 a.1) ∪
    N.backwardArcs.filter (fun a ↦
      N.pipeGraph.IsBridge a ∧ (N.pipeGraph.deleteEdges {a}).Reachable N.depotArc.1 a.2)

/-- Negative-flow presolved arc set $\mathcal{A}_{\mathrm{neg}}$: forward bridge pipes whose head
`a.2` remains reachable from `N.depotArc.2` after deleting `a`, and backward bridge pipes whose
tail `a.1` remains reachable from `N.depotArc.1` after deleting `a`. -/
noncomputable def Network.presolveNegArcs (N : Network V) : Finset (V × V) := by
  classical
  exact N.forwardArcs.filter (fun a ↦
      N.pipeGraph.IsBridge a ∧ (N.pipeGraph.deleteEdges {a}).Reachable N.depotArc.2 a.2) ∪
    N.backwardArcs.filter (fun a ↦
      N.pipeGraph.IsBridge a ∧ (N.pipeGraph.deleteEdges {a}).Reachable N.depotArc.1 a.1)

/-- Membership characterization of `Network.presolvePosArcs`. -/
@[simp, grind =] theorem Network.mem_presolvePosArcs_iff (N : Network V) {a : V × V} :
    a ∈ N.presolvePosArcs ↔
      a ∈ N.consumerArcs ∨ a = N.depotArc ∨
        (a ∈ N.forwardArcs ∧ N.pipeGraph.IsBridge a ∧
          (N.pipeGraph.deleteEdges {a}).Reachable N.depotArc.2 a.1) ∨
        (a ∈ N.backwardArcs ∧ N.pipeGraph.IsBridge a ∧
          (N.pipeGraph.deleteEdges {a}).Reachable N.depotArc.1 a.2) := by
  classical
  simp only [Network.presolvePosArcs, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
  tauto

/-- Membership characterization of `Network.presolveNegArcs`. -/
@[simp, grind =] theorem Network.mem_presolveNegArcs_iff (N : Network V) {a : V × V} :
    a ∈ N.presolveNegArcs ↔
      (a ∈ N.forwardArcs ∧ N.pipeGraph.IsBridge a ∧
        (N.pipeGraph.deleteEdges {a}).Reachable N.depotArc.2 a.2) ∨
      (a ∈ N.backwardArcs ∧ N.pipeGraph.IsBridge a ∧
        (N.pipeGraph.deleteEdges {a}).Reachable N.depotArc.1 a.1) := by
  classical
  simp only [Network.presolveNegArcs, Finset.mem_union, Finset.mem_filter]

/-- Consumer arcs belong to `N.presolvePosArcs`. -/
theorem Network.consumerArcs_subset_presolvePosArcs (N : Network V) :
    N.consumerArcs ⊆ N.presolvePosArcs := fun _ ha ↦ N.mem_presolvePosArcs_iff.mpr (.inl ha)

/-- The depot arc belongs to `N.presolvePosArcs`. -/
theorem Network.depotArc_mem_presolvePosArcs (N : Network V) :
    N.depotArc ∈ N.presolvePosArcs := N.mem_presolvePosArcs_iff.mpr (.inr (.inl rfl))

/-- Every arc in `N.presolvePosArcs` belongs to `N.arcs`. -/
theorem Network.presolvePosArcs_subset_arcs (N : Network V) : N.presolvePosArcs ⊆ N.arcs := by
  intro a ha; rcases N.mem_presolvePosArcs_iff.mp ha with hc | rfl | ⟨hf, _⟩ | ⟨hb, _⟩
  exacts [N.consumerArcs_subset_arcs hc, N.depotArc_mem_arcs,
    N.forwardArcs_subset_arcs hf, N.backwardArcs_subset_arcs hb]

/-- Every arc in `N.presolveNegArcs` belongs to `N.arcs`. -/
theorem Network.presolveNegArcs_subset_arcs (N : Network V) : N.presolveNegArcs ⊆ N.arcs := by
  intro a ha; rcases N.mem_presolveNegArcs_iff.mp ha with ⟨hf, _⟩ | ⟨hb, _⟩
  exacts [N.forwardArcs_subset_arcs hf, N.backwardArcs_subset_arcs hb]

/-- `N.presolvePosArcs` and `N.presolveNegArcs` are disjoint. -/
theorem Network.disjoint_presolvePosArcs_presolveNegArcs (N : Network V) :
    Disjoint N.presolvePosArcs N.presolveNegArcs := by
  refine Finset.disjoint_left.mpr fun a hpos hneg ↦ ?_
  rcases N.mem_presolveNegArcs_iff.mp hneg with ⟨hf, hbr, hr2⟩ | ⟨hb, hbr, hr1⟩ <;>
    rcases N.mem_presolvePosArcs_iff.mp hpos with hc | rfl | ⟨hf', _, hr'⟩ | ⟨hb', _, hr'⟩
  exacts [Finset.disjoint_left.mp N.disjoint_forwardArcs_consumerArcs hf hc,
    N.depotArc_not_mem_forwardArcs hf,
    hbr.not_reachable_deleteEdges (N.pipeGraph_isLink_self (N.forwardArcs_subset_pipeArcs hf))
      (hr'.symm.trans hr2),
    Finset.disjoint_left.mp N.disjoint_forwardArcs_backwardArcs hf hb',
    Finset.disjoint_left.mp N.disjoint_backwardArcs_consumerArcs hb hc,
    N.depotArc_not_mem_backwardArcs hb,
    Finset.disjoint_right.mp N.disjoint_forwardArcs_backwardArcs hb hf',
    hbr.not_reachable_deleteEdges (N.pipeGraph_isLink_self (N.backwardArcs_subset_pipeArcs hb))
      (hr1.symm.trans hr')]

private theorem reachable_deleteEdges_singleton_or {α β : Type*} {G : Graph α β}
    {a : β} {x y u z : α} (ha : G.IsLink a x y) (hu : u ∈ V(G)) (p : G.Walk u z) :
    (G.deleteEdges {a}).Reachable u z ∨
      (G.deleteEdges {a}).Reachable u x ∨ (G.deleteEdges {a}).Reachable u y := by
  induction p with
  | nil => exact .inl (.refl (by rwa [Graph.vertexSet_deleteEdges]))
  | @cons u' w _ e hlink _ ih =>
    by_cases hea : e = a
    · subst hea; have hu' : u' ∈ V(G.deleteEdges {e}) := by rwa [Graph.vertexSet_deleteEdges]
      exact (hlink.left_eq_or_eq ha).elim (fun h ↦ .inr (.inl (h ▸ .refl hu')))
        (fun h ↦ .inr (.inr (h ▸ .refl hu')))
    · have hstep := ((Graph.deleteEdges_isLink ..).mpr
        ⟨hlink, Set.notMem_singleton_iff.mpr hea⟩).reachable
      rcases ih hlink.right_mem with hwz | hwx | hwy
      exacts [.inl (hstep.trans hwz), .inr (.inl (hstep.trans hwx)), .inr (.inr (hstep.trans hwy))]

/-- Every forward-flow bridge pipe reachable in `N.pipeGraph` from `N.depotArc.2` belongs to
`N.presolvePosArcs` or `N.presolveNegArcs`. -/
theorem Network.mem_presolvePosArcs_or_mem_presolveNegArcs_of_forwardArcs (N : Network V)
    {a : V × V} (hf : a ∈ N.forwardArcs) (hbr : N.pipeGraph.IsBridge a)
    (hr : N.pipeGraph.Reachable N.depotArc.2 a.1) :
    a ∈ N.presolvePosArcs ∨ a ∈ N.presolveNegArcs := by
  obtain ⟨hv, ⟨p⟩⟩ := Graph.reachable_def.mp hr
  rcases reachable_deleteEdges_singleton_or
      (N.pipeGraph_isLink_self (N.forwardArcs_subset_pipeArcs hf)) hv p with h1 | h1 | h2
  exacts [.inl (N.mem_presolvePosArcs_iff.mpr (.inr (.inr (.inl ⟨hf, hbr, h1⟩)))),
    .inl (N.mem_presolvePosArcs_iff.mpr (.inr (.inr (.inl ⟨hf, hbr, h1⟩)))),
    .inr (N.mem_presolveNegArcs_iff.mpr (.inl ⟨hf, hbr, h2⟩))]

/-- Every backward-flow bridge pipe reachable in `N.pipeGraph` from `N.depotArc.1` belongs to
`N.presolvePosArcs` or `N.presolveNegArcs`. -/
theorem Network.mem_presolvePosArcs_or_mem_presolveNegArcs_of_backwardArcs (N : Network V)
    {a : V × V} (hb : a ∈ N.backwardArcs) (hbr : N.pipeGraph.IsBridge a)
    (hr : N.pipeGraph.Reachable N.depotArc.1 a.2) :
    a ∈ N.presolvePosArcs ∨ a ∈ N.presolveNegArcs := by
  obtain ⟨hv, ⟨p⟩⟩ := Graph.reachable_def.mp hr
  rcases reachable_deleteEdges_singleton_or
      (N.pipeGraph_isLink_self (N.backwardArcs_subset_pipeArcs hb)) hv p with h2 | h1 | h2
  exacts [.inl (N.mem_presolvePosArcs_iff.mpr (.inr (.inr (.inr ⟨hb, hbr, h2⟩)))),
    .inr (N.mem_presolveNegArcs_iff.mpr (.inr ⟨hb, hbr, h1⟩)),
    .inl (N.mem_presolvePosArcs_iff.mpr (.inr (.inr (.inr ⟨hb, hbr, h2⟩))))]

/-- **Tree-network full presolve coverage**: if `N.pipeGraph` is a forest in which every forward
node is reachable from `N.depotArc.2` and every backward node is reachable from `N.depotArc.1`,
then `N.presolvePosArcs ∪ N.presolveNegArcs = N.arcs`. -/
theorem Network.presolvePosArcs_union_presolveNegArcs_eq_arcs_of_isForest [DecidableEq V]
    (N : Network V) (hfor : N.pipeGraph.IsForest)
    (hf_conn : ∀ w ∈ N.forwardNodes, N.pipeGraph.Reachable N.depotArc.2 w)
    (hb_conn : ∀ w ∈ N.backwardNodes, N.pipeGraph.Reachable N.depotArc.1 w) :
    N.presolvePosArcs ∪ N.presolveNegArcs = N.arcs := by
  refine Subset.antisymm (Finset.union_subset N.presolvePosArcs_subset_arcs
    N.presolveNegArcs_subset_arcs) fun a ha ↦ Finset.mem_union.mpr ?_
  rcases N.mem_arcs_iff.mp ha with hf | hb | hc | rfl
  · exact N.mem_presolvePosArcs_or_mem_presolveNegArcs_of_forwardArcs hf
      (hfor.isBridge (N.edgeSet_pipeGraph.symm ▸ Finset.mem_coe.mpr
        (N.forwardArcs_subset_pipeArcs hf))) (hf_conn a.1 (N.mem_forwardArcs hf).1)
  · exact N.mem_presolvePosArcs_or_mem_presolveNegArcs_of_backwardArcs hb
      (hfor.isBridge (N.edgeSet_pipeGraph.symm ▸ Finset.mem_coe.mpr
        (N.backwardArcs_subset_pipeArcs hb))) (hb_conn a.2 (N.mem_backwardArcs hb).2.1)
  · exact .inl (N.consumerArcs_subset_presolvePosArcs hc)
  · exact .inl N.depotArc_mem_presolvePosArcs

private lemma pipeGraph_delete_step {N : Network V} {a b : V × V}
    (hb : b ∈ N.pipeArcs) (hba : b ≠ a) : (N.pipeGraph.deleteEdges {a}).Reachable b.1 b.2 :=
  ((Graph.deleteEdges_isLink ..).mpr
    ⟨N.pipeGraph_isLink_self hb, Set.notMem_singleton_iff.mpr hba⟩).reachable

private lemma forward_cut_eq {N : Network V} {q : (V × V) → ℝ} (hbal : N.IsMassBalanced q)
    {a : V × V} {x : V} (hx : x ∈ N.forwardNodes)
    (hdep : ¬ (N.pipeGraph.deleteEdges {a}).Reachable x N.depotArc.2) :
    ∃ S : Finset V, x ∈ S ∧ (∀ w, w ∈ S → (N.pipeGraph.deleteEdges {a}).Reachable x w) ∧
      (∀ b ∈ N.cutInArcs S, b = a) ∧ (∀ b ∈ N.cutOutArcs S, b = a ∨ b ∈ N.consumerArcs) ∧
      ∑ b ∈ N.cutInArcs S, q b = ∑ b ∈ N.cutOutArcs S, q b := by
  classical
  let S := N.forwardNodes.filter fun w ↦ (N.pipeGraph.deleteEdges {a}).Reachable x w
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, .refl (by
    rw [Graph.vertexSet_deleteEdges, N.vertexSet_pipeGraph]; exact N.forwardNodes_subset_nodes hx)⟩
  refine ⟨S, hxS, fun _ hw ↦ (Finset.mem_filter.mp hw).2, fun b hb ↦ ?_, fun b hb ↦ ?_,
    hbal.sum_cutInArcs_eq_sum_cutOutArcs (S := S)
      (fun _ hw ↦ N.forwardNodes_subset_nodes (Finset.mem_filter.mp hw).1)⟩
  · obtain ⟨hbarc, hb1, hb2⟩ := N.mem_cutInArcs_iff.mp hb
    obtain ⟨hb2f, hr2⟩ := Finset.mem_filter.mp hb2
    rcases N.mem_arcs_iff.mp hbarc with hbf | hbb | hbc | rfl
    · by_contra hba; exact hb1 (Finset.mem_filter.mpr ⟨(N.mem_forwardArcs hbf).1,
        hr2.trans (pipeGraph_delete_step (N.forwardArcs_subset_pipeArcs hbf) hba).symm⟩)
    · exact (N.not_mem_backwardNodes_of_mem_forwardNodes hb2f (N.mem_backwardArcs hbb).2.1).elim
    · exact (N.not_mem_backwardNodes_of_mem_forwardNodes hb2f (N.mem_consumerArcs hbc).2).elim
    · exact (hdep hr2).elim
  · obtain ⟨hbarc, hb1, hb2⟩ := N.mem_cutOutArcs_iff.mp hb
    obtain ⟨hb1f, hr1⟩ := Finset.mem_filter.mp hb1
    rcases N.mem_arcs_iff.mp hbarc with hbf | hbb | hbc | rfl
    · exact if hba : b = a then .inl hba else (hb2 (Finset.mem_filter.mpr
        ⟨(N.mem_forwardArcs hbf).2.1,
          hr1.trans (pipeGraph_delete_step (N.forwardArcs_subset_pipeArcs hbf) hba)⟩)).elim
    · exact (N.not_mem_backwardNodes_of_mem_forwardNodes hb1f (N.mem_backwardArcs hbb).1).elim
    · exact .inr hbc
    · exact (N.not_mem_backwardNodes_of_mem_forwardNodes hb1f N.depotArc_endpoints.1).elim

private lemma backward_cut_eq {N : Network V} {q : (V × V) → ℝ} (hbal : N.IsMassBalanced q)
    {a : V × V} {x : V} (hx : x ∈ N.backwardNodes)
    (hdep : ¬ (N.pipeGraph.deleteEdges {a}).Reachable x N.depotArc.1) :
    ∃ T : Finset V, x ∈ T ∧ (∀ w, w ∈ T → (N.pipeGraph.deleteEdges {a}).Reachable x w) ∧
      (∀ b ∈ N.cutOutArcs T, b = a) ∧ (∀ b ∈ N.cutInArcs T, b = a ∨ b ∈ N.consumerArcs) ∧
      ∑ b ∈ N.cutInArcs T, q b = ∑ b ∈ N.cutOutArcs T, q b := by
  classical
  let T := N.backwardNodes.filter fun w ↦ (N.pipeGraph.deleteEdges {a}).Reachable x w
  have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hx, .refl (by
    rw [Graph.vertexSet_deleteEdges, N.vertexSet_pipeGraph]
    exact N.backwardNodes_subset_nodes hx)⟩
  refine ⟨T, hxT, fun _ hw ↦ (Finset.mem_filter.mp hw).2, fun b hb ↦ ?_, fun b hb ↦ ?_,
    hbal.sum_cutInArcs_eq_sum_cutOutArcs (S := T)
      (fun _ hw ↦ N.backwardNodes_subset_nodes (Finset.mem_filter.mp hw).1)⟩
  · obtain ⟨hbarc, hb1, hb2⟩ := N.mem_cutOutArcs_iff.mp hb
    obtain ⟨hb1b, hr1⟩ := Finset.mem_filter.mp hb1
    rcases N.mem_arcs_iff.mp hbarc with hbf | hbb | hbc | rfl
    · exact (N.not_mem_forwardNodes_of_mem_backwardNodes hb1b (N.mem_forwardArcs hbf).1).elim
    · by_contra hba; exact hb2 (Finset.mem_filter.mpr ⟨(N.mem_backwardArcs hbb).2.1,
        hr1.trans (pipeGraph_delete_step (N.backwardArcs_subset_pipeArcs hbb) hba)⟩)
    · exact (N.not_mem_forwardNodes_of_mem_backwardNodes hb1b (N.mem_consumerArcs hbc).1).elim
    · exact (hdep hr1).elim
  · obtain ⟨hbarc, hb1, hb2⟩ := N.mem_cutInArcs_iff.mp hb
    obtain ⟨hb2b, hr2⟩ := Finset.mem_filter.mp hb2
    rcases N.mem_arcs_iff.mp hbarc with hbf | hbb | hbc | rfl
    · exact (N.not_mem_forwardNodes_of_mem_backwardNodes hb2b (N.mem_forwardArcs hbf).2.1).elim
    · exact if hba : b = a then .inl hba else (hb1 (Finset.mem_filter.mpr
        ⟨(N.mem_backwardArcs hbb).1,
          hr2.trans (pipeGraph_delete_step (N.backwardArcs_subset_pipeArcs hbb) hba).symm⟩)).elim
    · exact .inr hbc
    · exact (N.not_mem_forwardNodes_of_mem_backwardNodes hb2b N.depotArc_endpoints.2).elim

private lemma cut_pair_pos {q : (V × V) → ℝ} {A B : Finset (V × V)} {a : V × V}
    (hsum : ∑ b ∈ A, q b = ∑ b ∈ B, q b) (hA : ∀ b ∈ A, b = a) (haA : a ∈ A) (haB : a ∉ B)
    (hB : ∀ b ∈ B, b = a ∨ 0 ≤ q b) : 0 ≤ q a := by
  have hAeq : A = {a} := Subset.antisymm (fun b hb ↦ Finset.mem_singleton.mpr (hA b hb))
    (Finset.singleton_subset_iff.mpr haA)
  rw [hAeq, Finset.sum_singleton] at hsum
  exact hsum ▸ Finset.sum_nonneg fun b hb ↦ (hB b hb).resolve_left fun heq ↦ haB (heq ▸ hb)

private lemma cut_pair_neg {q : (V × V) → ℝ} {A B : Finset (V × V)} {a : V × V}
    (hsum : ∑ b ∈ A, q b = ∑ b ∈ B, q b) (hA : ∀ b ∈ A, b = a) (haA : a ∉ A) (haB : a ∈ B)
    (hB : ∀ b ∈ B, b = a ∨ 0 ≤ q b) : q a ≤ 0 := by
  classical
  have hAeq : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ haA (hA b hb ▸ hb)
  rw [hAeq, Finset.sum_empty, ← Finset.add_sum_erase _ _ haB] at hsum
  linarith [Finset.sum_nonneg fun b hb ↦
    (hB b (Finset.mem_erase.mp hb).2).resolve_left (Finset.mem_erase.mp hb).1]

/-- **Cut-flow sign soundness of flow direction presolve**: for any mass-balanced flow `q` on `N`
with nonnegative consumer flows `0 ≤ q a` (`a ∈ N.consumerArcs`) and `0 ≤ q N.depotArc`, every arc
in `N.presolvePosArcs` has `0 ≤ q a` and every arc in `N.presolveNegArcs` has `q a ≤ 0`. -/
theorem Network.IsMassBalanced.presolve_flow_signs {N : Network V} {q : (V × V) → ℝ}
    (hbal : N.IsMassBalanced q) (hc : ∀ a ∈ N.consumerArcs, 0 ≤ q a) (hd : 0 ≤ q N.depotArc) :
    (∀ a ∈ N.presolvePosArcs, 0 ≤ q a) ∧ (∀ a ∈ N.presolveNegArcs, q a ≤ 0) := by
  classical
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · rcases N.mem_presolvePosArcs_iff.mp ha with hca | rfl | ⟨hf, hbr, hr⟩ | ⟨hb, hbr, hr⟩
    · exact hc a hca
    · exact hd
    · have hnot := hbr.not_reachable_deleteEdges
        (N.pipeGraph_isLink_self (N.forwardArcs_subset_pipeArcs hf))
      obtain ⟨S, ha2S, hrS, hcin, hcout, hsum⟩ := forward_cut_eq hbal (a := a)
        (N.mem_forwardArcs hf).2.1 (fun h ↦ hnot (hr.symm.trans h.symm))
      exact cut_pair_pos hsum hcin
        (N.mem_cutInArcs_iff.mpr ⟨N.forwardArcs_subset_arcs hf, fun h ↦ hnot (hrS _ h).symm, ha2S⟩)
        (fun h ↦ hnot (hrS _ (N.mem_cutOutArcs_iff.mp h).2.1).symm)
        (fun b hb ↦ (hcout b hb).imp_right (hc b))
    · have hnot := hbr.not_reachable_deleteEdges
        (N.pipeGraph_isLink_self (N.backwardArcs_subset_pipeArcs hb))
      obtain ⟨T, ha1T, hrT, hcout, hcin, hsum⟩ := backward_cut_eq hbal (a := a)
        (N.mem_backwardArcs hb).1 (fun h ↦ hnot (h.trans hr))
      exact cut_pair_pos hsum.symm hcout
        (N.mem_cutOutArcs_iff.mpr ⟨N.backwardArcs_subset_arcs hb, ha1T, fun h ↦ hnot (hrT _ h)⟩)
        (fun h ↦ hnot (hrT _ (N.mem_cutInArcs_iff.mp h).2.2))
        (fun b hb' ↦ (hcin b hb').imp_right (hc b))
  · rcases N.mem_presolveNegArcs_iff.mp ha with ⟨hf, hbr, hr⟩ | ⟨hb, hbr, hr⟩
    · have hnot := hbr.not_reachable_deleteEdges
        (N.pipeGraph_isLink_self (N.forwardArcs_subset_pipeArcs hf))
      obtain ⟨S, ha1S, hrS, hcin, hcout, hsum⟩ := forward_cut_eq hbal (a := a)
        (N.mem_forwardArcs hf).1 (fun h ↦ hnot (h.trans hr))
      exact cut_pair_neg hsum hcin
        (fun h ↦ hnot (hrS _ (N.mem_cutInArcs_iff.mp h).2.2))
        (N.mem_cutOutArcs_iff.mpr ⟨N.forwardArcs_subset_arcs hf, ha1S, fun h ↦ hnot (hrS _ h)⟩)
        (fun b hb ↦ (hcout b hb).imp_right (hc b))
    · have hnot := hbr.not_reachable_deleteEdges
        (N.pipeGraph_isLink_self (N.backwardArcs_subset_pipeArcs hb))
      obtain ⟨T, ha2T, hrT, hcout, hcin, hsum⟩ := backward_cut_eq hbal (a := a)
        (N.mem_backwardArcs hb).2.1 (fun h ↦ hnot (hr.symm.trans h.symm))
      exact cut_pair_neg hsum.symm hcout
        (fun h ↦ hnot (hrT _ (N.mem_cutOutArcs_iff.mp h).2.1).symm)
        (N.mem_cutInArcs_iff.mpr ⟨N.backwardArcs_subset_arcs hb, fun h ↦ hnot (hrT _ h).symm,
          ha2T⟩)
        (fun b hb' ↦ (hcin b hb').imp_right (hc b))

/-- **Velocity and mass-flow sign bounds on `IsInstantFeasible` states**: any instantaneously
feasible network state satisfies `0 ≤ vel a ∧ 0 ≤ D.massFlowAt vel a` on `D.net.presolvePosArcs`
and `vel a ≤ 0 ∧ D.massFlowAt vel a ≤ 0` on `D.net.presolveNegArcs`. -/
theorem NetworkDesign.IsInstantFeasible.presolve_flow_signs {D : NetworkDesign V}
    {powerDemand vel pStart pEnd tStart tEnd : (V × V) → ℝ} {pNode tNode : V → ℝ}
    {pWaste pGas pPress : ℝ}
    (h : D.IsInstantFeasible powerDemand vel pStart pEnd tStart tEnd pNode tNode
      pWaste pGas pPress) :
    (∀ a ∈ D.net.presolvePosArcs, 0 ≤ vel a ∧ 0 ≤ D.massFlowAt vel a) ∧
      (∀ a ∈ D.net.presolveNegArcs, vel a ≤ 0 ∧ D.massFlowAt vel a ≤ 0) := by
  obtain ⟨hbal, _, _, hcons, hdep, _⟩ := D.isInstantFeasible_iff.mp h
  have hc_q : ∀ a ∈ D.net.consumerArcs, 0 ≤ D.massFlowAt vel a := fun a ha ↦ by
    rw [D.massFlowAt_def, arcMassFlow_def]
    exact (massFlow_nonneg_iff (D.diam_pos a (D.net.consumerArcs_subset_arcs ha))
      D.fluid.density_pos).mpr (hasConsumerAt_iff.mp (Network.hasConsumers_iff.mp hcons a ha)).1
  have hd_q : 0 ≤ D.massFlowAt vel D.net.depotArc := by
    rw [D.massFlowAt_def, arcMassFlow_def]
    exact (massFlow_nonneg_iff (D.diam_pos _ D.net.depotArc_mem_arcs)
      D.fluid.density_pos).mpr (Network.hasDepotAlg_iff.mp hdep).2.1
  obtain ⟨hq_pos, hq_neg⟩ := hbal.presolve_flow_signs hc_q hd_q
  refine ⟨fun a ha ↦ ⟨?_, hq_pos a ha⟩, fun a ha ↦ ⟨?_, hq_neg a ha⟩⟩
  · have hq := hq_pos a ha; rwa [D.massFlowAt_def, arcMassFlow_def,
      massFlow_nonneg_iff (D.diam_pos a (D.net.presolvePosArcs_subset_arcs ha))
        D.fluid.density_pos] at hq
  · have hq := hq_neg a ha; rwa [D.massFlowAt_def, arcMassFlow_def,
      massFlow_nonpos_iff (D.diam_pos a (D.net.presolveNegArcs_subset_arcs ha))
        D.fluid.density_pos] at hq

/-- Stationary-snapshot velocity and mass-flow sign bounds on `presolvePosArcs` and
`presolveNegArcs`. -/
theorem NetworkDesign.IsStationaryFeasible.presolve_flow_signs {D : NetworkDesign V}
    {powerDemand0 : (V × V) → ℝ} {S : StationarySnapshot V}
    (hS : D.IsStationaryFeasible powerDemand0 S) :
    (∀ a ∈ D.net.presolvePosArcs, 0 ≤ S.vel a ∧ 0 ≤ D.massFlowAt S.vel a) ∧
      (∀ a ∈ D.net.presolveNegArcs, S.vel a ≤ 0 ∧ D.massFlowAt S.vel a ≤ 0) :=
  (D.isStationaryFeasible_iff.mp hS).2.presolve_flow_signs

/-- Continuous-trajectory velocity and mass-flow sign bounds on `presolvePosArcs` and
`presolveNegArcs` at every time $t \in [0, t_{\mathrm{end}}]$. -/
theorem NetworkDesign.IsContinuousFeasible.presolve_flow_signs {D : NetworkDesign V}
    {tEnd : ℝ} {powerDemand : (V × V) → ℝ → ℝ} {X : NetworkTrajectory V}
    (hX : D.IsContinuousFeasible tEnd powerDemand X) {t : ℝ} (ht : t ∈ Set.Icc 0 tEnd) :
    (∀ a ∈ D.net.presolvePosArcs, 0 ≤ X.vel a t ∧ 0 ≤ D.massFlowAt (fun b ↦ X.vel b t) a) ∧
      (∀ a ∈ D.net.presolveNegArcs, X.vel a t ≤ 0 ∧ D.massFlowAt (fun b ↦ X.vel b t) a ≤ 0) :=
  ((D.isContinuousFeasible_iff.mp hX).2.2.2.1 t ht).presolve_flow_signs

end PresolveAndCutSoundness

/-! ### 3. Smoothed Pipe Friction Term and Erratum 1 Counterexample -/

section SmoothedFriction
variable {V : Type*}

/-- Presolved pipe friction momentum term replacing $|v_a| v_a$ by $+v_a^2$ on `posArcs` and
$-v_a^2$ on `negArcs`, while retaining `pipeFrictionTerm` on unpresolved arcs. -/
noncomputable def presolvedFrictionTerm (posArcs negArcs : Finset (V × V))
    (fric diam rho : ℝ) (a : V × V) (vel : ℝ) : ℝ := by
  classical
  exact if a ∈ posArcs then fric * (vel ^ 2 * rho) / (2 * diam)
    else if a ∈ negArcs then -(fric * (vel ^ 2 * rho) / (2 * diam))
    else pipeFrictionTerm fric diam rho vel

/-- Evaluation of `presolvedFrictionTerm` on `a ∈ posArcs`. -/
@[simp, grind =] theorem presolvedFrictionTerm_of_mem_pos (posArcs negArcs : Finset (V × V))
    (fric diam rho : ℝ) {a : V × V} (ha : a ∈ posArcs) (vel : ℝ) :
    presolvedFrictionTerm posArcs negArcs fric diam rho a vel =
      fric * (vel ^ 2 * rho) / (2 * diam) := by simp [presolvedFrictionTerm, ha]

/-- Evaluation of `presolvedFrictionTerm` on `a ∈ negArcs` when `Disjoint posArcs negArcs`. -/
theorem presolvedFrictionTerm_of_mem_neg {posArcs negArcs : Finset (V × V)}
    (hdisj : Disjoint posArcs negArcs) (fric diam rho : ℝ) {a : V × V} (ha : a ∈ negArcs)
    (vel : ℝ) :
    presolvedFrictionTerm posArcs negArcs fric diam rho a vel =
      -(fric * (vel ^ 2 * rho) / (2 * diam)) := by
  simp [presolvedFrictionTerm, Finset.disjoint_right.mp hdisj ha, ha]

/-- Evaluation of `presolvedFrictionTerm` outside `posArcs` and `negArcs`. -/
@[simp, grind =] theorem presolvedFrictionTerm_of_notMem (posArcs negArcs : Finset (V × V))
    (fric diam rho : ℝ) {a : V × V} (hp : a ∉ posArcs) (hn : a ∉ negArcs) (vel : ℝ) :
    presolvedFrictionTerm posArcs negArcs fric diam rho a vel =
      pipeFrictionTerm fric diam rho vel := by simp [presolvedFrictionTerm, hp, hn]

/-- Exact agreement between `presolvedFrictionTerm` and `pipeFrictionTerm` whenever velocities on
`posArcs` are nonnegative and velocities on `negArcs` are nonpositive. -/
theorem presolvedFrictionTerm_eq_pipeFrictionTerm (posArcs negArcs : Finset (V × V))
    (fric diam rho : ℝ) (a : V × V) (vel : ℝ)
    (hpos : a ∈ posArcs → 0 ≤ vel) (hneg : a ∈ negArcs → vel ≤ 0) :
    presolvedFrictionTerm posArcs negArcs fric diam rho a vel =
      pipeFrictionTerm fric diam rho vel := by
  by_cases hp : a ∈ posArcs
  · rw [presolvedFrictionTerm_of_mem_pos _ _ _ _ _ hp, pipeFrictionTerm_of_nonneg (hpos hp)]
  · by_cases hn : a ∈ negArcs
    · simp only [presolvedFrictionTerm, hp, hn, ↓reduceIte, pipeFrictionTerm_of_nonpos (hneg hn)]
    · exact presolvedFrictionTerm_of_notMem _ _ _ _ _ hp hn vel

/-- On any `a ∈ posArcs` or `a ∈ negArcs`, `presolvedFrictionTerm` is $C^\infty$-smooth in `vel`,
eliminating the $|v_a|$ derivative discontinuity at `vel = 0`. -/
theorem contDiff_presolvedFrictionTerm_of_mem (posArcs negArcs : Finset (V × V))
    (fric diam rho : ℝ) {a : V × V} (ha : a ∈ posArcs ∨ a ∈ negArcs) :
    ContDiff ℝ ∞ (presolvedFrictionTerm posArcs negArcs fric diam rho a) := by
  have hquad : ContDiff ℝ ∞ (fun vel : ℝ ↦ fric * (vel ^ 2 * rho) / (2 * diam)) :=
    (contDiff_const.mul ((contDiff_id.pow 2).mul contDiff_const)).div_const (2 * diam)
  by_cases hp : a ∈ posArcs
  · exact (funext (presolvedFrictionTerm_of_mem_pos posArcs negArcs fric diam rho hp)) ▸ hquad
  · have heq : presolvedFrictionTerm posArcs negArcs fric diam rho a =
        fun vel ↦ -(fric * (vel ^ 2 * rho) / (2 * diam)) :=
      funext fun _ ↦ by simp [presolvedFrictionTerm, hp, ha.resolve_left hp]
    exact heq ▸ hquad.neg

private theorem not_reachable_of_forall_not_isLink {α β : Type*} {G : Graph α β} {x y : α}
    (hno : ∀ e z, ¬ G.IsLink e x z) (hxy : x ≠ y) : ¬ G.Reachable x y := by
  intro hr; obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr
  cases p with | nil => exact hxy rfl | cons e hlink _ => exact hno e _ hlink

/-- On `simpleLoopNetwork`, the forward pipe `(0, 1)` belongs to `presolvePosArcs`. -/
theorem simpleLoopNetwork_mem_presolvePosArcs_01 :
    ((0 : Fin 4), (1 : Fin 4)) ∈ simpleLoopNetwork.presolvePosArcs := by
  have hbr : simpleLoopNetwork.pipeGraph.IsBridge (0, 1) := by
    rw [(simpleLoopNetwork.pipeGraph_isLink_self
      (by rw [simpleLoopNetwork_pipeArcs]; decide)).isBridge_iff_not_reachable_deleteEdges]
    refine not_reachable_of_forall_not_isLink (fun e z h ↦ ?_) (by decide)
    obtain ⟨hpl, hne⟩ := (Graph.deleteEdges_isLink ..).mp h
    obtain ⟨he, h12⟩ := simpleLoopNetwork.pipeGraph_isLink_iff.mp hpl
    rw [simpleLoopNetwork_pipeArcs, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hne (Set.mem_singleton _)
    · rcases h12 with ⟨h0, _⟩ | ⟨_, h0⟩ <;> exact absurd h0 (by decide)
  refine simpleLoopNetwork.mem_presolvePosArcs_iff.mpr (.inr (.inr (.inl
    ⟨by rw [simpleLoopNetwork_forwardArcs]; decide, hbr, ?_⟩)))
  rw [simpleLoopNetwork_depotArc]; exact .refl (by
    rw [Graph.vertexSet_deleteEdges, simpleLoopNetwork.vertexSet_pipeGraph,
      simpleLoopNetwork_nodes]
    decide)

private noncomputable def loopQ0 : ℝ := massFlow samplePipe.diam standardWaterFluid.density 1
private noncomputable def loopDp : ℝ :=
  samplePipe.length * pipeFrictionTerm samplePipe.friction samplePipe.diam
    standardWaterFluid.density 1
private noncomputable def loopC01 : ℝ → ℝ :=
  stationaryTempCurve samplePipe standardWaterFluid 1 370
private noncomputable def loopC32 : ℝ → ℝ :=
  stationaryTempCurve samplePipe standardWaterFluid 1 330
private noncomputable def loopPNode : Fin 4 → ℝ :=
  ![400000 + 3 * loopDp, 400000 + 2 * loopDp, 400000, 400000 + loopDp]
private noncomputable def loopTNode : Fin 4 → ℝ :=
  ![370, loopC01 samplePipe.length, loopC32 samplePipe.length, 330]
private noncomputable def loopPw : ℝ :=
  loopQ0 * standardWaterFluid.heatCapacity * (370 - loopC32 samplePipe.length)
private noncomputable def loopPp : ℝ := (loopQ0 / standardWaterFluid.density) * (3 * loopDp)

private noncomputable def loopDesign (N : Network (Fin 4)) : NetworkDesign (Fin 4) :=
  { net := N, fluid := standardWaterFluid, pipe := fun _ ↦ samplePipe,
    diam := fun _ ↦ samplePipe.diam, diam_eq_pipe_diam := fun _ _ ↦ rfl,
    diam_pos := fun _ _ ↦ samplePipe.diam_pos, tBf := 330,
    tFfMin := fun a ↦ if a = (1, 2) then 375 else 350, pStag := 400000, xiP := 1, xiT := 1,
    pLo := fun _ ↦ 300000, pHi := fun _ ↦ 400000 + 4 * loopDp, tLo := fun _ ↦ 280,
    tHi := fun _ ↦ 400, pWasteMax := loopPw + 1, pGasMax := 1, pPressMax := loopPp + 1,
    ωw := 1, ωg := 2, ωp := 3 }

private noncomputable def loopSnapshot : StationarySnapshot (Fin 4) :=
  { vel := fun a ↦ if a = (1, 2) then 0 else 1,
    tempPipe := fun a ↦ if a.1 = 0 then loopC01 else loopC32,
    pNode := loopPNode, tNode := loopTNode, pStart := fun a ↦ loopPNode a.1,
    pEnd := fun a ↦ loopPNode a.2, tStart := fun a ↦ if a = (1, 2) then 375 else loopTNode a.1,
    tEnd := fun a ↦ if a = (1, 2) then 330 else loopTNode a.2,
    pWaste := loopPw, pGas := 0, pPress := loopPp }

private noncomputable def loopDemand : (Fin 4 × Fin 4) → ℝ := fun a ↦
  if a = (1, 2) then 0
  else loopQ0 * standardWaterFluid.heatCapacity * (loopC01 samplePipe.length - 330)

private lemma loop_param_bounds :
    0 < loopQ0 ∧ 0 < loopDp ∧ 350 ≤ loopC01 samplePipe.length ∧
      loopC01 samplePipe.length < 370 ∧ 280 < loopC32 samplePipe.length ∧
      loopC32 samplePipe.length < 330 := by
  have hrate : pipeThermalLossRate samplePipe standardWaterFluid standardWaterFluid.density =
      1 / 418000 := by
    rw [pipeThermalLossRate_def, samplePipe_heatTransfer, standardWaterFluid_heatCapacity,
      standardWaterFluid_density, samplePipe_diam]; norm_num
  have hexp_lt : Real.exp
      (-(pipeThermalLossRate samplePipe standardWaterFluid standardWaterFluid.density / 1) *
        samplePipe.length) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [hrate, samplePipe_length]; norm_num)
  refine ⟨(massFlow_pos_iff samplePipe.diam_pos standardWaterFluid.density_pos).mpr zero_lt_one,
    mul_pos samplePipe.length_pos
      (pipeFrictionTerm_pos samplePipe_friction_pos samplePipe.diam_pos
        standardWaterFluid.density_pos zero_lt_one), ?_, ?_, ?_, ?_⟩
  · dsimp only [loopC01]; rw [stationaryTempCurve_def, standardWaterFluid_soilTemp, hrate,
      samplePipe_length]; linarith [Real.add_one_le_exp (-((1 : ℝ) / 418000 / 1) * 150)]
  · dsimp only [loopC01]; rw [stationaryTempCurve_def, standardWaterFluid_soilTemp]
    linarith [mul_lt_mul_of_pos_left hexp_lt (by norm_num : (0 : ℝ) < 90)]
  · dsimp only [loopC32]; rw [stationaryTempCurve_def, standardWaterFluid_soilTemp]
    linarith [mul_pos (by norm_num : (0 : ℝ) < 50) (Real.exp_pos
      (-(pipeThermalLossRate samplePipe standardWaterFluid standardWaterFluid.density / 1) *
        samplePipe.length))]
  · dsimp only [loopC32]; rw [stationaryTempCurve_def, standardWaterFluid_soilTemp]
    linarith [mul_lt_mul_of_pos_left hexp_lt (by norm_num : (0 : ℝ) < 50)]

private lemma loop_stationaryFeasible {N : Network (Fin 4)}
    (harcs : N.arcs = {(0, 1), (3, 2), (1, 3), (2, 0)} ∨
      N.arcs = {(0, 1), (3, 2), (1, 3), (1, 2), (2, 0)})
    (hp : N.pipeArcs = {(0, 1), (3, 2)}) (hd : N.depotArc = (2, 0))
    (hc : ∀ a ∈ N.consumerArcs, a = (1, 3) ∨ a = (1, 2)) :
    (loopDesign N).IsStationaryFeasible loopDemand loopSnapshot ∧
      (∀ u, N.nodalInflow loopSnapshot.vel
        ((loopDesign N).massFlowAt loopSnapshot.vel) u = loopQ0) ∧
      N.IsMassBalanced ((loopDesign N).massFlowAt loopSnapshot.vel) ∧
      N.HasTemperatureMixing loopSnapshot.vel ((loopDesign N).massFlowAt loopSnapshot.vel)
        loopSnapshot.tNode loopSnapshot.tStart loopSnapshot.tEnd := by
  obtain ⟨hq0, hdp, hT1_ge, _, hT2_gt, hT2_lt⟩ := loop_param_bounds
  let D := loopDesign N; let S := loopSnapshot
  have hq_if : ∀ a, D.massFlowAt S.vel a = if a = (1, 2) then 0 else loopQ0 := fun a ↦ by
    rw [D.massFlowAt_def, arcMassFlow_def]; dsimp only [D, loopDesign, S, loopSnapshot]
    split_ifs <;> [exact massFlow_zero_right _ _; rfl]
  have hv_ge : ∀ a, (0 ≤ S.vel a) ↔ True := fun a ↦ by
    dsimp [S, loopSnapshot]; split_ifs <;> norm_num
  have hv_le : ∀ a, (S.vel a ≤ 0) ↔ a = (1, 2) := fun a ↦ by
    dsimp [S, loopSnapshot]; split_ifs with h <;> simp [h]
  have hv_lt : ∀ a, (S.vel a < 0) ↔ False := fun a ↦ by
    dsimp [S, loopSnapshot]; split_ifs <;> norm_num
  have hv_gt : ∀ a, (0 < S.vel a) ↔ a ≠ (1, 2) := fun a ↦ by
    dsimp [S, loopSnapshot]; split_ifs with h <;> simp [h]
  have houtf_eq : ∀ u : Fin 4, N.outflowArcs S.vel u = {(u, ![1, 3, 0, 2] u)} := fun u ↦ by
    ext ⟨i, j⟩; rcases harcs with hA | hA <;>
      simp only [Network.mem_outflowArcs_iff, hv_lt, hv_gt, and_false, false_or,
        Network.mem_outEdges_iff, hA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        ne_eq]
    all_goals fin_cases u <;> fin_cases i <;> fin_cases j <;> decide
  have hinf_or : (∀ u : Fin 4, N.inflowArcs S.vel u = {(![2, 0, 3, 1] u, u)}) ∨
      (∀ u : Fin 4, N.inflowArcs S.vel u = if u = 0 then {(2, 0)}
        else if u = 1 then {(0, 1), (1, 2)} else if u = 2 then {(3, 2), (1, 2)}
        else {(1, 3)}) :=
    harcs.imp
      (fun hA u ↦ by
        ext ⟨i, j⟩; simp only [Network.mem_inflowArcs_iff, hv_ge, hv_le, and_true,
          Network.mem_inEdges_iff, Network.mem_outEdges_iff, hA, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases u <;> fin_cases i <;> fin_cases j <;> decide)
      (fun hA u ↦ by
        ext ⟨i, j⟩; simp only [Network.mem_inflowArcs_iff, hv_ge, hv_le, and_true,
          Network.mem_inEdges_iff, Network.mem_outEdges_iff, hA, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases u <;> fin_cases i <;> fin_cases j <;> decide)
  have hnodal : ∀ u : Fin 4, N.nodalInflow S.vel (D.massFlowAt S.vel) u = loopQ0 := fun u ↦ by
    rw [Network.nodalInflow_def]
    rcases hinf_or with hinf | hinf <;> rw [hinf u] <;> fin_cases u <;> simp [hq_if, abs_of_pos hq0]
  have hbal : N.IsMassBalanced (D.massFlowAt S.vel) := Network.isMassBalanced_iff.mpr fun u _ ↦ by
    rw [Network.isMassBalancedAt_iff]
    rcases harcs with hA | hA
    · have hi : N.inEdges u = {(![2, 0, 3, 1] u, u)} := by
        ext ⟨i, j⟩; simp only [Network.mem_inEdges_iff, hA, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases u <;> fin_cases i <;> fin_cases j <;> decide
      have ho : N.outEdges u = {(u, ![1, 3, 0, 2] u)} := by
        ext ⟨i, j⟩; simp only [Network.mem_outEdges_iff, hA, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases u <;> fin_cases i <;> fin_cases j <;> decide
      rw [hi, ho]; fin_cases u <;> simp [hq_if]
    · have hi : N.inEdges u = if u = 2 then {(3, 2), (1, 2)} else {(![2, 0, 3, 1] u, u)} := by
        ext ⟨i, j⟩; simp only [Network.mem_inEdges_iff, hA, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases u <;> fin_cases i <;> fin_cases j <;> decide
      have ho : N.outEdges u = if u = 1 then {(1, 3), (1, 2)} else {(u, ![1, 3, 0, 2] u)} := by
        ext ⟨i, j⟩; simp only [Network.mem_outEdges_iff, hA, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        fin_cases u <;> fin_cases i <;> fin_cases j <;> decide
      rw [hi, ho]; fin_cases u <;> simp [hq_if]
  have hmix : N.HasTemperatureMixing S.vel (D.massFlowAt S.vel) S.tNode S.tStart S.tEnd :=
    Network.hasTemperatureMixing_iff.mpr fun u _ ↦ by
      rw [Network.hasTemperatureMixingAt_iff, hnodal u, houtf_eq u]
      refine ⟨hq0, ?_, fun a ha ↦ ?_⟩
      · rcases hinf_or with hinf | hinf <;> rw [hinf u] <;> simp only [hq_if] <;>
          fin_cases u <;> simp [S, loopSnapshot, loopTNode, abs_of_pos hq0, hq0.ne']
      · rw [Finset.mem_singleton] at ha; subst ha
        fin_cases u <;> simp [S, loopSnapshot, loopTNode]
  have hpw : 0 < loopPw := mul_pos (mul_pos hq0 standardWaterFluid.heatCapacity_pos) (by linarith)
  have hpp : 0 < loopPp := mul_pos (div_pos hq0 standardWaterFluid.density_pos) (by linarith)
  have hpipes : ∀ a ∈ D.net.pipeArcs,
      IsStationaryMomentum (D.pipe a) D.fluid (D.pipe a).friction (S.vel a) (S.pStart a)
        (S.pEnd a) ∧ IsStationaryThermalOn (D.pipe a) D.fluid (S.vel a) (S.tempPipe a) ∧
        S.tStart a = S.tempPipe a 0 ∧ S.tEnd a = S.tempPipe a (D.pipe a).length := fun a ha ↦ by
    have ha' : a = (0, 1) ∨ a = (3, 2) := by
      change a ∈ N.pipeArcs at ha; rw [hp] at ha; simpa using ha
    rcases ha' with rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · have h01 : ((0 : Fin 4), (1 : Fin 4)) ≠ (1, 2) := by decide
        rw [isStationaryMomentum_iff_pEnd_eq]
        dsimp only [D, loopDesign, S, loopSnapshot, loopPNode, loopDp]
        rw [samplePipe_slope]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, h01, ↓reduceIte,
          mul_zero]; ring
      · exact isStationaryThermalOn_iff.mpr fun x _ ↦ by
          dsimp only [D, loopDesign, S, loopSnapshot]; simp only [↓reduceIte]
          exact isStationaryThermalAt_stationaryTempCurve _ _ one_ne_zero 370 x
      · dsimp only [D, loopDesign, S, loopSnapshot, loopTNode, loopC01]
        simp [stationaryTempCurve_zero]
      · dsimp only [D, loopDesign, S, loopSnapshot, loopTNode]; simp
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [isStationaryMomentum_iff_pEnd_eq]
        dsimp only [D, loopDesign, S, loopSnapshot, loopPNode, loopDp]
        rw [samplePipe_slope]; simp
      · exact isStationaryThermalOn_iff.mpr fun x _ ↦ by
          dsimp only [D, loopDesign, S, loopSnapshot]; simp only [Fin.reduceEq, ↓reduceIte]
          exact isStationaryThermalAt_stationaryTempCurve _ _ one_ne_zero 330 x
      · dsimp only [D, loopDesign, S, loopSnapshot, loopTNode, loopC32]
        simp [stationaryTempCurve_zero]
      · dsimp only [D, loopDesign, S, loopSnapshot, loopTNode]; simp
  have hbnds : N.HasBoundsAt D.pLo D.pHi D.tLo D.tHi D.pWasteMax D.pGasMax D.pPressMax S.pNode
      S.tNode S.pWaste S.pGas S.pPress := by
    obtain ⟨_, _, _, hT1_lt, _, _⟩ := loop_param_bounds
    exact Network.hasBoundsAt_iff.mpr ⟨fun u _ ↦ by
        dsimp only [D, loopDesign, S, loopSnapshot, loopPNode, loopTNode]
        fin_cases u <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Set.mem_Icc] <;>
          refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨hpw.le, by dsimp only [D, loopDesign, S, loopSnapshot]; linarith⟩,
      ⟨le_rfl, zero_le_one⟩,
      ⟨hpp.le, by dsimp only [D, loopDesign, S, loopSnapshot]; linarith⟩⟩
  refine ⟨D.isStationaryFeasible_iff.mpr ⟨hpipes, D.isInstantFeasible_iff.mpr
    ⟨hbal, (N.hasPressureContinuity_iff_forall_arcs _ _ _).mpr fun _ _ ↦ ⟨rfl, rfl⟩,
      hmix, ?_, ?_, hbnds⟩⟩, hnodal, hbal, hmix⟩
  · refine (N.hasConsumers_iff_endpoints _ _ _ _ _ _ _ _ _ _).mpr fun a ha ↦ ?_
    rcases hc a ha with rfl | rfl
    · refine ⟨by dsimp only [S, loopSnapshot]; norm_num, ?_,
        by dsimp only [D, loopDesign, S, loopSnapshot, loopTNode]; simp,
        by dsimp only [D, loopDesign, S, loopSnapshot, loopTNode]; simpa using hT1_ge,
        by change 400000 + loopDp ≤ 400000 + 2 * loopDp; linarith⟩
      rw [hq_if (1, 3)]; dsimp only [D, loopDesign, S, loopSnapshot, loopDemand, loopTNode]; simp
    · refine ⟨by dsimp only [S, loopSnapshot]; norm_num, ?_,
        by dsimp only [D, loopDesign, S, loopSnapshot]; norm_num,
        by dsimp only [D, loopDesign, S, loopSnapshot]; norm_num,
        by change 400000 ≤ 400000 + 2 * loopDp; linarith⟩
      rw [hq_if (1, 2)]; dsimp only [D, loopDesign, S, loopSnapshot, loopDemand]; norm_num
  · refine (N.hasDepotAlg_iff_endpoints _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨standardWaterFluid.density_pos, ?_, ?_, ?_, ?_⟩
    · rw [hd]; dsimp only [S, loopSnapshot]; norm_num
    · rw [hd]; dsimp only [D, loopDesign, S, loopSnapshot, loopPNode]; simp
    · rw [hq_if N.depotArc, hd]
      dsimp only [D, loopDesign, S, loopSnapshot, loopPp, loopPNode]; simp
    · rw [hq_if N.depotArc, hd]
      dsimp only [D, loopDesign, S, loopSnapshot, loopPw, loopTNode]; simp

/-- **Genuine-carrier counterexample to the literal friction display**: on `simpleLoopNetwork`,
there exist `D : NetworkDesign (Fin 4)`, `powerDemand0`, and a stationary-feasible snapshot `S`
such that `a = (0, 1) ∈ D.net.pipeArcs ∩ D.net.presolvePosArcs`, while the presolved friction term
$\lambda_a v_a^2 \rho / (2 D_a)$ is strictly positive—hence neither equal to `0` nor equal to its
negation $-\lambda_a v_a^2 \rho / (2 D_a)$. -/
theorem exists_feasible_simpleLoopNetwork_friction_ne_zero :
    ∃ (D : NetworkDesign (Fin 4)) (powerDemand0 : (Fin 4 × Fin 4) → ℝ)
      (S : StationarySnapshot (Fin 4)) (a : Fin 4 × Fin 4),
      D.net = simpleLoopNetwork ∧
      D.IsStationaryFeasible powerDemand0 S ∧
      a ∈ D.net.pipeArcs ∩ D.net.presolvePosArcs ∧
      (D.pipe a).friction * (S.vel a ^ 2 * D.fluid.density) / (2 * (D.pipe a).diam) ≠ 0 ∧
      (D.pipe a).friction * (S.vel a ^ 2 * D.fluid.density) / (2 * (D.pipe a).diam) ≠
        -((D.pipe a).friction * (S.vel a ^ 2 * D.fluid.density) / (2 * (D.pipe a).diam)) := by
  have hS := (loop_stationaryFeasible (.inl simpleLoopNetwork_arcs) simpleLoopNetwork_pipeArcs
    simpleLoopNetwork_depotArc fun a ha ↦
      .inl (by simpa [simpleLoopNetwork_consumerArcs] using ha)).1
  have hpos : 0 < ((loopDesign simpleLoopNetwork).pipe (0, 1)).friction *
      (loopSnapshot.vel (0, 1) ^ 2 * (loopDesign simpleLoopNetwork).fluid.density) /
      (2 * ((loopDesign simpleLoopNetwork).pipe (0, 1)).diam) :=
    div_pos (mul_pos samplePipe_friction_pos (mul_pos (by norm_num [loopSnapshot])
      standardWaterFluid.density_pos)) (mul_pos zero_lt_two samplePipe.diam_pos)
  exact ⟨loopDesign simpleLoopNetwork, loopDemand, loopSnapshot, (0, 1), rfl, hS,
    Finset.mem_inter.mpr ⟨by rw [loopDesign, simpleLoopNetwork_pipeArcs]; decide,
      simpleLoopNetwork_mem_presolvePosArcs_01⟩, hpos.ne', by linarith⟩

end SmoothedFriction

/-! ### 4. Presolved MPCC and Smooth NLP Mixing Simplifications + Erratum 2 Counterexample -/

section PresolvedMixing
variable {V : Type*}

/-- Presolved MPCC nodal temperature mixing at vertex `u` with fixed positive-flow arc set
`posArcs` and negative-flow arc set `negArcs`, defined at nodes with strictly positive inflow. -/
def Network.HasPresolvedMPCCMixingAt (N : Network V) (posArcs negArcs : Finset (V × V))
    (posFlow negFlow : (V × V) → ℝ) (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ)
    (u : V) : Prop := by
  classical
  exact 0 < (∑ a ∈ N.inEdges u \ negArcs, posFlow a) + ∑ a ∈ N.outEdges u \ posArcs, negFlow a ∧
    tNode u = ((∑ a ∈ N.inEdges u \ negArcs, posFlow a * arcNodeVal tStart tEnd a u) +
        ∑ a ∈ N.outEdges u \ posArcs, negFlow a * arcNodeVal tStart tEnd a u) /
      ((∑ a ∈ N.inEdges u \ negArcs, posFlow a) + ∑ a ∈ N.outEdges u \ posArcs, negFlow a) ∧
    (∀ a ∈ N.outEdges u \ (posArcs ∪ negArcs),
      0 = posFlow a * (arcNodeVal tStart tEnd a u - tNode u)) ∧
    (∀ a ∈ N.outEdges u ∩ posArcs, 0 = arcNodeVal tStart tEnd a u - tNode u) ∧
    (∀ a ∈ N.inEdges u \ (posArcs ∪ negArcs),
      0 = negFlow a * (arcNodeVal tStart tEnd a u - tNode u)) ∧
    (∀ a ∈ N.inEdges u ∩ negArcs, 0 = arcNodeVal tStart tEnd a u - tNode u)

/-- Equivalence characterization of `Network.HasPresolvedMPCCMixingAt`. -/
theorem Network.hasPresolvedMPCCMixingAt_iff [inst : DecidableEq V] {N : Network V}
    {posArcs negArcs : Finset (V × V)} {posFlow negFlow : (V × V) → ℝ}
    {tNode : V → ℝ} {tStart tEnd : (V × V) → ℝ} {u : V} :
    N.HasPresolvedMPCCMixingAt posArcs negArcs posFlow negFlow tNode tStart tEnd u ↔
      0 < (∑ a ∈ N.inEdges u \ negArcs, posFlow a) + ∑ a ∈ N.outEdges u \ posArcs, negFlow a ∧
      tNode u = ((∑ a ∈ N.inEdges u \ negArcs, posFlow a * arcNodeVal tStart tEnd a u) +
          ∑ a ∈ N.outEdges u \ posArcs, negFlow a * arcNodeVal tStart tEnd a u) /
        ((∑ a ∈ N.inEdges u \ negArcs, posFlow a) + ∑ a ∈ N.outEdges u \ posArcs, negFlow a) ∧
      (∀ a ∈ N.outEdges u \ (posArcs ∪ negArcs),
        0 = posFlow a * (arcNodeVal tStart tEnd a u - tNode u)) ∧
      (∀ a ∈ N.outEdges u ∩ posArcs, 0 = arcNodeVal tStart tEnd a u - tNode u) ∧
      (∀ a ∈ N.inEdges u \ (posArcs ∪ negArcs),
        0 = negFlow a * (arcNodeVal tStart tEnd a u - tNode u)) ∧
      (∀ a ∈ N.inEdges u ∩ negArcs, 0 = arcNodeVal tStart tEnd a u - tNode u) := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _; rfl

/-- Network-wide presolved MPCC nodal temperature mixing across `N.nodes`. -/
def Network.HasPresolvedMPCCMixing (N : Network V) (posArcs negArcs : Finset (V × V))
    (posFlow negFlow : (V × V) → ℝ) (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ) : Prop :=
  ∀ u ∈ N.nodes, N.HasPresolvedMPCCMixingAt posArcs negArcs posFlow negFlow tNode tStart tEnd u

/-- Equivalence characterization of `Network.HasPresolvedMPCCMixing`. -/
@[simp, grind =] theorem Network.hasPresolvedMPCCMixing_iff {N : Network V}
    {posArcs negArcs : Finset (V × V)} {posFlow negFlow : (V × V) → ℝ}
    {tNode : V → ℝ} {tStart tEnd : (V × V) → ℝ} :
    N.HasPresolvedMPCCMixing posArcs negArcs posFlow negFlow tNode tStart tEnd ↔
      ∀ u ∈ N.nodes,
        N.HasPresolvedMPCCMixingAt posArcs negArcs posFlow negFlow tNode tStart tEnd u := by rfl

private lemma sum_sdiff_eq_sum_of_zero [DecidableEq V] (A B : Finset (V × V))
    (f w : (V × V) → ℝ) (hz : ∀ a ∈ B, f a = 0) :
    ∑ a ∈ A \ B, f a * w a = ∑ a ∈ A, f a * w a := by
  have h0 : ∑ a ∈ A ∩ B, f a * w a = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by rw [hz a (Finset.mem_inter.mp ha).2, zero_mul]
  conv_rhs => rw [← Finset.sdiff_union_inter A B,
    Finset.sum_union (Finset.disjoint_sdiff_inter A B), h0, add_zero]

/-- **Soundness of presolved MPCC mixing**: whenever `negFlow` vanishes on `posArcs` and `posFlow`
vanishes on `negArcs`, `HasPresolvedMPCCMixing` implies `HasMPCCMixing`. -/
theorem Network.HasPresolvedMPCCMixing.hasMPCCMixing {N : Network V}
    {posArcs negArcs : Finset (V × V)} {posFlow negFlow : (V × V) → ℝ}
    {tNode : V → ℝ} {tStart tEnd : (V × V) → ℝ}
    (hneg0 : ∀ a ∈ posArcs, negFlow a = 0) (hpos0 : ∀ a ∈ negArcs, posFlow a = 0)
    (hpre : N.HasPresolvedMPCCMixing posArcs negArcs posFlow negFlow tNode tStart tEnd) :
    N.HasMPCCMixing posFlow negFlow tNode tStart tEnd := by
  classical
  refine N.hasMPCCMixing_iff.mpr fun u hu ↦ ?_
  obtain ⟨hpos, ht, hout_rem, hout_pos, hin_rem, hin_neg⟩ :=
    N.hasPresolvedMPCCMixingAt_iff.mp (N.hasPresolvedMPCCMixing_iff.mp hpre u hu)
  have hin_1 : ∑ a ∈ N.inEdges u \ negArcs, posFlow a = ∑ a ∈ N.inEdges u, posFlow a := by
    simpa only [mul_one] using
      sum_sdiff_eq_sum_of_zero (N.inEdges u) negArcs posFlow (fun _ ↦ 1) hpos0
  have hout_1 : ∑ a ∈ N.outEdges u \ posArcs, negFlow a = ∑ a ∈ N.outEdges u, negFlow a := by
    simpa only [mul_one] using
      sum_sdiff_eq_sum_of_zero (N.outEdges u) posArcs negFlow (fun _ ↦ 1) hneg0
  rw [hin_1, hout_1] at hpos
  rw [sum_sdiff_eq_sum_of_zero (N.inEdges u) negArcs posFlow _ hpos0,
    sum_sdiff_eq_sum_of_zero (N.outEdges u) posArcs negFlow _ hneg0, hin_1, hout_1] at ht
  refine N.hasMPCCMixingAt_iff.mpr ⟨hpos, ht, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · by_cases hp : a ∈ posArcs
    · rw [← hout_pos a (Finset.mem_inter.mpr ⟨ha, hp⟩), mul_zero]
    · exact if hn : a ∈ negArcs then by rw [hpos0 a hn, zero_mul]
      else hout_rem a (Finset.mem_sdiff.mpr ⟨ha, fun h ↦ (Finset.mem_union.mp h).elim hp hn⟩)
  · by_cases hn : a ∈ negArcs
    · rw [← hin_neg a (Finset.mem_inter.mpr ⟨ha, hn⟩), mul_zero]
    · exact if hp : a ∈ posArcs then by rw [hneg0 a hp, zero_mul]
      else hin_rem a (Finset.mem_sdiff.mpr ⟨ha, fun h ↦ (Finset.mem_union.mp h).elim hp hn⟩)

/-- **Strict-flow equivalence for presolved MPCC mixing**: if `negFlow = 0` on `posArcs`,
`posFlow = 0` on `negArcs`, `0 < posFlow a` on outgoing `posArcs`, and `0 < negFlow a` on incoming
`negArcs`, then `HasPresolvedMPCCMixing` is equivalent to `HasMPCCMixing`. -/
theorem Network.hasPresolvedMPCCMixing_iff_hasMPCCMixing_of_strict (N : Network V)
    {posArcs negArcs : Finset (V × V)} {posFlow negFlow : (V × V) → ℝ}
    {tNode : V → ℝ} {tStart tEnd : (V × V) → ℝ}
    (hneg0 : ∀ a ∈ posArcs, negFlow a = 0) (hpos0 : ∀ a ∈ negArcs, posFlow a = 0)
    (hstrict_pos : ∀ u ∈ N.nodes, ∀ a ∈ N.outEdges u, a ∈ posArcs → 0 < posFlow a)
    (hstrict_neg : ∀ u ∈ N.nodes, ∀ a ∈ N.inEdges u, a ∈ negArcs → 0 < negFlow a) :
    N.HasPresolvedMPCCMixing posArcs negArcs posFlow negFlow tNode tStart tEnd ↔
      N.HasMPCCMixing posFlow negFlow tNode tStart tEnd := by
  refine ⟨fun h ↦ h.hasMPCCMixing hneg0 hpos0, fun hmix ↦ ?_⟩
  classical
  refine N.hasPresolvedMPCCMixing_iff.mpr fun u hu ↦ ?_
  obtain ⟨hpos, ht, hout, hin⟩ := N.hasMPCCMixingAt_iff.mp (N.hasMPCCMixing_iff.mp hmix u hu)
  have hin_1 : ∑ a ∈ N.inEdges u \ negArcs, posFlow a = ∑ a ∈ N.inEdges u, posFlow a := by
    simpa only [mul_one] using
      sum_sdiff_eq_sum_of_zero (N.inEdges u) negArcs posFlow (fun _ ↦ 1) hpos0
  have hout_1 : ∑ a ∈ N.outEdges u \ posArcs, negFlow a = ∑ a ∈ N.outEdges u, negFlow a := by
    simpa only [mul_one] using
      sum_sdiff_eq_sum_of_zero (N.outEdges u) posArcs negFlow (fun _ ↦ 1) hneg0
  refine N.hasPresolvedMPCCMixingAt_iff.mpr
    ⟨by rwa [hin_1, hout_1],
      by rwa [sum_sdiff_eq_sum_of_zero (N.inEdges u) negArcs posFlow _ hpos0,
        sum_sdiff_eq_sum_of_zero (N.outEdges u) posArcs negFlow _ hneg0, hin_1, hout_1],
      fun a ha ↦ hout a (Finset.mem_sdiff.mp ha).1,
      fun a ha ↦ ((mul_eq_zero.mp (hout a (Finset.mem_inter.mp ha).1).symm).resolve_left
        (hstrict_pos u hu a (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2).ne').symm,
      fun a ha ↦ hin a (Finset.mem_sdiff.mp ha).1,
      fun a ha ↦ ((mul_eq_zero.mp (hin a (Finset.mem_inter.mp ha).1).symm).resolve_left
        (hstrict_neg u hu a (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2).ne').symm⟩

/-- Presolved smooth slack-lifted temperature propagation at vertex `u` with fixed positive-flow
arc set `posArcs` and negative-flow arc set `negArcs`. -/
def Network.HasPresolvedNoAbsTempPropagationAt (N : Network V) (posArcs negArcs : Finset (V × V))
    (vel : (V × V) → ℝ) (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ)
    (tempDiff : (V × V) → V → ℝ) (u : V) : Prop := by
  classical
  exact (∀ a ∈ N.outEdges u \ (posArcs ∪ negArcs), vel a * tempDiff a u ≤ 0) ∧
    (∀ a ∈ N.outEdges u \ (posArcs ∪ negArcs),
      arcNodeVal tStart tEnd a u - tNode u ≤ tempDiff a u) ∧
    (∀ a ∈ N.outEdges u \ (posArcs ∪ negArcs),
      tNode u - arcNodeVal tStart tEnd a u ≤ tempDiff a u) ∧
    (∀ a ∈ N.outEdges u ∩ posArcs, arcNodeVal tStart tEnd a u - tNode u = 0) ∧
    (∀ a ∈ N.inEdges u \ (posArcs ∪ negArcs), 0 ≤ vel a * tempDiff a u) ∧
    (∀ a ∈ N.inEdges u \ (posArcs ∪ negArcs),
      arcNodeVal tStart tEnd a u - tNode u ≤ tempDiff a u) ∧
    (∀ a ∈ N.inEdges u \ (posArcs ∪ negArcs),
      tNode u - arcNodeVal tStart tEnd a u ≤ tempDiff a u) ∧
    (∀ a ∈ N.inEdges u ∩ negArcs, arcNodeVal tStart tEnd a u - tNode u = 0)

/-- Equivalence characterization of `Network.HasPresolvedNoAbsTempPropagationAt`. -/
theorem Network.hasPresolvedNoAbsTempPropagationAt_iff [inst : DecidableEq V] {N : Network V}
    {posArcs negArcs : Finset (V × V)} {vel : (V × V) → ℝ} {tNode : V → ℝ}
    {tStart tEnd : (V × V) → ℝ} {tempDiff : (V × V) → V → ℝ} {u : V} :
    N.HasPresolvedNoAbsTempPropagationAt posArcs negArcs vel tNode tStart tEnd tempDiff u ↔
      (∀ a ∈ N.outEdges u \ (posArcs ∪ negArcs), vel a * tempDiff a u ≤ 0) ∧
      (∀ a ∈ N.outEdges u \ (posArcs ∪ negArcs),
        arcNodeVal tStart tEnd a u - tNode u ≤ tempDiff a u) ∧
      (∀ a ∈ N.outEdges u \ (posArcs ∪ negArcs),
        tNode u - arcNodeVal tStart tEnd a u ≤ tempDiff a u) ∧
      (∀ a ∈ N.outEdges u ∩ posArcs, arcNodeVal tStart tEnd a u - tNode u = 0) ∧
      (∀ a ∈ N.inEdges u \ (posArcs ∪ negArcs), 0 ≤ vel a * tempDiff a u) ∧
      (∀ a ∈ N.inEdges u \ (posArcs ∪ negArcs),
        arcNodeVal tStart tEnd a u - tNode u ≤ tempDiff a u) ∧
      (∀ a ∈ N.inEdges u \ (posArcs ∪ negArcs),
        tNode u - arcNodeVal tStart tEnd a u ≤ tempDiff a u) ∧
      (∀ a ∈ N.inEdges u ∩ negArcs, arcNodeVal tStart tEnd a u - tNode u = 0) := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _; rfl

/-- Network-wide presolved smooth slack-lifted temperature propagation across `N.nodes`. -/
def Network.HasPresolvedNoAbsTempPropagation (N : Network V) (posArcs negArcs : Finset (V × V))
    (vel : (V × V) → ℝ) (tNode : V → ℝ) (tStart tEnd : (V × V) → ℝ)
    (tempDiff : (V × V) → V → ℝ) : Prop :=
  ∀ u ∈ N.nodes,
    N.HasPresolvedNoAbsTempPropagationAt posArcs negArcs vel tNode tStart tEnd tempDiff u

/-- Equivalence characterization of `Network.HasPresolvedNoAbsTempPropagation`. -/
@[simp, grind =] theorem Network.hasPresolvedNoAbsTempPropagation_iff {N : Network V}
    {posArcs negArcs : Finset (V × V)} {vel : (V × V) → ℝ} {tNode : V → ℝ}
    {tStart tEnd : (V × V) → ℝ} {tempDiff : (V × V) → V → ℝ} :
    N.HasPresolvedNoAbsTempPropagation posArcs negArcs vel tNode tStart tEnd tempDiff ↔
      ∀ u ∈ N.nodes,
        N.HasPresolvedNoAbsTempPropagationAt posArcs negArcs vel tNode tStart tEnd tempDiff u :=
  by rfl

private lemma slack_mul_abs_nonneg {v d x : ℝ} (hvd : 0 ≤ v * d) (h1 : x ≤ d) (h2 : -x ≤ d) :
    0 ≤ v * |x| := by
  have hx : |x| ≤ d := abs_le.mpr ⟨neg_le.mp h2, h1⟩
  rcases le_or_gt 0 v with hv | hv
  · exact mul_nonneg hv (abs_nonneg _)
  · have hd0 := le_antisymm (by nlinarith) ((abs_nonneg x).trans hx)
    rw [le_antisymm (hd0 ▸ hx) (abs_nonneg x), mul_zero]

/-- **Soundness of presolved NLP temperature propagation**: under `0 ≤ vel a` on `posArcs` and
`vel a ≤ 0` on `negArcs`, `HasPresolvedNoAbsTempPropagation` implies `HasTempPropagation`. -/
theorem Network.HasPresolvedNoAbsTempPropagation.hasTempPropagation {N : Network V}
    {posArcs negArcs : Finset (V × V)} {vel : (V × V) → ℝ} {tNode : V → ℝ}
    {tStart tEnd : (V × V) → ℝ} {tempDiff : (V × V) → V → ℝ}
    (hpos : ∀ a ∈ posArcs, 0 ≤ vel a) (hneg : ∀ a ∈ negArcs, vel a ≤ 0)
    (hpre : N.HasPresolvedNoAbsTempPropagation posArcs negArcs vel tNode tStart tEnd tempDiff) :
    N.HasTempPropagation vel tNode tStart tEnd := by
  classical
  refine N.hasTempPropagation_iff.mpr fun u hu ↦ ?_
  obtain ⟨ho, ho1, ho2, hopos, hi, hi1, hi2, hineg⟩ :=
    N.hasPresolvedNoAbsTempPropagationAt_iff.mp
      (N.hasPresolvedNoAbsTempPropagation_iff.mp hpre u hu)
  refine N.hasTempPropagationAt_iff.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · by_cases hp : a ∈ posArcs
    · rw [hopos a (Finset.mem_inter.mpr ⟨ha, hp⟩), abs_zero, mul_zero]
    · by_cases hn : a ∈ negArcs
      · exact mul_nonpos_of_nonpos_of_nonneg (hneg a hn) (abs_nonneg _)
      · have hrem : a ∈ N.outEdges u \ (posArcs ∪ negArcs) :=
          Finset.mem_sdiff.mpr ⟨ha, fun h ↦ (Finset.mem_union.mp h).elim hp hn⟩
        linarith [slack_mul_abs_nonneg (v := -vel a) (by linarith [ho a hrem])
          (ho1 a hrem) (by linarith [ho2 a hrem])]
  · by_cases hn : a ∈ negArcs
    · rw [hineg a (Finset.mem_inter.mpr ⟨ha, hn⟩), abs_zero, mul_zero]
    · by_cases hp : a ∈ posArcs
      · exact mul_nonneg (hpos a hp) (abs_nonneg _)
      · have hrem : a ∈ N.inEdges u \ (posArcs ∪ negArcs) :=
          Finset.mem_sdiff.mpr ⟨ha, fun h ↦ (Finset.mem_union.mp h).elim hp hn⟩
        exact slack_mul_abs_nonneg (hi a hrem) (hi1 a hrem) (by linarith [hi2 a hrem])

/-- **Strict-flow equivalence for presolved smooth NLP propagation**: under sign bounds on
`posArcs`/`negArcs` together with `0 < vel a` on outgoing `posArcs` and `vel a < 0` on incoming
`negArcs`, solvability of `HasPresolvedNoAbsTempPropagation` is equivalent to solvability of
`HasNoAbsTempPropagation`. -/
theorem Network.exists_hasPresolvedNoAbsTempPropagation_iff_of_strict (N : Network V)
    {posArcs negArcs : Finset (V × V)} {vel : (V × V) → ℝ} {tNode : V → ℝ}
    {tStart tEnd : (V × V) → ℝ}
    (hpos : ∀ a ∈ posArcs, 0 ≤ vel a) (hneg : ∀ a ∈ negArcs, vel a ≤ 0)
    (hstrict_pos : ∀ u ∈ N.nodes, ∀ a ∈ N.outEdges u, a ∈ posArcs → 0 < vel a)
    (hstrict_neg : ∀ u ∈ N.nodes, ∀ a ∈ N.inEdges u, a ∈ negArcs → vel a < 0) :
    (∃ tempDiff,
        N.HasPresolvedNoAbsTempPropagation posArcs negArcs vel tNode tStart tEnd tempDiff) ↔
      ∃ tempDiff, N.HasNoAbsTempPropagation vel tNode tStart tEnd tempDiff := by
  rw [N.exists_hasNoAbsTempPropagation_iff_hasTempPropagation]
  refine ⟨fun ⟨_, h⟩ ↦ h.hasTempPropagation hpos hneg, fun hprop ↦ ?_⟩
  classical
  refine ⟨fun a w ↦ |arcNodeVal tStart tEnd a w - tNode w|,
    N.hasPresolvedNoAbsTempPropagation_iff.mpr fun u hu ↦ ?_⟩
  have hpu := N.hasTempPropagation_iff.mp hprop u hu
  obtain ⟨hout, hin⟩ := N.hasTempPropagationAt_iff.mp hpu
  have houtf := (N.hasTempPropagationAt_iff_forall_outflowArcs vel tNode tStart tEnd u).mp hpu
  refine N.hasPresolvedNoAbsTempPropagationAt_iff.mpr
    ⟨fun a ha ↦ hout a (Finset.mem_sdiff.mp ha).1,
      fun _ _ ↦ (abs_sub_le_iff.mp le_rfl).1, fun _ _ ↦ (abs_sub_le_iff.mp le_rfl).2,
      fun a ha ↦ by linarith [houtf a ((N.mem_outflowArcs_iff_of_mem_outEdges vel
        (Finset.mem_inter.mp ha).1).mpr (hstrict_pos u hu a (Finset.mem_inter.mp ha).1
          (Finset.mem_inter.mp ha).2))],
      fun a ha ↦ hin a (Finset.mem_sdiff.mp ha).1,
      fun _ _ ↦ (abs_sub_le_iff.mp le_rfl).1, fun _ _ ↦ (abs_sub_le_iff.mp le_rfl).2,
      fun a ha ↦ by linarith [houtf a ((N.mem_outflowArcs_iff_of_mem_inEdges vel
        (Finset.mem_inter.mp ha).1).mpr (hstrict_neg u hu a (Finset.mem_inter.mp ha).1
          (Finset.mem_inter.mp ha).2))]⟩

/-- 4-node closed-loop network on `Fin 4` extending `simpleLoopNetwork` with a second consumer arc
`(1, 2)` from forward node `1` to backward node `2`. -/
def twoConsumerLoopNetwork : Network (Fin 4) where
  forwardNodes := {0, 1}
  backwardNodes := {2, 3}
  disjoint_nodes := by decide
  forwardArcs := {(0, 1)}
  backwardArcs := {(3, 2)}
  consumerArcs := {(1, 3), (1, 2)}
  depotArc := (2, 0)
  mem_forwardArcs := by intro a ha; rw [Finset.mem_singleton] at ha; subst ha; decide
  mem_backwardArcs := by intro a ha; rw [Finset.mem_singleton] at ha; subst ha; decide
  mem_consumerArcs := by
    intro a ha; rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> decide
  depotArc_endpoints := by decide
  connected := by
    let Dg : Digraph (Fin 4) := Digraph.mk fun x y ↦
      (x, y) ∈ ({(0, 1)} : Finset (Fin 4 × Fin 4)) ∨
        (x, y) ∈ ({(3, 2)} : Finset (Fin 4 × Fin 4)) ∨
          (x, y) ∈ ({(1, 3), (1, 2)} : Finset (Fin 4 × Fin 4)) ∨ (x, y) = (2, 0)
    have h01 : Dg.toSimpleGraphInclusive.Adj 0 1 := ⟨by decide, .inl (.inl (by decide))⟩
    have h13 : Dg.toSimpleGraphInclusive.Adj 1 3 :=
      ⟨by decide, .inl (.inr (.inr (.inl (by decide))))⟩
    have h20 : Dg.toSimpleGraphInclusive.Adj 2 0 := ⟨by decide, .inl (.inr (.inr (.inr rfl)))⟩
    have hr : ∀ w : Fin 4, Dg.toSimpleGraphInclusive.Reachable 0 w := fun w ↦ by
      fin_cases w
      exacts [.refl 0, h01.reachable, h20.symm.reachable, h01.reachable.trans h13.reachable]
    exact fun u _ v _ ↦ (hr u).symm.trans (hr v)

/-- Arc set of `twoConsumerLoopNetwork`. -/
theorem twoConsumerLoopNetwork_arcs :
    twoConsumerLoopNetwork.arcs = {(0, 1), (3, 2), (1, 3), (1, 2), (2, 0)} := by
  ext ⟨i, j⟩; simp only [Network.mem_arcs_iff, twoConsumerLoopNetwork, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]; fin_cases i <;> fin_cases j <;> decide

/-- Pipe arc set of `twoConsumerLoopNetwork`. -/
theorem twoConsumerLoopNetwork_pipeArcs :
    twoConsumerLoopNetwork.pipeArcs = {(0, 1), (3, 2)} := by
  ext ⟨i, j⟩; simp only [Network.mem_pipeArcs_iff, twoConsumerLoopNetwork, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]

/-- **Genuine-carrier counterexample to unconditional zero-flow presolved mixing**: on
`twoConsumerLoopNetwork`, there exist `D`, `powerDemand0`, and a stationary-feasible snapshot `S`
with strictly positive nodal inflows at all four nodes satisfying both `HasMPCCMixing` and
`HasNoAbsTempPropagation`, while both `HasPresolvedMPCCMixing` and
`HasPresolvedNoAbsTempPropagation` fail because consumer `(1, 2) ∈ presolvePosArcs` has zero
demand and zero flow (`S.vel (1, 2) = 0`) with inlet temperature `375 > S.tNode 1`. -/
theorem exists_stationaryFeasible_not_presolvedMixing :
    ∃ (D : NetworkDesign (Fin 4)) (powerDemand0 : (Fin 4 × Fin 4) → ℝ)
      (S : StationarySnapshot (Fin 4)),
      D.net = twoConsumerLoopNetwork ∧
      (∀ u ∈ D.net.nodes, 0 < D.net.nodalInflow S.vel (D.massFlowAt S.vel) u) ∧
      D.IsStationaryFeasible powerDemand0 S ∧
      D.net.HasMPCCMixing (fun a ↦ posMassFlow (D.massFlowAt S.vel a))
        (fun a ↦ negMassFlow (D.massFlowAt S.vel a)) S.tNode S.tStart S.tEnd ∧
      (∃ tempDiff, D.net.HasNoAbsTempPropagation S.vel S.tNode S.tStart S.tEnd tempDiff) ∧
      ¬ D.net.HasPresolvedMPCCMixing D.net.presolvePosArcs D.net.presolveNegArcs
        (fun a ↦ posMassFlow (D.massFlowAt S.vel a))
        (fun a ↦ negMassFlow (D.massFlowAt S.vel a)) S.tNode S.tStart S.tEnd ∧
      ¬ ∃ tempDiff, D.net.HasPresolvedNoAbsTempPropagation D.net.presolvePosArcs
        D.net.presolveNegArcs S.vel S.tNode S.tStart S.tEnd tempDiff := by
  obtain ⟨hq0, _, _, hT1_lt, _, _⟩ := loop_param_bounds
  obtain ⟨hS, hnodal, hbal, hmix⟩ := loop_stationaryFeasible (.inr twoConsumerLoopNetwork_arcs)
    twoConsumerLoopNetwork_pipeArcs rfl fun a ha ↦ by simpa [twoConsumerLoopNetwork] using ha
  let D := loopDesign twoConsumerLoopNetwork; let S := loopSnapshot
  have hmix' : D.net.HasTemperatureMixing S.vel
      (arcMassFlow D.diam D.fluid.density S.vel) S.tNode S.tStart S.tEnd := by
    rwa [← D.massFlowAt_def]
  have hmpcc : D.net.HasMPCCMixing (fun a ↦ posMassFlow (D.massFlowAt S.vel a))
      (fun a ↦ negMassFlow (D.massFlowAt S.vel a)) S.tNode S.tStart S.tEnd := by
    simp only [D.massFlowAt_def]
    exact (D.net.hasMPCCMixing_iff_hasTemperatureMixing S.tNode S.tStart S.tEnd
      standardWaterFluid.density_pos D.diam_pos
      (fun _ _ ↦ isMPCCFlowSplit_posMassFlow_negMassFlow _)).mpr hmix'
  have hnoabs :
      ∃ tempDiff, D.net.HasNoAbsTempPropagation S.vel S.tNode S.tStart S.tEnd tempDiff :=
    ((D.net.nlp_noAbs_mixing_iff_hasTemperatureMixing D.diam S.vel S.tNode S.tStart S.tEnd
      standardWaterFluid.density_pos D.diam_pos (D.massFlowAt_def S.vel ▸ hbal)
      (fun u _ ↦ by
        change 0 < twoConsumerLoopNetwork.nodalInflow S.vel
          (arcMassFlow D.diam D.fluid.density S.vel) u
        rw [← D.massFlowAt_def, hnodal u]; exact hq0)).mpr hmix').2
  have hmem : ((1 : Fin 4), (2 : Fin 4)) ∈ D.net.outEdges 1 ∩ D.net.presolvePosArcs :=
    Finset.mem_inter.mpr ⟨D.net.mem_outEdges_iff.mpr
      ⟨by change (1, 2) ∈ twoConsumerLoopNetwork.arcs; rw [twoConsumerLoopNetwork_arcs]; decide,
        rfl⟩, D.net.consumerArcs_subset_presolvePosArcs (by simp [D, loopDesign,
          twoConsumerLoopNetwork])⟩
  have h1 : (1 : Fin 4) ∈ D.net.nodes :=
    D.net.forwardNodes_subset_nodes (by simp [D, loopDesign, twoConsumerLoopNetwork])
  have hne : arcNodeVal S.tStart S.tEnd (1, 2) 1 - S.tNode 1 ≠ 0 := by
    rw [arcNodeVal_of_fst_eq _ _ rfl]; change 375 - loopC01 samplePipe.length ≠ 0; linarith
  refine ⟨D, loopDemand, S, rfl, fun u _ ↦ (hnodal u).symm ▸ hq0, hS, hmpcc, hnoabs,
    fun hpre ↦ hne ((D.net.hasPresolvedMPCCMixingAt_iff.mp
      (D.net.hasPresolvedMPCCMixing_iff.mp hpre 1 h1)).2.2.2.1 (1, 2) hmem).symm,
    fun ⟨_, hpre⟩ ↦ hne ((D.net.hasPresolvedNoAbsTempPropagationAt_iff.mp
      (D.net.hasPresolvedNoAbsTempPropagation_iff.mp hpre 1 h1)).2.2.2.1 (1, 2) hmem)⟩

end PresolvedMixing

/-! ### 5. Cyclic-Plus-Bridge Network Benchmark (`Fin 6`) -/

section CycleBridgeBenchmark

/-- 6-node district heating network on `Fin 6` combining tree-bridge pipes with 2-cycles:
forward bridge `(0, 1)` feeding forward cycle `{(1, 2), (2, 1)}`, consumer `(2, 5)`, backward
cycle `{(5, 4), (4, 5)}`, backward bridge `(4, 3)`, and depot `(3, 0)`. -/
def cycleBridgeNetwork : Network (Fin 6) where
  forwardNodes := {0, 1, 2}
  backwardNodes := {3, 4, 5}
  disjoint_nodes := by decide
  forwardArcs := {(0, 1), (1, 2), (2, 1)}
  backwardArcs := {(5, 4), (4, 5), (4, 3)}
  consumerArcs := {(2, 5)}
  depotArc := (3, 0)
  mem_forwardArcs := by
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> decide
  mem_backwardArcs := by
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> decide
  mem_consumerArcs := by intro a ha; rw [Finset.mem_singleton] at ha; subst ha; decide
  depotArc_endpoints := by decide
  connected := by
    let Dg : Digraph (Fin 6) := Digraph.mk fun x y ↦
      (x, y) ∈ ({(0, 1), (1, 2), (2, 1)} : Finset (Fin 6 × Fin 6)) ∨
        (x, y) ∈ ({(5, 4), (4, 5), (4, 3)} : Finset (Fin 6 × Fin 6)) ∨
          (x, y) ∈ ({(2, 5)} : Finset (Fin 6 × Fin 6)) ∨ (x, y) = (3, 0)
    have h01 : Dg.toSimpleGraphInclusive.Adj 0 1 := ⟨by decide, .inl (.inl (by decide))⟩
    have h12 : Dg.toSimpleGraphInclusive.Adj 1 2 := ⟨by decide, .inl (.inl (by decide))⟩
    have h25 : Dg.toSimpleGraphInclusive.Adj 2 5 :=
      ⟨by decide, .inl (.inr (.inr (.inl (by decide))))⟩
    have h54 : Dg.toSimpleGraphInclusive.Adj 5 4 := ⟨by decide, .inl (.inr (.inl (by decide)))⟩
    have h30 : Dg.toSimpleGraphInclusive.Adj 3 0 := ⟨by decide, .inl (.inr (.inr (.inr rfl)))⟩
    have hr : ∀ w : Fin 6, Dg.toSimpleGraphInclusive.Reachable 0 w := fun w ↦ by
      fin_cases w; exacts [.refl 0, h01.reachable, h01.reachable.trans h12.reachable,
        h30.symm.reachable, (h01.reachable.trans (h12.reachable.trans h25.reachable)).trans
          h54.reachable, h01.reachable.trans (h12.reachable.trans h25.reachable)]
    exact fun u _ v _ ↦ (hr u).symm.trans (hr v)

/-- Pipe arc set of `cycleBridgeNetwork`. -/
theorem cycleBridgeNetwork_pipeArcs :
    cycleBridgeNetwork.pipeArcs = {(0, 1), (1, 2), (2, 1), (5, 4), (4, 5), (4, 3)} := by
  ext ⟨i, j⟩; simp only [Network.mem_pipeArcs_iff, cycleBridgeNetwork, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]; fin_cases i <;> fin_cases j <;> decide

/-- Vertex set of `cycleBridgeNetwork`. -/
theorem cycleBridgeNetwork_nodes : cycleBridgeNetwork.nodes = {0, 1, 2, 3, 4, 5} := by
  ext u; simp only [Network.mem_nodes_iff, cycleBridgeNetwork, Finset.mem_insert,
    Finset.mem_singleton]; fin_cases u <;> decide

private lemma cycleBridge_isBridge_leaf {a : Fin 6 × Fin 6} {x y : Fin 6}
    (hlink : cycleBridgeNetwork.pipeGraph.IsLink a x y) (hxy : x ≠ y)
    (hiso : ∀ b ∈ cycleBridgeNetwork.pipeArcs, b ≠ a → b.1 ≠ x ∧ b.2 ≠ x) :
    cycleBridgeNetwork.pipeGraph.IsBridge a := by
  rw [hlink.isBridge_iff_not_reachable_deleteEdges]
  refine not_reachable_of_forall_not_isLink (fun e z h ↦ ?_) hxy
  obtain ⟨hpl, hne⟩ := (Graph.deleteEdges_isLink ..).mp h
  obtain ⟨he, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := cycleBridgeNetwork.pipeGraph_isLink_iff.mp hpl
  exacts [(hiso e he (Set.notMem_singleton_iff.mp hne)).1 h1,
    (hiso e he (Set.notMem_singleton_iff.mp hne)).2 h2]

private lemma cycleBridge_isBridge_01 : cycleBridgeNetwork.pipeGraph.IsBridge (0, 1) :=
  cycleBridge_isBridge_leaf
    (cycleBridgeNetwork.pipeGraph_isLink_self (by rw [cycleBridgeNetwork_pipeArcs]; decide))
    (by decide) (by rw [cycleBridgeNetwork_pipeArcs]; decide)

private lemma cycleBridge_isBridge_43 : cycleBridgeNetwork.pipeGraph.IsBridge (4, 3) :=
  cycleBridge_isBridge_leaf
    (cycleBridgeNetwork.pipeGraph_isLink_self (by rw [cycleBridgeNetwork_pipeArcs]; decide)).symm
    (by decide) (by rw [cycleBridgeNetwork_pipeArcs]; decide)

/-- None of the 2-cycle pipes `(1, 2), (2, 1), (5, 4), (4, 5)` is a bridge of
`cycleBridgeNetwork.pipeGraph`. -/
theorem cycleBridgeNetwork_cycle_pipes_not_isBridge :
    ¬ cycleBridgeNetwork.pipeGraph.IsBridge (1, 2) ∧
      ¬ cycleBridgeNetwork.pipeGraph.IsBridge (2, 1) ∧
      ¬ cycleBridgeNetwork.pipeGraph.IsBridge (5, 4) ∧
      ¬ cycleBridgeNetwork.pipeGraph.IsBridge (4, 5) := by
  have hp : ∀ a ∈ ({(1, 2), (2, 1), (5, 4), (4, 5)} : Finset (Fin 6 × Fin 6)),
      a ∈ cycleBridgeNetwork.pipeArcs := by rw [cycleBridgeNetwork_pipeArcs]; decide
  exact ⟨cycleBridgeNetwork.not_isBridge_pipeGraph_of_symm (hp _ (by decide)) (hp _ (by decide)),
    cycleBridgeNetwork.not_isBridge_pipeGraph_of_symm (hp _ (by decide)) (hp _ (by decide)),
    cycleBridgeNetwork.not_isBridge_pipeGraph_of_symm (hp _ (by decide)) (hp _ (by decide)),
    cycleBridgeNetwork.not_isBridge_pipeGraph_of_symm (hp _ (by decide)) (hp _ (by decide))⟩

/-- Exact positive presolved arc set of `cycleBridgeNetwork`: consumer `(2, 5)`, depot `(3, 0)`,
forward bridge `(0, 1)`, and backward bridge `(4, 3)`. -/
theorem cycleBridgeNetwork_presolvePosArcs_eq :
    cycleBridgeNetwork.presolvePosArcs = {(2, 5), (3, 0), (0, 1), (4, 3)} := by
  obtain ⟨hn12, hn21, hn54, hn45⟩ := cycleBridgeNetwork_cycle_pipes_not_isBridge
  ext a; simp only [cycleBridgeNetwork.mem_presolvePosArcs_iff, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro (hc | hd | ⟨hf, hbr, _⟩ | ⟨hb, hbr, _⟩)
    · exact .inl (Finset.mem_singleton.mp hc)
    · exact .inr (.inl hd)
    · change a ∈ ({(0, 1), (1, 2), (2, 1)} : Finset _) at hf
      rcases (by simpa using hf : a = (0, 1) ∨ a = (1, 2) ∨ a = (2, 1)) with rfl | rfl | rfl
      exacts [.inr (.inr (.inl rfl)), (hn12 hbr).elim, (hn21 hbr).elim]
    · change a ∈ ({(5, 4), (4, 5), (4, 3)} : Finset _) at hb
      rcases (by simpa using hb : a = (5, 4) ∨ a = (4, 5) ∨ a = (4, 3)) with rfl | rfl | rfl
      exacts [(hn54 hbr).elim, (hn45 hbr).elim, .inr (.inr (.inr rfl))]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [.inl (by decide), .inr (.inl rfl),
      .inr (.inr (.inl ⟨by decide, cycleBridge_isBridge_01, .refl (by
        rw [Graph.vertexSet_deleteEdges, cycleBridgeNetwork.vertexSet_pipeGraph,
          cycleBridgeNetwork_nodes]; decide)⟩)),
      .inr (.inr (.inr ⟨by decide, cycleBridge_isBridge_43, .refl (by
        rw [Graph.vertexSet_deleteEdges, cycleBridgeNetwork.vertexSet_pipeGraph,
          cycleBridgeNetwork_nodes]; decide)⟩))]

/-- `cycleBridgeNetwork.presolveNegArcs` is empty. -/
theorem cycleBridgeNetwork_presolveNegArcs_eq : cycleBridgeNetwork.presolveNegArcs = ∅ := by
  obtain ⟨hn12, hn21, hn54, hn45⟩ := cycleBridgeNetwork_cycle_pipes_not_isBridge
  ext a; simp only [cycleBridgeNetwork.mem_presolveNegArcs_iff, Finset.notMem_empty, iff_false]
  rintro (⟨hf, hbr, hr⟩ | ⟨hb, hbr, hr⟩)
  · change a ∈ ({(0, 1), (1, 2), (2, 1)} : Finset _) at hf
    rcases (by simpa using hf : a = (0, 1) ∨ a = (1, 2) ∨ a = (2, 1)) with rfl | rfl | rfl
    exacts [cycleBridge_isBridge_01.not_reachable_deleteEdges
      (cycleBridgeNetwork.pipeGraph_isLink_self
        (by rw [cycleBridgeNetwork_pipeArcs]; decide)) hr, hn12 hbr, hn21 hbr]
  · change a ∈ ({(5, 4), (4, 5), (4, 3)} : Finset _) at hb
    rcases (by simpa using hb : a = (5, 4) ∨ a = (4, 5) ∨ a = (4, 3)) with rfl | rfl | rfl
    exacts [hn54 hbr, hn45 hbr, cycleBridge_isBridge_43.not_reachable_deleteEdges
      (cycleBridgeNetwork.pipeGraph_isLink_self
        (by rw [cycleBridgeNetwork_pipeArcs]; decide)).symm hr]

/-- Summary of partial presolve fixation on `cycleBridgeNetwork`: bridge pipes `(0, 1)` and
`(4, 3)` have their flow directions fixed in `presolvePosArcs`, whereas all four cycle pipes
`(1, 2), (2, 1), (5, 4), (4, 5)` lie outside `presolvePosArcs ∪ presolveNegArcs`. -/
theorem cycleBridgeNetwork_presolve_summary :
    ((0 : Fin 6), (1 : Fin 6)) ∈ cycleBridgeNetwork.presolvePosArcs ∧
      ((4 : Fin 6), (3 : Fin 6)) ∈ cycleBridgeNetwork.presolvePosArcs ∧
      ∀ a ∈ ({(1, 2), (2, 1), (5, 4), (4, 5)} : Finset (Fin 6 × Fin 6)),
        ¬ cycleBridgeNetwork.pipeGraph.IsBridge a ∧
          a ∉ cycleBridgeNetwork.presolvePosArcs ∪ cycleBridgeNetwork.presolveNegArcs := by
  obtain ⟨hn12, hn21, hn54, hn45⟩ := cycleBridgeNetwork_cycle_pipes_not_isBridge
  rw [cycleBridgeNetwork_presolvePosArcs_eq, cycleBridgeNetwork_presolveNegArcs_eq]
  refine ⟨by decide, by decide, fun a ha ↦ ?_⟩
  rcases (by simpa using ha : a = (1, 2) ∨ a = (2, 1) ∨ a = (5, 4) ∨ a = (4, 5)) with
    rfl | rfl | rfl | rfl
  exacts [⟨hn12, by decide⟩, ⟨hn21, by decide⟩, ⟨hn54, by decide⟩, ⟨hn45, by decide⟩]

end CycleBridgeBenchmark

end Papers.arxiv_1910_06453

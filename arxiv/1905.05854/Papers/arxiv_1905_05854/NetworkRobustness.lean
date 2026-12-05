module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Jokić, Ivica Nakić, "On Structured
   Lyapunov Functions and Dissipativity in Interconnected LTI Systems", arXiv:1905.05854 (v1),
   https://arxiv.org/abs/1905.05854v1, DOI: https://doi.org/10.1109/TAC.2019.2915751. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_05854.Defs
public import Papers.arxiv_1905_05854.NetworkDefs
public import Papers.arxiv_1905_05854.NetworkPartitions
import Papers.arxiv_1905_05854.RobustnessTwoSys

/-!
# Network-Level Robustness to Edge and Node Disconnection

This module establishes network-level stability robustness for algebraic-loop-free dynamical
networks admitting additive quadratic Lyapunov functions from Andrej Jokić and Ivica Nakić,
*On Structured Lyapunov Functions and Dissipativity in Interconnected LTI Systems*
(`arXiv:1905.05854v1`), under standard Lean axioms:

1. **Unified cut-scaling robustness** (`network_cut_scaling_robustness`): for any dynamical
   network with zero direct feed-through (`HasZeroFeedthrough`) admitting an additive quadratic
   Lyapunov function `P`, and any vertex subset `S`, scaling all cut edges between `S` and `Sᶜ`
   by any `α ∈ [0, 1]` preserves the additive Lyapunov function `P` and Hurwitz stability, and
   both induced subnetworks `net.induce S` and `net.induce Sᶜ` admit the restricted additive
   Lyapunov functions and are Hurwitz stable.
2. **Acyclic edge-removal robustness**: literal removal (`DynamicalNetwork.removeEdge`) and
   gain scaling (`DynamicalNetwork.scaleEdge`) of an arbitrary undirected edge `{u, v}` in an
   acyclic zero-feed-through network preserve the additive quadratic Lyapunov function `P` and
   Hurwitz stability (`acyclic_network_robust_edge_removal`,
   `acyclic_network_robust_edge_removal_of_admits`), with exact identification between single-edge
   scaling and bridge-cut scaling (`DynamicalNetwork.scaleEdge_eq_scaleCut_bridge`,
   `acyclic_network_robust_bridge_components`).
3. **Arbitrary-topology (cyclic) node-removal robustness**: removing an arbitrary node `i` and
   all incident edges (`net.removeNode i`) from a possibly cyclic zero-feed-through network
   preserves the additive quadratic Lyapunov function and Hurwitz stability of the remaining
   network, certifies Hurwitz stability of the isolated node `net.A i`, and preserves stability
   under uniform scaling of all links incident to `i` by any `α ∈ [0, 1]`
   (`cyclic_network_robust_node_removal`, `cyclic_network_robust_node_removal_of_admits`).

## Main declarations

* `network_cut_scaling_robustness`
* `RemoveEdgeSignal`, `DynamicalNetwork.removeEdge`,
  `DynamicalNetwork.removeEdge_undirectedGraph`, `DynamicalNetwork.removeEdge_isAcyclic`,
  `DynamicalNetwork.removeEdge_hasZeroFeedthrough`
* `DynamicalNetwork.scaleEdge`, `DynamicalNetwork.scaleEdge_one`,
  `DynamicalNetwork.removeEdge_closedLoopMatrix_eq_scaleEdge_zero`,
  `DynamicalNetwork.scaleEdge_eq_scaleCut_bridge`,
  `DynamicalNetwork.removeEdge_closedLoopMatrix_eq_scaleCut_bridge_zero`
* `acyclic_network_robust_edge_removal`, `acyclic_network_robust_edge_removal_of_admits`,
  `acyclic_network_robust_bridge_components`
* `DynamicalNetwork.removeNode_hasZeroFeedthrough`, `cyclic_network_robust_node_removal`,
  `cyclic_network_robust_node_removal_of_admits`

## Source correspondence

- `arxiv.tex` (`arXiv:1905.05854v1`):
  - : `acyclic_network_robust_edge_removal`,
    `acyclic_network_robust_edge_removal_of_admits`,
    `acyclic_network_robust_bridge_components`.
  - : `cyclic_network_robust_node_removal`,
    `cyclic_network_robust_node_removal_of_admits`.

## Formalization Notes

None.
-/

public section

open Matrix SimpleGraph

namespace Papers.arxiv_1905_05854

/-! ### Private Helpers -/

private lemma dynamicalNetwork_ext {Ω : Type*} {X : Ω → Type*} {W : Ω → Ω → Type*}
    {n₁ n₂ : DynamicalNetwork Ω X W}
    (hE : ∀ i j, n₁.E i j ↔ n₂.E i j)
    (hA : ∀ i, n₁.A i = n₂.A i)
    (hB : ∀ i j, n₁.B i j = n₂.B i j)
    (hC : ∀ i j, n₁.C i j = n₂.C i j)
    (hD : ∀ i j, n₁.D i j = n₂.D i j) : n₁ = n₂ := by
  cases n₁; cases n₂
  have hE' : _ = _ := funext fun i ↦ funext fun j ↦ propext (hE i j)
  have hA' : _ = _ := funext hA
  have hB' : _ = _ := funext fun i ↦ funext fun j ↦ hB i j
  have hC' : _ = _ := funext fun i ↦ funext fun j ↦ hC i j
  have hD' : _ = _ := funext fun i ↦ funext fun j ↦ hD i j
  subst hE' hA' hB' hC' hD'
  rfl

private lemma not_edge_pair_symm {Ω : Type*} {u v a b : Ω}
    (h : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    ¬ ((b = u ∧ a = v) ∨ (b = v ∧ a = u)) := by
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact h (Or.inr ⟨rfl, rfl⟩)
  · exact h (Or.inl ⟨rfl, rfl⟩)

/-! ### 1. Unified Cut-Scaling Robustness Engine -/

section CutScalingRobustness

/-- Unified cut-scaling robustness for algebraic-loop-free dynamical networks: if `net` has zero
direct feed-through and admits an additive quadratic Lyapunov function `P`, then for every vertex
subset `S` and every cut-scaling factor `α ∈ [0, 1]`, the cut-scaled network `net.scaleCut S α`
admits the same additive Lyapunov function `P` and is Hurwitz stable, and both decoupled induced
subnetworks `net.induce S` and `net.induce Sᶜ` admit the restricted additive Lyapunov functions
and are Hurwitz stable. -/
theorem network_cut_scaling_robustness
    {Ω : Type*} {X : Ω → Type*} {W : Ω → Ω → Type*}
    [Fintype Ω] [DecidableEq Ω] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (net : DynamicalNetwork Ω X W) (S : Set Ω) [DecidablePred (· ∈ S)]
    (hD : net.HasZeroFeedthrough) {P : ∀ i, Matrix (X i) (X i) ℝ}
    (hlyap : net.AdmitsAdditiveLyapunovWith P) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      (net.scaleCut S α).AdmitsAdditiveLyapunovWith P ∧
      (net.scaleCut S α).closedLoopMatrix.IsHurwitzStable) ∧
    ((net.induce S).AdmitsAdditiveLyapunovWith (fun k ↦ P k.1) ∧
      (net.induce S).closedLoopMatrix.IsHurwitzStable) ∧
    ((net.induce Sᶜ).AdmitsAdditiveLyapunovWith (fun k ↦ P k.1) ∧
      (net.induce Sᶜ).closedLoopMatrix.IsHurwitzStable) := by
  classical
  have hwp : net.IsWellPosed := DynamicalNetwork.IsWellPosed.of_hasZeroFeedthrough net hD
  let P₁ : Matrix (Σ k : {k // k ∈ S}, X k.1) (Σ k : {k // k ∈ S}, X k.1) ℝ :=
    Matrix.blockDiagonal' fun k : {k // k ∈ S} ↦ P k.1
  let P₂ : Matrix (Σ k : {k // k ∉ S}, X k.1) (Σ k : {k // k ∉ S}, X k.1) ℝ :=
    Matrix.blockDiagonal' fun k : {k // k ∉ S} ↦ P k.1
  have hlyap_auto :
      AdmitsQuadraticLyapunov
        (interconnectAutoMatrix (net.groupAutoSide₁ S) (net.groupAutoSide₂ S))
        (Matrix.fromBlocks P₁ 0 0 P₂) :=
    (admitsAdditiveLyapunovWith_iff_groupAutoSide net S hwp P).1 hlyap
  have hD₁ : (net.groupAutoSide₁ S).D = 0 := groupAutoSide₁_D_eq_zero net S hD
  have hD₂ : (net.groupAutoSide₂ S).D = 0 := groupAutoSide₂_D_eq_zero net S hD
  obtain ⟨s₁, s₂, hneut, hnp₁, hnp₂, hdiss₁, hdiss₂⟩ :=
    proposition_robust_auto (net.groupAutoSide₁ S) (net.groupAutoSide₂ S) hD₁ hD₂ P₁ P₂ hlyap_auto
  have hdiss_cut :
      (net.uncoupledCutLTI S).IsStrictlyDissipative (s₁.directSum s₂)
        (Matrix.fromBlocks P₁ 0 0 P₂) :=
    isStrictlyDissipative_uncoupledCutLTI net S hdiss₁ hdiss₂
  obtain ⟨_, hstab_link, _⟩ :=
    lemma_robust_link (net.uncoupledCutLTI S) s₁ s₂ (Matrix.fromBlocks P₁ 0 0 P₂)
      hdiss_cut hneut hnp₁ hnp₂ hlyap_auto.posDef
  have hscale_quad : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      AdmitsQuadraticLyapunov (net.scaleCutMatrix S α) (Matrix.blockDiagonal' P) := by
    intro α hα
    have hα_link := (hstab_link α hα).1
    rw [linkFeedback_def, feedbackMatrix_uncoupledCutLTI_of_zero_D net S hD α,
      ← reindex_blockDiagonal'_sigmaPartitionEquiv S P,
      admitsQuadraticLyapunov_reindex_iff] at hα_link
    exact hα_link
  have hscale : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (net.scaleCut S α).AdmitsAdditiveLyapunovWith P ∧
      (net.scaleCut S α).closedLoopMatrix.IsHurwitzStable := by
    intro α hα
    have hq : AdmitsQuadraticLyapunov (net.scaleCut S α).closedLoopMatrix
        (Matrix.blockDiagonal' P) := by
      simpa only [DynamicalNetwork.scaleCutMatrix_def] using hscale_quad α hα
    exact ⟨((net.scaleCut S α).admitsAdditiveLyapunovWith_iff_quadratic P).2 hq,
      hq.isHurwitzStable⟩
  have hwp0 : (net.scaleCut S 0).IsWellPosed := net.scaleCut_isWellPosed_of_zero_D S hD 0
  have hq0 : AdmitsQuadraticLyapunov (net.scaleCutMatrix S 0) (Matrix.blockDiagonal' P) :=
    hscale_quad 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨hS, hSc⟩ := admitsAdditiveLyapunovWith_of_scaleCut_zero net S hwp0 hq0
  exact ⟨hscale, ⟨hS, hS.admitsQuadraticLyapunov.isHurwitzStable⟩,
    ⟨hSc, hSc.admitsQuadraticLyapunov.isHurwitzStable⟩⟩

end CutScalingRobustness

/-! ### 2. Edge Removal and Single-Edge Scaling in Acyclic Networks -/

section EdgeRemoval

variable {Ω : Type*} {X : Ω → Type*} {W : Ω → Ω → Type*}

/-- Interconnection signal spaces after removing the undirected edge `{u, v}`: signals on `{u, v}`
are restricted to an empty subtype while all other edge signal spaces remain unchanged. -/
abbrev RemoveEdgeSignal (W : Ω → Ω → Type*) (u v a b : Ω) :=
  Subtype fun _ : W a b ↦ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))

/-- Dynamical network obtained by deleting the undirected edge `{u, v}` (in both orientations)
from the interconnection graph and emptying its signal spaces. -/
def DynamicalNetwork.removeEdge (net : DynamicalNetwork Ω X W) (u v : Ω) :
    DynamicalNetwork Ω X (RemoveEdgeSignal W u v) where
  E a b := net.E a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))
  loopless a h := net.loopless a h.1
  empty_of_not_adj a b h := ⟨fun ⟨w, hne⟩ ↦ by
    have hnot : ¬ (net.E a b ∨ net.E b a) := by
      rintro (hab | hba)
      · exact h (Or.inl ⟨hab, hne⟩)
      · exact h (Or.inr ⟨hba, not_edge_pair_symm hne⟩)
    exact (net.empty_of_not_adj a b hnot).false w⟩
  A := net.A
  B a b r c := net.B a b r c.1
  C a b r c := net.C a b r.1 c
  D a b r c := net.D a b r.1 c.1

@[simp] theorem DynamicalNetwork.removeEdge_E (net : DynamicalNetwork Ω X W) (u v a b : Ω) :
    (net.removeEdge u v).E a b ↔ net.E a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by rfl

@[simp] theorem DynamicalNetwork.removeEdge_A (net : DynamicalNetwork Ω X W) (u v a : Ω) :
    (net.removeEdge u v).A a = net.A a := by rfl

@[simp] theorem DynamicalNetwork.removeEdge_B_apply (net : DynamicalNetwork Ω X W) (u v a b : Ω)
    (r : X a) (c : RemoveEdgeSignal W u v b a) :
    (net.removeEdge u v).B a b r c = net.B a b r c.1 := by rfl

@[simp] theorem DynamicalNetwork.removeEdge_C_apply (net : DynamicalNetwork Ω X W) (u v a b : Ω)
    (r : RemoveEdgeSignal W u v a b) (c : X a) :
    (net.removeEdge u v).C a b r c = net.C a b r.1 c := by rfl

@[simp] theorem DynamicalNetwork.removeEdge_D_apply (net : DynamicalNetwork Ω X W) (u v a b : Ω)
    (r : RemoveEdgeSignal W u v a b) (c : RemoveEdgeSignal W u v b a) :
    (net.removeEdge u v).D a b r c = net.D a b r.1 c.1 := by rfl

/-- The undirected graph of `net.removeEdge u v` is literally
`net.undirectedGraph.deleteEdges {s(u, v)}`. -/
theorem DynamicalNetwork.removeEdge_undirectedGraph (net : DynamicalNetwork Ω X W) (u v : Ω) :
    (net.removeEdge u v).undirectedGraph = net.undirectedGraph.deleteEdges {s(u, v)} := by
  ext a b
  simp only [DynamicalNetwork.undirectedGraph_adj, DynamicalNetwork.removeEdge_E,
    SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (⟨hab, hne⟩ | ⟨hba, hne⟩)
    · exact ⟨Or.inl hab, hne⟩
    · exact ⟨Or.inr hba, not_edge_pair_symm hne⟩
  · rintro ⟨hab | hba, hne⟩
    · exact Or.inl ⟨hab, hne⟩
    · exact Or.inr ⟨hba, not_edge_pair_symm hne⟩

/-- Adjacency characterization for `net.removeEdge u v`. -/
theorem DynamicalNetwork.removeEdge_undirectedGraph_adj (net : DynamicalNetwork Ω X W)
    (u v a b : Ω) :
    (net.removeEdge u v).undirectedGraph.Adj a b ↔
      net.undirectedGraph.Adj a b ∧ s(a, b) ≠ s(u, v) := by
  rw [net.removeEdge_undirectedGraph u v, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]

/-- Deleting an edge from an acyclic dynamical network preserves acyclicity. -/
theorem DynamicalNetwork.removeEdge_isAcyclic (net : DynamicalNetwork Ω X W) (u v : Ω)
    (hacyc : net.undirectedGraph.IsAcyclic) :
    (net.removeEdge u v).undirectedGraph.IsAcyclic := by
  rw [net.removeEdge_undirectedGraph u v]
  exact hacyc.anti (SimpleGraph.deleteEdges_le _)

/-- Deleting an edge preserves zero direct feed-through. -/
theorem DynamicalNetwork.removeEdge_hasZeroFeedthrough (net : DynamicalNetwork Ω X W) (u v : Ω)
    (hD : net.HasZeroFeedthrough) : (net.removeEdge u v).HasZeroFeedthrough := by
  rw [DynamicalNetwork.hasZeroFeedthrough_iff_forall_eq_zero] at hD ⊢
  intro a b
  ext r c
  simp [hD a b]

/-- Dynamical network obtained by scaling the interconnection gain on the undirected edge `{u, v}`
by `α : ℝ` while leaving all other edges unchanged. -/
def DynamicalNetwork.scaleEdge (net : DynamicalNetwork Ω X W) [DecidableEq Ω]
    (u v : Ω) (α : ℝ) : DynamicalNetwork Ω X W where
  E := net.E
  loopless := net.loopless
  empty_of_not_adj := net.empty_of_not_adj
  A := net.A
  B a b := if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then α • net.B a b else net.B a b
  C := net.C
  D a b := if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then α • net.D a b else net.D a b

@[simp] theorem DynamicalNetwork.scaleEdge_E (net : DynamicalNetwork Ω X W) [DecidableEq Ω]
    (u v : Ω) (α : ℝ) (a b : Ω) : (net.scaleEdge u v α).E a b ↔ net.E a b := by rfl

@[simp] theorem DynamicalNetwork.scaleEdge_A (net : DynamicalNetwork Ω X W) [DecidableEq Ω]
    (u v : Ω) (α : ℝ) (a : Ω) : (net.scaleEdge u v α).A a = net.A a := by rfl

@[simp] theorem DynamicalNetwork.scaleEdge_B (net : DynamicalNetwork Ω X W) [DecidableEq Ω]
    (u v : Ω) (α : ℝ) (a b : Ω) :
    (net.scaleEdge u v α).B a b =
      if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then α • net.B a b else net.B a b := by rfl

@[simp] theorem DynamicalNetwork.scaleEdge_C (net : DynamicalNetwork Ω X W) [DecidableEq Ω]
    (u v : Ω) (α : ℝ) (a b : Ω) : (net.scaleEdge u v α).C a b = net.C a b := by rfl

@[simp] theorem DynamicalNetwork.scaleEdge_D (net : DynamicalNetwork Ω X W) [DecidableEq Ω]
    (u v : Ω) (α : ℝ) (a b : Ω) :
    (net.scaleEdge u v α).D a b =
      if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then α • net.D a b else net.D a b := by rfl

/-- Scaling a single edge preserves the undirected adjacency graph. -/
theorem DynamicalNetwork.scaleEdge_undirectedGraph_adj (net : DynamicalNetwork Ω X W)
    [DecidableEq Ω] (u v : Ω) (α : ℝ) (a b : Ω) :
    (net.scaleEdge u v α).undirectedGraph.Adj a b ↔ net.undirectedGraph.Adj a b := by
  simp

/-- Scaling a single edge preserves zero direct feed-through. -/
theorem DynamicalNetwork.scaleEdge_hasZeroFeedthrough (net : DynamicalNetwork Ω X W)
    [DecidableEq Ω] (u v : Ω) (α : ℝ) (hD : net.HasZeroFeedthrough) :
    (net.scaleEdge u v α).HasZeroFeedthrough := by
  rw [DynamicalNetwork.hasZeroFeedthrough_iff_forall_eq_zero] at hD ⊢
  intro a b
  simp [hD a b]

/-- Scaling an edge by `1` leaves the dynamical network unchanged. -/
@[simp] theorem DynamicalNetwork.scaleEdge_one (net : DynamicalNetwork Ω X W) [DecidableEq Ω]
    (u v : Ω) : net.scaleEdge u v 1 = net :=
  dynamicalNetwork_ext (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl)
    (fun a b ↦ by simp) (fun _ _ ↦ rfl) (fun a b ↦ by simp)

/-- Under zero direct feed-through, literally removing undirected edge `{u, v}` produces the exact
same closed-loop state matrix as scaling edge `{u, v}` by `0`. -/
theorem DynamicalNetwork.removeEdge_closedLoopMatrix_eq_scaleEdge_zero
    (net : DynamicalNetwork Ω X W) [Fintype Ω] [DecidableEq Ω]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (hD : net.HasZeroFeedthrough) (u v : Ω) :
    (net.removeEdge u v).closedLoopMatrix = (net.scaleEdge u v 0).closedLoopMatrix := by
  rw [DynamicalNetwork.closedLoopMatrix_of_zero_D (net.removeEdge u v)
      (net.removeEdge_hasZeroFeedthrough u v hD),
    DynamicalNetwork.closedLoopMatrix_of_zero_D (net.scaleEdge u v 0)
      (net.scaleEdge_hasZeroFeedthrough u v 0 hD)]
  ext ⟨i, a⟩ ⟨k, b⟩
  simp only [Matrix.add_apply, Matrix.of_apply]
  congr 1
  by_cases hik : (i = u ∧ k = v) ∨ (i = v ∧ k = u)
  · have hki : (k = u ∧ i = v) ∨ (k = v ∧ i = u) := by
      rcases hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    have hempty : IsEmpty (RemoveEdgeSignal W u v k i) := ⟨fun w ↦ w.2 hki⟩
    simp only [Matrix.mul_apply, DynamicalNetwork.scaleEdge_B, hik, ↓reduceIte, zero_smul,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
    exact Finset.sum_eq_zero fun w _ ↦ hempty.elim w
  · have hki : ¬ ((k = u ∧ i = v) ∨ (k = v ∧ i = u)) := not_edge_pair_symm hik
    simp only [Matrix.mul_apply, DynamicalNetwork.removeEdge_B_apply,
      DynamicalNetwork.removeEdge_C_apply, DynamicalNetwork.scaleEdge_B,
      DynamicalNetwork.scaleEdge_C, hik, ↓reduceIte]
    exact Finset.sum_bij (fun w _ ↦ w.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w _ ↦ ⟨⟨w, hki⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- In an acyclic dynamical network, scaling an undirected edge `{u, v}` by `α` coincides
identically with scaling the bridge cut
`S₁ = {k | (net.undirectedGraph.deleteEdges {s(u, v)}).Reachable u k}` by `α`. -/
theorem DynamicalNetwork.scaleEdge_eq_scaleCut_bridge
    (net : DynamicalNetwork Ω X W) [Finite Ω] [DecidableEq Ω]
    (hacyc : net.undirectedGraph.IsAcyclic) {u v : Ω} (hadj : net.undirectedGraph.Adj u v)
    (S₁ : Set Ω) [DecidablePred (· ∈ S₁)]
    (hS₁ : S₁ = {k | (net.undirectedGraph.deleteEdges {s(u, v)}).Reachable u k}) (α : ℝ) :
    net.scaleEdge u v α = net.scaleCut S₁ α := by
  obtain ⟨hu, hv, hcross₁, hcross₂, _, _, _, _⟩ := acyclic_bridge_partition hacyc hadj
  rw [← hS₁] at hu hv hcross₁ hcross₂
  have hiff : ∀ a b, net.undirectedGraph.Adj a b →
      (((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ↔ ¬ (a ∈ S₁ ↔ b ∈ S₁)) := by
    intro a b hab
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h
      · exact hv (h.1 hu)
      · exact hv (h.2 hu)
    · intro hnot
      by_cases ha : a ∈ S₁
      · exact Or.inl (hcross₁ a b hab ha fun hb ↦ hnot ⟨fun _ ↦ hb, fun _ ↦ ha⟩)
      · have hb : b ∈ S₁ := by
          by_contra hb
          exact hnot ⟨fun h ↦ absurd h ha, fun h ↦ absurd h hb⟩
        exact Or.inr (hcross₂ a b hab ha hb)
  refine dynamicalNetwork_ext (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun a b ↦ ?_)
    (fun _ _ ↦ by simp) (fun a b ↦ ?_)
  · by_cases hab : net.undirectedGraph.Adj a b
    · simp only [DynamicalNetwork.scaleEdge_B, DynamicalNetwork.scaleCut_B, hiff a b hab,
        ite_not]
    · have hempty : IsEmpty (W b a) := net.isEmpty_of_not_adj (fun hba ↦ hab hba.symm)
      ext r c
      exact hempty.elim c
  · by_cases hab : net.undirectedGraph.Adj a b
    · simp only [DynamicalNetwork.scaleEdge_D, DynamicalNetwork.scaleCut_D, hiff a b hab,
        ite_not]
    · have hempty : IsEmpty (W a b) := net.isEmpty_of_not_adj hab
      ext r c
      exact hempty.elim r

/-- Under acyclicity and zero direct feed-through, deleting `{u, v}` produces the same closed-loop
state matrix as zeroing the bridge cut `S₁` separating `u` from `v`. -/
theorem DynamicalNetwork.removeEdge_closedLoopMatrix_eq_scaleCut_bridge_zero
    (net : DynamicalNetwork Ω X W) [Fintype Ω] [DecidableEq Ω]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (hacyc : net.undirectedGraph.IsAcyclic) (hD : net.HasZeroFeedthrough)
    {u v : Ω} (hadj : net.undirectedGraph.Adj u v)
    (S₁ : Set Ω) [DecidablePred (· ∈ S₁)]
    (hS₁ : S₁ = {k | (net.undirectedGraph.deleteEdges {s(u, v)}).Reachable u k}) :
    (net.removeEdge u v).closedLoopMatrix = (net.scaleCut S₁ 0).closedLoopMatrix := by
  rw [net.removeEdge_closedLoopMatrix_eq_scaleEdge_zero hD u v,
    net.scaleEdge_eq_scaleCut_bridge hacyc hadj S₁ hS₁ 0]

/-- Robustness of acyclic zero-feed-through dynamical networks with respect to removal or gain
scaling of an arbitrary undirected edge `{u, v}`: both `net.removeEdge u v` and every edge-scaled
network `net.scaleEdge u v α` (`α ∈ [0, 1]`) preserve the same additive quadratic Lyapunov
function `P` and remain Hurwitz stable. -/
theorem acyclic_network_robust_edge_removal
    [Fintype Ω] [DecidableEq Ω] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (net : DynamicalNetwork Ω X W)
    (hacyc : net.undirectedGraph.IsAcyclic)
    (hD : net.HasZeroFeedthrough)
    {P : ∀ i, Matrix (X i) (X i) ℝ}
    (hlyap : net.AdmitsAdditiveLyapunovWith P)
    {u v : Ω} (hadj : net.undirectedGraph.Adj u v) :
    ((net.removeEdge u v).AdmitsAdditiveLyapunovWith P ∧
      (net.removeEdge u v).closedLoopMatrix.IsHurwitzStable) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      (net.scaleEdge u v α).AdmitsAdditiveLyapunovWith P ∧
      (net.scaleEdge u v α).closedLoopMatrix.IsHurwitzStable) := by
  classical
  let S₁ : Set Ω := {k | (net.undirectedGraph.deleteEdges {s(u, v)}).Reachable u k}
  have hcut := (network_cut_scaling_robustness net S₁ hD hlyap).1
  have hscale : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (net.scaleEdge u v α).AdmitsAdditiveLyapunovWith P ∧
      (net.scaleEdge u v α).closedLoopMatrix.IsHurwitzStable := by
    intro α hα
    rw [net.scaleEdge_eq_scaleCut_bridge hacyc hadj S₁ rfl α]
    exact hcut α hα
  have h0 := hscale 0 ⟨le_rfl, zero_le_one⟩
  have hrem_mat :
      (net.removeEdge u v).closedLoopMatrix = (net.scaleEdge u v 0).closedLoopMatrix :=
    net.removeEdge_closedLoopMatrix_eq_scaleEdge_zero hD u v
  have hrem_lyap : (net.removeEdge u v).AdmitsAdditiveLyapunovWith P := by
    rw [DynamicalNetwork.admitsAdditiveLyapunovWith_iff_quadratic, hrem_mat,
      ← DynamicalNetwork.admitsAdditiveLyapunovWith_iff_quadratic]
    exact h0.1
  have hrem_hurw : (net.removeEdge u v).closedLoopMatrix.IsHurwitzStable := by
    rw [hrem_mat]
    exact h0.2
  exact ⟨⟨hrem_lyap, hrem_hurw⟩, hscale⟩

/-- Existential form of acyclic edge-removal robustness: an acyclic zero-feed-through dynamical
network admitting an additive quadratic Lyapunov function remains Hurwitz stable and admits an
additive quadratic Lyapunov function after removing `{u, v}` or scaling it by any `α ∈ [0, 1]`. -/
theorem acyclic_network_robust_edge_removal_of_admits
    [Fintype Ω] [DecidableEq Ω] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (net : DynamicalNetwork Ω X W)
    (hacyc : net.undirectedGraph.IsAcyclic)
    (hD : net.HasZeroFeedthrough)
    (hlyap : net.AdmitsAdditiveLyapunov)
    {u v : Ω} (hadj : net.undirectedGraph.Adj u v) :
    ((net.removeEdge u v).AdmitsAdditiveLyapunov ∧
      (net.removeEdge u v).closedLoopMatrix.IsHurwitzStable) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      (net.scaleEdge u v α).AdmitsAdditiveLyapunov ∧
      (net.scaleEdge u v α).closedLoopMatrix.IsHurwitzStable) := by
  obtain ⟨P, hP⟩ := (DynamicalNetwork.admitsAdditiveLyapunov_iff net).1 hlyap
  obtain ⟨⟨hrem, hrem_h⟩, hscale⟩ :=
    acyclic_network_robust_edge_removal net hacyc hD hP hadj
  exact ⟨⟨(DynamicalNetwork.admitsAdditiveLyapunov_iff _).2 ⟨P, hrem⟩, hrem_h⟩,
    fun α hα ↦ ⟨(DynamicalNetwork.admitsAdditiveLyapunov_iff _).2 ⟨P, (hscale α hα).1⟩,
      (hscale α hα).2⟩⟩

/-- Bridge-component decomposition under edge removal in an acyclic zero-feed-through network: for
the bridge partition `S₁ = {k | (net.undirectedGraph.deleteEdges {s(u, v)}).Reachable u k}`,
scaling the bridge cut by any `α ∈ [0, 1]` preserves `P` and Hurwitz stability, and both
disconnected bridge subnetworks `net.induce S₁` and `net.induce S₁ᶜ` admit the restricted additive
Lyapunov functions and are Hurwitz stable. -/
theorem acyclic_network_robust_bridge_components
    [Fintype Ω] [DecidableEq Ω] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (net : DynamicalNetwork Ω X W)
    (hacyc : net.undirectedGraph.IsAcyclic)
    (hD : net.HasZeroFeedthrough)
    {P : ∀ i, Matrix (X i) (X i) ℝ}
    (hlyap : net.AdmitsAdditiveLyapunovWith P)
    {u v : Ω} (hadj : net.undirectedGraph.Adj u v)
    (S₁ : Set Ω) [DecidablePred (· ∈ S₁)]
    (hS₁ : S₁ = {k | (net.undirectedGraph.deleteEdges {s(u, v)}).Reachable u k}) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      net.scaleCut S₁ α = net.scaleEdge u v α ∧
      (net.scaleCut S₁ α).AdmitsAdditiveLyapunovWith P ∧
      (net.scaleCut S₁ α).closedLoopMatrix.IsHurwitzStable) ∧
    ((net.induce S₁).AdmitsAdditiveLyapunovWith (fun k ↦ P k.1) ∧
      (net.induce S₁).closedLoopMatrix.IsHurwitzStable) ∧
    ((net.induce S₁ᶜ).AdmitsAdditiveLyapunovWith (fun k ↦ P k.1) ∧
      (net.induce S₁ᶜ).closedLoopMatrix.IsHurwitzStable) := by
  obtain ⟨hscale, hS, hSc⟩ := network_cut_scaling_robustness net S₁ hD hlyap
  exact ⟨fun α hα ↦
    ⟨(net.scaleEdge_eq_scaleCut_bridge hacyc hadj S₁ hS₁ α).symm, hscale α hα⟩, hS, hSc⟩

end EdgeRemoval

/-! ### 3. Node Removal Robustness in Arbitrary (Possibly Cyclic) Networks -/

section NodeRemoval

variable {Ω : Type*} {X : Ω → Type*} {W : Ω → Ω → Type*}

/-- Removing a node preserves zero direct feed-through on the remaining induced subnetwork. -/
theorem DynamicalNetwork.removeNode_hasZeroFeedthrough (net : DynamicalNetwork Ω X W) (i : Ω)
    (hD : net.HasZeroFeedthrough) : (net.removeNode i).HasZeroFeedthrough := by
  rw [DynamicalNetwork.hasZeroFeedthrough_iff] at hD ⊢
  intro a b hadj
  rw [DynamicalNetwork.induce_D]
  exact hD a.1 b.1 ((net.induce_undirectedGraph_adj ({i}ᶜ) a b).1 hadj)

/-- Node-removal robustness for arbitrary (possibly cyclic) zero-feed-through dynamical networks:
if `net` admits an additive quadratic Lyapunov function `P`, then for every node `i`, removing `i`
together with all incident edges (`net.removeNode i`) preserves the restricted additive Lyapunov
function and Hurwitz stability, the isolated subsystem `net.A i` admits `P i` and is Hurwitz
stable, and scaling all links incident to `i` by any `α ∈ [0, 1]` preserves `P` and Hurwitz
stability. -/
theorem cyclic_network_robust_node_removal
    [Fintype Ω] [DecidableEq Ω] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (net : DynamicalNetwork Ω X W)
    (hD : net.HasZeroFeedthrough)
    {P : ∀ i, Matrix (X i) (X i) ℝ}
    (hlyap : net.AdmitsAdditiveLyapunovWith P)
    (i : Ω) :
    ((net.removeNode i).AdmitsAdditiveLyapunovWith (fun k ↦ P k.1) ∧
      (net.removeNode i).closedLoopMatrix.IsHurwitzStable) ∧
    (AdmitsQuadraticLyapunov (net.A i) (P i) ∧ (net.A i).IsHurwitzStable) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      (net.scaleCut {i} α).AdmitsAdditiveLyapunovWith P ∧
      (net.scaleCut {i} α).closedLoopMatrix.IsHurwitzStable) := by
  obtain ⟨hscale, ⟨hS, _⟩, hSc⟩ := network_cut_scaling_robustness net {i} hD hlyap
  have hft : Subtype.fintype (fun k : Ω ↦ k ∈ ({i} : Set Ω)) = Set.fintypeSingleton i :=
    Subsingleton.elim _ _
  rw [hft] at hS
  let e_x : (Σ k : {k // k ∈ ({i} : Set Ω)}, X k.1) ≃ X i :=
    ⟨fun p ↦ Set.mem_singleton_iff.1 p.1.2 ▸ p.2, fun x ↦ ⟨⟨i, Set.mem_singleton i⟩, x⟩,
      fun ⟨⟨_, hk⟩, _⟩ ↦ by cases Set.mem_singleton_iff.1 hk; rfl, fun _ ↦ rfl⟩
  have hA_eq : Matrix.reindex e_x e_x (net.induce {i}).closedLoopMatrix = net.A i := by
    have hsys := groupAutoSide₁_singleton_equiv_nodeLTI net i
    have hA := congrArg LTISystem.A hsys
    simp only [LTISystem.reindex_A, DynamicalNetwork.groupAutoSide₁_A,
      DynamicalNetwork.nodeLTI_A] at hA
    rwa [hft] at hA
  have hP_eq :
      Matrix.reindex e_x e_x (Matrix.blockDiagonal' fun k : {k // k ∈ ({i} : Set Ω)} ↦ P k.1) =
        P i := by
    ext a b
    simp [Matrix.reindex_apply, Matrix.blockDiagonal'_apply, e_x]
  have hAi : AdmitsQuadraticLyapunov (net.A i) (P i) := by
    rw [← hA_eq, ← hP_eq, admitsQuadraticLyapunov_reindex_iff]
    exact hS.admitsQuadraticLyapunov
  exact ⟨hSc, ⟨hAi, hAi.isHurwitzStable⟩, hscale⟩

/-- Existential form of node-removal robustness for arbitrary (possibly cyclic) zero-feed-through
dynamical networks admitting an additive quadratic Lyapunov function. -/
theorem cyclic_network_robust_node_removal_of_admits
    [Fintype Ω] [DecidableEq Ω] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (net : DynamicalNetwork Ω X W)
    (hD : net.HasZeroFeedthrough)
    (hlyap : net.AdmitsAdditiveLyapunov)
    (i : Ω) :
    ((net.removeNode i).AdmitsAdditiveLyapunov ∧
      (net.removeNode i).closedLoopMatrix.IsHurwitzStable) ∧
    ((∃ P_i : Matrix (X i) (X i) ℝ, AdmitsQuadraticLyapunov (net.A i) P_i) ∧
      (net.A i).IsHurwitzStable) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      (net.scaleCut {i} α).AdmitsAdditiveLyapunov ∧
      (net.scaleCut {i} α).closedLoopMatrix.IsHurwitzStable) := by
  obtain ⟨P, hP⟩ := (DynamicalNetwork.admitsAdditiveLyapunov_iff net).1 hlyap
  obtain ⟨⟨hrem, hrem_h⟩, ⟨hAi, hAi_h⟩, hscale⟩ :=
    cyclic_network_robust_node_removal net hD hP i
  exact ⟨⟨(DynamicalNetwork.admitsAdditiveLyapunov_iff _).2 ⟨fun k ↦ P k.1, hrem⟩, hrem_h⟩,
    ⟨⟨P i, hAi⟩, hAi_h⟩,
    fun α hα ↦ ⟨(DynamicalNetwork.admitsAdditiveLyapunov_iff _).2 ⟨P, (hscale α hα).1⟩,
      (hscale α hα).2⟩⟩

end NodeRemoval

end Papers.arxiv_1905_05854

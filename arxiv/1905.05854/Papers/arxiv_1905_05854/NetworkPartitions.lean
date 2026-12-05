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

public import Papers.arxiv_1905_05854.NetworkDefs

/-!
# Graph Partitions, Two-Port Grouping, Subnetwork Induction, and Cut Scaling

This module builds the vertex-partition, two-port grouping, cut-exposed subnetwork induction, and
cut link-gain scaling infrastructure for the formalization of Andrej Jokić and Ivica Nakić,
*On Structured Lyapunov Functions and Dissipativity in Interconnected LTI Systems*
(`arXiv:1905.05854v1`), under standard Lean axioms:

1. **Two-way subset grouping**: induced autonomous subnetworks (`DynamicalNetwork.induce`),
   two-port groupings (`OpenDynamicalNetwork.groupSide₁`, `groupSide₂`) and autonomous groupings
   (`DynamicalNetwork.groupAutoSide₁`, `groupAutoSide₂`) across arbitrary vertex cuts `S`, and
   exact equivalence with `interconnectTwo` and `interconnectAutoMatrix`.
2. **Unique crossing edge specializations**: port equivalences (`cutPort₂₁UniqueEquiv`,
   `cutPort₁₂UniqueEquiv`) and full-row-rank transfer across single-edge cuts.
3. **Cut-exposed open subnetworks (`induceCut₁`)**: exposing cut edges as exogenous ports for
   induction on acyclic graphs, plus singleton partition equivalence with `nodeLTI`.
4. **Cut link-gain scaling and node removal**: `uncoupledCutLTI`, `scaleCut`, `scaleCutMatrix`,
   `removeNode`, and decoupling under zero cut gain.
-/

public section

open Matrix SimpleGraph

namespace Papers.arxiv_1905_05854

/-! ### 4. 2-Way Subset Partition Grouping, Subnetwork Induction & Cut Scaling -/

section PartitionAndCut

variable {Ω : Type*} {X : Ω → Type*} {W : Ω → Ω → Type*}
variable {D_ext : Ω → Type*} {Z_ext : Ω → Type*}

/-- Induced autonomous subnetwork on a subset `S : Set Ω`. -/
def DynamicalNetwork.induce (net : DynamicalNetwork Ω X W) (S : Set Ω) :
    DynamicalNetwork {i // i ∈ S} (fun i ↦ X i.1) (fun i k ↦ W i.1 k.1) where
  E i k := net.E i.1 k.1
  loopless i := net.loopless i.1
  empty_of_not_adj i k h := net.empty_of_not_adj i.1 k.1 h
  A i := net.A i.1
  B i k := net.B i.1 k.1
  C i k := net.C i.1 k.1
  D i k := net.D i.1 k.1

@[simp] theorem DynamicalNetwork.induce_E (net : DynamicalNetwork Ω X W) (S : Set Ω)
    (i k : {i // i ∈ S}) : (net.induce S).E i k ↔ net.E i.1 k.1 := by rfl

@[simp] theorem DynamicalNetwork.induce_A (net : DynamicalNetwork Ω X W) (S : Set Ω)
    (i : {i // i ∈ S}) : (net.induce S).A i = net.A i.1 := by rfl

@[simp] theorem DynamicalNetwork.induce_B (net : DynamicalNetwork Ω X W) (S : Set Ω)
    (i k : {i // i ∈ S}) : (net.induce S).B i k = net.B i.1 k.1 := by rfl

@[simp] theorem DynamicalNetwork.induce_C (net : DynamicalNetwork Ω X W) (S : Set Ω)
    (i k : {i // i ∈ S}) : (net.induce S).C i k = net.C i.1 k.1 := by rfl

@[simp] theorem DynamicalNetwork.induce_D (net : DynamicalNetwork Ω X W) (S : Set Ω)
    (i k : {i // i ∈ S}) : (net.induce S).D i k = net.D i.1 k.1 := by rfl

theorem DynamicalNetwork.induce_undirectedGraph_adj (net : DynamicalNetwork Ω X W) (S : Set Ω)
    (a b : {i // i ∈ S}) :
    (net.induce S).undirectedGraph.Adj a b ↔ net.undirectedGraph.Adj a.1 b.1 := by
  simp

theorem DynamicalNetwork.induce_isWellPosed (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)] (hwp : net.IsWellPosed) :
    (net.induce S).IsWellPosed :=
  (DynamicalNetwork.isWellPosed_iff _).2 fun i k h ↦
    (DynamicalNetwork.isWellPosed_iff _).1 hwp i.1 k.1
      ((net.induce_undirectedGraph_adj S i k).1 h)

/-- Undirected cut edges crossing from `S` to `Sᶜ` in a dynamical network. -/
abbrev CutEdge (net : DynamicalNetwork Ω X W) (S : Set Ω) :=
  {e : {i // i ∈ S} × {j // j ∉ S} // net.undirectedGraph.Adj e.1.1 e.2.1}

/-- Cut-edge input port to side `S` (carrying signals `v_{ij} = w_{ji}` from `j ∉ S` to
`i ∈ S`). -/
abbrev CutPort₂₁ (net : DynamicalNetwork Ω X W) (S : Set Ω) :=
  Σ e : CutEdge net S, W e.1.2.1 e.1.1.1

/-- Cut-edge output port from side `S` (carrying signals `w_{ij}` from `i ∈ S` to `j ∉ S`). -/
abbrev CutPort₁₂ (net : DynamicalNetwork Ω X W) (S : Set Ω) :=
  Σ e : CutEdge net S, W e.1.1.1 e.1.2.1

/-- Group the nodes in `S` into a `TwoPortLTI` subsystem with cut port
`(CutPort₂₁, CutPort₁₂)`. -/
noncomputable def OpenDynamicalNetwork.groupSide₁
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    TwoPortLTI (Σ i : {i // i ∈ S}, X i.1)
      (CutPort₂₁ net.toDynamicalNetwork S) (CutPort₁₂ net.toDynamicalNetwork S)
      (Σ i : {i // i ∈ S}, D_ext i.1) (Σ i : {i // i ∈ S}, Z_ext i.1) where
  A := (net.toDynamicalNetwork.induce S).closedLoopMatrix
  B := Matrix.of fun ⟨i, a⟩ ⟨e, b⟩ ↦ if h : i = e.1.1 then net.B i.1 e.1.2.1 a (h ▸ b) else 0
  E := Matrix.blockDiagonal' fun i : {i // i ∈ S} ↦ net.E_ext i.1
  C := Matrix.of fun ⟨e, a⟩ ⟨i, b⟩ ↦ if h : i = e.1.1 then net.C e.1.1.1 e.1.2.1 a (h ▸ b) else 0
  D := Matrix.blockDiagonal' fun e : CutEdge net.toDynamicalNetwork S ↦ net.D e.1.1.1 e.1.2.1
  F := Matrix.blockDiagonal' fun i : {i // i ∈ S} ↦ net.F_ext i.1
  K := 0
  L := Matrix.blockDiagonal' fun i : {i // i ∈ S} ↦ net.L_ext i.1

@[simp] theorem OpenDynamicalNetwork.groupSide₁_A (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupSide₁ S).A = (net.toDynamicalNetwork.induce S).closedLoopMatrix := by rfl

@[simp] theorem OpenDynamicalNetwork.groupSide₁_B_apply
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω) [Fintype Ω] [DecidableEq Ω]
    [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (i : {i // i ∈ S}) (a : X i.1) (e : CutEdge net.toDynamicalNetwork S)
    (b : W e.1.2.1 e.1.1.1) :
    (net.groupSide₁ S).B ⟨i, a⟩ ⟨e, b⟩ =
      if h : i = e.1.1 then net.B i.1 e.1.2.1 a (h ▸ b) else 0 := by rfl

@[simp] theorem OpenDynamicalNetwork.groupSide₁_E (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupSide₁ S).E = Matrix.blockDiagonal' fun i : {i // i ∈ S} ↦ net.E_ext i.1 := by rfl

@[simp] theorem OpenDynamicalNetwork.groupSide₁_C_apply
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω) [Fintype Ω] [DecidableEq Ω]
    [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (e : CutEdge net.toDynamicalNetwork S) (a : W e.1.1.1 e.1.2.1)
    (i : {i // i ∈ S}) (b : X i.1) :
    (net.groupSide₁ S).C ⟨e, a⟩ ⟨i, b⟩ =
      if h : i = e.1.1 then net.C e.1.1.1 e.1.2.1 a (h ▸ b) else 0 := by rfl

@[simp] theorem OpenDynamicalNetwork.groupSide₁_D (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupSide₁ S).D =
      Matrix.blockDiagonal' fun e : CutEdge net.toDynamicalNetwork S ↦ net.D e.1.1.1 e.1.2.1 := by
  rfl

@[simp] theorem OpenDynamicalNetwork.groupSide₁_F (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupSide₁ S).F = Matrix.blockDiagonal' fun i : {i // i ∈ S} ↦ net.F_ext i.1 := by rfl

@[simp] theorem OpenDynamicalNetwork.groupSide₁_K (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupSide₁ S).K = 0 := by rfl

@[simp] theorem OpenDynamicalNetwork.groupSide₁_L (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupSide₁ S).L = Matrix.blockDiagonal' fun i : {i // i ∈ S} ↦ net.L_ext i.1 := by rfl

/-- Group the nodes in `Sᶜ` into a `TwoPortLTI` subsystem with cut port
`(CutPort₁₂, CutPort₂₁)`. -/
noncomputable def OpenDynamicalNetwork.groupSide₂
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    TwoPortLTI (Σ j : {j // j ∉ S}, X j.1)
      (CutPort₁₂ net.toDynamicalNetwork S) (CutPort₂₁ net.toDynamicalNetwork S)
      (Σ j : {j // j ∉ S}, D_ext j.1) (Σ j : {j // j ∉ S}, Z_ext j.1) where
  A := (net.toDynamicalNetwork.induce Sᶜ).closedLoopMatrix
  B := Matrix.of fun ⟨j, a⟩ ⟨e, b⟩ ↦ if h : j = e.1.2 then net.B j.1 e.1.1.1 a (h ▸ b) else 0
  E := Matrix.blockDiagonal' fun j : {j // j ∉ S} ↦ net.E_ext j.1
  C := Matrix.of fun ⟨e, a⟩ ⟨j, b⟩ ↦ if h : j = e.1.2 then net.C e.1.2.1 e.1.1.1 a (h ▸ b) else 0
  D := Matrix.blockDiagonal' fun e : CutEdge net.toDynamicalNetwork S ↦ net.D e.1.2.1 e.1.1.1
  F := Matrix.blockDiagonal' fun j : {j // j ∉ S} ↦ net.F_ext j.1
  K := 0
  L := Matrix.blockDiagonal' fun j : {j // j ∉ S} ↦ net.L_ext j.1

@[simp] theorem OpenDynamicalNetwork.groupSide₂_A (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupSide₂ S).A = (net.toDynamicalNetwork.induce Sᶜ).closedLoopMatrix := by rfl

@[simp] theorem OpenDynamicalNetwork.groupSide₂_B_apply
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω) [Fintype Ω] [DecidableEq Ω]
    [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (j : {j // j ∉ S}) (a : X j.1) (e : CutEdge net.toDynamicalNetwork S)
    (b : W e.1.1.1 e.1.2.1) :
    (net.groupSide₂ S).B ⟨j, a⟩ ⟨e, b⟩ =
      if h : j = e.1.2 then net.B j.1 e.1.1.1 a (h ▸ b) else 0 := by rfl

@[simp] theorem OpenDynamicalNetwork.groupSide₂_E (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupSide₂ S).E = Matrix.blockDiagonal' fun j : {j // j ∉ S} ↦ net.E_ext j.1 := by rfl

@[simp] theorem OpenDynamicalNetwork.groupSide₂_C_apply
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω) [Fintype Ω] [DecidableEq Ω]
    [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (e : CutEdge net.toDynamicalNetwork S) (a : W e.1.2.1 e.1.1.1)
    (j : {j // j ∉ S}) (b : X j.1) :
    (net.groupSide₂ S).C ⟨e, a⟩ ⟨j, b⟩ =
      if h : j = e.1.2 then net.C e.1.2.1 e.1.1.1 a (h ▸ b) else 0 := by rfl

@[simp] theorem OpenDynamicalNetwork.groupSide₂_D (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupSide₂ S).D =
      Matrix.blockDiagonal' fun e : CutEdge net.toDynamicalNetwork S ↦ net.D e.1.2.1 e.1.1.1 := by
  rfl

@[simp] theorem OpenDynamicalNetwork.groupSide₂_F (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupSide₂ S).F = Matrix.blockDiagonal' fun j : {j // j ∉ S} ↦ net.F_ext j.1 := by rfl

@[simp] theorem OpenDynamicalNetwork.groupSide₂_K (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupSide₂ S).K = 0 := by rfl

@[simp] theorem OpenDynamicalNetwork.groupSide₂_L (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupSide₂ S).L = Matrix.blockDiagonal' fun j : {j // j ∉ S} ↦ net.L_ext j.1 := by rfl

/-- Autonomous 2-way partition grouping of `S` as an `LTISystem`. -/
noncomputable def DynamicalNetwork.groupAutoSide₁ (net : DynamicalNetwork Ω X W)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    LTISystem (Σ i : {i // i ∈ S}, X i.1) (CutPort₂₁ net S) (CutPort₁₂ net S) :=
  ⟨(net.toOpen.groupSide₁ S).A, (net.toOpen.groupSide₁ S).B,
   (net.toOpen.groupSide₁ S).C, (net.toOpen.groupSide₁ S).D⟩

@[simp] theorem DynamicalNetwork.groupAutoSide₁_A (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupAutoSide₁ S).A = (net.induce S).closedLoopMatrix := by rfl

@[simp] theorem DynamicalNetwork.groupAutoSide₁_B (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupAutoSide₁ S).B = (net.toOpen.groupSide₁ S).B := by rfl

@[simp] theorem DynamicalNetwork.groupAutoSide₁_C (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupAutoSide₁ S).C = (net.toOpen.groupSide₁ S).C := by rfl

@[simp] theorem DynamicalNetwork.groupAutoSide₁_D (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupAutoSide₁ S).D = (net.toOpen.groupSide₁ S).D := by rfl

/-- Autonomous 2-way partition grouping of `Sᶜ` as an `LTISystem`. -/
noncomputable def DynamicalNetwork.groupAutoSide₂ (net : DynamicalNetwork Ω X W)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    LTISystem (Σ j : {j // j ∉ S}, X j.1) (CutPort₁₂ net S) (CutPort₂₁ net S) :=
  ⟨(net.toOpen.groupSide₂ S).A, (net.toOpen.groupSide₂ S).B,
   (net.toOpen.groupSide₂ S).C, (net.toOpen.groupSide₂ S).D⟩

@[simp] theorem DynamicalNetwork.groupAutoSide₂_A (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupAutoSide₂ S).A = (net.induce Sᶜ).closedLoopMatrix := by rfl

@[simp] theorem DynamicalNetwork.groupAutoSide₂_B (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupAutoSide₂ S).B = (net.toOpen.groupSide₂ S).B := by rfl

@[simp] theorem DynamicalNetwork.groupAutoSide₂_C (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupAutoSide₂ S).C = (net.toOpen.groupSide₂ S).C := by rfl

@[simp] theorem DynamicalNetwork.groupAutoSide₂_D (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.groupAutoSide₂ S).D = (net.toOpen.groupSide₂ S).D := by rfl

private lemma one_sub_blockDiag_D_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (m i)]
    (D₁ : ∀ i, Matrix (m i) (n i) ℝ) (D₂ : ∀ i, Matrix (n i) (m i) ℝ) :
    (1 : Matrix (Σ i, m i) (Σ i, m i) ℝ) - Matrix.blockDiagonal' D₁ * Matrix.blockDiagonal' D₂ =
      Matrix.blockDiagonal' fun i ↦ 1 - D₁ i * D₂ i := by
  ext ⟨e₁, a⟩ ⟨e₂, b⟩
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.blockDiagonal'_apply,
    ← Finset.univ_sigma_univ, Finset.sum_sigma]
  by_cases he : e₁ = e₂
  · subst he; rw [Finset.sum_eq_single_of_mem e₁ (Finset.mem_univ e₁)]
    · simp
    · exact fun e _ he1 ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [he1]
  · have hneq : (⟨e₁, a⟩ : Σ i, m i) ≠ ⟨e₂, b⟩ := fun h ↦ he (congrArg Sigma.fst h)
    simp [hneq, he]

/-- Well-posedness of `net` implies well-posedness of `(groupSide₁ S, groupSide₂ S)`. -/
theorem isWellPosedPair_groupSide (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)]
    [DecidableRel net.undirectedGraph.Adj] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (hwp : net.IsWellPosed) : IsWellPosedPair (net.groupSide₁ S) (net.groupSide₂ S) := by
  rw [isWellPosedPair_iff]
  dsimp only [OpenDynamicalNetwork.groupSide₁, OpenDynamicalNetwork.groupSide₂]
  rw [one_sub_blockDiag_D_mul]
  let D₀ : ∀ e : CutEdge net.toDynamicalNetwork S,
      Matrix (W e.1.1.1 e.1.2.1) (W e.1.1.1 e.1.2.1) ℝ :=
    fun e ↦ 1 - net.D e.1.1.1 e.1.2.1 * net.D e.1.2.1 e.1.1.1
  change IsUnit (Matrix.blockDiagonal' D₀)
  have hwp' := (DynamicalNetwork.isWellPosed_iff _).1 hwp
  refine ⟨⟨Matrix.blockDiagonal' D₀, Matrix.blockDiagonal' fun e ↦ (D₀ e)⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
    exact congrArg Matrix.blockDiagonal' (funext fun e ↦
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hwp' e.1.1.1 e.1.2.1 e.2)))
  · rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
    exact congrArg Matrix.blockDiagonal' (funext fun e ↦
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hwp' e.1.1.1 e.1.2.1 e.2)))

theorem isWellPosedAutoPair_groupAutoSide (net : DynamicalNetwork Ω X W)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)]
    [DecidableRel net.undirectedGraph.Adj] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (hwp : net.IsWellPosed) :
    IsWellPosedAutoPair (net.groupAutoSide₁ S) (net.groupAutoSide₂ S) :=
  isWellPosedAutoPair_iff.2 (isWellPosedPair_iff.1 (isWellPosedPair_groupSide net.toOpen S hwp))

private lemma sum_filter_adj_split [Fintype Ω] (S : Set Ω)
    [DecidablePred (· ∈ S)] (p : Ω → Prop) [DecidablePred p] (f : Ω → ℝ) :
    (∑ k ∈ Finset.univ.filter (fun k : {k // k ∈ S} ↦ p k.1), f k.1) +
      (∑ l ∈ Finset.univ.filter (fun l : {l // l ∉ S} ↦ p l.1), f l.1) =
    ∑ u ∈ Finset.univ.filter p, f u := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter p) (· ∈ S)]
  refine congrArg₂ (· + ·)
    (Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩, k.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, (Finset.mem_filter.1 hu).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2⟩, rfl⟩) (fun _ _ ↦ rfl))
    (Finset.sum_bij (fun l _ ↦ l.1)
      (fun l hl ↦ Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hl).2⟩, l.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, (Finset.mem_filter.1 hu).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2⟩, rfl⟩) (fun _ _ ↦ rfl))

/-- Exact equivalence between interconnecting `(groupSide₁ S, groupSide₂ S)` and
`net.closedLoopLTI` reindexed along `sigmaPartitionEquiv S`. -/
theorem interconnectTwo_groupSide_eq (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)]
    [DecidableRel net.undirectedGraph.Adj] [∀ i, Finite (X i)]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (hwp : net.IsWellPosed) :
    interconnectTwo (net.groupSide₁ S) (net.groupSide₂ S) =
      net.closedLoopLTI.reindex (sigmaPartitionEquiv S X)
        (sigmaPartitionEquiv S D_ext) (sigmaPartitionEquiv S Z_ext) := by
  classical
  have : ∀ i, Fintype (X i) := fun i ↦ Fintype.ofFinite (X i)
  have hA : (interconnectTwo (net.groupSide₁ S) (net.groupSide₂ S)).A =
      Matrix.reindex (sigmaPartitionEquiv S X) (sigmaPartitionEquiv S X)
        net.closedLoopMatrix := by
    apply Matrix.ext_of_mulVec_single; intro q
    let y : ((i : {i // i ∈ S}) × X i.1) ⊕ ((j : {j // j ∉ S}) × X j.1) → ℝ := Pi.single q 1
    let x₁ := y ∘ Sum.inl; let x₂ := y ∘ Sum.inr; let x := y ∘ sigmaPartitionEquiv S X
    have hy : Sum.elim x₁ x₂ = y := by ext (a | a) <;> rfl
    let v : ∀ i j, W j i → ℝ := fun i j ↦ (1 - net.D j i * net.D i j)⁻¹ *ᵥ
      (net.C j i *ᵥ (fun a ↦ x ⟨j, a⟩) + net.D j i *ᵥ (net.C i j *ᵥ (fun a ↦ x ⟨i, a⟩)))
    let w : ∀ i j, W i j → ℝ := fun i j ↦ net.C i j *ᵥ (fun a ↦ x ⟨i, a⟩) + net.D i j *ᵥ v i j
    have hnet := net.toDynamicalNetwork.closedLoopMatrix_mulVec hwp x
    let v₁ : CutPort₂₁ net.toDynamicalNetwork S → ℝ := fun ⟨e, a⟩ ↦ v e.1.1.1 e.1.2.1 a
    let v₂ : CutPort₁₂ net.toDynamicalNetwork S → ℝ := fun ⟨e, a⟩ ↦ v e.1.2.1 e.1.1.1 a
    let w₁ : CutPort₁₂ net.toDynamicalNetwork S → ℝ := fun ⟨e, a⟩ ↦ w e.1.1.1 e.1.2.1 a
    let w₂ : CutPort₂₁ net.toDynamicalNetwork S → ℝ := fun ⟨e, a⟩ ↦ w e.1.2.1 e.1.1.1 a
    have hx₁ (i : {i // i ∈ S}) (a : X i.1) : x₁ ⟨i, a⟩ = x ⟨i.1, a⟩ :=
      congrArg y (by simp [i.2])
    have hx₂ (j : {j // j ∉ S}) (a : X j.1) : x₂ ⟨j, a⟩ = x ⟨j.1, a⟩ :=
      congrArg y (by simp [j.2])
    have hw₁ : w₁ = (net.toDynamicalNetwork.toOpen.groupSide₁ S).C *ᵥ x₁ +
        (net.toDynamicalNetwork.toOpen.groupSide₁ S).D *ᵥ v₁ := by
      ext ⟨e, a⟩; rw [Pi.add_apply]
      have hC : ((net.toDynamicalNetwork.toOpen.groupSide₁ S).C *ᵥ x₁) ⟨e, a⟩ =
          (net.C e.1.1.1 e.1.2.1 *ᵥ (fun b ↦ x ⟨e.1.1.1, b⟩)) a := by
        simp only [OpenDynamicalNetwork.groupSide₁, Matrix.mulVec, dotProduct, Matrix.of_apply,
          ← Finset.univ_sigma_univ, Finset.sum_sigma]
        rw [Finset.sum_eq_single_of_mem e.1.1 (Finset.mem_univ _)]
        · simp [hx₁]
        · exact fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hk]
      have hD : ((net.toDynamicalNetwork.toOpen.groupSide₁ S).D *ᵥ v₁) ⟨e, a⟩ =
          (net.D e.1.1.1 e.1.2.1 *ᵥ v e.1.1.1 e.1.2.1) a := by
        simp only [OpenDynamicalNetwork.groupSide₁, Matrix.mulVec, dotProduct,
          Matrix.blockDiagonal'_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
        rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
        · simp [v₁]
        · exact fun e' _ he' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm he']
      rw [hC, hD]; rfl
    have hw₂ : w₂ = (net.toDynamicalNetwork.toOpen.groupSide₂ S).C *ᵥ x₂ +
        (net.toDynamicalNetwork.toOpen.groupSide₂ S).D *ᵥ v₂ := by
      ext ⟨e, a⟩; rw [Pi.add_apply]
      have hC : ((net.toDynamicalNetwork.toOpen.groupSide₂ S).C *ᵥ x₂) ⟨e, a⟩ =
          (net.C e.1.2.1 e.1.1.1 *ᵥ (fun b ↦ x ⟨e.1.2.1, b⟩)) a := by
        simp only [OpenDynamicalNetwork.groupSide₂, Matrix.mulVec, dotProduct, Matrix.of_apply,
          ← Finset.univ_sigma_univ, Finset.sum_sigma]
        rw [Finset.sum_eq_single_of_mem e.1.2 (Finset.mem_univ _)]
        · simp [hx₂]
        · exact fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hk]
      have hD : ((net.toDynamicalNetwork.toOpen.groupSide₂ S).D *ᵥ v₂) ⟨e, a⟩ =
          (net.D e.1.2.1 e.1.1.1 *ᵥ v e.1.2.1 e.1.1.1) a := by
        simp only [OpenDynamicalNetwork.groupSide₂, Matrix.mulVec, dotProduct,
          Matrix.blockDiagonal'_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
        rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
        · simp [v₂]
        · exact fun e' _ he' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm he']
      rw [hC, hD]; rfl
    have hv₁ : v₁ = w₂ := funext fun ⟨e, a⟩ ↦ congrFun (hnet.1 e.1.1.1 e.1.2.1 e.2) a
    have hv₂ : v₂ = w₁ := funext fun ⟨e, a⟩ ↦ congrFun (hnet.1 e.1.2.1 e.1.1.1 e.2.symm) a
    have hsig := ((interconnectTwo_signals_unique
      (isWellPosedPair_groupSide net.toDynamicalNetwork.toOpen S hwp) x₁ x₂).2
      v₁ v₂ w₁ w₂ hw₁ hw₂ hv₁ hv₂ 0 0).1
    simp only [Sum.elim_zero_zero, Matrix.mulVec_zero, add_zero, hy] at hsig
    have hAeq : (interconnectTwo (net.groupSide₁ S) (net.groupSide₂ S)).A =
        (interconnectTwo (net.toDynamicalNetwork.toOpen.groupSide₁ S)
          (net.toDynamicalNetwork.toOpen.groupSide₂ S)).A := by
      rw [interconnectTwo_A, interconnectTwo_A]; rfl
    change (interconnectTwo (net.groupSide₁ S) (net.groupSide₂ S)).A *ᵥ y =
      Matrix.reindex (sigmaPartitionEquiv S X) (sigmaPartitionEquiv S X) net.closedLoopMatrix *ᵥ y
    rw [hAeq, hsig]
    ext p
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    rcases p with ⟨i, a⟩ | ⟨j, a⟩
    · rw [Sum.elim_inl]
      dsimp only [Function.comp_apply, Equiv.symm_symm]
      rw [sigmaPartitionEquiv_symm_inl, hnet.2 i a]
      have hA1 : ((net.groupSide₁ S).A *ᵥ x₁) ⟨i, a⟩ =
          (net.A i.1 *ᵥ (fun b ↦ x ⟨i.1, b⟩)) a +
            ∑ k ∈ Finset.univ.filter (fun k : {k // k ∈ S} ↦ net.undirectedGraph.Adj i.1 k.1),
              (net.B i.1 k.1 *ᵥ v i.1 k.1) a := by
        change ((net.toDynamicalNetwork.induce S).closedLoopMatrix *ᵥ x₁) ⟨i, a⟩ = _
        rw [((net.toDynamicalNetwork.induce S).closedLoopMatrix_mulVec
          (net.toDynamicalNetwork.induce_isWellPosed S hwp) x₁).2 i a,
          Pi.add_apply, Finset.sum_apply]
        refine congrArg₂ (· + ·) (by simp [hx₁])
          (Finset.sum_congr (Finset.ext fun k ↦ by simp) fun k _ ↦ by
            simp [hx₁, v])
      have hB1 : ((net.groupSide₁ S).B *ᵥ v₁) ⟨i, a⟩ =
          ∑ l ∈ Finset.univ.filter (fun l : {l // l ∉ S} ↦ net.undirectedGraph.Adj i.1 l.1),
            (net.B i.1 l.1 *ᵥ v i.1 l.1) a := by
        simp only [OpenDynamicalNetwork.groupSide₁, Matrix.mulVec, dotProduct, Matrix.of_apply,
          ← Finset.univ_sigma_univ, Finset.sum_sigma]
        have hstep : (∑ e : CutEdge net.toDynamicalNetwork S, ∑ c : W e.1.2.1 e.1.1.1,
              (if h : i = e.1.1 then net.B i.1 e.1.2.1 a (h ▸ c) else 0) * v₁ ⟨e, c⟩) =
            ∑ e ∈ Finset.univ.filter (fun e : CutEdge net.toDynamicalNetwork S ↦ i = e.1.1),
              (net.B i.1 e.1.2.1 *ᵥ v i.1 e.1.2.1) a := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases hi : i = e.1.1
          · subst hi; simp [v₁, Matrix.mulVec, dotProduct]
          · simp [hi]
        rw [hstep]
        exact Finset.sum_bij (fun e _ ↦ e.1.2)
          (fun e he ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2 ▸ e.2⟩)
          (fun e₁ he₁ e₂ he₂ h ↦ Subtype.ext (Prod.ext
            ((Finset.mem_filter.1 he₁).2.symm.trans (Finset.mem_filter.1 he₂).2) h))
          (fun l hl ↦ ⟨⟨(i, l), (Finset.mem_filter.1 hl).2⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩) (fun _ _ ↦ rfl)
      change ((net.groupSide₁ S).A *ᵥ x₁) ⟨i, a⟩ + ((net.groupSide₁ S).B *ᵥ v₁) ⟨i, a⟩ = _
      rw [hA1, hB1, add_assoc, Pi.add_apply, Finset.sum_apply]
      congr 1
      convert sum_filter_adj_split S (net.undirectedGraph.Adj i.1)
        (fun u ↦ (net.B i.1 u *ᵥ v i.1 u) a)
    · rw [Sum.elim_inr]
      dsimp only [Function.comp_apply, Equiv.symm_symm]
      rw [sigmaPartitionEquiv_symm_inr, hnet.2 j a]
      have hA2 : ((net.groupSide₂ S).A *ᵥ x₂) ⟨j, a⟩ =
          (net.A j.1 *ᵥ (fun b ↦ x ⟨j.1, b⟩)) a +
            ∑ l ∈ Finset.univ.filter (fun l : {l // l ∉ S} ↦ net.undirectedGraph.Adj j.1 l.1),
              (net.B j.1 l.1 *ᵥ v j.1 l.1) a := by
        change ((net.toDynamicalNetwork.induce Sᶜ).closedLoopMatrix *ᵥ x₂) ⟨j, a⟩ = _
        rw [((net.toDynamicalNetwork.induce Sᶜ).closedLoopMatrix_mulVec
          (net.toDynamicalNetwork.induce_isWellPosed Sᶜ hwp) x₂).2 j a,
          Pi.add_apply, Finset.sum_apply]
        refine congrArg₂ (· + ·) (by simp [hx₂])
          (Finset.sum_congr (Finset.ext fun l ↦ by simp) fun l _ ↦ by
            simp [hx₂, v])
      have hB2 : ((net.groupSide₂ S).B *ᵥ v₂) ⟨j, a⟩ =
          ∑ k ∈ Finset.univ.filter (fun k : {k // k ∈ S} ↦ net.undirectedGraph.Adj j.1 k.1),
            (net.B j.1 k.1 *ᵥ v j.1 k.1) a := by
        simp only [OpenDynamicalNetwork.groupSide₂, Matrix.mulVec, dotProduct, Matrix.of_apply,
          ← Finset.univ_sigma_univ, Finset.sum_sigma]
        have hstep : (∑ e : CutEdge net.toDynamicalNetwork S, ∑ c : W e.1.1.1 e.1.2.1,
              (if h : j = e.1.2 then net.B j.1 e.1.1.1 a (h ▸ c) else 0) * v₂ ⟨e, c⟩) =
            ∑ e ∈ Finset.univ.filter (fun e : CutEdge net.toDynamicalNetwork S ↦ j = e.1.2),
              (net.B j.1 e.1.1.1 *ᵥ v j.1 e.1.1.1) a := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases hj : j = e.1.2
          · subst hj; simp [v₂, Matrix.mulVec, dotProduct]
          · simp [hj]
        rw [hstep]
        exact Finset.sum_bij (fun e _ ↦ e.1.1)
          (fun e he ↦ Finset.mem_filter.2
            ⟨Finset.mem_univ _, ((Finset.mem_filter.1 he).2 ▸ e.2).symm⟩)
          (fun e₁ he₁ e₂ he₂ h ↦ Subtype.ext (Prod.ext h
            ((Finset.mem_filter.1 he₁).2.symm.trans (Finset.mem_filter.1 he₂).2)))
          (fun k hk ↦ ⟨⟨(k, j), (Finset.mem_filter.1 hk).2.symm⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩) (fun _ _ ↦ rfl)
      change ((net.groupSide₂ S).A *ᵥ x₂) ⟨j, a⟩ + ((net.groupSide₂ S).B *ᵥ v₂) ⟨j, a⟩ = _
      rw [hA2, hB2, add_assoc, Pi.add_apply, Finset.sum_apply, add_comm (∑ l ∈ _, _)]
      congr 1
      convert sum_filter_adj_split S (net.undirectedGraph.Adj j.1)
        (fun u ↦ (net.B j.1 u *ᵥ v j.1 u) a)
  refine LTISystem.ext (by simpa using hA) ?_ ?_ ?_
  · ext a b; simpa [interconnectTwo_B, Matrix.reindex_apply] using
      (congrFun (congrFun (reindex_blockDiagonal'_sigmaPartitionEquiv S net.E_ext) a) b).symm
  · ext a b; simpa [interconnectTwo_C, Matrix.reindex_apply] using
      (congrFun (congrFun (reindex_blockDiagonal'_sigmaPartitionEquiv S net.F_ext) a) b).symm
  · ext a b; simpa [interconnectTwo_D, Matrix.reindex_apply] using
      (congrFun (congrFun (reindex_blockDiagonal'_sigmaPartitionEquiv S net.L_ext) a) b).symm

theorem interconnectAutoMatrix_groupAutoSide_eq (net : DynamicalNetwork Ω X W)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)]
    [DecidableRel net.undirectedGraph.Adj] [∀ i, Finite (X i)]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)] (hwp : net.IsWellPosed) :
    interconnectAutoMatrix (net.groupAutoSide₁ S) (net.groupAutoSide₂ S) =
      Matrix.reindex (sigmaPartitionEquiv S X) (sigmaPartitionEquiv S X)
        net.closedLoopMatrix := by
  have hA := congrArg LTISystem.A (interconnectTwo_groupSide_eq net.toOpen S hwp)
  ext a b; simpa [interconnectAutoMatrix_def, interconnectTwo_A] using congrFun (congrFun hA a) b

/-- Partition equivalence for open networks. -/
theorem isStrictlyDissipative_closedLoopLTI_iff_groupSide
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)]
    [DecidableRel net.undirectedGraph.Adj] [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] [∀ i, Fintype (D_ext i)] [∀ i, Fintype (Z_ext i)]
    (hwp : net.IsWellPosed) (s_ext : ∀ i, QuadraticSupply (D_ext i) (Z_ext i))
    (P : ∀ i, Matrix (X i) (X i) ℝ) :
    net.closedLoopLTI.IsStrictlyDissipative (net.totalExtSupply s_ext) (Matrix.blockDiagonal' P) ↔
      (interconnectTwo (net.groupSide₁ S) (net.groupSide₂ S)).IsStrictlyDissipative
        ((QuadraticSupply.sigmaDirectSum fun i : {i // i ∈ S} ↦ s_ext i.1).directSum
          (QuadraticSupply.sigmaDirectSum fun i : {i // i ∉ S} ↦ s_ext i.1))
        (Matrix.fromBlocks (Matrix.blockDiagonal' fun i : {i // i ∈ S} ↦ P i.1) 0
          0 (Matrix.blockDiagonal' fun i : {i // i ∉ S} ↦ P i.1)) := by
  rw [OpenDynamicalNetwork.totalExtSupply_def, interconnectTwo_groupSide_eq net S hwp,
    ← QuadraticSupply.reindex_sigmaDirectSum_sigmaPartitionEquiv S s_ext,
    ← reindex_blockDiagonal'_sigmaPartitionEquiv S P,
    net.closedLoopLTI.isStrictlyDissipative_reindex_iff]

/-- Partition equivalence for autonomous networks. -/
theorem admitsAdditiveLyapunovWith_iff_groupAutoSide (net : DynamicalNetwork Ω X W)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)]
    [DecidableRel net.undirectedGraph.Adj] [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] (hwp : net.IsWellPosed) (P : ∀ i, Matrix (X i) (X i) ℝ) :
    net.AdmitsAdditiveLyapunovWith P ↔
      AdmitsQuadraticLyapunov
        (interconnectAutoMatrix (net.groupAutoSide₁ S) (net.groupAutoSide₂ S))
        (Matrix.fromBlocks (Matrix.blockDiagonal' fun i : {i // i ∈ S} ↦ P i.1) 0
          0 (Matrix.blockDiagonal' fun i : {i // i ∉ S} ↦ P i.1)) := by
  rw [DynamicalNetwork.admitsAdditiveLyapunovWith_iff_quadratic,
    interconnectAutoMatrix_groupAutoSide_eq net S hwp,
    ← reindex_blockDiagonal'_sigmaPartitionEquiv S P, admitsQuadraticLyapunov_reindex_iff]

theorem groupSide₁_D_eq_zero (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] (hD : net.HasZeroFeedthrough) : (net.groupSide₁ S).D = 0 := by
  ext a b; simp [Matrix.blockDiagonal'_apply, (net.hasZeroFeedthrough_iff_forall_eq_zero).1 hD]

theorem groupSide₂_D_eq_zero (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] (hD : net.HasZeroFeedthrough) : (net.groupSide₂ S).D = 0 := by
  ext a b; simp [Matrix.blockDiagonal'_apply, (net.hasZeroFeedthrough_iff_forall_eq_zero).1 hD]

theorem groupAutoSide₁_D_eq_zero (net : DynamicalNetwork Ω X W)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] (hD : net.HasZeroFeedthrough) : (net.groupAutoSide₁ S).D = 0 :=
  groupSide₁_D_eq_zero net.toOpen S hD

theorem groupAutoSide₂_D_eq_zero (net : DynamicalNetwork Ω X W)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] (hD : net.HasZeroFeedthrough) : (net.groupAutoSide₂ S).D = 0 :=
  groupSide₂_D_eq_zero net.toOpen S hD

/-! #### 4a. Unique Crossing Edge Specializations -/

/-- When `{u, v}` is the unique cut edge between `S` and `Sᶜ`, `CutPort₂₁ net S ≃ W v u`. -/
def cutPort₂₁UniqueEquiv (net : DynamicalNetwork Ω X W) (S : Set Ω)
    {u v : Ω} (hu : u ∈ S) (hv : v ∉ S) (hadj : net.undirectedGraph.Adj u v)
    (huniq : ∀ a b, net.undirectedGraph.Adj a b → a ∈ S → b ∉ S → a = u ∧ b = v) :
    CutPort₂₁ net S ≃ W v u where
  toFun p :=
    (huniq _ _ p.1.2 p.1.1.1.2 p.1.1.2.2).1 ▸ (huniq _ _ p.1.2 p.1.1.1.2 p.1.1.2.2).2 ▸ p.2
  invFun w := ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩, w⟩
  left_inv := fun ⟨e, w⟩ ↦ by
    rcases huniq e.1.1.1 e.1.2.1 e.2 e.1.1.2 e.1.2.2 with ⟨h1, h2⟩
    have he : e = ⟨(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩ := by ext <;> assumption
    subst he; rfl
  right_inv _ := rfl

@[simp] theorem cutPort₂₁UniqueEquiv_symm_apply (net : DynamicalNetwork Ω X W) (S : Set Ω)
    {u v : Ω} (hu : u ∈ S) (hv : v ∉ S) (hadj : net.undirectedGraph.Adj u v)
    (huniq : ∀ a b, net.undirectedGraph.Adj a b → a ∈ S → b ∉ S → a = u ∧ b = v) (w : W v u) :
    (cutPort₂₁UniqueEquiv net S hu hv hadj huniq).symm w =
      ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩, w⟩ := by rfl

/-- When `{u, v}` is the unique cut edge between `S` and `Sᶜ`, `CutPort₁₂ net S ≃ W u v`. -/
def cutPort₁₂UniqueEquiv (net : DynamicalNetwork Ω X W) (S : Set Ω)
    {u v : Ω} (hu : u ∈ S) (hv : v ∉ S) (hadj : net.undirectedGraph.Adj u v)
    (huniq : ∀ a b, net.undirectedGraph.Adj a b → a ∈ S → b ∉ S → a = u ∧ b = v) :
    CutPort₁₂ net S ≃ W u v where
  toFun p :=
    (huniq _ _ p.1.2 p.1.1.1.2 p.1.1.2.2).1 ▸ (huniq _ _ p.1.2 p.1.1.1.2 p.1.1.2.2).2 ▸ p.2
  invFun w := ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩, w⟩
  left_inv := fun ⟨e, w⟩ ↦ by
    rcases huniq e.1.1.1 e.1.2.1 e.2 e.1.1.2 e.1.2.2 with ⟨h1, h2⟩
    have he : e = ⟨(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩ := by ext <;> assumption
    subst he; rfl
  right_inv _ := rfl

@[simp] theorem cutPort₁₂UniqueEquiv_symm_apply (net : DynamicalNetwork Ω X W) (S : Set Ω)
    {u v : Ω} (hu : u ∈ S) (hv : v ∉ S) (hadj : net.undirectedGraph.Adj u v)
    (huniq : ∀ a b, net.undirectedGraph.Adj a b → a ∈ S → b ∉ S → a = u ∧ b = v) (w : W u v) :
    (cutPort₁₂UniqueEquiv net S hu hv hadj huniq).symm w =
      ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩, w⟩ := by rfl

theorem fullRowRank_groupSide₁_C_of_unique_cut
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i, Fintype (X i)]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    {u v : Ω} (hu : u ∈ S) (hv : v ∉ S) (hadj : net.undirectedGraph.Adj u v)
    (huniq : ∀ a b, net.undirectedGraph.Adj a b → a ∈ S → b ∉ S → a = u ∧ b = v)
    (hC : Function.Surjective (net.C u v).mulVec) :
    Function.Surjective (net.groupSide₁ S).C.mulVec := by
  let e₁₂ := cutPort₁₂UniqueEquiv net.toDynamicalNetwork S hu hv hadj huniq
  intro y; rcases hC (y ∘ e₁₂.symm) with ⟨xu, hxu⟩
  refine ⟨fun p ↦ if h : p.1.1 = u then xu (h ▸ p.2) else 0, ?_⟩
  ext ⟨e, a⟩
  rcases huniq e.1.1.1 e.1.2.1 e.2 e.1.1.2 e.1.2.2 with ⟨h1, h2⟩
  have he : e = ⟨(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩ := by ext <;> assumption
  subst he
  have ha := congrFun hxu a
  simp only [e₁₂, cutPort₁₂UniqueEquiv_symm_apply, Function.comp_apply] at ha
  simp only [OpenDynamicalNetwork.groupSide₁, Matrix.mulVec, dotProduct, Matrix.of_apply,
    ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single_of_mem ⟨u, hu⟩ (Finset.mem_univ _)]
  · simpa [Matrix.mulVec, dotProduct] using ha
  · intro i _ hi; simp [hi]

theorem fullRowRank_groupSide₂_C_of_unique_cut
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i, Fintype (X i)]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    {u v : Ω} (hu : u ∈ S) (hv : v ∉ S) (hadj : net.undirectedGraph.Adj u v)
    (huniq : ∀ a b, net.undirectedGraph.Adj a b → a ∈ S → b ∉ S → a = u ∧ b = v)
    (hC : Function.Surjective (net.C v u).mulVec) :
    Function.Surjective (net.groupSide₂ S).C.mulVec := by
  let e₂₁ := cutPort₂₁UniqueEquiv net.toDynamicalNetwork S hu hv hadj huniq
  intro y; rcases hC (y ∘ e₂₁.symm) with ⟨xv, hxv⟩
  refine ⟨fun p ↦ if h : p.1.1 = v then xv (h ▸ p.2) else 0, ?_⟩
  ext ⟨e, a⟩
  rcases huniq e.1.1.1 e.1.2.1 e.2 e.1.1.2 e.1.2.2 with ⟨h1, h2⟩
  have he : e = ⟨(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩ := by ext <;> assumption
  subst he
  have ha := congrFun hxv a
  simp only [e₂₁, cutPort₂₁UniqueEquiv_symm_apply, Function.comp_apply] at ha
  simp only [OpenDynamicalNetwork.groupSide₂, Matrix.mulVec, dotProduct, Matrix.of_apply,
    ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single_of_mem ⟨v, hv⟩ (Finset.mem_univ _)]
  · simpa [Matrix.mulVec, dotProduct] using ha
  · intro j _ hj; simp [hj]

/-! #### 4b. Induced Open Subnetwork on `S` with Cut Edges Exposed (`induceCut₁`) -/

/-- Cut neighbors in `Sᶜ` adjacent to a vertex `i ∈ S`. -/
abbrev CutNbr₁ (net : DynamicalNetwork Ω X W) (S : Set Ω) (i : {i // i ∈ S}) :=
  {j : {j // j ∉ S} // net.undirectedGraph.Adj i.1 j.1}

/-- Induced open dynamical network on `{i // i ∈ S}` with cut edges exposed as exogenous ports. -/
def OpenDynamicalNetwork.induceCut₁ (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [DecidableEq Ω] :
    OpenDynamicalNetwork {i // i ∈ S} (fun i ↦ X i.1) (fun i k ↦ W i.1 k.1)
      (fun i ↦ (Σ j : CutNbr₁ net.toDynamicalNetwork S i, W j.1.1 i.1) ⊕ D_ext i.1)
      (fun i ↦ (Σ j : CutNbr₁ net.toDynamicalNetwork S i, W i.1 j.1.1) ⊕ Z_ext i.1) :=
  { net.toDynamicalNetwork.induce S with
    E_ext := fun i ↦
      Matrix.fromCols (Matrix.of fun a ⟨j, b⟩ ↦ net.B i.1 j.1.1 a b) (net.E_ext i.1)
    F_ext := fun i ↦
      Matrix.fromRows (Matrix.of fun ⟨j, a⟩ b ↦ net.C i.1 j.1.1 a b) (net.F_ext i.1)
    L_ext := fun i ↦ Matrix.fromBlocks
      (Matrix.blockDiagonal' fun j : CutNbr₁ net.toDynamicalNetwork S i ↦ net.D i.1 j.1.1) 0
      0 (net.L_ext i.1) }

@[simp] theorem OpenDynamicalNetwork.induceCut₁_toDynamicalNetwork
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω) [DecidableEq Ω] :
    (net.induceCut₁ S).toDynamicalNetwork = net.toDynamicalNetwork.induce S := by rfl

@[simp] theorem OpenDynamicalNetwork.induceCut₁_E_ext
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω) [DecidableEq Ω]
    (i : {i // i ∈ S}) :
    (net.induceCut₁ S).E_ext i =
      Matrix.fromCols (Matrix.of fun a ⟨j, b⟩ ↦ net.B i.1 j.1.1 a b) (net.E_ext i.1) := by rfl

@[simp] theorem OpenDynamicalNetwork.induceCut₁_F_ext
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω) [DecidableEq Ω]
    (i : {i // i ∈ S}) :
    (net.induceCut₁ S).F_ext i =
      Matrix.fromRows (Matrix.of fun ⟨j, a⟩ b ↦ net.C i.1 j.1.1 a b) (net.F_ext i.1) := by rfl

@[simp] theorem OpenDynamicalNetwork.induceCut₁_L_ext
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω) [DecidableEq Ω]
    (i : {i // i ∈ S}) :
    (net.induceCut₁ S).L_ext i = Matrix.fromBlocks
      (Matrix.blockDiagonal' fun j : CutNbr₁ net.toDynamicalNetwork S i ↦ net.D i.1 j.1.1) 0
      0 (net.L_ext i.1) := by rfl

theorem OpenDynamicalNetwork.induceCut₁_undirectedGraph_adj
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω) [DecidableEq Ω]
    (a b : {i // i ∈ S}) :
    (net.induceCut₁ S).undirectedGraph.Adj a b ↔ net.undirectedGraph.Adj a.1 b.1 := by
  simp

/-- Decidable adjacency instance for the cut-exposed induced network `net.induceCut₁ S`. -/
local instance instDecidableRelInduceCut₁Adj
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω) [DecidableEq Ω]
    [DecidableRel net.undirectedGraph.Adj] :
    DecidableRel (net.induceCut₁ S).undirectedGraph.Adj :=
  fun a b ↦ decidable_of_iff (net.undirectedGraph.Adj a.1 b.1)
    (net.induceCut₁_undirectedGraph_adj S a b).symm

/-- Graph isomorphism `(net.induceCut₁ S).undirectedGraph ≃g net.undirectedGraph.induce S`. -/
def OpenDynamicalNetwork.induceCut₁GraphIso (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [DecidableEq Ω] :
    (net.induceCut₁ S).undirectedGraph ≃g net.undirectedGraph.induce S :=
  ⟨Equiv.refl _, fun {a b} ↦ (net.induceCut₁_undirectedGraph_adj S a b).symm⟩

theorem OpenDynamicalNetwork.induceCut₁_isAcyclic
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω) [DecidableEq Ω]
    (hacyc : net.undirectedGraph.IsAcyclic) : (net.induceCut₁ S).undirectedGraph.IsAcyclic :=
  (net.induceCut₁GraphIso S).isAcyclic_iff.2 (hacyc.induce S)

theorem OpenDynamicalNetwork.induceCut₁_isWellPosed
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω) [DecidableEq Ω]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)] (hwp : net.IsWellPosed) :
    (net.induceCut₁ S).IsWellPosed :=
  net.toDynamicalNetwork.induce_isWellPosed S hwp

theorem OpenDynamicalNetwork.induceCut₁_hasFullRowRankC
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω) [DecidableEq Ω]
    [∀ i, Fintype (X i)] (hC : net.HasFullRowRankC) :
    (net.induceCut₁ S).HasFullRowRankC :=
  (DynamicalNetwork.hasFullRowRankC_iff _).2 fun i k hadj ↦
    (DynamicalNetwork.hasFullRowRankC_iff _).1 hC i.1 k.1
      ((net.induceCut₁_undirectedGraph_adj S i k).1 hadj)

theorem OpenDynamicalNetwork.induceCut₁_hasZeroFeedthrough
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω) [DecidableEq Ω]
    (hD : net.HasZeroFeedthrough) : (net.induceCut₁ S).HasZeroFeedthrough :=
  (DynamicalNetwork.hasZeroFeedthrough_iff _).2 fun i k hadj ↦
    (DynamicalNetwork.hasZeroFeedthrough_iff _).1 hD i.1 k.1
      ((net.induceCut₁_undirectedGraph_adj S i k).1 hadj)

theorem OpenDynamicalNetwork.induceCut₁_L_ext_eq_zero
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω) [DecidableEq Ω]
    (hD : net.HasZeroFeedthrough) (hL : ∀ i, net.L_ext i = 0) (i : {i // i ∈ S}) :
    (net.induceCut₁ S).L_ext i = 0 := by
  ext (⟨j, a⟩ | a) (⟨k, b⟩ | b) <;>
    simp [Matrix.blockDiagonal'_apply, (net.hasZeroFeedthrough_iff_forall_eq_zero).1 hD, hL]

/-- Reindex `CutPort₂₁ net S` as `Σ i : {i // i ∈ S}, Σ j : CutNbr₁ net S i, W j.1.1 i.1`. -/
def cutPort₂₁SigmaEquiv (net : DynamicalNetwork Ω X W) (S : Set Ω) :
    CutPort₂₁ net S ≃ Σ i : {i // i ∈ S}, Σ j : CutNbr₁ net S i, W j.1.1 i.1 :=
  ⟨fun p ↦ ⟨p.1.1.1, ⟨p.1.1.2, p.1.2⟩, p.2⟩, fun q ↦ ⟨⟨(q.1, q.2.1.1), q.2.1.2⟩, q.2.2⟩,
   fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩, _⟩ ↦ rfl⟩

@[simp] theorem cutPort₂₁SigmaEquiv_apply (net : DynamicalNetwork Ω X W) (S : Set Ω)
    (e : CutEdge net S) (b : W e.1.2.1 e.1.1.1) :
    cutPort₂₁SigmaEquiv net S ⟨e, b⟩ = ⟨e.1.1, ⟨e.1.2, e.2⟩, b⟩ := by rfl

@[simp] theorem cutPort₂₁SigmaEquiv_symm_apply (net : DynamicalNetwork Ω X W) (S : Set Ω)
    (i : {i // i ∈ S}) (j : CutNbr₁ net S i) (b : W j.1.1 i.1) :
    (cutPort₂₁SigmaEquiv net S).symm ⟨i, j, b⟩ = ⟨⟨(i, j.1), j.2⟩, b⟩ := by rfl

/-- Reindex `CutPort₁₂ net S` as `Σ i : {i // i ∈ S}, Σ j : CutNbr₁ net S i, W i.1 j.1.1`. -/
def cutPort₁₂SigmaEquiv (net : DynamicalNetwork Ω X W) (S : Set Ω) :
    CutPort₁₂ net S ≃ Σ i : {i // i ∈ S}, Σ j : CutNbr₁ net S i, W i.1 j.1.1 :=
  ⟨fun p ↦ ⟨p.1.1.1, ⟨p.1.1.2, p.1.2⟩, p.2⟩, fun q ↦ ⟨⟨(q.1, q.2.1.1), q.2.1.2⟩, q.2.2⟩,
   fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩, _⟩ ↦ rfl⟩

@[simp] theorem cutPort₁₂SigmaEquiv_apply (net : DynamicalNetwork Ω X W) (S : Set Ω)
    (e : CutEdge net S) (a : W e.1.1.1 e.1.2.1) :
    cutPort₁₂SigmaEquiv net S ⟨e, a⟩ = ⟨e.1.1, ⟨e.1.2, e.2⟩, a⟩ := by rfl

@[simp] theorem cutPort₁₂SigmaEquiv_symm_apply (net : DynamicalNetwork Ω X W) (S : Set Ω)
    (i : {i // i ∈ S}) (j : CutNbr₁ net S i) (a : W i.1 j.1.1) :
    (cutPort₁₂SigmaEquiv net S).symm ⟨i, j, a⟩ = ⟨⟨(i, j.1), j.2⟩, a⟩ := by rfl

/-- Closed-loop `LTISystem` of `net.induceCut₁ S` reindexed to
`(net.groupSide₁ S).toLTISystem`. -/
theorem induceCut₁_closedLoopLTI_reindex_eq
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)] :
    (net.induceCut₁ S).closedLoopLTI.reindex (Equiv.refl (Σ i : {i // i ∈ S}, X i.1))
        ((sigmaSumEquiv _ (fun i : {i // i ∈ S} ↦ D_ext i.1)).trans
          ((cutPort₂₁SigmaEquiv net.toDynamicalNetwork S).symm.sumCongr (Equiv.refl _)))
        ((sigmaSumEquiv _ (fun i : {i // i ∈ S} ↦ Z_ext i.1)).trans
          ((cutPort₁₂SigmaEquiv net.toDynamicalNetwork S).symm.sumCongr (Equiv.refl _))) =
      (net.groupSide₁ S).toLTISystem := by
  let e_d := (sigmaSumEquiv _ (fun i : {i // i ∈ S} ↦ D_ext i.1)).trans
    ((cutPort₂₁SigmaEquiv net.toDynamicalNetwork S).symm.sumCongr (Equiv.refl _))
  let e_z := (sigmaSumEquiv _ (fun i : {i // i ∈ S} ↦ Z_ext i.1)).trans
    ((cutPort₁₂SigmaEquiv net.toDynamicalNetwork S).symm.sumCongr (Equiv.refl _))
  have hd_inl (e : CutEdge net.toDynamicalNetwork S) (b : W e.1.2.1 e.1.1.1) :
      e_d.symm (.inl ⟨e, b⟩) = ⟨e.1.1, .inl ⟨⟨e.1.2, e.2⟩, b⟩⟩ := by simp [e_d]
  have hd_inr (k : {i // i ∈ S}) (b : D_ext k.1) :
      e_d.symm (.inr ⟨k, b⟩) = ⟨k, .inr b⟩ := by simp [e_d]
  have hz_inl (e : CutEdge net.toDynamicalNetwork S) (a : W e.1.1.1 e.1.2.1) :
      e_z.symm (.inl ⟨e, a⟩) = ⟨e.1.1, .inl ⟨⟨e.1.2, e.2⟩, a⟩⟩ := by simp [e_z]
  have hz_inr (i : {i // i ∈ S}) (a : Z_ext i.1) :
      e_z.symm (.inr ⟨i, a⟩) = ⟨i, .inr a⟩ := by simp [e_z]
  change (net.induceCut₁ S).closedLoopLTI.reindex (Equiv.refl _) e_d e_z = _
  ext a b
  · rcases a with ⟨i, a⟩; rcases b with ⟨k, b⟩
    simp [Matrix.reindex_apply]
  · rcases a with ⟨i, a⟩; rcases b with ⟨e, b⟩ | ⟨k, b⟩
    · by_cases h : i = e.1.1
      · subst h; simp [Matrix.reindex_apply, hd_inl, Matrix.blockDiagonal'_apply]
      · simp [Matrix.reindex_apply, hd_inl, Matrix.blockDiagonal'_apply, h]
    · by_cases h : i = k
      · subst h; simp [Matrix.reindex_apply, hd_inr, Matrix.blockDiagonal'_apply]
      · simp [Matrix.reindex_apply, hd_inr, Matrix.blockDiagonal'_apply, h]
  · rcases a with ⟨e, a⟩ | ⟨i, a⟩ <;> rcases b with ⟨k, b⟩
    · by_cases h : k = e.1.1
      · subst h; simp [Matrix.reindex_apply, hz_inl, Matrix.blockDiagonal'_apply]
      · simp [Matrix.reindex_apply, hz_inl, Matrix.blockDiagonal'_apply, h, Ne.symm h]
    · by_cases h : i = k
      · subst h; simp [Matrix.reindex_apply, hz_inr, Matrix.blockDiagonal'_apply]
      · simp [Matrix.reindex_apply, hz_inr, Matrix.blockDiagonal'_apply, h]
  · rcases a with ⟨⟨⟨i₁, j₁⟩, adj₁⟩, a⟩ | ⟨i, a⟩ <;>
      rcases b with ⟨⟨⟨i₂, j₂⟩, adj₂⟩, b⟩ | ⟨k, b⟩
    · by_cases hi : i₁ = i₂
      · subst hi; by_cases hj : j₁ = j₂
        · subst hj
          simp [Matrix.reindex_apply, hz_inl, hd_inl, Matrix.blockDiagonal'_apply]
        · have hj' : (⟨j₁, adj₁⟩ : CutNbr₁ net.toDynamicalNetwork S i₁) ≠ ⟨j₂, adj₂⟩ :=
            fun h ↦ hj (congrArg Subtype.val h)
          have he' :
              (⟨(i₁, j₁), adj₁⟩ : CutEdge net.toDynamicalNetwork S) ≠ ⟨(i₁, j₂), adj₂⟩ :=
            fun h ↦ hj (congrArg (fun z ↦ z.1.2) h)
          simp [Matrix.reindex_apply, hz_inl, hd_inl, Matrix.blockDiagonal'_apply, hj', he']
      · have he' : (⟨(i₁, j₁), adj₁⟩ : CutEdge net.toDynamicalNetwork S) ≠ ⟨(i₂, j₂), adj₂⟩ :=
          fun h ↦ hi (congrArg (fun z ↦ z.1.1) h)
        simp [Matrix.reindex_apply, hz_inl, hd_inl, Matrix.blockDiagonal'_apply, hi, he']
    · by_cases h : i₁ = k
      · subst h; simp [Matrix.reindex_apply, hz_inl, hd_inr, Matrix.blockDiagonal'_apply]
      · simp [Matrix.reindex_apply, hz_inl, hd_inr, Matrix.blockDiagonal'_apply, h]
    · by_cases h : i = i₂
      · subst h; simp [Matrix.reindex_apply, hz_inr, hd_inl, Matrix.blockDiagonal'_apply]
      · simp [Matrix.reindex_apply, hz_inr, hd_inl, Matrix.blockDiagonal'_apply, h]
    · by_cases h : i = k
      · subst h; simp [Matrix.reindex_apply, hz_inr, hd_inr, Matrix.blockDiagonal'_apply]
      · simp [Matrix.reindex_apply, hz_inr, hd_inr, Matrix.blockDiagonal'_apply, h]

/-- Node-level dissipativity in `net.induceCut₁ S` lifts back to node-level dissipativity in
`net`. -/
theorem nodeOpenLTI_strictlyDissipative_of_induceCut₁
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [DecidableRel net.undirectedGraph.Adj]
    [∀ i, Fintype (X i)] [∀ a b, Fintype (W a b)]
    [∀ i, Fintype (D_ext i)] [∀ i, Fintype (Z_ext i)]
    (s : ∀ a b, QuadraticSupply (W b a) (W a b))
    (s_ext : ∀ k, QuadraticSupply (D_ext k) (Z_ext k))
    (P : ∀ i : {i // i ∈ S}, Matrix (X i.1) (X i.1) ℝ) (i : {i // i ∈ S})
    (hdiss : ((net.induceCut₁ S).nodeOpenLTI i).IsStrictlyDissipative
      ((net.induceCut₁ S).nodeOpenSupply i (fun a b ↦ s a.1 b.1)
        (fun k ↦ (QuadraticSupply.sigmaDirectSum fun j : CutNbr₁ net.toDynamicalNetwork S k ↦
          s k.1 j.1.1).directSum (s_ext k.1))) (P i)) :
    (net.nodeOpenLTI i.1).IsStrictlyDissipative (net.nodeOpenSupply i.1 s s_ext) (P i) := by
  rw [OpenDynamicalNetwork.isStrictlyDissipative_nodeOpenLTI_iff (net := net.induceCut₁ S)]
    at hdiss
  rw [OpenDynamicalNetwork.isStrictlyDissipative_nodeOpenLTI_iff (net := net)]
  classical
  refine ⟨hdiss.1, fun x v d hne ↦ ?_⟩
  let v_in : ∀ j : {j // (net.induceCut₁ S).undirectedGraph.Adj i j}, W j.1.1 i.1 → ℝ :=
    fun j ↦ v ⟨j.1.1, (net.induceCut₁_undirectedGraph_adj S i j.1).1 j.2⟩
  let v_cut : (Σ j : CutNbr₁ net.toDynamicalNetwork S i, W j.1.1 i.1) → ℝ :=
    fun p ↦ v ⟨p.1.1.1, p.1.2⟩ p.2
  have hne' : x ≠ 0 ∨ (∃ j, v_in j ≠ 0) ∨ Sum.elim v_cut d ≠ 0 := by
    rcases hne with hx | ⟨j, hj⟩ | hd
    · exact Or.inl hx
    · exact if hjS : j.1 ∈ S then
        Or.inr (Or.inl ⟨⟨⟨j.1, hjS⟩, (net.induceCut₁_undirectedGraph_adj S i ⟨j.1, hjS⟩).2 j.2⟩,
          hj⟩)
      else Or.inr (Or.inr fun h0 ↦ hj (by
        ext a; simpa [v_cut] using congrFun h0 (.inl ⟨⟨⟨j.1, hjS⟩, j.2⟩, a⟩)))
    · exact Or.inr (Or.inr fun h0 ↦ hd (by ext a; simpa using congrFun h0 (.inr a)))
  have hlt := hdiss.2 x v_in (Sum.elim v_cut d) hne'
  have hsplit (g : {j // net.undirectedGraph.Adj i.1 j} → ℝ) :
      (∑ j, g j) =
        (∑ j : {j // (net.induceCut₁ S).undirectedGraph.Adj i j},
          g ⟨j.1.1, (net.induceCut₁_undirectedGraph_adj S i j.1).1 j.2⟩) +
        (∑ j : CutNbr₁ net.toDynamicalNetwork S i, g ⟨j.1.1, j.2⟩) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : {j // net.undirectedGraph.Adj i.1 j} ↦ j.1 ∈ S)]
    refine congrArg₂ (· + ·)
      (Finset.sum_bij
        (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.1 hj).2⟩,
          (net.induceCut₁_undirectedGraph_adj S i ⟨j.1, (Finset.mem_filter.1 hj).2⟩).2 j.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h))
        (fun j _ ↦ ⟨⟨j.1.1, (net.induceCut₁_undirectedGraph_adj S i j.1).1 j.2⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, j.1.2⟩, by ext; rfl⟩)
        (fun _ _ ↦ rfl))
      (Finset.sum_bij (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.1 hj).2⟩, j.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h))
        (fun j _ ↦ ⟨⟨j.1.1, j.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.1.2⟩, by ext; rfl⟩)
        (fun _ _ ↦ rfl))
  have hB : (∑ j : {j // (net.induceCut₁ S).undirectedGraph.Adj i j},
        (net.induceCut₁ S).B i j.1 *ᵥ v_in j) + (net.induceCut₁ S).E_ext i *ᵥ Sum.elim v_cut d =
      (∑ j : {j // net.undirectedGraph.Adj i.1 j}, net.B i.1 j.1 *ᵥ v j) +
        net.E_ext i.1 *ᵥ d := by
    ext a
    simp only [OpenDynamicalNetwork.induceCut₁, DynamicalNetwork.induce, Pi.add_apply,
      Finset.sum_apply, Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [← add_assoc]; congr 1
    exact (hsplit fun j ↦ ∑ b : W j.1 i.1, net.B i.1 j.1 a b * v j b).symm
  have hFL : (net.induceCut₁ S).F_ext i *ᵥ x + (net.induceCut₁ S).L_ext i *ᵥ Sum.elim v_cut d =
      Sum.elim (fun p : Σ j : CutNbr₁ net.toDynamicalNetwork S i, W i.1 j.1.1 ↦
        (net.C i.1 p.1.1.1 *ᵥ x + net.D i.1 p.1.1.1 *ᵥ (fun a ↦ v_cut ⟨p.1, a⟩)) p.2)
        (net.F_ext i.1 *ᵥ x + net.L_ext i.1 *ᵥ d) := by
    ext (⟨j, a⟩ | a) <;> simp [OpenDynamicalNetwork.induceCut₁, Matrix.fromRows_mulVec,
      Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
      Matrix.blockDiagonal'_apply]
  have hRHS : (∑ j : {j // (net.induceCut₁ S).undirectedGraph.Adj i j},
        (s i.1 j.1.1).eval (v_in j) ((net.induceCut₁ S).C i j.1 *ᵥ x +
          (net.induceCut₁ S).D i j.1 *ᵥ v_in j)) +
      ((QuadraticSupply.sigmaDirectSum fun j : CutNbr₁ net.toDynamicalNetwork S i ↦
          s i.1 j.1.1).directSum (s_ext i.1)).eval (Sum.elim v_cut d)
        ((net.induceCut₁ S).F_ext i *ᵥ x + (net.induceCut₁ S).L_ext i *ᵥ Sum.elim v_cut d) =
      (∑ j : {j // net.undirectedGraph.Adj i.1 j},
        (s i.1 j.1).eval (v j) (net.C i.1 j.1 *ᵥ x + net.D i.1 j.1 *ᵥ v j)) +
      (s_ext i.1).eval d (net.F_ext i.1 *ᵥ x + net.L_ext i.1 *ᵥ d) := by
    rw [hFL, QuadraticSupply.directSum_eval, QuadraticSupply.sigmaDirectSum_eval, ← add_assoc]
    congr 1
    exact (hsplit fun j ↦
      (s i.1 j.1).eval (v j) (net.C i.1 j.1 *ᵥ x + net.D i.1 j.1 *ᵥ v j)).symm
  rw [add_assoc ((net.induceCut₁ S).A i *ᵥ x), hB, hRHS] at hlt
  dsimp only [OpenDynamicalNetwork.induceCut₁, DynamicalNetwork.induce] at hlt
  rwa [← add_assoc] at hlt

/-- When `{u, v}` is the unique cut edge between `S` and `Sᶜ`, strict dissipativity of
`(net.groupSide₁ S).toLTISystem` transfers to `(net.induceCut₁ S).closedLoopLTI`. -/
theorem induceCut₁_closedLoopLTI_strictlyDissipative_of_unique_cut
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [DecidableRel net.undirectedGraph.Adj]
    [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    [∀ i, Fintype (D_ext i)] [∀ i, Fintype (Z_ext i)]
    {u v : Ω} (hu : u ∈ S) (hv : v ∉ S) (hadj : net.undirectedGraph.Adj u v)
    (huniq : ∀ a b, net.undirectedGraph.Adj a b → a ∈ S → b ∉ S → a = u ∧ b = v)
    (s_uv : QuadraticSupply (W v u) (W u v)) (s_ext : ∀ i, QuadraticSupply (D_ext i) (Z_ext i))
    (P : ∀ i, Matrix (X i) (X i) ℝ)
    (hdiss : (net.groupSide₁ S).toLTISystem.IsStrictlyDissipative
      ((s_uv.reindex
        (cutPort₂₁UniqueEquiv net.toDynamicalNetwork S hu hv hadj huniq).symm
        (cutPort₁₂UniqueEquiv net.toDynamicalNetwork S hu hv hadj huniq).symm).directSum
        (QuadraticSupply.sigmaDirectSum fun i : {i // i ∈ S} ↦ s_ext i.1))
      (Matrix.blockDiagonal' fun i : {i // i ∈ S} ↦ P i.1)) :
    let s_cut : ∀ a b, QuadraticSupply (W b a) (W a b) := fun a b ↦
      if ha : a = u then if hb : b = v then ha ▸ hb ▸ s_uv else QuadraticSupply.zero
      else QuadraticSupply.zero
    (net.induceCut₁ S).closedLoopLTI.IsStrictlyDissipative
      ((net.induceCut₁ S).totalExtSupply fun k ↦
        (QuadraticSupply.sigmaDirectSum fun j : CutNbr₁ net.toDynamicalNetwork S k ↦
          s_cut k.1 j.1.1).directSum (s_ext k.1))
      (Matrix.blockDiagonal' fun i : {i // i ∈ S} ↦ P i.1) := by
  intro s_cut
  let e_x := Equiv.refl (Σ i : {i // i ∈ S}, X i.1)
  let e_d := (sigmaSumEquiv _ (fun i : {i // i ∈ S} ↦ D_ext i.1)).trans
    ((cutPort₂₁SigmaEquiv net.toDynamicalNetwork S).symm.sumCongr (Equiv.refl _))
  let e_z := (sigmaSumEquiv _ (fun i : {i // i ∈ S} ↦ Z_ext i.1)).trans
    ((cutPort₁₂SigmaEquiv net.toDynamicalNetwork S).symm.sumCongr (Equiv.refl _))
  rw [← (net.induceCut₁ S).closedLoopLTI.isStrictlyDissipative_reindex_iff e_x e_d e_z,
    induceCut₁_closedLoopLTI_reindex_eq]
  have hP : Matrix.reindex e_x e_x (Matrix.blockDiagonal' fun i : {i // i ∈ S} ↦ P i.1) =
      Matrix.blockDiagonal' fun i : {i // i ∈ S} ↦ P i.1 := by
    ext a b; simp [e_x, Matrix.reindex_apply]
  have hsup : ((net.induceCut₁ S).totalExtSupply fun k ↦
        (QuadraticSupply.sigmaDirectSum fun j : CutNbr₁ net.toDynamicalNetwork S k ↦
          s_cut k.1 j.1.1).directSum (s_ext k.1)).reindex e_d e_z =
      (s_uv.reindex (cutPort₂₁UniqueEquiv net.toDynamicalNetwork S hu hv hadj huniq).symm
        (cutPort₁₂UniqueEquiv net.toDynamicalNetwork S hu hv hadj huniq).symm).directSum
        (QuadraticSupply.sigmaDirectSum fun i : {i // i ∈ S} ↦ s_ext i.1) := by
    apply QuadraticSupply.ext_of_eval; intro d z
    simp only [QuadraticSupply.reindex_eval, OpenDynamicalNetwork.totalExtSupply_eval,
      QuadraticSupply.directSum_eval_general, QuadraticSupply.sigmaDirectSum_eval,
      Finset.sum_add_distrib, Function.comp_def]
    congr 1
    · rw [Finset.sum_eq_single_of_mem ⟨u, hu⟩ (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem ⟨⟨v, hv⟩, hadj⟩ (Finset.mem_univ _)]
        · have hsc : s_cut u v = s_uv := by simp [s_cut]
          rw [hsc]; simp [e_d, e_z]
        · exact fun j _ hj ↦
            absurd (Subtype.ext (Subtype.ext (huniq u j.1.1 j.2 hu j.1.2).2)) hj
      · exact fun k _ hk ↦ Finset.sum_eq_zero fun j _ ↦
          absurd (Subtype.ext (huniq k.1 j.1.1 j.2 k.2 j.1.2).1) hk
    · refine Finset.sum_congr rfl fun k _ ↦ by simp [e_d, e_z]
  rwa [hP, hsup]

/-! #### 4c. Singleton Partition Equivalence -/

/-- For a singleton partition `S = {i}`, `groupAutoSide₁ {i}` is equivalent to `net.nodeLTI i`. -/
theorem groupAutoSide₁_singleton_equiv_nodeLTI (net : DynamicalNetwork Ω X W)
    [Fintype Ω] [DecidableEq Ω] [∀ a b, Fintype (W a b)] [∀ a b, DecidableEq (W a b)] (i : Ω) :
    let e_x : (Σ k : {k // k ∈ ({i} : Set Ω)}, X k.1) ≃ X i :=
      ⟨fun p ↦ Set.mem_singleton_iff.1 p.1.2 ▸ p.2, fun x ↦ ⟨⟨i, Set.mem_singleton i⟩, x⟩,
        fun ⟨⟨_, hk⟩, _⟩ ↦ by cases Set.mem_singleton_iff.1 hk; rfl, fun _ ↦ rfl⟩
    let e_v : CutPort₂₁ net {i} ≃ Σ j : {j // net.undirectedGraph.Adj i j}, W j.1 i :=
      ⟨fun ⟨⟨⟨⟨_, hk⟩, ⟨j, _⟩⟩, hadj⟩, w⟩ ↦
          ⟨⟨j, Set.mem_singleton_iff.1 hk ▸ hadj⟩, Set.mem_singleton_iff.1 hk ▸ w⟩,
        fun q ↦ ⟨⟨(⟨i, Set.mem_singleton i⟩, ⟨q.1.1, (net.undirectedGraph.ne_of_adj q.1.2).symm⟩),
          q.1.2⟩, q.2⟩,
        fun ⟨⟨⟨⟨_, hk⟩, ⟨_, _⟩⟩, _⟩, _⟩ ↦ by cases Set.mem_singleton_iff.1 hk; rfl,
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
    let e_w : CutPort₁₂ net {i} ≃ Σ j : {j // net.undirectedGraph.Adj i j}, W i j.1 :=
      ⟨fun ⟨⟨⟨⟨_, hk⟩, ⟨j, _⟩⟩, hadj⟩, w⟩ ↦
          ⟨⟨j, Set.mem_singleton_iff.1 hk ▸ hadj⟩, Set.mem_singleton_iff.1 hk ▸ w⟩,
        fun q ↦ ⟨⟨(⟨i, Set.mem_singleton i⟩, ⟨q.1.1, (net.undirectedGraph.ne_of_adj q.1.2).symm⟩),
          q.1.2⟩, q.2⟩,
        fun ⟨⟨⟨⟨_, hk⟩, ⟨_, _⟩⟩, _⟩, _⟩ ↦ by cases Set.mem_singleton_iff.1 hk; rfl,
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
    (net.groupAutoSide₁ {i}).reindex e_x e_v e_w = net.nodeLTI i := by
  intro e_x e_v e_w
  have hBi : net.B i i = 0 := by
    have := net.isEmpty_of_not_adj (net.undirectedGraph.loopless.irrefl i)
    ext r c; exact IsEmpty.elim inferInstance c
  ext a b
  · dsimp only [e_x, Equiv.coe_fn_symm_mk]
    simp [Matrix.reindex_apply, DynamicalNetwork.closedLoopMatrix_def,
      Matrix.blockDiagonal'_apply, hBi]
  · rcases b with ⟨⟨j, hadj⟩, b⟩
    simp [Matrix.reindex_apply, e_x, e_v]
  · rcases a with ⟨⟨j, hadj⟩, a⟩
    simp [Matrix.reindex_apply, e_x, e_w]
  · rcases a with ⟨⟨j, hadj⟩, a⟩; rcases b with ⟨⟨k, hadj'⟩, b⟩
    simp only [LTISystem.reindex_D, DynamicalNetwork.groupAutoSide₁_D,
      OpenDynamicalNetwork.groupSide₁_D, DynamicalNetwork.nodeLTI_D_def, Matrix.reindex_apply,
      Matrix.submatrix_apply, e_v, e_w, Equiv.coe_fn_symm_mk, Matrix.blockDiagonal'_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Subtype.ext_iff]

/-! #### 4d. Cut Link-Gain Scaling, Edge Removal & Node Removal -/

/-- Uncoupled 2-way partition LTI system with exposed cut ports `(v_A, v_B)` and `(w_A, w_B)`. -/
noncomputable def DynamicalNetwork.uncoupledCutLTI (net : DynamicalNetwork Ω X W)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    LTISystem ((Σ i : {i // i ∈ S}, X i.1) ⊕ (Σ j : {j // j ∉ S}, X j.1))
      (CutPort₂₁ net S ⊕ CutPort₁₂ net S) (CutPort₁₂ net S ⊕ CutPort₂₁ net S) :=
  ⟨Matrix.fromBlocks (net.groupAutoSide₁ S).A 0 0 (net.groupAutoSide₂ S).A,
   Matrix.fromBlocks (net.groupAutoSide₁ S).B 0 0 (net.groupAutoSide₂ S).B,
   Matrix.fromBlocks (net.groupAutoSide₁ S).C 0 0 (net.groupAutoSide₂ S).C,
   Matrix.fromBlocks (net.groupAutoSide₁ S).D 0 0 (net.groupAutoSide₂ S).D⟩

@[simp] theorem DynamicalNetwork.uncoupledCutLTI_A (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.uncoupledCutLTI S).A =
      Matrix.fromBlocks (net.groupAutoSide₁ S).A 0 0 (net.groupAutoSide₂ S).A := by rfl

@[simp] theorem DynamicalNetwork.uncoupledCutLTI_B (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.uncoupledCutLTI S).B =
      Matrix.fromBlocks (net.groupAutoSide₁ S).B 0 0 (net.groupAutoSide₂ S).B := by rfl

@[simp] theorem DynamicalNetwork.uncoupledCutLTI_C (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.uncoupledCutLTI S).C =
      Matrix.fromBlocks (net.groupAutoSide₁ S).C 0 0 (net.groupAutoSide₂ S).C := by rfl

@[simp] theorem DynamicalNetwork.uncoupledCutLTI_D (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    (net.uncoupledCutLTI S).D =
      Matrix.fromBlocks (net.groupAutoSide₁ S).D 0 0 (net.groupAutoSide₂ S).D := by rfl

theorem uncoupledCutLTI_D_eq_zero (net : DynamicalNetwork Ω X W)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] (hD : net.HasZeroFeedthrough) :
    (net.uncoupledCutLTI S).D = 0 := by
  rw [DynamicalNetwork.uncoupledCutLTI_D, groupAutoSide₁_D_eq_zero net S hD,
    groupAutoSide₂_D_eq_zero net S hD, Matrix.fromBlocks_zero]

theorem isStrictlyDissipative_uncoupledCutLTI (net : DynamicalNetwork Ω X W)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)]
    [DecidableRel net.undirectedGraph.Adj] [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)]
    {s_A : QuadraticSupply (CutPort₂₁ net S) (CutPort₁₂ net S)}
    {s_B : QuadraticSupply (CutPort₁₂ net S) (CutPort₂₁ net S)}
    {P₁ : Matrix (Σ i : {i // i ∈ S}, X i.1) (Σ i : {i // i ∈ S}, X i.1) ℝ}
    {P₂ : Matrix (Σ j : {j // j ∉ S}, X j.1) (Σ j : {j // j ∉ S}, X j.1) ℝ}
    (h₁ : (net.groupAutoSide₁ S).IsStrictlyDissipative s_A P₁)
    (h₂ : (net.groupAutoSide₂ S).IsStrictlyDissipative s_B P₂) :
    (net.uncoupledCutLTI S).IsStrictlyDissipative (s_A.directSum s_B)
      (Matrix.fromBlocks P₁ 0 0 P₂) := by
  rw [LTISystem.isStrictlyDissipative_iff] at h₁ h₂ ⊢
  refine ⟨?_, fun x v hxv ↦ ?_⟩
  · ext (a | a) (b | b)
    · exact congrFun (congrFun h₁.1.eq a) b
    · rfl
    · rfl
    · exact congrFun (congrFun h₂.1.eq a) b
  · have hv_eq : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by ext (z | z) <;> rfl
    have hquad (y z : (Σ i : {i // i ∈ S}, X i.1) ⊕ (Σ j : {j // j ∉ S}, X j.1) → ℝ) :
        y ⬝ᵥ (Matrix.fromBlocks P₁ 0 0 P₂ *ᵥ z) =
          (y ∘ Sum.inl) ⬝ᵥ (P₁ *ᵥ (z ∘ Sum.inl)) + (y ∘ Sum.inr) ⬝ᵥ (P₂ *ᵥ (z ∘ Sum.inr)) := by
      simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    have hAB : (net.uncoupledCutLTI S).A *ᵥ x + (net.uncoupledCutLTI S).B *ᵥ v =
        Sum.elim ((net.groupAutoSide₁ S).A *ᵥ (x ∘ Sum.inl) +
            (net.groupAutoSide₁ S).B *ᵥ (v ∘ Sum.inl))
          ((net.groupAutoSide₂ S).A *ᵥ (x ∘ Sum.inr) +
            (net.groupAutoSide₂ S).B *ᵥ (v ∘ Sum.inr)) := by
      ext (a | a) <;> simp [Matrix.fromBlocks_mulVec]
    have hCD : (net.uncoupledCutLTI S).C *ᵥ x + (net.uncoupledCutLTI S).D *ᵥ v =
        Sum.elim ((net.groupAutoSide₁ S).C *ᵥ (x ∘ Sum.inl) +
            (net.groupAutoSide₁ S).D *ᵥ (v ∘ Sum.inl))
          ((net.groupAutoSide₂ S).C *ᵥ (x ∘ Sum.inr) +
            (net.groupAutoSide₂ S).D *ᵥ (v ∘ Sum.inr)) := by
      ext (a | a) <;> simp [Matrix.fromBlocks_mulVec]
    rw [hAB, hCD, hquad, ← hv_eq, QuadraticSupply.directSum_eval]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hne : ((x ∘ Sum.inl) ≠ 0 ∨ (v ∘ Sum.inl) ≠ 0) ∨
        ((x ∘ Sum.inr) ≠ 0 ∨ (v ∘ Sum.inr) ≠ 0) := by
      by_contra hall; push Not at hall
      exact hxv.elim
        (fun hx ↦ hx (by
          ext z; cases z with
          | inl z => exact congrFun hall.1.1 z
          | inr z => exact congrFun hall.2.1 z))
        (fun hv ↦ hv (by
          ext z; cases z with
          | inl z => exact congrFun hall.1.2 z
          | inr z => exact congrFun hall.2.2 z))
    rcases hne with hne1 | hne2
    · have hlt := h₁.2 (x ∘ Sum.inl) (v ∘ Sum.inl) hne1
      have hle : 2 * ((x ∘ Sum.inr) ⬝ᵥ (P₂ *ᵥ ((net.groupAutoSide₂ S).A *ᵥ (x ∘ Sum.inr) +
          (net.groupAutoSide₂ S).B *ᵥ (v ∘ Sum.inr)))) ≤ s_B.eval (v ∘ Sum.inr)
            ((net.groupAutoSide₂ S).C *ᵥ (x ∘ Sum.inr) +
              (net.groupAutoSide₂ S).D *ᵥ (v ∘ Sum.inr)) :=
        if h0 : (x ∘ Sum.inr) ≠ 0 ∨ (v ∘ Sum.inr) ≠ 0 then (h₂.2 _ _ h0).le
        else by push Not at h0; simp [h0]
      linarith
    · have hlt := h₂.2 (x ∘ Sum.inr) (v ∘ Sum.inr) hne2
      have hle : 2 * ((x ∘ Sum.inl) ⬝ᵥ (P₁ *ᵥ ((net.groupAutoSide₁ S).A *ᵥ (x ∘ Sum.inl) +
          (net.groupAutoSide₁ S).B *ᵥ (v ∘ Sum.inl)))) ≤ s_A.eval (v ∘ Sum.inl)
            ((net.groupAutoSide₁ S).C *ᵥ (x ∘ Sum.inl) +
              (net.groupAutoSide₁ S).D *ᵥ (v ∘ Sum.inl)) :=
        if h0 : (x ∘ Sum.inl) ≠ 0 ∨ (v ∘ Sum.inl) ≠ 0 then (h₁.2 _ _ h0).le
        else by push Not at h0; simp [h0]
      linarith

/-- Scale all cut-edge interconnection gains between `S` and `Sᶜ` by a scalar `α : ℝ`. -/
def DynamicalNetwork.scaleCut (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [DecidablePred (· ∈ S)] (α : ℝ) : DynamicalNetwork Ω X W where
  E := net.E
  loopless := net.loopless
  empty_of_not_adj := net.empty_of_not_adj
  A := net.A
  B i j := if (i ∈ S ↔ j ∈ S) then net.B i j else α • net.B i j
  C := net.C
  D i j := if (i ∈ S ↔ j ∈ S) then net.D i j else α • net.D i j

@[simp] theorem DynamicalNetwork.scaleCut_E (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [DecidablePred (· ∈ S)] (α : ℝ) (i j : Ω) :
    (net.scaleCut S α).E i j ↔ net.E i j := by rfl

@[simp] theorem DynamicalNetwork.scaleCut_A (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [DecidablePred (· ∈ S)] (α : ℝ) (i : Ω) :
    (net.scaleCut S α).A i = net.A i := by rfl

@[simp] theorem DynamicalNetwork.scaleCut_B (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [DecidablePred (· ∈ S)] (α : ℝ) (i j : Ω) :
    (net.scaleCut S α).B i j = if (i ∈ S ↔ j ∈ S) then net.B i j else α • net.B i j := by rfl

@[simp] theorem DynamicalNetwork.scaleCut_C (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [DecidablePred (· ∈ S)] (α : ℝ) (i j : Ω) :
    (net.scaleCut S α).C i j = net.C i j := by rfl

@[simp] theorem DynamicalNetwork.scaleCut_D (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [DecidablePred (· ∈ S)] (α : ℝ) (i j : Ω) :
    (net.scaleCut S α).D i j = if (i ∈ S ↔ j ∈ S) then net.D i j else α • net.D i j := by rfl

theorem DynamicalNetwork.scaleCut_undirectedGraph_adj (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [DecidablePred (· ∈ S)] (α : ℝ) (i j : Ω) :
    (net.scaleCut S α).undirectedGraph.Adj i j ↔ net.undirectedGraph.Adj i j := by
  simp

/-- Closed-loop state matrix of `net` with cut edges between `S` and `Sᶜ` scaled by `α : ℝ`. -/
noncomputable def DynamicalNetwork.scaleCutMatrix (net : DynamicalNetwork Ω X W)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)] (α : ℝ) :
    Matrix (Σ i, X i) (Σ i, X i) ℝ := (net.scaleCut S α).closedLoopMatrix

theorem DynamicalNetwork.scaleCutMatrix_def (net : DynamicalNetwork Ω X W)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)] (α : ℝ) :
    net.scaleCutMatrix S α = (net.scaleCut S α).closedLoopMatrix := by rfl

theorem DynamicalNetwork.scaleCut_isWellPosed_of_zero_D (net : DynamicalNetwork Ω X W)
    (S : Set Ω) [DecidablePred (· ∈ S)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (hD : net.HasZeroFeedthrough) (α : ℝ) : (net.scaleCut S α).IsWellPosed :=
  IsWellPosed.of_hasZeroFeedthrough _ <|
    (DynamicalNetwork.hasZeroFeedthrough_iff _).2 fun i j hadj ↦ by
      have hDij := (DynamicalNetwork.hasZeroFeedthrough_iff _).1 hD i j
        ((net.scaleCut_undirectedGraph_adj S α i j).1 hadj)
      simp [hDij]

private lemma scaleCut_induce_eq (net : DynamicalNetwork Ω X W) (S : Set Ω)
    [DecidablePred (· ∈ S)] (α : ℝ) :
    (net.scaleCut S α).induce S = net.induce S ∧
      (net.scaleCut S α).induce Sᶜ = net.induce Sᶜ := by
  refine ⟨?_, ?_⟩
  · dsimp only [DynamicalNetwork.induce, DynamicalNetwork.scaleCut]
    congr 1
    · funext i k; simp [i.2, k.2]
    · funext i k; simp [i.2, k.2]
  · dsimp only [DynamicalNetwork.induce, DynamicalNetwork.scaleCut]
    congr 1
    · funext j l; have hj : j.1 ∉ S := j.2; have hl : l.1 ∉ S := l.2; simp [hj, hl]
    · funext j l; have hj : j.1 ∉ S := j.2; have hl : l.1 ∉ S := l.2; simp [hj, hl]

/-- Under zero direct feed-through (`D_{ij} = 0`), `uncoupledCutLTI.feedbackMatrix` under
`H_α = fromBlocks 0 (α • 1) (α • 1) 0` equals `net.scaleCutMatrix S α` reindexed. -/
theorem feedbackMatrix_uncoupledCutLTI_of_zero_D (net : DynamicalNetwork Ω X W)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)]
    [DecidableRel net.undirectedGraph.Adj] [∀ i, Finite (X i)]
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    [DecidableEq (CutPort₂₁ net S)] [DecidableEq (CutPort₁₂ net S)]
    (hD : net.HasZeroFeedthrough) (α : ℝ) :
    (net.uncoupledCutLTI S).feedbackMatrix (Matrix.fromBlocks 0 (α • 1) (α • 1) 0) =
      Matrix.reindex (sigmaPartitionEquiv S X) (sigmaPartitionEquiv S X)
        (net.scaleCutMatrix S α) := by
  let net' := net.scaleCut S α
  have hdec : DecidableRel net'.undirectedGraph.Adj := fun i j ↦
    decidable_of_iff (net.undirectedGraph.Adj i j) (net.scaleCut_undirectedGraph_adj S α i j).symm
  have hD' : net'.HasZeroFeedthrough :=
    (DynamicalNetwork.hasZeroFeedthrough_iff _).2 fun i j hadj ↦ by
      have hDij := (DynamicalNetwork.hasZeroFeedthrough_iff _).1 hD i j
        ((net.scaleCut_undirectedGraph_adj S α i j).1 hadj)
      simp [net', hDij]
  have h1A : (net'.groupAutoSide₁ S).A = (net.groupAutoSide₁ S).A :=
    congrArg (fun n ↦ n.closedLoopMatrix) (scaleCut_induce_eq net S α).1
  have h2A : (net'.groupAutoSide₂ S).A = (net.groupAutoSide₂ S).A :=
    congrArg (fun n ↦ n.closedLoopMatrix) (scaleCut_induce_eq net S α).2
  let map₂₁ : CutPort₂₁ net' S → CutPort₂₁ net S :=
    fun ⟨⟨e, h⟩, w⟩ ↦ ⟨⟨e, (net.scaleCut_undirectedGraph_adj S α _ _).1 h⟩, w⟩
  let map₁₂ : CutPort₁₂ net' S → CutPort₁₂ net S :=
    fun ⟨⟨e, h⟩, w⟩ ↦ ⟨⟨e, (net.scaleCut_undirectedGraph_adj S α _ _).1 h⟩, w⟩
  have h1B (a : (i : {i // i ∈ S}) × X i.1) (c : CutPort₂₁ net' S) :
      (net'.groupAutoSide₁ S).B a c = α * (net.groupAutoSide₁ S).B a (map₂₁ c) := by
    rcases a with ⟨i, a⟩; rcases c with ⟨⟨⟨u, v⟩, hadj⟩, b⟩
    have hv : (v.1 ∈ S) = False := eq_false v.2
    simp only [DynamicalNetwork.groupAutoSide₁_B, OpenDynamicalNetwork.groupSide₁_B_apply,
      map₂₁, net', DynamicalNetwork.scaleCut_B]
    by_cases h : i = u
    · subst h; simp [hv, i.2]
    · simp [h]
  have h2B (a : (j : {j // j ∉ S}) × X j.1) (c : CutPort₁₂ net' S) :
      (net'.groupAutoSide₂ S).B a c = α * (net.groupAutoSide₂ S).B a (map₁₂ c) := by
    rcases a with ⟨j, a⟩; rcases c with ⟨⟨⟨u, v⟩, hadj⟩, b⟩
    have hj : (j.1 ∈ S) = False := eq_false j.2
    simp only [DynamicalNetwork.groupAutoSide₂_B, OpenDynamicalNetwork.groupSide₂_B_apply,
      map₁₂, net', DynamicalNetwork.scaleCut_B]
    by_cases h : j = v
    · subst h; simp [hj, u.2]
    · simp [h]
  have h1C (c : CutPort₁₂ net' S) (b : (i : {i // i ∈ S}) × X i.1) :
      (net'.groupAutoSide₁ S).C c b = (net.groupAutoSide₁ S).C (map₁₂ c) b := by
    rcases c with ⟨⟨⟨u, v⟩, hadj⟩, a⟩; rcases b with ⟨i, b⟩
    simp [map₁₂, net']
  have h2C (c : CutPort₂₁ net' S) (b : (j : {j // j ∉ S}) × X j.1) :
      (net'.groupAutoSide₂ S).C c b = (net.groupAutoSide₂ S).C (map₂₁ c) b := by
    rcases c with ⟨⟨⟨u, v⟩, hadj⟩, a⟩; rcases b with ⟨j, b⟩
    simp [map₂₁, net']
  have h1D : (net'.groupAutoSide₁ S).D = 0 := groupAutoSide₁_D_eq_zero net' S hD'
  have h2D : (net'.groupAutoSide₂ S).D = 0 := groupAutoSide₂_D_eq_zero net' S hD'
  have hinvL : (1 : Matrix (CutPort₁₂ net S ⊕ CutPort₂₁ net S)
      (CutPort₁₂ net S ⊕ CutPort₂₁ net S) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hinv1 : (1 : Matrix (CutPort₂₁ net' S) (CutPort₂₁ net' S) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hinv2 : (1 : Matrix (CutPort₁₂ net' S) (CutPort₁₂ net' S) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hB1C2 : (net'.groupAutoSide₁ S).B * (net'.groupAutoSide₂ S).C =
      α • ((net.groupAutoSide₁ S).B * (net.groupAutoSide₂ S).C) := by
    ext a b; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_bij (fun c _ ↦ map₂₁ c) (fun _ _ ↦ Finset.mem_univ _)
      (fun ⟨⟨e₁, _⟩, w₁⟩ _ ⟨⟨e₂, _⟩, w₂⟩ _ h ↦ by
        simp only [map₂₁, Sigma.mk.inj_iff, Subtype.mk.injEq] at h
        rcases h with ⟨rfl, hw⟩; cases eq_of_heq hw; rfl)
      (fun ⟨⟨e, h⟩, w⟩ _ ↦ ⟨⟨⟨e, (net.scaleCut_undirectedGraph_adj S α _ _).2 h⟩, w⟩,
        Finset.mem_univ _, rfl⟩)
      (fun c _ ↦ by rw [h1B a c, h2C c b, mul_assoc])
  have hB2C1 : (net'.groupAutoSide₂ S).B * (net'.groupAutoSide₁ S).C =
      α • ((net.groupAutoSide₂ S).B * (net.groupAutoSide₁ S).C) := by
    ext a b; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_bij (fun c _ ↦ map₁₂ c) (fun _ _ ↦ Finset.mem_univ _)
      (fun ⟨⟨e₁, _⟩, w₁⟩ _ ⟨⟨e₂, _⟩, w₂⟩ _ h ↦ by
        simp only [map₁₂, Sigma.mk.inj_iff, Subtype.mk.injEq] at h
        rcases h with ⟨rfl, hw⟩; cases eq_of_heq hw; rfl)
      (fun ⟨⟨e, h⟩, w⟩ _ ↦ ⟨⟨⟨e, (net.scaleCut_undirectedGraph_adj S α _ _).2 h⟩, w⟩,
        Finset.mem_univ _, rfl⟩)
      (fun c _ ↦ by rw [h2B a c, h1C c b, mul_assoc])
  have hRHS : interconnectAutoMatrix (net'.groupAutoSide₁ S) (net'.groupAutoSide₂ S) =
      Matrix.fromBlocks (net.groupAutoSide₁ S).A
        (α • ((net.groupAutoSide₁ S).B * (net.groupAutoSide₂ S).C))
        (α • ((net.groupAutoSide₂ S).B * (net.groupAutoSide₁ S).C))
        (net.groupAutoSide₂ S).A := by
    rw [interconnectAutoMatrix_def, interconnectTwo_A]
    simp only [LTISystem.toTwoPort_A, LTISystem.toTwoPort_B, LTISystem.toTwoPort_C,
      LTISystem.toTwoPort_D, h1D, h2D, Matrix.mul_zero, sub_zero, hinv1, hinv2,
      Matrix.mul_one, Matrix.zero_mul, add_zero, h1A, h2A, hB1C2, hB2C1]
  rw [DynamicalNetwork.scaleCutMatrix_def,
    ← interconnectAutoMatrix_groupAutoSide_eq net' S (net.scaleCut_isWellPosed_of_zero_D S hD α),
    hRHS, LTISystem.feedbackMatrix_def, uncoupledCutLTI_D_eq_zero net S hD,
    DynamicalNetwork.uncoupledCutLTI_A, DynamicalNetwork.uncoupledCutLTI_B,
    DynamicalNetwork.uncoupledCutLTI_C]
  simp only [Matrix.zero_mul, sub_zero, hinvL, Matrix.mul_one, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, Matrix.mul_zero, smul_zero, add_zero, zero_add,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Autonomous subnetwork obtained by removing node `i` (i.e., inducing on `{i}ᶜ`). -/
abbrev DynamicalNetwork.removeNode (net : DynamicalNetwork Ω X W) (i : Ω) := net.induce ({i}ᶜ)

/-- When `net.scaleCutMatrix S 0` admits `blockDiagonal' P`, both `net.induce S` and
`net.induce Sᶜ` admit additive quadratic Lyapunov functions. -/
theorem admitsAdditiveLyapunovWith_of_scaleCut_zero (net : DynamicalNetwork Ω X W)
    (S : Set Ω) [Fintype Ω] [DecidableEq Ω] [DecidablePred (· ∈ S)]
    [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (hwp : (net.scaleCut S 0).IsWellPosed) {P : ∀ i, Matrix (X i) (X i) ℝ}
    (hlyap : AdmitsQuadraticLyapunov (net.scaleCutMatrix S 0) (Matrix.blockDiagonal' P)) :
    (net.induce S).AdmitsAdditiveLyapunovWith (fun i : {i // i ∈ S} ↦ P i.1) ∧
    (net.induce Sᶜ).AdmitsAdditiveLyapunovWith (fun j : {j // j ∈ Sᶜ} ↦ P j.1) := by
  classical
  let net' := net.scaleCut S 0
  have h1 : (net.induce S).closedLoopMatrix = (net'.groupAutoSide₁ S).A :=
    (congrArg (fun n ↦ n.closedLoopMatrix) (scaleCut_induce_eq net S 0).1).symm
  have h2 : (net.induce Sᶜ).closedLoopMatrix = (net'.groupAutoSide₂ S).A :=
    (congrArg (fun n ↦ n.closedLoopMatrix) (scaleCut_induce_eq net S 0).2).symm
  have hB0 : (net'.groupAutoSide₁ S).B = 0 := by
    ext ⟨i, a⟩ ⟨e, b⟩
    simp only [DynamicalNetwork.groupAutoSide₁_B, OpenDynamicalNetwork.groupSide₁_B_apply,
      Matrix.zero_apply, net', DynamicalNetwork.scaleCut_B]
    simp [e.1.2.2]
  have hB0' : (net'.groupAutoSide₂ S).B = 0 := by
    ext ⟨j, a⟩ ⟨e, b⟩; have hj : j.1 ∉ S := j.2
    simp only [DynamicalNetwork.groupAutoSide₂_B, OpenDynamicalNetwork.groupSide₂_B_apply,
      Matrix.zero_apply, net', DynamicalNetwork.scaleCut_B]
    simp [hj]
  have hauto : interconnectAutoMatrix (net'.groupAutoSide₁ S) (net'.groupAutoSide₂ S) =
      Matrix.fromBlocks (net.induce S).closedLoopMatrix 0 0 (net.induce Sᶜ).closedLoopMatrix := by
    rw [interconnectAutoMatrix_def, interconnectTwo_A]
    simp only [LTISystem.toTwoPort_A, LTISystem.toTwoPort_B, LTISystem.toTwoPort_C,
      LTISystem.toTwoPort_D, hB0, hB0', ← h1, ← h2, Matrix.zero_mul, add_zero]
  have hlyap' : AdmitsQuadraticLyapunov
      (Matrix.fromBlocks (net.induce S).closedLoopMatrix 0 0 (net.induce Sᶜ).closedLoopMatrix)
      (Matrix.fromBlocks (Matrix.blockDiagonal' fun i : {i // i ∈ S} ↦ P i.1) 0
        0 (Matrix.blockDiagonal' fun j : {j // j ∉ S} ↦ P j.1)) := by
    rw [← hauto, interconnectAutoMatrix_groupAutoSide_eq net' S hwp,
      ← reindex_blockDiagonal'_sigmaPartitionEquiv S P, admitsQuadraticLyapunov_reindex_iff]
    exact hlyap
  rw [admitsQuadraticLyapunov_fromBlocks_zero_iff] at hlyap'
  exact ⟨((net.induce S).admitsAdditiveLyapunovWith_iff_quadratic _).2 hlyap'.1,
    ((net.induce Sᶜ).admitsAdditiveLyapunovWith_iff_quadratic _).2 hlyap'.2⟩

end PartitionAndCut

end Papers.arxiv_1905_05854

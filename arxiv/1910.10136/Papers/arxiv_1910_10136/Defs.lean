module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Dvorkin, Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson, "Differentially Private
Distributed Optimal Power Flow", arXiv:1910.10136 (v1), https://arxiv.org/abs/1910.10136.
Original paper copyright (c) 2019 Vladimir Dvorkin, Pascal Van Hentenryck, Jalal Kazempour,
Pierre Pinson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import PaperLib.InformationTheory.DifferentialPrivacy.AdaptiveComposition

/-!
# Core Definitions for Differentially Private Distributed Optimal Power Flow

Core mathematical definitions and definitional-boundary APIs for Sections II–III of
Vladimir Dvorkin, Pascal Van Hentenryck, Jalal Kazempour, and Pierre Pinson,
*Differentially Private Distributed Optimal Power Flow* (`arXiv:1910.10136v1`), stated on the
canonical `PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF` and
`PaperLib.InformationTheory.DifferentialPrivacy.AdaptiveComposition` carriers.

## Main declarations

- **Centralized DC-OPF**: `DCOPFNetwork`, `DCOPFNetwork.lineFlow`, `DCOPFNetwork.lineMatrix`,
  `DCOPFNetwork.busMatrix`, `DCOPFNetwork.genCost`, `extendZero`, `centralProject`,
  `DCOPFNetwork.centralFeasibleSet`, `DCOPFNetwork.centralGroundedFeasibleSet`,
  `DCOPFNetwork.reducedCentralFeasibleSet`, `DCOPFNetwork.centralLift`,
  `DCOPFNetwork.reducedCentralGroundedHomeomorph`.
- **Zonal decomposition**: `ZonalPartition`, `ZonalPartition.domesticNodes`, `zoneLines`,
  `zonalCost`, `assembleDispatch`, `extendedNodes`, `assembleAngle`, `boundaryNodes`,
  `restrictToBoundary`, `consensusConstraint`, `zonalFeasibleSet`, `zonalGroundedFeasibleSet`.
- **Lagrangian, ADMM & regularity**: `zonalLagrangian`, `partialLagrangian`, `zonalSubproblemObj`,
  `consensusStepObj`, `consensusUpdate`, `dualUpdate`, `BaseAssumption`.
- **OPF differential privacy**: `opfLoadAdj`, `opfLoadL1Adj`, `opfGlobalSensitivity`,
  `opfLocalSensitivity`.

## Source correspondence

- Centralized DC-OPF (Eq. (1a)–(1d), `root.tex` lines 273–307): `DCOPFNetwork`, `genCost`,
  `centralFeasibleSet`, `centralGroundedFeasibleSet`, `reducedCentralFeasibleSet`.
- Zonal decomposition & consensus (Eq. (2), `root.tex` lines 308–349): `ZonalPartition`,
  `domesticNodes`, `extendedNodes`, `boundaryNodes`, `zonalFeasibleSet`,
  `zonalGroundedFeasibleSet`, `consensusConstraint`, `zonalLagrangian`, `partialLagrangian`,
  `zonalSubproblemObj`, `consensusStepObj`, `consensusUpdate`, `dualUpdate`.
- Regularity assumption (Assumption 1, `root.tex` lines 353–356): `BaseAssumption`.
- Metric adjacency and query sensitivities (Definitions 1–3 and Eq. (3), `root.tex`
  lines 367–405, 531): `opfLoadAdj`, `opfLoadL1Adj`, `opfGlobalSensitivity`, `opfLocalSensitivity`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for statement discrepancies in Sections I and IV.
-/

@[expose] public section

namespace Papers.arxiv_1910_10136

open Matrix InformationTheory

/-! ### 1. Centralized DC-OPF Network, Matrices, and Generation Cost -/

/-- A DC Optimal Power Flow (DC-OPF) transmission network on bus type `V` and line type `E`. -/
@[ext] structure DCOPFNetwork (V E : Type*) where
  /-- Sending-end bus of each transmission line. -/ s : E → V
  /-- Receiving-end bus of each transmission line. -/ r : E → V
  /-- Susceptance of each transmission line. -/ β : E → ℝ
  /-- Symmetric thermal flow capacity of each transmission line. -/ fMax : E → ℝ
  /-- Lower active-power generation limit at each bus. -/ pMin : V → ℝ
  /-- Upper active-power generation limit at each bus. -/ pMax : V → ℝ
  /-- Quadratic generation cost coefficient at each bus. -/ c₂ : V → ℝ
  /-- Linear generation cost coefficient at each bus. -/ c₁ : V → ℝ

section NetworkFlow
variable {V E : Type*}

/-- DC active-power flow `β ℓ * (θ (s ℓ) - θ (r ℓ))` on line `ℓ` under phase angles `θ`. -/
def DCOPFNetwork.lineFlow (net : DCOPFNetwork V E) (θ : V → ℝ) (ℓ : E) : ℝ :=
  net.β ℓ * (θ (net.s ℓ) - θ (net.r ℓ))

theorem DCOPFNetwork.lineFlow_def (net : DCOPFNetwork V E) (θ : V → ℝ) (ℓ : E) :
    net.lineFlow θ ℓ = net.β ℓ * (θ (net.s ℓ) - θ (net.r ℓ)) := rfl

end NetworkFlow

section SusceptanceMatrices
variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Branch susceptance matrix mapping nodal voltage angles `θ` to line flows. -/
def DCOPFNetwork.lineMatrix (net : DCOPFNetwork V E) : Matrix E V ℝ :=
  ElectricalNetwork.lineSusceptanceMatrix net.s net.r net.β

theorem DCOPFNetwork.lineMatrix_def (net : DCOPFNetwork V E) :
    net.lineMatrix = ElectricalNetwork.lineSusceptanceMatrix net.s net.r net.β := rfl

/-- Weighted bus susceptance Laplacian `B ∈ ℝ^{V × V}` of a DC-OPF network. -/
def DCOPFNetwork.busMatrix (net : DCOPFNetwork V E) : Matrix V V ℝ :=
  ElectricalNetwork.busSusceptanceMatrix net.s net.r net.β

theorem DCOPFNetwork.busMatrix_def (net : DCOPFNetwork V E) :
    net.busMatrix = ElectricalNetwork.busSusceptanceMatrix net.s net.r net.β := rfl

/-- Entrywise expansion of `net.busMatrix` as a sum over transmission lines. -/
theorem DCOPFNetwork.busMatrix_apply (net : DCOPFNetwork V E) (i j : V) :
    net.busMatrix i j = ∑ ℓ : E,
      net.β ℓ * ((if i = net.s ℓ then (1 : ℝ) else 0) - (if i = net.r ℓ then 1 else 0)) *
        ((if j = net.s ℓ then (1 : ℝ) else 0) - (if j = net.r ℓ then 1 else 0)) := by
  rw [net.busMatrix_def, ElectricalNetwork.busSusceptanceMatrix_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Matrix.neg_apply, ElectricalNetwork.directedIncidenceMatrix_apply,
    ElectricalNetwork.lineSusceptanceMatrix_apply]
  ring

/-- Symmetry of the bus susceptance matrix `net.busMatrix`. -/
theorem DCOPFNetwork.isSymm_busMatrix (net : DCOPFNetwork V E) : net.busMatrix.IsSymm := by
  rw [busMatrix_def]
  exact ElectricalNetwork.isSymm_busSusceptanceMatrix net.s net.r net.β

@[simp, grind =] theorem DCOPFNetwork.lineMatrix_mulVec_apply [Fintype V] (net : DCOPFNetwork V E)
    (θ : V → ℝ) (ℓ : E) : (net.lineMatrix *ᵥ θ) ℓ = net.lineFlow θ ℓ := by
  rw [lineMatrix_def, lineFlow_def, ElectricalNetwork.lineSusceptanceMatrix_mulVec_apply]

/-- Every row of `net.busMatrix` sums to zero. -/
@[simp, grind =] theorem DCOPFNetwork.sum_busMatrix_row [Fintype V] (net : DCOPFNetwork V E)
    (i : V) : ∑ j : V, net.busMatrix i j = 0 := by
  rw [busMatrix_def, ElectricalNetwork.sum_busSusceptanceMatrix_row]

/-- Shifting all voltage angles by a uniform constant leaves `net.busMatrix *ᵥ θ` unchanged. -/
theorem DCOPFNetwork.busMatrix_mulVec_sub_const [Fintype V] (net : DCOPFNetwork V E)
    (θ : V → ℝ) (c : ℝ) : net.busMatrix *ᵥ (fun i ↦ θ i - c) = net.busMatrix *ᵥ θ := by
  simpa only [net.busMatrix_def, sub_eq_add_neg] using
    ElectricalNetwork.busSusceptanceMatrix_mulVec_add_const net.s net.r net.β θ (-c)

end SusceptanceMatrices

section GenCost
variable {V E : Type*} [Fintype V]

/-- Total quadratic generation cost `c(p) = ∑ i, (c₂ i * (p i)² + c₁ i * p i)`. -/
def DCOPFNetwork.genCost (net : DCOPFNetwork V E) (p : V → ℝ) : ℝ :=
  ∑ i : V, (net.c₂ i * (p i) ^ 2 + net.c₁ i * p i)

theorem DCOPFNetwork.genCost_def (net : DCOPFNetwork V E) (p : V → ℝ) :
    net.genCost p = ∑ i : V, (net.c₂ i * (p i) ^ 2 + net.c₁ i * p i) := rfl

/-- Continuity of the quadratic generation cost `net.genCost`. -/
theorem DCOPFNetwork.continuous_genCost (net : DCOPFNetwork V E) : Continuous net.genCost := by
  rw [funext net.genCost_def]
  fun_prop

end GenCost

/-! ### 2. Grounding Maps and Centralized Feasible Sets -/

section CentralFeasibleDefs
variable {V E : Type*}

/-- Linear zero-extension of non-reference bus angles `θFree : {i : V // i ≠ ref} → ℝ` to `V`. -/
def extendZero [DecidableEq V] (ref : V) : ({i : V // i ≠ ref} → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun θFree i := if hi : i ≠ ref then θFree ⟨i, hi⟩ else 0
  map_add' _ _ := by ext i; by_cases hi : i = ref <;> simp [hi]
  map_smul' _ _ := by ext i; by_cases hi : i = ref <;> simp [hi]

@[simp, grind =] theorem extendZero_ref [DecidableEq V] (ref : V)
    (θFree : {i : V // i ≠ ref} → ℝ) : extendZero ref θFree ref = 0 := by simp [extendZero]

@[simp, grind =] theorem extendZero_of_ne [DecidableEq V] {ref i : V}
    (θFree : {i : V // i ≠ ref} → ℝ) (hi : i ≠ ref) :
    extendZero ref θFree i = θFree ⟨i, hi⟩ := by simp [extendZero, hi]

@[simp] theorem extendZero_restrict [DecidableEq V] {ref : V} {θ : V → ℝ} (hθ : θ ref = 0) :
    extendZero ref (fun i : {i : V // i ≠ ref} ↦ θ i.1) = θ := by
  ext i; by_cases hi : i = ref <;> simp [hi, hθ]

/-- Continuity of `extendZero ref`. -/
theorem continuous_extendZero [DecidableEq V] (ref : V) : Continuous (extendZero ref) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = ref
  · subst hi
    simpa using (continuous_const : Continuous fun _ : {v : V // v ≠ i} → ℝ ↦ (0 : ℝ))
  · rw [show (fun x : {v : V // v ≠ ref} → ℝ ↦ extendZero ref x i) = fun x ↦ x ⟨i, hi⟩ from
      funext fun x ↦ extendZero_of_ne x hi]
    exact continuous_apply (⟨i, hi⟩ : {v : V // v ≠ ref})

/-- Linear projection from `(p, θ) : (V → ℝ) × (V → ℝ)` onto non-reference bus angles. -/
def centralProject (ref : V) : ((V → ℝ) × (V → ℝ)) →ₗ[ℝ] ({i : V // i ≠ ref} → ℝ) :=
  { toFun := fun x i ↦ x.2 i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem centralProject_apply (ref : V) (x : (V → ℝ) × (V → ℝ))
    (i : {i : V // i ≠ ref}) : centralProject ref x i = x.2 i.1 := rfl

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Centralized DC-OPF feasible set of pairs `(p, θ)` under load vector `d`. -/
def DCOPFNetwork.centralFeasibleSet (net : DCOPFNetwork V E) (d : V → ℝ) :
    Set ((V → ℝ) × (V → ℝ)) :=
  {x | (∀ i, net.pMin i ≤ x.1 i ∧ x.1 i ≤ net.pMax i) ∧
    (∀ ℓ, -net.fMax ℓ ≤ net.β ℓ * (x.2 (net.s ℓ) - x.2 (net.r ℓ)) ∧
      net.β ℓ * (x.2 (net.s ℓ) - x.2 (net.r ℓ)) ≤ net.fMax ℓ) ∧
    (∀ i, (net.busMatrix *ᵥ x.2) i = x.1 i - d i)}

@[simp, grind =] theorem DCOPFNetwork.mem_centralFeasibleSet_iff (net : DCOPFNetwork V E)
    (d : V → ℝ) (x : (V → ℝ) × (V → ℝ)) : x ∈ net.centralFeasibleSet d ↔
      (∀ i, net.pMin i ≤ x.1 i ∧ x.1 i ≤ net.pMax i) ∧
      (∀ ℓ, -net.fMax ℓ ≤ net.β ℓ * (x.2 (net.s ℓ) - x.2 (net.r ℓ)) ∧
        net.β ℓ * (x.2 (net.s ℓ) - x.2 (net.r ℓ)) ≤ net.fMax ℓ) ∧
      (∀ i, (net.busMatrix *ᵥ x.2) i = x.1 i - d i) := Iff.rfl

/-- Reference-grounded centralized DC-OPF feasible set fixing `θ ref = 0`. -/
def DCOPFNetwork.centralGroundedFeasibleSet (net : DCOPFNetwork V E) (ref : V) (d : V → ℝ) :
    Set ((V → ℝ) × (V → ℝ)) := {x ∈ net.centralFeasibleSet d | x.2 ref = 0}

@[simp, grind =] theorem DCOPFNetwork.mem_centralGroundedFeasibleSet_iff (net : DCOPFNetwork V E)
    (ref : V) (d : V → ℝ) (x : (V → ℝ) × (V → ℝ)) :
    x ∈ net.centralGroundedFeasibleSet ref d ↔ x ∈ net.centralFeasibleSet d ∧ x.2 ref = 0 :=
  Iff.rfl

/-- Reduced centralized DC-OPF feasible set on free non-reference voltage angles `θFree`. -/
def DCOPFNetwork.reducedCentralFeasibleSet (net : DCOPFNetwork V E) (ref : V) (d : V → ℝ) :
    Set ({i : V // i ≠ ref} → ℝ) :=
  {θFree | (∀ i, net.pMin i ≤ d i + (net.busMatrix *ᵥ extendZero ref θFree) i ∧
      d i + (net.busMatrix *ᵥ extendZero ref θFree) i ≤ net.pMax i) ∧
    (∀ ℓ, -net.fMax ℓ ≤
        net.β ℓ * (extendZero ref θFree (net.s ℓ) - extendZero ref θFree (net.r ℓ)) ∧
      net.β ℓ * (extendZero ref θFree (net.s ℓ) - extendZero ref θFree (net.r ℓ)) ≤ net.fMax ℓ)}

@[simp, grind =] theorem DCOPFNetwork.mem_reducedCentralFeasibleSet_iff (net : DCOPFNetwork V E)
    (ref : V) (d : V → ℝ) (θFree : {i : V // i ≠ ref} → ℝ) :
    θFree ∈ net.reducedCentralFeasibleSet ref d ↔
      (∀ i, net.pMin i ≤ d i + (net.busMatrix *ᵥ extendZero ref θFree) i ∧
        d i + (net.busMatrix *ᵥ extendZero ref θFree) i ≤ net.pMax i) ∧
      (∀ ℓ, -net.fMax ℓ ≤
          net.β ℓ * (extendZero ref θFree (net.s ℓ) - extendZero ref θFree (net.r ℓ)) ∧
        net.β ℓ * (extendZero ref θFree (net.s ℓ) - extendZero ref θFree (net.r ℓ)) ≤
          net.fMax ℓ) := Iff.rfl

/-- Affine lift mapping `θFree` to `(d + B *ᵥ extendZero ref θFree, extendZero ref θFree)`. -/
def DCOPFNetwork.centralLift (net : DCOPFNetwork V E) (ref : V) (d : V → ℝ) :
    ({i : V // i ≠ ref} → ℝ) →ᵃ[ℝ] ((V → ℝ) × (V → ℝ)) where
  toFun θFree := (d + net.busMatrix *ᵥ extendZero ref θFree, extendZero ref θFree)
  linear := (net.busMatrix.mulVecLin.comp (extendZero ref)).prod (extendZero ref)
  map_vadd' _ _ := by ext i <;> simp [map_add, mulVec_add, Pi.add_apply]; ring

@[grind =] theorem DCOPFNetwork.centralLift_apply (net : DCOPFNetwork V E) (ref : V)
    (d : V → ℝ) (θFree : {i : V // i ≠ ref} → ℝ) :
    net.centralLift ref d θFree =
      (d + net.busMatrix *ᵥ extendZero ref θFree, extendZero ref θFree) := rfl

/-- Continuity of `net.centralLift ref d`. -/
theorem DCOPFNetwork.continuous_centralLift (net : DCOPFNetwork V E) (ref : V) (d : V → ℝ) :
    Continuous (net.centralLift ref d) := by
  have hmul : Continuous (fun θ : V → ℝ ↦ net.busMatrix *ᵥ θ) :=
    continuous_pi fun _ ↦ by simp only [mulVec, dotProduct]; fun_prop
  exact (continuous_const.add (hmul.comp (continuous_extendZero ref))).prodMk
    (continuous_extendZero ref)

@[simp, grind =] theorem centralProject_centralLift (net : DCOPFNetwork V E) (ref : V) (d : V → ℝ)
    (θFree : {i : V // i ≠ ref} → ℝ) : centralProject ref (net.centralLift ref d θFree) = θFree :=
  funext fun i ↦ extendZero_of_ne θFree i.2

/-- Recovery of any grounded feasible pair `x` from `centralProject ref x` via `centralLift`. -/
theorem DCOPFNetwork.centralLift_centralProject_of_mem {net : DCOPFNetwork V E} {ref : V}
    {d : V → ℝ} {x : (V → ℝ) × (V → ℝ)} (hx : x ∈ net.centralGroundedFeasibleSet ref d) :
    net.centralLift ref d (centralProject ref x) = x := by
  have hθ : extendZero ref (centralProject ref x) = x.2 := extendZero_restrict hx.2
  ext i
  · change d i + (net.busMatrix *ᵥ extendZero ref (centralProject ref x)) i = x.1 i
    rw [hθ]; linarith [hx.1.2.2 i]
  · change extendZero ref (centralProject ref x) i = x.2 i; rw [hθ]

/-- Characterization of `centralGroundedFeasibleSet` membership of `centralLift` via
`reducedCentralFeasibleSet`. -/
@[grind =] theorem DCOPFNetwork.centralLift_mem_centralGroundedFeasibleSet_iff
    (net : DCOPFNetwork V E) (ref : V) (d : V → ℝ) (θFree : {i : V // i ≠ ref} → ℝ) :
    net.centralLift ref d θFree ∈ net.centralGroundedFeasibleSet ref d ↔
      θFree ∈ net.reducedCentralFeasibleSet ref d := by
  simp only [mem_centralGroundedFeasibleSet_iff, mem_centralFeasibleSet_iff, centralLift_apply,
    Pi.add_apply, extendZero_ref, and_true, mem_reducedCentralFeasibleSet_iff]
  exact ⟨fun ⟨hp, hf, _⟩ ↦ ⟨hp, hf⟩, fun ⟨hp, hf⟩ ↦ ⟨hp, hf, fun _ ↦ by ring⟩⟩

/-- Projection of any grounded feasible pair lies in `net.reducedCentralFeasibleSet ref d`. -/
theorem DCOPFNetwork.centralProject_mem_reducedCentralFeasibleSet {net : DCOPFNetwork V E}
    {ref : V} {d : V → ℝ} {x : (V → ℝ) × (V → ℝ)} (hx : x ∈ net.centralGroundedFeasibleSet ref d) :
    centralProject ref x ∈ net.reducedCentralFeasibleSet ref d := by
  rw [← net.centralLift_mem_centralGroundedFeasibleSet_iff ref d,
    net.centralLift_centralProject_of_mem hx]
  exact hx

/-- Continuous affine-induced homeomorphism between `net.reducedCentralFeasibleSet ref d` and
`net.centralGroundedFeasibleSet ref d`. -/
def DCOPFNetwork.reducedCentralGroundedHomeomorph (net : DCOPFNetwork V E) (ref : V) (d : V → ℝ) :
    ↥(net.reducedCentralFeasibleSet ref d) ≃ₜ ↥(net.centralGroundedFeasibleSet ref d) where
  toFun θFree := ⟨net.centralLift ref d θFree.1,
    (net.centralLift_mem_centralGroundedFeasibleSet_iff ref d θFree.1).mpr θFree.2⟩
  invFun x := ⟨centralProject ref x.1, net.centralProject_mem_reducedCentralFeasibleSet x.2⟩
  left_inv θFree := Subtype.ext (centralProject_centralLift net ref d θFree.1)
  right_inv x := Subtype.ext (net.centralLift_centralProject_of_mem x.2)
  continuous_toFun := ((net.continuous_centralLift ref d).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_pi fun i ↦ (continuous_apply i.1).comp continuous_snd).comp
      continuous_subtype_val).subtype_mk _

@[simp, grind =] theorem DCOPFNetwork.reducedCentralGroundedHomeomorph_apply_coe
    (net : DCOPFNetwork V E) (ref : V) (d : V → ℝ)
    (θFree : ↥(net.reducedCentralFeasibleSet ref d)) :
    (net.reducedCentralGroundedHomeomorph ref d θFree : (V → ℝ) × (V → ℝ)) =
      net.centralLift ref d θFree.1 := rfl

@[simp, grind =] theorem DCOPFNetwork.reducedCentralGroundedHomeomorph_symm_apply_coe
    (net : DCOPFNetwork V E) (ref : V) (d : V → ℝ) (x : ↥(net.centralGroundedFeasibleSet ref d)) :
    ((net.reducedCentralGroundedHomeomorph ref d).symm x : {i : V // i ≠ ref} → ℝ) =
      centralProject ref x.1 := rfl

end CentralFeasibleDefs

/-! ### 3. Zonal Decomposition, Consensus, and Feasible Sets -/

/-- Partition of the bus set `V` into operating zones `Z` via `zoneOf : V → Z`. -/
@[ext] structure ZonalPartition (V Z : Type*) where
  /-- Operating zone containing each bus `i : V`. -/ zoneOf : V → Z

section ZonalPartitionDefs
variable {V E Z : Type*} [DecidableEq Z]

/-- Domestic node set `R_z = {i ∈ V | zoneOf i = z}` of zone `z`. -/
def ZonalPartition.domesticNodes [Fintype V] (part : ZonalPartition V Z) (z : Z) : Finset V :=
  Finset.univ.filter (fun i ↦ part.zoneOf i = z)

@[simp, grind =] theorem ZonalPartition.mem_domesticNodes_iff [Fintype V]
    (part : ZonalPartition V Z) (z : Z) (i : V) :
    i ∈ part.domesticNodes z ↔ part.zoneOf i = z := by simp [domesticNodes]

/-- Distinct zones have disjoint domestic node sets. -/
theorem ZonalPartition.pairwiseDisjoint_domesticNodes [Fintype V] (part : ZonalPartition V Z)
    {z z' : Z} (hzz' : z ≠ z') : Disjoint (part.domesticNodes z) (part.domesticNodes z') :=
  Finset.disjoint_left.mpr fun _ hi hi' ↦
    hzz' (((part.mem_domesticNodes_iff z _).mp hi).symm.trans
      ((part.mem_domesticNodes_iff z' _).mp hi'))

/-- The domestic node sets partition the entire bus set `V`. -/
theorem ZonalPartition.biUnion_domesticNodes [Fintype V] [Fintype Z] [DecidableEq V]
    (part : ZonalPartition V Z) : Finset.univ.biUnion part.domesticNodes = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_domesticNodes_iff, true_and, iff_true]
  exact ⟨part.zoneOf i, rfl⟩

/-- Transmission lines incident to at least one domestic bus of zone `z`. -/
def zoneLines [Fintype E] (net : DCOPFNetwork V E) (part : ZonalPartition V Z) (z : Z) : Finset E :=
  Finset.univ.filter (fun ℓ ↦ part.zoneOf (net.s ℓ) = z ∨ part.zoneOf (net.r ℓ) = z)

@[simp, grind =] theorem mem_zoneLines_iff [Fintype E] (net : DCOPFNetwork V E)
    (part : ZonalPartition V Z) (z : Z) (ℓ : E) :
    ℓ ∈ zoneLines net part z ↔ part.zoneOf (net.s ℓ) = z ∨ part.zoneOf (net.r ℓ) = z := by
  simp [zoneLines]

/-- Zonal generation cost `c_z(p_z)` over the domestic buses `R_z` of zone `z`. -/
def zonalCost [Fintype V] (net : DCOPFNetwork V E) (part : ZonalPartition V Z) (z : Z)
    (p_z : ↥(part.domesticNodes z) → ℝ) : ℝ :=
  ∑ i : ↥(part.domesticNodes z), (net.c₂ i.1 * (p_z i) ^ 2 + net.c₁ i.1 * p_z i)

theorem zonalCost_def [Fintype V] (net : DCOPFNetwork V E) (part : ZonalPartition V Z) (z : Z)
    (p_z : ↥(part.domesticNodes z) → ℝ) : zonalCost net part z p_z =
      ∑ i : ↥(part.domesticNodes z), (net.c₂ i.1 * (p_z i) ^ 2 + net.c₁ i.1 * p_z i) := rfl

/-- Global dispatch vector `p : V → ℝ` assembled from zonal domestic dispatches `p_z`. -/
def assembleDispatch [Fintype V] (part : ZonalPartition V Z)
    (p_z : ∀ z : Z, ↥(part.domesticNodes z) → ℝ) (i : V) : ℝ :=
  p_z (part.zoneOf i) ⟨i, (part.mem_domesticNodes_iff (part.zoneOf i) i).mpr rfl⟩

@[simp, grind =] theorem assembleDispatch_coe [Fintype V] (part : ZonalPartition V Z)
    (p_z : ∀ z : Z, ↥(part.domesticNodes z) → ℝ) (z : Z) (i : ↥(part.domesticNodes z)) :
    assembleDispatch part p_z i.1 = p_z z i := by
  rcases i with ⟨v, hv⟩
  have hz := (part.mem_domesticNodes_iff z v).mp hv
  subst hz; rfl

end ZonalPartitionDefs

section ExtendedBoundaryDefs
variable {V E Z : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq Z]

/-- Extended node set `V_z` of domestic buses of `z` and adjacent buses across tie-lines. -/
def extendedNodes (net : DCOPFNetwork V E) (part : ZonalPartition V Z) (z : Z) : Finset V :=
  Finset.univ.filter fun i ↦ part.zoneOf i = z ∨
    ∃ ℓ : E, (part.zoneOf (net.s ℓ) = z ∧ net.r ℓ = i) ∨ (part.zoneOf (net.r ℓ) = z ∧ net.s ℓ = i)

@[simp, grind =] theorem mem_extendedNodes_iff (net : DCOPFNetwork V E)
    (part : ZonalPartition V Z) (z : Z) (i : V) : i ∈ extendedNodes net part z ↔
      part.zoneOf i = z ∨ ∃ ℓ : E, (part.zoneOf (net.s ℓ) = z ∧ net.r ℓ = i) ∨
        (part.zoneOf (net.r ℓ) = z ∧ net.s ℓ = i) := by simp [extendedNodes]

/-- Every domestic bus of zone `z` belongs to `extendedNodes net part z`. -/
theorem domesticNodes_subset_extendedNodes (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (z : Z) : part.domesticNodes z ⊆ extendedNodes net part z := fun i hi ↦
  (mem_extendedNodes_iff net part z i).mpr (Or.inl ((part.mem_domesticNodes_iff z i).mp hi))

/-- Both endpoints of any line in `zoneLines net part z` lie in `extendedNodes net part z`. -/
theorem endpoints_mem_extendedNodes_of_mem_zoneLines {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {z : Z} {ℓ : E} (hℓ : ℓ ∈ zoneLines net part z) :
    net.s ℓ ∈ extendedNodes net part z ∧ net.r ℓ ∈ extendedNodes net part z := by
  rcases (mem_zoneLines_iff net part z ℓ).mp hℓ with hs | hr
  · exact ⟨(mem_extendedNodes_iff net part z _).mpr (Or.inl hs),
      (mem_extendedNodes_iff net part z _).mpr (Or.inr ⟨ℓ, Or.inl ⟨hs, rfl⟩⟩)⟩
  · exact ⟨(mem_extendedNodes_iff net part z _).mpr (Or.inr ⟨ℓ, Or.inr ⟨hr, rfl⟩⟩),
      (mem_extendedNodes_iff net part z _).mpr (Or.inl hr)⟩

/-- Global voltage angle vector `θ : V → ℝ` assembled from each bus's home-zone copy `θ_z`. -/
def assembleAngle (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (θ_z : ∀ z : Z, ↥(extendedNodes net part z) → ℝ) (i : V) : ℝ :=
  θ_z (part.zoneOf i) ⟨i, domesticNodes_subset_extendedNodes net part (part.zoneOf i)
    ((part.mem_domesticNodes_iff (part.zoneOf i) i).mpr rfl)⟩

/-- Boundary/overlap node set `M_z = ⋃_{z' ≠ z} (V_z ∩ V_{z'})` of zone `z`. -/
def boundaryNodes [Fintype Z] (net : DCOPFNetwork V E) (part : ZonalPartition V Z) (z : Z) :
    Finset V := Finset.univ.filter fun i ↦
  i ∈ extendedNodes net part z ∧ ∃ z' : Z, z' ≠ z ∧ i ∈ extendedNodes net part z'

@[simp, grind =] theorem mem_boundaryNodes_iff [Fintype Z] (net : DCOPFNetwork V E)
    (part : ZonalPartition V Z) (z : Z) (i : V) : i ∈ boundaryNodes net part z ↔
      i ∈ extendedNodes net part z ∧ ∃ z' : Z, z' ≠ z ∧ i ∈ extendedNodes net part z' := by
  simp [boundaryNodes]

/-- Every boundary bus of zone `z` belongs to `extendedNodes net part z`. -/
theorem boundaryNodes_subset_extendedNodes [Fintype Z] (net : DCOPFNetwork V E)
    (part : ZonalPartition V Z) (z : Z) : boundaryNodes net part z ⊆ extendedNodes net part z :=
  fun i hi ↦ ((mem_boundaryNodes_iff net part z i).mp hi).1

/-- Restriction of zonal voltage angles `θ_z` on `V_z` to boundary buses `M_z`. -/
def restrictToBoundary [Fintype Z] (net : DCOPFNetwork V E) (part : ZonalPartition V Z) (z : Z)
    (θ_z : ↥(extendedNodes net part z) → ℝ) (i : ↥(boundaryNodes net part z)) : ℝ :=
  θ_z ⟨i.1, boundaryNodes_subset_extendedNodes net part z i.2⟩

@[simp, grind =] theorem restrictToBoundary_apply [Fintype Z] (net : DCOPFNetwork V E)
    (part : ZonalPartition V Z) (z : Z) (θ_z : ↥(extendedNodes net part z) → ℝ)
    (i : ↥(boundaryNodes net part z)) : restrictToBoundary net part z θ_z i =
      θ_z ⟨i.1, boundaryNodes_subset_extendedNodes net part z i.2⟩ := rfl

/-- Continuity of `restrictToBoundary net part z`. -/
theorem continuous_restrictToBoundary [Fintype Z] (net : DCOPFNetwork V E)
    (part : ZonalPartition V Z) (z : Z) : Continuous (restrictToBoundary net part z) :=
  continuous_pi fun i ↦ continuous_apply
    (⟨i.1, boundaryNodes_subset_extendedNodes net part z i.2⟩ : ↥(extendedNodes net part z))

/-- Boundary consensus constraint `θ_{iz} = θBar i` across all zones `z` and `i ∈ M_z`. -/
def consensusConstraint [Fintype Z] (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (θ_z : ∀ z : Z, ↥(extendedNodes net part z) → ℝ) (θBar : V → ℝ) : Prop :=
  ∀ z : Z, ∀ i : ↥(boundaryNodes net part z),
    θ_z z ⟨i.1, boundaryNodes_subset_extendedNodes net part z i.2⟩ = θBar i.1

@[simp, grind =] theorem consensusConstraint_iff [Fintype Z] (net : DCOPFNetwork V E)
    (part : ZonalPartition V Z) (θ_z : ∀ z : Z, ↥(extendedNodes net part z) → ℝ) (θBar : V → ℝ) :
    consensusConstraint net part θ_z θBar ↔ ∀ z : Z, ∀ i : ↥(boundaryNodes net part z),
      restrictToBoundary net part z (θ_z z) i = θBar i.1 := Iff.rfl

/-- Zonal DC-OPF feasible set `F_z(d_z)` enforcing generation, flow, and balance constraints. -/
def zonalFeasibleSet [DecidableEq E] (net : DCOPFNetwork V E) (part : ZonalPartition V Z) (z : Z)
    (d_z : ↥(part.domesticNodes z) → ℝ) :
    Set ((↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) :=
  {x | (∀ i, net.pMin i.1 ≤ x.1 i ∧ x.1 i ≤ net.pMax i.1) ∧
    (∀ ℓ, ∀ hℓ : ℓ ∈ zoneLines net part z,
      -net.fMax ℓ ≤ net.β ℓ * (x.2 ⟨net.s ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).1⟩ -
        x.2 ⟨net.r ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).2⟩) ∧
      net.β ℓ * (x.2 ⟨net.s ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).1⟩ -
        x.2 ⟨net.r ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).2⟩) ≤ net.fMax ℓ) ∧
    (∀ i, ∑ m : ↥(extendedNodes net part z), net.busMatrix i.1 m.1 * x.2 m = x.1 i - d_z i)}

@[simp, grind =] theorem mem_zonalFeasibleSet_iff [DecidableEq E] (net : DCOPFNetwork V E)
    (part : ZonalPartition V Z) (z : Z) (d_z : ↥(part.domesticNodes z) → ℝ)
    (x : (↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) :
    x ∈ zonalFeasibleSet net part z d_z ↔ (∀ i, net.pMin i.1 ≤ x.1 i ∧ x.1 i ≤ net.pMax i.1) ∧
      (∀ ℓ, ∀ hℓ : ℓ ∈ zoneLines net part z,
        -net.fMax ℓ ≤ net.β ℓ * (x.2 ⟨net.s ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).1⟩
          - x.2 ⟨net.r ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).2⟩) ∧
        net.β ℓ * (x.2 ⟨net.s ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).1⟩ -
          x.2 ⟨net.r ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).2⟩) ≤ net.fMax ℓ) ∧
      (∀ i, ∑ m : ↥(extendedNodes net part z), net.busMatrix i.1 m.1 * x.2 m = x.1 i - d_z i) :=
  Iff.rfl

/-- Reference-grounded zonal feasible set fixing `θ_z ⟨ref, h⟩ = 0` whenever `ref ∈ V_z`. -/
def zonalGroundedFeasibleSet [DecidableEq E] (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (ref : V) (z : Z) (d_z : ↥(part.domesticNodes z) → ℝ) :
    Set ((↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) :=
  {x ∈ zonalFeasibleSet net part z d_z | ∀ h : ref ∈ extendedNodes net part z, x.2 ⟨ref, h⟩ = 0}

@[simp, grind =] theorem mem_zonalGroundedFeasibleSet_iff [DecidableEq E] (net : DCOPFNetwork V E)
    (part : ZonalPartition V Z) (ref : V) (z : Z) (d_z : ↥(part.domesticNodes z) → ℝ)
    (x : (↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) :
    x ∈ zonalGroundedFeasibleSet net part ref z d_z ↔ x ∈ zonalFeasibleSet net part z d_z ∧
      ∀ h : ref ∈ extendedNodes net part z, x.2 ⟨ref, h⟩ = 0 := Iff.rfl

end ExtendedBoundaryDefs

/-! ### 4. Partial Lagrangian, Consensus ADMM Updates, and Regularity Assumption -/

section ADMMDefs
variable {V E Z : Type*} [Fintype V] [Fintype E] [Fintype Z] [DecidableEq V] [DecidableEq Z]
variable (net : DCOPFNetwork V E) (part : ZonalPartition V Z)

/-- Zonal partial Lagrangian `L_z(μ_z, p_z, θ_z, θBar) = c_z(p_z) + μ_zᵀ (θBar - θ_z)`. -/
def zonalLagrangian (z : Z) (μ_z : ↥(boundaryNodes net part z) → ℝ)
    (p_z : ↥(part.domesticNodes z) → ℝ) (θ_z : ↥(extendedNodes net part z) → ℝ)
    (θBar : V → ℝ) : ℝ := zonalCost net part z p_z +
  ∑ i : ↥(boundaryNodes net part z), μ_z i * (θBar i.1 - restrictToBoundary net part z θ_z i)

theorem zonalLagrangian_def (z : Z) (μ_z : ↥(boundaryNodes net part z) → ℝ)
    (p_z : ↥(part.domesticNodes z) → ℝ) (θ_z : ↥(extendedNodes net part z) → ℝ) (θBar : V → ℝ) :
    zonalLagrangian net part z μ_z p_z θ_z θBar = zonalCost net part z p_z +
      ∑ i : ↥(boundaryNodes net part z),
        μ_z i * (θBar i.1 - restrictToBoundary net part z θ_z i) := rfl

/-- Global partial Lagrangian summing `zonalLagrangian` across all zones `z : Z`. -/
def partialLagrangian (μ : ∀ z : Z, ↥(boundaryNodes net part z) → ℝ)
    (p_z : ∀ z : Z, ↥(part.domesticNodes z) → ℝ) (θ_z : ∀ z : Z, ↥(extendedNodes net part z) → ℝ)
    (θBar : V → ℝ) : ℝ := ∑ z : Z, zonalLagrangian net part z (μ z) (p_z z) (θ_z z) θBar

theorem partialLagrangian_def (μ : ∀ z : Z, ↥(boundaryNodes net part z) → ℝ)
    (p_z : ∀ z : Z, ↥(part.domesticNodes z) → ℝ) (θ_z : ∀ z : Z, ↥(extendedNodes net part z) → ℝ)
    (θBar : V → ℝ) : partialLagrangian net part μ p_z θ_z θBar =
      ∑ z : Z, zonalLagrangian net part z (μ z) (p_z z) (θ_z z) θBar := rfl

/-- Augmented Lagrangian sub-problem objective for zone `z` with penalty parameter `ρ`. -/
noncomputable def zonalSubproblemObj (z : Z) (ρ : ℝ) (θBar : V → ℝ)
    (μ_z : ↥(boundaryNodes net part z) → ℝ)
    (x : (↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) : ℝ :=
  zonalLagrangian net part z μ_z x.1 x.2 θBar + (ρ / 2) *
    ∑ i : ↥(boundaryNodes net part z), (θBar i.1 - restrictToBoundary net part z x.2 i) ^ 2

theorem zonalSubproblemObj_def (z : Z) (ρ : ℝ) (θBar : V → ℝ)
    (μ_z : ↥(boundaryNodes net part z) → ℝ)
    (x : (↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) :
    zonalSubproblemObj net part z ρ θBar μ_z x = zonalLagrangian net part z μ_z x.1 x.2 θBar +
      (ρ / 2) * ∑ i : ↥(boundaryNodes net part z),
        (θBar i.1 - restrictToBoundary net part z x.2 i) ^ 2 := rfl

/-- Joint continuity of `zonalSubproblemObj` in the coordination signals `(θBar, μ_z)` and
primal decision `x = (p_z, θ_z)`. -/
theorem continuous_zonalSubproblemObj_joint (z : Z) (ρ : ℝ) :
    Continuous (fun p : ((V → ℝ) × (↥(boundaryNodes net part z) → ℝ)) ×
        ((↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) ↦
      zonalSubproblemObj net part z ρ p.1.1 p.1.2 p.2) := by
  have hθBar : Continuous (fun p : ((V → ℝ) × (↥(boundaryNodes net part z) → ℝ)) ×
      ((↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) ↦ p.1.1) :=
    continuous_fst.comp continuous_fst
  have hμ : Continuous (fun p : ((V → ℝ) × (↥(boundaryNodes net part z) → ℝ)) ×
      ((↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) ↦ p.1.2) :=
    continuous_snd.comp continuous_fst
  have hpz : Continuous (fun p : ((V → ℝ) × (↥(boundaryNodes net part z) → ℝ)) ×
      ((↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) ↦ p.2.1) :=
    continuous_fst.comp continuous_snd
  have hθz : Continuous (fun p : ((V → ℝ) × (↥(boundaryNodes net part z) → ℝ)) ×
      ((↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) ↦
      restrictToBoundary net part z p.2.2) :=
    (continuous_restrictToBoundary net part z).comp (continuous_snd.comp continuous_snd)
  have hcost : Continuous (fun p : ((V → ℝ) × (↥(boundaryNodes net part z) → ℝ)) ×
      ((↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) ↦
      zonalCost net part z p.2.1) :=
    continuous_finsetSum _ fun i _ ↦
      (continuous_const.mul (((continuous_apply i).comp hpz).pow 2)).add
        (continuous_const.mul ((continuous_apply i).comp hpz))
  have hlin : Continuous (fun p : ((V → ℝ) × (↥(boundaryNodes net part z) → ℝ)) ×
      ((↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) ↦
      ∑ i : ↥(boundaryNodes net part z),
        p.1.2 i * (p.1.1 i.1 - restrictToBoundary net part z p.2.2 i)) :=
    continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp hμ).mul
      (((continuous_apply i.1).comp hθBar).sub ((continuous_apply i).comp hθz))
  have hquad : Continuous (fun p : ((V → ℝ) × (↥(boundaryNodes net part z) → ℝ)) ×
      ((↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) ↦
      ∑ i : ↥(boundaryNodes net part z),
        (p.1.1 i.1 - restrictToBoundary net part z p.2.2 i) ^ 2) :=
    continuous_finsetSum _ fun i _ ↦
      (((continuous_apply i.1).comp hθBar).sub ((continuous_apply i).comp hθz)).pow 2
  have hsum : Continuous (fun p : ((V → ℝ) × (↥(boundaryNodes net part z) → ℝ)) ×
      ((↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) ↦
      (zonalCost net part z p.2.1 + ∑ i : ↥(boundaryNodes net part z),
        p.1.2 i * (p.1.1 i.1 - restrictToBoundary net part z p.2.2 i)) +
      (ρ / 2) * ∑ i : ↥(boundaryNodes net part z),
        (p.1.1 i.1 - restrictToBoundary net part z p.2.2 i) ^ 2) :=
    (hcost.add hlin).add (continuous_const.mul hquad)
  simpa only [zonalSubproblemObj_def, zonalLagrangian_def] using hsum

/-- Continuity of `zonalSubproblemObj` in the primal decision `x = (p_z, θ_z)`. -/
theorem continuous_zonalSubproblemObj (z : Z) (ρ : ℝ) (θBar : V → ℝ)
    (μ_z : ↥(boundaryNodes net part z) → ℝ) :
    Continuous (zonalSubproblemObj net part z ρ θBar μ_z) := by
  have hθz : Continuous (fun x : (↥(part.domesticNodes z) → ℝ) ×
      (↥(extendedNodes net part z) → ℝ) ↦ restrictToBoundary net part z x.2) :=
    (continuous_restrictToBoundary net part z).comp continuous_snd
  have hcost : Continuous (fun x : (↥(part.domesticNodes z) → ℝ) ×
      (↥(extendedNodes net part z) → ℝ) ↦ zonalCost net part z x.1) :=
    continuous_finsetSum _ fun i _ ↦
      (continuous_const.mul (((continuous_apply i).comp continuous_fst).pow 2)).add
        (continuous_const.mul ((continuous_apply i).comp continuous_fst))
  have hlin : Continuous (fun x : (↥(part.domesticNodes z) → ℝ) ×
      (↥(extendedNodes net part z) → ℝ) ↦
      ∑ i : ↥(boundaryNodes net part z),
        μ_z i * (θBar i.1 - restrictToBoundary net part z x.2 i)) :=
    continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (continuous_const.sub ((continuous_apply i).comp hθz))
  have hquad : Continuous (fun x : (↥(part.domesticNodes z) → ℝ) ×
      (↥(extendedNodes net part z) → ℝ) ↦
      ∑ i : ↥(boundaryNodes net part z),
        (θBar i.1 - restrictToBoundary net part z x.2 i) ^ 2) :=
    continuous_finsetSum _ fun i _ ↦
      (continuous_const.sub ((continuous_apply i).comp hθz)).pow 2
  have hsum : Continuous (fun x : (↥(part.domesticNodes z) → ℝ) ×
      (↥(extendedNodes net part z) → ℝ) ↦
      (zonalCost net part z x.1 + ∑ i : ↥(boundaryNodes net part z),
        μ_z i * (θBar i.1 - restrictToBoundary net part z x.2 i)) +
      (ρ / 2) * ∑ i : ↥(boundaryNodes net part z),
        (θBar i.1 - restrictToBoundary net part z x.2 i) ^ 2) :=
    (hcost.add hlin).add (continuous_const.mul hquad)
  exact hsum

/-- Consensus variable update objective over `θBar : V → ℝ` given zonal boundary angles `θ_M`. -/
noncomputable def consensusStepObj (ρ : ℝ) (μ : ∀ z : Z, ↥(boundaryNodes net part z) → ℝ)
    (θ_M : ∀ z : Z, ↥(boundaryNodes net part z) → ℝ) (θBar : V → ℝ) : ℝ :=
  ∑ z : Z, ∑ i : ↥(boundaryNodes net part z),
    (μ z i * (θBar i.1 - θ_M z i) + (ρ / 2) * (θBar i.1 - θ_M z i) ^ 2)

theorem consensusStepObj_def (ρ : ℝ) (μ : ∀ z : Z, ↥(boundaryNodes net part z) → ℝ)
    (θ_M : ∀ z : Z, ↥(boundaryNodes net part z) → ℝ) (θBar : V → ℝ) :
    consensusStepObj net part ρ μ θ_M θBar = ∑ z : Z, ∑ i : ↥(boundaryNodes net part z),
      (μ z i * (θBar i.1 - θ_M z i) + (ρ / 2) * (θBar i.1 - θ_M z i) ^ 2) := rfl

/-- Closed-form consensus update averaging `θ_M z i - μ z i / ρ` across zones sharing bus `v`. -/
noncomputable def consensusUpdate (ρ : ℝ) (μ : ∀ z : Z, ↥(boundaryNodes net part z) → ℝ)
    (θ_M : ∀ z : Z, ↥(boundaryNodes net part z) → ℝ) (v : V) : ℝ :=
  let zones_v := Finset.univ.filter (fun z : Z ↦ v ∈ boundaryNodes net part z)
  if zones_v.Nonempty then (∑ z : Z, if hv : v ∈ boundaryNodes net part z
    then θ_M z ⟨v, hv⟩ - μ z ⟨v, hv⟩ / ρ else 0) / (zones_v.card : ℝ) else 0

theorem consensusUpdate_def (ρ : ℝ) (μ : ∀ z : Z, ↥(boundaryNodes net part z) → ℝ)
    (θ_M : ∀ z : Z, ↥(boundaryNodes net part z) → ℝ) (v : V) :
    consensusUpdate net part ρ μ θ_M v =
      let zones_v := Finset.univ.filter (fun z : Z ↦ v ∈ boundaryNodes net part z)
      if zones_v.Nonempty then (∑ z : Z, if hv : v ∈ boundaryNodes net part z
        then θ_M z ⟨v, hv⟩ - μ z ⟨v, hv⟩ / ρ else 0) / (zones_v.card : ℝ) else 0 := rfl

/-- Joint continuity of `consensusUpdate` in `(μ, θ_M)`. -/
theorem continuous_consensusUpdate (ρ : ℝ) :
    Continuous (fun p : (∀ z : Z, ↥(boundaryNodes net part z) → ℝ) ×
        (∀ z : Z, ↥(boundaryNodes net part z) → ℝ) ↦
      consensusUpdate net part ρ p.1 p.2) := by
  refine continuous_pi fun v ↦ ?_
  simp_rw [consensusUpdate_def]
  by_cases hne : (Finset.univ.filter (fun z : Z ↦ v ∈ boundaryNodes net part z)).Nonempty
  · simp only [hne, ↓reduceIte]
    refine Continuous.div_const (continuous_finsetSum _ fun z _ ↦ ?_) _
    by_cases hv : v ∈ boundaryNodes net part z
    · simp only [hv, ↓reduceDIte]
      have hθz : Continuous (fun p : (∀ z : Z, ↥(boundaryNodes net part z) → ℝ) ×
          (∀ z : Z, ↥(boundaryNodes net part z) → ℝ) ↦ p.2 z ⟨v, hv⟩) :=
        (continuous_apply (⟨v, hv⟩ : ↥(boundaryNodes net part z))).comp
          ((continuous_apply z).comp continuous_snd)
      have hμz : Continuous (fun p : (∀ z : Z, ↥(boundaryNodes net part z) → ℝ) ×
          (∀ z : Z, ↥(boundaryNodes net part z) → ℝ) ↦ p.1 z ⟨v, hv⟩) :=
        (continuous_apply (⟨v, hv⟩ : ↥(boundaryNodes net part z))).comp
          ((continuous_apply z).comp continuous_fst)
      exact hθz.sub (hμz.div_const ρ)
    · simp only [hv, ↓reduceDIte]
      exact continuous_const
  · simp only [hne, ↓reduceIte]
    exact continuous_const

/-- Dual multiplier ascent update `μ_z^{k+1} = μ_z^k + ρ (θBar^{k+1} - θ_M^{k+1})` on `M_z`. -/
def dualUpdate (z : Z) (ρ : ℝ) (μ_z : ↥(boundaryNodes net part z) → ℝ) (θBar : V → ℝ)
    (θ_M : ↥(boundaryNodes net part z) → ℝ) (i : ↥(boundaryNodes net part z)) : ℝ :=
  μ_z i + ρ * (θBar i.1 - θ_M i)

@[simp, grind =] theorem dualUpdate_apply (z : Z) (ρ : ℝ)
    (μ_z : ↥(boundaryNodes net part z) → ℝ) (θBar : V → ℝ)
    (θ_M : ↥(boundaryNodes net part z) → ℝ) (i : ↥(boundaryNodes net part z)) :
    dualUpdate net part z ρ μ_z θBar θ_M i = μ_z i + ρ * (θBar i.1 - θ_M i) := rfl

/-- Joint continuity of `dualUpdate` in `(μ_z, θBar, θ_M)`. -/
theorem continuous_dualUpdate (z : Z) (ρ : ℝ) :
    Continuous (fun p : (↥(boundaryNodes net part z) → ℝ) × (V → ℝ) ×
        (↥(boundaryNodes net part z) → ℝ) ↦
      dualUpdate net part z ρ p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun i ↦ ?_
  simp_rw [dualUpdate_apply]
  exact ((continuous_apply i).comp continuous_fst).add
    (continuous_const.mul
      (((continuous_apply i.1).comp (continuous_fst.comp continuous_snd)).sub
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))))

/-- Regularity assumption for distributed DC-OPF: strictly convex and nonnegative-monotone
generation costs, nonnegative minimum generation bounds, compact convex grounded zonal feasible
sets `F_z`, and a nonempty interior for the reduced centralized feasible set. -/
structure BaseAssumption [DecidableEq E] (ref : V) (d : V → ℝ) : Prop where
  /-- Strictly positive second-order cost coefficients `c₂ i > 0`. -/ c₂_pos : ∀ i : V, 0 < net.c₂ i
  /-- Nonnegative first-order cost coefficients `c₁ i ≥ 0`. -/ c₁_nonneg : ∀ i : V, 0 ≤ net.c₁ i
  /-- Nonnegative lower generation bounds `pMin i ≥ 0`. -/ pMin_nonneg : ∀ i : V, 0 ≤ net.pMin i
  /-- Compactness of every zone's grounded feasible set `F_z`. -/
  zonal_compact : ∀ z : Z, IsCompact (zonalGroundedFeasibleSet net part ref z (fun i ↦ d i.1))
  /-- Convexity of every zone's grounded feasible set `F_z`. -/
  zonal_convex : ∀ z : Z, Convex ℝ (zonalGroundedFeasibleSet net part ref z (fun i ↦ d i.1))
  /-- Nonempty interior of the reduced centralized feasible set. -/
  reduced_interior_nonempty : (interior (net.reducedCentralFeasibleSet ref d)).Nonempty

end ADMMDefs

/-! ### 5. OPF Metric Adjacency and Query Sensitivities -/

section OPFAdjacencyDefs
variable {V Z : Type*} [Fintype V] [DecidableEq Z]

/-- Single-bus $\alpha$-adjacency of zonal load datasets `d_z, d'_z : ↥(part.domesticNodes z) → ℝ`,
expressed on `InformationTheory.CoordAlphaAdj`. -/
def opfLoadAdj (part : ZonalPartition V Z) (z : Z) (α : ℝ)
    (d_z d'_z : ↥(part.domesticNodes z) → ℝ) : Prop :=
  CoordAlphaAdj α d_z d'_z

theorem opfLoadAdj_def (part : ZonalPartition V Z) (z : Z) (α : ℝ)
    (d_z d'_z : ↥(part.domesticNodes z) → ℝ) :
    opfLoadAdj part z α d_z d'_z = CoordAlphaAdj α d_z d'_z := rfl

@[simp, grind =] theorem opfLoadAdj_iff (part : ZonalPartition V Z) (z : Z) (α : ℝ)
    (d_z d'_z : ↥(part.domesticNodes z) → ℝ) :
    opfLoadAdj part z α d_z d'_z ↔ CoordAlphaAdj α d_z d'_z := Iff.rfl

/-- $\ell_1$-ball $\alpha$-adjacency of zonal load datasets, expressed on
`InformationTheory.L1BallAdj`. -/
def opfLoadL1Adj (part : ZonalPartition V Z) (z : Z) (α : ℝ)
    (d_z d'_z : ↥(part.domesticNodes z) → ℝ) : Prop :=
  L1BallAdj α d_z d'_z

theorem opfLoadL1Adj_def (part : ZonalPartition V Z) (z : Z) (α : ℝ)
    (d_z d'_z : ↥(part.domesticNodes z) → ℝ) :
    opfLoadL1Adj part z α d_z d'_z = L1BallAdj α d_z d'_z := rfl

@[simp, grind =] theorem opfLoadL1Adj_iff (part : ZonalPartition V Z) (z : Z) (α : ℝ)
    (d_z d'_z : ↥(part.domesticNodes z) → ℝ) :
    opfLoadL1Adj part z α d_z d'_z ↔ L1BallAdj α d_z d'_z := Iff.rfl

end OPFAdjacencyDefs

section OPFSensitivityDefs
variable {V E Z : Type*} [Fintype V] [Fintype E] [Fintype Z] [DecidableEq V] [DecidableEq Z]

/-- Global $\ell_1$-sensitivity of a zonal boundary-angle query `q` on load universe `U` under
single-bus $\alpha$-adjacency. -/
noncomputable def opfGlobalSensitivity (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (z : Z) (U : Set (↥(part.domesticNodes z) → ℝ)) (α : ℝ)
    (q : (↥(part.domesticNodes z) → ℝ) → (↥(boundaryNodes net part z) → ℝ)) : ℝ :=
  globalL1Sensitivity U (opfLoadAdj part z α) q

theorem opfGlobalSensitivity_def (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (z : Z) (U : Set (↥(part.domesticNodes z) → ℝ)) (α : ℝ)
    (q : (↥(part.domesticNodes z) → ℝ) → (↥(boundaryNodes net part z) → ℝ)) :
    opfGlobalSensitivity net part z U α q = globalL1Sensitivity U (opfLoadAdj part z α) q := rfl

/-- Local $\ell_1$-sensitivity of a zonal boundary-angle query `q` at load dataset `d_z` on
load universe `U` under single-bus $\alpha$-adjacency. -/
noncomputable def opfLocalSensitivity (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (z : Z) (U : Set (↥(part.domesticNodes z) → ℝ)) (α : ℝ)
    (q : (↥(part.domesticNodes z) → ℝ) → (↥(boundaryNodes net part z) → ℝ))
    (d_z : ↥(part.domesticNodes z) → ℝ) : ℝ :=
  localL1Sensitivity U (opfLoadAdj part z α) q d_z

theorem opfLocalSensitivity_def (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (z : Z) (U : Set (↥(part.domesticNodes z) → ℝ)) (α : ℝ)
    (q : (↥(part.domesticNodes z) → ℝ) → (↥(boundaryNodes net part z) → ℝ))
    (d_z : ↥(part.domesticNodes z) → ℝ) :
    opfLocalSensitivity net part z U α q d_z = localL1Sensitivity U (opfLoadAdj part z α) q d_z :=
  rfl

end OPFSensitivityDefs

end Papers.arxiv_1910_10136

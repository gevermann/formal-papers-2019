module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Baumann, Sara Grundel, Philipp
   Sauerteig, and Karl Worthmann, "Surrogate Models in Bidirectional Optimization of Coupled
   Microgrids", arXiv:1911.04547 (v1), https://arxiv.org/abs/1911.04547. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix

/-!
# Upper-Level Energy Exchange Model for Coupled Microgrids

Formalization of the upper-level energy exchange network, feasible exchange sets, least-squares
objective, decoupling identity, global existence, time-step parallelization, $\varepsilon$-smoothed
constraints, and the 4-microgrid benchmark from Baumann et al. (*arXiv:1911.04547v1*).

## Main declarations

Inside `namespace Papers.arxiv_1911_04547`:

- **Network**: `UpperNetwork`, `UpperNetwork.eta_nonneg`, `UpperNetwork.eta_le_one`,
  `UpperNetwork.eta_apply_symm`, `UpperNetwork.eta_self`, `UpperNetwork.hasLine_refl`.
- **Topology & feasible sets**: `upperStageTopologySet`, `upperTopologySet`,
  `upperStageFeasibleSet`, `upperFeasibleSet`,
  `mul_le_zero_iff_eq_zero_of_mem_upperTopologySet`, `identityExchange`,
  `identityExchange_mem_upperFeasibleSet`, `isCompact_upperFeasibleSet`,
  `not_convex_upperFeasibleSet`, `convex_upperFeasibleSet_zero`,
  `convex_upperFeasibleSet_of_no_bidir`.
- **Objective & optimality**: `upperStageCost`, `upperCost`, `upperCost_identityExchange`,
  `IsUpperOptimal`, `exists_isUpperOptimal`, `isUpperOptimal_iff_forall_stage`.
- **Smoothed feasible sets**: `upperStageFeasibleSetEps`, `upperFeasibleSetEps`,
  `upperFeasibleSetEps_zero_eq`, `upperFeasibleSetEps_mono`,
  `identityExchange_mem_upperFeasibleSetEps`, `isCompact_upperFeasibleSetEps`,
  `exists_pos_product_mem_upperFeasibleSetEps`, `upperFeasibleSet_ssubset_upperFeasibleSetEps`,
  `upperFeasibleSetEps_eq_empty_of_neg`.
- **Section 5.2 benchmark**: `paperEta`, `paperAgentCount`, `paperHasLine`, `paperUpperNetwork`,
  `not_convex_upperFeasibleSet_paperUpperNetwork`, `exists_isUpperOptimal_paperUpperNetwork`,
  `exists_pos_product_mem_upperFeasibleSetEps_paperUpperNetwork`,
  `exists_strict_lt_identityExchange_paperUpperNetwork`.

## Source correspondence

`arxiv-version.tex` (`arXiv:1911.04547v1`): Section 2.1 (Eq. (1), Eq. (2), Eq. (2b), Eq. (2c)),
Section 2.2 decoupling identity, Section 2.3 (Eq. (7)), Section 5.2, and Remark 3.
-/

public section

namespace Papers.arxiv_1911_04547

open scoped Matrix

/-! ### Upper-level microgrid network -/

section UpperNetwork

/-- Upper-level network of `Xi` coupled microgrids with positive agent counts, reflexive
transmission-line relation, and symmetric `[0, 1]` efficiency matrix with unit diagonal. -/
@[ext] structure UpperNetwork (Xi : ℕ) where
  /-- Number of residential energy agents `I_κ` in microgrid `κ`. -/
  agentCount : Fin Xi → ℕ
  /-- Every microgrid contains at least one residential agent. -/
  agentCount_pos : ∀ κ, 0 < agentCount κ
  /-- Transmission-line connectivity relation from microgrid `ν` to microgrid `κ`. -/
  hasLine : Fin Xi → Fin Xi → Prop
  /-- Local power retention at each microgrid is always permitted. -/
  hasLine_self : ∀ κ, hasLine κ κ
  /-- Transmission efficiency matrix `η ∈ [0, 1]^{Xi × Xi}`. -/
  eta : Matrix (Fin Xi) (Fin Xi) ℝ
  /-- Every transmission efficiency lies in `[0, 1]`. -/
  eta_mem_Icc : ∀ ν κ, eta ν κ ∈ Set.Icc (0 : ℝ) 1
  /-- Transmission efficiencies are independent of direction (`ηᵀ = η`). -/
  eta_symm : etaᵀ = eta
  /-- Local retention incurs no transmission loss (`η_{κ,κ} = 1`). -/
  eta_diag : ∀ κ, eta κ κ = 1

variable {Xi : ℕ}

/-- Every transmission efficiency in `net.eta` is nonnegative. -/
theorem UpperNetwork.eta_nonneg (net : UpperNetwork Xi) (ν κ : Fin Xi) :
    0 ≤ net.eta ν κ := (net.eta_mem_Icc ν κ).1

/-- Every transmission efficiency in `net.eta` is at most `1`. -/
theorem UpperNetwork.eta_le_one (net : UpperNetwork Xi) (ν κ : Fin Xi) :
    net.eta ν κ ≤ 1 := (net.eta_mem_Icc ν κ).2

/-- Symmetry of entries `net.eta κ ν = net.eta ν κ`. -/
theorem UpperNetwork.eta_apply_symm (net : UpperNetwork Xi) (ν κ : Fin Xi) :
    net.eta κ ν = net.eta ν κ := by
  simpa [Matrix.transpose_apply] using congrFun (congrFun net.eta_symm ν) κ

/-- Diagonal efficiency `net.eta κ κ = 1`. -/
@[simp, grind =]
theorem UpperNetwork.eta_self (net : UpperNetwork Xi) (κ : Fin Xi) :
    net.eta κ κ = 1 := net.eta_diag κ

/-- Every microgrid has a self-line for local demand retention. -/
@[simp]
theorem UpperNetwork.hasLine_refl (net : UpperNetwork Xi) (κ : Fin Xi) :
    net.hasLine κ κ := net.hasLine_self κ

end UpperNetwork

/-! ### Topology and feasible exchange sets -/

section FeasibleSets

variable {Xi : ℕ}

/-- Single-stage grid topology set: `[0, 1]^{Xi × Xi}` matrices vanishing off transmission lines. -/
@[expose] def upperStageTopologySet (net : UpperNetwork Xi) : Set (Matrix (Fin Xi) (Fin Xi) ℝ) :=
  {δ | (∀ ν κ, δ ν κ ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ ν κ, ¬ net.hasLine ν κ → δ ν κ = 0}

/-- Definitional unfolding of `upperStageTopologySet`. -/
theorem upperStageTopologySet_def (net : UpperNetwork Xi) : upperStageTopologySet net =
    {δ | (∀ ν κ, δ ν κ ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ ν κ, ¬ net.hasLine ν κ → δ ν κ = 0} := rfl

/-- Membership characterization for `upperStageTopologySet`. -/
@[simp, grind =]
theorem mem_upperStageTopologySet_iff {net : UpperNetwork Xi} {δ_n : Matrix (Fin Xi) (Fin Xi) ℝ} :
    δ_n ∈ upperStageTopologySet net ↔ (∀ ν κ, 0 ≤ δ_n ν κ) ∧ (∀ ν κ, δ_n ν κ ≤ 1) ∧
      ∀ ν κ, ¬ net.hasLine ν κ → δ_n ν κ = 0 := by
  simp only [upperStageTopologySet, Set.mem_ofPred_eq, Set.mem_Icc, forall_and, and_assoc]

/-- Horizon-`N` topology set `Δ` of exchange policies in `upperStageTopologySet net`. -/
@[expose] def upperTopologySet (net : UpperNetwork Xi) (N : ℕ) :
    Set (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) := {δ | ∀ n : Fin N, δ n ∈ upperStageTopologySet net}

/-- Definitional unfolding of `upperTopologySet`. -/
theorem upperTopologySet_def (net : UpperNetwork Xi) (N : ℕ) :
    upperTopologySet net N = {δ | ∀ n : Fin N, δ n ∈ upperStageTopologySet net} := rfl

/-- Stagewise characterization of membership in `upperTopologySet`. -/
theorem mem_upperTopologySet_iff_forall_stage {net : UpperNetwork Xi} {N : ℕ}
    {δ : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ} :
    δ ∈ upperTopologySet net N ↔ ∀ n : Fin N, δ n ∈ upperStageTopologySet net := Iff.rfl

/-- Membership characterization for `upperTopologySet`. -/
@[simp, grind =]
theorem mem_upperTopologySet_iff {net : UpperNetwork Xi} {N : ℕ}
    {δ : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ} :
    δ ∈ upperTopologySet net N ↔ (∀ n ν κ, 0 ≤ δ n ν κ) ∧ (∀ n ν κ, δ n ν κ ≤ 1) ∧
      ∀ n ν κ, ¬ net.hasLine ν κ → δ n ν κ = 0 := by
  simp only [mem_upperTopologySet_iff_forall_stage, mem_upperStageTopologySet_iff, forall_and]

/-- Product-set representation of `upperTopologySet net N`. -/
theorem upperTopologySet_eq_univ_pi (net : UpperNetwork Xi) (N : ℕ) :
    upperTopologySet net N = Set.univ.pi (fun _ : Fin N ↦ upperStageTopologySet net) := by
  ext δ; simp only [Set.mem_univ_pi, mem_upperTopologySet_iff_forall_stage]

/-- Single-stage upper-level feasible set: topology-admissible matrices with unit row sums and
one-way flow `δ ν κ * δ κ ν ≤ 0` for `ν ≠ κ`. -/
@[expose] def upperStageFeasibleSet (net : UpperNetwork Xi) : Set (Matrix (Fin Xi) (Fin Xi) ℝ) :=
  {δ | δ ∈ upperStageTopologySet net ∧ (∀ ν, ∑ κ, δ ν κ = 1) ∧ ∀ ν κ, ν ≠ κ → δ ν κ * δ κ ν ≤ 0}

/-- Definitional unfolding of `upperStageFeasibleSet`. -/
theorem upperStageFeasibleSet_def (net : UpperNetwork Xi) : upperStageFeasibleSet net =
    {δ | δ ∈ upperStageTopologySet net ∧ (∀ ν, ∑ κ, δ ν κ = 1) ∧
      ∀ ν κ, ν ≠ κ → δ ν κ * δ κ ν ≤ 0} := rfl

/-- Membership characterization for `upperStageFeasibleSet`. -/
@[simp, grind =]
theorem mem_upperStageFeasibleSet_iff {net : UpperNetwork Xi} {δ_n : Matrix (Fin Xi) (Fin Xi) ℝ} :
    δ_n ∈ upperStageFeasibleSet net ↔ (∀ ν κ, 0 ≤ δ_n ν κ) ∧ (∀ ν κ, δ_n ν κ ≤ 1) ∧
      (∀ ν κ, ¬ net.hasLine ν κ → δ_n ν κ = 0) ∧ (∀ ν, ∑ κ, δ_n ν κ = 1) ∧
      ∀ ν κ, ν ≠ κ → δ_n ν κ * δ_n κ ν ≤ 0 := by
  simp only [upperStageFeasibleSet, Set.mem_ofPred_eq, mem_upperStageTopologySet_iff, and_assoc]

/-- Horizon-`N` upper-level feasible set `𝔻^δ` of exchange policies satisfying topology,
row-sum conservation, and one-way flow constraints at every time step. -/
@[expose] def upperFeasibleSet (net : UpperNetwork Xi) (N : ℕ) :
    Set (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :=
  {δ | δ ∈ upperTopologySet net N ∧ (∀ n ν, ∑ κ, δ n ν κ = 1) ∧
    ∀ n ν κ, ν ≠ κ → δ n ν κ * δ n κ ν ≤ 0}

/-- Definitional unfolding of `upperFeasibleSet`. -/
theorem upperFeasibleSet_def (net : UpperNetwork Xi) (N : ℕ) : upperFeasibleSet net N =
    {δ | δ ∈ upperTopologySet net N ∧ (∀ n ν, ∑ κ, δ n ν κ = 1) ∧
      ∀ n ν κ, ν ≠ κ → δ n ν κ * δ n κ ν ≤ 0} := rfl

/-- Stagewise characterization of membership in `upperFeasibleSet`. -/
theorem mem_upperFeasibleSet_iff_forall_stage {net : UpperNetwork Xi} {N : ℕ}
    {δ : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ} :
    δ ∈ upperFeasibleSet net N ↔ ∀ n : Fin N, δ n ∈ upperStageFeasibleSet net := by
  simp only [upperFeasibleSet, Set.mem_ofPred_eq, mem_upperTopologySet_iff_forall_stage,
    upperStageFeasibleSet, forall_and]

/-- Membership characterization for `upperFeasibleSet`. -/
@[simp, grind =]
theorem mem_upperFeasibleSet_iff {net : UpperNetwork Xi} {N : ℕ}
    {δ : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ} :
    δ ∈ upperFeasibleSet net N ↔ (∀ n ν κ, 0 ≤ δ n ν κ) ∧ (∀ n ν κ, δ n ν κ ≤ 1) ∧
      (∀ n ν κ, ¬ net.hasLine ν κ → δ n ν κ = 0) ∧ (∀ n ν, ∑ κ, δ n ν κ = 1) ∧
      ∀ n ν κ, ν ≠ κ → δ n ν κ * δ n κ ν ≤ 0 := by
  simp only [upperFeasibleSet, Set.mem_ofPred_eq, mem_upperTopologySet_iff, and_assoc]

/-- Product-set representation of `upperFeasibleSet net N`. -/
theorem upperFeasibleSet_eq_univ_pi (net : UpperNetwork Xi) (N : ℕ) :
    upperFeasibleSet net N = Set.univ.pi (fun _ : Fin N ↦ upperStageFeasibleSet net) := by
  ext δ; simp only [Set.mem_univ_pi, mem_upperFeasibleSet_iff_forall_stage]

/-- Every feasible exchange policy belongs to `upperTopologySet net N`. -/
theorem upperFeasibleSet_subset_upperTopologySet (net : UpperNetwork Xi) (N : ℕ) :
    upperFeasibleSet net N ⊆ upperTopologySet net N := fun _ h ↦ h.1

private lemma mul_le_zero_iff_eq_zero_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ 0 ↔ a = 0 ∨ b = 0 :=
  ⟨fun h ↦ mul_eq_zero.mp (le_antisymm h (mul_nonneg ha hb)), by rintro (rfl | rfl) <;> simp⟩

/-- On `upperStageTopologySet`, `δ_n ν κ * δ_n κ ν ≤ 0` iff `δ_n ν κ = 0 ∨ δ_n κ ν = 0`. -/
theorem mul_le_zero_iff_eq_zero_of_mem_upperStageTopologySet {net : UpperNetwork Xi}
    {δ_n : Matrix (Fin Xi) (Fin Xi) ℝ} (hδ : δ_n ∈ upperStageTopologySet net) (ν κ : Fin Xi) :
    δ_n ν κ * δ_n κ ν ≤ 0 ↔ δ_n ν κ = 0 ∨ δ_n κ ν = 0 :=
  let h := (mem_upperStageTopologySet_iff.mp hδ).1
  mul_le_zero_iff_eq_zero_of_nonneg (h ν κ) (h κ ν)

/-- On `upperTopologySet`, `δ n ν κ * δ n κ ν ≤ 0` iff `δ n ν κ = 0 ∨ δ n κ ν = 0`. -/
theorem mul_le_zero_iff_eq_zero_of_mem_upperTopologySet {net : UpperNetwork Xi} {N : ℕ}
    {δ : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ} (hδ : δ ∈ upperTopologySet net N)
    (n : Fin N) (ν κ : Fin Xi) : δ n ν κ * δ n κ ν ≤ 0 ↔ δ n ν κ = 0 ∨ δ n κ ν = 0 :=
  mul_le_zero_iff_eq_zero_of_mem_upperStageTopologySet
    (mem_upperTopologySet_iff_forall_stage.mp hδ n) ν κ

/-- Characterization of `upperFeasibleSet` replacing `δ n ν κ * δ n κ ν ≤ 0` by
`δ n ν κ = 0 ∨ δ n κ ν = 0`. -/
theorem mem_upperFeasibleSet_iff_eq_zero_or {net : UpperNetwork Xi} {N : ℕ}
    {δ : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ} :
    δ ∈ upperFeasibleSet net N ↔ δ ∈ upperTopologySet net N ∧ (∀ n ν, ∑ κ, δ n ν κ = 1) ∧
      ∀ n ν κ, ν ≠ κ → δ n ν κ = 0 ∨ δ n κ ν = 0 :=
  ⟨fun ⟨hT, hs, ho⟩ ↦ ⟨hT, hs, fun n ν κ hn ↦
    (mul_le_zero_iff_eq_zero_of_mem_upperTopologySet hT n ν κ).mp (ho n ν κ hn)⟩,
   fun ⟨hT, hs, ho⟩ ↦ ⟨hT, hs, fun n ν κ hn ↦
    (mul_le_zero_iff_eq_zero_of_mem_upperTopologySet hT n ν κ).mpr (ho n ν κ hn)⟩⟩

/-- Identity exchange policy `δ(n) = I_Xi` corresponding to decoupled microgrid operation. -/
@[expose]
noncomputable def identityExchange (Xi N : ℕ) : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ := fun _ ↦ 1

/-- Definitional unfolding of `identityExchange`. -/
theorem identityExchange_def (Xi N : ℕ) :
    identityExchange Xi N = fun _ ↦ (1 : Matrix (Fin Xi) (Fin Xi) ℝ) := rfl

/-- Time-step evaluation of `identityExchange`. -/
@[simp, grind =]
theorem identityExchange_apply (Xi N : ℕ) (n : Fin N) :
    identityExchange Xi N n = (1 : Matrix (Fin Xi) (Fin Xi) ℝ) := rfl

/-- Entrywise evaluation of `identityExchange`. -/
@[grind =]
theorem identityExchange_entry (Xi N : ℕ) (n : Fin N) (ν κ : Fin Xi) :
    identityExchange Xi N n ν κ = if ν = κ then 1 else 0 := by simp [Matrix.one_apply]

/-- The identity matrix belongs to `upperStageTopologySet net`. -/
theorem one_mem_upperStageTopologySet (net : UpperNetwork Xi) :
    (1 : Matrix (Fin Xi) (Fin Xi) ℝ) ∈ upperStageTopologySet net :=
  mem_upperStageTopologySet_iff.mpr
    ⟨fun ν κ ↦ by by_cases h : ν = κ <;> simp [Matrix.one_apply, h],
     fun ν κ ↦ by by_cases h : ν = κ <;> simp [Matrix.one_apply, h],
     fun ν κ hno ↦ by simp [show ν ≠ κ from fun h ↦ hno (h ▸ net.hasLine_self ν)]⟩

/-- The identity matrix belongs to `upperStageFeasibleSet net`. -/
theorem one_mem_upperStageFeasibleSet (net : UpperNetwork Xi) :
    (1 : Matrix (Fin Xi) (Fin Xi) ℝ) ∈ upperStageFeasibleSet net :=
  ⟨one_mem_upperStageTopologySet net, fun _ ↦ by simp [Matrix.one_apply],
    fun _ _ h ↦ by simp [Matrix.one_apply, h]⟩

/-- The identity exchange policy belongs to `upperTopologySet net N`. -/
theorem identityExchange_mem_upperTopologySet (net : UpperNetwork Xi) (N : ℕ) :
    identityExchange Xi N ∈ upperTopologySet net N :=
  mem_upperTopologySet_iff_forall_stage.mpr fun _ ↦ one_mem_upperStageTopologySet net

/-- The identity exchange policy belongs to `upperFeasibleSet net N`. -/
theorem identityExchange_mem_upperFeasibleSet (net : UpperNetwork Xi) (N : ℕ) :
    identityExchange Xi N ∈ upperFeasibleSet net N :=
  mem_upperFeasibleSet_iff_forall_stage.mpr fun _ ↦ one_mem_upperStageFeasibleSet net

/-- Every horizon-`N` feasible exchange set is nonempty. -/
theorem nonempty_upperFeasibleSet (net : UpperNetwork Xi) (N : ℕ) :
    (upperFeasibleSet net N).Nonempty := ⟨_, identityExchange_mem_upperFeasibleSet net N⟩

private lemma isClosed_forall₂_imp {Xi : ℕ} (P : Fin Xi → Fin Xi → Prop)
    (S : Fin Xi → Fin Xi → Set (Matrix (Fin Xi) (Fin Xi) ℝ)) (hS : ∀ ν κ, IsClosed (S ν κ)) :
    IsClosed {δ : Matrix (Fin Xi) (Fin Xi) ℝ | ∀ ν κ, P ν κ → δ ∈ S ν κ} := by
  classical
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun ν ↦ isClosed_iInter fun κ ↦ ?_
  by_cases h : P ν κ <;> simp [h, hS ν κ]

/-- Compactness of `upperStageTopologySet net`. -/
theorem isCompact_upperStageTopologySet (net : UpperNetwork Xi) :
    IsCompact (upperStageTopologySet net) := by
  rw [show upperStageTopologySet net =
      ((Set.Icc (0 : ℝ) 1).matrix : Set (Matrix (Fin Xi) (Fin Xi) ℝ)) ∩
        {δ | ∀ ν κ, ¬ net.hasLine ν κ → δ ν κ = 0} from by
    ext δ; simp [upperStageTopologySet, Set.mem_matrix]]
  exact isCompact_Icc.matrix.inter_right (isClosed_forall₂_imp _ _ fun ν κ ↦
    isClosed_eq (continuous_id.matrix_elem ν κ) continuous_const)

/-- Compactness of `upperTopologySet net N`. -/
theorem isCompact_upperTopologySet (net : UpperNetwork Xi) (N : ℕ) :
    IsCompact (upperTopologySet net N) :=
  upperTopologySet_eq_univ_pi net N ▸ isCompact_univ_pi fun _ ↦ isCompact_upperStageTopologySet net

private lemma isCompact_upperStage_constraints {Xi : ℕ} (net : UpperNetwork Xi) (eps : ℝ) :
    IsCompact (upperStageTopologySet net ∩
      ({δ : Matrix (Fin Xi) (Fin Xi) ℝ | ∀ ν, ∑ κ, δ ν κ = 1} ∩
        {δ | ∀ ν κ, ν ≠ κ → δ κ ν * δ ν κ ≤ eps})) := by
  refine (isCompact_upperStageTopologySet net).inter_right (IsClosed.inter ?_ ?_)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun ν ↦ isClosed_eq
      (continuous_finsetSum _ fun κ _ ↦ continuous_id.matrix_elem ν κ) continuous_const
  · exact isClosed_forall₂_imp _ _ fun ν κ ↦ isClosed_le
      ((continuous_id.matrix_elem κ ν).mul (continuous_id.matrix_elem ν κ)) continuous_const

/-- Compactness of `upperStageFeasibleSet net`. -/
theorem isCompact_upperStageFeasibleSet (net : UpperNetwork Xi) :
    IsCompact (upperStageFeasibleSet net) := by
  rw [show upperStageFeasibleSet net = upperStageTopologySet net ∩
      ({δ : Matrix (Fin Xi) (Fin Xi) ℝ | ∀ ν, ∑ κ, δ ν κ = 1} ∩
        {δ | ∀ ν κ, ν ≠ κ → δ κ ν * δ ν κ ≤ 0}) from by
    ext δ; simp only [upperStageFeasibleSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ν κ hne ↦ by
      simpa [mul_comm] using h ν κ hne, fun h ν κ hne ↦ by simpa [mul_comm] using h ν κ hne⟩]
  exact isCompact_upperStage_constraints net 0

/-- Compactness of `upperFeasibleSet net N`. -/
theorem isCompact_upperFeasibleSet (net : UpperNetwork Xi) (N : ℕ) :
    IsCompact (upperFeasibleSet net N) :=
  upperFeasibleSet_eq_univ_pi net N ▸ isCompact_univ_pi fun _ ↦ isCompact_upperStageFeasibleSet net

/-- Closedness of `upperFeasibleSet net N`. -/
theorem isClosed_upperFeasibleSet (net : UpperNetwork Xi) (N : ℕ) :
    IsClosed (upperFeasibleSet net N) := (isCompact_upperFeasibleSet net N).isClosed

private noncomputable def sendAllMatrix {Xi : ℕ} (ν κ : Fin Xi) : Matrix (Fin Xi) (Fin Xi) ℝ :=
  Matrix.of fun i j ↦ if i = ν then (if j = κ then 1 else 0) else if i = j then 1 else 0

private lemma sendAllMatrix_eq_zero_of {Xi : ℕ} (ν κ : Fin Xi) {i j : Fin Xi}
    (hij : i ≠ j) (h1 : ¬ (i = ν ∧ j = κ)) : sendAllMatrix ν κ i j = 0 := by
  dsimp [sendAllMatrix]
  by_cases hi : i = ν
  · simp [hi, show j ≠ κ from fun h ↦ h1 ⟨hi, h⟩]
  · simp [hi, hij]

private lemma sendAllMatrix_mem_upperStageFeasibleSet {Xi : ℕ} (net : UpperNetwork Xi)
    {ν κ : Fin Xi} (hne : ν ≠ κ) (hLine : net.hasLine ν κ) :
    sendAllMatrix ν κ ∈ upperStageFeasibleSet net := by
  rw [mem_upperStageFeasibleSet_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hno ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp [sendAllMatrix]; split_ifs <;> norm_num
  · dsimp [sendAllMatrix]; split_ifs <;> norm_num
  · by_cases hij : i = j
    · by_cases hi : i = ν
      · simp [sendAllMatrix, hi, show j ≠ κ from fun h ↦ hne (hi ▸ hij ▸ h)]
      · exact False.elim (hno (hij ▸ net.hasLine_self i))
    · by_cases h1 : i = ν ∧ j = κ
      · exact False.elim (hno (h1.1 ▸ h1.2 ▸ hLine))
      · exact sendAllMatrix_eq_zero_of ν κ hij h1
  · dsimp [sendAllMatrix]; by_cases hi : i = ν <;> simp [hi]
  · by_cases h1 : i = ν ∧ j = κ
    · simp [sendAllMatrix_eq_zero_of ν κ hij.symm fun h ↦ hne (h1.1.symm.trans h.2)]
    · simp [sendAllMatrix_eq_zero_of ν κ hij h1]

/-- Non-convexity of `upperFeasibleSet net N` whenever `1 ≤ N` and two distinct microgrids have a
bidirectional transmission line. -/
theorem not_convex_upperFeasibleSet (net : UpperNetwork Xi) {N : ℕ} (hN : 1 ≤ N)
    {ν κ : Fin Xi} (hνκ : ν ≠ κ) (h1 : net.hasLine ν κ) (h2 : net.hasLine κ ν) :
    ¬ Convex ℝ (upperFeasibleSet net N) := by
  intro hc
  have hMid := hc (mem_upperFeasibleSet_iff_forall_stage.mpr fun _ ↦
      sendAllMatrix_mem_upperStageFeasibleSet net hνκ h1)
    (mem_upperFeasibleSet_iff_forall_stage.mpr fun _ ↦
      sendAllMatrix_mem_upperStageFeasibleSet net hνκ.symm h2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hProd := (mem_upperStageFeasibleSet_iff.mp
    (mem_upperFeasibleSet_iff_forall_stage.mp hMid ⟨0, hN⟩)).2.2.2.2 ν κ hνκ
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    sendAllMatrix, Matrix.of_apply, ↓reduceIte, hνκ, hνκ.symm, mul_one, mul_zero,
    add_zero, zero_add] at hProd
  norm_num at hProd

/-- Non-convexity of `upperStageFeasibleSet net` whenever two distinct microgrids have a
bidirectional transmission line. -/
theorem not_convex_upperStageFeasibleSet (net : UpperNetwork Xi) {ν κ : Fin Xi}
    (hνκ : ν ≠ κ) (h1 : net.hasLine ν κ) (h2 : net.hasLine κ ν) :
    ¬ Convex ℝ (upperStageFeasibleSet net) :=
  fun hc ↦ not_convex_upperFeasibleSet net (N := 1) le_rfl hνκ h1 h2
    (upperFeasibleSet_eq_univ_pi net 1 ▸ convex_pi fun _ _ ↦ hc)

/-- Sharpness of `1 ≤ N` in `not_convex_upperFeasibleSet`: `upperFeasibleSet net 0` is convex.
-/
theorem convex_upperFeasibleSet_zero (net : UpperNetwork Xi) : Convex ℝ (upperFeasibleSet net 0) :=
  fun _ _ _ _ _ _ _ _ _ ↦ mem_upperFeasibleSet_iff_forall_stage.mpr fun n ↦ Fin.elim0 n

/-- Sharpness of the bidirectional-line hypothesis in `not_convex_upperFeasibleSet`: without
bidirectional lines between distinct microgrids, `upperFeasibleSet net N` is convex. -/
theorem convex_upperFeasibleSet_of_no_bidir (net : UpperNetwork Xi) (N : ℕ)
    (hno : ∀ ν κ : Fin Xi, ν ≠ κ → ¬ (net.hasLine ν κ ∧ net.hasLine κ ν)) :
    Convex ℝ (upperFeasibleSet net N) := by
  intro x hx y hy a b ha hb hab; rw [mem_upperFeasibleSet_iff] at hx hy ⊢
  refine ⟨fun n ν κ ↦ add_nonneg (mul_nonneg ha (hx.1 n ν κ)) (mul_nonneg hb (hy.1 n ν κ)),
    fun n ν κ ↦ ?_, fun n ν κ hl ↦ ?_, fun n ν ↦ ?_, fun n ν κ hne ↦ ?_⟩
  · simpa [hab] using add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 n ν κ) ha)
      (mul_le_mul_of_nonneg_left (hy.2.1 n ν κ) hb)
  · simp [hx.2.2.1 n ν κ hl, hy.2.2.1 n ν κ hl]
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2.2.1 n ν, hy.2.2.2.1 n ν, hab]
  · by_cases h1 : net.hasLine ν κ
    · have h2 : ¬ net.hasLine κ ν := fun h2 ↦ hno ν κ hne ⟨h1, h2⟩
      simp [hx.2.2.1 n κ ν h2, hy.2.2.1 n κ ν h2]
    · simp [hx.2.2.1 n ν κ h1, hy.2.2.1 n ν κ h1]

end FeasibleSets

/-! ### Upper-level objective, decoupling identity, and optimality -/

section ObjectiveAndOptimality

variable {Xi : ℕ}

/-- Single-stage least-squares upper-level objective at a time step `n`. -/
@[expose] noncomputable def upperStageCost (net : UpperNetwork Xi) (zetaBar_n : ℝ)
    (zBar_n : Fin Xi → ℝ) (delta_n : Matrix (Fin Xi) (Fin Xi) ℝ) : ℝ :=
  ∑ κ : Fin Xi, (zetaBar_n * (net.agentCount κ : ℝ) -
    ∑ ν : Fin Xi, delta_n ν κ * net.eta ν κ * (net.agentCount ν : ℝ) * zBar_n ν) ^ 2

/-- Definitional unfolding of `upperStageCost`. -/
theorem upperStageCost_def (net : UpperNetwork Xi) (zetaBar_n : ℝ) (zBar_n : Fin Xi → ℝ)
    (delta_n : Matrix (Fin Xi) (Fin Xi) ℝ) : upperStageCost net zetaBar_n zBar_n delta_n =
      ∑ κ : Fin Xi, (zetaBar_n * (net.agentCount κ : ℝ) -
        ∑ ν : Fin Xi, delta_n ν κ * net.eta ν κ * (net.agentCount ν : ℝ) * zBar_n ν) ^ 2 := rfl

/-- Nonnegativity of `upperStageCost`. -/
theorem upperStageCost_nonneg (net : UpperNetwork Xi) (zetaBar_n : ℝ) (zBar_n : Fin Xi → ℝ)
    (delta_n : Matrix (Fin Xi) (Fin Xi) ℝ) : 0 ≤ upperStageCost net zetaBar_n zBar_n delta_n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Single-stage cost at the identity matrix `(1 : Matrix (Fin Xi) (Fin Xi) ℝ)`. -/
@[simp, grind =]
theorem upperStageCost_one (net : UpperNetwork Xi) (zetaBar_n : ℝ) (zBar_n : Fin Xi → ℝ) :
    upperStageCost net zetaBar_n zBar_n 1 =
      ∑ κ : Fin Xi, (net.agentCount κ : ℝ) ^ 2 * (zetaBar_n - zBar_n κ) ^ 2 := by
  rw [upperStageCost_def]; refine Finset.sum_congr rfl fun κ _ ↦ ?_
  have hsum : (∑ ν : Fin Xi, (1 : Matrix (Fin Xi) (Fin Xi) ℝ) ν κ *
      net.eta ν κ * (net.agentCount ν : ℝ) * zBar_n ν) = (net.agentCount κ : ℝ) * zBar_n κ := by
    simp [Matrix.one_apply]
  rw [hsum]; ring

/-- Continuity of `upperStageCost net zetaBar_n zBar_n` in the stage exchange matrix. -/
theorem continuous_upperStageCost (net : UpperNetwork Xi) (zetaBar_n : ℝ) (zBar_n : Fin Xi → ℝ) :
    Continuous (upperStageCost net zetaBar_n zBar_n) := by
  unfold upperStageCost
  exact continuous_finsetSum _ fun κ _ ↦ Continuous.pow (continuous_const.sub
    (continuous_finsetSum _ fun ν _ ↦
      (((continuous_id.matrix_elem ν κ).mul continuous_const).mul continuous_const).mul
        continuous_const)) 2

/-- Upper-level objective `𝓙(z̄, δ)` over a horizon of length `N`. -/
@[expose] noncomputable def upperCost (net : UpperNetwork Xi) {N : ℕ} (zetaBar : Fin N → ℝ)
    (zBar : Fin Xi → Fin N → ℝ) (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) : ℝ :=
  ∑ n : Fin N, upperStageCost net (zetaBar n) (fun ν ↦ zBar ν n) (delta n)

/-- Definitional unfolding of `upperCost` as a sum of stage costs. -/
theorem upperCost_def (net : UpperNetwork Xi) {N : ℕ} (zetaBar : Fin N → ℝ)
    (zBar : Fin Xi → Fin N → ℝ) (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    upperCost net zetaBar zBar delta =
      ∑ n : Fin N, upperStageCost net (zetaBar n) (fun ν ↦ zBar ν n) (delta n) := rfl

/-- Explicit double-sum expansion of `upperCost`. -/
theorem upperCost_eq_sum (net : UpperNetwork Xi) {N : ℕ} (zetaBar : Fin N → ℝ)
    (zBar : Fin Xi → Fin N → ℝ) (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    upperCost net zetaBar zBar delta = ∑ n : Fin N, ∑ κ : Fin Xi,
      (zetaBar n * (net.agentCount κ : ℝ) -
        ∑ ν : Fin Xi, delta n ν κ * net.eta ν κ * (net.agentCount ν : ℝ) * zBar ν n) ^ 2 := rfl

/-- Nonnegativity of `upperCost`. -/
theorem upperCost_nonneg (net : UpperNetwork Xi) {N : ℕ} (zetaBar : Fin N → ℝ)
    (zBar : Fin Xi → Fin N → ℝ) (delta : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    0 ≤ upperCost net zetaBar zBar delta :=
  Finset.sum_nonneg fun n _ ↦ upperStageCost_nonneg net (zetaBar n) (fun ν ↦ zBar ν n) (delta n)

/-- Continuity of `upperCost net zetaBar zBar` in the exchange policy `delta`. -/
theorem continuous_upperCost (net : UpperNetwork Xi) {N : ℕ} (zetaBar : Fin N → ℝ)
    (zBar : Fin Xi → Fin N → ℝ) : Continuous (upperCost net zetaBar zBar) := by
  unfold upperCost
  exact continuous_finsetSum _ fun n _ ↦
    (continuous_upperStageCost net (zetaBar n) (fun ν ↦ zBar ν n)).comp (continuous_apply n)

/-- Decoupling identity: evaluating `upperCost` at `identityExchange Xi N` decomposes the objective
into per-microgrid quadratic tracking errors weighted by `(net.agentCount κ) ^ 2`. -/
theorem upperCost_identityExchange (net : UpperNetwork Xi) {N : ℕ} (zetaBar : Fin N → ℝ)
    (zBar : Fin Xi → Fin N → ℝ) :
    upperCost net zetaBar zBar (identityExchange Xi N) =
      ∑ κ : Fin Xi, (net.agentCount κ : ℝ) ^ 2 * ∑ n : Fin N, (zetaBar n - zBar κ n) ^ 2 := by
  rw [upperCost_def]; simp only [identityExchange_apply, upperStageCost_one]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun κ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Global optimality predicate for an upper-level exchange policy `deltaStar` on
`upperFeasibleSet net N`. -/
@[expose] def IsUpperOptimal (net : UpperNetwork Xi) {N : ℕ} (zetaBar : Fin N → ℝ)
    (zBar : Fin Xi → Fin N → ℝ) (deltaStar : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) : Prop :=
  deltaStar ∈ upperFeasibleSet net N ∧
    IsMinOn (upperCost net zetaBar zBar) (upperFeasibleSet net N) deltaStar

/-- Definitional unfolding of `IsUpperOptimal`. -/
theorem isUpperOptimal_def (net : UpperNetwork Xi) {N : ℕ} (zetaBar : Fin N → ℝ)
    (zBar : Fin Xi → Fin N → ℝ) (deltaStar : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    IsUpperOptimal net zetaBar zBar deltaStar ↔ deltaStar ∈ upperFeasibleSet net N ∧
      IsMinOn (upperCost net zetaBar zBar) (upperFeasibleSet net N) deltaStar := Iff.rfl

/-- Expanded characterization of `IsUpperOptimal`. -/
theorem isUpperOptimal_iff {net : UpperNetwork Xi} {N : ℕ} {zetaBar : Fin N → ℝ}
    {zBar : Fin Xi → Fin N → ℝ} {deltaStar : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ} :
    IsUpperOptimal net zetaBar zBar deltaStar ↔
      deltaStar ∈ upperFeasibleSet net N ∧ ∀ delta ∈ upperFeasibleSet net N,
        upperCost net zetaBar zBar deltaStar ≤ upperCost net zetaBar zBar delta := Iff.rfl

/-- Global existence of an optimal upper-level exchange policy via compactness and continuity. -/
theorem exists_isUpperOptimal (net : UpperNetwork Xi) {N : ℕ} (zetaBar : Fin N → ℝ)
    (zBar : Fin Xi → Fin N → ℝ) : ∃ deltaStar, IsUpperOptimal net zetaBar zBar deltaStar :=
  (isCompact_upperFeasibleSet net N).exists_isMinOn
    (nonempty_upperFeasibleSet net N) (continuous_upperCost net zetaBar zBar).continuousOn

/-- Time-step parallelization (Remark 3): global optimality over horizon `N` is equivalent to
stagewise optimality in `upperStageFeasibleSet net` at every `n : Fin N`. -/
theorem isUpperOptimal_iff_forall_stage (net : UpperNetwork Xi) {N : ℕ}
    (zetaBar : Fin N → ℝ) (zBar : Fin Xi → Fin N → ℝ)
    (deltaStar : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :
    IsUpperOptimal net zetaBar zBar deltaStar ↔ ∀ n : Fin N,
      deltaStar n ∈ upperStageFeasibleSet net ∧
        IsMinOn (upperStageCost net (zetaBar n) (fun ν ↦ zBar ν n))
          (upperStageFeasibleSet net) (deltaStar n) := by
  classical
  let sc (m : Fin N) := upperStageCost net (zetaBar m) (fun ν ↦ zBar ν m)
  refine ⟨fun ⟨hmem, hmin⟩ n ↦ ⟨mem_upperFeasibleSet_iff_forall_stage.mp hmem n, fun d hd ↦ ?_⟩,
    fun hall ↦ ⟨mem_upperFeasibleSet_iff_forall_stage.mpr fun n ↦ (hall n).1, fun delta hdelta ↦
      Finset.sum_le_sum fun n _ ↦ (hall n).2 (mem_upperFeasibleSet_iff_forall_stage.mp hdelta n)⟩⟩
  have hle : (∑ m : Fin N, sc m (deltaStar m)) ≤
      ∑ m : Fin N, sc m (Function.update deltaStar n d m) :=
    hmin (mem_upperFeasibleSet_iff_forall_stage.mpr fun m ↦ by
      by_cases hm : m = n
      · subst hm; simpa using hd
      · simp [Function.update_of_ne hm, mem_upperFeasibleSet_iff_forall_stage.mp hmem m])
  have hrest : (∑ m ∈ Finset.univ.erase n, sc m (Function.update deltaStar n d m)) =
      ∑ m ∈ Finset.univ.erase n, sc m (deltaStar m) :=
    Finset.sum_congr rfl fun m hm ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  rw [← Finset.add_sum_erase Finset.univ (fun m ↦ sc m (deltaStar m)) (Finset.mem_univ n),
    ← Finset.add_sum_erase Finset.univ (fun m ↦ sc m (Function.update deltaStar n d m))
      (Finset.mem_univ n), Function.update_self, hrest] at hle
  exact (add_le_add_iff_right _).mp hle

end ObjectiveAndOptimality

/-! ### Smoothed $\varepsilon$-relaxed feasible sets (Remark 3) -/

section SmoothedFeasibleSets

variable {Xi : ℕ}

/-- Single-stage `eps`-smoothed upper-level feasible set replacing `δ ν κ * δ κ ν ≤ 0` with
`δ κ ν * δ ν κ ≤ eps`. -/
@[expose] def upperStageFeasibleSetEps (net : UpperNetwork Xi) (eps : ℝ) :
    Set (Matrix (Fin Xi) (Fin Xi) ℝ) :=
  {δ | δ ∈ upperStageTopologySet net ∧ (∀ ν, ∑ κ, δ ν κ = 1) ∧ ∀ ν κ, ν ≠ κ → δ κ ν * δ ν κ ≤ eps}

/-- Definitional unfolding of `upperStageFeasibleSetEps`. -/
theorem upperStageFeasibleSetEps_def (net : UpperNetwork Xi) (eps : ℝ) :
    upperStageFeasibleSetEps net eps = {δ | δ ∈ upperStageTopologySet net ∧
      (∀ ν, ∑ κ, δ ν κ = 1) ∧ ∀ ν κ, ν ≠ κ → δ κ ν * δ ν κ ≤ eps} := rfl

/-- Membership characterization for `upperStageFeasibleSetEps`. -/
@[simp, grind =]
theorem mem_upperStageFeasibleSetEps_iff {net : UpperNetwork Xi} {eps : ℝ}
    {δ_n : Matrix (Fin Xi) (Fin Xi) ℝ} :
    δ_n ∈ upperStageFeasibleSetEps net eps ↔ (∀ ν κ, 0 ≤ δ_n ν κ) ∧ (∀ ν κ, δ_n ν κ ≤ 1) ∧
      (∀ ν κ, ¬ net.hasLine ν κ → δ_n ν κ = 0) ∧ (∀ ν, ∑ κ, δ_n ν κ = 1) ∧
      ∀ ν κ, ν ≠ κ → δ_n κ ν * δ_n ν κ ≤ eps := by
  simp only [upperStageFeasibleSetEps, Set.mem_ofPred_eq, mem_upperStageTopologySet_iff, and_assoc]

/-- Horizon-`N` `eps`-smoothed upper-level feasible set replacing `δ n ν κ * δ n κ ν ≤ 0` with
`δ n κ ν * δ n ν κ ≤ eps`. -/
@[expose] def upperFeasibleSetEps (net : UpperNetwork Xi) (N : ℕ) (eps : ℝ) :
    Set (Fin N → Matrix (Fin Xi) (Fin Xi) ℝ) :=
  {δ | δ ∈ upperTopologySet net N ∧ (∀ n ν, ∑ κ, δ n ν κ = 1) ∧
    ∀ n ν κ, ν ≠ κ → δ n κ ν * δ n ν κ ≤ eps}

/-- Definitional unfolding of `upperFeasibleSetEps`. -/
theorem upperFeasibleSetEps_def (net : UpperNetwork Xi) (N : ℕ) (eps : ℝ) :
    upperFeasibleSetEps net N eps = {δ | δ ∈ upperTopologySet net N ∧
      (∀ n ν, ∑ κ, δ n ν κ = 1) ∧ ∀ n ν κ, ν ≠ κ → δ n κ ν * δ n ν κ ≤ eps} := rfl

/-- Stagewise characterization of membership in `upperFeasibleSetEps`. -/
theorem mem_upperFeasibleSetEps_iff_forall_stage {net : UpperNetwork Xi} {N : ℕ} {eps : ℝ}
    {δ : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ} :
    δ ∈ upperFeasibleSetEps net N eps ↔ ∀ n : Fin N, δ n ∈ upperStageFeasibleSetEps net eps := by
  simp only [upperFeasibleSetEps, Set.mem_ofPred_eq, mem_upperTopologySet_iff_forall_stage,
    upperStageFeasibleSetEps, forall_and]

/-- Membership characterization for `upperFeasibleSetEps`. -/
@[simp, grind =]
theorem mem_upperFeasibleSetEps_iff {net : UpperNetwork Xi} {N : ℕ} {eps : ℝ}
    {δ : Fin N → Matrix (Fin Xi) (Fin Xi) ℝ} :
    δ ∈ upperFeasibleSetEps net N eps ↔ (∀ n ν κ, 0 ≤ δ n ν κ) ∧ (∀ n ν κ, δ n ν κ ≤ 1) ∧
      (∀ n ν κ, ¬ net.hasLine ν κ → δ n ν κ = 0) ∧ (∀ n ν, ∑ κ, δ n ν κ = 1) ∧
      ∀ n ν κ, ν ≠ κ → δ n κ ν * δ n ν κ ≤ eps := by
  simp only [upperFeasibleSetEps, Set.mem_ofPred_eq, mem_upperTopologySet_iff, and_assoc]

/-- Product-set representation of `upperFeasibleSetEps net N eps`. -/
theorem upperFeasibleSetEps_eq_univ_pi (net : UpperNetwork Xi) (N : ℕ) (eps : ℝ) :
    upperFeasibleSetEps net N eps =
      Set.univ.pi (fun _ : Fin N ↦ upperStageFeasibleSetEps net eps) := by
  ext δ; simp only [Set.mem_univ_pi, mem_upperFeasibleSetEps_iff_forall_stage]

/-- At `eps = 0`, `upperStageFeasibleSetEps net 0 = upperStageFeasibleSet net`. -/
@[simp]
theorem upperStageFeasibleSetEps_zero_eq (net : UpperNetwork Xi) :
    upperStageFeasibleSetEps net 0 = upperStageFeasibleSet net := by
  ext δ; simp only [mem_upperStageFeasibleSetEps_iff, mem_upperStageFeasibleSet_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h ν κ hne ↦ by simpa [mul_comm] using h ν κ hne,
      fun h ν κ hne ↦ by simpa [mul_comm] using h ν κ hne⟩

/-- At `eps = 0`, `upperFeasibleSetEps net N 0 = upperFeasibleSet net N`. -/
@[simp]
theorem upperFeasibleSetEps_zero_eq (net : UpperNetwork Xi) (N : ℕ) :
    upperFeasibleSetEps net N 0 = upperFeasibleSet net N := by
  ext δ; simp only [mem_upperFeasibleSetEps_iff_forall_stage, upperStageFeasibleSetEps_zero_eq,
    mem_upperFeasibleSet_iff_forall_stage]

/-- Monotonicity of `upperFeasibleSetEps net N` in `eps`. -/
theorem upperFeasibleSetEps_mono (net : UpperNetwork Xi) (N : ℕ) {eps₁ eps₂ : ℝ}
    (hle : eps₁ ≤ eps₂) : upperFeasibleSetEps net N eps₁ ⊆ upperFeasibleSetEps net N eps₂ := by
  intro δ hδ; rw [mem_upperFeasibleSetEps_iff] at hδ ⊢
  exact ⟨hδ.1, hδ.2.1, hδ.2.2.1, hδ.2.2.2.1, fun n ν κ hne ↦ (hδ.2.2.2.2 n ν κ hne).trans hle⟩

/-- For `0 ≤ eps`, `upperFeasibleSet net N ⊆ upperFeasibleSetEps net N eps`. -/
theorem upperFeasibleSet_subset_upperFeasibleSetEps (net : UpperNetwork Xi) (N : ℕ)
    {eps : ℝ} (heps : 0 ≤ eps) : upperFeasibleSet net N ⊆ upperFeasibleSetEps net N eps := by
  rw [← upperFeasibleSetEps_zero_eq net N]; exact upperFeasibleSetEps_mono net N heps

/-- For `0 ≤ eps`, `identityExchange Xi N` belongs to `upperFeasibleSetEps net N eps`. -/
theorem identityExchange_mem_upperFeasibleSetEps (net : UpperNetwork Xi) (N : ℕ)
    {eps : ℝ} (heps : 0 ≤ eps) : identityExchange Xi N ∈ upperFeasibleSetEps net N eps :=
  upperFeasibleSet_subset_upperFeasibleSetEps net N heps
    (identityExchange_mem_upperFeasibleSet net N)

/-- Compactness of `upperStageFeasibleSetEps net eps`. -/
theorem isCompact_upperStageFeasibleSetEps (net : UpperNetwork Xi) (eps : ℝ) :
    IsCompact (upperStageFeasibleSetEps net eps) := by
  rw [show upperStageFeasibleSetEps net eps = upperStageTopologySet net ∩
      ({δ : Matrix (Fin Xi) (Fin Xi) ℝ | ∀ ν, ∑ κ, δ ν κ = 1} ∩
        {δ | ∀ ν κ, ν ≠ κ → δ κ ν * δ ν κ ≤ eps}) from by
    ext δ; simp only [upperStageFeasibleSetEps, Set.mem_inter_iff, Set.mem_ofPred_eq]]
  exact isCompact_upperStage_constraints net eps

/-- Compactness of `upperFeasibleSetEps net N eps`. -/
theorem isCompact_upperFeasibleSetEps (net : UpperNetwork Xi) (N : ℕ) (eps : ℝ) :
    IsCompact (upperFeasibleSetEps net N eps) :=
  upperFeasibleSetEps_eq_univ_pi net N eps ▸
    isCompact_univ_pi fun _ ↦ isCompact_upperStageFeasibleSetEps net eps

/-- Closedness of `upperFeasibleSetEps net N eps`. -/
theorem isClosed_upperFeasibleSetEps (net : UpperNetwork Xi) (N : ℕ) (eps : ℝ) :
    IsClosed (upperFeasibleSetEps net N eps) := (isCompact_upperFeasibleSetEps net N eps).isClosed

private lemma sum_two_ite {Xi : ℕ} {a b : Fin Xi} (hab : a ≠ b) (c₁ c₂ : ℝ) :
    (∑ j : Fin Xi, if j = a then c₁ else if j = b then c₂ else 0) = c₁ + c₂ := by
  have h : (fun j : Fin Xi ↦ if j = a then c₁ else if j = b then c₂ else 0) =
      fun j ↦ (if j = a then c₁ else 0) + (if j = b then c₂ else 0) := by
    ext j; by_cases ha : j = a <;> by_cases hb : j = b <;> simp [ha, hb, hab, hab.symm]
  simp [h, Finset.sum_add_distrib]

private noncomputable def bidirMixMatrix {Xi : ℕ} (ν κ : Fin Xi) (t : ℝ) :
    Matrix (Fin Xi) (Fin Xi) ℝ :=
  Matrix.of fun i j ↦
    if i = ν then (if j = ν then 1 - t else if j = κ then t else 0)
    else if i = κ then (if j = κ then 1 - t else if j = ν then t else 0)
    else if i = j then 1 else 0

private lemma bidirMixMatrix_eq_zero_of {Xi : ℕ} (ν κ : Fin Xi) {i j : Fin Xi} (t : ℝ)
    (hij : i ≠ j) (h1 : ¬ (i = ν ∧ j = κ)) (h2 : ¬ (i = κ ∧ j = ν)) :
    bidirMixMatrix ν κ t i j = 0 := by
  dsimp [bidirMixMatrix]
  by_cases hi1 : i = ν
  · simp [hi1, show j ≠ ν from fun h ↦ hij (hi1.trans h.symm), show j ≠ κ from fun h ↦ h1 ⟨hi1, h⟩]
  · by_cases hi2 : i = κ
    · simp [hi2, show j ≠ κ from fun h ↦ hij (hi2.trans h.symm),
        show j ≠ ν from fun h ↦ h2 ⟨hi2, h⟩]
    · simp [hi1, hi2, hij]

private lemma bidirMixMatrix_mem_upperStageFeasibleSetEps {Xi : ℕ} (net : UpperNetwork Xi)
    {ν κ : Fin Xi} (hνκ : ν ≠ κ) (h1 : net.hasLine ν κ) (h2 : net.hasLine κ ν)
    {eps : ℝ} (heps : 0 < eps) :
    bidirMixMatrix ν κ (min (1 / 2 : ℝ) eps) ∈ upperStageFeasibleSetEps net eps := by
  set t : ℝ := min (1 / 2 : ℝ) eps
  have ht_pos : 0 < t := lt_min (by norm_num) heps
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have htt : t * t ≤ eps := (mul_le_of_le_one_left ht_pos.le
    (ht_half.trans (by norm_num))).trans (min_le_right _ _)
  rw [mem_upperStageFeasibleSetEps_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hno ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp [bidirMixMatrix]; split_ifs <;> linarith
  · dsimp [bidirMixMatrix]; split_ifs <;> linarith
  · by_cases hij : i = j
    · exact False.elim (hno (hij ▸ net.hasLine_self i))
    · by_cases h1' : i = ν ∧ j = κ
      · exact False.elim (hno (h1'.1 ▸ h1'.2 ▸ h1))
      · by_cases h2' : i = κ ∧ j = ν
        · exact False.elim (hno (h2'.1 ▸ h2'.2 ▸ h2))
        · exact bidirMixMatrix_eq_zero_of ν κ t hij h1' h2'
  · dsimp [bidirMixMatrix]; by_cases hi1 : i = ν
    · simp only [hi1, ↓reduceIte]; rw [sum_two_ite hνκ]; ring
    · by_cases hi2 : i = κ
      · simp only [hi2, hνκ.symm, ↓reduceIte]; rw [sum_two_ite hνκ.symm]; ring
      · simp [hi1, hi2]
  · by_cases h1' : i = ν ∧ j = κ
    · rcases h1' with ⟨rfl, rfl⟩; simpa [bidirMixMatrix, hij, hij.symm] using htt
    · by_cases h2' : i = κ ∧ j = ν
      · rcases h2' with ⟨rfl, rfl⟩; simpa [bidirMixMatrix, hij, hij.symm] using htt
      · simp [bidirMixMatrix_eq_zero_of ν κ t hij h1' h2', heps.le]

/-- When `1 ≤ N`, `0 < eps`, and a bidirectional line connects distinct microgrids `ν` and `κ`,
some policy in `upperFeasibleSetEps net N eps` satisfies `0 < δ n κ ν * δ n ν κ`. -/
theorem exists_pos_product_mem_upperFeasibleSetEps_of_line (net : UpperNetwork Xi) {N : ℕ}
    (hN : 1 ≤ N) {ν κ : Fin Xi} (hνκ : ν ≠ κ) (h1 : net.hasLine ν κ) (h2 : net.hasLine κ ν)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ δ ∈ upperFeasibleSetEps net N eps, ∃ n : Fin N, 0 < δ n κ ν * δ n ν κ := by
  set t : ℝ := min (1 / 2 : ℝ) eps
  refine ⟨fun _ ↦ bidirMixMatrix ν κ t, mem_upperFeasibleSetEps_iff_forall_stage.mpr fun _ ↦
    bidirMixMatrix_mem_upperStageFeasibleSetEps net hνκ h1 h2 heps, ⟨0, hN⟩, ?_⟩
  have ht_pos : 0 < t := lt_min (by norm_num) heps
  dsimp only; simp only [bidirMixMatrix, Matrix.of_apply, hνκ, hνκ.symm, ↓reduceIte]
  exact mul_pos ht_pos ht_pos

/-- Existence of a smoothed feasible policy with strictly positive bidirectional flow product
whenever `1 ≤ N`, `0 < eps`, and a bidirectional transmission line exists. -/
theorem exists_pos_product_mem_upperFeasibleSetEps (net : UpperNetwork Xi) (N : ℕ)
    (hN : 1 ≤ N) {eps : ℝ} (heps : 0 < eps)
    (hbi : ∃ ν κ : Fin Xi, ν ≠ κ ∧ net.hasLine ν κ ∧ net.hasLine κ ν) :
    ∃ δ ∈ upperFeasibleSetEps net N eps,
      ∃ n : Fin N, ∃ ν κ : Fin Xi, ν ≠ κ ∧ 0 < δ n κ ν * δ n ν κ := by
  rcases hbi with ⟨ν, κ, hνκ, h1, h2⟩
  rcases exists_pos_product_mem_upperFeasibleSetEps_of_line net hN hνκ h1 h2 heps with
    ⟨δ, hδ, n, hpos⟩; exact ⟨δ, hδ, n, ν, κ, hνκ, hpos⟩

/-- When `1 ≤ N`, `0 < eps`, and a bidirectional transmission line exists, `upperFeasibleSet net N`
is a strict subset of `upperFeasibleSetEps net N eps`. -/
theorem upperFeasibleSet_ssubset_upperFeasibleSetEps (net : UpperNetwork Xi) (N : ℕ)
    (hN : 1 ≤ N) {eps : ℝ} (heps : 0 < eps)
    (hbi : ∃ ν κ : Fin Xi, ν ≠ κ ∧ net.hasLine ν κ ∧ net.hasLine κ ν) :
    upperFeasibleSet net N ⊂ upperFeasibleSetEps net N eps := by
  refine ⟨upperFeasibleSet_subset_upperFeasibleSetEps net N heps.le, fun hsub ↦ ?_⟩
  rcases exists_pos_product_mem_upperFeasibleSetEps net N hN heps hbi with ⟨δ, hδ, n, ν, κ, hνκ, h⟩
  have hle := (mem_upperFeasibleSet_iff.mp (hsub hδ)).2.2.2.2 n ν κ hνκ
  rw [mul_comm] at hle; exact not_lt_of_ge hle h

/-- Sharpness of `0 ≤ eps`: for `eps < 0`, `1 ≤ N`, and `2 ≤ Xi`, `upperFeasibleSetEps net N eps`
is empty. -/
theorem upperFeasibleSetEps_eq_empty_of_neg (net : UpperNetwork Xi) (N : ℕ)
    (hN : 1 ≤ N) (hXi : 2 ≤ Xi) {eps : ℝ} (heps : eps < 0) :
    upperFeasibleSetEps net N eps = ∅ := by
  ext δ; simp only [Set.mem_empty_iff_false, iff_false]; intro hδ
  rw [mem_upperFeasibleSetEps_iff] at hδ
  have hle := hδ.2.2.2.2 ⟨0, hN⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  have hnn : 0 ≤ δ ⟨0, hN⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ * δ ⟨0, hN⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    mul_nonneg (hδ.1 _ _ _) (hδ.1 _ _ _)
  linarith

end SmoothedFeasibleSets

/-! ### Section 5.2 concrete 4-microgrid benchmark network -/

section PaperNetwork

/-- Transmission efficiency matrix `η ∈ [0, 1]^{4 × 4}` from the numerical benchmark of
Section 5.2. -/
@[expose] noncomputable def paperEta : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun ν κ ↦ match ν, κ with
    | 0, 0 => 1 | 0, 1 => 9 / 10 | 0, 2 => 9 / 10 | 0, 3 => 17 / 20
    | 1, 0 => 9 / 10 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 17 / 20
    | 2, 0 => 9 / 10 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0
    | 3, 0 => 17 / 20 | 3, 1 => 17 / 20 | 3, 2 => 0 | 3, 3 => 1

/-- Every entry of `paperEta` lies in `[0, 1]`. -/
theorem paperEta_mem_Icc (ν κ : Fin 4) : paperEta ν κ ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases ν <;> fin_cases κ <;> simp [paperEta] <;> norm_num

/-- Symmetry `paperEtaᵀ = paperEta`. -/
theorem paperEta_symm : paperEtaᵀ = paperEta := by ext ν κ; fin_cases ν <;> fin_cases κ <;> rfl

/-- Unit diagonal `paperEta κ κ = 1`. -/
@[simp, grind =]
theorem paperEta_diag (κ : Fin 4) : paperEta κ κ = 1 := by fin_cases κ <;> rfl

/-- Agent counts `I = ![50, 10, 10, 10]` across the four microgrids in Section 5.2. -/
@[expose] def paperAgentCount : Fin 4 → ℕ := ![50, 10, 10, 10]

/-- Every microgrid in `paperAgentCount` has strictly positive agent count. -/
theorem paperAgentCount_pos (κ : Fin 4) : 0 < paperAgentCount κ := by fin_cases κ <;> decide

/-- Transmission-line adjacency relation for the 4-microgrid benchmark network: microgrid `0`
connects to all microgrids, and microgrids `1` and `3` are mutually connected. -/
@[expose] def paperHasLine (ν κ : Fin 4) : Prop :=
  ν = κ ∨ ν = 0 ∨ κ = 0 ∨ (ν = 1 ∧ κ = 3) ∨ (ν = 3 ∧ κ = 1)

/-- Reflexivity of `paperHasLine`. -/
theorem paperHasLine_self (κ : Fin 4) : paperHasLine κ κ := Or.inl rfl

/-- Symmetry of `paperHasLine`. -/
theorem paperHasLine_symm {ν κ : Fin 4} (h : paperHasLine ν κ) : paperHasLine κ ν := by
  rcases h with rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- Compatibility of `paperHasLine` with the nonzero support of `paperEta`. -/
theorem paperHasLine_iff_paperEta_ne_zero (ν κ : Fin 4) : paperHasLine ν κ ↔ paperEta ν κ ≠ 0 := by
  fin_cases ν <;> fin_cases κ <;> simp [paperHasLine, paperEta]

/-- Instantiation of `UpperNetwork 4` for the 4-microgrid benchmark of Section 5.2. -/
@[expose] noncomputable def paperUpperNetwork : UpperNetwork 4 where
  agentCount := paperAgentCount
  agentCount_pos := paperAgentCount_pos
  hasLine := paperHasLine
  hasLine_self := paperHasLine_self
  eta := paperEta
  eta_mem_Icc := paperEta_mem_Icc
  eta_symm := paperEta_symm
  eta_diag := paperEta_diag

/-- Agent count vector of `paperUpperNetwork`. -/
@[simp, grind =]
theorem paperUpperNetwork_agentCount : paperUpperNetwork.agentCount = paperAgentCount := rfl

/-- Transmission-line relation of `paperUpperNetwork`. -/
@[simp, grind =]
theorem paperUpperNetwork_hasLine : paperUpperNetwork.hasLine = paperHasLine := rfl

/-- Transmission-efficiency matrix of `paperUpperNetwork`. -/
@[simp, grind =]
theorem paperUpperNetwork_eta : paperUpperNetwork.eta = paperEta := rfl

/-- Non-convexity of the horizon-`6` feasible exchange set for `paperUpperNetwork`. -/
theorem not_convex_upperFeasibleSet_paperUpperNetwork :
    ¬ Convex ℝ (upperFeasibleSet paperUpperNetwork 6) :=
  not_convex_upperFeasibleSet paperUpperNetwork (N := 6) (by decide)
    (ν := 0) (κ := 1) (by decide) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))

/-- Global existence of an optimal upper-level exchange policy over horizon `N = 6` for
`paperUpperNetwork`. -/
theorem exists_isUpperOptimal_paperUpperNetwork (zetaBar : Fin 6 → ℝ) (zBar : Fin 4 → Fin 6 → ℝ) :
    ∃ deltaStar, IsUpperOptimal paperUpperNetwork zetaBar zBar deltaStar :=
  exists_isUpperOptimal paperUpperNetwork zetaBar zBar

/-- For every `0 < eps`, the `eps`-smoothed horizon-`6` feasible set of `paperUpperNetwork`
admits a policy with strictly positive bidirectional flow product. -/
theorem exists_pos_product_mem_upperFeasibleSetEps_paperUpperNetwork {eps : ℝ} (heps : 0 < eps) :
    ∃ δ ∈ upperFeasibleSetEps paperUpperNetwork 6 eps,
      ∃ n : Fin 6, ∃ ν κ : Fin 4, ν ≠ κ ∧ 0 < δ n κ ν * δ n ν κ :=
  exists_pos_product_mem_upperFeasibleSetEps paperUpperNetwork 6 (by decide) heps
    ⟨0, 1, by decide, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩

/-- Non-triviality check on `paperUpperNetwork` (`N = 6`): cross-microgrid exchange strictly
improves the objective over `identityExchange` on a concrete demand profile. -/
theorem exists_strict_lt_identityExchange_paperUpperNetwork :
    ∃ (zetaBar : Fin 6 → ℝ) (zBar : Fin 4 → Fin 6 → ℝ) (δ : Fin 6 → Matrix (Fin 4) (Fin 4) ℝ),
      δ ∈ upperFeasibleSet paperUpperNetwork 6 ∧
        upperCost paperUpperNetwork zetaBar zBar δ <
          upperCost paperUpperNetwork zetaBar zBar (identityExchange 4 6) := by
  let z0 : Fin 4 → Fin 6 → ℝ := fun κ _ ↦ if κ = 0 then 1 else if κ = 1 then -5 else 0
  refine ⟨fun _ ↦ 0, z0, fun _ ↦ sendAllMatrix 0 1, mem_upperFeasibleSet_iff_forall_stage.mpr
    fun _ ↦ sendAllMatrix_mem_upperStageFeasibleSet paperUpperNetwork (ν := 0) (κ := 1)
      (by decide) (Or.inr (Or.inl rfl)), ?_⟩
  have hId : upperCost paperUpperNetwork (fun _ ↦ 0) z0 (identityExchange 4 6) = 30000 := by
    rw [upperCost_identityExchange]; simp [z0, Fin.sum_univ_four, paperAgentCount]; norm_num
  have hStage : upperStageCost paperUpperNetwork 0 (fun ν ↦ z0 ν 0) (sendAllMatrix 0 1) = 25 := by
    rw [upperStageCost_def]; simp [z0, Fin.sum_univ_four, sendAllMatrix, paperAgentCount, paperEta]
    norm_num
  have hCost : upperCost paperUpperNetwork (fun _ ↦ 0) z0
      (fun _ : Fin 6 ↦ sendAllMatrix 0 1) = 150 := by
    rw [upperCost_def]; simp only [show ∀ n : Fin 6, (fun ν ↦ z0 ν n) = fun ν ↦ z0 ν 0 from
      fun _ ↦ rfl, hStage, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hId, hCost]; norm_num

end PaperNetwork

end Papers.arxiv_1911_04547

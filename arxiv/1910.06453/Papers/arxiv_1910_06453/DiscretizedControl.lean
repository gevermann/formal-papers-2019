module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Krug, Volker Mehrmann, Martin
   Schmidt, "Nonlinear Optimization of District Heating Networks", arXiv:1910.06453 (v2),
   https://arxiv.org/abs/1910.06453v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_1910_06453.ContinuousControl
public import Papers.arxiv_1910_06453.MixingModels
public import Papers.arxiv_1910_06453.OptimizationTechniques

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discretized MPCC, Smooth NLP, and Instantaneous Control Models (`arXiv:1910.06453v2`)

Finite-dimensional discretized district heating control problems and their `HorizonNLP` bridge:
1. `ThermalScheme` and `Pipe.HasDiscrThermalOn`: unified implicit Euler and central-difference PDEs.
2. `DiscrTrajectory`, `IsDiscrRichmannFeasible`, and `IsDiscrRichmannOptimal`.
3. `IsDiscrMPCCFeasible`, `IsDiscrMPCCOptimal`, and exact Richmann projection equivalence.
4. `IsDiscrNLPFeasible`, `IsDiscrNLPOptimal`, and positive-inflow Richmann/MPCC equivalences.
5. `DiscrSlice`, `StationarySnapshot.toDiscrSlice`, `NetworkDesign.toDiscrHorizonNLP`, and global
   NLP feasibility of `IsInstControlRun` and zero-slack `IsPenalizedInstControlRun`.
6. `exists_discr_feasible_simpleLoopNetwork`: multi-cell witness on `simpleLoopNetwork` (`Fin 4`).

## Source correspondence
- `discretizations.tex`: lines 85–198.
- `mixing-model-mpcc.tex`:
  (lines 98–128).
- `mixing-model-nlp.tex`:
   (lines 353–384).
- `optimization-techniques.tex`:
  ,  (lines 50–124, 374–403).

## Formalization Notes
None.
-/

public section

open Finset Set
open scoped BigOperators

namespace Papers.arxiv_1910_06453

variable {V : Type*}

/-! ### 1. Spatial Discretization Selector and Unified Pipe Thermal Scheme -/

/-- Spatial finite-difference scheme selector for the discretized 1D pipe thermal equation. -/
inductive ThermalScheme where
  /-- First-order spatial upwind / implicit Euler scheme. -/
  | implEuler
  /-- Interior central-difference stencil closed by a backward step at $x_{a, M_a}$. -/
  | centralDiff
  deriving DecidableEq, Repr, Inhabited

/-- Unified space-time thermal PDE discretization on `P : Pipe` with `1 ≤ mSteps` spatial cells. -/
def Pipe.HasDiscrThermalOn (P : Pipe) (scheme : ThermalScheme) (F : Fluid) (tEnd : ℝ)
    (nSteps mSteps : ℕ) (vel : ℕ → ℝ) (temp : ℕ → ℕ → ℝ) : Prop :=
  match scheme with
  | .implEuler => 1 ≤ mSteps ∧ IsImplEulerThermalOn P F tEnd nSteps mSteps vel temp
  | .centralDiff => IsCentralDiffThermalOn P F tEnd nSteps mSteps vel temp
/-- Characterization of `Pipe.HasDiscrThermalOn` for `ThermalScheme.implEuler`. -/
@[simp, grind =] theorem Pipe.hasDiscrThermalOn_implEuler_iff {P : Pipe} {F : Fluid} {tEnd : ℝ}
    {nSteps mSteps : ℕ} {vel : ℕ → ℝ} {temp : ℕ → ℕ → ℝ} :
    P.HasDiscrThermalOn .implEuler F tEnd nSteps mSteps vel temp ↔
      1 ≤ mSteps ∧ IsImplEulerThermalOn P F tEnd nSteps mSteps vel temp := by rfl
/-- Characterization of `Pipe.HasDiscrThermalOn` for `ThermalScheme.centralDiff`. -/
@[simp, grind =] theorem Pipe.hasDiscrThermalOn_centralDiff_iff {P : Pipe} {F : Fluid} {tEnd : ℝ}
    {nSteps mSteps : ℕ} {vel : ℕ → ℝ} {temp : ℕ → ℕ → ℝ} :
    P.HasDiscrThermalOn .centralDiff F tEnd nSteps mSteps vel temp ↔
      IsCentralDiffThermalOn P F tEnd nSteps mSteps vel temp := by rfl

/-- Any pipe satisfying `Pipe.HasDiscrThermalOn` has `0 < tEnd`, `0 < nSteps`, and `1 ≤ mSteps`. -/
theorem Pipe.HasDiscrThermalOn.one_le_mSteps {P : Pipe} {scheme : ThermalScheme} {F : Fluid}
    {tEnd : ℝ} {nSteps mSteps : ℕ} {vel : ℕ → ℝ} {temp : ℕ → ℕ → ℝ}
    (h : P.HasDiscrThermalOn scheme F tEnd nSteps mSteps vel temp) : 1 ≤ mSteps := by
  cases scheme with
  | implEuler => exact h.1
  | centralDiff => exact (isCentralDiffThermalOn_iff.mp h).2.2.1

/-- Ambient soil-temperature equilibrium satisfies `Pipe.HasDiscrThermalOn` whenever `0 < tEnd`,
`0 < nSteps`, and `1 ≤ mSteps`. -/
theorem Pipe.hasDiscrThermalOn_soilTemp (P : Pipe) (scheme : ThermalScheme) (F : Fluid)
    {tEnd : ℝ} (htEnd : 0 < tEnd) {nSteps mSteps : ℕ} (hn : 0 < nSteps) (hm : 1 ≤ mSteps)
    (vel : ℕ → ℝ) :
    P.HasDiscrThermalOn scheme F tEnd nSteps mSteps vel (fun _ _ ↦ F.soilTemp) := by
  cases scheme with
  | implEuler => exact ⟨hm, isImplEulerThermalOn_soilTemp P F htEnd hn hm vel⟩
  | centralDiff => exact isCentralDiffThermalOn_soilTemp P F htEnd hn hm vel

/-- On a single spatial cell (`mSteps = 1`), central-difference and implicit Euler schemes agree. -/
theorem Pipe.hasDiscrThermalOn_one_iff (P : Pipe) (F : Fluid) (tEnd : ℝ) (nSteps : ℕ)
    (vel : ℕ → ℝ) (temp : ℕ → ℕ → ℝ) :
    P.HasDiscrThermalOn .centralDiff F tEnd nSteps 1 vel temp ↔
      P.HasDiscrThermalOn .implEuler F tEnd nSteps 1 vel temp := by
  rw [Pipe.hasDiscrThermalOn_centralDiff_iff, Pipe.hasDiscrThermalOn_implEuler_iff,
    isCentralDiffThermalOn_one_iff]; simp

/-! ### 2. Discrete Network Trajectory and Baseline Discretized Richmann Problem -/

/-- Space-time discretized flow, pressure, temperature, and depot-power trajectory over `V`. -/
@[ext] structure DiscrTrajectory (V : Type*) where
  /-- Sampled arc flow velocity $v_a(t_i)$. -/ vel : (V × V) → ℕ → ℝ
  /-- Sampled pipe temperature grid $T_a(x_{a, k}, t_i)$. -/ tempGrid : (V × V) → ℕ → ℕ → ℝ
  /-- Sampled nodal pressure $p_u(t_i)$. -/ pNode : V → ℕ → ℝ
  /-- Sampled nodal mixed temperature $T_u(t_i)$. -/ tNode : V → ℕ → ℝ
  /-- Sampled arc inlet pressure $p_a(0, t_i)$. -/ pStart : (V × V) → ℕ → ℝ
  /-- Sampled arc outlet pressure $p_a(L_a, t_i)$. -/ pEnd : (V × V) → ℕ → ℝ
  /-- Sampled arc inlet temperature $T_a(0, t_i)$. -/ tStart : (V × V) → ℕ → ℝ
  /-- Sampled arc outlet temperature $T_a(L_a, t_i)$. -/ tEnd : (V × V) → ℕ → ℝ
  /-- Sampled waste-incineration thermal power $P_{\mathrm{w}}(t_i)$. -/ pWaste : ℕ → ℝ
  /-- Sampled gas-combustion thermal power $P_{\mathrm{g}}(t_i)$. -/ pGas : ℕ → ℝ
  /-- Sampled hydraulic pumping power $P_{\mathrm{p}}(t_i)$. -/ pPress : ℕ → ℝ

/-- Trapezoidal operational cost of a discrete network trajectory `X` over `nSteps` steps. -/
noncomputable def NetworkDesign.discrTrajectoryCost (D : NetworkDesign V) (tEnd : ℝ) (nSteps : ℕ)
    (X : DiscrTrajectory V) : ℝ := discrCost tEnd nSteps D.ωw D.ωg D.ωp X.pWaste X.pGas X.pPress
/-- Definitional unfolding of `NetworkDesign.discrTrajectoryCost`. -/
lemma NetworkDesign.discrTrajectoryCost_def (D : NetworkDesign V) (tEnd : ℝ) (nSteps : ℕ)
    (X : DiscrTrajectory V) :
    D.discrTrajectoryCost tEnd nSteps X =
      discrCost tEnd nSteps D.ωw D.ωg D.ωp X.pWaste X.pGas X.pPress := by rfl

/-- Discretized pipe momentum, thermal PDE, and boundary temperature couplings across pipe arcs
over a positive horizon `0 < tEnd` and `0 < nSteps` time steps. -/
def NetworkDesign.HasDiscrPipeDynamics (D : NetworkDesign V) (scheme : ThermalScheme) (tEnd : ℝ)
    (nSteps : ℕ) (mSteps : (V × V) → ℕ) (X : DiscrTrajectory V) : Prop :=
  0 < tEnd ∧ 0 < nSteps ∧
    ∀ a ∈ D.net.pipeArcs,
      IsImplEulerMomentumOn (D.pipe a) D.fluid (D.pipe a).friction tEnd nSteps
        (X.vel a) (X.pStart a) (X.pEnd a) ∧
      (D.pipe a).HasDiscrThermalOn scheme D.fluid tEnd nSteps (mSteps a) (X.vel a) (X.tempGrid a) ∧
      ∀ i ≤ nSteps, X.tStart a i = X.tempGrid a 0 i ∧ X.tEnd a i = X.tempGrid a (mSteps a) i
/-- Logical characterization of `NetworkDesign.HasDiscrPipeDynamics`. -/
@[simp, grind =] theorem NetworkDesign.hasDiscrPipeDynamics_iff {D : NetworkDesign V}
    {scheme : ThermalScheme} {tEnd : ℝ} {nSteps : ℕ} {mSteps : (V × V) → ℕ}
    {X : DiscrTrajectory V} :
    D.HasDiscrPipeDynamics scheme tEnd nSteps mSteps X ↔
      0 < tEnd ∧ 0 < nSteps ∧
        ∀ a ∈ D.net.pipeArcs,
          IsImplEulerMomentumOn (D.pipe a) D.fluid (D.pipe a).friction tEnd nSteps
            (X.vel a) (X.pStart a) (X.pEnd a) ∧
          (D.pipe a).HasDiscrThermalOn scheme D.fluid tEnd nSteps (mSteps a)
            (X.vel a) (X.tempGrid a) ∧
          ∀ i ≤ nSteps,
            X.tStart a i = X.tempGrid a 0 i ∧ X.tEnd a i = X.tempGrid a (mSteps a) i := by
  rfl

/-- Baseline discretized district heating feasibility with Richmann nodal temperature mixing. -/
def NetworkDesign.IsDiscrRichmannFeasible (D : NetworkDesign V) (scheme : ThermalScheme) (tEnd : ℝ)
    (nSteps : ℕ) (mSteps : (V × V) → ℕ) (powerDemand : (V × V) → ℕ → ℝ) (X : DiscrTrajectory V) :
    Prop :=
  D.HasDiscrPipeDynamics scheme tEnd nSteps mSteps X ∧
    (∀ i ≤ nSteps, D.IsInstantFeasible (powerDemand · i) (X.vel · i) (X.pStart · i) (X.pEnd · i)
      (X.tStart · i) (X.tEnd · i) (X.pNode · i) (X.tNode · i) (X.pWaste i) (X.pGas i)
      (X.pPress i)) ∧
    HasDiscrDepotRampBounds tEnd nSteps D.xiP D.xiT X.pWaste
      (fun i ↦ arcNodeVal (X.tStart · i) (X.tEnd · i) D.net.depotArc D.net.depotArc.2)
/-- Logical characterization of `NetworkDesign.IsDiscrRichmannFeasible`. -/
@[simp, grind =] theorem NetworkDesign.isDiscrRichmannFeasible_iff {D : NetworkDesign V}
    {scheme : ThermalScheme} {tEnd : ℝ} {nSteps : ℕ} {mSteps : (V × V) → ℕ}
    {powerDemand : (V × V) → ℕ → ℝ} {X : DiscrTrajectory V} :
    D.IsDiscrRichmannFeasible scheme tEnd nSteps mSteps powerDemand X ↔
      D.HasDiscrPipeDynamics scheme tEnd nSteps mSteps X ∧
        (∀ i ≤ nSteps, D.IsInstantFeasible (powerDemand · i) (X.vel · i) (X.pStart · i)
          (X.pEnd · i) (X.tStart · i) (X.tEnd · i) (X.pNode · i) (X.tNode · i)
          (X.pWaste i) (X.pGas i) (X.pPress i)) ∧
        HasDiscrDepotRampBounds tEnd nSteps D.xiP D.xiT X.pWaste
          (fun i ↦ arcNodeVal (X.tStart · i) (X.tEnd · i) D.net.depotArc D.net.depotArc.2) := by rfl

/-- Global optimality of `X` for the discretized Richmann district heating control problem. -/
def NetworkDesign.IsDiscrRichmannOptimal (D : NetworkDesign V) (scheme : ThermalScheme) (tEnd : ℝ)
    (nSteps : ℕ) (mSteps : (V × V) → ℕ) (powerDemand : (V × V) → ℕ → ℝ) (X : DiscrTrajectory V) :
    Prop :=
  D.IsDiscrRichmannFeasible scheme tEnd nSteps mSteps powerDemand X ∧
    ∀ Y : DiscrTrajectory V, D.IsDiscrRichmannFeasible scheme tEnd nSteps mSteps powerDemand Y →
      D.discrTrajectoryCost tEnd nSteps X ≤ D.discrTrajectoryCost tEnd nSteps Y
/-- Logical characterization of `NetworkDesign.IsDiscrRichmannOptimal`. -/
@[simp, grind =] theorem NetworkDesign.isDiscrRichmannOptimal_iff {D : NetworkDesign V}
    {scheme : ThermalScheme} {tEnd : ℝ} {nSteps : ℕ} {mSteps : (V × V) → ℕ}
    {powerDemand : (V × V) → ℕ → ℝ} {X : DiscrTrajectory V} :
    D.IsDiscrRichmannOptimal scheme tEnd nSteps mSteps powerDemand X ↔
      D.IsDiscrRichmannFeasible scheme tEnd nSteps mSteps powerDemand X ∧
        ∀ Y : DiscrTrajectory V, D.IsDiscrRichmannFeasible scheme tEnd nSteps mSteps powerDemand Y →
          D.discrTrajectoryCost tEnd nSteps X ≤ D.discrTrajectoryCost tEnd nSteps Y := by rfl

/-! ### 3. Discretized MPCC Problem and Exact Equivalence -/

/-- Feasibility for the finite-dimensional MPCC control formulation with nonnegative flow-splitting
variables `posFlow` ($\beta_a$) and `negFlow` ($\gamma_a$). -/
def NetworkDesign.IsDiscrMPCCFeasible (D : NetworkDesign V) (scheme : ThermalScheme) (tEnd : ℝ)
    (nSteps : ℕ) (mSteps : (V × V) → ℕ) (powerDemand : (V × V) → ℕ → ℝ) (X : DiscrTrajectory V)
    (posFlow negFlow : (V × V) → ℕ → ℝ) : Prop :=
  D.HasDiscrPipeDynamics scheme tEnd nSteps mSteps X ∧
    (∀ i ≤ nSteps, let q := D.massFlowAt (X.vel · i)
      D.net.IsMassBalanced q ∧
      D.net.HasPressureContinuity (X.pNode · i) (X.pStart · i) (X.pEnd · i) ∧
      D.net.HasMPCCMixing (posFlow · i) (negFlow · i) (X.tNode · i) (X.tStart · i) (X.tEnd · i) ∧
      (∀ a ∈ D.net.arcs, IsMPCCFlowSplit (q a) (posFlow a i) (negFlow a i)) ∧
      D.net.HasConsumers D.fluid.heatCapacity D.tBf D.tFfMin (powerDemand · i) (X.vel · i) q
        (X.pStart · i) (X.pEnd · i) (X.tStart · i) (X.tEnd · i) ∧
      D.net.HasDepotAlg D.fluid.density D.fluid.heatCapacity D.pStag (X.vel · i) q (X.pStart · i)
        (X.pEnd · i) (X.tStart · i) (X.tEnd · i) (X.pNode · i)
        (X.pWaste i) (X.pGas i) (X.pPress i) ∧
      D.net.HasBoundsAt D.pLo D.pHi D.tLo D.tHi D.pWasteMax D.pGasMax D.pPressMax
        (X.pNode · i) (X.tNode · i) (X.pWaste i) (X.pGas i) (X.pPress i)) ∧
    HasDiscrDepotRampBounds tEnd nSteps D.xiP D.xiT X.pWaste
      (fun i ↦ arcNodeVal (X.tStart · i) (X.tEnd · i) D.net.depotArc D.net.depotArc.2)
/-- Logical characterization of `NetworkDesign.IsDiscrMPCCFeasible`. -/
@[simp, grind =] theorem NetworkDesign.isDiscrMPCCFeasible_iff {D : NetworkDesign V}
    {scheme : ThermalScheme} {tEnd : ℝ} {nSteps : ℕ} {mSteps : (V × V) → ℕ}
    {powerDemand : (V × V) → ℕ → ℝ} {X : DiscrTrajectory V} {posFlow negFlow : (V × V) → ℕ → ℝ} :
    D.IsDiscrMPCCFeasible scheme tEnd nSteps mSteps powerDemand X posFlow negFlow ↔
      D.HasDiscrPipeDynamics scheme tEnd nSteps mSteps X ∧
        (∀ i ≤ nSteps, let q := D.massFlowAt (X.vel · i)
          D.net.IsMassBalanced q ∧
          D.net.HasPressureContinuity (X.pNode · i) (X.pStart · i) (X.pEnd · i) ∧
          D.net.HasMPCCMixing (posFlow · i) (negFlow · i) (X.tNode · i)
            (X.tStart · i) (X.tEnd · i) ∧
          (∀ a ∈ D.net.arcs, IsMPCCFlowSplit (q a) (posFlow a i) (negFlow a i)) ∧
          D.net.HasConsumers D.fluid.heatCapacity D.tBf D.tFfMin (powerDemand · i) (X.vel · i) q
            (X.pStart · i) (X.pEnd · i) (X.tStart · i) (X.tEnd · i) ∧
          D.net.HasDepotAlg D.fluid.density D.fluid.heatCapacity D.pStag (X.vel · i) q
            (X.pStart · i) (X.pEnd · i) (X.tStart · i) (X.tEnd · i) (X.pNode · i)
            (X.pWaste i) (X.pGas i) (X.pPress i) ∧
          D.net.HasBoundsAt D.pLo D.pHi D.tLo D.tHi D.pWasteMax D.pGasMax D.pPressMax
            (X.pNode · i) (X.tNode · i) (X.pWaste i) (X.pGas i) (X.pPress i)) ∧
        HasDiscrDepotRampBounds tEnd nSteps D.xiP D.xiT X.pWaste
          (fun i ↦ arcNodeVal (X.tStart · i) (X.tEnd · i) D.net.depotArc D.net.depotArc.2) := by rfl

/-- Global optimality of `(X, posFlow, negFlow)` for the discretized MPCC control problem. -/
def NetworkDesign.IsDiscrMPCCOptimal (D : NetworkDesign V) (scheme : ThermalScheme) (tEnd : ℝ)
    (nSteps : ℕ) (mSteps : (V × V) → ℕ) (powerDemand : (V × V) → ℕ → ℝ) (X : DiscrTrajectory V)
    (posFlow negFlow : (V × V) → ℕ → ℝ) : Prop :=
  D.IsDiscrMPCCFeasible scheme tEnd nSteps mSteps powerDemand X posFlow negFlow ∧
    ∀ (Y : DiscrTrajectory V) (posFlow' negFlow' : (V × V) → ℕ → ℝ),
      D.IsDiscrMPCCFeasible scheme tEnd nSteps mSteps powerDemand Y posFlow' negFlow' →
        D.discrTrajectoryCost tEnd nSteps X ≤ D.discrTrajectoryCost tEnd nSteps Y
/-- Definitional unfolding of `NetworkDesign.IsDiscrMPCCOptimal`. -/
lemma NetworkDesign.isDiscrMPCCOptimal_def (D : NetworkDesign V) (scheme : ThermalScheme) (tEnd : ℝ)
    (nSteps : ℕ) (mSteps : (V × V) → ℕ) (powerDemand : (V × V) → ℕ → ℝ) (X : DiscrTrajectory V)
    (posFlow negFlow : (V × V) → ℕ → ℝ) :
    D.IsDiscrMPCCOptimal scheme tEnd nSteps mSteps powerDemand X posFlow negFlow =
      (D.IsDiscrMPCCFeasible scheme tEnd nSteps mSteps powerDemand X posFlow negFlow ∧
        ∀ (Y : DiscrTrajectory V) (posFlow' negFlow' : (V × V) → ℕ → ℝ),
          D.IsDiscrMPCCFeasible scheme tEnd nSteps mSteps powerDemand Y posFlow' negFlow' →
            D.discrTrajectoryCost tEnd nSteps X ≤ D.discrTrajectoryCost tEnd nSteps Y) := by rfl

/-- Canonical lifting of `IsDiscrRichmannFeasible` to `IsDiscrMPCCFeasible` via `posMassFlow` and
`negMassFlow`. -/
theorem NetworkDesign.IsDiscrRichmannFeasible.isDiscrMPCCFeasible_posMassFlow_negMassFlow
    {D : NetworkDesign V} {scheme : ThermalScheme} {tEnd : ℝ} {nSteps : ℕ} {mSteps : (V × V) → ℕ}
    {powerDemand : (V × V) → ℕ → ℝ} {X : DiscrTrajectory V}
    (hX : D.IsDiscrRichmannFeasible scheme tEnd nSteps mSteps powerDemand X) :
    D.IsDiscrMPCCFeasible scheme tEnd nSteps mSteps powerDemand X
      (fun a i ↦ posMassFlow (D.massFlowAt (X.vel · i) a))
      (fun a i ↦ negMassFlow (D.massFlowAt (X.vel · i) a)) := by
  obtain ⟨hpipe, hinst, hramp⟩ := D.isDiscrRichmannFeasible_iff.mp hX
  refine D.isDiscrMPCCFeasible_iff.mpr ⟨hpipe, fun i hi ↦ ?_, hramp⟩
  obtain ⟨hbal, hpcont, hmix, hcons, hdep, hbds⟩ := D.isInstantFeasible_iff.mp (hinst i hi)
  have hsplit : ∀ a ∈ D.net.arcs, IsMPCCFlowSplit (D.massFlowAt (X.vel · i) a)
      (posMassFlow (D.massFlowAt (X.vel · i) a)) (negMassFlow (D.massFlowAt (X.vel · i) a)) :=
    fun _ _ ↦ isMPCCFlowSplit_posMassFlow_negMassFlow _
  have hmpcc : D.net.HasMPCCMixing (fun a ↦ posMassFlow (D.massFlowAt (X.vel · i) a))
      (fun a ↦ negMassFlow (D.massFlowAt (X.vel · i) a)) (X.tNode · i) (X.tStart · i)
      (X.tEnd · i) := by
    rw [D.massFlowAt_def] at hmix hsplit ⊢
    exact (D.net.hasMPCCMixing_iff_hasTemperatureMixing (X.tNode · i) (X.tStart · i) (X.tEnd · i)
      D.fluid.density_pos D.diam_pos hsplit).mpr hmix
  exact ⟨hbal, hpcont, hmpcc, hsplit, hcons, hdep, hbds⟩

/-- **Exact MPCC projection equivalence**: `X` admits `(posFlow, negFlow)` satisfying
`IsDiscrMPCCFeasible` if and only if `X` satisfies `IsDiscrRichmannFeasible`. -/
theorem NetworkDesign.exists_isDiscrMPCCFeasible_iff (D : NetworkDesign V) (scheme : ThermalScheme)
    (tEnd : ℝ) (nSteps : ℕ) (mSteps : (V × V) → ℕ) (powerDemand : (V × V) → ℕ → ℝ)
    (X : DiscrTrajectory V) :
    (∃ posFlow negFlow,
        D.IsDiscrMPCCFeasible scheme tEnd nSteps mSteps powerDemand X posFlow negFlow) ↔
      D.IsDiscrRichmannFeasible scheme tEnd nSteps mSteps powerDemand X := by
  refine ⟨?_, fun hX ↦ ⟨_, _, hX.isDiscrMPCCFeasible_posMassFlow_negMassFlow⟩⟩
  rintro ⟨posFlow, negFlow, h⟩; obtain ⟨hpipe, hstep, hramp⟩ := D.isDiscrMPCCFeasible_iff.mp h
  refine D.isDiscrRichmannFeasible_iff.mpr ⟨hpipe, fun i hi ↦ ?_, hramp⟩
  obtain ⟨hbal, hpcont, hmpcc, hsplit, hcons, hdep, hbds⟩ := hstep i hi
  have hmix : D.net.HasTemperatureMixing (X.vel · i) (D.massFlowAt (X.vel · i))
      (X.tNode · i) (X.tStart · i) (X.tEnd · i) := by
    rw [D.massFlowAt_def] at hsplit ⊢
    exact (D.net.hasMPCCMixing_iff_hasTemperatureMixing (X.tNode · i) (X.tStart · i) (X.tEnd · i)
      D.fluid.density_pos D.diam_pos hsplit).mp hmpcc
  exact D.isInstantFeasible_iff.mpr ⟨hbal, hpcont, hmix, hcons, hdep, hbds⟩

/-- **Exact MPCC optimality equivalence**: `(X, posFlow, negFlow)` solves the discretized MPCC
problem if and only if it is MPCC-feasible and `X` solves the discretized Richmann problem. -/
theorem NetworkDesign.isDiscrMPCCOptimal_iff (D : NetworkDesign V) (scheme : ThermalScheme)
    (tEnd : ℝ) (nSteps : ℕ) (mSteps : (V × V) → ℕ) (powerDemand : (V × V) → ℕ → ℝ)
    (X : DiscrTrajectory V) (posFlow negFlow : (V × V) → ℕ → ℝ) :
    D.IsDiscrMPCCOptimal scheme tEnd nSteps mSteps powerDemand X posFlow negFlow ↔
      D.IsDiscrMPCCFeasible scheme tEnd nSteps mSteps powerDemand X posFlow negFlow ∧
        D.IsDiscrRichmannOptimal scheme tEnd nSteps mSteps powerDemand X := by
  rw [D.isDiscrMPCCOptimal_def, D.isDiscrRichmannOptimal_iff]
  exact ⟨fun ⟨hf, hm⟩ ↦ ⟨hf,
      (D.exists_isDiscrMPCCFeasible_iff scheme tEnd nSteps mSteps powerDemand X).mp ⟨_, _, hf⟩,
      fun Y hY ↦ let ⟨pf, nf, hYm⟩ :=
        (D.exists_isDiscrMPCCFeasible_iff scheme tEnd nSteps mSteps powerDemand Y).mpr hY
        hm Y pf nf hYm⟩,
    fun ⟨hf, _, hm⟩ ↦ ⟨hf, fun Y pf nf hY ↦ hm Y
      ((D.exists_isDiscrMPCCFeasible_iff scheme tEnd nSteps mSteps powerDemand Y).mp ⟨pf, nf, hY⟩)⟩⟩

/-! ### 4. Discretized Smooth NLP Problem and Positive-Inflow Equivalences -/

/-- Feasibility for the finite-dimensional smooth NLP district heating formulation with nodal
thermal energy balance and smooth temperature-propagation slacks `tempDiff`. -/
def NetworkDesign.IsDiscrNLPFeasible (D : NetworkDesign V) (scheme : ThermalScheme) (tEnd : ℝ)
    (nSteps : ℕ) (mSteps : (V × V) → ℕ) (powerDemand : (V × V) → ℕ → ℝ) (X : DiscrTrajectory V)
    (tempDiff : (V × V) → V → ℕ → ℝ) : Prop :=
  D.HasDiscrPipeDynamics scheme tEnd nSteps mSteps X ∧
    (∀ i ≤ nSteps, let q := D.massFlowAt (X.vel · i)
      D.net.IsMassBalanced q ∧
      D.net.HasPressureContinuity (X.pNode · i) (X.pStart · i) (X.pEnd · i) ∧
      D.net.HasThermalBalanceWithCp D.fluid.heatCapacity q (X.tStart · i) (X.tEnd · i) ∧
      D.net.HasNoAbsTempPropagation (X.vel · i) (X.tNode · i) (X.tStart · i) (X.tEnd · i)
        (fun a u ↦ tempDiff a u i) ∧
      D.net.HasConsumers D.fluid.heatCapacity D.tBf D.tFfMin (powerDemand · i) (X.vel · i) q
        (X.pStart · i) (X.pEnd · i) (X.tStart · i) (X.tEnd · i) ∧
      D.net.HasDepotAlg D.fluid.density D.fluid.heatCapacity D.pStag (X.vel · i) q (X.pStart · i)
        (X.pEnd · i) (X.tStart · i) (X.tEnd · i) (X.pNode · i)
        (X.pWaste i) (X.pGas i) (X.pPress i) ∧
      D.net.HasBoundsAt D.pLo D.pHi D.tLo D.tHi D.pWasteMax D.pGasMax D.pPressMax
        (X.pNode · i) (X.tNode · i) (X.pWaste i) (X.pGas i) (X.pPress i)) ∧
    HasDiscrDepotRampBounds tEnd nSteps D.xiP D.xiT X.pWaste
      (fun i ↦ arcNodeVal (X.tStart · i) (X.tEnd · i) D.net.depotArc D.net.depotArc.2)
/-- Logical characterization of `NetworkDesign.IsDiscrNLPFeasible`. -/
@[simp, grind =] theorem NetworkDesign.isDiscrNLPFeasible_iff {D : NetworkDesign V}
    {scheme : ThermalScheme} {tEnd : ℝ} {nSteps : ℕ} {mSteps : (V × V) → ℕ}
    {powerDemand : (V × V) → ℕ → ℝ} {X : DiscrTrajectory V} {tempDiff : (V × V) → V → ℕ → ℝ} :
    D.IsDiscrNLPFeasible scheme tEnd nSteps mSteps powerDemand X tempDiff ↔
      D.HasDiscrPipeDynamics scheme tEnd nSteps mSteps X ∧
        (∀ i ≤ nSteps, let q := D.massFlowAt (X.vel · i)
          D.net.IsMassBalanced q ∧
          D.net.HasPressureContinuity (X.pNode · i) (X.pStart · i) (X.pEnd · i) ∧
          D.net.HasThermalBalanceWithCp D.fluid.heatCapacity q (X.tStart · i) (X.tEnd · i) ∧
          D.net.HasNoAbsTempPropagation (X.vel · i) (X.tNode · i) (X.tStart · i) (X.tEnd · i)
            (fun a u ↦ tempDiff a u i) ∧
          D.net.HasConsumers D.fluid.heatCapacity D.tBf D.tFfMin (powerDemand · i) (X.vel · i) q
            (X.pStart · i) (X.pEnd · i) (X.tStart · i) (X.tEnd · i) ∧
          D.net.HasDepotAlg D.fluid.density D.fluid.heatCapacity D.pStag (X.vel · i) q
            (X.pStart · i) (X.pEnd · i) (X.tStart · i) (X.tEnd · i) (X.pNode · i)
            (X.pWaste i) (X.pGas i) (X.pPress i) ∧
          D.net.HasBoundsAt D.pLo D.pHi D.tLo D.tHi D.pWasteMax D.pGasMax D.pPressMax
            (X.pNode · i) (X.tNode · i) (X.pWaste i) (X.pGas i) (X.pPress i)) ∧
        HasDiscrDepotRampBounds tEnd nSteps D.xiP D.xiT X.pWaste
          (fun i ↦ arcNodeVal (X.tStart · i) (X.tEnd · i) D.net.depotArc D.net.depotArc.2) := by rfl

/-- Global optimality of `(X, tempDiff)` for the discretized smooth NLP control problem. -/
def NetworkDesign.IsDiscrNLPOptimal (D : NetworkDesign V) (scheme : ThermalScheme) (tEnd : ℝ)
    (nSteps : ℕ) (mSteps : (V × V) → ℕ) (powerDemand : (V × V) → ℕ → ℝ) (X : DiscrTrajectory V)
    (tempDiff : (V × V) → V → ℕ → ℝ) : Prop :=
  D.IsDiscrNLPFeasible scheme tEnd nSteps mSteps powerDemand X tempDiff ∧
    ∀ (Y : DiscrTrajectory V) (tempDiff' : (V × V) → V → ℕ → ℝ),
      D.IsDiscrNLPFeasible scheme tEnd nSteps mSteps powerDemand Y tempDiff' →
        D.discrTrajectoryCost tEnd nSteps X ≤ D.discrTrajectoryCost tEnd nSteps Y
/-- Logical characterization of `NetworkDesign.IsDiscrNLPOptimal`. -/
@[simp, grind =] theorem NetworkDesign.isDiscrNLPOptimal_iff {D : NetworkDesign V}
    {scheme : ThermalScheme} {tEnd : ℝ} {nSteps : ℕ} {mSteps : (V × V) → ℕ}
    {powerDemand : (V × V) → ℕ → ℝ} {X : DiscrTrajectory V} {tempDiff : (V × V) → V → ℕ → ℝ} :
    D.IsDiscrNLPOptimal scheme tEnd nSteps mSteps powerDemand X tempDiff ↔
      D.IsDiscrNLPFeasible scheme tEnd nSteps mSteps powerDemand X tempDiff ∧
        ∀ (Y : DiscrTrajectory V) (tempDiff' : (V × V) → V → ℕ → ℝ),
          D.IsDiscrNLPFeasible scheme tEnd nSteps mSteps powerDemand Y tempDiff' →
            D.discrTrajectoryCost tEnd nSteps X ≤ D.discrTrajectoryCost tEnd nSteps Y := by rfl

private lemma instant_nlp_mixing_of_isInstantFeasible {D : NetworkDesign V}
    {powerDemand vel pStart pEnd tStart tEnd : (V × V) → ℝ} {pNode tNode : V → ℝ}
    {pWaste pGas pPress : ℝ}
    (h : D.IsInstantFeasible powerDemand vel pStart pEnd tStart tEnd pNode tNode
      pWaste pGas pPress) :
    D.net.HasThermalBalanceWithCp D.fluid.heatCapacity (D.massFlowAt vel) tStart tEnd ∧
      D.net.HasNoAbsTempPropagation vel tNode tStart tEnd
        (fun a u ↦ |arcNodeVal tStart tEnd a u - tNode u|) := by
  obtain ⟨hbal, _, hmix, _, _, _⟩ := D.isInstantFeasible_iff.mp h
  refine ⟨(D.net.hasThermalBalanceWithCp_iff_hasThermalBalance D.fluid.heatCapacity_pos
      (D.massFlowAt vel) tStart tEnd).mpr (Network.hasThermalBalance_iff.mpr fun u hu ↦ ?_),
    Network.hasNoAbsTempPropagation_iff.mpr fun u hu ↦ ?_⟩
  · rw [Network.hasThermalBalanceAt_iff]
    have hin : ∑ a ∈ D.net.inEdges u, D.massFlowAt vel a * arcNodeVal tStart tEnd a u =
        ∑ a ∈ D.net.inEdges u, D.massFlowAt vel a * tEnd a :=
      Finset.sum_congr rfl fun a ha ↦ by rw [D.net.arcNodeVal_of_mem_inEdges tStart tEnd ha]
    have hout : ∑ a ∈ D.net.outEdges u, D.massFlowAt vel a * arcNodeVal tStart tEnd a u =
        ∑ a ∈ D.net.outEdges u, D.massFlowAt vel a * tStart a :=
      Finset.sum_congr rfl fun a ha ↦ by rw [D.net.arcNodeVal_of_mem_outEdges tStart tEnd ha]
    rw [hin, hout]; refine D.net.nodal_thermal_balance_of_mixing (fun a ha ↦ ?_)
      (Network.isMassBalanced_iff.mp hbal u hu) (Network.hasTemperatureMixing_iff.mp hmix u hu)
    have hd := D.diam_pos a (D.net.incEdges_subset_arcs u ha)
    rw [D.massFlowAt_def, arcMassFlow_def]
    exact ⟨(massFlow_nonneg_iff hd D.fluid.density_pos).mpr,
      (massFlow_nonpos_iff hd D.fluid.density_pos).mpr⟩
  · obtain ⟨hout, hin⟩ := Network.hasTempPropagationAt_iff.mp
      ((D.net.hasTempPropagationAt_iff_forall_outflowArcs vel tNode tStart tEnd u).mpr
        (Network.hasTemperatureMixingAt_iff.mp (Network.hasTemperatureMixing_iff.mp hmix u hu)).2.2)
    exact Network.hasNoAbsTempPropagationAt_iff.mpr
      ⟨hout, fun _ _ ↦ le_abs_self _, fun _ _ ↦ (abs_sub_le_iff.mp le_rfl).2,
        hin, fun _ _ ↦ le_abs_self _, fun _ _ ↦ (abs_sub_le_iff.mp le_rfl).2⟩

/-- **Unconditional Richmann-to-NLP lifting**: any `IsDiscrRichmannFeasible` trajectory `X`
satisfies `IsDiscrNLPFeasible` with `tempDiff a u i = |T_{a:u}(t_i) - T_u(t_i)|`. -/
theorem NetworkDesign.IsDiscrRichmannFeasible.isDiscrNLPFeasible_abs {D : NetworkDesign V}
    {scheme : ThermalScheme} {tEnd : ℝ} {nSteps : ℕ} {mSteps : (V × V) → ℕ}
    {powerDemand : (V × V) → ℕ → ℝ} {X : DiscrTrajectory V}
    (hX : D.IsDiscrRichmannFeasible scheme tEnd nSteps mSteps powerDemand X) :
    D.IsDiscrNLPFeasible scheme tEnd nSteps mSteps powerDemand X
      (fun a u i ↦ |arcNodeVal (X.tStart · i) (X.tEnd · i) a u - X.tNode u i|) := by
  obtain ⟨hpipe, hinst, hramp⟩ := D.isDiscrRichmannFeasible_iff.mp hX
  refine D.isDiscrNLPFeasible_iff.mpr ⟨hpipe, fun i hi ↦ ?_, hramp⟩
  obtain ⟨htherm, hprop⟩ := instant_nlp_mixing_of_isInstantFeasible (hinst i hi)
  obtain ⟨hbal, hpcont, _, hcons, hdep, hbds⟩ := D.isInstantFeasible_iff.mp (hinst i hi)
  exact ⟨hbal, hpcont, htherm, hprop, hcons, hdep, hbds⟩

/-- **Exact positive-inflow NLP projection equivalence**: under positive nodal mass inflows across
all `i ≤ nSteps` and `u ∈ D.net.nodes`, `X` admits `tempDiff` satisfying `IsDiscrNLPFeasible` if
and only if `X` satisfies `IsDiscrRichmannFeasible`. -/
theorem NetworkDesign.exists_isDiscrNLPFeasible_iff_of_pos_inflow {D : NetworkDesign V}
    {scheme : ThermalScheme} {tEnd : ℝ} {nSteps : ℕ} {mSteps : (V × V) → ℕ}
    {powerDemand : (V × V) → ℕ → ℝ} {X : DiscrTrajectory V}
    (hin : ∀ i ≤ nSteps, ∀ u ∈ D.net.nodes,
      0 < D.net.nodalInflow (X.vel · i) (D.massFlowAt (X.vel · i)) u) :
    (∃ tempDiff, D.IsDiscrNLPFeasible scheme tEnd nSteps mSteps powerDemand X tempDiff) ↔
      D.IsDiscrRichmannFeasible scheme tEnd nSteps mSteps powerDemand X := by
  refine ⟨?_, fun hX ↦ ⟨_, hX.isDiscrNLPFeasible_abs⟩⟩
  rintro ⟨tempDiff, h⟩; obtain ⟨hpipe, hstep, hramp⟩ := D.isDiscrNLPFeasible_iff.mp h
  refine D.isDiscrRichmannFeasible_iff.mpr ⟨hpipe, fun i hi ↦ ?_, hramp⟩
  obtain ⟨hbal, hpcont, hthermCp, hnoabs, hcons, hdep, hbds⟩ := hstep i hi
  have htherm := (D.net.hasThermalBalanceWithCp_iff_hasThermalBalance D.fluid.heatCapacity_pos
    _ _ _).mp hthermCp
  have hmix : D.net.HasTemperatureMixing (X.vel · i) (D.massFlowAt (X.vel · i))
      (X.tNode · i) (X.tStart · i) (X.tEnd · i) := by
    have hin_i := hin i hi; rw [D.massFlowAt_def] at hbal htherm hin_i ⊢
    exact (D.net.nlp_noAbs_mixing_iff_hasTemperatureMixing D.diam (X.vel · i) (X.tNode · i)
      (X.tStart · i) (X.tEnd · i) D.fluid.density_pos D.diam_pos hbal hin_i).mp
      ⟨htherm, ⟨fun a u ↦ tempDiff a u i, hnoabs⟩⟩
  exact D.isInstantFeasible_iff.mpr ⟨hbal, hpcont, hmix, hcons, hdep, hbds⟩

/-- Under positive nodal inflows, smooth NLP feasibility is equivalent to MPCC feasibility. -/
theorem NetworkDesign.exists_isDiscrNLPFeasible_iff_exists_isDiscrMPCCFeasible_of_pos_inflow
    {D : NetworkDesign V} {scheme : ThermalScheme} {tEnd : ℝ} {nSteps : ℕ} {mSteps : (V × V) → ℕ}
    {powerDemand : (V × V) → ℕ → ℝ} {X : DiscrTrajectory V}
    (hin : ∀ i ≤ nSteps, ∀ u ∈ D.net.nodes,
      0 < D.net.nodalInflow (X.vel · i) (D.massFlowAt (X.vel · i)) u) :
    (∃ tempDiff, D.IsDiscrNLPFeasible scheme tEnd nSteps mSteps powerDemand X tempDiff) ↔
      ∃ posFlow negFlow,
        D.IsDiscrMPCCFeasible scheme tEnd nSteps mSteps powerDemand X posFlow negFlow := by
  rw [D.exists_isDiscrNLPFeasible_iff_of_pos_inflow hin, D.exists_isDiscrMPCCFeasible_iff]

/-- Any `IsDiscrNLPOptimal` solution maintaining positive nodal inflows is globally optimal for
the discretized Richmann problem. -/
theorem NetworkDesign.IsDiscrNLPOptimal.isDiscrRichmannOptimal_of_pos_inflow {D : NetworkDesign V}
    {scheme : ThermalScheme} {tEnd : ℝ} {nSteps : ℕ} {mSteps : (V × V) → ℕ}
    {powerDemand : (V × V) → ℕ → ℝ} {X : DiscrTrajectory V} {tempDiff : (V × V) → V → ℕ → ℝ}
    (hOpt : D.IsDiscrNLPOptimal scheme tEnd nSteps mSteps powerDemand X tempDiff)
    (hin : ∀ i ≤ nSteps, ∀ u ∈ D.net.nodes,
      0 < D.net.nodalInflow (X.vel · i) (D.massFlowAt (X.vel · i)) u) :
    D.IsDiscrRichmannOptimal scheme tEnd nSteps mSteps powerDemand X :=
  let ⟨hf, hm⟩ := D.isDiscrNLPOptimal_iff.mp hOpt
  D.isDiscrRichmannOptimal_iff.mpr
    ⟨(D.exists_isDiscrNLPFeasible_iff_of_pos_inflow hin).mp ⟨tempDiff, hf⟩,
      fun Y hY ↦ hm Y _ hY.isDiscrNLPFeasible_abs⟩

/-! ### 5. Concrete `HorizonNLP` Instantiation and Instantaneous-Control Bridge -/

/-- Single-time-slice decision variables $x_i$ at discrete time point $t_i$ for the smooth NLP. -/
@[ext] structure DiscrSlice (V : Type*) where
  /-- Arc flow velocity $v_a(t_i)$. -/ vel : (V × V) → ℝ
  /-- Pipe spatial temperature grid $T_a(x_{a, k}, t_i)$. -/ tempGrid : (V × V) → ℕ → ℝ
  /-- Nodal pressure $p_u(t_i)$. -/ pNode : V → ℝ
  /-- Nodal mixed temperature $T_u(t_i)$. -/ tNode : V → ℝ
  /-- Arc inlet pressure $p_a(0, t_i)$. -/ pStart : (V × V) → ℝ
  /-- Arc outlet pressure $p_a(L_a, t_i)$. -/ pEnd : (V × V) → ℝ
  /-- Arc inlet temperature $T_a(0, t_i)$. -/ tStart : (V × V) → ℝ
  /-- Arc outlet temperature $T_a(L_a, t_i)$. -/ tEnd : (V × V) → ℝ
  /-- Auxiliary temperature-propagation slack $\Delta T_{a, u}(t_i)$. -/ tempDiff : (V × V) → V → ℝ
  /-- Waste-incineration thermal power $P_{\mathrm{w}}(t_i)$. -/ pWaste : ℝ
  /-- Gas-combustion thermal power $P_{\mathrm{g}}(t_i)$. -/ pGas : ℝ
  /-- Hydraulic pumping power $P_{\mathrm{p}}(t_i)$. -/ pPress : ℝ

/-- Assembles a time-indexed sequence of `DiscrSlice` iterates into a `DiscrTrajectory`. -/
def DiscrSlice.assembleTrajectory (x : ℕ → DiscrSlice V) : DiscrTrajectory V :=
  { vel := fun a i ↦ (x i).vel a, tempGrid := fun a k i ↦ (x i).tempGrid a k,
    pNode := fun u i ↦ (x i).pNode u, tNode := fun u i ↦ (x i).tNode u,
    pStart := fun a i ↦ (x i).pStart a, pEnd := fun a i ↦ (x i).pEnd a,
    tStart := fun a i ↦ (x i).tStart a, tEnd := fun a i ↦ (x i).tEnd a,
    pWaste := fun i ↦ (x i).pWaste, pGas := fun i ↦ (x i).pGas, pPress := fun i ↦ (x i).pPress }

/-- Extracts the `DiscrSlice` at time index `i` from `(X, tempDiff)`. -/
def DiscrTrajectory.sliceAt (X : DiscrTrajectory V) (tempDiff : (V × V) → V → ℕ → ℝ) (i : ℕ) :
    DiscrSlice V :=
  { vel := (X.vel · i), tempGrid := fun a k ↦ X.tempGrid a k i, pNode := (X.pNode · i),
    tNode := (X.tNode · i), pStart := (X.pStart · i), pEnd := (X.pEnd · i),
    tStart := (X.tStart · i), tEnd := (X.tEnd · i), tempDiff := fun a u ↦ tempDiff a u i,
    pWaste := X.pWaste i, pGas := X.pGas i, pPress := X.pPress i }

/-- Assembling the time slices of `(X, tempDiff)` recovers `X`. -/
@[simp, grind =] theorem DiscrSlice.assembleTrajectory_sliceAt (X : DiscrTrajectory V)
    (tempDiff : (V × V) → V → ℕ → ℝ) : DiscrSlice.assembleTrajectory (X.sliceAt tempDiff) = X := by
  rfl
/-- Slicing `DiscrSlice.assembleTrajectory x` with its own `tempDiff` recovers `x i`. -/
@[simp, grind =] theorem DiscrTrajectory.sliceAt_assembleTrajectory (x : ℕ → DiscrSlice V)
    (i : ℕ) :
    (DiscrSlice.assembleTrajectory x).sliceAt (fun a u j ↦ (x j).tempDiff a u) i = x i := by rfl

/-- Samples a `StationarySnapshot` onto the spatial pipe grids `spaceNode` to form $x_0$. -/
noncomputable def StationarySnapshot.toDiscrSlice (S : StationarySnapshot V) (D : NetworkDesign V)
    (mSteps : (V × V) → ℕ) : DiscrSlice V :=
  { vel := S.vel, tempGrid := fun a k ↦ S.tempPipe a (spaceNode (D.pipe a).length (mSteps a) k),
    pNode := S.pNode, tNode := S.tNode, pStart := S.pStart, pEnd := S.pEnd, tStart := S.tStart,
    tEnd := S.tEnd, tempDiff := fun a u ↦ |arcNodeVal S.tStart S.tEnd a u - S.tNode u|,
    pWaste := S.pWaste, pGas := S.pGas, pPress := S.pPress }

/-- Two-step coupling equality index type for `NetworkDesign.toDiscrHorizonNLP`. -/
abbrev DiscrCoupEqIdx (D : NetworkDesign V) (mSteps : (V × V) → ℕ) :=
  {a // a ∈ D.net.pipeArcs} ⊕ (Σ a : {a // a ∈ D.net.pipeArcs}, Fin (mSteps a.1))
/-- Single-step stage equality index type for `NetworkDesign.toDiscrHorizonNLP`. -/
abbrev DiscrStageEqIdx (D : NetworkDesign V) :=
  (({a // a ∈ D.net.pipeArcs} × Bool) ⊕ ({u // u ∈ D.net.nodes} ⊕ ({a // a ∈ D.net.arcs} × Bool))) ⊕
    ({u // u ∈ D.net.nodes} ⊕ (({a // a ∈ D.net.consumerArcs} × Bool) ⊕ Fin 3))
/-- Single-step stage inequality index type for `NetworkDesign.toDiscrHorizonNLP`. -/
abbrev DiscrStageIneqIdx (D : NetworkDesign V) :=
  (((Σ u : {u // u ∈ D.net.nodes}, {a // a ∈ D.net.outEdges u.1} × Fin 3) ⊕
      (Σ u : {u // u ∈ D.net.nodes}, {a // a ∈ D.net.inEdges u.1} × Fin 3)) ⊕
    (({a // a ∈ D.net.consumerArcs} × Fin 3) ⊕ Unit)) ⊕ (({u // u ∈ D.net.nodes} × Fin 4) ⊕ Fin 6)

private noncomputable def thermalStepResidual (P : Pipe) (scheme : ThermalScheme) (F : Fluid)
    (dt : ℝ) (m : ℕ) (velNext : ℝ) (tempCurr tempPrev : ℕ → ℝ) (k : Fin m) : ℝ :=
  let dx := spaceStep P.length m; let rate := pipeThermalLossRate P F F.density
  match scheme with
  | .implEuler => (tempCurr (k.1 + 1) - tempPrev (k.1 + 1)) / dt +
      velNext * ((tempCurr (k.1 + 1) - tempCurr k.1) / dx) +
      rate * (tempCurr (k.1 + 1) - F.soilTemp)
  | .centralDiff =>
      if k.1 + 1 < m then (tempCurr (k.1 + 1) - tempPrev (k.1 + 1)) / dt +
        velNext * ((tempCurr (k.1 + 2) - tempCurr k.1) / (2 * dx)) +
        rate * (tempCurr (k.1 + 1) - F.soilTemp)
      else (tempCurr m - tempPrev m) / dt + velNext * ((tempCurr m - tempCurr (m - 1)) / dx) +
        rate * (tempCurr m - F.soilTemp)

/-- Concrete `HorizonNLP` representation of the smooth discretized district heating control
problem over `DiscrSlice V` with smooth scalar equality (`= 0`) and inequality (`≥ 0`) residuals. -/
noncomputable def NetworkDesign.toDiscrHorizonNLP (D : NetworkDesign V) (scheme : ThermalScheme)
    (tEnd : ℝ) (nSteps : ℕ) (mSteps : (V × V) → ℕ) (powerDemand : (V × V) → ℕ → ℝ) :
    HorizonNLP (DiscrSlice V) (DiscrCoupEqIdx D mSteps) (Fin 4)
      (DiscrStageEqIdx D) (DiscrStageIneqIdx D) where
  nSteps := nSteps
  stepObj _ xCurr xPrev := (timeStep tEnd nSteps / 2) *
    (D.ωw * (xPrev.pWaste + xCurr.pWaste) + D.ωg * (xPrev.pGas + xCurr.pGas) +
      D.ωp * (xPrev.pPress + xCurr.pPress))
  coupEq _ xCurr xPrev := let dt := timeStep tEnd nSteps
    Sum.elim
      (fun a ↦ let P := D.pipe a.1
        D.fluid.density * ((xCurr.vel a.1 - xPrev.vel a.1) / dt) +
          (xCurr.pEnd a.1 - xCurr.pStart a.1) / P.length +
          D.fluid.gravity * D.fluid.density * P.slope +
          pipeFrictionTerm P.friction P.diam D.fluid.density (xCurr.vel a.1))
      (fun ⟨a, k⟩ ↦ thermalStepResidual (D.pipe a.1) scheme D.fluid dt (mSteps a.1)
        (xCurr.vel a.1) (xCurr.tempGrid a.1) (xPrev.tempGrid a.1) k)
  coupIneq _ xCurr xPrev k :=
    let dt := timeStep tEnd nSteps
    let tCurr := arcNodeVal xCurr.tStart xCurr.tEnd D.net.depotArc D.net.depotArc.2
    let tPrev := arcNodeVal xPrev.tStart xPrev.tEnd D.net.depotArc D.net.depotArc.2
    if k.1 = 0 then D.xiP * dt - (xCurr.pWaste - xPrev.pWaste)
    else if k.1 = 1 then D.xiP * dt - (xPrev.pWaste - xCurr.pWaste)
    else if k.1 = 2 then D.xiT * dt - (tCurr - tPrev) else D.xiT * dt - (tPrev - tCurr)
  stageEq i xCurr := let q := D.massFlowAt xCurr.vel
    Sum.elim
      (Sum.elim
        (fun ⟨a, b⟩ ↦ if b then xCurr.tEnd a.1 - xCurr.tempGrid a.1 (mSteps a.1)
          else xCurr.tStart a.1 - xCurr.tempGrid a.1 0)
        (Sum.elim (fun u ↦ (∑ a ∈ D.net.inEdges u.1, q a) - ∑ a ∈ D.net.outEdges u.1, q a)
          (fun ⟨a, b⟩ ↦ if b then xCurr.pEnd a.1 - xCurr.pNode a.1.2
            else xCurr.pStart a.1 - xCurr.pNode a.1.1)))
      (Sum.elim
        (fun u ↦ (∑ a ∈ D.net.inEdges u.1, q a * arcNodeVal xCurr.tStart xCurr.tEnd a u.1 *
            D.fluid.heatCapacity) - ∑ a ∈ D.net.outEdges u.1,
            q a * arcNodeVal xCurr.tStart xCurr.tEnd a u.1 * D.fluid.heatCapacity)
        (Sum.elim
          (fun ⟨a, b⟩ ↦ if b then xCurr.tEnd a.1 - D.tBf
            else powerDemand a.1 i -
              q a.1 * D.fluid.heatCapacity * (xCurr.tStart a.1 - xCurr.tEnd a.1))
          (fun k ↦ match k.1 with
            | 0 => xCurr.pNode D.net.depotArc.1 - D.pStag
            | 1 => xCurr.pPress - (q D.net.depotArc / D.fluid.density) *
                (xCurr.pEnd D.net.depotArc - xCurr.pStart D.net.depotArc)
            | _ => xCurr.pWaste + xCurr.pGas - q D.net.depotArc * D.fluid.heatCapacity *
                (xCurr.tEnd D.net.depotArc - xCurr.tStart D.net.depotArc))))
  stageIneq _ xCurr :=
    Sum.elim
      (Sum.elim
        (Sum.elim
          (fun ⟨u, a, b⟩ ↦ match b.1 with
            | 0 => -(xCurr.vel a.1 * xCurr.tempDiff a.1 u.1)
            | 1 => xCurr.tempDiff a.1 u.1 -
                (arcNodeVal xCurr.tStart xCurr.tEnd a.1 u.1 - xCurr.tNode u.1)
            | _ => xCurr.tempDiff a.1 u.1 -
                (xCurr.tNode u.1 - arcNodeVal xCurr.tStart xCurr.tEnd a.1 u.1))
          (fun ⟨u, a, b⟩ ↦ match b.1 with
            | 0 => xCurr.vel a.1 * xCurr.tempDiff a.1 u.1
            | 1 => xCurr.tempDiff a.1 u.1 -
                (arcNodeVal xCurr.tStart xCurr.tEnd a.1 u.1 - xCurr.tNode u.1)
            | _ => xCurr.tempDiff a.1 u.1 -
                (xCurr.tNode u.1 - arcNodeVal xCurr.tStart xCurr.tEnd a.1 u.1)))
        (Sum.elim (fun ⟨a, b⟩ ↦ match b.1 with
            | 0 => xCurr.vel a.1 | 1 => xCurr.tStart a.1 - D.tFfMin a.1
            | _ => xCurr.pStart a.1 - xCurr.pEnd a.1)
          (fun _ ↦ xCurr.vel D.net.depotArc)))
      (Sum.elim
        (fun ⟨u, b⟩ ↦ match b.1 with
          | 0 => xCurr.pNode u.1 - D.pLo u.1 | 1 => D.pHi u.1 - xCurr.pNode u.1
          | 2 => xCurr.tNode u.1 - D.tLo u.1 | _ => D.tHi u.1 - xCurr.tNode u.1)
        (fun b ↦ match b.1 with
          | 0 => xCurr.pWaste | 1 => D.pWasteMax - xCurr.pWaste | 2 => xCurr.pGas
          | 3 => D.pGasMax - xCurr.pGas | 4 => xCurr.pPress | _ => D.pPressMax - xCurr.pPress))

/-- **Exact objective bridge**: `HorizonNLP.totalObj` of `D.toDiscrHorizonNLP` equals
`D.discrTrajectoryCost` of `DiscrSlice.assembleTrajectory x`. -/
theorem NetworkDesign.toDiscrHorizonNLP_totalObj (D : NetworkDesign V) (scheme : ThermalScheme)
    (tEnd : ℝ) (nSteps : ℕ) (mSteps : (V × V) → ℕ) (powerDemand : (V × V) → ℕ → ℝ)
    (x : ℕ → DiscrSlice V) :
    (D.toDiscrHorizonNLP scheme tEnd nSteps mSteps powerDemand).totalObj x =
      D.discrTrajectoryCost tEnd nSteps (DiscrSlice.assembleTrajectory x) := by
  rw [D.discrTrajectoryCost_def]
  exact (discrCost_eq_totalObj (D.toDiscrHorizonNLP scheme tEnd nSteps mSteps powerDemand)
    tEnd D.ωw D.ωg D.ωp DiscrSlice.pWaste DiscrSlice.pGas DiscrSlice.pPress x fun _ _ ↦ rfl).symm

private lemma stage_constraints_iff {D : NetworkDesign V} {scheme : ThermalScheme} {tEnd : ℝ}
    {nSteps : ℕ} {mSteps : (V × V) → ℕ} {powerDemand : (V × V) → ℕ → ℝ} {i : ℕ}
    {s : DiscrSlice V} :
    ((∀ k, (D.toDiscrHorizonNLP scheme tEnd nSteps mSteps powerDemand).stageEq i s k = 0) ∧
      (∀ k, 0 ≤ (D.toDiscrHorizonNLP scheme tEnd nSteps mSteps powerDemand).stageIneq i s k)) ↔
      (∀ a ∈ D.net.pipeArcs, s.tStart a = s.tempGrid a 0 ∧ s.tEnd a = s.tempGrid a (mSteps a)) ∧
        D.net.IsMassBalanced (D.massFlowAt s.vel) ∧
        D.net.HasPressureContinuity s.pNode s.pStart s.pEnd ∧
        D.net.HasThermalBalanceWithCp D.fluid.heatCapacity (D.massFlowAt s.vel) s.tStart s.tEnd ∧
        D.net.HasNoAbsTempPropagation s.vel s.tNode s.tStart s.tEnd s.tempDiff ∧
        D.net.HasConsumers D.fluid.heatCapacity D.tBf D.tFfMin (powerDemand · i) s.vel
          (D.massFlowAt s.vel) s.pStart s.pEnd s.tStart s.tEnd ∧
        D.net.HasDepotAlg D.fluid.density D.fluid.heatCapacity D.pStag s.vel (D.massFlowAt s.vel)
          s.pStart s.pEnd s.tStart s.tEnd s.pNode s.pWaste s.pGas s.pPress ∧
        D.net.HasBoundsAt D.pLo D.pHi D.tLo D.tHi D.pWasteMax D.pGasMax D.pPressMax
          s.pNode s.tNode s.pWaste s.pGas s.pPress := by
  rw [Network.isMassBalanced_iff, D.net.hasPressureContinuity_iff_forall_arcs,
    Network.hasThermalBalanceWithCp_iff, Network.hasNoAbsTempPropagation_iff,
    D.net.hasConsumers_iff_endpoints, D.net.hasDepotAlg_iff_endpoints, Network.hasBoundsAt_iff]
  refine ⟨fun ⟨hE, hI⟩ ↦ ?_, fun ⟨hpipe, hbal, hpcont, hth, hprop, hcons, hdep, hbds⟩ ↦ ⟨?_, ?_⟩⟩
  · exact ⟨fun a ha ↦ ⟨sub_eq_zero.mp (hE (.inl (.inl (⟨a, ha⟩, false)))),
        sub_eq_zero.mp (hE (.inl (.inl (⟨a, ha⟩, true))))⟩,
      fun u hu ↦ Network.isMassBalancedAt_iff.mpr
        (sub_eq_zero.mp (hE (.inl (.inr (.inl ⟨u, hu⟩))))),
      fun a ha ↦ ⟨sub_eq_zero.mp (hE (.inl (.inr (.inr (⟨a, ha⟩, false))))),
        sub_eq_zero.mp (hE (.inl (.inr (.inr (⟨a, ha⟩, true)))))⟩,
      fun u hu ↦ Network.hasThermalBalanceWithCpAt_iff.mpr
        (sub_eq_zero.mp (hE (.inr (.inl ⟨u, hu⟩)))),
      fun u hu ↦ Network.hasNoAbsTempPropagationAt_iff.mpr
        ⟨fun a ha ↦ neg_nonneg.mp (hI (.inl (.inl (.inl ⟨⟨u, hu⟩, ⟨a, ha⟩, 0⟩)))),
          fun a ha ↦ sub_nonneg.mp (hI (.inl (.inl (.inl ⟨⟨u, hu⟩, ⟨a, ha⟩, 1⟩)))),
          fun a ha ↦ sub_nonneg.mp (hI (.inl (.inl (.inl ⟨⟨u, hu⟩, ⟨a, ha⟩, 2⟩)))),
          fun a ha ↦ hI (.inl (.inl (.inr ⟨⟨u, hu⟩, ⟨a, ha⟩, 0⟩))),
          fun a ha ↦ sub_nonneg.mp (hI (.inl (.inl (.inr ⟨⟨u, hu⟩, ⟨a, ha⟩, 1⟩)))),
          fun a ha ↦ sub_nonneg.mp (hI (.inl (.inl (.inr ⟨⟨u, hu⟩, ⟨a, ha⟩, 2⟩))))⟩,
      fun a ha ↦ ⟨hI (.inl (.inr (.inl (⟨a, ha⟩, 0)))),
        sub_eq_zero.mp (hE (.inr (.inr (.inl (⟨a, ha⟩, false))))),
        sub_eq_zero.mp (hE (.inr (.inr (.inl (⟨a, ha⟩, true))))),
        sub_nonneg.mp (hI (.inl (.inr (.inl (⟨a, ha⟩, 1))))),
        sub_nonneg.mp (hI (.inl (.inr (.inl (⟨a, ha⟩, 2)))))⟩,
      ⟨D.fluid.density_pos, hI (.inl (.inr (.inr ()))), sub_eq_zero.mp (hE (.inr (.inr (.inr 0)))),
        sub_eq_zero.mp (hE (.inr (.inr (.inr 1)))), sub_eq_zero.mp (hE (.inr (.inr (.inr 2))))⟩,
      ⟨fun u hu ↦ ⟨⟨sub_nonneg.mp (hI (.inr (.inl (⟨u, hu⟩, 0)))),
          sub_nonneg.mp (hI (.inr (.inl (⟨u, hu⟩, 1))))⟩,
        ⟨sub_nonneg.mp (hI (.inr (.inl (⟨u, hu⟩, 2)))),
          sub_nonneg.mp (hI (.inr (.inl (⟨u, hu⟩, 3))))⟩⟩,
        ⟨hI (.inr (.inr 0)), sub_nonneg.mp (hI (.inr (.inr 1)))⟩,
        ⟨hI (.inr (.inr 2)), sub_nonneg.mp (hI (.inr (.inr 3)))⟩,
        ⟨hI (.inr (.inr 4)), sub_nonneg.mp (hI (.inr (.inr 5)))⟩⟩⟩
  · rintro ((⟨a, b⟩ | (u | ⟨a, b⟩)) | (u | (⟨a, b⟩ | b)))
    · cases b <;> [exact sub_eq_zero.mpr (hpipe a.1 a.2).1; exact sub_eq_zero.mpr (hpipe a.1 a.2).2]
    · exact sub_eq_zero.mpr (Network.isMassBalancedAt_iff.mp (hbal u.1 u.2))
    · cases b <;> [exact sub_eq_zero.mpr (hpcont a.1 a.2).1;
        exact sub_eq_zero.mpr (hpcont a.1 a.2).2]
    · exact sub_eq_zero.mpr (Network.hasThermalBalanceWithCpAt_iff.mp (hth u.1 u.2))
    · cases b <;> [exact sub_eq_zero.mpr (hcons a.1 a.2).2.1;
        exact sub_eq_zero.mpr (hcons a.1 a.2).2.2.1]
    · fin_cases b <;> [exact sub_eq_zero.mpr hdep.2.2.1; exact sub_eq_zero.mpr hdep.2.2.2.1;
        exact sub_eq_zero.mpr hdep.2.2.2.2]
  · rintro (((⟨u, a, b⟩ | ⟨u, a, b⟩) | (⟨a, b⟩ | _)) | (⟨u, b⟩ | b))
    · obtain ⟨h0, h1, h2, _, _, _⟩ := Network.hasNoAbsTempPropagationAt_iff.mp (hprop u.1 u.2)
      fin_cases b <;> [exact neg_nonneg.mpr (h0 a.1 a.2); exact sub_nonneg.mpr (h1 a.1 a.2);
        exact sub_nonneg.mpr (h2 a.1 a.2)]
    · obtain ⟨_, _, _, h3, h4, h5⟩ := Network.hasNoAbsTempPropagationAt_iff.mp (hprop u.1 u.2)
      fin_cases b <;> [exact h3 a.1 a.2; exact sub_nonneg.mpr (h4 a.1 a.2);
        exact sub_nonneg.mpr (h5 a.1 a.2)]
    · fin_cases b <;> [exact (hcons a.1 a.2).1; exact sub_nonneg.mpr (hcons a.1 a.2).2.2.2.1;
        exact sub_nonneg.mpr (hcons a.1 a.2).2.2.2.2]
    · exact hdep.2.1
    · obtain ⟨hp, ht⟩ := hbds.1 u.1 u.2
      fin_cases b <;> [exact sub_nonneg.mpr hp.1; exact sub_nonneg.mpr hp.2;
        exact sub_nonneg.mpr ht.1; exact sub_nonneg.mpr ht.2]
    · fin_cases b <;> [exact hbds.2.1.1; exact sub_nonneg.mpr hbds.2.1.2; exact hbds.2.2.1.1;
        exact sub_nonneg.mpr hbds.2.2.1.2; exact hbds.2.2.2.1; exact sub_nonneg.mpr hbds.2.2.2.2]

/-- **Stage-0 feasibility of stationary snapshots**: if `S` satisfies
`D.IsStationaryFeasible (powerDemand · 0) S` and every pipe has `1 ≤ mSteps a`, then
`S.toDiscrSlice D mSteps` satisfies all single-step stage equalities and inequalities at $i = 0$. -/
theorem StationarySnapshot.stageFeasible_zero_toDiscrSlice (S : StationarySnapshot V)
    (D : NetworkDesign V) (scheme : ThermalScheme) (tEnd : ℝ) (nSteps : ℕ)
    {mSteps : (V × V) → ℕ} {powerDemand : (V × V) → ℕ → ℝ}
    (hS : D.IsStationaryFeasible (powerDemand · 0) S) (hm : ∀ a ∈ D.net.pipeArcs, 1 ≤ mSteps a) :
    (∀ k, (D.toDiscrHorizonNLP scheme tEnd nSteps mSteps powerDemand).stageEq 0
        (S.toDiscrSlice D mSteps) k = 0) ∧
      (∀ k, 0 ≤ (D.toDiscrHorizonNLP scheme tEnd nSteps mSteps powerDemand).stageIneq 0
        (S.toDiscrSlice D mSteps) k) := by
  obtain ⟨hpipes, hinst⟩ := D.isStationaryFeasible_iff.mp hS
  obtain ⟨hth, hprop⟩ := instant_nlp_mixing_of_isInstantFeasible hinst
  obtain ⟨hbal, hpcont, _, hcons, hdep, hbds⟩ := D.isInstantFeasible_iff.mp hinst
  refine stage_constraints_iff.mpr ⟨fun a ha ↦ ?_, hbal, hpcont, hth, hprop, hcons, hdep, hbds⟩
  obtain ⟨_, _, h0, hL⟩ := hpipes a ha; dsimp only [StationarySnapshot.toDiscrSlice]
  rw [spaceNode_zero, spaceNode_self (D.pipe a).length (hm a ha)]; exact ⟨h0, hL⟩

private lemma forall_Icc_one_iff {P : ℕ → Prop} {n : ℕ} :
    (∀ i ∈ Finset.Icc 1 n, P i) ↔ ∀ j < n, P (j + 1) :=
  ⟨fun h j hj ↦ h (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), fun h i hi ↦ by
    obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hi
    simpa [Nat.sub_add_cancel h1] using h (i - 1) (by omega)⟩

private lemma forall_coupEq_zero_iff {D : NetworkDesign V} {scheme : ThermalScheme} {tEnd : ℝ}
    {nSteps : ℕ} {mSteps : (V × V) → ℕ} (powerDemand : (V × V) → ℕ → ℝ)
    (htEnd : 0 < tEnd) (hn : 0 < nSteps) (hm : ∀ a ∈ D.net.pipeArcs, 1 ≤ mSteps a)
    {x : ℕ → DiscrSlice V} :
    (∀ i ∈ Finset.Icc 1 nSteps, ∀ k,
      (D.toDiscrHorizonNLP scheme tEnd nSteps mSteps powerDemand).coupEq i
        (x i) (x (i - 1)) k = 0) ↔
      ∀ a ∈ D.net.pipeArcs,
        IsImplEulerMomentumOn (D.pipe a) D.fluid (D.pipe a).friction tEnd nSteps
          (fun i ↦ (x i).vel a) (fun i ↦ (x i).pStart a) (fun i ↦ (x i).pEnd a) ∧
        (D.pipe a).HasDiscrThermalOn scheme D.fluid tEnd nSteps (mSteps a)
          (fun i ↦ (x i).vel a) (fun k i ↦ (x i).tempGrid a k) := by
  have hdt : 0 < timeStep tEnd nSteps := timeStep_pos htEnd hn
  rw [forall_Icc_one_iff]
  refine ⟨fun hc a ha ↦ ⟨isImplEulerMomentumOn_iff.mpr ⟨htEnd, hn, fun j hj ↦ ?_⟩, ?_⟩,
    fun hpipe j hj k ↦ ?_⟩
  · have h0 := hc j hj (.inl ⟨a, ha⟩)
    dsimp only [NetworkDesign.toDiscrHorizonNLP, Sum.elim_inl, Nat.add_sub_cancel] at h0
    exact isImplEulerMomentumStep_iff.mpr ⟨hdt, h0⟩
  · have hdx : 0 < spaceStep (D.pipe a).length (mSteps a) := (D.pipe a).spaceStep_pos (hm a ha)
    cases scheme with
    | implEuler =>
      rw [Pipe.hasDiscrThermalOn_implEuler_iff, isImplEulerThermalOn_iff]
      refine ⟨hm a ha, htEnd, hn, hm a ha, fun j hj k hk ↦ ?_⟩
      have h0 := hc j hj (.inr ⟨⟨a, ha⟩, ⟨k, hk⟩⟩)
      dsimp only [NetworkDesign.toDiscrHorizonNLP, Sum.elim_inr, thermalStepResidual,
        Nat.add_sub_cancel] at h0
      exact isImplEulerThermalStep_iff.mpr ⟨hdt, hdx, h0⟩
    | centralDiff =>
      rw [Pipe.hasDiscrThermalOn_centralDiff_iff, isCentralDiffThermalOn_iff]
      refine ⟨htEnd, hn, hm a ha, fun j hj k hk1 hk2 ↦ ?_, fun j hj ↦ ?_⟩
      · have hk' : k - 1 < mSteps a := by omega
        have hlt : k - 1 + 1 < mSteps a := by omega
        have h0 := hc j hj (.inr ⟨⟨a, ha⟩, ⟨k - 1, hk'⟩⟩)
        dsimp only [NetworkDesign.toDiscrHorizonNLP, Sum.elim_inr, thermalStepResidual] at h0
        simp only [hlt, ↓reduceIte, Nat.add_sub_cancel] at h0
        rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at h0
        exact isCentralDiffThermalInteriorStep_iff.mpr ⟨hdt, hdx, h0⟩
      · have hma := hm a ha; have hm' : mSteps a - 1 < mSteps a := by omega
        have hnlt : ¬ (mSteps a - 1 + 1 < mSteps a) := by omega
        have h0 := hc j hj (.inr ⟨⟨a, ha⟩, ⟨mSteps a - 1, hm'⟩⟩)
        dsimp only [NetworkDesign.toDiscrHorizonNLP, Sum.elim_inr, thermalStepResidual] at h0
        simp only [hnlt, ↓reduceIte, Nat.add_sub_cancel] at h0
        exact isCentralDiffThermalLastStep_iff.mpr ⟨hdt, hdx, h0⟩
  · rw [Nat.add_sub_cancel]
    rcases k with a | ⟨a, k⟩
    · exact (isImplEulerMomentumStep_iff.mp
        ((isImplEulerMomentumOn_iff.mp (hpipe a.1 a.2).1).2.2 j hj)).2
    · have hth := (hpipe a.1 a.2).2
      cases scheme with
      | implEuler =>
        exact (isImplEulerThermalStep_iff.mp ((isImplEulerThermalOn_iff.mp
          (Pipe.hasDiscrThermalOn_implEuler_iff.mp hth).2).2.2.2 j hj k.1 k.2)).2.2
      | centralDiff =>
        obtain ⟨_, _, _, hint, hlast⟩ :=
          isCentralDiffThermalOn_iff.mp (Pipe.hasDiscrThermalOn_centralDiff_iff.mp hth)
        dsimp only [NetworkDesign.toDiscrHorizonNLP, Sum.elim_inr, thermalStepResidual]
        split_ifs with hlt
        · have hs := hint j hj (k.1 + 1) (by omega) hlt
          rw [Nat.add_sub_cancel] at hs
          exact (isCentralDiffThermalInteriorStep_iff.mp hs).2.2
        · exact (isCentralDiffThermalLastStep_iff.mp (hlast j hj)).2.2

private lemma forall_coupIneq_nonneg_iff {D : NetworkDesign V} (scheme : ThermalScheme) {tEnd : ℝ}
    {nSteps : ℕ} (mSteps : (V × V) → ℕ) (powerDemand : (V × V) → ℕ → ℝ) (htEnd : 0 < tEnd)
    (hn : 0 < nSteps) {x : ℕ → DiscrSlice V} :
    (∀ i ∈ Finset.Icc 1 nSteps, ∀ k,
      0 ≤ (D.toDiscrHorizonNLP scheme tEnd nSteps mSteps powerDemand).coupIneq i
        (x i) (x (i - 1)) k) ↔
      HasDiscrDepotRampBounds tEnd nSteps D.xiP D.xiT (fun i ↦ (x i).pWaste)
        (fun i ↦ arcNodeVal (x i).tStart (x i).tEnd D.net.depotArc D.net.depotArc.2) := by
  have hdt : 0 < timeStep tEnd nSteps := timeStep_pos htEnd hn
  rw [forall_Icc_one_iff, hasDiscrDepotRampBounds_iff, hasDiscrRampBound_iff, hasDiscrRampBound_iff]
  refine ⟨fun hc ↦ ⟨⟨htEnd, hn, fun j hj ↦ ?_⟩, ⟨htEnd, hn, fun j hj ↦ ?_⟩⟩,
    fun ⟨⟨_, _, hpw⟩, ⟨_, _, htd⟩⟩ j hj k ↦ ?_⟩
  · have h0 := hc j hj 0; have h1 := hc j hj 1
    simp only [NetworkDesign.toDiscrHorizonNLP, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel] at h0 h1
    exact (div_le_iff₀ hdt).mpr (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  · have h2 := hc j hj 2; have h3 := hc j hj 3
    simp only [NetworkDesign.toDiscrHorizonNLP, Fin.isValue, Fin.val_two,
      show (3 : Fin 4).1 = 3 from rfl, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
      ↓reduceIte, Nat.add_sub_cancel] at h2 h3
    exact (div_le_iff₀ hdt).mpr (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  · have hpw_le := abs_sub_le_iff.mp ((div_le_iff₀ hdt).mp (hpw j hj))
    have htd_le := abs_sub_le_iff.mp ((div_le_iff₀ hdt).mp (htd j hj))
    fin_cases k <;> simp only [NetworkDesign.toDiscrHorizonNLP, Nat.one_ne_zero,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte,
      Nat.add_sub_cancel] <;> linarith [hpw_le.1, hpw_le.2, htd_le.1, htd_le.2]

/-- **Exact horizon-feasibility bridge**: when `0 < tEnd`, `0 < nSteps`, `1 ≤ mSteps a` on all pipe
arcs, and `x0` satisfies stage-0 feasibility, any slice sequence `x` with `x 0 = x0` satisfies
`HorizonNLP.IsHorizonFeasible x0 x` on `D.toDiscrHorizonNLP` if and only if its assembled
trajectory satisfies `D.IsDiscrNLPFeasible`. -/
theorem NetworkDesign.isHorizonFeasible_toDiscrHorizonNLP_iff (D : NetworkDesign V)
    (scheme : ThermalScheme) {tEnd : ℝ} {nSteps : ℕ} {mSteps : (V × V) → ℕ}
    (powerDemand : (V × V) → ℕ → ℝ) {x0 : DiscrSlice V} {x : ℕ → DiscrSlice V}
    (htEnd : 0 < tEnd) (hn : 0 < nSteps) (hm : ∀ a ∈ D.net.pipeArcs, 1 ≤ mSteps a)
    (hx0_stage :
      (∀ k, (D.toDiscrHorizonNLP scheme tEnd nSteps mSteps powerDemand).stageEq 0 x0 k = 0) ∧
      (∀ k, 0 ≤ (D.toDiscrHorizonNLP scheme tEnd nSteps mSteps powerDemand).stageIneq 0 x0 k))
    (hx0 : x 0 = x0) :
    (D.toDiscrHorizonNLP scheme tEnd nSteps mSteps powerDemand).IsHorizonFeasible x0 x ↔
      D.IsDiscrNLPFeasible scheme tEnd nSteps mSteps powerDemand
        (DiscrSlice.assembleTrajectory x) (fun a u i ↦ (x i).tempDiff a u) := by
  let P := D.toDiscrHorizonNLP scheme tEnd nSteps mSteps powerDemand
  have hStageAll : (∀ i ∈ Finset.Icc 1 nSteps, (∀ k, P.stageEq i (x i) k = 0) ∧
      (∀ k, 0 ≤ P.stageIneq i (x i) k)) ↔
      ∀ i ≤ nSteps, (∀ k, P.stageEq i (x i) k = 0) ∧ (∀ k, 0 ≤ P.stageIneq i (x i) k) := by
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ h i (Finset.mem_Icc.mp hi).2⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rwa [hx0]
    · exact h i (Finset.mem_Icc.mpr ⟨hpos, hi⟩)
  rw [HorizonNLP.isHorizonFeasible_iff, show P.nSteps = nSteps from rfl, D.isDiscrNLPFeasible_iff,
    D.hasDiscrPipeDynamics_iff]
  refine ⟨fun ⟨_, hsteps⟩ ↦ ?_, fun ⟨⟨_, _, hpipe⟩, halg, hramp⟩ ↦ ⟨hx0, fun i hi ↦ ?_⟩⟩
  · have hs := fun i hi ↦ HorizonNLP.isStepFeasible_iff.mp (hsteps i hi)
    have hCE := (forall_coupEq_zero_iff powerDemand htEnd hn hm).mp fun i hi k ↦ (hs i hi).1 k
    have hCI := (forall_coupIneq_nonneg_iff scheme mSteps powerDemand htEnd hn).mp
      fun i hi k ↦ (hs i hi).2.1 k
    have hSt := hStageAll.mp fun i hi ↦ ⟨(hs i hi).2.2.1, (hs i hi).2.2.2⟩
    exact ⟨⟨htEnd, hn, fun a ha ↦ ⟨(hCE a ha).1, (hCE a ha).2,
        fun i hi ↦ (stage_constraints_iff.mp (hSt i hi)).1 a ha⟩⟩,
      fun i hi ↦ (stage_constraints_iff.mp (hSt i hi)).2, hCI⟩
  · have hCE := (forall_coupEq_zero_iff powerDemand htEnd hn hm).mpr
      fun a ha ↦ ⟨(hpipe a ha).1, (hpipe a ha).2.1⟩
    have hCI := (forall_coupIneq_nonneg_iff scheme mSteps powerDemand htEnd hn).mpr hramp
    have hSt : (∀ k, P.stageEq i (x i) k = 0) ∧ (∀ k, 0 ≤ P.stageIneq i (x i) k) :=
      stage_constraints_iff.mpr
        ⟨fun a ha ↦ (hpipe a ha).2.2 i (Finset.mem_Icc.mp hi).2, halg i (Finset.mem_Icc.mp hi).2⟩
    exact HorizonNLP.isStepFeasible_iff.mpr ⟨hCE i hi, hCI i hi, hSt.1, hSt.2⟩

/-- **Global NLP feasibility of instantaneous control**: any `IsInstControlRun` on
`D.toDiscrHorizonNLP` starting from `S.toDiscrSlice D mSteps` yields an `IsDiscrNLPFeasible`
trajectory across the full horizon. -/
theorem NetworkDesign.isDiscrNLPFeasible_of_isInstControlRun (D : NetworkDesign V)
    (scheme : ThermalScheme) {tEnd : ℝ} {nSteps : ℕ} {mSteps : (V × V) → ℕ}
    {powerDemand : (V × V) → ℕ → ℝ} {S : StationarySnapshot V} {xHat : ℕ → DiscrSlice V}
    (htEnd : 0 < tEnd) (hn : 0 < nSteps) (hm : ∀ a ∈ D.net.pipeArcs, 1 ≤ mSteps a)
    (hS : D.IsStationaryFeasible (powerDemand · 0) S)
    (hRun : (D.toDiscrHorizonNLP scheme tEnd nSteps mSteps powerDemand).IsInstControlRun
      (S.toDiscrSlice D mSteps) xHat) :
    D.IsDiscrNLPFeasible scheme tEnd nSteps mSteps powerDemand
      (DiscrSlice.assembleTrajectory xHat) (fun a u i ↦ (xHat i).tempDiff a u) :=
  (D.isHorizonFeasible_toDiscrHorizonNLP_iff scheme powerDemand htEnd hn hm
    (S.stageFeasible_zero_toDiscrSlice D scheme tEnd nSteps hS hm)
    (HorizonNLP.isInstControlRun_iff.mp hRun).1).mp hRun.isHorizonFeasible

/-- Any zero-slack `IsPenalizedInstControlRun` on `D.toDiscrHorizonNLP` starting from
`S.toDiscrSlice D mSteps` yields a globally feasible `IsDiscrNLPFeasible` trajectory. -/
theorem NetworkDesign.isDiscrNLPFeasible_of_isPenalizedInstControlRun_zero (D : NetworkDesign V)
    (scheme : ThermalScheme) {tEnd : ℝ} {nSteps : ℕ} {mSteps : (V × V) → ℕ}
    {powerDemand : (V × V) → ℕ → ℝ} {S : StationarySnapshot V}
    {stepPenalty : ℕ → StepSlacks (DiscrCoupEqIdx D mSteps) (Fin 4)
      (DiscrStageEqIdx D) (DiscrStageIneqIdx D) → ℝ}
    {xHat : ℕ → DiscrSlice V}
    {sHat : ℕ → StepSlacks (DiscrCoupEqIdx D mSteps) (Fin 4)
      (DiscrStageEqIdx D) (DiscrStageIneqIdx D)}
    (htEnd : 0 < tEnd) (hn : 0 < nSteps) (hm : ∀ a ∈ D.net.pipeArcs, 1 ≤ mSteps a)
    (hS : D.IsStationaryFeasible (powerDemand · 0) S)
    (hRun : (D.toDiscrHorizonNLP scheme tEnd nSteps mSteps powerDemand).IsPenalizedInstControlRun
      stepPenalty (S.toDiscrSlice D mSteps) xHat sHat)
    (hs0 : ∀ i ∈ Finset.Icc 1 nSteps, sHat i = 0) :
    D.IsDiscrNLPFeasible scheme tEnd nSteps mSteps powerDemand
      (DiscrSlice.assembleTrajectory xHat) (fun a u i ↦ (xHat i).tempDiff a u) :=
  D.isDiscrNLPFeasible_of_isInstControlRun scheme htEnd hn hm hS (hRun.isInstControlRun_of_zero hs0)

/-! ### 6. Joint Non-Vacuity Witness on `simpleLoopNetwork` -/

/-- Joint multi-cell closed-loop non-vacuity witness on `simpleLoopNetwork` (`Fin 4`) for both
`ThermalScheme` choices with `nSteps = 2`, `mSteps = fun _ ↦ 2` (activating both the interior
central-difference stencil at $k = 1$ and the last-step closure at $k = 2$), `tEnd = 3600`,
`samplePipe`, and `standardWaterFluid`. -/
theorem exists_discr_feasible_simpleLoopNetwork (scheme : ThermalScheme) :
    ∃ (D : NetworkDesign (Fin 4)) (powerDemand : (Fin 4 × Fin 4) → ℕ → ℝ)
      (X : DiscrTrajectory (Fin 4)) (posFlow negFlow : (Fin 4 × Fin 4) → ℕ → ℝ)
      (tempDiff : (Fin 4 × Fin 4) → Fin 4 → ℕ → ℝ),
      D.net = simpleLoopNetwork ∧ D.fluid = standardWaterFluid ∧ D.pipe = (fun _ ↦ samplePipe) ∧
      D.IsDiscrRichmannFeasible scheme 3600 2 (fun _ ↦ 2) powerDemand X ∧
      D.IsDiscrMPCCFeasible scheme 3600 2 (fun _ ↦ 2) powerDemand X posFlow negFlow ∧
      D.IsDiscrNLPFeasible scheme 3600 2 (fun _ ↦ 2) powerDemand X tempDiff ∧
      (D.toDiscrHorizonNLP scheme 3600 2 (fun _ ↦ 2) powerDemand).IsHorizonFeasible
        (X.sliceAt tempDiff 0) (X.sliceAt tempDiff) ∧
      (∀ i ≤ 2, 0 < powerDemand (1, 3) i) ∧ (∀ i ≤ 2, ∀ a ∈ D.net.arcs, 0 < X.vel a i) ∧
      (∀ i ≤ 2, ∀ a ∈ D.net.pipeArcs, X.tEnd a i < X.tStart a i) ∧
      (∀ i ≤ 2, ∀ u ∈ D.net.nodes,
        0 < D.net.nodalInflow (X.vel · i) (D.massFlowAt (X.vel · i)) u) := by
  let P := samplePipe; let F := standardWaterFluid; let q0 : ℝ := massFlow P.diam F.density 1
  have hq0_pos : 0 < q0 := (massFlow_pos_iff P.diam_pos F.density_pos).mpr zero_lt_one
  let dp : ℝ := P.length * pipeFrictionTerm P.friction P.diam F.density 1
  have hdp_pos : 0 < dp := mul_pos P.length_pos
    (pipeFrictionTerm_pos samplePipe_friction_pos P.diam_pos F.density_pos zero_lt_one)
  have hdx_eq : spaceStep P.length 2 = 75 := by rw [spaceStep_def, samplePipe_length]; norm_num
  have hrate_eq : pipeThermalLossRate P F F.density = 1 / 418000 := by
    rw [pipeThermalLossRate_def, samplePipe_heatTransfer, standardWaterFluid_heatCapacity,
      standardWaterFluid_density, samplePipe_diam]; norm_num
  let c : ℝ := 1 / 75; let r : ℝ := 1 / 418000; let α : ℝ := c / (c + r)
  let β1 : ℝ := (c / 2) / (r + c * α / 2); let β2 : ℝ := α * β1
  let factor : ℕ → ℝ := match scheme with
    | .implEuler => fun k ↦ α ^ k
    | .centralDiff => fun k ↦ match k with | 0 => 1 | 1 => β1 | _ => β2
  have hf0 : factor 0 = 1 := by cases scheme <;> simp [factor]
  have hf2 : (99 : ℝ) / 100 ≤ factor 2 ∧ factor 2 < 1 := by
    cases scheme <;> simp only [factor, α, β1, β2, c, r] <;> constructor <;> norm_num
  let pipeProfile (tIn : ℝ) (k _ : ℕ) : ℝ := F.soilTemp + (tIn - F.soilTemp) * factor k
  have hdt_pos : 0 < timeStep 3600 2 := timeStep_pos (by norm_num) (by decide)
  have hdx_pos : 0 < spaceStep P.length 2 := P.spaceStep_pos (by decide : 1 ≤ 2)
  have hprof_th (tIn : ℝ) :
      P.HasDiscrThermalOn scheme F 3600 2 2 (fun _ ↦ 1) (pipeProfile tIn) := by
    cases scheme with
    | implEuler =>
      rw [Pipe.hasDiscrThermalOn_implEuler_iff, isImplEulerThermalOn_iff]
      refine ⟨by decide, by norm_num, by decide, by decide, fun _ _ k _ ↦
        isImplEulerThermalStep_iff.mpr ⟨hdt_pos, hdx_pos, ?_⟩⟩
      rw [hdx_eq, hrate_eq]; dsimp only [pipeProfile, factor, α, c, r]; ring
    | centralDiff =>
      rw [Pipe.hasDiscrThermalOn_centralDiff_iff, isCentralDiffThermalOn_iff]
      refine ⟨by norm_num, by decide, by decide, fun _ _ k hk1 hk2 ↦ ?_, fun _ _ ↦ ?_⟩
      · obtain rfl : k = 1 := by omega
        rw [isCentralDiffThermalInteriorStep_iff, hdx_eq, hrate_eq]
        refine ⟨hdt_pos, by rw [← hdx_eq]; exact hdx_pos, ?_⟩
        norm_num [pipeProfile, factor, β1, β2, α, c, r]; ring
      · rw [isCentralDiffThermalLastStep_iff, hdx_eq, hrate_eq]
        refine ⟨hdt_pos, by rw [← hdx_eq]; exact hdx_pos, ?_⟩
        norm_num [pipeProfile, factor, β1, β2, α, c, r]; ring
  let T1 : ℝ := pipeProfile 370 2 0; let T2 : ℝ := pipeProfile 330 2 0
  have hT1 : 350 ≤ T1 ∧ T1 < 370 := by
    dsimp only [T1, pipeProfile]; rw [standardWaterFluid_soilTemp]
    exact ⟨by nlinarith [hf2.1], by nlinarith [hf2.2]⟩
  have hT2 : 280 < T2 ∧ T2 < 330 := by
    dsimp only [T2, pipeProfile]; rw [standardWaterFluid_soilTemp]
    exact ⟨by nlinarith [hf2.1], by nlinarith [hf2.2]⟩
  let pNode : Fin 4 → ℝ := ![400000 + 3 * dp, 400000 + 2 * dp, 400000, 400000 + dp]
  let tNode : Fin 4 → ℝ := ![370, T1, T2, 330]
  let pw : ℝ := q0 * F.heatCapacity * (370 - T2); let pp : ℝ := (q0 / F.density) * (3 * dp)
  have hpw_pos : 0 < pw := mul_pos (mul_pos hq0_pos F.heatCapacity_pos) (by linarith [hT2.2])
  have hpp_pos : 0 < pp := mul_pos (div_pos hq0_pos F.density_pos) (by linarith)
  let D : NetworkDesign (Fin 4) :=
    { net := simpleLoopNetwork, fluid := F, pipe := fun _ ↦ P, diam := fun _ ↦ P.diam,
      diam_eq_pipe_diam := fun _ _ ↦ rfl, diam_pos := fun _ _ ↦ P.diam_pos, tBf := 330,
      tFfMin := fun _ ↦ 350, pStag := 400000, xiP := 1, xiT := 1, pLo := fun _ ↦ 300000,
      pHi := fun _ ↦ 400000 + 4 * dp, tLo := fun _ ↦ 280, tHi := fun _ ↦ 400, pWasteMax := pw + 1,
      pGasMax := 1, pPressMax := pp + 1, ωw := 1, ωg := 2, ωp := 3 }
  let X : DiscrTrajectory (Fin 4) :=
    { vel := fun _ _ ↦ 1, tempGrid := fun a ↦ if a.1 = 0 then pipeProfile 370 else pipeProfile 330,
      pNode := fun u _ ↦ pNode u, tNode := fun u _ ↦ tNode u, pStart := fun a _ ↦ pNode a.1,
      pEnd := fun a _ ↦ pNode a.2, tStart := fun a _ ↦ tNode a.1, tEnd := fun a _ ↦ tNode a.2,
      pWaste := fun _ ↦ pw, pGas := fun _ ↦ 0, pPress := fun _ ↦ pp }
  let pd : (Fin 4 × Fin 4) → ℕ → ℝ := fun _ _ ↦ q0 * F.heatCapacity * (T1 - 330)
  have hpd_pos : 0 < q0 * F.heatCapacity * (T1 - 330) :=
    mul_pos (mul_pos hq0_pos F.heatCapacity_pos) (by linarith [hT1.1])
  have hq_eq (a : Fin 4 × Fin 4) : D.massFlowAt (fun _ ↦ 1) a = q0 := by
    rw [D.massFlowAt_def, arcMassFlow_def]
  have hin_s (u : Fin 4) : simpleLoopNetwork.inEdges u = {(![2, 0, 3, 1] u, u)} := by
    ext ⟨i, j⟩; simp only [Network.mem_inEdges_iff, simpleLoopNetwork_arcs, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]; fin_cases u <;> fin_cases i <;> fin_cases j <;> decide
  have hout_s (u : Fin 4) : simpleLoopNetwork.outEdges u = {(u, ![1, 3, 0, 2] u)} := by
    ext ⟨i, j⟩; simp only [Network.mem_outEdges_iff, simpleLoopNetwork_arcs, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]; fin_cases u <;> fin_cases i <;> fin_cases j <;> decide
  have hinf_eq (u : Fin 4) : simpleLoopNetwork.inflowArcs (fun _ ↦ 1) u =
      simpleLoopNetwork.inEdges u := by
    ext a; simp only [Network.mem_inflowArcs_iff]
    exact ⟨fun h ↦ h.elim And.left (fun ⟨_, hle⟩ ↦ by linarith), fun ha ↦ .inl ⟨ha, zero_le_one⟩⟩
  have houtf_eq (u : Fin 4) : simpleLoopNetwork.outflowArcs (fun _ ↦ 1) u =
      simpleLoopNetwork.outEdges u := by
    ext a; simp only [Network.mem_outflowArcs_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hlt⟩ ↦ by linarith) And.left, fun ha ↦ .inr ⟨ha, zero_lt_one⟩⟩
  have hmom (pS pE : ℝ) (hp : pE = pS - dp) :
      IsImplEulerMomentumOn P F P.friction 3600 2 (fun _ ↦ 1) (fun _ ↦ pS) (fun _ ↦ pE) := by
    rw [isImplEulerMomentumOn_const_iff P F P.friction (by norm_num : (0 : ℝ) < 3600)
        (by decide : 0 < 2) 1 pS pE,
      isStationaryMomentum_iff_pEnd_eq, samplePipe_slope, hp]
    dsimp only [dp]; ring
  have hpipe : D.HasDiscrPipeDynamics scheme 3600 2 (fun _ ↦ 2) X := by
    rw [D.hasDiscrPipeDynamics_iff]; refine ⟨by norm_num, by decide, fun a ha ↦ ?_⟩
    rcases (by simpa only [D, simpleLoopNetwork_pipeArcs, Finset.mem_insert,
        Finset.mem_singleton] using ha : a = (0, 1) ∨ a = (3, 2)) with rfl | rfl
    · exact ⟨hmom _ _ (by change 400000 + 2 * dp = 400000 + 3 * dp - dp; ring),
        by simpa only [D, X, ↓reduceIte] using hprof_th 370,
        fun _ _ ↦ ⟨by change 370 = F.soilTemp + (370 - F.soilTemp) * factor 0; rw [hf0]; ring, rfl⟩⟩
    · exact ⟨hmom _ _ (by change 400000 = 400000 + dp - dp; ring),
        by simpa only [D, X, Fin.reduceEq, ↓reduceIte] using hprof_th 330,
        fun _ _ ↦ ⟨by change 330 = F.soilTemp + (330 - F.soilTemp) * factor 0; rw [hf0]; ring, rfl⟩⟩
  have hinst : D.IsInstantFeasible (pd · 0) (fun _ ↦ 1) (fun a ↦ pNode a.1) (fun a ↦ pNode a.2)
      (fun a ↦ tNode a.1) (fun a ↦ tNode a.2) pNode tNode pw 0 pp := by
    refine D.isInstantFeasible_iff.mpr ⟨Network.isMassBalanced_iff.mpr fun u _ ↦ by
        rw [Network.isMassBalancedAt_iff, hin_s u, hout_s u, Finset.sum_singleton,
          Finset.sum_singleton, hq_eq, hq_eq],
      (D.net.hasPressureContinuity_iff_forall_arcs _ _ _).mpr fun _ _ ↦ ⟨rfl, rfl⟩,
      Network.hasTemperatureMixing_iff.mpr fun u _ ↦ ?_,
      (D.net.hasConsumers_iff_endpoints _ _ _ _ _ _ _ _ _ _).mpr fun a ha ↦ ?_,
      (D.net.hasDepotAlg_iff_endpoints _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ?_,
      Network.hasBoundsAt_iff.mpr ⟨fun u _ ↦ ?_,
        ⟨hpw_pos.le, by linarith⟩, ⟨le_rfl, zero_le_one⟩, ⟨hpp_pos.le, by linarith⟩⟩⟩
    · rw [Network.hasTemperatureMixingAt_iff, Network.nodalInflow_def]
      change 0 < (∑ a ∈ simpleLoopNetwork.inflowArcs (fun _ ↦ 1) u,
            |D.massFlowAt (fun _ ↦ 1) a|) ∧
          tNode u = (∑ a ∈ simpleLoopNetwork.inflowArcs (fun _ ↦ 1) u,
            |D.massFlowAt (fun _ ↦ 1) a| * arcNodeVal (fun b ↦ tNode b.1) (fun b ↦ tNode b.2) a u) /
          (∑ a ∈ simpleLoopNetwork.inflowArcs (fun _ ↦ 1) u, |D.massFlowAt (fun _ ↦ 1) a|) ∧
        ∀ a ∈ simpleLoopNetwork.outflowArcs (fun _ ↦ 1) u,
          tNode u = arcNodeVal (fun b ↦ tNode b.1) (fun b ↦ tNode b.2) a u
      rw [hinf_eq u, houtf_eq u, hin_s u, hout_s u, Finset.sum_singleton, Finset.sum_singleton,
        hq_eq, abs_of_pos hq0_pos, simpleLoopNetwork.arcNodeVal_of_mem_inEdges _ _
          (by rw [hin_s u]; exact Finset.mem_singleton_self _), mul_div_cancel_left₀ _ hq0_pos.ne']
      refine ⟨hq0_pos, rfl, fun a ha ↦ ?_⟩
      have hm : a ∈ simpleLoopNetwork.outEdges u := by rwa [hout_s u]
      rw [Finset.mem_singleton] at ha; subst ha
      rw [simpleLoopNetwork.arcNodeVal_of_mem_outEdges _ _ hm]
    · obtain rfl : a = (1, 3) := by
        simpa only [D, simpleLoopNetwork_consumerArcs, Finset.mem_singleton] using ha
      exact ⟨zero_le_one, by rw [hq_eq]; simp [D, pd, tNode], rfl, hT1.1,
        by change 400000 + dp ≤ 400000 + 2 * dp; linarith⟩
    · refine ⟨F.density_pos, zero_le_one, by simp [D, pNode], ?_, ?_⟩
      · rw [hq_eq]; dsimp only [D, pp, pNode]; simp
      · rw [hq_eq]; dsimp only [D, pw, tNode]; simp
    · rcases u with ⟨_ | _ | _ | _, hu⟩
      · exact ⟨⟨by change 300000 ≤ 400000 + 3 * dp; linarith,
          by change 400000 + 3 * dp ≤ 400000 + 4 * dp; linarith⟩, by norm_num [D, tNode]⟩
      · exact ⟨⟨by change 300000 ≤ 400000 + 2 * dp; linarith,
          by change 400000 + 2 * dp ≤ 400000 + 4 * dp; linarith⟩,
          ⟨by change (280 : ℝ) ≤ T1; linarith [hT1.1], by change T1 ≤ 400; linarith [hT1.2]⟩⟩
      · exact ⟨⟨by norm_num [D, pNode], by change 400000 ≤ 400000 + 4 * dp; linarith⟩,
          ⟨by change (280 : ℝ) ≤ T2; linarith [hT2.1], by change T2 ≤ 400; linarith [hT2.2]⟩⟩
      · obtain rfl : ‹_› = 0 := by omega
        exact ⟨⟨by change 300000 ≤ 400000 + dp; linarith,
          by change 400000 + dp ≤ 400000 + 4 * dp; linarith⟩,
          ⟨by change (280 : ℝ) ≤ 330; norm_num, by change (330 : ℝ) ≤ 400; norm_num⟩⟩
  have hRich : D.IsDiscrRichmannFeasible scheme 3600 2 (fun _ ↦ 2) pd X :=
    D.isDiscrRichmannFeasible_iff.mpr ⟨hpipe, fun _ _ ↦ hinst, hasDiscrDepotRampBounds_iff.mpr
      ⟨hasDiscrRampBound_const (by norm_num : (0 : ℝ) < 3600) (by decide : 0 < 2) zero_le_one pw,
        hasDiscrRampBound_const (by norm_num : (0 : ℝ) < 3600) (by decide : 0 < 2) zero_le_one
          (arcNodeVal (fun a ↦ tNode a.1) (fun a ↦ tNode a.2) D.net.depotArc D.net.depotArc.2)⟩⟩
  have hNLP := hRich.isDiscrNLPFeasible_abs
  let td (a : Fin 4 × Fin 4) (u : Fin 4) (i : ℕ) :=
    |arcNodeVal (X.tStart · i) (X.tEnd · i) a u - X.tNode u i|
  obtain ⟨hNLP_pipe, hNLP_alg, _⟩ := D.isDiscrNLPFeasible_iff.mp hNLP
  have hx0 :
      (∀ k, (D.toDiscrHorizonNLP scheme 3600 2 (fun _ ↦ 2) pd).stageEq 0 (X.sliceAt td 0) k = 0) ∧
      (∀ k, 0 ≤ (D.toDiscrHorizonNLP scheme 3600 2 (fun _ ↦ 2) pd).stageIneq 0
        (X.sliceAt td 0) k) :=
    stage_constraints_iff.mpr
      ⟨fun a ha ↦ ((D.hasDiscrPipeDynamics_iff.mp hNLP_pipe).2.2 a ha).2.2 0 (by decide),
        hNLP_alg 0 (by decide)⟩
  have hHor := (D.isHorizonFeasible_toDiscrHorizonNLP_iff scheme pd (by norm_num) (by decide)
    (fun _ _ ↦ by decide) hx0 rfl).mpr hNLP
  refine ⟨D, pd, X, _, _, td, rfl, rfl, rfl, hRich,
    hRich.isDiscrMPCCFeasible_posMassFlow_negMassFlow, hNLP, hHor,
    fun _ _ ↦ hpd_pos, fun _ _ _ _ ↦ zero_lt_one, fun _ _ a ha ↦ ?_, fun _ _ u _ ↦ ?_⟩
  · rcases (by simpa only [D, simpleLoopNetwork_pipeArcs, Finset.mem_insert,
        Finset.mem_singleton] using ha : a = (0, 1) ∨ a = (3, 2)) with rfl | rfl
    · exact hT1.2
    · exact hT2.2
  · change 0 < simpleLoopNetwork.nodalInflow (fun _ ↦ 1) (D.massFlowAt (fun _ ↦ 1)) u
    rw [Network.nodalInflow_def, hinf_eq u, hin_s u, Finset.sum_singleton, hq_eq,
      abs_of_pos hq0_pos]
    exact hq0_pos

end Papers.arxiv_1910_06453

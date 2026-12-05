module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Paturet, Uros Markovic, Stefanos
   Delikaraoglou, Evangelos Vrettos, Petros Aristidou, Gabriela Hug, "Stochastic Unit Commitment
   in Low-Inertia Grids", arXiv:1904.03030 (v1), https://arxiv.org/abs/1904.03030. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.StochasticProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MinUpDown
public import Papers.arxiv_1904_03030.Uncertainty

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frequency-Constrained Two-Stage Stochastic Unit Commitment

Formalization under standard Lean axioms of the frequency-constrained two-stage stochastic unit
commitment (UC) formulation for low-inertia power grids, connecting the network-constrained
day-ahead and real-time dispatch schedule to the aggregate frequency-dynamics parameters and linear
RoCoF, nadir, and quasi-steady-state frequency limits:

1. **Grid parameters, decision schedules, and fiber helpers**: bus fiber sets `convUnitsAtBus`
   and `windUnitsAtBus`, outgoing transmission neighbors `outNeighbors`, one-period lookback
   `prevPeriod`, parameter bundle `StochUCParams`, and decision-variable schedule `StochUCSchedule`.
2. **Two-stage stochastic objective**: day-ahead start-up, shut-down, and fuel cost `dayAheadCost`,
   scenario-period reserve and load-shedding recourse cost `scenarioPeriodRecourseCost`, total
   expected cost `ucExpectedCost`, and exact bridge `ucExpectedCost_eq_twoStageObjective` to
   `Optimization.twoStageObjective`.
3. **Complete UC and frequency constraints**: day-ahead DC power balance and line limits, both
   interval-quantified and single-endpoint minimum online/offline duration constraints, binary
   start-up/shut-down transitions, real-time nodal balancing, capacity/reserve/ramping/flow/spill/
   shedding bounds, aggregate frequency-response parameter definitions, linear RoCoF, nadir-bound,
   and quasi-steady-state constraints, variable-domain validity, and composite feasibility
   predicates.
4. **Structural and analytical theorems**: feasible-set hierarchy, exact equivalence of endpoint and
   interval minimum-up/down formulations when `dur ≤ 2`, bridge to
   `UnitCommitment.IsMinUpWindow` / `UnitCommitment.IsMinDownWindow`, canonical minimal-transition
   schedule `tightTransitionSchedule` preserving feasibility and reducing expected cost, derived
   real-time nodal power balance and global generation-demand conservation on symmetric grids,
   DC voltage-angle shift invariance, outaged-unit zero-injection property, and strict inequality
   `fSys < rSys` whenever at least one unit with `hpFraction < 1` is online and available.

## Main declarations

- **Helpers & structures**: `convUnitsAtBus`, `windUnitsAtBus`, `outNeighbors`, `prevPeriod`,
  `StochUCParams`, `StochUCSchedule`, `totalSysCap`, `minDurEndpoint`, `tightTransitionSchedule`.
- **Objective**: `dayAheadCost`, `scenarioPeriodRecourseCost`, `ucExpectedCost`,
  `ucExpectedCost_eq_twoStageObjective`.
- **Constraint predicates**: `IsDayAheadPowerBalanced`, `IsDayAheadFlowBounded`,
  `IsEndpointMinOnline`, `IsEndpointMinOffline`, `IsMinOnlineTime`, `IsMinOfflineTime`,
  `IsStartUpShutDownValid`, `IsRealTimeBalanced`, `IsDispatchReserveBounded`, `IsRampBounded`,
  `IsRealTimeFlowBounded`, `IsSpillShedBounded`, `IsFreqParamDefined`, `IsLinearFreqConstrained`,
  `IsVarDomainValid`, `IsBaseUCFeasible`, `IsStochUCFeasible`, `IsEndpointBaseUCFeasible`,
  `IsEndpointStochUCFeasible`, `IsSymmetricGrid`.
- **Analytical theorems**: `IsStochUCFeasible.isBaseUCFeasible`,
  `IsStochUCFeasible.isEndpointStochUCFeasible`,
  `isEndpointMinOnline_iff_isMinOnlineTime_of_le_two`,
  `isEndpointMinOffline_iff_isMinOfflineTime_of_le_two`,
  `isMinUpWindow_startUpVec_of_isMinOnlineTime`,
  `isMinDownWindow_shutDownVec_of_isMinOfflineTime`,
  `isStochUCFeasible_tightTransitionSchedule`, `ucExpectedCost_tightTransitionSchedule_le`,
  `realTime_nodal_power_balance`, `sum_dayAhead_gen_eq_sum_demand`,
  `sum_realTime_gen_eq_sum_netDemand`, `angleShiftSchedule`, `ucExpectedCost_angleShiftSchedule`,
  `isStochUCFeasible_angleShiftSchedule`, `exists_nonneg_deltaDA_shift`,
  `outaged_unit_zero_reserves_and_kGain`, `fSys_lt_rSys_of_online`.

## Source correspondence

Corresponds to `arXiv:1904.03030v1` (`main00.tex`):
- Nomenclature (`\label{sec:StochUC}` setup): sets/indices (`\mathcal{N}, \mathcal{I}, \mathcal{J},
  \mathcal{L}, \mathcal{E}, \mathcal{I}_n, \mathcal{J}_n`), parameters, and decision variables
  `\Phi`.
- Section V: two-stage objective `\label{eq:UC_obj}`, day-ahead balance
  and flows `\label{eq:pow_bal_da}`–`\label{eq:flowlim_da}`, minimum online/offline times
  `\label{eq:min_on}`–`\label{eq:min_off}`, transitions `\label{eq:startup}`–`\label{eq:shutdown}`,
  real-time balance `\label{eq:pow_bal_rt}`, capacity, ramping, reserves, real-time flows, wind
  spillage, and load shedding `\label{eq:pmax}`–`\label{eq:Lshed}`, frequency parameters and linear
  frequency limits `\label{eq:iner_K}`–`\label{eq:qss_cstr}`, and variable domain declarations
  `\label{eq:vardef}`.

## Formalization Notes

* In `\label{eq:min_on}` and `\label{eq:min_off}`, writing `u_{it} - u_{i(t-1)} \le u_{i\tau_i^1}`
  and `u_{i(t-1)} - u_{it} \le 1 - u_{i\tau_i^0}` solely at the upper endpoint
  `\tau_i^1 = \min\{t + T_i^1 - 1, T\}` (respectively `\tau_i^0 = \min\{t + T_i^0 - 1, T\}`) only
  constrains status at the final period of the window when `T_i^{1/0} \ge 3`, leaving interior
  periods unconstrained; `IsMinOnlineTime` and `IsMinOfflineTime` quantify over every `τ` in
  `[t, t + T_i^{1/0})`, while `IsEndpointMinOnline` and `IsEndpointMinOffline` record the literal
  endpoint constraints and are proved equivalent to the interval versions for `T_i^{1/0} \le 2`.
* In `\label{eq:flowlim_rt}` and `\label{eq:spill}`, `\Lambda` is a typographical variant of the
  line set `\mathcal{L}`, the time index `t` on real-time angle `\tilde{\delta}_{n\xi t}` omits
  the scenario index `\xi`, and the upper bound on wind spillage writes `w_{j\xi t}` instead of
  the wind power realization `W^*_{j\xi t}` described in the accompanying prose;
  `IsRealTimeFlowBounded` and `IsSpillShedBounded` use `P.lines`, `S.deltaRT n ξ t`, and
  `P.windRealization j ξ t` respectively.
-/

@[expose] public section

namespace Papers.arxiv_1904_03030

/-! ### 1. Network Helpers, Parameters, and Decision Schedule Structures -/

section HelpersAndStructures

/-- Subset of conventional generators `i : I` located at bus `n : N`. -/
noncomputable def convUnitsAtBus {I N : Type*} [Fintype I] (genBus : I → N) (n : N) :
    Finset I := by
  classical exact Finset.univ.filter (fun i ↦ genBus i = n)

/-- Subset of converter-based wind generation units `j : J` located at bus `n : N`. -/
noncomputable def windUnitsAtBus {J N : Type*} [Fintype J] (windBus : J → N) (n : N) :
    Finset J := by
  classical exact Finset.univ.filter (fun j ↦ windBus j = n)

/-- Subset of buses `m : N` connected from bus `n : N` by a directed line `(n, m) ∈ lines`. -/
noncomputable def outNeighbors {N : Type*} [Fintype N] (lines : Finset (N × N)) (n : N) :
    Finset N := by
  classical exact Finset.univ.filter (fun m ↦ (n, m) ∈ lines)

@[simp, grind =] lemma mem_convUnitsAtBus {I N : Type*} [Fintype I] {genBus : I → N}
    {n : N} {i : I} : i ∈ convUnitsAtBus genBus n ↔ genBus i = n := by
  classical simp [convUnitsAtBus]

@[simp, grind =] lemma mem_windUnitsAtBus {J N : Type*} [Fintype J] {windBus : J → N}
    {n : N} {j : J} : j ∈ windUnitsAtBus windBus n ↔ windBus j = n := by
  classical simp [windUnitsAtBus]

@[simp, grind =] lemma mem_outNeighbors {N : Type*} [Fintype N] {lines : Finset (N × N)}
    {n m : N} : m ∈ outNeighbors lines n ↔ (n, m) ∈ lines := by
  classical simp [outNeighbors]

/-- One-period lookback along a finite-horizon trajectory `x : Fin T → α`, returning `init` at
period `0` and `x (t - 1)` when `0 < t.val`. -/
def prevPeriod {T : ℕ} {α : Type*} (init : α) (x : Fin T → α) (t : Fin T) : α :=
  if h : 0 < t.val then x ⟨t.val - 1, by omega⟩ else init

lemma prevPeriod_def {T : ℕ} {α : Type*} (init : α) (x : Fin T → α) (t : Fin T) :
    prevPeriod init x t = if h : 0 < t.val then x ⟨t.val - 1, by omega⟩ else init := rfl

@[simp, grind =] lemma prevPeriod_zero {T : ℕ} {α : Type*} (init : α) (x : Fin T → α)
    (h : 0 < T) : prevPeriod init x ⟨0, h⟩ = init := by
  simp [prevPeriod]

@[simp, grind =] lemma prevPeriod_succ {T : ℕ} {α : Type*} (init : α) (x : Fin T → α)
    {k : ℕ} (hk : k + 1 < T) :
    prevPeriod init x ⟨k + 1, hk⟩ = x ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp [prevPeriod]

/-- Input parameters of the frequency-constrained two-stage stochastic unit commitment problem
over bus set `N`, conventional unit set `I`, wind unit set `J`, scenario set `Ξ`, and discrete
scheduling horizon `Fin T`. -/
@[ext] structure StochUCParams (N I J Ξ : Type*) (T : ℕ) where
  /-- Set of directed transmission lines `(n, m)`. -/
  lines : Finset (N × N)
  /-- Bus assignment of each conventional generator. -/
  genBus : I → N
  /-- Bus assignment of each wind generation unit. -/
  windBus : J → N
  /-- Line susceptance `B_{nm}` on pair `(n, m)`. -/
  susceptance : N → N → ℝ
  /-- Transmission thermal capacity `\overline{f}_{nm}` on pair `(n, m)`. -/
  lineCap : N → N → ℝ
  /-- Scenario occurrence weight `\pi_\xi`. -/
  prob : Ξ → ℝ
  /-- Nodal electricity demand `D_{nt}`. -/
  demand : N → Fin T → ℝ
  /-- Realized wind power `W^*_{j\xi t}` of unit `j` in scenario `\xi` at period `t`. -/
  windRealization : J → Ξ → Fin T → ℝ
  /-- Availability indicator `\alpha_{i\xi t}` of conventional unit `i` in scenario `\xi` at
  period `t`. -/
  avail : I → Ξ → Fin T → ℝ
  /-- Active power outage magnitude `\Delta P_{\xi t}` in scenario `\xi` at period `t`. -/
  outageLoss : Ξ → Fin T → ℝ
  /-- Start-up cost `C^{\mathrm{SU}}_i` of conventional unit `i`. -/
  costStartUp : I → ℝ
  /-- Shut-down cost `C^{\mathrm{SD}}_i` of conventional unit `i`. -/
  costShutDown : I → ℝ
  /-- Day-ahead linear fuel cost `C_i` of conventional unit `i`. -/
  costDA : I → ℝ
  /-- Upward reserve deployment price `C^+_i` of conventional unit `i`. -/
  costResUp : I → ℝ
  /-- Downward reserve deployment price `C^-_i` of conventional unit `i`. -/
  costResDn : I → ℝ
  /-- Value of lost load `C^{\mathrm{sh}}`. -/
  voll : ℝ
  /-- Minimum active power limit `\underline{P_i}` of conventional unit `i`. -/
  pMin : I → ℝ
  /-- Maximum active power limit `\overline{P_i}` of conventional unit `i`. -/
  pMax : I → ℝ
  /-- Maximum upward reserve capacity `R^+_i` of conventional unit `i`. -/
  resUpCap : I → ℝ
  /-- Maximum downward reserve capacity `R^-_i` of conventional unit `i`. -/
  resDnCap : I → ℝ
  /-- Ramp-up limit `R^{\mathrm{U}}_i` of conventional unit `i`. -/
  rampUp : I → ℝ
  /-- Ramp-down limit `R^{\mathrm{D}}_i` of conventional unit `i`. -/
  rampDn : I → ℝ
  /-- Minimum online duration `T^1_i` of conventional unit `i`. -/
  minUpDur : I → ℕ
  /-- Minimum offline duration `T^0_i` of conventional unit `i`. -/
  minDownDur : I → ℕ
  /-- Initial pre-horizon commitment status `u_{i,-1}`. -/
  uInit : I → ℝ
  /-- Initial pre-horizon active power output `p_{i,-1}`. -/
  pInit : I → ℝ
  /-- Initial pre-horizon upward reserve deployment `r^+_{i\xi,-1}`. -/
  rUpInit : I → Ξ → ℝ
  /-- Initial pre-horizon downward reserve deployment `r^-_{i\xi,-1}`. -/
  rDnInit : I → Ξ → ℝ
  /-- Rated capacity `P_i` of conventional unit `i`. -/
  unitCap : I → ℝ
  /-- Mechanical power gain factor `K_i` of conventional unit `i`. -/
  gainFactor : I → ℝ
  /-- High-pressure turbine power fraction `F_i` of conventional unit `i`. -/
  hpFraction : I → ℝ
  /-- Governor droop constant `R_i` of conventional unit `i`. -/
  droopConst : I → ℝ
  /-- Normalized inertia constant `H_{g,i}` of conventional unit `i`. -/
  inertiaConst : I → ℝ
  /-- Total capacity `W_v` of VSM grid-forming converter units. -/
  vsmCap : ℝ
  /-- Total capacity `W_d` of droop-controlled converter units. -/
  droopConvCap : ℝ
  /-- Aggregate virtual inertia `M_v` of VSM converter units. -/
  vsmInertia : ℝ
  /-- System frequency-dependent load/converter damping `D`. -/
  sysDamping : ℝ
  /-- Nominal grid base frequency `f_b`. -/
  baseFreq : ℝ
  /-- Maximum permissible RoCoF magnitude `\dot{f}_{\mathrm{lim}}`. -/
  rocofLim : ℝ
  /-- Maximum permissible quasi-steady-state frequency deviation `\Delta f_{\mathrm{ss,lim}}`. -/
  qssLim : ℝ
  /-- Extracted nadir bound `F^{\mathrm{lim}}_{\xi t}` on aggregate turbine-fraction gain. -/
  fLim : Ξ → Fin T → ℝ
  /-- Extracted nadir bound `R^{\mathrm{lim}}_{\xi t}` on aggregate governor droop gain. -/
  rLim : Ξ → Fin T → ℝ
  /-- Extracted nadir bound `M^{\mathrm{lim}}_{\xi t}` on total system inertia. -/
  mLim : Ξ → Fin T → ℝ

/-- Decision-variable schedule `\Phi` for the two-stage stochastic unit commitment problem. -/
@[ext] structure StochUCSchedule (N I J Ξ : Type*) (T : ℕ) where
  /-- Day-ahead active power dispatch `p_{it}` of conventional unit `i` at period `t`. -/
  p : I → Fin T → ℝ
  /-- Binary commitment status `u_{it}` of conventional unit `i` at period `t`. -/
  u : I → Fin T → ℝ
  /-- Binary start-up indicator `y_{it}` of conventional unit `i` at period `t`. -/
  y : I → Fin T → ℝ
  /-- Binary shut-down indicator `z_{it}` of conventional unit `i` at period `t`. -/
  z : I → Fin T → ℝ
  /-- Day-ahead active power dispatch `w_{jt}` of wind unit `j` at period `t`. -/
  w : J → Fin T → ℝ
  /-- Day-ahead DC voltage angle `\hat{\delta}_{nt}` at bus `n` and period `t`. -/
  deltaDA : N → Fin T → ℝ
  /-- Real-time DC voltage angle `\tilde{\delta}_{n\xi t}` at bus `n`, `\xi`, period `t`. -/
  deltaRT : N → Ξ → Fin T → ℝ
  /-- Real-time upward reserve deployment `r^+_{i\xi t}`. -/
  rUp : I → Ξ → Fin T → ℝ
  /-- Real-time downward reserve deployment `r^-_{i\xi t}`. -/
  rDn : I → Ξ → Fin T → ℝ
  /-- Real-time wind power spillage `w^{\mathrm{spill}}_{j\xi t}`. -/
  wSpill : J → Ξ → Fin T → ℝ
  /-- Real-time involuntary load shedding `l^{\mathrm{shed}}_{n\xi t}`. -/
  lShed : N → Ξ → Fin T → ℝ
  /-- Capacity-scaled gain factor `k_{i\xi t}` of conventional unit `i`. -/
  kGain : I → Ξ → Fin T → ℝ
  /-- Aggregate system high-pressure turbine power fraction gain `F_{\xi t}`. -/
  fSys : Ξ → Fin T → ℝ
  /-- Aggregate system governor droop gain `R_{\xi t}`. -/
  rSys : Ξ → Fin T → ℝ
  /-- Total synchronous system inertia `M_{\xi t}`. -/
  mSys : Ξ → Fin T → ℝ

end HelpersAndStructures

/-! ### 2. Two-Stage Stochastic Objective and `StochasticProgramming` Bridge -/

section Objective

variable {N I J Ξ : Type*} {T : ℕ}

/-- First-stage day-ahead start-up, shut-down, and fuel cost for schedule `S`. -/
def dayAheadCost [Fintype I] (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) : ℝ :=
  ∑ t : Fin T, ∑ i : I,
    (P.costStartUp i * S.y i t + P.costShutDown i * S.z i t + P.costDA i * S.p i t)

lemma dayAheadCost_def [Fintype I] (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) :
    dayAheadCost P S = ∑ t : Fin T, ∑ i : I,
      (P.costStartUp i * S.y i t + P.costShutDown i * S.z i t + P.costDA i * S.p i t) := rfl

/-- Second-stage recourse balancing cost in scenario `ξ` and period `t`, combining upward/downward
reserve deployment costs with involuntary load shedding at `voll`. -/
def scenarioPeriodRecourseCost [Fintype N] [Fintype I] (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) (ξ : Ξ) (t : Fin T) : ℝ :=
  (∑ i : I, (P.costResUp i * S.rUp i ξ t - P.costResDn i * S.rDn i ξ t)) +
    ∑ n : N, P.voll * S.lShed n ξ t

lemma scenarioPeriodRecourseCost_def [Fintype N] [Fintype I] (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) (ξ : Ξ) (t : Fin T) :
    scenarioPeriodRecourseCost P S ξ t =
      (∑ i : I, (P.costResUp i * S.rUp i ξ t - P.costResDn i * S.rDn i ξ t)) +
        ∑ n : N, P.voll * S.lShed n ξ t := rfl

/-- Total expected system cost combining day-ahead commitment and dispatch cost with
scenario-weighted expected real-time recourse balancing cost. -/
def ucExpectedCost [Fintype N] [Fintype I] [Fintype Ξ] (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) : ℝ :=
  dayAheadCost P S + ∑ t : Fin T, ∑ ξ : Ξ, P.prob ξ * scenarioPeriodRecourseCost P S ξ t

lemma ucExpectedCost_def [Fintype N] [Fintype I] [Fintype Ξ] (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) :
    ucExpectedCost P S =
      dayAheadCost P S + ∑ t : Fin T, ∑ ξ : Ξ, P.prob ξ * scenarioPeriodRecourseCost P S ξ t :=
  rfl

/-- Exact bridge equating the stochastic unit commitment expected cost `ucExpectedCost` with
`Optimization.twoStageObjective` over scenario weights `P.prob`, deterministic first-stage cost
`dayAheadCost P`, and horizon-summed scenario recourse cost. -/
theorem ucExpectedCost_eq_twoStageObjective [Fintype N] [Fintype I] [Fintype Ξ]
    (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    ucExpectedCost P S =
      Optimization.twoStageObjective (dayAheadCost P) P.prob
        (fun ξ S' ↦ ∑ t : Fin T, scenarioPeriodRecourseCost P S' ξ t) S := by
  rw [ucExpectedCost_def, Optimization.twoStageObjective_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [Finset.mul_sum]

end Objective

open PaperLib

/-! ### 3. Day-Ahead, Minimum-Up/Down, Real-Time, Frequency, and Domain Constraints -/

section Constraints

variable {N I J Ξ : Type*} {T : ℕ}

/-- Day-ahead DC nodal power balance at every bus `n` and period `t`. -/
def IsDayAheadPowerBalanced [Fintype N] [Fintype I] [Fintype J]
    (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) : Prop :=
  ∀ (n : N) (t : Fin T),
    (∑ i ∈ convUnitsAtBus P.genBus n, S.p i t) +
      (∑ j ∈ windUnitsAtBus P.windBus n, S.w j t) - P.demand n t -
      (∑ m ∈ outNeighbors P.lines n, P.susceptance n m * (S.deltaDA n t - S.deltaDA m t)) = 0

lemma isDayAheadPowerBalanced_def [Fintype N] [Fintype I] [Fintype J]
    (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    IsDayAheadPowerBalanced P S =
      (∀ (n : N) (t : Fin T),
        (∑ i ∈ convUnitsAtBus P.genBus n, S.p i t) +
          (∑ j ∈ windUnitsAtBus P.windBus n, S.w j t) - P.demand n t -
          (∑ m ∈ outNeighbors P.lines n,
            P.susceptance n m * (S.deltaDA n t - S.deltaDA m t)) = 0) := rfl

@[simp, grind =] lemma isDayAheadPowerBalanced_iff [Fintype N] [Fintype I] [Fintype J]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T} :
    IsDayAheadPowerBalanced P S ↔
      ∀ (n : N) (t : Fin T),
        (∑ i ∈ convUnitsAtBus P.genBus n, S.p i t) +
          (∑ j ∈ windUnitsAtBus P.windBus n, S.w j t) - P.demand n t -
          (∑ m ∈ outNeighbors P.lines n,
            P.susceptance n m * (S.deltaDA n t - S.deltaDA m t)) = 0 := Iff.rfl

/-- Day-ahead DC transmission flow limits along every line `e ∈ P.lines` and period `t`. -/
def IsDayAheadFlowBounded (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    Prop :=
  ∀ e ∈ P.lines, ∀ t : Fin T,
    P.susceptance e.1 e.2 * (S.deltaDA e.1 t - S.deltaDA e.2 t) ≤ P.lineCap e.1 e.2

lemma isDayAheadFlowBounded_def (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    IsDayAheadFlowBounded P S = (∀ e ∈ P.lines, ∀ t : Fin T,
      P.susceptance e.1 e.2 * (S.deltaDA e.1 t - S.deltaDA e.2 t) ≤ P.lineCap e.1 e.2) := rfl

@[simp, grind =] lemma isDayAheadFlowBounded_iff {P : StochUCParams N I J Ξ T}
    {S : StochUCSchedule N I J Ξ T} :
    IsDayAheadFlowBounded P S ↔ ∀ e ∈ P.lines, ∀ t : Fin T,
      P.susceptance e.1 e.2 * (S.deltaDA e.1 t - S.deltaDA e.2 t) ≤ P.lineCap e.1 e.2 := Iff.rfl

/-- Endpoint time index `\min(t + \mathrm{dur} - 1, T - 1)` inside `Fin T` for a nonempty
scheduling horizon `0 < T`. -/
def minDurEndpoint {T : ℕ} (hT : 0 < T) (dur : ℕ) (t : Fin T) : Fin T :=
  ⟨min (t.val + (dur - 1)) (T - 1), by omega⟩

lemma minDurEndpoint_def {T : ℕ} (hT : 0 < T) (dur : ℕ) (t : Fin T) :
    minDurEndpoint hT dur t = ⟨min (t.val + (dur - 1)) (T - 1), by omega⟩ := rfl

@[simp, grind =] lemma minDurEndpoint_val {T : ℕ} (hT : 0 < T) (dur : ℕ) (t : Fin T) :
    (minDurEndpoint hT dur t).val = min (t.val + (dur - 1)) (T - 1) := rfl

/-- Single-endpoint minimum online-time inequality evaluated solely at the horizon-clamped upper
endpoint `minDurEndpoint hT (P.minUpDur i) t`. -/
def IsEndpointMinOnline (hT : 0 < T) (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) : Prop :=
  ∀ (i : I) (t : Fin T),
    S.u i t - prevPeriod (P.uInit i) (S.u i) t ≤ S.u i (minDurEndpoint hT (P.minUpDur i) t)

lemma isEndpointMinOnline_def (hT : 0 < T) (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) :
    IsEndpointMinOnline hT P S = (∀ (i : I) (t : Fin T),
      S.u i t - prevPeriod (P.uInit i) (S.u i) t ≤
        S.u i (minDurEndpoint hT (P.minUpDur i) t)) := rfl

@[simp, grind =] lemma isEndpointMinOnline_iff {hT : 0 < T} {P : StochUCParams N I J Ξ T}
    {S : StochUCSchedule N I J Ξ T} :
    IsEndpointMinOnline hT P S ↔ ∀ (i : I) (t : Fin T),
      S.u i t - prevPeriod (P.uInit i) (S.u i) t ≤
        S.u i (minDurEndpoint hT (P.minUpDur i) t) := Iff.rfl

/-- Single-endpoint minimum offline-time inequality evaluated solely at the horizon-clamped upper
endpoint `minDurEndpoint hT (P.minDownDur i) t`. -/
def IsEndpointMinOffline (hT : 0 < T) (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) : Prop :=
  ∀ (i : I) (t : Fin T),
    prevPeriod (P.uInit i) (S.u i) t - S.u i t ≤ 1 - S.u i (minDurEndpoint hT (P.minDownDur i) t)

lemma isEndpointMinOffline_def (hT : 0 < T) (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) :
    IsEndpointMinOffline hT P S = (∀ (i : I) (t : Fin T),
      prevPeriod (P.uInit i) (S.u i) t - S.u i t ≤
        1 - S.u i (minDurEndpoint hT (P.minDownDur i) t)) := rfl

@[simp, grind =] lemma isEndpointMinOffline_iff {hT : 0 < T} {P : StochUCParams N I J Ξ T}
    {S : StochUCSchedule N I J Ξ T} :
    IsEndpointMinOffline hT P S ↔ ∀ (i : I) (t : Fin T),
      prevPeriod (P.uInit i) (S.u i) t - S.u i t ≤
        1 - S.u i (minDurEndpoint hT (P.minDownDur i) t) := Iff.rfl

/-- Full interval-quantified minimum online-time constraint requiring every unit `i` turning on at
period `t` to remain committed throughout `[t, t + P.minUpDur i) ∩ Fin T`. -/
def IsMinOnlineTime (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) : Prop :=
  ∀ (i : I) (t τ : Fin T), t.val ≤ τ.val → τ.val < t.val + P.minUpDur i →
    S.u i t - prevPeriod (P.uInit i) (S.u i) t ≤ S.u i τ

lemma isMinOnlineTime_def (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    IsMinOnlineTime P S = (∀ (i : I) (t τ : Fin T), t.val ≤ τ.val →
      τ.val < t.val + P.minUpDur i → S.u i t - prevPeriod (P.uInit i) (S.u i) t ≤ S.u i τ) := rfl

@[simp, grind =] lemma isMinOnlineTime_iff {P : StochUCParams N I J Ξ T}
    {S : StochUCSchedule N I J Ξ T} :
    IsMinOnlineTime P S ↔ ∀ (i : I) (t τ : Fin T), t.val ≤ τ.val →
      τ.val < t.val + P.minUpDur i → S.u i t - prevPeriod (P.uInit i) (S.u i) t ≤ S.u i τ :=
  Iff.rfl

/-- Full interval-quantified minimum offline-time constraint requiring every unit `i` shutting down
at period `t` to remain offline throughout `[t, t + P.minDownDur i) ∩ Fin T`. -/
def IsMinOfflineTime (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) : Prop :=
  ∀ (i : I) (t τ : Fin T), t.val ≤ τ.val → τ.val < t.val + P.minDownDur i →
    prevPeriod (P.uInit i) (S.u i) t - S.u i t ≤ 1 - S.u i τ

lemma isMinOfflineTime_def (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    IsMinOfflineTime P S = (∀ (i : I) (t τ : Fin T), t.val ≤ τ.val →
      τ.val < t.val + P.minDownDur i →
      prevPeriod (P.uInit i) (S.u i) t - S.u i t ≤ 1 - S.u i τ) := rfl

@[simp, grind =] lemma isMinOfflineTime_iff {P : StochUCParams N I J Ξ T}
    {S : StochUCSchedule N I J Ξ T} :
    IsMinOfflineTime P S ↔ ∀ (i : I) (t τ : Fin T), t.val ≤ τ.val →
      τ.val < t.val + P.minDownDur i →
      prevPeriod (P.uInit i) (S.u i) t - S.u i t ≤ 1 - S.u i τ := Iff.rfl

/-- Start-up and shut-down indicator inequalities tracking upward and downward commitment changes
across consecutive scheduling periods. -/
def IsStartUpShutDownValid (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    Prop :=
  (∀ i t, S.u i t - prevPeriod (P.uInit i) (S.u i) t ≤ S.y i t) ∧
    (∀ i t, prevPeriod (P.uInit i) (S.u i) t - S.u i t ≤ S.z i t)

lemma isStartUpShutDownValid_def (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    IsStartUpShutDownValid P S =
      ((∀ i t, S.u i t - prevPeriod (P.uInit i) (S.u i) t ≤ S.y i t) ∧
        (∀ i t, prevPeriod (P.uInit i) (S.u i) t - S.u i t ≤ S.z i t)) := rfl

@[simp, grind =] lemma isStartUpShutDownValid_iff {P : StochUCParams N I J Ξ T}
    {S : StochUCSchedule N I J Ξ T} :
    IsStartUpShutDownValid P S ↔
      (∀ i t, S.u i t - prevPeriod (P.uInit i) (S.u i) t ≤ S.y i t) ∧
        (∀ i t, prevPeriod (P.uInit i) (S.u i) t - S.u i t ≤ S.z i t) := Iff.rfl

/-- Real-time nodal balancing constraint relating reserve deployment, generator outages, DC angle
deviations, wind forecast errors and spillage, and involuntary load shedding at every bus `n`,
scenario `ξ`, and period `t`. -/
def IsRealTimeBalanced [Fintype N] [Fintype I] [Fintype J]
    (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) : Prop :=
  ∀ (n : N) (ξ : Ξ) (t : Fin T),
    (∑ i ∈ convUnitsAtBus P.genBus n, (S.rUp i ξ t - S.rDn i ξ t - S.p i t * (1 - P.avail i ξ t))) +
      (∑ m ∈ outNeighbors P.lines n,
        P.susceptance n m * (S.deltaDA n t - S.deltaRT n ξ t - S.deltaDA m t + S.deltaRT m ξ t)) +
      (∑ j ∈ windUnitsAtBus P.windBus n,
        (P.windRealization j ξ t - S.w j t - S.wSpill j ξ t)) +
      S.lShed n ξ t = 0

lemma isRealTimeBalanced_def [Fintype N] [Fintype I] [Fintype J]
    (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    IsRealTimeBalanced P S =
      (∀ (n : N) (ξ : Ξ) (t : Fin T),
        (∑ i ∈ convUnitsAtBus P.genBus n,
          (S.rUp i ξ t - S.rDn i ξ t - S.p i t * (1 - P.avail i ξ t))) +
          (∑ m ∈ outNeighbors P.lines n, P.susceptance n m *
            (S.deltaDA n t - S.deltaRT n ξ t - S.deltaDA m t + S.deltaRT m ξ t)) +
          (∑ j ∈ windUnitsAtBus P.windBus n,
            (P.windRealization j ξ t - S.w j t - S.wSpill j ξ t)) + S.lShed n ξ t = 0) := rfl

@[simp, grind =] lemma isRealTimeBalanced_iff [Fintype N] [Fintype I] [Fintype J]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T} :
    IsRealTimeBalanced P S ↔
      ∀ (n : N) (ξ : Ξ) (t : Fin T),
        (∑ i ∈ convUnitsAtBus P.genBus n,
          (S.rUp i ξ t - S.rDn i ξ t - S.p i t * (1 - P.avail i ξ t))) +
          (∑ m ∈ outNeighbors P.lines n, P.susceptance n m *
            (S.deltaDA n t - S.deltaRT n ξ t - S.deltaDA m t + S.deltaRT m ξ t)) +
          (∑ j ∈ windUnitsAtBus P.windBus n,
            (P.windRealization j ξ t - S.w j t - S.wSpill j ξ t)) + S.lShed n ξ t = 0 := Iff.rfl

/-- Active power capacity limits including deployed upward/downward reserves and unit-availability
reserve capacity offer caps. -/
def IsDispatchReserveBounded (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    Prop :=
  (∀ i ξ t, S.p i t + S.rUp i ξ t ≤ P.pMax i * S.u i t) ∧
    (∀ i ξ t, P.pMin i * S.u i t ≤ S.p i t - S.rDn i ξ t) ∧
    (∀ i ξ t, S.rUp i ξ t ≤ P.resUpCap i * P.avail i ξ t) ∧
    (∀ i ξ t, S.rDn i ξ t ≤ P.resDnCap i * P.avail i ξ t)

lemma isDispatchReserveBounded_def (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    IsDispatchReserveBounded P S =
      ((∀ i ξ t, S.p i t + S.rUp i ξ t ≤ P.pMax i * S.u i t) ∧
        (∀ i ξ t, P.pMin i * S.u i t ≤ S.p i t - S.rDn i ξ t) ∧
        (∀ i ξ t, S.rUp i ξ t ≤ P.resUpCap i * P.avail i ξ t) ∧
        (∀ i ξ t, S.rDn i ξ t ≤ P.resDnCap i * P.avail i ξ t)) := rfl

@[simp, grind =] lemma isDispatchReserveBounded_iff {P : StochUCParams N I J Ξ T}
    {S : StochUCSchedule N I J Ξ T} :
    IsDispatchReserveBounded P S ↔
      (∀ i ξ t, S.p i t + S.rUp i ξ t ≤ P.pMax i * S.u i t) ∧
        (∀ i ξ t, P.pMin i * S.u i t ≤ S.p i t - S.rDn i ξ t) ∧
        (∀ i ξ t, S.rUp i ξ t ≤ P.resUpCap i * P.avail i ξ t) ∧
        (∀ i ξ t, S.rDn i ξ t ≤ P.resDnCap i * P.avail i ξ t) := Iff.rfl

/-- Upward and downward inter-period ramping constraints accounting for reserve activation. -/
def IsRampBounded (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) : Prop :=
  (∀ i ξ t, S.p i t - prevPeriod (P.pInit i) (S.p i) t +
      S.rUp i ξ t - prevPeriod (P.rUpInit i ξ) (S.rUp i ξ) t ≤ P.rampUp i) ∧
    (∀ i ξ t, -P.rampDn i ≤ S.p i t - prevPeriod (P.pInit i) (S.p i) t -
      S.rDn i ξ t + prevPeriod (P.rDnInit i ξ) (S.rDn i ξ) t)

lemma isRampBounded_def (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    IsRampBounded P S =
      ((∀ i ξ t, S.p i t - prevPeriod (P.pInit i) (S.p i) t +
          S.rUp i ξ t - prevPeriod (P.rUpInit i ξ) (S.rUp i ξ) t ≤ P.rampUp i) ∧
        (∀ i ξ t, -P.rampDn i ≤ S.p i t - prevPeriod (P.pInit i) (S.p i) t -
          S.rDn i ξ t + prevPeriod (P.rDnInit i ξ) (S.rDn i ξ) t)) := rfl

@[simp, grind =] lemma isRampBounded_iff {P : StochUCParams N I J Ξ T}
    {S : StochUCSchedule N I J Ξ T} :
    IsRampBounded P S ↔
      (∀ i ξ t, S.p i t - prevPeriod (P.pInit i) (S.p i) t +
          S.rUp i ξ t - prevPeriod (P.rUpInit i ξ) (S.rUp i ξ) t ≤ P.rampUp i) ∧
        (∀ i ξ t, -P.rampDn i ≤ S.p i t - prevPeriod (P.pInit i) (S.p i) t -
          S.rDn i ξ t + prevPeriod (P.rDnInit i ξ) (S.rDn i ξ) t) := Iff.rfl

/-- Real-time DC transmission flow limits along every line `e ∈ P.lines`, scenario `ξ`, and period
`t`. -/
def IsRealTimeFlowBounded (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    Prop :=
  ∀ e ∈ P.lines, ∀ (ξ : Ξ) (t : Fin T),
    P.susceptance e.1 e.2 * (S.deltaRT e.1 ξ t - S.deltaRT e.2 ξ t) ≤ P.lineCap e.1 e.2

lemma isRealTimeFlowBounded_def (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    IsRealTimeFlowBounded P S = (∀ e ∈ P.lines, ∀ (ξ : Ξ) (t : Fin T),
      P.susceptance e.1 e.2 * (S.deltaRT e.1 ξ t - S.deltaRT e.2 ξ t) ≤ P.lineCap e.1 e.2) := rfl

@[simp, grind =] lemma isRealTimeFlowBounded_iff {P : StochUCParams N I J Ξ T}
    {S : StochUCSchedule N I J Ξ T} :
    IsRealTimeFlowBounded P S ↔ ∀ e ∈ P.lines, ∀ (ξ : Ξ) (t : Fin T),
      P.susceptance e.1 e.2 * (S.deltaRT e.1 ξ t - S.deltaRT e.2 ξ t) ≤ P.lineCap e.1 e.2 :=
  Iff.rfl

/-- Upper bounds on real-time wind spillage (by realized wind generation) and involuntary load
shedding (by nodal electricity demand). -/
def IsSpillShedBounded (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) : Prop :=
  (∀ j ξ t, S.wSpill j ξ t ≤ P.windRealization j ξ t) ∧ (∀ n ξ t, S.lShed n ξ t ≤ P.demand n t)

lemma isSpillShedBounded_def (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    IsSpillShedBounded P S = ((∀ j ξ t, S.wSpill j ξ t ≤ P.windRealization j ξ t) ∧
      (∀ n ξ t, S.lShed n ξ t ≤ P.demand n t)) := rfl

@[simp, grind =] lemma isSpillShedBounded_iff {P : StochUCParams N I J Ξ T}
    {S : StochUCSchedule N I J Ξ T} :
    IsSpillShedBounded P S ↔ (∀ j ξ t, S.wSpill j ξ t ≤ P.windRealization j ξ t) ∧
      (∀ n ξ t, S.lShed n ξ t ≤ P.demand n t) := Iff.rfl

/-- Total installed system generation capacity `(∑ i, P_i) + W_v + W_d` used as the base power
normalization denominator in the frequency-response gain scaling. -/
def totalSysCap [Fintype I] (P : StochUCParams N I J Ξ T) : ℝ :=
  (∑ i : I, P.unitCap i) + P.vsmCap + P.droopConvCap

lemma totalSysCap_def [Fintype I] (P : StochUCParams N I J Ξ T) :
    totalSysCap P = (∑ i : I, P.unitCap i) + P.vsmCap + P.droopConvCap := rfl

/-- Aggregate frequency-response parameter equations defining the capacity-scaled gain `k_{iξt}`,
aggregate turbine power fraction `F_{ξt}`, aggregate governor droop `R_{ξt}`, and total
synchronous system inertia `M_{ξt}`. -/
def IsFreqParamDefined [Fintype I] (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) : Prop :=
  (∀ i ξ t, S.kGain i ξ t = ((P.unitCap i * P.gainFactor i) / totalSysCap P) *
      S.u i t * P.avail i ξ t) ∧
    (∀ ξ t, S.fSys ξ t = ∑ i : I, (P.hpFraction i * S.kGain i ξ t) / P.droopConst i) ∧
    (∀ ξ t, S.rSys ξ t = ∑ i : I, S.kGain i ξ t / P.droopConst i) ∧
    (∀ ξ t, S.mSys ξ t = ∑ i : I, 2 * P.inertiaConst i * S.kGain i ξ t)

lemma isFreqParamDefined_def [Fintype I] (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) :
    IsFreqParamDefined P S =
      ((∀ i ξ t, S.kGain i ξ t = ((P.unitCap i * P.gainFactor i) / totalSysCap P) *
          S.u i t * P.avail i ξ t) ∧
        (∀ ξ t, S.fSys ξ t = ∑ i : I, (P.hpFraction i * S.kGain i ξ t) / P.droopConst i) ∧
        (∀ ξ t, S.rSys ξ t = ∑ i : I, S.kGain i ξ t / P.droopConst i) ∧
        (∀ ξ t, S.mSys ξ t = ∑ i : I, 2 * P.inertiaConst i * S.kGain i ξ t)) := rfl

@[simp, grind =] lemma isFreqParamDefined_iff [Fintype I] {P : StochUCParams N I J Ξ T}
    {S : StochUCSchedule N I J Ξ T} :
    IsFreqParamDefined P S ↔
      (∀ i ξ t, S.kGain i ξ t = ((P.unitCap i * P.gainFactor i) / totalSysCap P) *
          S.u i t * P.avail i ξ t) ∧
        (∀ ξ t, S.fSys ξ t = ∑ i : I, (P.hpFraction i * S.kGain i ξ t) / P.droopConst i) ∧
        (∀ ξ t, S.rSys ξ t = ∑ i : I, S.kGain i ξ t / P.droopConst i) ∧
        (∀ ξ t, S.mSys ξ t = ∑ i : I, 2 * P.inertiaConst i * S.kGain i ξ t) := Iff.rfl

/-- Linearized frequency-security constraints enforcing RoCoF, extracted nadir variable bounds on
`(F_{ξt}, R_{ξt}, M_{ξt} + M_v)`, and quasi-steady-state frequency error limits. -/
def IsLinearFreqConstrained (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    Prop :=
  (∀ ξ t, P.outageLoss ξ t ≤ (P.rocofLim / P.baseFreq) * (S.mSys ξ t + P.vsmInertia)) ∧
    (∀ ξ t, P.fLim ξ t ≤ S.fSys ξ t ∧ P.rLim ξ t ≤ S.rSys ξ t ∧
      P.mLim ξ t ≤ S.mSys ξ t + P.vsmInertia) ∧
    (∀ ξ t, P.outageLoss ξ t ≤ (P.qssLim / P.baseFreq) * (P.sysDamping + S.rSys ξ t))

lemma isLinearFreqConstrained_def (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    IsLinearFreqConstrained P S =
      ((∀ ξ t, P.outageLoss ξ t ≤ (P.rocofLim / P.baseFreq) * (S.mSys ξ t + P.vsmInertia)) ∧
        (∀ ξ t, P.fLim ξ t ≤ S.fSys ξ t ∧ P.rLim ξ t ≤ S.rSys ξ t ∧
          P.mLim ξ t ≤ S.mSys ξ t + P.vsmInertia) ∧
        (∀ ξ t, P.outageLoss ξ t ≤ (P.qssLim / P.baseFreq) * (P.sysDamping + S.rSys ξ t))) := rfl

@[simp, grind =] lemma isLinearFreqConstrained_iff {P : StochUCParams N I J Ξ T}
    {S : StochUCSchedule N I J Ξ T} :
    IsLinearFreqConstrained P S ↔
      (∀ ξ t, P.outageLoss ξ t ≤ (P.rocofLim / P.baseFreq) * (S.mSys ξ t + P.vsmInertia)) ∧
        (∀ ξ t, P.fLim ξ t ≤ S.fSys ξ t ∧ P.rLim ξ t ≤ S.rSys ξ t ∧
          P.mLim ξ t ≤ S.mSys ξ t + P.vsmInertia) ∧
        (∀ ξ t, P.outageLoss ξ t ≤ (P.qssLim / P.baseFreq) * (P.sysDamping + S.rSys ξ t)) :=
  Iff.rfl

/-- Variable nonnegativity and `{0, 1}` integrality domain declarations for schedule `S`. -/
def IsVarDomainValid (S : StochUCSchedule N I J Ξ T) : Prop :=
  (∀ i t, 0 ≤ S.p i t) ∧ (∀ j t, 0 ≤ S.w j t) ∧ (∀ n t, 0 ≤ S.deltaDA n t) ∧
    (∀ i ξ t, 0 ≤ S.kGain i ξ t) ∧
    (∀ i ξ t, 0 ≤ S.rUp i ξ t ∧ 0 ≤ S.rDn i ξ t) ∧
    (∀ n ξ t, 0 ≤ S.lShed n ξ t) ∧ (∀ j ξ t, 0 ≤ S.wSpill j ξ t) ∧
    (∀ ξ t, 0 ≤ S.fSys ξ t ∧ 0 ≤ S.rSys ξ t ∧ 0 ≤ S.mSys ξ t) ∧
    (∀ i, UnitCommitment.IsBinaryVec (S.u i) ∧ UnitCommitment.IsBinaryVec (S.y i) ∧
      UnitCommitment.IsBinaryVec (S.z i))

lemma isVarDomainValid_def (S : StochUCSchedule N I J Ξ T) :
    IsVarDomainValid S = ((∀ i t, 0 ≤ S.p i t) ∧ (∀ j t, 0 ≤ S.w j t) ∧
      (∀ n t, 0 ≤ S.deltaDA n t) ∧ (∀ i ξ t, 0 ≤ S.kGain i ξ t) ∧
      (∀ i ξ t, 0 ≤ S.rUp i ξ t ∧ 0 ≤ S.rDn i ξ t) ∧ (∀ n ξ t, 0 ≤ S.lShed n ξ t) ∧
      (∀ j ξ t, 0 ≤ S.wSpill j ξ t) ∧
      (∀ ξ t, 0 ≤ S.fSys ξ t ∧ 0 ≤ S.rSys ξ t ∧ 0 ≤ S.mSys ξ t) ∧
      (∀ i, UnitCommitment.IsBinaryVec (S.u i) ∧ UnitCommitment.IsBinaryVec (S.y i) ∧
        UnitCommitment.IsBinaryVec (S.z i))) := rfl

@[simp, grind =] lemma isVarDomainValid_iff {S : StochUCSchedule N I J Ξ T} :
    IsVarDomainValid S ↔ (∀ i t, 0 ≤ S.p i t) ∧ (∀ j t, 0 ≤ S.w j t) ∧
      (∀ n t, 0 ≤ S.deltaDA n t) ∧ (∀ i ξ t, 0 ≤ S.kGain i ξ t) ∧
      (∀ i ξ t, 0 ≤ S.rUp i ξ t ∧ 0 ≤ S.rDn i ξ t) ∧ (∀ n ξ t, 0 ≤ S.lShed n ξ t) ∧
      (∀ j ξ t, 0 ≤ S.wSpill j ξ t) ∧
      (∀ ξ t, 0 ≤ S.fSys ξ t ∧ 0 ≤ S.rSys ξ t ∧ 0 ≤ S.mSys ξ t) ∧
      (∀ i, UnitCommitment.IsBinaryVec (S.u i) ∧ UnitCommitment.IsBinaryVec (S.y i) ∧
        UnitCommitment.IsBinaryVec (S.z i)) := Iff.rfl

/-- Base stochastic unit commitment feasibility without the frequency-security constraints (using
the interval-quantified minimum online and offline duration conditions). -/
def IsBaseUCFeasible [Fintype N] [Fintype I] [Fintype J]
    (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) : Prop :=
  IsDayAheadPowerBalanced P S ∧ IsDayAheadFlowBounded P S ∧
    IsMinOnlineTime P S ∧ IsMinOfflineTime P S ∧ IsStartUpShutDownValid P S ∧
    IsRealTimeBalanced P S ∧ IsDispatchReserveBounded P S ∧ IsRampBounded P S ∧
    IsRealTimeFlowBounded P S ∧ IsSpillShedBounded P S ∧ IsFreqParamDefined P S ∧
    IsVarDomainValid S

lemma isBaseUCFeasible_def [Fintype N] [Fintype I] [Fintype J]
    (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    IsBaseUCFeasible P S = (IsDayAheadPowerBalanced P S ∧ IsDayAheadFlowBounded P S ∧
      IsMinOnlineTime P S ∧ IsMinOfflineTime P S ∧ IsStartUpShutDownValid P S ∧
      IsRealTimeBalanced P S ∧ IsDispatchReserveBounded P S ∧ IsRampBounded P S ∧
      IsRealTimeFlowBounded P S ∧ IsSpillShedBounded P S ∧ IsFreqParamDefined P S ∧
      IsVarDomainValid S) := rfl

@[simp, grind =] lemma isBaseUCFeasible_iff [Fintype N] [Fintype I] [Fintype J]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T} :
    IsBaseUCFeasible P S ↔ IsDayAheadPowerBalanced P S ∧ IsDayAheadFlowBounded P S ∧
      IsMinOnlineTime P S ∧ IsMinOfflineTime P S ∧ IsStartUpShutDownValid P S ∧
      IsRealTimeBalanced P S ∧ IsDispatchReserveBounded P S ∧ IsRampBounded P S ∧
      IsRealTimeFlowBounded P S ∧ IsSpillShedBounded P S ∧ IsFreqParamDefined P S ∧
      IsVarDomainValid S := Iff.rfl

/-- Full frequency-constrained stochastic unit commitment feasibility (`IsBaseUCFeasible` plus
linear RoCoF, nadir, and quasi-steady-state frequency limits). -/
def IsStochUCFeasible [Fintype N] [Fintype I] [Fintype J]
    (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) : Prop :=
  IsBaseUCFeasible P S ∧ IsLinearFreqConstrained P S

lemma isStochUCFeasible_def [Fintype N] [Fintype I] [Fintype J]
    (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    IsStochUCFeasible P S = (IsBaseUCFeasible P S ∧ IsLinearFreqConstrained P S) := rfl

@[simp, grind =] lemma isStochUCFeasible_iff [Fintype N] [Fintype I] [Fintype J]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T} :
    IsStochUCFeasible P S ↔ IsBaseUCFeasible P S ∧ IsLinearFreqConstrained P S := Iff.rfl

/-- Base stochastic unit commitment feasibility using the single-endpoint minimum online/offline
formulation. -/
def IsEndpointBaseUCFeasible [Fintype N] [Fintype I] [Fintype J]
    (hT : 0 < T) (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) : Prop :=
  IsDayAheadPowerBalanced P S ∧ IsDayAheadFlowBounded P S ∧
    IsEndpointMinOnline hT P S ∧ IsEndpointMinOffline hT P S ∧ IsStartUpShutDownValid P S ∧
    IsRealTimeBalanced P S ∧ IsDispatchReserveBounded P S ∧ IsRampBounded P S ∧
    IsRealTimeFlowBounded P S ∧ IsSpillShedBounded P S ∧ IsFreqParamDefined P S ∧
    IsVarDomainValid S

lemma isEndpointBaseUCFeasible_def [Fintype N] [Fintype I] [Fintype J]
    (hT : 0 < T) (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    IsEndpointBaseUCFeasible hT P S = (IsDayAheadPowerBalanced P S ∧ IsDayAheadFlowBounded P S ∧
      IsEndpointMinOnline hT P S ∧ IsEndpointMinOffline hT P S ∧ IsStartUpShutDownValid P S ∧
      IsRealTimeBalanced P S ∧ IsDispatchReserveBounded P S ∧ IsRampBounded P S ∧
      IsRealTimeFlowBounded P S ∧ IsSpillShedBounded P S ∧ IsFreqParamDefined P S ∧
      IsVarDomainValid S) := rfl

@[simp, grind =] lemma isEndpointBaseUCFeasible_iff [Fintype N] [Fintype I] [Fintype J]
    {hT : 0 < T} {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T} :
    IsEndpointBaseUCFeasible hT P S ↔ IsDayAheadPowerBalanced P S ∧ IsDayAheadFlowBounded P S ∧
      IsEndpointMinOnline hT P S ∧ IsEndpointMinOffline hT P S ∧ IsStartUpShutDownValid P S ∧
      IsRealTimeBalanced P S ∧ IsDispatchReserveBounded P S ∧ IsRampBounded P S ∧
      IsRealTimeFlowBounded P S ∧ IsSpillShedBounded P S ∧ IsFreqParamDefined P S ∧
      IsVarDomainValid S := Iff.rfl

/-- Full frequency-constrained stochastic unit commitment feasibility using the single-endpoint
minimum online/offline formulation. -/
def IsEndpointStochUCFeasible [Fintype N] [Fintype I] [Fintype J]
    (hT : 0 < T) (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) : Prop :=
  IsEndpointBaseUCFeasible hT P S ∧ IsLinearFreqConstrained P S

lemma isEndpointStochUCFeasible_def [Fintype N] [Fintype I] [Fintype J]
    (hT : 0 < T) (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    IsEndpointStochUCFeasible hT P S =
      (IsEndpointBaseUCFeasible hT P S ∧ IsLinearFreqConstrained P S) := rfl

@[simp, grind =] lemma isEndpointStochUCFeasible_iff [Fintype N] [Fintype I] [Fintype J]
    {hT : 0 < T} {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T} :
    IsEndpointStochUCFeasible hT P S ↔
      IsEndpointBaseUCFeasible hT P S ∧ IsLinearFreqConstrained P S := Iff.rfl

end Constraints

/-! ### 4. Feasible-Set Hierarchy and Minimum-Up/Down Window Bridges -/

section MinUpDownAndHierarchy

variable {N I J Ξ : Type*} {T : ℕ}

/-- Every frequency-constrained UC schedule is feasible for the base UC relaxation. -/
theorem IsStochUCFeasible.isBaseUCFeasible [Fintype N] [Fintype I] [Fintype J]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hS : IsStochUCFeasible P S) : IsBaseUCFeasible P S :=
  hS.1

/-- An interval minimum-online schedule satisfies the single-endpoint minimum-online inequality
whenever `1 ≤ P.minUpDur i` for every unit `i` (so the clamped endpoint lies within
`[t, t + P.minUpDur i)`). -/
theorem IsMinOnlineTime.isEndpointMinOnline (hT : 0 < T)
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hOn : IsMinOnlineTime P S) (hDur : ∀ i, 1 ≤ P.minUpDur i) :
    IsEndpointMinOnline hT P S := by
  intro i t
  have h1 := hDur i
  exact hOn i t (minDurEndpoint hT (P.minUpDur i) t) (by simp; omega) (by simp; omega)

/-- An interval minimum-offline schedule satisfies the single-endpoint minimum-offline inequality
whenever `1 ≤ P.minDownDur i` for every unit `i`. -/
theorem IsMinOfflineTime.isEndpointMinOffline (hT : 0 < T)
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hOff : IsMinOfflineTime P S) (hDur : ∀ i, 1 ≤ P.minDownDur i) :
    IsEndpointMinOffline hT P S := by
  intro i t
  have h1 := hDur i
  exact hOff i t (minDurEndpoint hT (P.minDownDur i) t) (by simp; omega) (by simp; omega)

/-- Every interval-feasible frequency-constrained schedule is feasible for the single-endpoint
formulation when all minimum online/offline durations are at least `1`. -/
theorem IsStochUCFeasible.isEndpointStochUCFeasible [Fintype N] [Fintype I] [Fintype J]
    (hT : 0 < T) {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hS : IsStochUCFeasible P S) (hDur : ∀ i, 1 ≤ P.minUpDur i ∧ 1 ≤ P.minDownDur i) :
    IsEndpointStochUCFeasible hT P S := by
  rcases hS with ⟨⟨h1, h2, hOn, hOff, h5, h6, h7, h8, h9, h10, h11, h12⟩, hFreq⟩
  exact ⟨⟨h1, h2, hOn.isEndpointMinOnline hT fun i ↦ (hDur i).1,
    hOff.isEndpointMinOffline hT fun i ↦ (hDur i).2,
    h5, h6, h7, h8, h9, h10, h11, h12⟩, hFreq⟩

/-- Auxiliary interval-to-endpoint equivalence for binary commitment trajectories when
`1 ≤ dur ≤ 2`: at `τ = t` the inequality holds automatically since `prevPeriod ≥ 0` and `u ≤ 1`,
while at `τ = t + 1` (when `t + 1 < T`) `τ` equals `minDurEndpoint hT dur t`. -/
private lemma minOnline_endpoint_to_interval_of_le_two (hT : 0 < T) {dur : ℕ}
    (hdur1 : 1 ≤ dur) (hdur2 : dur ≤ 2) {uInit : ℝ} (huInit : uInit = 0 ∨ uInit = 1)
    {u : Fin T → ℝ} (hu : UnitCommitment.IsBinaryVec u)
    (hend : ∀ t : Fin T, u t - prevPeriod uInit u t ≤ u (minDurEndpoint hT dur t))
    {t τ : Fin T} (hlo : t.val ≤ τ.val) (hhi : τ.val < t.val + dur) :
    u t - prevPeriod uInit u t ≤ u τ := by
  have hu_at : ∀ s : Fin T, u s = 0 ∨ u s = 1 := (UnitCommitment.isBinaryVec_iff u).mp hu
  have hprev_nonneg : 0 ≤ prevPeriod uInit u t := by
    rw [prevPeriod_def]
    split_ifs with ht
    · rcases hu_at ⟨t.val - 1, by omega⟩ with h0 | h1 <;> linarith
    · rcases huInit with h0 | h1 <;> linarith
  have hτ_cases : τ = t ∨ τ.val = t.val + 1 := by
    by_cases hEq : τ.val = t.val
    · exact Or.inl (Fin.ext hEq)
    · exact Or.inr (by omega)
  rcases hτ_cases with rfl | hτsucc
  · linarith
  · have hdur_eq : dur = 2 := by omega
    have hEndEq : minDurEndpoint hT dur t = τ := by
      ext
      simp [minDurEndpoint_val, hdur_eq]
      omega
    simpa [hEndEq] using hend t

/-- Exact equivalence between the literal single-endpoint minimum-online constraint and the full
interval-quantified minimum-online constraint whenever every unit has `1 ≤ P.minUpDur i ≤ 2`,
binary initial status, and binary commitments. -/
theorem isEndpointMinOnline_iff_isMinOnlineTime_of_le_two (hT : 0 < T)
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hDur : ∀ i, 1 ≤ P.minUpDur i ∧ P.minUpDur i ≤ 2)
    (huInit : ∀ i, P.uInit i = 0 ∨ P.uInit i = 1)
    (huBin : ∀ i, UnitCommitment.IsBinaryVec (S.u i)) :
    IsEndpointMinOnline hT P S ↔ IsMinOnlineTime P S := by
  constructor
  · intro hend i t τ hlo hhi
    exact minOnline_endpoint_to_interval_of_le_two hT (hDur i).1 (hDur i).2 (huInit i)
      (huBin i) (hend i) hlo hhi
  · intro hInt
    exact hInt.isEndpointMinOnline hT fun i ↦ (hDur i).1

/-- Exact equivalence between the literal single-endpoint minimum-offline constraint and the full
interval-quantified minimum-offline constraint whenever every unit has `1 ≤ P.minDownDur i ≤ 2`,
binary initial status, and binary commitments. -/
theorem isEndpointMinOffline_iff_isMinOfflineTime_of_le_two (hT : 0 < T)
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hDur : ∀ i, 1 ≤ P.minDownDur i ∧ P.minDownDur i ≤ 2)
    (huInit : ∀ i, P.uInit i = 0 ∨ P.uInit i = 1)
    (huBin : ∀ i, UnitCommitment.IsBinaryVec (S.u i)) :
    IsEndpointMinOffline hT P S ↔ IsMinOfflineTime P S := by
  constructor
  · intro hend i t τ hlo hhi
    have huComp : UnitCommitment.IsBinaryVec (fun s : Fin T ↦ 1 - S.u i s) := by
      rw [UnitCommitment.isBinaryVec_iff]
      intro s
      rcases (UnitCommitment.isBinaryVec_iff (S.u i)).mp (huBin i) s with h0 | h1
      · right; linarith
      · left; linarith
    have hInitComp : 1 - P.uInit i = 0 ∨ 1 - P.uInit i = 1 := by
      rcases huInit i with h0 | h1
      · right; linarith
      · left; linarith
    have hprev_sub : ∀ s : Fin T, prevPeriod (1 - P.uInit i) (fun k ↦ 1 - S.u i k) s =
        1 - prevPeriod (P.uInit i) (S.u i) s := fun s ↦ by
      rw [prevPeriod_def, prevPeriod_def]
      split_ifs <;> rfl
    have hend' : ∀ s : Fin T, (1 - S.u i s) - prevPeriod (1 - P.uInit i)
        (fun k ↦ 1 - S.u i k) s ≤ 1 - S.u i (minDurEndpoint hT (P.minDownDur i) s) := fun s ↦ by
      rw [hprev_sub s]
      linarith [hend i s]
    have hres := minOnline_endpoint_to_interval_of_le_two hT (hDur i).1 (hDur i).2 hInitComp
      huComp hend' hlo hhi
    rw [hprev_sub t] at hres
    linarith
  · intro hInt
    exact hInt.isEndpointMinOffline hT fun i ↦ (hDur i).1

/-- Common persistence bridge: if a binary vector `u : Fin T → ℝ` with `uInit = u ⟨0, hT⟩`
satisfies `u t - prevPeriod uInit u t ≤ u τ` on `[t, t + dur)`, then its canonical `startUpVec u`
satisfies `IsMinUpWindow dur u (startUpVec u)`. -/
private lemma isMinUpWindow_startUpVec_core (hT : 0 < T) (dur : ℕ) {uInit : ℝ}
    {u : Fin T → ℝ} (hu : UnitCommitment.IsBinaryVec u)
    (hOn : ∀ t τ : Fin T, t.val ≤ τ.val → τ.val < t.val + dur → u t - prevPeriod uInit u t ≤ u τ) :
    UnitCommitment.IsMinUpWindow dur u (UnitCommitment.startUpVec u) := by
  classical
  rw [UnitCommitment.isMinUpWindow_iff]
  intro t
  rw [UnitCommitment.windowSum_def]
  have hbin := (UnitCommitment.isBinaryVec_iff u).mp hu
  have hsu_at : ∀ h : Fin T, UnitCommitment.startUpVec u h = 1 →
      0 < h.val ∧ ∃ k : ℕ, ∃ hk : k + 1 < T, h = ⟨k + 1, hk⟩ ∧
        u h = 1 ∧ u ⟨k, Nat.lt_of_succ_lt hk⟩ = 0 ∧
        u h - prevPeriod uInit u h = 1 := fun h hsu1 ↦ by
    have hh_pos : 0 < h.val := by
      by_contra hle
      have h0_eq : h.val = 0 := by omega
      have h0eq : h = ⟨0, hT⟩ := Fin.ext h0_eq
      rw [h0eq, UnitCommitment.startUpVec_zero] at hsu1
      norm_num at hsu1
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hh_pos.ne'
    have hkT : k + 1 < T := by
      have := h.isLt
      omega
    have h_eq : h = ⟨k + 1, hkT⟩ := Fin.ext hk
    rw [h_eq, UnitCommitment.startUpVec_succ] at hsu1
    have hcond : u ⟨k + 1, hkT⟩ = 1 ∧ u ⟨k, Nat.lt_of_succ_lt hkT⟩ = 0 := by
      by_contra hnc
      simp [hnc] at hsu1
    refine ⟨hh_pos, k, hkT, h_eq, by simpa [h_eq] using hcond.1, hcond.2, ?_⟩
    rw [h_eq, prevPeriod_succ, hcond.1, hcond.2, sub_zero]
  by_cases hEx : ∃ h ∈ UnitCommitment.backwardWindow T dur t,
      UnitCommitment.startUpVec u h = 1
  · rcases hEx with ⟨h₀, hh₀, hsu1⟩
    rw [UnitCommitment.mem_backwardWindow] at hh₀
    obtain ⟨_, k, hkT, h₀_eq, _, _, hstep1⟩ := hsu_at h₀ hsu1
    have hk_eq : k + 1 = h₀.val := (congrArg Fin.val h₀_eq).symm
    have h_ut_one : u t = 1 := by
      have hge := hOn h₀ t hh₀.2 (by omega)
      rw [hstep1] at hge
      rcases hbin t with h0 | h1
      · linarith
      · exact h1
    have h_other_zero : ∀ h ∈ UnitCommitment.backwardWindow T dur t,
        h ≠ h₀ → UnitCommitment.startUpVec u h = 0 := fun h hh hne ↦ by
      rw [UnitCommitment.mem_backwardWindow] at hh
      by_contra hnz
      have hsu_h1 : UnitCommitment.startUpVec u h = 1 := by
        rcases UnitCommitment.startUpVec_binary u h with hz | ho
        · exact absurd hz hnz
        · exact ho
      obtain ⟨_, k', hkT', h_eq, _, _, _⟩ := hsu_at h hsu_h1
      have hk'_eq : k' + 1 = h.val := (congrArg Fin.val h_eq).symm
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hk_ge : 1 ≤ u ⟨k, Nat.lt_of_succ_lt hkT⟩ := by
          have := hOn h ⟨k, Nat.lt_of_succ_lt hkT⟩ (by simp; omega) (by simp; omega)
          linarith
        linarith
      · have hk'_ge : 1 ≤ u ⟨k', Nat.lt_of_succ_lt hkT'⟩ := by
          have := hOn h₀ ⟨k', Nat.lt_of_succ_lt hkT'⟩ (by simp; omega) (by simp; omega)
          linarith
        linarith
    have hsum_single : (∑ h ∈ UnitCommitment.backwardWindow T dur t,
        UnitCommitment.startUpVec u h) = UnitCommitment.startUpVec u h₀ :=
      Finset.sum_eq_single h₀ h_other_zero fun hnot ↦
        absurd hh₀ (by simpa [UnitCommitment.mem_backwardWindow] using hnot)
    rw [hsum_single, hsu1, h_ut_one]
  · push Not at hEx
    have hzero : ∀ h ∈ UnitCommitment.backwardWindow T dur t,
        UnitCommitment.startUpVec u h = 0 := fun h hh ↦ by
      rcases UnitCommitment.startUpVec_binary u h with hz | ho
      · exact hz
      · exact absurd ho (hEx h hh)
    rw [Finset.sum_eq_zero hzero]
    rcases hbin t with h0 | h1 <;> linarith

/-- When unit `i`'s commitment vector is binary, `IsMinOnlineTime P S` implies the canonical
sliding-window minimum up-time constraint `UnitCommitment.IsMinUpWindow (P.minUpDur i) (S.u i)
(UnitCommitment.startUpVec (S.u i))`. -/
theorem isMinUpWindow_startUpVec_of_isMinOnlineTime (hT : 0 < T)
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hOn : IsMinOnlineTime P S) (hBin : ∀ i, UnitCommitment.IsBinaryVec (S.u i)) (i : I) :
    UnitCommitment.IsMinUpWindow (P.minUpDur i) (S.u i) (UnitCommitment.startUpVec (S.u i)) :=
  isMinUpWindow_startUpVec_core hT (P.minUpDur i) (hBin i) (hOn i)

/-- When unit `i`'s commitment vector is binary, `IsMinOfflineTime P S` implies the canonical
sliding-window minimum down-time constraint `UnitCommitment.IsMinDownWindow (P.minDownDur i)
(S.u i) (UnitCommitment.shutDownVec (S.u i))`. -/
theorem isMinDownWindow_shutDownVec_of_isMinOfflineTime (hT : 0 < T)
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hOff : IsMinOfflineTime P S) (hBin : ∀ i, UnitCommitment.IsBinaryVec (S.u i)) (i : I) :
    UnitCommitment.IsMinDownWindow (P.minDownDur i) (S.u i)
      (UnitCommitment.shutDownVec (S.u i)) := by
  classical
  have huComp : UnitCommitment.IsBinaryVec (fun s : Fin T ↦ 1 - S.u i s) := by
    rw [UnitCommitment.isBinaryVec_iff]
    intro s
    rcases (UnitCommitment.isBinaryVec_iff (S.u i)).mp (hBin i) s with h0 | h1
    · right; linarith
    · left; linarith
  have hprev_sub : ∀ s : Fin T, prevPeriod (1 - P.uInit i) (fun k ↦ 1 - S.u i k) s =
      1 - prevPeriod (P.uInit i) (S.u i) s := fun s ↦ by
    rw [prevPeriod_def, prevPeriod_def]
    split_ifs <;> rfl
  have hOnComp : ∀ t τ : Fin T, t.val ≤ τ.val → τ.val < t.val + P.minDownDur i →
      (1 - S.u i t) - prevPeriod (1 - P.uInit i) (fun k ↦ 1 - S.u i k) t ≤ 1 - S.u i τ := by
    intro t τ hlo hhi
    rw [hprev_sub t]
    linarith [hOff i t τ hlo hhi]
  have hWin := isMinUpWindow_startUpVec_core hT (P.minDownDur i) huComp hOnComp
  have hStartEqShut : UnitCommitment.startUpVec (fun s : Fin T ↦ 1 - S.u i s) =
      UnitCommitment.shutDownVec (S.u i) := by
    ext ⟨k, hk⟩
    cases k with
    | zero => rw [UnitCommitment.startUpVec_zero, UnitCommitment.shutDownVec_zero]
    | succ k =>
      rw [UnitCommitment.startUpVec_succ, UnitCommitment.shutDownVec_succ]
      simp only [sub_eq_iff_eq_add]
      split_ifs with h1 h2 <;> try rfl
      · exfalso; apply h2; constructor <;> linarith
      · exfalso; apply h1; constructor <;> linarith
  rw [UnitCommitment.isMinDownWindow_iff]
  intro t
  rw [← hStartEqShut]
  have hWin' := hWin
  rw [UnitCommitment.isMinUpWindow_iff] at hWin'
  exact hWin' t

end MinUpDownAndHierarchy

/-! ### 5. Canonical Start-Up / Shut-Down Cost Optimality -/

section TightTransitions

variable {N I J Ξ : Type*} {T : ℕ}

/-- Schedule obtained from `S` by replacing start-up and shut-down variables `y` and `z` with
their exact minimal non-negative transition indicators `max 0 (u - u_prev)` and
`max 0 (u_prev - u)` while leaving every other decision variable unchanged. -/
def tightTransitionSchedule (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T) :
    StochUCSchedule N I J Ξ T :=
  { S with
    y := fun i t ↦ max 0 (S.u i t - prevPeriod (P.uInit i) (S.u i) t)
    z := fun i t ↦ max 0 (prevPeriod (P.uInit i) (S.u i) t - S.u i t) }

@[simp, grind =] lemma tightTransitionSchedule_y (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) (i : I) (t : Fin T) :
    (tightTransitionSchedule P S).y i t =
      max 0 (S.u i t - prevPeriod (P.uInit i) (S.u i) t) := rfl

@[simp, grind =] lemma tightTransitionSchedule_z (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) (i : I) (t : Fin T) :
    (tightTransitionSchedule P S).z i t =
      max 0 (prevPeriod (P.uInit i) (S.u i) t - S.u i t) := rfl

@[simp, grind =] lemma tightTransitionSchedule_u (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) : (tightTransitionSchedule P S).u = S.u := rfl

@[simp, grind =] lemma tightTransitionSchedule_p (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) : (tightTransitionSchedule P S).p = S.p := rfl

/-- When initial commitments are binary and `S.u` is binary, the tight transition indicators of
`tightTransitionSchedule P S` are binary vectors. -/
theorem tightTransitionSchedule_binary (P : StochUCParams N I J Ξ T)
    {S : StochUCSchedule N I J Ξ T} (huInit : ∀ i, P.uInit i = 0 ∨ P.uInit i = 1)
    (huBin : ∀ i, UnitCommitment.IsBinaryVec (S.u i)) (i : I) :
    UnitCommitment.IsBinaryVec ((tightTransitionSchedule P S).y i) ∧
      UnitCommitment.IsBinaryVec ((tightTransitionSchedule P S).z i) := by
  have hu_at := (UnitCommitment.isBinaryVec_iff (S.u i)).mp (huBin i)
  have hprev_bin : ∀ t, prevPeriod (P.uInit i) (S.u i) t = 0 ∨
      prevPeriod (P.uInit i) (S.u i) t = 1 := fun t ↦ by
    rw [prevPeriod_def]
    split_ifs
    · exact hu_at _
    · exact huInit i
  constructor <;> rw [UnitCommitment.isBinaryVec_iff] <;> intro t
  · rw [tightTransitionSchedule_y]
    rcases hu_at t with h0 | h1 <;> rcases hprev_bin t with hp0 | hp1
    · simp [h0, hp0]
    · simp [h0, hp1]
    · simp [h1, hp0]
    · simp [h1, hp1]
  · rw [tightTransitionSchedule_z]
    rcases hu_at t with h0 | h1 <;> rcases hprev_bin t with hp0 | hp1
    · simp [h0, hp0]
    · simp [h0, hp1]
    · simp [h1, hp0]
    · simp [h1, hp1]

/-- `tightTransitionSchedule P S` always satisfies `IsStartUpShutDownValid`. -/
theorem tightTransitionSchedule_isStartUpShutDownValid (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) :
    IsStartUpShutDownValid P (tightTransitionSchedule P S) := by
  rw [isStartUpShutDownValid_iff]
  exact ⟨fun i t ↦ le_max_right 0 _, fun i t ↦ le_max_right 0 _⟩

/-- Replacing `(y, z)` by `tightTransitionSchedule P S` preserves `IsBaseUCFeasible` when initial
and trajectory commitments are binary. -/
theorem isBaseUCFeasible_tightTransitionSchedule [Fintype N] [Fintype I] [Fintype J]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hS : IsBaseUCFeasible P S) (huInit : ∀ i, P.uInit i = 0 ∨ P.uInit i = 1) :
    IsBaseUCFeasible P (tightTransitionSchedule P S) := by
  rcases hS with ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, h2, h3, h4, tightTransitionSchedule_isStartUpShutDownValid P S,
    h6, h7, h8, h9, h10, h11, ?_⟩
  unfold IsVarDomainValid at h12 ⊢
  rcases h12 with ⟨hp, hw, hd, hk, hr, hl, hws, hf, hbin⟩
  refine ⟨hp, hw, hd, hk, hr, hl, hws, hf, fun i ↦ ?_⟩
  obtain ⟨hyb, hzb⟩ := tightTransitionSchedule_binary P huInit (fun j ↦ (hbin j).1) i
  exact ⟨(hbin i).1, hyb, hzb⟩

/-- Replacing `(y, z)` by `tightTransitionSchedule P S` preserves `IsStochUCFeasible` when initial
commitments are binary. -/
theorem isStochUCFeasible_tightTransitionSchedule [Fintype N] [Fintype I] [Fintype J]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hS : IsStochUCFeasible P S) (huInit : ∀ i, P.uInit i = 0 ∨ P.uInit i = 1) :
    IsStochUCFeasible P (tightTransitionSchedule P S) :=
  ⟨isBaseUCFeasible_tightTransitionSchedule hS.1 huInit, hS.2⟩

/-- Replacing `(y, z)` by `tightTransitionSchedule P S` preserves `IsEndpointStochUCFeasible` when
initial commitments are binary. -/
theorem isEndpointStochUCFeasible_tightTransitionSchedule [Fintype N] [Fintype I] [Fintype J]
    (hT : 0 < T) {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hS : IsEndpointStochUCFeasible hT P S) (huInit : ∀ i, P.uInit i = 0 ∨ P.uInit i = 1) :
    IsEndpointStochUCFeasible hT P (tightTransitionSchedule P S) := by
  rcases hS with ⟨⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12⟩, hFreq⟩
  refine ⟨⟨h1, h2, h3, h4, tightTransitionSchedule_isStartUpShutDownValid P S,
    h6, h7, h8, h9, h10, h11, ?_⟩, hFreq⟩
  unfold IsVarDomainValid at h12 ⊢
  rcases h12 with ⟨hp, hw, hd, hk, hr, hl, hws, hf, hbin⟩
  refine ⟨hp, hw, hd, hk, hr, hl, hws, hf, fun i ↦ ?_⟩
  obtain ⟨hyb, hzb⟩ := tightTransitionSchedule_binary P huInit (fun j ↦ (hbin j).1) i
  exact ⟨(hbin i).1, hyb, hzb⟩

/-- Under nonnegative start-up and shut-down costs, `tightTransitionSchedule P S` achieves expected
cost no greater than any transition-valid nonnegative schedule `S` with the same commitment and
dispatch variables. -/
theorem ucExpectedCost_tightTransitionSchedule_le [Fintype N] [Fintype I] [Fintype Ξ]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hCost : ∀ i, 0 ≤ P.costStartUp i ∧ 0 ≤ P.costShutDown i)
    (hTrans : IsStartUpShutDownValid P S)
    (hNonneg : ∀ i t, 0 ≤ S.y i t ∧ 0 ≤ S.z i t) :
    ucExpectedCost P (tightTransitionSchedule P S) ≤ ucExpectedCost P S := by
  rw [ucExpectedCost_def, ucExpectedCost_def]
  have hda : dayAheadCost P (tightTransitionSchedule P S) ≤ dayAheadCost P S := by
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    have hy_le : (tightTransitionSchedule P S).y i t ≤ S.y i t :=
      max_le (hNonneg i t).1 (hTrans.1 i t)
    have hz_le : (tightTransitionSchedule P S).z i t ≤ S.z i t :=
      max_le (hNonneg i t).2 (hTrans.2 i t)
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hy_le (hCost i).1)
        (mul_le_mul_of_nonneg_left hz_le (hCost i).2)) le_rfl
  have hrec : (∑ t : Fin T, ∑ ξ : Ξ, P.prob ξ *
      scenarioPeriodRecourseCost P (tightTransitionSchedule P S) ξ t) =
      ∑ t : Fin T, ∑ ξ : Ξ, P.prob ξ * scenarioPeriodRecourseCost P S ξ t := rfl
  linarith

end TightTransitions

/-! ### 6. Real-Time Nodal Power Balance, Global Conservation, and Angle-Shift Invariance -/

section PowerBalanceAndAngleShift

variable {N I J Ξ : Type*} {T : ℕ}

/-- Eliminating day-ahead variables `w_{jt}`, `p_{it}`, and `\hat{\delta}_{nt}` between the
day-ahead nodal balance and the real-time balancing equation yields the explicit real-time
DC nodal power balance at every bus `n`, scenario `ξ`, and period `t`. -/
theorem realTime_nodal_power_balance [Fintype N] [Fintype I] [Fintype J]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hDA : IsDayAheadPowerBalanced P S) (hRT : IsRealTimeBalanced P S)
    (n : N) (ξ : Ξ) (t : Fin T) :
    (∑ i ∈ convUnitsAtBus P.genBus n,
        (P.avail i ξ t * S.p i t + S.rUp i ξ t - S.rDn i ξ t)) +
      (∑ j ∈ windUnitsAtBus P.windBus n, (P.windRealization j ξ t - S.wSpill j ξ t)) -
      (P.demand n t - S.lShed n ξ t) -
      (∑ m ∈ outNeighbors P.lines n,
        P.susceptance n m * (S.deltaRT n ξ t - S.deltaRT m ξ t)) = 0 := by
  have h1 := hDA n t
  have h2 := hRT n ξ t
  have hi_eq : (∑ i ∈ convUnitsAtBus P.genBus n,
        (P.avail i ξ t * S.p i t + S.rUp i ξ t - S.rDn i ξ t)) =
      (∑ i ∈ convUnitsAtBus P.genBus n, S.p i t) +
        ∑ i ∈ convUnitsAtBus P.genBus n,
          (S.rUp i ξ t - S.rDn i ξ t - S.p i t * (1 - P.avail i ξ t)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hj_eq : (∑ j ∈ windUnitsAtBus P.windBus n, (P.windRealization j ξ t - S.wSpill j ξ t)) =
      (∑ j ∈ windUnitsAtBus P.windBus n, S.w j t) +
        ∑ j ∈ windUnitsAtBus P.windBus n, (P.windRealization j ξ t - S.w j t - S.wSpill j ξ t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hm_eq : (∑ m ∈ outNeighbors P.lines n,
        P.susceptance n m * (S.deltaDA n t - S.deltaDA m t)) -
      (∑ m ∈ outNeighbors P.lines n, P.susceptance n m *
        (S.deltaDA n t - S.deltaRT n ξ t - S.deltaDA m t + S.deltaRT m ξ t)) =
      ∑ m ∈ outNeighbors P.lines n,
        P.susceptance n m * (S.deltaRT n ξ t - S.deltaRT m ξ t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  linarith

/-- Symmetric DC transmission network predicate: undirected line graph symmetry
`(n, m) ∈ lines ↔ (m, n) ∈ lines` and symmetric susceptances `B_{nm} = B_{mn}`. -/
def IsSymmetricGrid (P : StochUCParams N I J Ξ T) : Prop :=
  (∀ n m, (n, m) ∈ P.lines ↔ (m, n) ∈ P.lines) ∧ (∀ n m, P.susceptance n m = P.susceptance m n)

lemma isSymmetricGrid_def (P : StochUCParams N I J Ξ T) :
    IsSymmetricGrid P =
      ((∀ n m, (n, m) ∈ P.lines ↔ (m, n) ∈ P.lines) ∧
        (∀ n m, P.susceptance n m = P.susceptance m n)) := rfl

@[simp, grind =] lemma isSymmetricGrid_iff {P : StochUCParams N I J Ξ T} :
    IsSymmetricGrid P ↔
      (∀ n m, (n, m) ∈ P.lines ↔ (m, n) ∈ P.lines) ∧
        (∀ n m, P.susceptance n m = P.susceptance m n) := Iff.rfl

/-- Antisymmetric DC branch flows sum to zero over all directed edges of a symmetric grid. -/
private lemma sum_branch_flows_eq_zero [Fintype N] {P : StochUCParams N I J Ξ T}
    (hSym : IsSymmetricGrid P) (θ : N → ℝ) :
    (∑ n : N, ∑ m ∈ outNeighbors P.lines n, P.susceptance n m * (θ n - θ m)) = 0 := by
  classical
  have hRewrite : ∀ n : N,
      (∑ m ∈ outNeighbors P.lines n, P.susceptance n m * (θ n - θ m)) =
        ∑ m : N, if (n, m) ∈ P.lines then P.susceptance n m * (θ n - θ m) else 0 := fun n ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun m _ ↦ rfl
    ext m
    simp [mem_outNeighbors]
  simp_rw [hRewrite]
  have hSwap :
      (∑ n : N, ∑ m : N, if (n, m) ∈ P.lines then P.susceptance n m * (θ n - θ m) else 0) =
        ∑ m : N, ∑ n : N, if (n, m) ∈ P.lines then P.susceptance n m * (θ n - θ m) else 0 :=
    Finset.sum_comm
  have hNeg :
      (∑ m : N, ∑ n : N, if (n, m) ∈ P.lines then P.susceptance n m * (θ n - θ m) else 0) =
        - ∑ m : N, ∑ n : N,
          if (m, n) ∈ P.lines then P.susceptance m n * (θ m - θ n) else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hnm : (n, m) ∈ P.lines
    · have hmn : (m, n) ∈ P.lines := (hSym.1 n m).mp hnm
      simp [hnm, hmn, hSym.2 n m]
      ring
    · have hmn : (m, n) ∉ P.lines := fun hc ↦ hnm ((hSym.1 n m).mpr hc)
      simp [hnm, hmn]
  linarith

/-- Partitioning units by bus turns the double sum over buses and bus fibers into a global sum. -/
private lemma sum_bus_fiber_eq_univ {A : Type*} [Fintype N] [Fintype A] (bus : A → N) (f : A → ℝ) :
    (∑ n : N, ∑ a ∈ @Finset.filter A (fun a ↦ bus a = n) (Classical.decPred _) Finset.univ,
      f a) = ∑ a : A, f a := by
  classical
  exact Finset.sum_fiberwise (s := (Finset.univ : Finset A)) (g := bus) (f := f)

/-- Global day-ahead power conservation on any symmetric grid: total scheduled conventional and
wind power equals total system demand at every period `t`. -/
theorem sum_dayAhead_gen_eq_sum_demand [Fintype N] [Fintype I] [Fintype J]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hSym : IsSymmetricGrid P) (hDA : IsDayAheadPowerBalanced P S) (t : Fin T) :
    (∑ i : I, S.p i t) + (∑ j : J, S.w j t) = ∑ n : N, P.demand n t := by
  classical
  have hSum : (∑ n : N, ((∑ i ∈ convUnitsAtBus P.genBus n, S.p i t) +
      (∑ j ∈ windUnitsAtBus P.windBus n, S.w j t) - P.demand n t -
      (∑ m ∈ outNeighbors P.lines n, P.susceptance n m * (S.deltaDA n t - S.deltaDA m t)))) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ hDA n t
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hSum
  have hConv : (∑ n : N, ∑ i ∈ convUnitsAtBus P.genBus n, S.p i t) = ∑ i : I, S.p i t := by
    rw [← sum_bus_fiber_eq_univ P.genBus (fun i ↦ S.p i t)]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr ?_ fun i _ ↦ rfl
    ext i; simp [mem_convUnitsAtBus]
  have hWind : (∑ n : N, ∑ j ∈ windUnitsAtBus P.windBus n, S.w j t) = ∑ j : J, S.w j t := by
    rw [← sum_bus_fiber_eq_univ P.windBus (fun j ↦ S.w j t)]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr ?_ fun j _ ↦ rfl
    ext j; simp [mem_windUnitsAtBus]
  have hFlow := sum_branch_flows_eq_zero hSym (fun n ↦ S.deltaDA n t)
  linarith

/-- Global real-time power conservation on any symmetric grid: total available conventional output
plus reserves plus unspilled wind power equals total served demand at every scenario `ξ` and
period `t`. -/
theorem sum_realTime_gen_eq_sum_netDemand [Fintype N] [Fintype I] [Fintype J]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hSym : IsSymmetricGrid P) (hDA : IsDayAheadPowerBalanced P S)
    (hRT : IsRealTimeBalanced P S) (ξ : Ξ) (t : Fin T) :
    (∑ i : I, (P.avail i ξ t * S.p i t + S.rUp i ξ t - S.rDn i ξ t)) +
      (∑ j : J, (P.windRealization j ξ t - S.wSpill j ξ t)) =
      ∑ n : N, (P.demand n t - S.lShed n ξ t) := by
  classical
  have hSum : (∑ n : N, ((∑ i ∈ convUnitsAtBus P.genBus n,
      (P.avail i ξ t * S.p i t + S.rUp i ξ t - S.rDn i ξ t)) +
      (∑ j ∈ windUnitsAtBus P.windBus n, (P.windRealization j ξ t - S.wSpill j ξ t)) -
      (P.demand n t - S.lShed n ξ t) -
      (∑ m ∈ outNeighbors P.lines n, P.susceptance n m * (S.deltaRT n ξ t - S.deltaRT m ξ t)))) =
      0 :=
    Finset.sum_eq_zero fun n _ ↦ realTime_nodal_power_balance hDA hRT n ξ t
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hSum
  have hConv : (∑ n : N, ∑ i ∈ convUnitsAtBus P.genBus n,
        (P.avail i ξ t * S.p i t + S.rUp i ξ t - S.rDn i ξ t)) =
      ∑ i : I, (P.avail i ξ t * S.p i t + S.rUp i ξ t - S.rDn i ξ t) := by
    rw [← sum_bus_fiber_eq_univ P.genBus
      (fun i ↦ P.avail i ξ t * S.p i t + S.rUp i ξ t - S.rDn i ξ t)]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr ?_ fun i _ ↦ rfl
    ext i; simp [mem_convUnitsAtBus]
  have hWind : (∑ n : N, ∑ j ∈ windUnitsAtBus P.windBus n,
        (P.windRealization j ξ t - S.wSpill j ξ t)) =
      ∑ j : J, (P.windRealization j ξ t - S.wSpill j ξ t) := by
    rw [← sum_bus_fiber_eq_univ P.windBus (fun j ↦ P.windRealization j ξ t - S.wSpill j ξ t)]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr ?_ fun j _ ↦ rfl
    ext j; simp [mem_windUnitsAtBus]
  have hFlow := sum_branch_flows_eq_zero hSym (fun n ↦ S.deltaRT n ξ t)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hConv hWind ⊢
  linarith [hSum, hConv, hWind, hFlow]

/-- Uniform per-period voltage-angle translation shifting `deltaDA n t ↦ deltaDA n t + cDA t` and
`deltaRT n ξ t ↦ deltaRT n ξ t + cRT ξ t`. -/
def angleShiftSchedule (S : StochUCSchedule N I J Ξ T)
    (cDA : Fin T → ℝ) (cRT : Ξ → Fin T → ℝ) : StochUCSchedule N I J Ξ T :=
  { S with
    deltaDA := fun n t ↦ S.deltaDA n t + cDA t
    deltaRT := fun n ξ t ↦ S.deltaRT n ξ t + cRT ξ t }

@[simp, grind =] lemma angleShiftSchedule_deltaDA (S : StochUCSchedule N I J Ξ T)
    (cDA : Fin T → ℝ) (cRT : Ξ → Fin T → ℝ) (n : N) (t : Fin T) :
    (angleShiftSchedule S cDA cRT).deltaDA n t = S.deltaDA n t + cDA t := rfl

@[simp, grind =] lemma angleShiftSchedule_deltaRT (S : StochUCSchedule N I J Ξ T)
    (cDA : Fin T → ℝ) (cRT : Ξ → Fin T → ℝ) (n : N) (ξ : Ξ) (t : Fin T) :
    (angleShiftSchedule S cDA cRT).deltaRT n ξ t = S.deltaRT n ξ t + cRT ξ t := rfl

/-- Uniform per-period voltage-angle shifts leave the expected system cost unchanged. -/
theorem ucExpectedCost_angleShiftSchedule [Fintype N] [Fintype I] [Fintype Ξ]
    (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T)
    (cDA : Fin T → ℝ) (cRT : Ξ → Fin T → ℝ) :
    ucExpectedCost P (angleShiftSchedule S cDA cRT) = ucExpectedCost P S := rfl

/-- Uniform per-period voltage-angle shifts preserve day-ahead power balance, day-ahead line flows,
real-time balancing, and real-time line flows. -/
theorem angleShiftSchedule_preserves_network [Fintype N] [Fintype I] [Fintype J]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (cDA : Fin T → ℝ) (cRT : Ξ → Fin T → ℝ) :
    (IsDayAheadPowerBalanced P S → IsDayAheadPowerBalanced P (angleShiftSchedule S cDA cRT)) ∧
      (IsDayAheadFlowBounded P S → IsDayAheadFlowBounded P (angleShiftSchedule S cDA cRT)) ∧
      (IsRealTimeBalanced P S → IsRealTimeBalanced P (angleShiftSchedule S cDA cRT)) ∧
      (IsRealTimeFlowBounded P S → IsRealTimeFlowBounded P (angleShiftSchedule S cDA cRT)) := by
  refine ⟨fun h n t ↦ ?_, fun h e he t ↦ ?_, fun h n ξ t ↦ ?_, fun h e he ξ t ↦ ?_⟩
  · simpa [angleShiftSchedule] using h n t
  · simpa [angleShiftSchedule] using h e he t
  · have hrt := h n ξ t
    have hd : (∑ m ∈ outNeighbors P.lines n, P.susceptance n m *
        ((angleShiftSchedule S cDA cRT).deltaDA n t -
          (angleShiftSchedule S cDA cRT).deltaRT n ξ t -
          (angleShiftSchedule S cDA cRT).deltaDA m t +
          (angleShiftSchedule S cDA cRT).deltaRT m ξ t)) =
        ∑ m ∈ outNeighbors P.lines n, P.susceptance n m *
          (S.deltaDA n t - S.deltaRT n ξ t - S.deltaDA m t + S.deltaRT m ξ t) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [angleShiftSchedule_deltaDA, angleShiftSchedule_deltaRT]
      ring
    change (∑ i ∈ convUnitsAtBus P.genBus n,
        (S.rUp i ξ t - S.rDn i ξ t - S.p i t * (1 - P.avail i ξ t))) +
      (∑ m ∈ outNeighbors P.lines n, P.susceptance n m *
        ((angleShiftSchedule S cDA cRT).deltaDA n t -
          (angleShiftSchedule S cDA cRT).deltaRT n ξ t -
          (angleShiftSchedule S cDA cRT).deltaDA m t +
          (angleShiftSchedule S cDA cRT).deltaRT m ξ t)) +
      (∑ j ∈ windUnitsAtBus P.windBus n,
        (P.windRealization j ξ t - S.w j t - S.wSpill j ξ t)) + S.lShed n ξ t = 0
    rw [hd]
    exact hrt
  · simpa [angleShiftSchedule] using h e he ξ t

/-- Uniform per-period voltage-angle shifts preserve full stochastic UC feasibility whenever the
shifted day-ahead angles remain nonnegative. -/
theorem isStochUCFeasible_angleShiftSchedule [Fintype N] [Fintype I] [Fintype J]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    {cDA : Fin T → ℝ} {cRT : Ξ → Fin T → ℝ}
    (hS : IsStochUCFeasible P S) (hNonneg : ∀ n t, 0 ≤ S.deltaDA n t + cDA t) :
    IsStochUCFeasible P (angleShiftSchedule S cDA cRT) := by
  have hNet := angleShiftSchedule_preserves_network (P := P) (S := S) cDA cRT
  rcases hS with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, hFreq⟩
  refine ⟨⟨hNet.1 h1, hNet.2.1 h2, h3, h4, h5, hNet.2.2.1 h6, h7, h8, hNet.2.2.2 h9,
    h10, h11, ?_⟩, hFreq⟩
  unfold IsVarDomainValid at h12 ⊢
  rcases h12 with ⟨hp, hw, _, hk, hr, hl, hws, hf, hbin⟩
  exact ⟨hp, hw, hNonneg, hk, hr, hl, hws, hf, hbin⟩

/-- On any finite nonempty bus set `[Nonempty N]`, an arbitrary real-valued day-ahead angle
trajectory can be uniformly shifted per period to become nonnegative at every bus while preserving
day-ahead balance, flow limits, real-time balance, real-time flows, and expected cost. -/
theorem exists_nonneg_deltaDA_shift [Fintype N] [Nonempty N] [Fintype I] [Fintype J] [Fintype Ξ]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (h1 : IsDayAheadPowerBalanced P S) (h2 : IsDayAheadFlowBounded P S)
    (h3 : IsRealTimeBalanced P S) (h4 : IsRealTimeFlowBounded P S) :
    ∃ cDA : Fin T → ℝ,
      let S' := angleShiftSchedule S cDA 0
      (∀ n t, 0 ≤ S'.deltaDA n t) ∧
      IsDayAheadPowerBalanced P S' ∧ IsDayAheadFlowBounded P S' ∧
      IsRealTimeBalanced P S' ∧ IsRealTimeFlowBounded P S' ∧
      ucExpectedCost P S' = ucExpectedCost P S := by
  classical
  let cDA : Fin T → ℝ := fun t ↦ -(Finset.univ.inf' Finset.univ_nonempty fun n : N ↦ S.deltaDA n t)
  refine ⟨cDA, ?_⟩
  have hNonneg : ∀ n t, 0 ≤ (angleShiftSchedule S cDA 0).deltaDA n t := fun n t ↦ by
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun n' : N ↦ S.deltaDA n' t) ≤
        S.deltaDA n t :=
      Finset.inf'_le (f := fun n' : N ↦ S.deltaDA n' t) (Finset.mem_univ n)
    change 0 ≤ S.deltaDA n t + cDA t
    dsimp [cDA]
    linarith
  have hNet := angleShiftSchedule_preserves_network (P := P) (S := S) cDA 0
  exact ⟨hNonneg, hNet.1 h1, hNet.2.1 h2, hNet.2.2.1 h3, hNet.2.2.2 h4,
    ucExpectedCost_angleShiftSchedule P S cDA 0⟩

end PowerBalanceAndAngleShift

/-! ### 7. Outaged Generator Zero-Injection and Strict `fSys < rSys` Bound -/

section OutageAndFreqBounds

variable {N I J Ξ : Type*} {T : ℕ}

/-- Any generator `i` experiencing an outage (`P.avail i ξ t = 0`) provides zero upward reserve,
zero downward reserve, zero inertial gain `k_{iξt}`, and zero net real-time active power
injection. -/
theorem outaged_unit_zero_reserves_and_kGain [Fintype I]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T}
    (hRes : IsDispatchReserveBounded P S) (hFreq : IsFreqParamDefined P S)
    (hDom : IsVarDomainValid S) {i : I} {ξ : Ξ} {t : Fin T} (hOut : P.avail i ξ t = 0) :
    S.rUp i ξ t = 0 ∧ S.rDn i ξ t = 0 ∧ S.kGain i ξ t = 0 ∧
      P.avail i ξ t * S.p i t + S.rUp i ξ t - S.rDn i ξ t = 0 := by
  have hrUp_le : S.rUp i ξ t ≤ 0 := by simpa [hOut] using hRes.2.2.1 i ξ t
  have hrDn_le : S.rDn i ξ t ≤ 0 := by simpa [hOut] using hRes.2.2.2 i ξ t
  have hrUp_eq : S.rUp i ξ t = 0 := le_antisymm hrUp_le (hDom.2.2.2.2.1 i ξ t).1
  have hrDn_eq : S.rDn i ξ t = 0 := le_antisymm hrDn_le (hDom.2.2.2.2.1 i ξ t).2
  have hk_eq : S.kGain i ξ t = 0 := by simpa [hOut] using hFreq.1 i ξ t
  refine ⟨hrUp_eq, hrDn_eq, hk_eq, ?_⟩
  rw [hOut, zero_mul, hrUp_eq, hrDn_eq]
  ring

/-- Strict inequality `S.fSys ξ t < S.rSys ξ t` whenever `totalSysCap P > 0`, unit gains and
droops are physically positive, every high-pressure turbine fraction satisfies `hpFraction i < 1`,
and at least one unit with positive `P.unitCap i * P.gainFactor i` is online and available. -/
theorem fSys_lt_rSys_of_online [Fintype I] {P : StochUCParams N I J Ξ T}
    {S : StochUCSchedule N I J Ξ T} {ξ : Ξ} {t : Fin T}
    (hFreq : IsFreqParamDefined P S) (hCap : 0 < totalSysCap P)
    (hGainNonneg : ∀ i, 0 ≤ P.unitCap i * P.gainFactor i)
    (hDroopPos : ∀ i, 0 < P.droopConst i) (hHpLt : ∀ i, P.hpFraction i < 1)
    (hAvailNonneg : ∀ i, 0 ≤ S.u i t ∧ 0 ≤ P.avail i ξ t)
    (hOnline : ∃ i, 0 < P.unitCap i * P.gainFactor i ∧ 0 < S.u i t ∧ 0 < P.avail i ξ t) :
    S.fSys ξ t < S.rSys ξ t := by
  rw [hFreq.2.1 ξ t, hFreq.2.2.1 ξ t]
  have hkNonneg : ∀ i, 0 ≤ S.kGain i ξ t := fun i ↦ by
    rw [hFreq.1 i ξ t]
    exact mul_nonneg (mul_nonneg (div_nonneg (hGainNonneg i) hCap.le) (hAvailNonneg i).1)
      (hAvailNonneg i).2
  obtain ⟨i₀, hg₀, hu₀, ha₀⟩ := hOnline
  have hkPos : 0 < S.kGain i₀ ξ t := by
    rw [hFreq.1 i₀ ξ t]
    exact mul_pos (mul_pos (div_pos hg₀ hCap) hu₀) ha₀
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · refine div_le_div_of_nonneg_right ?_ (hDroopPos i).le
    calc P.hpFraction i * S.kGain i ξ t ≤ 1 * S.kGain i ξ t :=
        mul_le_mul_of_nonneg_right (hHpLt i).le (hkNonneg i)
      _ = S.kGain i ξ t := one_mul _
  · refine div_lt_div_of_pos_right ?_ (hDroopPos i₀)
    calc P.hpFraction i₀ * S.kGain i₀ ξ t < 1 * S.kGain i₀ ξ t :=
        mul_lt_mul_of_pos_right (hHpLt i₀) hkPos
      _ = S.kGain i₀ ξ t := one_mul _

end OutageAndFreqBounds

end Papers.arxiv_1904_03030


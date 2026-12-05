module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Krug, Volker Mehrmann, Martin
   Schmidt, "Nonlinear Optimization of District Heating Networks", arXiv:1910.06453 (v2),
   https://arxiv.org/abs/1910.06453v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1910_06453.Discretization

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consumer, Depot, Continuous Control, and Stationary Network Formulation (`arXiv:1910.06453v2`)

This module formalizes the consumer and depot equations, operational variable bounds, continuous
cost objective, full PDE-constrained district heating optimization problem, and stationary
initial-condition problem from Krug, Mehrmann, and Schmidt (`arXiv:1910.06453v2`):

1. **Consumer constraints and mass-flow/temperature tradeoff**: `HasConsumerAt`,
   `Network.HasConsumers`, $\varepsilon$-relaxed return temperatures (`HasRelaxedConsumerAt`,
   `Network.HasRelaxedConsumers`), exact mass-flow demand relation, and strict antitonicity of
   consumer mass flow with respect to inlet temperature.
2. **Depot constraints and stagnation-pressure uniqueness**: `Network.HasDepotAlg`,
   `Network.HasRelaxedDepotAlg`, continuous-time differential ramp bounds (`Network.HasDepotRampOn`)
   bridged to `HasDiscrDepotRampBounds`, and global uniqueness of pressures across any connected
   `Network` once arc pressure differences and depot stagnation pressure are fixed.
3. **Bounds and continuous cost objective**: `Network.HasBoundsAt`, `continuousCost`,
   nonnegativity, constant-profile evaluation, and quadrature error/convergence to `discrCost`.
4. **Full continuous control problem, stationary initial conditions, and thermal conservation**:
   `NetworkDesign`, `NetworkTrajectory`, `NetworkDesign.IsInstantFeasible`,
   `NetworkDesign.IsContinuousFeasible`, `NetworkDesign.IsContinuousOptimal`, `StationarySnapshot`,
   `NetworkDesign.IsStationaryFeasible`, stationary-to-continuous equivalence, global stationary
   thermal conservation and heat-loss inequalities, and a 4-node closed-loop operational witness on
   `simpleLoopNetwork`.

## Main declarations

- `HasConsumerAt`, `Network.HasConsumers`, `HasRelaxedConsumerAt`, `Network.HasRelaxedConsumers`,
  `HasConsumerAt.massFlow_eq_div`, `HasConsumerAt.massFlow_strictAnti_inletTemp`
- `Network.HasDepotAlg`, `Network.HasRelaxedDepotAlg`, `Network.HasDepotRampOn`,
  `Network.HasDepotRampOn.hasDiscrDepotRampBounds`,
  `Network.eq_of_hasPressureContinuity_and_depot_eq`
- `Network.HasBoundsAt`, `continuousCost`, `continuousCost_nonneg`, `continuousCost_const`,
  `abs_continuousCost_sub_discrCost_le`, `tendsto_discrCost_continuousCost`
- `NetworkDesign`, `NetworkTrajectory`, `NetworkDesign.IsInstantFeasible`,
  `NetworkDesign.IsContinuousFeasible`, `NetworkDesign.IsContinuousOptimal`, `StationarySnapshot`,
  `NetworkDesign.IsStationaryFeasible`, `NetworkDesign.isContinuousFeasible_toTrajectory_iff`,
  `Network.nodal_thermal_balance_of_mixing`, `Network.depot_power_eq_consumer_power_add_pipe_loss`,
  `NetworkDesign.IsStationaryFeasible.sum_consumer_power_le_depot_power`,
  `NetworkDesign.IsStationaryFeasible.sum_consumer_power_lt_depot_power`,
  `exists_feasible_operation_simpleLoopNetwork`

## Source correspondence

- `model.tex`: ,
   (lines 433–466); ,
  ,  (lines
  468–520); , ,
  ,  (lines 523–595).
- `optimization-techniques.tex`:
  (lines 374–403).
- `numerical-results.tex`:
  (lines 197–198, 243–267).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_1910_06453

/-! ### 1. Arc Endpoint Helpers and Consumer Constraints -/

section Consumers
variable {V : Type*}

/-- On any network arc `a ∈ N.arcs`, boundary evaluation at the tail `a.1` returns `valStart a`. -/
theorem Network.arcNodeVal_fst_of_mem_arcs (N : Network V) (valStart valEnd : (V × V) → ℝ)
    {a : V × V} (ha : a ∈ N.arcs) : arcNodeVal valStart valEnd a a.1 = valStart a :=
  N.arcNodeVal_of_mem_outEdges valStart valEnd (N.mem_outEdges_iff.mpr ⟨ha, rfl⟩)

/-- On any network arc `a ∈ N.arcs`, boundary evaluation at the head `a.2` returns `valEnd a`. -/
theorem Network.arcNodeVal_snd_of_mem_arcs (N : Network V) (valStart valEnd : (V × V) → ℝ)
    {a : V × V} (ha : a ∈ N.arcs) : arcNodeVal valStart valEnd a a.2 = valEnd a :=
  N.arcNodeVal_of_mem_inEdges valStart valEnd (N.mem_inEdges_iff.mpr ⟨ha, rfl⟩)

/-- Instantaneous consumer constraints at arc $a = (u, v)$: $0 \le v_a$,
$P_a = q_a c_p (T_{a:u} - T_{a:v})$, $T_{a:v} = T_{\mathrm{bf}}$,
$T_{\mathrm{ff}, a}^{\min} \le T_{a:u}$, and $p_{a:v} \le p_{a:u}$. -/
def HasConsumerAt (cp tBf tFfMin powerDemand : ℝ)
    (vel q pStart pEnd tStart tEnd : (V × V) → ℝ) (a : V × V) : Prop :=
  0 ≤ vel a ∧
    powerDemand = q a * cp * (arcNodeVal tStart tEnd a a.1 - arcNodeVal tStart tEnd a a.2) ∧
    arcNodeVal tStart tEnd a a.2 = tBf ∧ tFfMin ≤ arcNodeVal tStart tEnd a a.1 ∧
    arcNodeVal pStart pEnd a a.2 ≤ arcNodeVal pStart pEnd a a.1
/-- Logical characterization of `HasConsumerAt`. -/
@[simp, grind =] theorem hasConsumerAt_iff {cp tBf tFfMin powerDemand : ℝ}
    {vel q pStart pEnd tStart tEnd : (V × V) → ℝ} {a : V × V} :
    HasConsumerAt cp tBf tFfMin powerDemand vel q pStart pEnd tStart tEnd a ↔
      0 ≤ vel a ∧
        powerDemand = q a * cp * (arcNodeVal tStart tEnd a a.1 - arcNodeVal tStart tEnd a a.2) ∧
        arcNodeVal tStart tEnd a a.2 = tBf ∧ tFfMin ≤ arcNodeVal tStart tEnd a a.1 ∧
        arcNodeVal pStart pEnd a a.2 ≤ arcNodeVal pStart pEnd a a.1 := by rfl

/-- Network-wide consumer constraints across all consumer arcs $a \in \mathcal{A}_{\mathrm{c}}$. -/
def Network.HasConsumers (N : Network V) (cp tBf : ℝ)
    (tFfMin powerDemand vel q pStart pEnd tStart tEnd : (V × V) → ℝ) : Prop :=
  ∀ a ∈ N.consumerArcs,
    HasConsumerAt cp tBf (tFfMin a) (powerDemand a) vel q pStart pEnd tStart tEnd a
/-- Logical characterization of `Network.HasConsumers`. -/
@[simp, grind =] theorem Network.hasConsumers_iff {N : Network V} {cp tBf : ℝ}
    {tFfMin powerDemand vel q pStart pEnd tStart tEnd : (V × V) → ℝ} :
    N.HasConsumers cp tBf tFfMin powerDemand vel q pStart pEnd tStart tEnd ↔
      ∀ a ∈ N.consumerArcs,
        HasConsumerAt cp tBf (tFfMin a) (powerDemand a) vel q pStart pEnd tStart tEnd a := by rfl

/-- On any `a ∈ N.consumerArcs`, `HasConsumerAt` simplifies `arcNodeVal` to `Start` and `End`. -/
theorem Network.hasConsumerAt_iff_of_mem_consumerArcs (N : Network V)
    {cp tBf tFfMin powerDemand : ℝ} {vel q pStart pEnd tStart tEnd : (V × V) → ℝ}
    {a : V × V} (ha : a ∈ N.consumerArcs) :
    HasConsumerAt cp tBf tFfMin powerDemand vel q pStart pEnd tStart tEnd a ↔
      0 ≤ vel a ∧ powerDemand = q a * cp * (tStart a - tEnd a) ∧ tEnd a = tBf ∧
        tFfMin ≤ tStart a ∧ pEnd a ≤ pStart a := by
  have harc : a ∈ N.arcs := N.consumerArcs_subset_arcs ha
  rw [hasConsumerAt_iff, N.arcNodeVal_fst_of_mem_arcs tStart tEnd harc,
    N.arcNodeVal_snd_of_mem_arcs tStart tEnd harc,
    N.arcNodeVal_fst_of_mem_arcs pStart pEnd harc, N.arcNodeVal_snd_of_mem_arcs pStart pEnd harc]

/-- Endpoint characterization of `Network.HasConsumers` across `a ∈ N.consumerArcs`. -/
theorem Network.hasConsumers_iff_endpoints (N : Network V) (cp tBf : ℝ)
    (tFfMin powerDemand vel q pStart pEnd tStart tEnd : (V × V) → ℝ) :
    N.HasConsumers cp tBf tFfMin powerDemand vel q pStart pEnd tStart tEnd ↔
      ∀ a ∈ N.consumerArcs, 0 ≤ vel a ∧ powerDemand a = q a * cp * (tStart a - tEnd a) ∧
        tEnd a = tBf ∧ tFfMin a ≤ tStart a ∧ pEnd a ≤ pStart a :=
  forall₂_congr fun _ ha ↦ N.hasConsumerAt_iff_of_mem_consumerArcs ha

/-- Relaxed consumer predicate with $T_{a:v} \in [T_{\mathrm{bf}} - \varepsilon,
T_{\mathrm{bf}} + \varepsilon]$. -/
def HasRelaxedConsumerAt (cp tBf eps tFfMin powerDemand : ℝ)
    (vel q pStart pEnd tStart tEnd : (V × V) → ℝ) (a : V × V) : Prop :=
  0 ≤ vel a ∧
    powerDemand = q a * cp * (arcNodeVal tStart tEnd a a.1 - arcNodeVal tStart tEnd a a.2) ∧
    arcNodeVal tStart tEnd a a.2 ∈ Icc (tBf - eps) (tBf + eps) ∧
    tFfMin ≤ arcNodeVal tStart tEnd a a.1 ∧
    arcNodeVal pStart pEnd a a.2 ≤ arcNodeVal pStart pEnd a a.1
/-- Logical characterization of `HasRelaxedConsumerAt`. -/
@[simp, grind =] theorem hasRelaxedConsumerAt_iff {cp tBf eps tFfMin powerDemand : ℝ}
    {vel q pStart pEnd tStart tEnd : (V × V) → ℝ} {a : V × V} :
    HasRelaxedConsumerAt cp tBf eps tFfMin powerDemand vel q pStart pEnd tStart tEnd a ↔
      0 ≤ vel a ∧
        powerDemand = q a * cp * (arcNodeVal tStart tEnd a a.1 - arcNodeVal tStart tEnd a a.2) ∧
        arcNodeVal tStart tEnd a a.2 ∈ Icc (tBf - eps) (tBf + eps) ∧
        tFfMin ≤ arcNodeVal tStart tEnd a a.1 ∧
        arcNodeVal pStart pEnd a a.2 ≤ arcNodeVal pStart pEnd a a.1 := by rfl

/-- Network-wide $\varepsilon$-relaxed consumer constraints across $\mathcal{A}_{\mathrm{c}}$. -/
def Network.HasRelaxedConsumers (N : Network V) (cp tBf eps : ℝ)
    (tFfMin powerDemand vel q pStart pEnd tStart tEnd : (V × V) → ℝ) : Prop :=
  ∀ a ∈ N.consumerArcs,
    HasRelaxedConsumerAt cp tBf eps (tFfMin a) (powerDemand a) vel q pStart pEnd tStart tEnd a
/-- Logical characterization of `Network.HasRelaxedConsumers`. -/
@[simp, grind =] theorem Network.hasRelaxedConsumers_iff {N : Network V} {cp tBf eps : ℝ}
    {tFfMin powerDemand vel q pStart pEnd tStart tEnd : (V × V) → ℝ} :
    N.HasRelaxedConsumers cp tBf eps tFfMin powerDemand vel q pStart pEnd tStart tEnd ↔
      ∀ a ∈ N.consumerArcs, HasRelaxedConsumerAt cp tBf eps (tFfMin a) (powerDemand a)
        vel q pStart pEnd tStart tEnd a := by rfl

/-- At tolerance $\varepsilon = 0$, `HasRelaxedConsumerAt` reduces to `HasConsumerAt`. -/
theorem hasRelaxedConsumerAt_zero_iff (cp tBf tFfMin powerDemand : ℝ)
    (vel q pStart pEnd tStart tEnd : (V × V) → ℝ) (a : V × V) :
    HasRelaxedConsumerAt cp tBf 0 tFfMin powerDemand vel q pStart pEnd tStart tEnd a ↔
      HasConsumerAt cp tBf tFfMin powerDemand vel q pStart pEnd tStart tEnd a := by simp

/-- At tolerance $\varepsilon = 0$, `Network.HasRelaxedConsumers` reduces to `HasConsumers`. -/
theorem Network.hasRelaxedConsumers_zero_iff (N : Network V) (cp tBf : ℝ)
    (tFfMin powerDemand vel q pStart pEnd tStart tEnd : (V × V) → ℝ) :
    N.HasRelaxedConsumers cp tBf 0 tFfMin powerDemand vel q pStart pEnd tStart tEnd ↔
      N.HasConsumers cp tBf tFfMin powerDemand vel q pStart pEnd tStart tEnd := by simp

/-- Monotonicity of `HasRelaxedConsumerAt` in the return-temperature tolerance. -/
theorem HasRelaxedConsumerAt.mono {cp tBf eps₁ eps₂ tFfMin powerDemand : ℝ}
    {vel q pStart pEnd tStart tEnd : (V × V) → ℝ} {a : V × V} (heps : eps₁ ≤ eps₂)
    (h : HasRelaxedConsumerAt cp tBf eps₁ tFfMin powerDemand vel q pStart pEnd tStart tEnd a) :
    HasRelaxedConsumerAt cp tBf eps₂ tFfMin powerDemand vel q pStart pEnd tStart tEnd a := by
  obtain ⟨hv, hp, ⟨hlo, hhi⟩, ht, hpr⟩ := h
  exact ⟨hv, hp, ⟨by linarith, by linarith⟩, ht, hpr⟩

/-- Monotonicity of `Network.HasRelaxedConsumers` in the return-temperature tolerance `eps`. -/
theorem Network.HasRelaxedConsumers.mono {N : Network V} {cp tBf eps₁ eps₂ : ℝ}
    {tFfMin powerDemand vel q pStart pEnd tStart tEnd : (V × V) → ℝ} (heps : eps₁ ≤ eps₂)
    (h : N.HasRelaxedConsumers cp tBf eps₁ tFfMin powerDemand vel q pStart pEnd tStart tEnd) :
    N.HasRelaxedConsumers cp tBf eps₂ tFfMin powerDemand vel q pStart pEnd tStart tEnd :=
  fun a ha ↦ (h a ha).mono heps

/-- Exact consumer satisfaction implies $\varepsilon$-relaxed consumer satisfaction (`0 ≤ eps`). -/
theorem Network.HasConsumers.toRelaxed {N : Network V} {cp tBf eps : ℝ}
    {tFfMin powerDemand vel q pStart pEnd tStart tEnd : (V × V) → ℝ} (heps : 0 ≤ eps)
    (h : N.HasConsumers cp tBf tFfMin powerDemand vel q pStart pEnd tStart tEnd) :
    N.HasRelaxedConsumers cp tBf eps tFfMin powerDemand vel q pStart pEnd tStart tEnd :=
  ((N.hasRelaxedConsumers_zero_iff cp tBf tFfMin powerDemand vel q pStart pEnd tStart tEnd).mpr
    h).mono heps

/-- **Consumer mass-flow and inlet-temperature law**: on `a ∈ N.consumerArcs` with `0 < cp`,
`tBf < tFfMin`, and `0 < powerDemand`, one has `0 < tStart a - tBf`, `0 < q a`, and
`q a = powerDemand / (cp * (tStart a - tBf))`. -/
theorem HasConsumerAt.massFlow_eq_div {N : Network V} {cp tBf tFfMin powerDemand : ℝ}
    {vel q pStart pEnd tStart tEnd : (V × V) → ℝ} {a : V × V}
    (hc : HasConsumerAt cp tBf tFfMin powerDemand vel q pStart pEnd tStart tEnd a)
    (ha : a ∈ N.consumerArcs) (hcp : 0 < cp) (ht : tBf < tFfMin) (hP : 0 < powerDemand) :
    0 < tStart a - tBf ∧ 0 < q a ∧ q a = powerDemand / (cp * (tStart a - tBf)) := by
  obtain ⟨_, hpow, htEnd, htStart, _⟩ := (N.hasConsumerAt_iff_of_mem_consumerArcs ha).mp hc
  rw [htEnd] at hpow
  have hdt : 0 < tStart a - tBf := by linarith
  have hden : 0 < cp * (tStart a - tBf) := mul_pos hcp hdt
  have hq_eq : q a = powerDemand / (cp * (tStart a - tBf)) := by rw [eq_div_iff hden.ne']; linarith
  exact ⟨hdt, hq_eq ▸ div_pos hP hden, hq_eq⟩

/-- **Strict antitonicity of consumer mass flow in inlet temperature**: for fixed `0 < powerDemand`
and `0 < cp` on `a ∈ N.consumerArcs` with `tBf < tFfMin₁`, higher inlet temperature
`tStart₁ a < tStart₂ a` strictly reduces required mass flow `q₂ a < q₁ a`. -/
theorem HasConsumerAt.massFlow_strictAnti_inletTemp {N : Network V}
    {cp tBf tFfMin₁ tFfMin₂ powerDemand : ℝ}
    {vel₁ q₁ pStart₁ pEnd₁ tStart₁ tEnd₁ vel₂ q₂ pStart₂ pEnd₂ tStart₂ tEnd₂ : (V × V) → ℝ}
    {a : V × V}
    (hc₁ : HasConsumerAt cp tBf tFfMin₁ powerDemand vel₁ q₁ pStart₁ pEnd₁ tStart₁ tEnd₁ a)
    (hc₂ : HasConsumerAt cp tBf tFfMin₂ powerDemand vel₂ q₂ pStart₂ pEnd₂ tStart₂ tEnd₂ a)
    (ha : a ∈ N.consumerArcs) (hcp : 0 < cp) (ht₁ : tBf < tFfMin₁) (hP : 0 < powerDemand)
    (hlt : tStart₁ a < tStart₂ a) : q₂ a < q₁ a := by
  obtain ⟨hdt₁, _, hq₁⟩ := hc₁.massFlow_eq_div ha hcp ht₁ hP
  obtain ⟨_, hpow₂, htEnd₂, _, _⟩ := (N.hasConsumerAt_iff_of_mem_consumerArcs ha).mp hc₂
  rw [htEnd₂] at hpow₂
  have hden₂ : 0 < cp * (tStart₂ a - tBf) := mul_pos hcp (by linarith)
  have hq₂ : q₂ a = powerDemand / (cp * (tStart₂ a - tBf)) := by rw [eq_div_iff hden₂.ne']; linarith
  rw [hq₁, hq₂]
  exact div_lt_div_of_pos_left hP (mul_pos hcp hdt₁) (mul_lt_mul_of_pos_left (by linarith) hcp)

end Consumers

/-! ### 2. Depot Constraints and Stagnation-Pressure Uniqueness -/

section Depot
variable {V : Type*}

/-- Instantaneous algebraic depot equations on $a_{\mathrm{d}} = (u, v)$ with positive density
`0 < rho`: nonnegative velocity, stagnation pressure $p_u = p_{\mathrm{stag}}$, pumping power, and
thermal power production. -/
def Network.HasDepotAlg (N : Network V) (rho cp pStag : ℝ)
    (vel q pStart pEnd tStart tEnd : (V × V) → ℝ) (pNode : V → ℝ) (pWaste pGas pPress : ℝ) : Prop :=
  0 < rho ∧ 0 ≤ vel N.depotArc ∧ pNode N.depotArc.1 = pStag ∧
    pPress = (q N.depotArc / rho) *
      (arcNodeVal pStart pEnd N.depotArc N.depotArc.2 -
        arcNodeVal pStart pEnd N.depotArc N.depotArc.1) ∧
    pWaste + pGas = q N.depotArc * cp *
      (arcNodeVal tStart tEnd N.depotArc N.depotArc.2 -
        arcNodeVal tStart tEnd N.depotArc N.depotArc.1)
/-- Logical characterization of `Network.HasDepotAlg`. -/
@[simp, grind =] theorem Network.hasDepotAlg_iff {N : Network V} {rho cp pStag : ℝ}
    {vel q pStart pEnd tStart tEnd : (V × V) → ℝ} {pNode : V → ℝ} {pWaste pGas pPress : ℝ} :
    N.HasDepotAlg rho cp pStag vel q pStart pEnd tStart tEnd pNode pWaste pGas pPress ↔
      0 < rho ∧ 0 ≤ vel N.depotArc ∧ pNode N.depotArc.1 = pStag ∧
        pPress = (q N.depotArc / rho) *
          (arcNodeVal pStart pEnd N.depotArc N.depotArc.2 -
            arcNodeVal pStart pEnd N.depotArc N.depotArc.1) ∧
        pWaste + pGas = q N.depotArc * cp *
          (arcNodeVal tStart tEnd N.depotArc N.depotArc.2 -
            arcNodeVal tStart tEnd N.depotArc N.depotArc.1) := by rfl

/-- Endpoint characterization of `Network.HasDepotAlg` via `Start` and `End` on `N.depotArc`. -/
theorem Network.hasDepotAlg_iff_endpoints (N : Network V) (rho cp pStag : ℝ)
    (vel q pStart pEnd tStart tEnd : (V × V) → ℝ) (pNode : V → ℝ) (pWaste pGas pPress : ℝ) :
    N.HasDepotAlg rho cp pStag vel q pStart pEnd tStart tEnd pNode pWaste pGas pPress ↔
      0 < rho ∧ 0 ≤ vel N.depotArc ∧ pNode N.depotArc.1 = pStag ∧
        pPress = (q N.depotArc / rho) * (pEnd N.depotArc - pStart N.depotArc) ∧
        pWaste + pGas = q N.depotArc * cp * (tEnd N.depotArc - tStart N.depotArc) := by
  have hd : N.depotArc ∈ N.arcs := N.depotArc_mem_arcs
  rw [Network.hasDepotAlg_iff, N.arcNodeVal_fst_of_mem_arcs pStart pEnd hd,
    N.arcNodeVal_snd_of_mem_arcs pStart pEnd hd,
    N.arcNodeVal_fst_of_mem_arcs tStart tEnd hd, N.arcNodeVal_snd_of_mem_arcs tStart tEnd hd]

/-- Relaxed algebraic depot predicate with positive density `0 < rho` allowing
$p_{a_{\mathrm{d}, 1}} \in [p_{\mathrm{stag}} - \varepsilon, p_{\mathrm{stag}} + \varepsilon]$. -/
def Network.HasRelaxedDepotAlg (N : Network V) (rho cp pStag eps : ℝ)
    (vel q pStart pEnd tStart tEnd : (V × V) → ℝ) (pNode : V → ℝ) (pWaste pGas pPress : ℝ) : Prop :=
  0 < rho ∧ 0 ≤ vel N.depotArc ∧ pNode N.depotArc.1 ∈ Icc (pStag - eps) (pStag + eps) ∧
    pPress = (q N.depotArc / rho) *
      (arcNodeVal pStart pEnd N.depotArc N.depotArc.2 -
        arcNodeVal pStart pEnd N.depotArc N.depotArc.1) ∧
    pWaste + pGas = q N.depotArc * cp *
      (arcNodeVal tStart tEnd N.depotArc N.depotArc.2 -
        arcNodeVal tStart tEnd N.depotArc N.depotArc.1)
/-- Logical characterization of `Network.HasRelaxedDepotAlg`. -/
@[simp, grind =] theorem Network.hasRelaxedDepotAlg_iff {N : Network V} {rho cp pStag eps : ℝ}
    {vel q pStart pEnd tStart tEnd : (V × V) → ℝ} {pNode : V → ℝ} {pWaste pGas pPress : ℝ} :
    N.HasRelaxedDepotAlg rho cp pStag eps vel q pStart pEnd tStart tEnd pNode pWaste pGas pPress ↔
      0 < rho ∧ 0 ≤ vel N.depotArc ∧ pNode N.depotArc.1 ∈ Icc (pStag - eps) (pStag + eps) ∧
        pPress = (q N.depotArc / rho) *
          (arcNodeVal pStart pEnd N.depotArc N.depotArc.2 -
            arcNodeVal pStart pEnd N.depotArc N.depotArc.1) ∧
        pWaste + pGas = q N.depotArc * cp *
          (arcNodeVal tStart tEnd N.depotArc N.depotArc.2 -
            arcNodeVal tStart tEnd N.depotArc N.depotArc.1) := by rfl

/-- At tolerance $\varepsilon = 0$, `Network.HasRelaxedDepotAlg` reduces to `HasDepotAlg`. -/
theorem Network.hasRelaxedDepotAlg_zero_iff (N : Network V) (rho cp pStag : ℝ)
    (vel q pStart pEnd tStart tEnd : (V × V) → ℝ) (pNode : V → ℝ) (pWaste pGas pPress : ℝ) :
    N.HasRelaxedDepotAlg rho cp pStag 0 vel q pStart pEnd tStart tEnd pNode pWaste pGas pPress ↔
      N.HasDepotAlg rho cp pStag vel q pStart pEnd tStart tEnd pNode pWaste pGas pPress := by simp

/-- Monotonicity of `Network.HasRelaxedDepotAlg` in the stagnation-pressure tolerance `eps`. -/
theorem Network.HasRelaxedDepotAlg.mono {N : Network V} {rho cp pStag eps₁ eps₂ : ℝ}
    {vel q pStart pEnd tStart tEnd : (V × V) → ℝ} {pNode : V → ℝ}
    {pWaste pGas pPress : ℝ} (heps : eps₁ ≤ eps₂)
    (h : N.HasRelaxedDepotAlg rho cp pStag eps₁ vel q pStart pEnd tStart tEnd
      pNode pWaste pGas pPress) :
    N.HasRelaxedDepotAlg rho cp pStag eps₂ vel q pStart pEnd tStart tEnd
      pNode pWaste pGas pPress := by
  obtain ⟨hrho, hv, ⟨hlo, hhi⟩, hp, hth⟩ := h
  exact ⟨hrho, hv, ⟨by linarith, by linarith⟩, hp, hth⟩

/-- Continuous-time depot differential ramp bounds on positive horizon $[0, t_{\mathrm{end}}]$,
bounding $|\partial_t P_{\mathrm{w}}(t)| \le \xi_P$ and
$|\partial_t T_{a_{\mathrm{d}}:v}(t)| \le \xi_T$. -/
def Network.HasDepotRampOn (N : Network V) (tEnd xiP xiT : ℝ)
    (pWaste : ℝ → ℝ) (tStart tEndVal : (V × V) → ℝ → ℝ) : Prop :=
  0 < tEnd ∧ ∀ t ∈ Icc 0 tEnd, (DifferentiableAt ℝ pWaste t ∧ |deriv pWaste t| ≤ xiP) ∧
    (DifferentiableAt ℝ (fun τ ↦ arcNodeVal (fun a ↦ tStart a τ) (fun a ↦ tEndVal a τ)
        N.depotArc N.depotArc.2) t ∧
      |deriv (fun τ ↦ arcNodeVal (fun a ↦ tStart a τ) (fun a ↦ tEndVal a τ)
        N.depotArc N.depotArc.2) t| ≤ xiT)
/-- Logical characterization of `Network.HasDepotRampOn`. -/
@[simp, grind =] theorem Network.hasDepotRampOn_iff {N : Network V} {tEnd xiP xiT : ℝ}
    {pWaste : ℝ → ℝ} {tStart tEndVal : (V × V) → ℝ → ℝ} :
    N.HasDepotRampOn tEnd xiP xiT pWaste tStart tEndVal ↔
      0 < tEnd ∧ ∀ t ∈ Icc 0 tEnd, (DifferentiableAt ℝ pWaste t ∧ |deriv pWaste t| ≤ xiP) ∧
        (DifferentiableAt ℝ (fun τ ↦ arcNodeVal (fun a ↦ tStart a τ) (fun a ↦ tEndVal a τ)
            N.depotArc N.depotArc.2) t ∧
          |deriv (fun τ ↦ arcNodeVal (fun a ↦ tStart a τ) (fun a ↦ tEndVal a τ)
            N.depotArc N.depotArc.2) t| ≤ xiT) := by rfl

/-- Simplification of `Network.HasDepotRampOn` in terms of `tEndVal N.depotArc`. -/
theorem Network.hasDepotRampOn_iff_tEnd (N : Network V) (tEnd xiP xiT : ℝ)
    (pWaste : ℝ → ℝ) (tStart tEndVal : (V × V) → ℝ → ℝ) :
    N.HasDepotRampOn tEnd xiP xiT pWaste tStart tEndVal ↔
      0 < tEnd ∧ ∀ t ∈ Icc 0 tEnd, (DifferentiableAt ℝ pWaste t ∧ |deriv pWaste t| ≤ xiP) ∧
        (DifferentiableAt ℝ (tEndVal N.depotArc) t ∧ |deriv (tEndVal N.depotArc) t| ≤ xiT) := by
  have hout : (fun τ ↦ arcNodeVal (fun a ↦ tStart a τ) (fun a ↦ tEndVal a τ)
      N.depotArc N.depotArc.2) = tEndVal N.depotArc :=
    funext fun _ ↦ N.arcNodeVal_snd_of_mem_arcs _ _ N.depotArc_mem_arcs
  rw [Network.hasDepotRampOn_iff, hout]

/-- **Grid-sampling consistency of `Network.HasDepotRampOn`**: for `0 < tEnd` and `0 < nSteps`,
sampling at `timeNode tEnd nSteps` satisfies `HasDiscrDepotRampBounds`. -/
theorem Network.HasDepotRampOn.hasDiscrDepotRampBounds {N : Network V} {tEnd xiP xiT : ℝ}
    {pWaste : ℝ → ℝ} {tStart tEndVal : (V × V) → ℝ → ℝ}
    (hramp : N.HasDepotRampOn tEnd xiP xiT pWaste tStart tEndVal)
    (htEnd : 0 < tEnd) {nSteps : ℕ} (hn : 0 < nSteps) :
    HasDiscrDepotRampBounds tEnd nSteps xiP xiT (fun i ↦ pWaste (timeNode tEnd nSteps i))
      (fun i ↦ arcNodeVal (fun a ↦ tStart a (timeNode tEnd nSteps i))
        (fun a ↦ tEndVal a (timeNode tEnd nSteps i)) N.depotArc N.depotArc.2) :=
  hasDiscrDepotRampBounds_iff.mpr
    ⟨hasDiscrRampBound_timeNode_of_abs_deriv_le htEnd hn fun t ht ↦ (hramp.2 t ht).1,
      hasDiscrRampBound_timeNode_of_abs_deriv_le htEnd hn
        (g := fun τ ↦ arcNodeVal (fun a ↦ tStart a τ) (fun a ↦ tEndVal a τ)
          N.depotArc N.depotArc.2) fun t ht ↦ (hramp.2 t ht).2⟩

/-- **Stagnation-pressure uniqueness across connected networks**: if `(pNode₁, pStart₁, pEnd₁)` and
`(pNode₂, pStart₂, pEnd₂)` both satisfy `N.HasPressureContinuity`, have equal pressure differences
`pEnd a - pStart a` on all `a ∈ N.arcs`, and agree at `N.depotArc.1`, then they agree on all
`u ∈ N.nodes` and at both endpoints of all `a ∈ N.arcs`. -/
theorem Network.eq_of_hasPressureContinuity_and_depot_eq (N : Network V)
    {pNode₁ pNode₂ : V → ℝ} {pStart₁ pEnd₁ pStart₂ pEnd₂ : (V × V) → ℝ}
    (hcont₁ : N.HasPressureContinuity pNode₁ pStart₁ pEnd₁)
    (hcont₂ : N.HasPressureContinuity pNode₂ pStart₂ pEnd₂)
    (hdiff : ∀ a ∈ N.arcs, pEnd₁ a - pStart₁ a = pEnd₂ a - pStart₂ a)
    (hstag : pNode₁ N.depotArc.1 = pNode₂ N.depotArc.1) :
    (∀ u ∈ N.nodes, pNode₁ u = pNode₂ u) ∧
      (∀ a ∈ N.arcs, pStart₁ a = pStart₂ a ∧ pEnd₁ a = pEnd₂ a) := by
  have harc₁ := (N.hasPressureContinuity_iff_forall_arcs pNode₁ pStart₁ pEnd₁).mp hcont₁
  have harc₂ := (N.hasPressureContinuity_iff_forall_arcs pNode₂ pStart₂ pEnd₂).mp hcont₂
  have heq_arc : ∀ {a : V × V}, a ∈ N.arcs → (pNode₁ a.1 = pNode₂ a.1 ↔ pNode₁ a.2 = pNode₂ a.2) :=
    fun {a} ha ↦ by
      have hd := hdiff a ha
      rw [(harc₁ a ha).1, (harc₁ a ha).2, (harc₂ a ha).1, (harc₂ a ha).2] at hd
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hwalk : ∀ {x y : V}, N.toDigraph.toSimpleGraphInclusive.Walk x y →
      pNode₁ x = pNode₂ x → pNode₁ y = pNode₂ y := by
    intro x y w hx; induction w with
    | nil => exact hx
    | @cons u v _ hadj _ ih =>
      have hor : (u, v) ∈ N.arcs ∨ (v, u) ∈ N.arcs := by
        simpa only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
          Network.toDigraph_adj] using hadj.2
      exact ih (hor.elim (fun huv ↦ (heq_arc huv).mp hx) (fun hvu ↦ (heq_arc hvu).mpr hx))
  have hnodes : ∀ u ∈ N.nodes, pNode₁ u = pNode₂ u := fun u hu ↦
    let ⟨w⟩ := N.reachable_toDigraph (N.backwardNodes_subset_nodes N.depotArc_endpoints.1) hu
    hwalk w hstag
  refine ⟨hnodes, fun a ha ↦ ?_⟩
  obtain ⟨ha1, ha2, _⟩ := N.mem_arcs_endpoints ha
  rw [(harc₁ a ha).1, (harc₁ a ha).2, (harc₂ a ha).1, (harc₂ a ha).2,
    hnodes a.1 ha1, hnodes a.2 ha2]
  exact ⟨rfl, rfl⟩

end Depot

/-! ### 3. Variable Bounds and Continuous Operational Cost Objective -/

section BoundsAndCost
variable {V : Type*}

/-- Instantaneous box bounds on nodal pressures, nodal temperatures ($u \in \mathcal{V}$), and
depot powers $P_{\mathrm{w}}, P_{\mathrm{g}}, P_{\mathrm{p}}$. -/
def Network.HasBoundsAt (N : Network V)
    (pLo pHi tLo tHi : V → ℝ) (pWasteMax pGasMax pPressMax : ℝ)
    (pNode tNode : V → ℝ) (pWaste pGas pPress : ℝ) : Prop :=
  (∀ u ∈ N.nodes, pNode u ∈ Icc (pLo u) (pHi u) ∧ tNode u ∈ Icc (tLo u) (tHi u)) ∧
    pWaste ∈ Icc 0 pWasteMax ∧ pGas ∈ Icc 0 pGasMax ∧ pPress ∈ Icc 0 pPressMax
/-- Logical characterization of `Network.HasBoundsAt`. -/
@[simp, grind =] theorem Network.hasBoundsAt_iff {N : Network V}
    {pLo pHi tLo tHi : V → ℝ} {pWasteMax pGasMax pPressMax : ℝ}
    {pNode tNode : V → ℝ} {pWaste pGas pPress : ℝ} :
    N.HasBoundsAt pLo pHi tLo tHi pWasteMax pGasMax pPressMax pNode tNode pWaste pGas pPress ↔
      (∀ u ∈ N.nodes, pNode u ∈ Icc (pLo u) (pHi u) ∧ tNode u ∈ Icc (tLo u) (tHi u)) ∧
        pWaste ∈ Icc 0 pWasteMax ∧ pGas ∈ Icc 0 pGasMax ∧ pPress ∈ Icc 0 pPressMax := by rfl

/-- Continuous-time district heating operational cost objective
$\int_0^{t_{\mathrm{end}}} (\omega_{\mathrm{w}} P_{\mathrm{w}}(\tau) +
\omega_{\mathrm{g}} P_{\mathrm{g}}(\tau) +
\omega_{\mathrm{p}} P_{\mathrm{p}}(\tau)) \, \mathrm{d}\tau$. -/
noncomputable def continuousCost (tEnd ωw ωg ωp : ℝ) (pWaste pGas pPress : ℝ → ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..tEnd, (ωw * pWaste τ + ωg * pGas τ + ωp * pPress τ)
/-- Definitional unfolding of `continuousCost`. -/
lemma continuousCost_def (tEnd ωw ωg ωp : ℝ) (pWaste pGas pPress : ℝ → ℝ) :
    continuousCost tEnd ωw ωg ωp pWaste pGas pPress =
      ∫ τ in (0 : ℝ)..tEnd, (ωw * pWaste τ + ωg * pGas τ + ωp * pPress τ) := by rfl

/-- Over a zero-length horizon, `continuousCost` vanishes. -/
@[simp, grind =] theorem continuousCost_zero_horizon (ωw ωg ωp : ℝ) (pWaste pGas pPress : ℝ → ℝ) :
    continuousCost 0 ωw ωg ωp pWaste pGas pPress = 0 := by simp [continuousCost_def]

/-- Evaluation of `continuousCost` on constant power controls over $[0, t_{\mathrm{end}}]$. -/
@[simp] theorem continuousCost_const (tEnd ωw ωg ωp pw pg pp : ℝ) :
    continuousCost tEnd ωw ωg ωp (fun _ ↦ pw) (fun _ ↦ pg) (fun _ ↦ pp) =
      tEnd * (ωw * pw + ωg * pg + ωp * pp) := by
  rw [continuousCost_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Nonnegativity of `continuousCost` under `0 ≤ tEnd`, nonnegative cost coefficients, interval
integrability of `pWaste`, `pGas`, and `pPress` on `0..tEnd`, and nonnegative depot powers across
`[0, tEnd]`. -/
theorem continuousCost_nonneg {tEnd ωw ωg ωp : ℝ} {pWaste pGas pPress : ℝ → ℝ}
    (htEnd : 0 ≤ tEnd) (hωw : 0 ≤ ωw) (hωg : 0 ≤ ωg) (hωp : 0 ≤ ωp)
    (hiw : IntervalIntegrable pWaste volume 0 tEnd)
    (hig : IntervalIntegrable pGas volume 0 tEnd)
    (hip : IntervalIntegrable pPress volume 0 tEnd)
    (hp : ∀ τ ∈ Icc 0 tEnd, 0 ≤ pWaste τ ∧ 0 ≤ pGas τ ∧ 0 ≤ pPress τ) :
    0 ≤ continuousCost tEnd ωw ωg ωp pWaste pGas pPress := by
  have hint := ((hiw.const_mul ωw).add (hig.const_mul ωg)).add (hip.const_mul ωp)
  have h := intervalIntegral.integral_mono_on (f := fun _ ↦ (0 : ℝ)) htEnd
    intervalIntegrable_const hint fun τ hτ ↦ by
      obtain ⟨hw, hg, hpr⟩ := hp τ hτ
      exact add_nonneg (add_nonneg (mul_nonneg hωw hw) (mul_nonneg hωg hg)) (mul_nonneg hωp hpr)
  simpa [continuousCost_def] using h

/-- **$O(\Delta t^2)$ quadrature error bound between `continuousCost` and `discrCost`** on $C^2$
power controls over `[0, tEnd]`. -/
theorem abs_continuousCost_sub_discrCost_le {tEnd ωw ωg ωp M : ℝ} {nSteps : ℕ}
    {Pw Pw' Pw'' Pg Pg' Pg'' Pp Pp' Pp'' : ℝ → ℝ} (htEnd : 0 ≤ tEnd) (hn : 0 < nSteps)
    (hPw : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pw (Pw' τ) τ)
    (hPw' : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pw' (Pw'' τ) τ)
    (hPw'' : IntervalIntegrable Pw'' volume 0 tEnd)
    (hPg : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pg (Pg' τ) τ)
    (hPg' : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pg' (Pg'' τ) τ)
    (hPg'' : IntervalIntegrable Pg'' volume 0 tEnd)
    (hPp : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pp (Pp' τ) τ)
    (hPp' : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pp' (Pp'' τ) τ)
    (hPp'' : IntervalIntegrable Pp'' volume 0 tEnd)
    (hM : ∀ τ ∈ Icc 0 tEnd, |ωw * Pw'' τ + ωg * Pg'' τ + ωp * Pp'' τ| ≤ M) :
    |continuousCost tEnd ωw ωg ωp Pw Pg Pp -
        discrCost tEnd nSteps ωw ωg ωp (fun i ↦ Pw (timeNode tEnd nSteps i))
          (fun i ↦ Pg (timeNode tEnd nSteps i)) (fun i ↦ Pp (timeNode tEnd nSteps i))| ≤
      M * tEnd ^ 3 / (12 * (nSteps : ℝ) ^ 2) := by
  rw [continuousCost_def]
  exact abs_integral_sub_discrCost_le htEnd hn hPw hPw' hPw'' hPg hPg' hPg'' hPp hPp' hPp'' hM

/-- **Asymptotic convergence of `discrCost` to `continuousCost` as $N \to \infty$** for $C^2$
power controls on `[0, tEnd]`. -/
theorem tendsto_discrCost_continuousCost {tEnd ωw ωg ωp : ℝ}
    {Pw Pw' Pw'' Pg Pg' Pg'' Pp Pp' Pp'' : ℝ → ℝ} (htEnd : 0 ≤ tEnd)
    (hPw : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pw (Pw' τ) τ)
    (hPw' : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pw' (Pw'' τ) τ)
    (hPw'' : ContinuousOn Pw'' (Icc 0 tEnd))
    (hPg : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pg (Pg' τ) τ)
    (hPg' : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pg' (Pg'' τ) τ)
    (hPg'' : ContinuousOn Pg'' (Icc 0 tEnd))
    (hPp : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pp (Pp' τ) τ)
    (hPp' : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pp' (Pp'' τ) τ)
    (hPp'' : ContinuousOn Pp'' (Icc 0 tEnd)) :
    Tendsto (fun nSteps ↦ discrCost tEnd nSteps ωw ωg ωp (fun i ↦ Pw (timeNode tEnd nSteps i))
        (fun i ↦ Pg (timeNode tEnd nSteps i)) (fun i ↦ Pp (timeNode tEnd nSteps i)))
      atTop (nhds (continuousCost tEnd ωw ωg ωp Pw Pg Pp)) := by
  rw [continuousCost_def]
  exact tendsto_discrCost htEnd hPw hPw' hPw'' hPg hPg' hPg'' hPp hPp' hPp''

end BoundsAndCost

/-! ### 4. Complete Continuous Problem, Stationary Initial Conditions, and Energy Law -/

/-- Physical, geometric, contractual, and economic specification of a district heating network. -/
structure NetworkDesign (V : Type*) where
  /-- Underlying directed district heating network topology. -/ net : Network V
  /-- Thermophysical parameters of the heat-carrier fluid. -/ fluid : Fluid
  /-- Pipe specification assigned to pipe arcs. -/ pipe : (V × V) → Pipe
  /-- Hydraulic diameter $D_a > 0$ of each arc. -/ diam : (V × V) → ℝ
  /-- Agreement of `diam` and `(pipe a).diam` on pipe arcs. -/
  diam_eq_pipe_diam : ∀ a ∈ net.pipeArcs, diam a = (pipe a).diam
  /-- Strict positivity of `diam a` across all arcs. -/ diam_pos : ∀ a ∈ net.arcs, 0 < diam a
  /-- Consumer backward-flow return temperature $T_{\mathrm{bf}}$. -/ tBf : ℝ
  /-- Minimum consumer inlet temperature $T_{\mathrm{ff}, a}^{\min}$. -/ tFfMin : (V × V) → ℝ
  /-- Depot stagnation pressure $p_{\mathrm{stag}}$ at `net.depotArc.1`. -/ pStag : ℝ
  /-- Ramp limit $\xi_P$ of waste-incineration power. -/ xiP : ℝ
  /-- Ramp limit $\xi_T$ of depot outflow temperature. -/ xiT : ℝ
  /-- Nodal lower pressure bounds $p_u^-$. -/ pLo : V → ℝ
  /-- Nodal upper pressure bounds $p_u^+$. -/ pHi : V → ℝ
  /-- Nodal lower temperature bounds $T_u^-$. -/ tLo : V → ℝ
  /-- Nodal upper temperature bounds $T_u^+$. -/ tHi : V → ℝ
  /-- Maximum waste-incineration power $P_{\mathrm{w}}^+$. -/ pWasteMax : ℝ
  /-- Maximum gas-combustion power $P_{\mathrm{g}}^+$. -/ pGasMax : ℝ
  /-- Maximum hydraulic pumping power $P_{\mathrm{p}}^+$. -/ pPressMax : ℝ
  /-- Cost weight $\omega_{\mathrm{w}}$ for waste incineration. -/ ωw : ℝ
  /-- Cost weight $\omega_{\mathrm{g}}$ for gas combustion. -/ ωg : ℝ
  /-- Cost weight $\omega_{\mathrm{p}}$ for pumping power. -/ ωp : ℝ

/-- Continuous-time network flow, pressure, temperature, and depot-power trajectory over `V`. -/
@[ext] structure NetworkTrajectory (V : Type*) where
  /-- Arc flow velocity $v_a(t)$. -/ vel : (V × V) → ℝ → ℝ
  /-- Spatial-temporal pipe temperature field $T_a(x, t)$. -/ tempPipe : (V × V) → ℝ → ℝ → ℝ
  /-- Nodal pressure $p_u(t)$. -/ pNode : V → ℝ → ℝ
  /-- Nodal mixed temperature $T_u(t)$. -/ tNode : V → ℝ → ℝ
  /-- Arc inlet pressure $p_a(0, t)$ at $a_1$. -/ pStart : (V × V) → ℝ → ℝ
  /-- Arc outlet pressure $p_a(L_a, t)$ at $a_2$. -/ pEnd : (V × V) → ℝ → ℝ
  /-- Arc inlet temperature $T_a(0, t)$ at $a_1$. -/ tStart : (V × V) → ℝ → ℝ
  /-- Arc outlet temperature $T_a(L_a, t)$ at $a_2$. -/ tEnd : (V × V) → ℝ → ℝ
  /-- Waste-incineration thermal power $P_{\mathrm{w}}(t)$. -/ pWaste : ℝ → ℝ
  /-- Gas-combustion thermal power $P_{\mathrm{g}}(t)$. -/ pGas : ℝ → ℝ
  /-- Depot hydraulic pumping power $P_{\mathrm{p}}(t)$. -/ pPress : ℝ → ℝ

/-- Instantaneous arc mass flow $q_a = A_a \rho v_a$ induced by `D` and `vel`. -/
noncomputable def NetworkDesign.massFlowAt {V : Type*} (D : NetworkDesign V)
    (vel : (V × V) → ℝ) : (V × V) → ℝ := arcMassFlow D.diam D.fluid.density vel
/-- Definitional unfolding of `NetworkDesign.massFlowAt`. -/
lemma NetworkDesign.massFlowAt_def {V : Type*} (D : NetworkDesign V) (vel : (V × V) → ℝ) :
    D.massFlowAt vel = arcMassFlow D.diam D.fluid.density vel := by rfl

/-- Operational cost of `X : NetworkTrajectory V` on $[0, t_{\mathrm{end}}]$ under `D`. -/
noncomputable def NetworkDesign.trajectoryCost {V : Type*} (D : NetworkDesign V) (tEnd : ℝ)
    (X : NetworkTrajectory V) : ℝ := continuousCost tEnd D.ωw D.ωg D.ωp X.pWaste X.pGas X.pPress
/-- Definitional unfolding of `NetworkDesign.trajectoryCost`. -/
lemma NetworkDesign.trajectoryCost_def {V : Type*} (D : NetworkDesign V) (tEnd : ℝ)
    (X : NetworkTrajectory V) :
    D.trajectoryCost tEnd X = continuousCost tEnd D.ωw D.ωg D.ωp X.pWaste X.pGas X.pPress := by rfl

/-- Instantaneous algebraic network feasibility (nodal mass balance, pressure continuity, Richmann
temperature mixing, consumer constraints, algebraic depot equations, and box bounds). -/
def NetworkDesign.IsInstantFeasible {V : Type*} (D : NetworkDesign V)
    (powerDemand vel pStart pEnd tStart tEnd : (V × V) → ℝ) (pNode tNode : V → ℝ)
    (pWaste pGas pPress : ℝ) : Prop :=
  let q := D.massFlowAt vel
  D.net.IsMassBalanced q ∧ D.net.HasPressureContinuity pNode pStart pEnd ∧
    D.net.HasTemperatureMixing vel q tNode tStart tEnd ∧
    D.net.HasConsumers D.fluid.heatCapacity D.tBf D.tFfMin powerDemand vel q
      pStart pEnd tStart tEnd ∧
    D.net.HasDepotAlg D.fluid.density D.fluid.heatCapacity D.pStag vel q
      pStart pEnd tStart tEnd pNode pWaste pGas pPress ∧
    D.net.HasBoundsAt D.pLo D.pHi D.tLo D.tHi D.pWasteMax D.pGasMax D.pPressMax
      pNode tNode pWaste pGas pPress
/-- Logical characterization of `NetworkDesign.IsInstantFeasible`. -/
@[simp, grind =] theorem NetworkDesign.isInstantFeasible_iff {V : Type*} {D : NetworkDesign V}
    {powerDemand vel pStart pEnd tStart tEnd : (V × V) → ℝ} {pNode tNode : V → ℝ}
    {pWaste pGas pPress : ℝ} :
    D.IsInstantFeasible powerDemand vel pStart pEnd tStart tEnd pNode tNode
        pWaste pGas pPress ↔
      let q := D.massFlowAt vel
      D.net.IsMassBalanced q ∧ D.net.HasPressureContinuity pNode pStart pEnd ∧
        D.net.HasTemperatureMixing vel q tNode tStart tEnd ∧
        D.net.HasConsumers D.fluid.heatCapacity D.tBf D.tFfMin powerDemand vel q
          pStart pEnd tStart tEnd ∧
        D.net.HasDepotAlg D.fluid.density D.fluid.heatCapacity D.pStag vel q
          pStart pEnd tStart tEnd pNode pWaste pGas pPress ∧
        D.net.HasBoundsAt D.pLo D.pHi D.tLo D.tHi D.pWasteMax D.pGasMax D.pPressMax
          pNode tNode pWaste pGas pPress := by rfl

/-- Full continuous-time PDE- and algebraic-constrained feasibility of `X : NetworkTrajectory V`
on positive horizon $[0, t_{\mathrm{end}}]$ (`0 < tEnd`) for consumer demand `powerDemand`,
requiring interval integrability of the depot cost powers `X.pWaste`, `X.pGas`, and `X.pPress`. -/
def NetworkDesign.IsContinuousFeasible {V : Type*} (D : NetworkDesign V) (tEnd : ℝ)
    (powerDemand : (V × V) → ℝ → ℝ) (X : NetworkTrajectory V) : Prop :=
  0 < tEnd ∧
    (IntervalIntegrable X.pWaste volume 0 tEnd ∧
      IntervalIntegrable X.pGas volume 0 tEnd ∧
      IntervalIntegrable X.pPress volume 0 tEnd) ∧
    (∀ a ∈ D.net.pipeArcs,
        IsConstDensityMomentumOn (D.pipe a) D.fluid (D.pipe a).friction tEnd
          (X.vel a) (X.pStart a) (X.pEnd a) ∧
        IsConstDensityThermalOn (D.pipe a) D.fluid tEnd (X.vel a) (X.tempPipe a) ∧
        ∀ t ∈ Icc 0 tEnd,
          X.tStart a t = X.tempPipe a 0 t ∧ X.tEnd a t = X.tempPipe a (D.pipe a).length t) ∧
      (∀ t ∈ Icc 0 tEnd, D.IsInstantFeasible (fun a ↦ powerDemand a t) (fun a ↦ X.vel a t)
        (fun a ↦ X.pStart a t) (fun a ↦ X.pEnd a t) (fun a ↦ X.tStart a t) (fun a ↦ X.tEnd a t)
        (fun u ↦ X.pNode u t) (fun u ↦ X.tNode u t) (X.pWaste t) (X.pGas t) (X.pPress t)) ∧
      D.net.HasDepotRampOn tEnd D.xiP D.xiT X.pWaste X.tStart X.tEnd
/-- Logical characterization of `NetworkDesign.IsContinuousFeasible`. -/
@[simp, grind =] theorem NetworkDesign.isContinuousFeasible_iff {V : Type*} {D : NetworkDesign V}
    {tEnd : ℝ} {powerDemand : (V × V) → ℝ → ℝ} {X : NetworkTrajectory V} :
    D.IsContinuousFeasible tEnd powerDemand X ↔
      0 < tEnd ∧
        (IntervalIntegrable X.pWaste volume 0 tEnd ∧
          IntervalIntegrable X.pGas volume 0 tEnd ∧
          IntervalIntegrable X.pPress volume 0 tEnd) ∧
        (∀ a ∈ D.net.pipeArcs,
            IsConstDensityMomentumOn (D.pipe a) D.fluid (D.pipe a).friction tEnd
              (X.vel a) (X.pStart a) (X.pEnd a) ∧
            IsConstDensityThermalOn (D.pipe a) D.fluid tEnd (X.vel a) (X.tempPipe a) ∧
            ∀ t ∈ Icc 0 tEnd,
              X.tStart a t = X.tempPipe a 0 t ∧ X.tEnd a t = X.tempPipe a (D.pipe a).length t) ∧
          (∀ t ∈ Icc 0 tEnd, D.IsInstantFeasible (fun a ↦ powerDemand a t) (fun a ↦ X.vel a t)
            (fun a ↦ X.pStart a t) (fun a ↦ X.pEnd a t) (fun a ↦ X.tStart a t) (fun a ↦ X.tEnd a t)
            (fun u ↦ X.pNode u t) (fun u ↦ X.tNode u t) (X.pWaste t) (X.pGas t) (X.pPress t)) ∧
          D.net.HasDepotRampOn tEnd D.xiP D.xiT X.pWaste X.tStart X.tEnd := by rfl

/-- Global optimality of `X : NetworkTrajectory V` for the continuous PDE-constrained district
heating control problem on $[0, t_{\mathrm{end}}]$. -/
def NetworkDesign.IsContinuousOptimal {V : Type*} (D : NetworkDesign V) (tEnd : ℝ)
    (powerDemand : (V × V) → ℝ → ℝ) (X : NetworkTrajectory V) : Prop :=
  D.IsContinuousFeasible tEnd powerDemand X ∧
    ∀ Y : NetworkTrajectory V, D.IsContinuousFeasible tEnd powerDemand Y →
      D.trajectoryCost tEnd X ≤ D.trajectoryCost tEnd Y
/-- Logical characterization of `NetworkDesign.IsContinuousOptimal`. -/
@[simp, grind =] theorem NetworkDesign.isContinuousOptimal_iff {V : Type*} {D : NetworkDesign V}
    {tEnd : ℝ} {powerDemand : (V × V) → ℝ → ℝ} {X : NetworkTrajectory V} :
    D.IsContinuousOptimal tEnd powerDemand X ↔
      D.IsContinuousFeasible tEnd powerDemand X ∧
        ∀ Y : NetworkTrajectory V, D.IsContinuousFeasible tEnd powerDemand Y →
          D.trajectoryCost tEnd X ≤ D.trajectoryCost tEnd Y := by rfl

/-- Nonnegativity of `D.trajectoryCost tEnd X` for continuously feasible `X` under nonnegative cost
weights. -/
theorem NetworkDesign.IsContinuousFeasible.trajectoryCost_nonneg {V : Type*}
    {D : NetworkDesign V} {tEnd : ℝ} {powerDemand : (V × V) → ℝ → ℝ} {X : NetworkTrajectory V}
    (hX : D.IsContinuousFeasible tEnd powerDemand X)
    (hωw : 0 ≤ D.ωw) (hωg : 0 ≤ D.ωg) (hωp : 0 ≤ D.ωp) :
    0 ≤ D.trajectoryCost tEnd X := by
  rw [D.trajectoryCost_def]
  obtain ⟨htEnd, ⟨hiw, hig, hip⟩, _, halg, _⟩ := hX
  refine continuousCost_nonneg htEnd.le hωw hωg hωp hiw hig hip fun τ hτ ↦ ?_
  obtain ⟨_, hpw, hpg, hpp⟩ := Network.hasBoundsAt_iff.mp (halg τ hτ).2.2.2.2.2
  exact ⟨hpw.1, hpg.1, hpp.1⟩

/-- Sampling a continuously feasible trajectory `X` on `[0, tEnd]` (`0 < nSteps`) yields
`IsDiscrMassBalanced` and `HasDiscrDepotRampBounds`. -/
theorem NetworkDesign.IsContinuousFeasible.discr_sampling {V : Type*}
    {D : NetworkDesign V} {tEnd : ℝ} {powerDemand : (V × V) → ℝ → ℝ} {X : NetworkTrajectory V}
    (hX : D.IsContinuousFeasible tEnd powerDemand X) {nSteps : ℕ} (hn : 0 < nSteps) :
    D.net.IsDiscrMassBalanced nSteps
        (fun a i ↦ D.massFlowAt (fun b ↦ X.vel b (timeNode tEnd nSteps i)) a) ∧
      HasDiscrDepotRampBounds tEnd nSteps D.xiP D.xiT
        (fun i ↦ X.pWaste (timeNode tEnd nSteps i))
        (fun i ↦ arcNodeVal (fun a ↦ X.tStart a (timeNode tEnd nSteps i))
          (fun a ↦ X.tEnd a (timeNode tEnd nSteps i)) D.net.depotArc D.net.depotArc.2) :=
  ⟨D.net.isDiscrMassBalanced_timeNode_of_isMassBalanced hX.1.le nSteps
      (q := fun a t ↦ D.massFlowAt (fun b ↦ X.vel b t) a) fun t ht ↦ (hX.2.2.2.1 t ht).1,
    hX.2.2.2.2.hasDiscrDepotRampBounds hX.1 hn⟩

/-- Time-independent steady-state network snapshot at $t = 0$. -/
@[ext] structure StationarySnapshot (V : Type*) where
  /-- Steady-state flow velocity $v_a(0)$. -/ vel : (V × V) → ℝ
  /-- Steady-state spatial pipe temperature $T_a(x, 0)$. -/ tempPipe : (V × V) → ℝ → ℝ
  /-- Steady-state nodal pressure $p_u(0)$. -/ pNode : V → ℝ
  /-- Steady-state nodal mixed temperature $T_u(0)$. -/ tNode : V → ℝ
  /-- Steady-state arc inlet pressure $p_a(0, 0)$. -/ pStart : (V × V) → ℝ
  /-- Steady-state arc outlet pressure $p_a(L_a, 0)$. -/ pEnd : (V × V) → ℝ
  /-- Steady-state arc inlet temperature $T_a(0, 0)$. -/ tStart : (V × V) → ℝ
  /-- Steady-state arc outlet temperature $T_a(L_a, 0)$. -/ tEnd : (V × V) → ℝ
  /-- Steady-state waste-incineration power $P_{\mathrm{w}}(0)$. -/ pWaste : ℝ
  /-- Steady-state gas-combustion power $P_{\mathrm{g}}(0)$. -/ pGas : ℝ
  /-- Steady-state hydraulic pumping power $P_{\mathrm{p}}(0)$. -/ pPress : ℝ

/-- Constant-in-time embedding of a `StationarySnapshot` into `NetworkTrajectory`. -/
def StationarySnapshot.toTrajectory {V : Type*} (S : StationarySnapshot V) : NetworkTrajectory V :=
  { vel := fun a _ ↦ S.vel a, tempPipe := fun a x _ ↦ S.tempPipe a x,
    pNode := fun u _ ↦ S.pNode u, tNode := fun u _ ↦ S.tNode u,
    pStart := fun a _ ↦ S.pStart a, pEnd := fun a _ ↦ S.pEnd a,
    tStart := fun a _ ↦ S.tStart a, tEnd := fun a _ ↦ S.tEnd a,
    pWaste := fun _ ↦ S.pWaste, pGas := fun _ ↦ S.pGas, pPress := fun _ ↦ S.pPress }
/-- Definitional unfolding of `StationarySnapshot.toTrajectory`. -/
lemma StationarySnapshot.toTrajectory_def {V : Type*} (S : StationarySnapshot V) :
    S.toTrajectory =
      { vel := fun a _ ↦ S.vel a, tempPipe := fun a x _ ↦ S.tempPipe a x,
        pNode := fun u _ ↦ S.pNode u, tNode := fun u _ ↦ S.tNode u,
        pStart := fun a _ ↦ S.pStart a, pEnd := fun a _ ↦ S.pEnd a,
        tStart := fun a _ ↦ S.tStart a, tEnd := fun a _ ↦ S.tEnd a,
        pWaste := fun _ ↦ S.pWaste, pGas := fun _ ↦ S.pGas, pPress := fun _ ↦ S.pPress } := by rfl

/-- Stationary initial-condition feasibility at $t = 0$: all temporal derivatives vanish, reducing
pipe equations to `IsStationaryMomentum` and `IsStationaryThermalOn` with endpoint coupling. -/
def NetworkDesign.IsStationaryFeasible {V : Type*} (D : NetworkDesign V)
    (powerDemand0 : (V × V) → ℝ) (S : StationarySnapshot V) : Prop :=
  (∀ a ∈ D.net.pipeArcs,
      IsStationaryMomentum (D.pipe a) D.fluid (D.pipe a).friction
        (S.vel a) (S.pStart a) (S.pEnd a) ∧
      IsStationaryThermalOn (D.pipe a) D.fluid (S.vel a) (S.tempPipe a) ∧
      S.tStart a = S.tempPipe a 0 ∧ S.tEnd a = S.tempPipe a (D.pipe a).length) ∧
    D.IsInstantFeasible powerDemand0 S.vel S.pStart S.pEnd S.tStart S.tEnd S.pNode S.tNode
      S.pWaste S.pGas S.pPress
/-- Logical characterization of `NetworkDesign.IsStationaryFeasible`. -/
@[simp, grind =] theorem NetworkDesign.isStationaryFeasible_iff {V : Type*} {D : NetworkDesign V}
    {powerDemand0 : (V × V) → ℝ} {S : StationarySnapshot V} :
    D.IsStationaryFeasible powerDemand0 S ↔
      (∀ a ∈ D.net.pipeArcs,
          IsStationaryMomentum (D.pipe a) D.fluid (D.pipe a).friction
            (S.vel a) (S.pStart a) (S.pEnd a) ∧
          IsStationaryThermalOn (D.pipe a) D.fluid (S.vel a) (S.tempPipe a) ∧
          S.tStart a = S.tempPipe a 0 ∧ S.tEnd a = S.tempPipe a (D.pipe a).length) ∧
        D.IsInstantFeasible powerDemand0 S.vel S.pStart S.pEnd S.tStart S.tEnd S.pNode S.tNode
          S.pWaste S.pGas S.pPress := by rfl

/-- **Exact stationary-to-continuous equivalence**: for `0 < tEnd`, `0 ≤ D.xiP`, and `0 ≤ D.xiT`,
`S.toTrajectory` is continuously feasible under constant demand if and only if `S` satisfies
`D.IsStationaryFeasible powerDemand0`. -/
theorem NetworkDesign.isContinuousFeasible_toTrajectory_iff {V : Type*} (D : NetworkDesign V)
    {tEnd : ℝ} (htEnd : 0 < tEnd) (hxiP : 0 ≤ D.xiP) (hxiT : 0 ≤ D.xiT)
    (powerDemand0 : (V × V) → ℝ) (S : StationarySnapshot V) :
    D.IsContinuousFeasible tEnd (fun a _ ↦ powerDemand0 a) S.toTrajectory ↔
      D.IsStationaryFeasible powerDemand0 S := by
  rw [S.toTrajectory_def, D.isContinuousFeasible_iff, D.isStationaryFeasible_iff]
  have h0 : (0 : ℝ) ∈ Icc 0 tEnd := ⟨le_rfl, htEnd.le⟩
  refine ⟨fun ⟨_, _, hpipe, halg, _⟩ ↦ ⟨fun a ha ↦ ?_, halg 0 h0⟩,
    fun ⟨hpipe, halg⟩ ↦ ⟨htEnd,
      ⟨intervalIntegrable_const, intervalIntegrable_const, intervalIntegrable_const⟩,
      fun a ha ↦ ?_, fun _ _ ↦ halg, ?_⟩⟩
  · obtain ⟨hmom, hth, hend⟩ := hpipe a ha
    exact ⟨(isConstDensityMomentumAt_const_iff (D.pipe a) D.fluid (D.pipe a).friction
        (S.vel a) (S.pStart a) (S.pEnd a) 0).mp ((isConstDensityMomentumOn_iff.mp hmom).2 0 h0),
      (isConstDensityThermalOn_const_time_iff (D.pipe a) D.fluid htEnd
        (S.vel a) (S.tempPipe a)).mp hth, hend 0 h0⟩
  · obtain ⟨hmom, hth, hend⟩ := hpipe a ha
    exact ⟨isConstDensityMomentumOn_iff.mpr ⟨htEnd, fun t _ ↦
        (isConstDensityMomentumAt_const_iff (D.pipe a) D.fluid (D.pipe a).friction
          (S.vel a) (S.pStart a) (S.pEnd a) t).mpr hmom⟩,
      (isConstDensityThermalOn_const_time_iff (D.pipe a) D.fluid htEnd
        (S.vel a) (S.tempPipe a)).mpr hth, fun _ _ ↦ hend⟩
  · rw [Network.hasDepotRampOn_iff_tEnd]
    exact ⟨htEnd, fun _ _ ↦
      ⟨⟨differentiableAt_const S.pWaste, by rw [deriv_const, abs_zero]; exact hxiP⟩,
        ⟨differentiableAt_const (S.tEnd D.net.depotArc),
          by rw [deriv_const, abs_zero]; exact hxiT⟩⟩⟩

/-- **Nodal thermal energy conservation from Richmann mixing and mass balance**: at any node `u`,
if flow `q` is sign-compatible with `vel`, mass-balanced, and satisfies `HasTemperatureMixingAt`,
then $\sum_{a \in \delta^{\mathrm{in}}(u)} q_a T_a(L_a) =
\sum_{a \in \delta^{\mathrm{out}}(u)} q_a T_a(0)$. -/
theorem Network.nodal_thermal_balance_of_mixing {V : Type*} (N : Network V)
    {vel q : (V × V) → ℝ} {tNode : V → ℝ} {tStart tEnd : (V × V) → ℝ} {u : V}
    (hsign : ∀ a ∈ N.incEdges u, (0 ≤ vel a → 0 ≤ q a) ∧ (vel a ≤ 0 → q a ≤ 0))
    (hbal : N.IsMassBalancedAt q u)
    (hmix : N.HasTemperatureMixingAt vel q tNode tStart tEnd u) :
    ∑ a ∈ N.inEdges u, q a * tEnd a = ∑ a ∈ N.outEdges u, q a * tStart a := by
  have hin_eq : ∑ a ∈ N.inEdges u, q a * tEnd a =
      ∑ a ∈ N.inEdges u, q a * arcNodeVal tStart tEnd a u :=
    Finset.sum_congr rfl fun a ha ↦ by rw [N.arcNodeVal_of_mem_inEdges tStart tEnd ha]
  have hout_eq : ∑ a ∈ N.outEdges u, q a * tStart a =
      ∑ a ∈ N.outEdges u, q a * arcNodeVal tStart tEnd a u :=
    Finset.sum_congr rfl fun a ha ↦ by rw [N.arcNodeVal_of_mem_outEdges tStart tEnd ha]
  rw [hin_eq, hout_eq, ← sub_eq_zero,
    N.sum_inEdges_mul_sub_sum_outEdges_mul vel q (fun a ↦ arcNodeVal tStart tEnd a u) u hsign,
    sub_eq_zero]
  have hflow_eq := (N.isMassBalancedAt_iff_sum_inflowArcs_eq_sum_outflowArcs vel q u hsign).mp hbal
  rcases eq_or_lt_of_le (N.nodalInflow_nonneg vel q u) with hzero | hpos
  · have hin_z : ∀ a ∈ N.inflowArcs vel u, |q a| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
        (N.nodalInflow_def vel q u ▸ hzero.symm)
    have hout_z : ∀ a ∈ N.outflowArcs vel u, |q a| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
        (hflow_eq ▸ N.nodalInflow_def vel q u ▸ hzero.symm)
    rw [Finset.sum_eq_zero (fun a ha ↦ by rw [hin_z a ha, zero_mul]),
      Finset.sum_eq_zero (fun a ha ↦ by rw [hout_z a ha, zero_mul])]
  · obtain ⟨htin, htout⟩ := (N.hasTemperatureMixingAt_iff_mul_nodalInflow hpos).mp hmix
    rw [← htin, Finset.sum_congr rfl fun a ha ↦ by rw [← htout a ha], ← Finset.sum_mul,
      ← hflow_eq, ← N.nodalInflow_def, mul_comm]

/-- **Global network thermal power conservation**: under nodal enthalpy balance across `N.nodes`,
`HasConsumers`, and `HasDepotAlg`, total depot thermal power `pWaste + pGas` equals aggregated
consumer demand plus total thermal loss across all pipe arcs. -/
theorem Network.depot_power_eq_consumer_power_add_pipe_loss {V : Type*} (N : Network V)
    {rho cp tBf pStag : ℝ} {tFfMin powerDemand vel q pStart pEnd tStart tEnd : (V × V) → ℝ}
    {pNode : V → ℝ} {pWaste pGas pPress : ℝ}
    (hnode : ∀ u ∈ N.nodes, ∑ a ∈ N.inEdges u, q a * tEnd a = ∑ a ∈ N.outEdges u, q a * tStart a)
    (hcons : N.HasConsumers cp tBf tFfMin powerDemand vel q pStart pEnd tStart tEnd)
    (hdep : N.HasDepotAlg rho cp pStag vel q pStart pEnd tStart tEnd pNode pWaste pGas pPress) :
    pWaste + pGas = (∑ a ∈ N.consumerArcs, powerDemand a) +
      ∑ a ∈ N.pipeArcs, q a * cp * (tStart a - tEnd a) := by
  have hsum_end : ∑ a ∈ N.arcs, q a * tEnd a = ∑ a ∈ N.arcs, q a * tStart a := by
    rw [← N.sum_nodes_inEdges_eq_sum_arcs, ← N.sum_nodes_outEdges_eq_sum_arcs]
    exact Finset.sum_congr rfl hnode
  have harcs_zero : ∑ a ∈ N.arcs, q a * cp * (tStart a - tEnd a) = 0 := by
    have hf : ∑ a ∈ N.arcs, q a * cp * (tStart a - tEnd a) =
        cp * (∑ a ∈ N.arcs, q a * tStart a - ∑ a ∈ N.arcs, q a * tEnd a) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hf, hsum_end, sub_self, mul_zero]
  rw [N.arcs_def, Finset.sum_disjUnion, Finset.sum_disjUnion, Finset.sum_singleton] at harcs_zero
  have hcons_sum : ∑ a ∈ N.consumerArcs, q a * cp * (tStart a - tEnd a) =
      ∑ a ∈ N.consumerArcs, powerDemand a := Finset.sum_congr rfl fun a ha ↦
    ((N.hasConsumers_iff_endpoints cp tBf tFfMin powerDemand vel q pStart pEnd
      tStart tEnd).mp hcons a ha).2.1.symm
  have hdep_eq := ((N.hasDepotAlg_iff_endpoints rho cp pStag vel q pStart pEnd tStart tEnd
    pNode pWaste pGas pPress).mp hdep).2.2.2.2
  linarith

/-- **Stationary thermal power identity on any feasible `StationarySnapshot`**: depot thermal
production equals aggregated consumer demand plus pipe heat losses. -/
theorem NetworkDesign.IsStationaryFeasible.depot_power_eq {V : Type*} {D : NetworkDesign V}
    {powerDemand0 : (V × V) → ℝ} {S : StationarySnapshot V}
    (hS : D.IsStationaryFeasible powerDemand0 S) :
    S.pWaste + S.pGas = (∑ a ∈ D.net.consumerArcs, powerDemand0 a) +
      ∑ a ∈ D.net.pipeArcs, D.massFlowAt S.vel a * D.fluid.heatCapacity *
        (S.tStart a - S.tEnd a) := by
  obtain ⟨_, hbal, _, hmix, hcons, hdep, _⟩ := hS
  refine D.net.depot_power_eq_consumer_power_add_pipe_loss (fun u hu ↦ ?_) hcons hdep
  refine D.net.nodal_thermal_balance_of_mixing (fun a ha ↦ ?_)
    (Network.isMassBalanced_iff.mp hbal u hu) (Network.hasTemperatureMixing_iff.mp hmix u hu)
  have hd : 0 < D.diam a := D.diam_pos a (D.net.incEdges_subset_arcs u ha)
  rw [D.massFlowAt_def, arcMassFlow_def]
  exact ⟨(massFlow_nonneg_iff hd D.fluid.density_pos).mpr,
    (massFlow_nonpos_iff hd D.fluid.density_pos).mpr⟩

private lemma stationary_pipe_outlet_eq {V : Type*} {D : NetworkDesign V}
    {powerDemand0 : (V × V) → ℝ} {S : StationarySnapshot V}
    (hS : D.IsStationaryFeasible powerDemand0 S) {a : V × V} (ha : a ∈ D.net.pipeArcs)
    (hvel : S.vel a ≠ 0) :
    S.tEnd a = stationaryTempCurve (D.pipe a) D.fluid (S.vel a) (S.tStart a) (D.pipe a).length := by
  obtain ⟨_, hth, h0, hL⟩ := hS.1 a ha
  exact hL.trans (eq_stationaryTempCurve_of_isStationaryThermalAt_Icc (D.pipe a) D.fluid
    hvel h0.symm (isStationaryThermalOn_iff.mp hth)
    (D.pipe a).length ⟨(D.pipe a).length_pos.le, le_rfl⟩)

private lemma stationary_pipe_loss_nonneg {V : Type*} {D : NetworkDesign V}
    {powerDemand0 : (V × V) → ℝ} {S : StationarySnapshot V}
    (hS : D.IsStationaryFeasible powerDemand0 S) {a : V × V} (ha : a ∈ D.net.pipeArcs)
    (hvel : 0 ≤ S.vel a) (hsoil : D.fluid.soilTemp ≤ S.tStart a) :
    0 ≤ D.massFlowAt S.vel a * D.fluid.heatCapacity * (S.tStart a - S.tEnd a) := by
  rcases eq_or_lt_of_le hvel with hzero | hpos
  · simp [NetworkDesign.massFlowAt_def, arcMassFlow_def, ← hzero]
  · have hle : S.tEnd a ≤ S.tStart a := by
      rw [stationary_pipe_outlet_eq hS ha hpos.ne']
      exact (stationaryTempCurve_mem_Icc_of_soilTemp_le (D.pipe a) D.fluid hpos hsoil
        (D.pipe a).length_pos.le).2
    have hq : 0 < D.massFlowAt S.vel a := by
      rw [D.massFlowAt_def, arcMassFlow_def]
      exact (massFlow_pos_iff (D.diam_pos a (D.net.pipeArcs_subset_arcs ha))
        D.fluid.density_pos).mpr hpos
    exact mul_nonneg (mul_nonneg hq.le D.fluid.heatCapacity_pos.le) (sub_nonneg.mpr hle)

/-- **Stationary heat-loss inequality**: on any `IsStationaryFeasible` snapshot where pipe flows
satisfy `0 ≤ S.vel a` and `D.fluid.soilTemp ≤ S.tStart a`, aggregated consumer demand never exceeds
total depot thermal power `S.pWaste + S.pGas`. -/
theorem NetworkDesign.IsStationaryFeasible.sum_consumer_power_le_depot_power {V : Type*}
    {D : NetworkDesign V} {powerDemand0 : (V × V) → ℝ} {S : StationarySnapshot V}
    (hS : D.IsStationaryFeasible powerDemand0 S)
    (hpipes : ∀ a ∈ D.net.pipeArcs, 0 ≤ S.vel a ∧ D.fluid.soilTemp ≤ S.tStart a) :
    ∑ a ∈ D.net.consumerArcs, powerDemand0 a ≤ S.pWaste + S.pGas := by
  have hloss := Finset.sum_nonneg fun a ha ↦
    stationary_pipe_loss_nonneg hS ha (hpipes a ha).1 (hpipes a ha).2
  linarith [hS.depot_power_eq]

/-- **Strict stationary heat-loss inequality**: if some pipe `a₀ ∈ D.net.pipeArcs` has
`0 < S.vel a₀`, `0 < (D.pipe a₀).heatTransfer`, and `D.fluid.soilTemp < S.tStart a₀`, then total
depot thermal power strictly exceeds aggregated consumer demand. -/
theorem NetworkDesign.IsStationaryFeasible.sum_consumer_power_lt_depot_power {V : Type*}
    {D : NetworkDesign V} {powerDemand0 : (V × V) → ℝ} {S : StationarySnapshot V}
    (hS : D.IsStationaryFeasible powerDemand0 S)
    (hpipes : ∀ a ∈ D.net.pipeArcs, 0 ≤ S.vel a ∧ D.fluid.soilTemp ≤ S.tStart a)
    {a₀ : V × V} (ha₀ : a₀ ∈ D.net.pipeArcs) (hvel₀ : 0 < S.vel a₀)
    (hU₀ : 0 < (D.pipe a₀).heatTransfer) (hsoil₀ : D.fluid.soilTemp < S.tStart a₀) :
    ∑ a ∈ D.net.consumerArcs, powerDemand0 a < S.pWaste + S.pGas := by
  have harg_neg :
      -(pipeThermalLossRate (D.pipe a₀) D.fluid D.fluid.density / S.vel a₀) *
        (D.pipe a₀).length < 0 := by
    nlinarith [div_pos (pipeThermalLossRate_constDensity_pos D.fluid hU₀) hvel₀,
      (D.pipe a₀).length_pos]
  have hdrop₀ : S.tEnd a₀ < S.tStart a₀ := by
    rw [stationary_pipe_outlet_eq hS ha₀ hvel₀.ne', stationaryTempCurve_def]
    linarith [mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr harg_neg) (sub_pos.mpr hsoil₀)]
  have hq₀ : 0 < D.massFlowAt S.vel a₀ := by
    rw [D.massFlowAt_def, arcMassFlow_def]
    exact (massFlow_pos_iff (D.diam_pos a₀ (D.net.pipeArcs_subset_arcs ha₀))
      D.fluid.density_pos).mpr hvel₀
  have hterm_pos : 0 < D.massFlowAt S.vel a₀ * D.fluid.heatCapacity * (S.tStart a₀ - S.tEnd a₀) :=
    mul_pos (mul_pos hq₀ D.fluid.heatCapacity_pos) (sub_pos.mpr hdrop₀)
  have hsum_pos := lt_of_lt_of_le hterm_pos (Finset.single_le_sum
    (fun a ha ↦ stationary_pipe_loss_nonneg hS ha (hpipes a ha).1 (hpipes a ha).2) ha₀)
  linarith [hS.depot_power_eq]

/-! ### 5. Concrete 4-Node Closed-Loop Network Operation on `simpleLoopNetwork` -/

/-- Concrete closed-loop operational instantiation on `simpleLoopNetwork` (`Fin 4`) over any
positive horizon `0 < tEnd`: exhibits `D : NetworkDesign (Fin 4)`, `S : StationarySnapshot (Fin 4)`,
and `X : NetworkTrajectory (Fin 4)` satisfying `IsStationaryFeasible` and `IsContinuousFeasible`
with `0 < powerDemand0 (1, 3)`, positive velocities on all arcs, strict pressure drops and strict
cooling across all pipes, positive nodal inflows at all four vertices, and
`powerDemand0 (1, 3) < S.pWaste + S.pGas`. -/
theorem exists_feasible_operation_simpleLoopNetwork {tEnd : ℝ} (htEnd : 0 < tEnd) :
    ∃ (D : NetworkDesign (Fin 4)) (powerDemand0 : (Fin 4 × Fin 4) → ℝ)
      (S : StationarySnapshot (Fin 4)) (X : NetworkTrajectory (Fin 4)),
      D.net = simpleLoopNetwork ∧ X = S.toTrajectory ∧ 0 < powerDemand0 (1, 3) ∧
      (∀ a ∈ D.net.arcs, 0 < S.vel a) ∧
      (∀ a ∈ D.net.pipeArcs, S.pEnd a < S.pStart a ∧ S.tEnd a < S.tStart a) ∧
      (∀ u ∈ D.net.nodes, 0 < D.net.nodalInflow S.vel (D.massFlowAt S.vel) u) ∧
      D.IsStationaryFeasible powerDemand0 S ∧
      D.IsContinuousFeasible tEnd (fun a _ ↦ powerDemand0 a) X ∧
      powerDemand0 (1, 3) < S.pWaste + S.pGas := by
  let P := samplePipe; let F := standardWaterFluid
  let q0 : ℝ := massFlow P.diam F.density 1
  have hq0_pos : 0 < q0 := (massFlow_pos_iff P.diam_pos F.density_pos).mpr zero_lt_one
  let dp : ℝ := P.length * pipeFrictionTerm P.friction P.diam F.density 1
  have hdp_pos : 0 < dp := mul_pos P.length_pos
    (pipeFrictionTerm_pos samplePipe_friction_pos P.diam_pos F.density_pos zero_lt_one)
  let c01 : ℝ → ℝ := stationaryTempCurve P F 1 370
  let c32 : ℝ → ℝ := stationaryTempCurve P F 1 330
  let T1 : ℝ := c01 P.length; let T2 : ℝ := c32 P.length
  have hrate_eq : pipeThermalLossRate P F F.density = 1 / 418000 := by
    rw [pipeThermalLossRate_def, samplePipe_heatTransfer, standardWaterFluid_heatCapacity,
      standardWaterFluid_density, samplePipe_diam]; norm_num
  have harg_neg : -(pipeThermalLossRate P F F.density / 1) * P.length < 0 := by
    rw [hrate_eq, samplePipe_length]; norm_num
  have hexp_lt : Real.exp (-(pipeThermalLossRate P F F.density / 1) * P.length) < 1 :=
    Real.exp_lt_one_iff.mpr harg_neg
  have hT1_lt : T1 < 370 := by
    dsimp only [T1, c01]; rw [stationaryTempCurve_def, standardWaterFluid_soilTemp]
    linarith [mul_lt_mul_of_pos_left hexp_lt (by norm_num : (0 : ℝ) < 90)]
  have hT1_ge : 350 ≤ T1 := by
    dsimp only [T1, c01]
    rw [stationaryTempCurve_def, standardWaterFluid_soilTemp, hrate_eq, samplePipe_length]
    linarith [Real.add_one_le_exp (-((1 : ℝ) / 418000 / 1) * 150)]
  have hT2_lt : T2 < 330 := by
    dsimp only [T2, c32]; rw [stationaryTempCurve_def, standardWaterFluid_soilTemp]
    linarith [mul_lt_mul_of_pos_left hexp_lt (by norm_num : (0 : ℝ) < 50)]
  have hT2_gt : 280 < T2 := by
    dsimp only [T2, c32]; rw [stationaryTempCurve_def, standardWaterFluid_soilTemp]
    linarith [mul_pos (by norm_num : (0 : ℝ) < 50)
      (Real.exp_pos (-(pipeThermalLossRate P F F.density / 1) * P.length))]
  let pNode : Fin 4 → ℝ := ![400000 + 3 * dp, 400000 + 2 * dp, 400000, 400000 + dp]
  let tNode : Fin 4 → ℝ := ![370, T1, T2, 330]
  let pw : ℝ := q0 * F.heatCapacity * (370 - T2); let pp : ℝ := (q0 / F.density) * (3 * dp)
  have hpw_pos : 0 < pw := mul_pos (mul_pos hq0_pos F.heatCapacity_pos) (by linarith)
  have hpp_pos : 0 < pp := mul_pos (div_pos hq0_pos F.density_pos) (by linarith)
  let D : NetworkDesign (Fin 4) :=
    { net := simpleLoopNetwork, fluid := F, pipe := fun _ ↦ P, diam := fun _ ↦ P.diam,
      diam_eq_pipe_diam := fun _ _ ↦ rfl, diam_pos := fun _ _ ↦ P.diam_pos,
      tBf := 330, tFfMin := fun _ ↦ 350, pStag := 400000, xiP := 1, xiT := 1,
      pLo := fun _ ↦ 300000, pHi := fun _ ↦ 400000 + 4 * dp, tLo := fun _ ↦ 280,
      tHi := fun _ ↦ 400, pWasteMax := pw + 1, pGasMax := 1, pPressMax := pp + 1,
      ωw := 1, ωg := 2, ωp := 3 }
  let S : StationarySnapshot (Fin 4) :=
    { vel := fun _ ↦ 1, tempPipe := fun a ↦ if a.1 = 0 then c01 else c32,
      pNode := pNode, tNode := tNode, pStart := fun a ↦ pNode a.1, pEnd := fun a ↦ pNode a.2,
      tStart := fun a ↦ tNode a.1, tEnd := fun a ↦ tNode a.2,
      pWaste := pw, pGas := 0, pPress := pp }
  let pd0 : (Fin 4 × Fin 4) → ℝ := fun _ ↦ q0 * F.heatCapacity * (T1 - 330)
  have hpd0_pos : 0 < pd0 (1, 3) := mul_pos (mul_pos hq0_pos F.heatCapacity_pos) (by linarith)
  have hq_eq : ∀ a, D.massFlowAt S.vel a = q0 := fun a ↦ by rw [D.massFlowAt_def, arcMassFlow_def]
  have hin_s : ∀ u : Fin 4, simpleLoopNetwork.inEdges u = {(![2, 0, 3, 1] u, u)} := fun u ↦ by
    ext ⟨i, j⟩; simp only [Network.mem_inEdges_iff, simpleLoopNetwork_arcs, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]; fin_cases u <;> fin_cases i <;> fin_cases j <;> decide
  have hout_s : ∀ u : Fin 4, simpleLoopNetwork.outEdges u = {(u, ![1, 3, 0, 2] u)} := fun u ↦ by
    ext ⟨i, j⟩; simp only [Network.mem_outEdges_iff, simpleLoopNetwork_arcs, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]; fin_cases u <;> fin_cases i <;> fin_cases j <;> decide
  have hinf_eq : ∀ u : Fin 4, simpleLoopNetwork.inflowArcs S.vel u =
      simpleLoopNetwork.inEdges u := fun u ↦ by
    ext a; simp only [Network.mem_inflowArcs_iff, S]
    exact ⟨fun h ↦ h.elim And.left (fun ⟨_, hle⟩ ↦ by linarith), fun ha ↦ .inl ⟨ha, zero_le_one⟩⟩
  have houtf_eq : ∀ u : Fin 4, simpleLoopNetwork.outflowArcs S.vel u =
      simpleLoopNetwork.outEdges u := fun u ↦ by
    ext a; simp only [Network.mem_outflowArcs_iff, S]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hlt⟩ ↦ by linarith) And.left, fun ha ↦ .inr ⟨ha, zero_lt_one⟩⟩
  have hpipes_stat : ∀ a ∈ D.net.pipeArcs,
      IsStationaryMomentum (D.pipe a) D.fluid (D.pipe a).friction
        (S.vel a) (S.pStart a) (S.pEnd a) ∧
      IsStationaryThermalOn (D.pipe a) D.fluid (S.vel a) (S.tempPipe a) ∧
      S.tStart a = S.tempPipe a 0 ∧ S.tEnd a = S.tempPipe a (D.pipe a).length := by
    intro a ha
    have harc : a = (0, 1) ∨ a = (3, 2) := by
      simpa only [D, simpleLoopNetwork_pipeArcs, Finset.mem_insert, Finset.mem_singleton] using ha
    rcases harc with rfl | rfl
    · refine ⟨by rw [isStationaryMomentum_iff_pEnd_eq]; dsimp only [D, S, pNode, dp]
                 rw [samplePipe_slope]
                 simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]; ring,
        isStationaryThermalOn_iff.mpr fun x _ ↦ by
          dsimp only [D, S]; simp only [↓reduceIte]
          exact isStationaryThermalAt_stationaryTempCurve P F one_ne_zero 370 x,
        by dsimp only [D, S, tNode, c01]; simp, by dsimp only [D, S, tNode, T1]; simp⟩
    · refine ⟨by rw [isStationaryMomentum_iff_pEnd_eq]; dsimp only [D, S, pNode, dp]
                 rw [samplePipe_slope]; simp,
        isStationaryThermalOn_iff.mpr fun x _ ↦ by
          dsimp only [D, S]; simp only [Fin.reduceEq, ↓reduceIte]
          exact isStationaryThermalAt_stationaryTempCurve P F one_ne_zero 330 x,
        by dsimp only [D, S, tNode, c32]; simp, by dsimp only [D, S, tNode, T2]; simp⟩
  have hbal : D.net.IsMassBalanced (D.massFlowAt S.vel) := Network.isMassBalanced_iff.mpr
    fun u _ ↦ by rw [Network.isMassBalancedAt_iff, hin_s u, hout_s u,
      Finset.sum_singleton, Finset.sum_singleton, hq_eq, hq_eq]
  have hpcont : D.net.HasPressureContinuity S.pNode S.pStart S.pEnd :=
    (D.net.hasPressureContinuity_iff_forall_arcs S.pNode S.pStart S.pEnd).mpr fun _ _ ↦ ⟨rfl, rfl⟩
  have hmix : D.net.HasTemperatureMixing S.vel (D.massFlowAt S.vel) S.tNode S.tStart S.tEnd :=
    Network.hasTemperatureMixing_iff.mpr fun u _ ↦ by
      rw [Network.hasTemperatureMixingAt_iff, Network.nodalInflow_def]
      change 0 < (∑ a ∈ simpleLoopNetwork.inflowArcs S.vel u, |D.massFlowAt S.vel a|) ∧
          S.tNode u =
            (∑ a ∈ simpleLoopNetwork.inflowArcs S.vel u,
              |D.massFlowAt S.vel a| * arcNodeVal S.tStart S.tEnd a u) /
              (∑ a ∈ simpleLoopNetwork.inflowArcs S.vel u, |D.massFlowAt S.vel a|) ∧
          ∀ a ∈ simpleLoopNetwork.outflowArcs S.vel u, S.tNode u = arcNodeVal S.tStart S.tEnd a u
      rw [hinf_eq u, houtf_eq u, hin_s u, hout_s u, Finset.sum_singleton,
        Finset.sum_singleton, hq_eq, abs_of_pos hq0_pos]
      have hin_mem : (![2, 0, 3, 1] u, u) ∈ simpleLoopNetwork.inEdges u := by
        rw [hin_s u]; exact Finset.mem_singleton_self _
      rw [simpleLoopNetwork.arcNodeVal_of_mem_inEdges S.tStart S.tEnd hin_mem,
        mul_div_cancel_left₀ _ hq0_pos.ne']
      refine ⟨hq0_pos, rfl, fun a ha ↦ ?_⟩
      have hout_mem : a ∈ simpleLoopNetwork.outEdges u := by rwa [hout_s u]
      rw [Finset.mem_singleton] at ha; subst ha
      rw [simpleLoopNetwork.arcNodeVal_of_mem_outEdges S.tStart S.tEnd hout_mem]
  have hcons : D.net.HasConsumers D.fluid.heatCapacity D.tBf D.tFfMin pd0
      S.vel (D.massFlowAt S.vel) S.pStart S.pEnd S.tStart S.tEnd := by
    rw [D.net.hasConsumers_iff_endpoints]; intro a ha
    obtain rfl : a = (1, 3) := by
      simpa only [D, simpleLoopNetwork_consumerArcs, Finset.mem_singleton] using ha
    exact ⟨zero_le_one, by rw [hq_eq]; simp [D, S, pd0, tNode], rfl, hT1_ge, by
      change 400000 + dp ≤ 400000 + 2 * dp; linarith⟩
  have hdep : D.net.HasDepotAlg D.fluid.density D.fluid.heatCapacity D.pStag
      S.vel (D.massFlowAt S.vel) S.pStart S.pEnd S.tStart S.tEnd S.pNode
      S.pWaste S.pGas S.pPress := by
    rw [D.net.hasDepotAlg_iff_endpoints]
    refine ⟨F.density_pos, zero_le_one, by simp [D, S, pNode], ?_, ?_⟩
    · rw [hq_eq]; dsimp only [D, S, pp, pNode]; simp
    · rw [hq_eq]; dsimp only [D, S, pw, tNode]; simp
  have hbds : D.net.HasBoundsAt D.pLo D.pHi D.tLo D.tHi D.pWasteMax D.pGasMax D.pPressMax
      S.pNode S.tNode S.pWaste S.pGas S.pPress := Network.hasBoundsAt_iff.mpr
    ⟨fun u _ ↦ by
      fin_cases u
      · exact ⟨⟨by change 300000 ≤ 400000 + 3 * dp; linarith,
          by change 400000 + 3 * dp ≤ 400000 + 4 * dp; linarith⟩,
          ⟨by change (280 : ℝ) ≤ 370; norm_num, by change (370 : ℝ) ≤ 400; norm_num⟩⟩
      · exact ⟨⟨by change 300000 ≤ 400000 + 2 * dp; linarith,
          by change 400000 + 2 * dp ≤ 400000 + 4 * dp; linarith⟩,
          ⟨by change (280 : ℝ) ≤ T1; linarith, by change T1 ≤ 400; linarith⟩⟩
      · exact ⟨⟨by change (300000 : ℝ) ≤ 400000; norm_num,
          by change 400000 ≤ 400000 + 4 * dp; linarith⟩,
          ⟨by change (280 : ℝ) ≤ T2; linarith, by change T2 ≤ 400; linarith⟩⟩
      · exact ⟨⟨by change 300000 ≤ 400000 + dp; linarith,
          by change 400000 + dp ≤ 400000 + 4 * dp; linarith⟩,
          ⟨by change (280 : ℝ) ≤ 330; norm_num, by change (330 : ℝ) ≤ 400; norm_num⟩⟩,
     ⟨hpw_pos.le, by linarith⟩, ⟨le_rfl, zero_le_one⟩, ⟨hpp_pos.le, by linarith⟩⟩
  have hS : D.IsStationaryFeasible pd0 S := D.isStationaryFeasible_iff.mpr
    ⟨hpipes_stat, D.isInstantFeasible_iff.mpr ⟨hbal, hpcont, hmix, hcons, hdep, hbds⟩⟩
  have hX : D.IsContinuousFeasible tEnd (fun a _ ↦ pd0 a) S.toTrajectory :=
    (D.isContinuousFeasible_toTrajectory_iff htEnd zero_le_one zero_le_one pd0 S).mpr hS
  have hstrict_loss : pd0 (1, 3) < S.pWaste + S.pGas := by
    have hlt := hS.sum_consumer_power_lt_depot_power
      (fun a ha ↦ by
        have harc : a = (0, 1) ∨ a = (3, 2) := by
          simpa only [D, simpleLoopNetwork_pipeArcs, Finset.mem_insert,
            Finset.mem_singleton] using ha
        rcases harc with rfl | rfl
        · exact ⟨zero_le_one, by
            change standardWaterFluid.soilTemp ≤ 370; rw [standardWaterFluid_soilTemp]; norm_num⟩
        · exact ⟨zero_le_one, by
            change standardWaterFluid.soilTemp ≤ 330; rw [standardWaterFluid_soilTemp]; norm_num⟩)
      (a₀ := (0, 1)) (by simp [D, simpleLoopNetwork_pipeArcs]) zero_lt_one
      (by norm_num [D, P, samplePipe_heatTransfer])
      (by change standardWaterFluid.soilTemp < 370; rw [standardWaterFluid_soilTemp]; norm_num)
    simpa only [D, simpleLoopNetwork_consumerArcs, Finset.sum_singleton] using hlt
  refine ⟨D, pd0, S, S.toTrajectory, rfl, rfl, hpd0_pos, fun _ _ ↦ zero_lt_one,
    fun a ha ↦ ?_, fun u _ ↦ ?_, hS, hX, hstrict_loss⟩
  · have harc : a = (0, 1) ∨ a = (3, 2) := by
      simpa only [D, simpleLoopNetwork_pipeArcs, Finset.mem_insert, Finset.mem_singleton] using ha
    rcases harc with rfl | rfl
    · exact ⟨by change 400000 + 2 * dp < 400000 + 3 * dp; linarith, hT1_lt⟩
    · exact ⟨by change 400000 < 400000 + dp; linarith, hT2_lt⟩
  · change 0 < simpleLoopNetwork.nodalInflow S.vel (D.massFlowAt S.vel) u
    rw [Network.nodalInflow_def, hinf_eq u, hin_s u, Finset.sum_singleton, hq_eq,
      abs_of_pos hq0_pos]
    exact hq0_pos

end Papers.arxiv_1910_06453

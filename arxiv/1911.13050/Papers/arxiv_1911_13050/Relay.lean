module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ren, Cunhua Pan, Yansha Deng, Maged
   Elkashlan, Arumugam Nallanathan, "Joint Power and Blocklength Optimization for URLLC in a
   Factory Automation Scenario", arXiv:1911.13050 (v1), https://arxiv.org/abs/1911.13050.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_13050.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Order.Compact

/-!
# Relay-Assisted Transmission Scheme, Bounds, and One-Dimensional Reduction

This module formalizes Section III.C (`Relay-assisted transmission`,
`\label{dhedewawfru}`--`\label{hgjoijojoj}`) of Hong Ren, Cunhua Pan, Yansha Deng, Maged
Elkashlan, and Arumugam Nallanathan, *Joint Power and Blocklength Optimization for URLLC in a
Factory Automation Scenario* (`arXiv:1911.13050v1`):

1. **Two-phase decode-and-forward SNRs and decoding error probabilities**:
   `relayPhase1RobotSnr`, `relayPhase1RobotErr`, `relayPhase2ActuatorSnr`,
   `relayPhase2ActuatorErr`, `relayPhase1ActuatorSnr`, `relayPhase1ActuatorErr`, and
   `relayExpectedActuatorErr` (`\label{dhedewawfru}`--`\label{dewhfurhet}`).
2. **Resource-allocation problem, energy equality, and non-binding reliability constraint**:
   `RelayFeasible`, `IsRelayOptimal`, `relay_optimal_energy_eq` (total
   energy equality at every optimum), and `relay_exists_optimal_strict_robotErr` (concrete
   regime where `\label{rgdefgue}` holds with strict inequality at the global optimum).
3. **Power bounds, coupled iterative blocklength bounds, and one-dimensional reduction**:
   `relayRelayPowerLowerBound`, `relaySourcePowerUpperBound`, `relaySourcePowerLowerBound`,
   `relayRelayPowerOfSource`, `relayM1LbSeq`, `relayM2LbSeq`, `relayM1Lb`,
   `relayM2Lb`, `relayM1Ub`, `relayGivenM1M2Lb`, and exact reduction of `IsRelayOptimal` to the
   1D search over $p_s \in [p_s^{\mathrm{lb}}, p_s^{\mathrm{ub}}]$.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `relayPhase1RobotSnr`, `relayPhase1RobotErr`, `relayPhase2ActuatorSnr`,
  `relayPhase2ActuatorErr`, `relayPhase1ActuatorSnr`, `relayPhase1ActuatorErr`,
  `relayExpectedActuatorErr`.
- `RelayFeasible`, `IsRelayOptimal`, `relay_optimal_energy_eq`,
  `relay_exists_optimal_strict_robotErr`.
- `relayRelayPowerLowerBound`, `relaySourcePowerUpperBound`, `relaySourcePowerLowerBound`,
  `relayRelayPowerOfSource`, `relay_power_bounds_of_feasible`.
- `relayM1LbSeq`, `relayM2LbSeq`, `relayM1Lb`, `relayM2Lb`, `relayM1Ub`, `relayGivenM1M2Lb`,
  `relay_blocklength_bounds_of_feasible`.
- `relayOneDimObjective`, `relay_exists_oneDim_minimizer`, `relay_optimal_iff_oneDim_search`,
  `relay_alg2_exact_reduction`.

## Source correspondence

From `arXiv:1911.13050v1`:
- Section III.C:
  `relayPhase1RobotSnr`, `relayPhase1RobotErr`, `relayPhase2ActuatorSnr`,
  `relayPhase2ActuatorErr`, `relayPhase1ActuatorSnr`, `relayPhase1ActuatorErr`,
  `relayExpectedActuatorErr`.
- Section III.C (`\label{inidewdwpro}`, line 505): `RelayFeasible`, `IsRelayOptimal`,
  `relay_optimal_energy_eq`, `relay_exists_optimal_strict_robotErr`.
- Section III.C:
  `relayRelayPowerLowerBound`, `relaySourcePowerUpperBound`, `relaySourcePowerLowerBound`,
  `relay_power_bounds_of_feasible`, `relayM1Lb`, `relayM2Lb`, `relayM1Ub`, `relayGivenM1M2Lb`,
  `relay_blocklength_bounds_of_feasible`, `relay_optimal_iff_oneDim_search`,
  `relay_alg2_exact_reduction`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_13050

open Filter Set PaperLib
open scoped Topology

/-! ### Two-Phase Decode-and-Forward SNRs and Error Probabilities -/

/-- Phase-1 broadcast SNR $\gamma_1 = p_s h_1$ at the robot. -/
def relayPhase1RobotSnr (pₛ h₁ : ℝ) : ℝ := pₛ * h₁

/-- Simplification rule for `relayPhase1RobotSnr`. -/
@[simp]
theorem relayPhase1RobotSnr_apply (pₛ h₁ : ℝ) : relayPhase1RobotSnr pₛ h₁ = pₛ * h₁ := by
  rw [relayPhase1RobotSnr]

/-- Phase-1 decoding error probability $\varepsilon_1 = Q(f(\gamma_1, m_1, 2D))$ at the robot for
the combined packet of size $2D$. -/
def relayPhase1RobotErr (pₛ h₁ m₁ D : ℝ) : ℝ :=
  fblErr (relayPhase1RobotSnr pₛ h₁) m₁ (2 * D)

/-- Defining formula for `relayPhase1RobotErr`. -/
theorem relayPhase1RobotErr_def (pₛ h₁ m₁ D : ℝ) :
    relayPhase1RobotErr pₛ h₁ m₁ D = fblErr (relayPhase1RobotSnr pₛ h₁) m₁ (2 * D) := by
  rw [relayPhase1RobotErr]

/-- Simplification rule for `relayPhase1RobotErr`. -/
@[simp]
theorem relayPhase1RobotErr_apply (pₛ h₁ m₁ D : ℝ) :
    relayPhase1RobotErr pₛ h₁ m₁ D = fblErr (pₛ * h₁) m₁ (2 * D) := by
  rw [relayPhase1RobotErr, relayPhase1RobotSnr]

/-- Phase-2 relay-to-actuator SNR $\gamma_2 = p_r h_3$. -/
def relayPhase2ActuatorSnr (pᵣ h₃ : ℝ) : ℝ := pᵣ * h₃

/-- Simplification rule for `relayPhase2ActuatorSnr`. -/
@[simp]
theorem relayPhase2ActuatorSnr_apply (pᵣ h₃ : ℝ) : relayPhase2ActuatorSnr pᵣ h₃ = pᵣ * h₃ := by
  rw [relayPhase2ActuatorSnr]

/-- Phase-2 decoding error probability $\varepsilon_2 = Q(f(\gamma_2, m_2, D))$ at the actuator
when forwarded by the robot. -/
def relayPhase2ActuatorErr (pᵣ h₃ m₂ D : ℝ) : ℝ :=
  fblErr (relayPhase2ActuatorSnr pᵣ h₃) m₂ D

/-- Defining formula for `relayPhase2ActuatorErr`. -/
theorem relayPhase2ActuatorErr_def (pᵣ h₃ m₂ D : ℝ) :
    relayPhase2ActuatorErr pᵣ h₃ m₂ D = fblErr (relayPhase2ActuatorSnr pᵣ h₃) m₂ D := by
  rw [relayPhase2ActuatorErr]

/-- Simplification rule for `relayPhase2ActuatorErr`. -/
@[simp]
theorem relayPhase2ActuatorErr_apply (pᵣ h₃ m₂ D : ℝ) :
    relayPhase2ActuatorErr pᵣ h₃ m₂ D = fblErr (pᵣ * h₃) m₂ D := by
  rw [relayPhase2ActuatorErr, relayPhase2ActuatorSnr]

/-- Phase-1 broadcast SNR $\hat\gamma_2 = p_s h_2$ at the actuator. -/
def relayPhase1ActuatorSnr (pₛ h₂ : ℝ) : ℝ := pₛ * h₂

/-- Simplification rule for `relayPhase1ActuatorSnr`. -/
@[simp]
theorem relayPhase1ActuatorSnr_apply (pₛ h₂ : ℝ) : relayPhase1ActuatorSnr pₛ h₂ = pₛ * h₂ := by
  rw [relayPhase1ActuatorSnr]

/-- Phase-1 direct decoding error probability $\hat\varepsilon_2 = Q(f(\hat\gamma_2, m_1, 2D))$
at the actuator for the combined packet of size $2D$. -/
def relayPhase1ActuatorErr (pₛ h₂ m₁ D : ℝ) : ℝ :=
  fblErr (relayPhase1ActuatorSnr pₛ h₂) m₁ (2 * D)

/-- Defining formula for `relayPhase1ActuatorErr`. -/
theorem relayPhase1ActuatorErr_def (pₛ h₂ m₁ D : ℝ) :
    relayPhase1ActuatorErr pₛ h₂ m₁ D = fblErr (relayPhase1ActuatorSnr pₛ h₂) m₁ (2 * D) := by
  rw [relayPhase1ActuatorErr]

/-- Simplification rule for `relayPhase1ActuatorErr`. -/
@[simp]
theorem relayPhase1ActuatorErr_apply (pₛ h₂ m₁ D : ℝ) :
    relayPhase1ActuatorErr pₛ h₂ m₁ D = fblErr (pₛ * h₂) m₁ (2 * D) := by
  rw [relayPhase1ActuatorErr, relayPhase1ActuatorSnr]

/-- Expected actuator decoding error probability
$\bar\varepsilon_2 = ((1 - \varepsilon_1)\varepsilon_2 + \varepsilon_1)\hat\varepsilon_2$ in the
relay-assisted decode-and-forward scheme. -/
def relayExpectedActuatorErr (pₛ pᵣ h₁ h₂ h₃ m₁ m₂ D : ℝ) : ℝ :=
  ((1 - relayPhase1RobotErr pₛ h₁ m₁ D) * relayPhase2ActuatorErr pᵣ h₃ m₂ D +
      relayPhase1RobotErr pₛ h₁ m₁ D) *
    relayPhase1ActuatorErr pₛ h₂ m₁ D

/-- Defining formula for `relayExpectedActuatorErr`. -/
theorem relayExpectedActuatorErr_def (pₛ pᵣ h₁ h₂ h₃ m₁ m₂ D : ℝ) :
    relayExpectedActuatorErr pₛ pᵣ h₁ h₂ h₃ m₁ m₂ D =
      ((1 - relayPhase1RobotErr pₛ h₁ m₁ D) * relayPhase2ActuatorErr pᵣ h₃ m₂ D +
          relayPhase1RobotErr pₛ h₁ m₁ D) *
        relayPhase1ActuatorErr pₛ h₂ m₁ D := by
  rw [relayExpectedActuatorErr]

/-- `relayExpectedActuatorErr` is strictly between $0$ and $1$ everywhere. -/
theorem relayExpectedActuatorErr_mem_Ioo (pₛ pᵣ h₁ h₂ h₃ m₁ m₂ D : ℝ) :
    relayExpectedActuatorErr pₛ pᵣ h₁ h₂ h₃ m₁ m₂ D ∈ Ioo 0 1 := by
  rw [relayExpectedActuatorErr_def]
  have hε₁0 : 0 < relayPhase1RobotErr pₛ h₁ m₁ D := fblErr_pos _ _ _
  have hε₁1 : relayPhase1RobotErr pₛ h₁ m₁ D < 1 := fblErr_lt_one _ _ _
  have hε₂0 : 0 < relayPhase2ActuatorErr pᵣ h₃ m₂ D := fblErr_pos _ _ _
  have hε₂1 : relayPhase2ActuatorErr pᵣ h₃ m₂ D < 1 := fblErr_lt_one _ _ _
  have hεh0 : 0 < relayPhase1ActuatorErr pₛ h₂ m₁ D := fblErr_pos _ _ _
  have hεh1 : relayPhase1ActuatorErr pₛ h₂ m₁ D < 1 := fblErr_lt_one _ _ _
  have h1sub : 0 < 1 - relayPhase1RobotErr pₛ h₁ m₁ D := sub_pos.mpr hε₁1
  have hcomb_pos :
      0 < (1 - relayPhase1RobotErr pₛ h₁ m₁ D) * relayPhase2ActuatorErr pᵣ h₃ m₂ D +
          relayPhase1RobotErr pₛ h₁ m₁ D := by positivity
  have hlt := mul_lt_mul_of_pos_left hε₂1 h1sub
  have hcomb_lt :
      (1 - relayPhase1RobotErr pₛ h₁ m₁ D) * relayPhase2ActuatorErr pᵣ h₃ m₂ D +
          relayPhase1RobotErr pₛ h₁ m₁ D < 1 := by linarith
  refine ⟨mul_pos hcomb_pos hεh0, ?_⟩
  calc ((1 - relayPhase1RobotErr pₛ h₁ m₁ D) * relayPhase2ActuatorErr pᵣ h₃ m₂ D +
          relayPhase1RobotErr pₛ h₁ m₁ D) * relayPhase1ActuatorErr pₛ h₂ m₁ D
      < 1 * relayPhase1ActuatorErr pₛ h₂ m₁ D := mul_lt_mul_of_pos_right hcomb_lt hεh0
    _ < 1 := by simpa using hεh1

/-- For $h_3 > 0$, $m_2 > 0$, and $D \ge 0$, `pᵣ ↦ relayExpectedActuatorErr` is strictly
decreasing on $(0, \infty)$. -/
theorem strictAntiOn_relayExpectedActuatorErr_relayPower (pₛ h₁ h₂ : ℝ) {h₃ m₁ m₂ D : ℝ}
    (hh₃ : 0 < h₃) (hm₂ : 0 < m₂) (hD : 0 ≤ D) :
    StrictAntiOn (fun pᵣ ↦ relayExpectedActuatorErr pₛ pᵣ h₁ h₂ h₃ m₁ m₂ D) (Ioi 0) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  dsimp only
  rw [relayExpectedActuatorErr_def, relayExpectedActuatorErr_def]
  have h1sub : 0 < 1 - relayPhase1RobotErr pₛ h₁ m₁ D := sub_pos.mpr (fblErr_lt_one _ _ _)
  have hεh : 0 < relayPhase1ActuatorErr pₛ h₂ m₁ D := fblErr_pos _ _ _
  have hε₂_lt : relayPhase2ActuatorErr p₂ h₃ m₂ D < relayPhase2ActuatorErr p₁ h₃ m₂ D := by
    rw [relayPhase2ActuatorErr_apply, relayPhase2ActuatorErr_apply]
    exact strictAntiOn_fblErr_snr hm₂ hD (mul_pos hp₁ hh₃) (mul_pos hp₂ hh₃)
      (mul_lt_mul_of_pos_right hlt hh₃)
  have hmul_lt := mul_lt_mul_of_pos_left hε₂_lt h1sub
  exact mul_lt_mul_of_pos_right (by linarith) hεh

/-! ### Resource-Allocation Problem and Total Energy Equality -/

/-- Feasibility predicate for the relay-assisted resource-allocation problem. -/
def RelayFeasible (h₁ _h₂ _h₃ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (pₛ pᵣ : ℝ) : Prop :=
  1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ + m₂ ≤ M ∧ 0 < pₛ ∧ 0 < pᵣ ∧
    relayPhase1RobotErr pₛ h₁ m₁ D ≤ ε₁Max ∧ (m₁ : ℝ) * pₛ + (m₂ : ℝ) * pᵣ ≤ E_tot

/-- Defining equivalence for `RelayFeasible`. -/
@[simp]
theorem relayFeasible_iff (h₁ h₂ h₃ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (pₛ pᵣ : ℝ) :
    RelayFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ pₛ pᵣ ↔
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ + m₂ ≤ M ∧ 0 < pₛ ∧ 0 < pᵣ ∧
        relayPhase1RobotErr pₛ h₁ m₁ D ≤ ε₁Max ∧ (m₁ : ℝ) * pₛ + (m₂ : ℝ) * pᵣ ≤ E_tot := by
  rw [RelayFeasible]

/-- Global optimality predicate for the relay-assisted resource-allocation problem. -/
def IsRelayOptimal (h₁ h₂ h₃ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (pₛ pᵣ : ℝ) : Prop :=
  RelayFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ pₛ pᵣ ∧
    ∀ m₁' m₂' pₛ' pᵣ', RelayFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁' m₂' pₛ' pᵣ' →
      relayExpectedActuatorErr pₛ pᵣ h₁ h₂ h₃ m₁ m₂ D ≤
        relayExpectedActuatorErr pₛ' pᵣ' h₁ h₂ h₃ m₁' m₂' D

/-- Defining equivalence for `IsRelayOptimal`. -/
@[simp]
theorem isRelayOptimal_iff (h₁ h₂ h₃ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (pₛ pᵣ : ℝ) :
    IsRelayOptimal h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ pₛ pᵣ ↔
      RelayFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ pₛ pᵣ ∧
        ∀ m₁' m₂' pₛ' pᵣ', RelayFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁' m₂' pₛ' pᵣ' →
          relayExpectedActuatorErr pₛ pᵣ h₁ h₂ h₃ m₁ m₂ D ≤
            relayExpectedActuatorErr pₛ' pᵣ' h₁ h₂ h₃ m₁' m₂' D := by
  rw [IsRelayOptimal]

/-- At any optimal solution of Problem `\label{inidewdwpro}`, the total energy constraint
`m₁ pₛ + m₂ pᵣ ≤ E_tot` holds with equality (Section III.C, line 505). -/
theorem relay_optimal_energy_eq {h₁ h₂ h₃ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {pₛ pᵣ : ℝ}
    (hh₃ : 0 < h₃) (hD : 0 < D)
    (hopt : IsRelayOptimal h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ pₛ pᵣ) :
    (m₁ : ℝ) * pₛ + (m₂ : ℝ) * pᵣ = E_tot := by
  rcases hopt with ⟨⟨hm₁, hm₂, hsum, hpₛ, hpᵣ, hε₁, hE⟩, hmin⟩
  by_contra hne
  have hlt : (m₁ : ℝ) * pₛ + (m₂ : ℝ) * pᵣ < E_tot := lt_of_le_of_ne hE hne
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  let pᵣ' : ℝ := (E_tot - (m₁ : ℝ) * pₛ) / (m₂ : ℝ)
  have hpᵣ_lt : pᵣ < pᵣ' := (lt_div_iff₀ hm₂_pos).mpr (by linarith)
  have hpᵣ'_pos : 0 < pᵣ' := lt_trans hpᵣ hpᵣ_lt
  have hE' : (m₁ : ℝ) * pₛ + (m₂ : ℝ) * pᵣ' = E_tot := by
    dsimp [pᵣ']
    field_simp [hm₂_pos.ne']
    ring
  have hfeas' : RelayFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ pₛ pᵣ' :=
    ⟨hm₁, hm₂, hsum, hpₛ, hpᵣ'_pos, hε₁, hE'.le⟩
  have hle_obj := hmin m₁ m₂ pₛ pᵣ' hfeas'
  have hlt_obj :=
    strictAntiOn_relayExpectedActuatorErr_relayPower pₛ h₁ h₂ (m₁ := (m₁ : ℝ)) hh₃ hm₂_pos
      hD.le hpᵣ hpᵣ'_pos hpᵣ_lt
  linarith

/-! ### Relay Power Bounds, Coupled Blocklength Bounds, and One-Dimensional Reduction -/

/-- Phase-2 relay power lower bound $p_r^{\mathrm{lb}} = (2^{D / m_2} - 1) / h_3$ required for
$\varepsilon_2 < 1 / 2$ (Section III.C, line 509). -/
def relayRelayPowerLowerBound (h₃ m₂ D : ℝ) : ℝ :=
  ((2 : ℝ) ^ (D / m₂) - 1) / h₃

/-- Defining formula for `relayRelayPowerLowerBound`. -/
theorem relayRelayPowerLowerBound_def (h₃ m₂ D : ℝ) :
    relayRelayPowerLowerBound h₃ m₂ D = ((2 : ℝ) ^ (D / m₂) - 1) / h₃ := by
  rw [relayRelayPowerLowerBound]

/-- `relayRelayPowerLowerBound` is strictly positive for $h_3 > 0$, $m_2 > 0$, and $D > 0$. -/
theorem relayRelayPowerLowerBound_pos {h₃ m₂ D : ℝ} (hh₃ : 0 < h₃) (hm₂ : 0 < m₂)
    (hD : 0 < D) :
    0 < relayRelayPowerLowerBound h₃ m₂ D := by
  rw [relayRelayPowerLowerBound_def]
  exact div_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two (div_pos hD hm₂))) hh₃

/-- Relation between `relayRelayPowerLowerBound` and `energyCost`:
$m_2 \cdot p_r^{\mathrm{lb}} = g_{h_3, D}(m_2)$. -/
theorem mul_relayRelayPowerLowerBound_eq_energyCost (h₃ m₂ D : ℝ) :
    m₂ * relayRelayPowerLowerBound h₃ m₂ D = energyCost h₃ D m₂ := by
  rw [relayRelayPowerLowerBound_def, energyCost_def]
  ring

/-- Phase-1 source power upper bound
$p_s^{\mathrm{up}} = E_{\mathrm{tot}} / m_1 - (m_2 / m_1) p_r^{\mathrm{lb}}$. -/
def relaySourcePowerUpperBound (h₃ E_tot m₁ m₂ D : ℝ) : ℝ :=
  E_tot / m₁ - (m₂ / m₁) * relayRelayPowerLowerBound h₃ m₂ D

/-- Defining formula for `relaySourcePowerUpperBound`. -/
theorem relaySourcePowerUpperBound_def (h₃ E_tot m₁ m₂ D : ℝ) :
    relaySourcePowerUpperBound h₃ E_tot m₁ m₂ D =
      E_tot / m₁ - (m₂ / m₁) * relayRelayPowerLowerBound h₃ m₂ D := by
  rw [relaySourcePowerUpperBound]

/-- Expressing `relaySourcePowerUpperBound` via `energyCost h₃ D m₂`. -/
theorem relaySourcePowerUpperBound_eq_sub_energyCost {m₁ : ℝ} (h₃ E_tot m₂ D : ℝ)
    (hm₁ : m₁ ≠ 0) :
    relaySourcePowerUpperBound h₃ E_tot m₁ m₂ D =
      (E_tot - energyCost h₃ D m₂) / m₁ := by
  rw [relaySourcePowerUpperBound_def, ← mul_relayRelayPowerLowerBound_eq_energyCost]
  field_simp [hm₁]

/-- For $h_3 > 0$, $m_1 > 0$, $m_2 > 0$, and $D > 0$, we have
$p_s^{\mathrm{up}} < E_{\mathrm{tot}} / m_1$. -/
theorem relaySourcePowerUpperBound_lt_div {h₃ E_tot m₁ m₂ D : ℝ} (hh₃ : 0 < h₃)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hD : 0 < D) :
    relaySourcePowerUpperBound h₃ E_tot m₁ m₂ D < E_tot / m₁ := by
  rw [relaySourcePowerUpperBound_def]
  have hpos := mul_pos (div_pos hm₂ hm₁) (relayRelayPowerLowerBound_pos hh₃ hm₂ hD)
  linarith

/-- Phase-1 source power lower bound $p_s^{\mathrm{lb}}$, defined for $h_1 > 0$, $m_1 > 0$,
$D > 0$, and $\varepsilon_1^{\max} \in (0, 1)$ as the unique positive solution $p_s > 0$ to
$\varepsilon_1(p_s) = \varepsilon_1^{\max}$ (Section III.C, line 521), and $0$ otherwise. -/
def relaySourcePowerLowerBound (h₁ m₁ D ε₁Max : ℝ) : ℝ := by
  classical
  exact if h : 0 < h₁ ∧ 0 < m₁ ∧ 0 < D ∧ 0 < ε₁Max ∧ ε₁Max < 1 then
    Classical.choose
      (exists_unique_power_eq_fblErr h.1 h.2.1 (mul_pos zero_lt_two h.2.2.1) h.2.2.2.1
        h.2.2.2.2)
  else
    0

/-- Positivity and exact root property of `relaySourcePowerLowerBound`:
$p_s^{\mathrm{lb}} > 0$ and $\varepsilon_1(p_s^{\mathrm{lb}}) = \varepsilon_1^{\max}$. -/
theorem relaySourcePowerLowerBound_spec {h₁ m₁ D ε₁Max : ℝ} (hh₁ : 0 < h₁) (hm₁ : 0 < m₁)
    (hD : 0 < D) (hε0 : 0 < ε₁Max) (hε1 : ε₁Max < 1) :
    0 < relaySourcePowerLowerBound h₁ m₁ D ε₁Max ∧
      relayPhase1RobotErr (relaySourcePowerLowerBound h₁ m₁ D ε₁Max) h₁ m₁ D = ε₁Max := by
  classical
  have hspec :=
    (Classical.choose_spec
      (exists_unique_power_eq_fblErr hh₁ hm₁ (mul_pos zero_lt_two hD) hε0 hε1)).1
  have heq :
      relaySourcePowerLowerBound h₁ m₁ D ε₁Max =
        Classical.choose
          (exists_unique_power_eq_fblErr hh₁ hm₁ (mul_pos zero_lt_two hD) hε0 hε1) := by
    rw [relaySourcePowerLowerBound]
    split_ifs with hcond
    · rfl
    · exact False.elim (hcond ⟨hh₁, hm₁, hD, hε0, hε1⟩)
  rw [heq, relayPhase1RobotErr_apply]
  exact hspec

/-- Monotonicity characterization of `relaySourcePowerLowerBound`: for $p_s > 0$,
$\varepsilon_1(p_s) \le \varepsilon_1^{\max} \iff p_s^{\mathrm{lb}} \le p_s$. -/
theorem relayPhase1RobotErr_le_iff_lowerBound_le {h₁ m₁ D ε₁Max pₛ : ℝ} (hh₁ : 0 < h₁)
    (hm₁ : 0 < m₁) (hD : 0 < D) (hε0 : 0 < ε₁Max) (hε1 : ε₁Max < 1) (hpₛ : 0 < pₛ) :
    relayPhase1RobotErr pₛ h₁ m₁ D ≤ ε₁Max ↔
      relaySourcePowerLowerBound h₁ m₁ D ε₁Max ≤ pₛ := by
  set pLb := relaySourcePowerLowerBound h₁ m₁ D ε₁Max
  obtain ⟨hpLb_pos, hpLb_eq⟩ := relaySourcePowerLowerBound_spec hh₁ hm₁ hD hε0 hε1
  have hpLb_fbl : fblErr (pLb * h₁) m₁ (2 * D) = ε₁Max := by
    rwa [relayPhase1RobotErr_apply] at hpLb_eq
  rw [relayPhase1RobotErr_apply, ← hpLb_fbl]
  have hanti : StrictAntiOn (fun p : ℝ ↦ fblErr (p * h₁) m₁ (2 * D)) (Ioi 0) :=
    fun x hx y hy hlt ↦
      strictAntiOn_fblErr_snr hm₁ (by positivity) (mul_pos hx hh₁) (mul_pos hy hh₁)
        (mul_lt_mul_of_pos_right hlt hh₁)
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    have hlt := hanti hpₛ hpLb_pos hgt
    linarith
  · intro hle
    rcases eq_or_lt_of_le hle with h_eq | hlt
    · rw [h_eq]
    · exact (hanti hpLb_pos hpₛ hlt).le

/-- Strict monotonicity characterization of `relaySourcePowerLowerBound`: for $p_s > 0$,
$\varepsilon_1(p_s) < \varepsilon_1^{\max} \iff p_s^{\mathrm{lb}} < p_s$. -/
theorem relayPhase1RobotErr_lt_iff_lowerBound_lt {h₁ m₁ D ε₁Max pₛ : ℝ} (hh₁ : 0 < h₁)
    (hm₁ : 0 < m₁) (hD : 0 < D) (hε0 : 0 < ε₁Max) (hε1 : ε₁Max < 1) (hpₛ : 0 < pₛ) :
    relayPhase1RobotErr pₛ h₁ m₁ D < ε₁Max ↔
      relaySourcePowerLowerBound h₁ m₁ D ε₁Max < pₛ := by
  set pLb := relaySourcePowerLowerBound h₁ m₁ D ε₁Max
  obtain ⟨hpLb_pos, hpLb_eq⟩ := relaySourcePowerLowerBound_spec hh₁ hm₁ hD hε0 hε1
  have hpLb_fbl : fblErr (pLb * h₁) m₁ (2 * D) = ε₁Max := by
    rwa [relayPhase1RobotErr_apply] at hpLb_eq
  rw [relayPhase1RobotErr_apply, ← hpLb_fbl]
  have hanti : StrictAntiOn (fun p : ℝ ↦ fblErr (p * h₁) m₁ (2 * D)) (Ioi 0) :=
    fun x hx y hy hlt ↦
      strictAntiOn_fblErr_snr hm₁ (by positivity) (mul_pos hx hh₁) (mul_pos hy hh₁)
        (mul_lt_mul_of_pos_right hlt hh₁)
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h_eq | hgt
    · rw [h_eq] at hlt
      exact lt_irrefl _ hlt
    · exact not_lt_of_gt (hanti hpₛ hpLb_pos hgt) hlt
  · exact fun hlt ↦ hanti hpLb_pos hpₛ hlt

/-- Strict Shannon-threshold lower bound on `relaySourcePowerLowerBound` when
$\varepsilon_1^{\max} < 1 / 2$: $(2^{2D / m_1} - 1) / h_1 < p_s^{\mathrm{lb}}$. -/
theorem shannon_lt_relaySourcePowerLowerBound {h₁ m₁ D ε₁Max : ℝ} (hh₁ : 0 < h₁)
    (hm₁ : 0 < m₁) (hD : 0 < D) (hε0 : 0 < ε₁Max) (hεHalf : ε₁Max < 1 / 2) :
    ((2 : ℝ) ^ (2 * D / m₁) - 1) / h₁ < relaySourcePowerLowerBound h₁ m₁ D ε₁Max := by
  obtain ⟨hpLb_pos, hpLb_eq⟩ :=
    relaySourcePowerLowerBound_spec hh₁ hm₁ hD hε0 (by linarith)
  have hlt_half : fblErr (relaySourcePowerLowerBound h₁ m₁ D ε₁Max * h₁) m₁ (2 * D) < 1 / 2 := by
    rw [← relayPhase1RobotErr_apply, hpLb_eq]
    exact hεHalf
  rw [fblErr_lt_half_iff hm₁ (mul_pos hpLb_pos hh₁)] at hlt_half
  rw [div_lt_iff₀ hh₁]
  have hpow := (Real.lt_logb_iff_rpow_lt one_lt_two
    (by positivity : 0 < 1 + relaySourcePowerLowerBound h₁ m₁ D ε₁Max * h₁)).mp hlt_half
  linarith

/-- Relay power $p_r = (E_{\mathrm{tot}} - m_1 p_s) / m_2$ determined by energy equality for a
given source power $p_s$ (Section III.C, line 521). -/
def relayRelayPowerOfSource (E_tot m₁ m₂ pₛ : ℝ) : ℝ :=
  (E_tot - m₁ * pₛ) / m₂

/-- Defining formula for `relayRelayPowerOfSource`. -/
theorem relayRelayPowerOfSource_def (E_tot m₁ m₂ pₛ : ℝ) :
    relayRelayPowerOfSource E_tot m₁ m₂ pₛ = (E_tot - m₁ * pₛ) / m₂ := by
  rw [relayRelayPowerOfSource]

/-- One-dimensional reduced objective $\bar\varepsilon_2(p_s)$ obtained by substituting
$p_r = (E_{\mathrm{tot}} - m_1 p_s) / m_2$. -/
def relayOneDimObjective (h₁ h₂ h₃ D E_tot m₁ m₂ pₛ : ℝ) : ℝ :=
  relayExpectedActuatorErr pₛ (relayRelayPowerOfSource E_tot m₁ m₂ pₛ) h₁ h₂ h₃ m₁ m₂ D

/-- Defining formula for `relayOneDimObjective`. -/
theorem relayOneDimObjective_def (h₁ h₂ h₃ D E_tot m₁ m₂ pₛ : ℝ) :
    relayOneDimObjective h₁ h₂ h₃ D E_tot m₁ m₂ pₛ =
      relayExpectedActuatorErr pₛ (relayRelayPowerOfSource E_tot m₁ m₂ pₛ) h₁ h₂ h₃ m₁ m₂ D := by
  rw [relayOneDimObjective]

/-- Continuity of `relayOneDimObjective` on $(0, E_{\mathrm{tot}} / m_1)$ for $h_1, h_2, h_3 > 0$
and $m_1, m_2 > 0$. -/
theorem continuousOn_relayOneDimObjective {h₁ h₂ h₃ m₁ m₂ : ℝ} (D E_tot : ℝ)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hh₃ : 0 < h₃) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ContinuousOn (fun pₛ ↦ relayOneDimObjective h₁ h₂ h₃ D E_tot m₁ m₂ pₛ)
      (Ioo 0 (E_tot / m₁)) := by
  have hc1 : ContinuousOn (fun x ↦ relayPhase1RobotErr x h₁ m₁ D) (Ioo 0 (E_tot / m₁)) := by
    have heq : (fun x ↦ relayPhase1RobotErr x h₁ m₁ D) = fun x ↦ fblErr (x * h₁) m₁ (2 * D) :=
      funext fun x ↦ relayPhase1RobotErr_apply x h₁ m₁ D
    rw [heq]
    refine (continuousOn_fblErr_snr m₁ (2 * D)).comp
      (continuous_id.mul continuous_const).continuousOn ?_
    intro x hx
    exact mul_pos hx.1 hh₁
  have hc2 : ContinuousOn
      (fun x ↦ relayPhase2ActuatorErr (relayRelayPowerOfSource E_tot m₁ m₂ x) h₃ m₂ D)
      (Ioo 0 (E_tot / m₁)) := by
    have heq :
        (fun x ↦ relayPhase2ActuatorErr (relayRelayPowerOfSource E_tot m₁ m₂ x) h₃ m₂ D) =
          fun x ↦ fblErr (((E_tot - m₁ * x) / m₂) * h₃) m₂ D :=
      funext fun x ↦ by rw [relayPhase2ActuatorErr_apply, relayRelayPowerOfSource_def]
    rw [heq]
    have haff : Continuous fun x : ℝ ↦ ((E_tot - m₁ * x) / m₂) * h₃ :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).div_const m₂).mul
        continuous_const
    refine (continuousOn_fblErr_snr m₂ D).comp haff.continuousOn ?_
    intro x hx
    have hmul : x * m₁ < E_tot := (lt_div_iff₀ hm₁).mp hx.2
    exact mul_pos (div_pos (by linarith) hm₂) hh₃
  have hc3 : ContinuousOn (fun x ↦ relayPhase1ActuatorErr x h₂ m₁ D) (Ioo 0 (E_tot / m₁)) := by
    have heq : (fun x ↦ relayPhase1ActuatorErr x h₂ m₁ D) = fun x ↦ fblErr (x * h₂) m₁ (2 * D) :=
      funext fun x ↦ relayPhase1ActuatorErr_apply x h₂ m₁ D
    rw [heq]
    refine (continuousOn_fblErr_snr m₁ (2 * D)).comp
      (continuous_id.mul continuous_const).continuousOn ?_
    intro x hx
    exact mul_pos hx.1 hh₂
  have heq_obj :
      (fun x ↦ relayOneDimObjective h₁ h₂ h₃ D E_tot m₁ m₂ x) =
        fun x ↦
          ((1 - relayPhase1RobotErr x h₁ m₁ D) *
              relayPhase2ActuatorErr (relayRelayPowerOfSource E_tot m₁ m₂ x) h₃ m₂ D +
            relayPhase1RobotErr x h₁ m₁ D) *
          relayPhase1ActuatorErr x h₂ m₁ D :=
    funext fun x ↦ by rw [relayOneDimObjective_def, relayExpectedActuatorErr_def]
  rw [heq_obj]
  exact (((continuousOn_const.sub hc1).mul hc2).add hc1).mul hc3

/-- Power bounds (`\label{sdewfr}`, lines 509--521): for any feasible tuple
$(m_1, m_2, p_s, p_r)$ with meaningful phase-2 decoding ($\varepsilon_2 < 1 / 2$) and
$\varepsilon_1^{\max} \in (0, 1)$, we have $p_r^{\mathrm{lb}} < p_r$ and
$p_s^{\mathrm{lb}} \le p_s < p_s^{\mathrm{up}}$. -/
theorem relay_power_bounds_of_feasible {h₁ h₂ h₃ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ}
    {pₛ pᵣ : ℝ} (hh₁ : 0 < h₁) (hh₃ : 0 < h₃) (hD : 0 < D) (hε0 : 0 < ε₁Max)
    (hε1 : ε₁Max < 1) (hfeas : RelayFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ pₛ pᵣ)
    (hε₂ : relayPhase2ActuatorErr pᵣ h₃ m₂ D < 1 / 2) :
    relayRelayPowerLowerBound h₃ m₂ D < pᵣ ∧
      relaySourcePowerLowerBound h₁ m₁ D ε₁Max ≤ pₛ ∧
      pₛ < relaySourcePowerUpperBound h₃ E_tot m₁ m₂ D := by
  rcases hfeas with ⟨hm₁, hm₂, _, hpₛ, hpᵣ, hε₁, hE⟩
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  have hpᵣ_lb : relayRelayPowerLowerBound h₃ m₂ D < pᵣ := by
    rw [relayPhase2ActuatorErr_apply, fblErr_lt_half_iff hm₂_pos (mul_pos hpᵣ hh₃)] at hε₂
    rw [relayRelayPowerLowerBound_def, div_lt_iff₀ hh₃]
    have hpow := (Real.lt_logb_iff_rpow_lt one_lt_two
      (by positivity : 0 < 1 + pᵣ * h₃)).mp hε₂
    linarith
  have hpₛ_lb : relaySourcePowerLowerBound h₁ m₁ D ε₁Max ≤ pₛ :=
    (relayPhase1RobotErr_le_iff_lowerBound_le hh₁ hm₁_pos hD hε0 hε1 hpₛ).mp hε₁
  have hpₛ_ub : pₛ < relaySourcePowerUpperBound h₃ E_tot m₁ m₂ D := by
    rw [relaySourcePowerUpperBound_def]
    have hm₂_mul := mul_lt_mul_of_pos_left hpᵣ_lb hm₂_pos
    have hsum_lt : (m₁ : ℝ) * pₛ + (m₂ : ℝ) * relayRelayPowerLowerBound h₃ m₂ D < E_tot := by
      linarith
    have hdiv := div_lt_div_of_pos_right hsum_lt hm₁_pos
    have hsplit :
        ((m₁ : ℝ) * pₛ + (m₂ : ℝ) * relayRelayPowerLowerBound h₃ m₂ D) / (m₁ : ℝ) =
          pₛ + ((m₂ : ℝ) / (m₁ : ℝ)) * relayRelayPowerLowerBound h₃ m₂ D := by
      field_simp [hm₁_pos.ne']
    linarith
  exact ⟨hpᵣ_lb, hpₛ_lb, hpₛ_ub⟩

/-- Under energy equality $m_1 p_s + m_2 p_r = E_{\mathrm{tot}}$, the phase-2 error satisfies
$\varepsilon_2 \le 1 / 2$ iff $p_s \le p_s^{\mathrm{up}}$. -/
theorem relayPhase2ActuatorErr_le_half_iff_le_upperBound {h₃ E_tot m₁ m₂ D pₛ : ℝ}
    (hh₃ : 0 < h₃) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hpₛ_lt : pₛ < E_tot / m₁) :
    relayPhase2ActuatorErr (relayRelayPowerOfSource E_tot m₁ m₂ pₛ) h₃ m₂ D ≤ 1 / 2 ↔
      pₛ ≤ relaySourcePowerUpperBound h₃ E_tot m₁ m₂ D := by
  have hpᵣ_pos : 0 < relayRelayPowerOfSource E_tot m₁ m₂ pₛ := by
    rw [relayRelayPowerOfSource_def]
    have hmul : pₛ * m₁ < E_tot := (lt_div_iff₀ hm₁).mp hpₛ_lt
    exact div_pos (by linarith) hm₂
  rw [relayPhase2ActuatorErr_apply, fblErr_le_half_iff hm₂ (mul_pos hpᵣ_pos hh₃),
    Real.le_logb_iff_rpow_le one_lt_two
      (by positivity : 0 < 1 + relayRelayPowerOfSource E_tot m₁ m₂ pₛ * h₃)]
  rw [relayRelayPowerOfSource_def, relaySourcePowerUpperBound_def, relayRelayPowerLowerBound_def]
  constructor
  · intro hle
    have h1 : ((2 : ℝ) ^ (D / m₂) - 1) / h₃ ≤ (E_tot - m₁ * pₛ) / m₂ :=
      (div_le_iff₀ hh₃).mpr (by linarith)
    have h2 : (((2 : ℝ) ^ (D / m₂) - 1) / h₃) * m₂ ≤ E_tot - m₁ * pₛ :=
      (le_div_iff₀ hm₂).mp h1
    have h4 : pₛ ≤ (E_tot - m₂ * (((2 : ℝ) ^ (D / m₂) - 1) / h₃)) / m₁ :=
      (le_div_iff₀ hm₁).mpr (by linarith)
    have h5 : (E_tot - m₂ * (((2 : ℝ) ^ (D / m₂) - 1) / h₃)) / m₁ =
        E_tot / m₁ - (m₂ / m₁) * (((2 : ℝ) ^ (D / m₂) - 1) / h₃) := by
      field_simp [hm₁.ne']
    linarith
  · intro hle
    have h5 : E_tot / m₁ - (m₂ / m₁) * (((2 : ℝ) ^ (D / m₂) - 1) / h₃) =
        (E_tot - m₂ * (((2 : ℝ) ^ (D / m₂) - 1) / h₃)) / m₁ := by
      field_simp [hm₁.ne']
    have h4 : pₛ * m₁ ≤ E_tot - m₂ * (((2 : ℝ) ^ (D / m₂) - 1) / h₃) :=
      (le_div_iff₀ hm₁).mp (by linarith)
    have h2 : (((2 : ℝ) ^ (D / m₂) - 1) / h₃) * m₂ ≤ E_tot - m₁ * pₛ := by linarith
    have h1 : ((2 : ℝ) ^ (D / m₂) - 1) / h₃ ≤ (E_tot - m₁ * pₛ) / m₂ :=
      (le_div_iff₀ hm₂).mpr h2
    have h0 := (div_le_iff₀ hh₃).mp h1
    linarith

/-! ### Coupled Iterative Blocklength Bounds -/

/-- Energy-cost inequality for any feasible relay allocation when $\varepsilon_1^{\max} < 1 / 2$
and $\varepsilon_2 < 1 / 2$:
$g_{h_1, 2D}(m_1) < m_1 p_s$, $g_{h_3, D}(m_2) < m_2 p_r$, and
$g_{h_1, 2D}(m_1) + g_{h_3, D}(m_2) < E_{\mathrm{tot}}$. -/
theorem relay_energyCost_lt_of_feasible {h₁ h₂ h₃ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ}
    {pₛ pᵣ : ℝ} (hh₁ : 0 < h₁) (hh₃ : 0 < h₃) (hεHalf : ε₁Max < 1 / 2)
    (hfeas : RelayFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ pₛ pᵣ)
    (hε₂ : relayPhase2ActuatorErr pᵣ h₃ m₂ D < 1 / 2) :
    energyCost h₁ (2 * D) m₁ < (m₁ : ℝ) * pₛ ∧
      energyCost h₃ D m₂ < (m₂ : ℝ) * pᵣ ∧
      energyCost h₁ (2 * D) m₁ + energyCost h₃ D m₂ < E_tot := by
  rcases hfeas with ⟨hm₁, hm₂, _, hpₛ, hpᵣ, hε₁, hE⟩
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  have hε₁_half : fblErr (pₛ * h₁) m₁ (2 * D) < 1 / 2 := by
    rw [← relayPhase1RobotErr_apply]
    exact lt_of_le_of_lt hε₁ hεHalf
  have h1 : energyCost h₁ (2 * D) m₁ < (m₁ : ℝ) * pₛ := by
    rw [fblErr_lt_half_iff hm₁_pos (mul_pos hpₛ hh₁)] at hε₁_half
    have hpow := (Real.lt_logb_iff_rpow_lt one_lt_two
      (by positivity : 0 < 1 + pₛ * h₁)).mp hε₁_half
    have hp_gt : ((2 : ℝ) ^ (2 * D / (m₁ : ℝ)) - 1) / h₁ < pₛ :=
      (div_lt_iff₀ hh₁).mpr (by linarith)
    calc energyCost h₁ (2 * D) m₁
        = (m₁ : ℝ) * (((2 : ℝ) ^ (2 * D / (m₁ : ℝ)) - 1) / h₁) := by
          rw [energyCost_def]
          ring
      _ < (m₁ : ℝ) * pₛ := mul_lt_mul_of_pos_left hp_gt hm₁_pos
  have h2 : energyCost h₃ D m₂ < (m₂ : ℝ) * pᵣ := by
    rw [relayPhase2ActuatorErr_apply, fblErr_lt_half_iff hm₂_pos (mul_pos hpᵣ hh₃)] at hε₂
    have hpow := (Real.lt_logb_iff_rpow_lt one_lt_two
      (by positivity : 0 < 1 + pᵣ * h₃)).mp hε₂
    have hp_gt : ((2 : ℝ) ^ (D / (m₂ : ℝ)) - 1) / h₃ < pᵣ :=
      (div_lt_iff₀ hh₃).mpr (by linarith)
    calc energyCost h₃ D m₂
        = (m₂ : ℝ) * (((2 : ℝ) ^ (D / (m₂ : ℝ)) - 1) / h₃) := by
          rw [energyCost_def]
          ring
      _ < (m₂ : ℝ) * pᵣ := mul_lt_mul_of_pos_left hp_gt hm₂_pos
  exact ⟨h1, h2, lt_of_lt_of_le (add_lt_add h1 h2) hE⟩

/-- Smallest blocklength $m \in [1, B]$ whose energy cost satisfies $g_{h, D}(m) < E$ (defaulting
to `max 1 B` when no $m \in [1, B]$ satisfies the strict inequality). -/
def minBlocklengthBelow (h D E : ℝ) (B : ℕ) : ℕ := by
  classical
  exact if hex : ∃ m : ℕ, 1 ≤ m ∧ m ≤ B ∧ energyCost h D m < E then
    Nat.find hex
  else
    max 1 B

/-- Unconditional positivity `1 ≤ minBlocklengthBelow h D E B`. -/
theorem one_le_minBlocklengthBelow (h D E : ℝ) (B : ℕ) :
    1 ≤ minBlocklengthBelow h D E B := by
  classical
  rw [minBlocklengthBelow]
  split_ifs with hex
  · exact (Nat.find_spec hex).1
  · exact le_max_left 1 B

/-- Lower and upper bounds on `minBlocklengthBelow`: when $1 \le B$, we have
$1 \le \text{minBlocklengthBelow} \le B$. -/
theorem minBlocklengthBelow_bounds (h D E : ℝ) {B : ℕ} (hB : 1 ≤ B) :
    1 ≤ minBlocklengthBelow h D E B ∧ minBlocklengthBelow h D E B ≤ B := by
  classical
  rw [minBlocklengthBelow]
  split_ifs with hex
  · have hspec := Nat.find_spec hex
    exact ⟨hspec.1, hspec.2.1⟩
  · exact ⟨le_max_left 1 B, by omega⟩

/-- Soundness of `minBlocklengthBelow`: any integer $m \in [1, B]$ with $g_{h, D}(m) < E$
satisfies $\text{minBlocklengthBelow}(h, D, E, B) \le m$. -/
theorem minBlocklengthBelow_le_of_lt {h D E : ℝ} {B m : ℕ} (hm₁ : 1 ≤ m) (hmB : m ≤ B)
    (hlt : energyCost h D m < E) :
    minBlocklengthBelow h D E B ≤ m := by
  classical
  rw [minBlocklengthBelow]
  split_ifs with hex
  · exact Nat.find_min' hex ⟨hm₁, hmB, hlt⟩
  · exact False.elim (hex ⟨m, hm₁, hmB, hlt⟩)

/-- Antitonicity of `minBlocklengthBelow` with respect to the energy budget $E$: if $E_1 \le E_2$,
then $\text{minBlocklengthBelow}(h, D, E_2, B) \le \text{minBlocklengthBelow}(h, D, E_1, B)$. -/
theorem minBlocklengthBelow_anti_energy (h D : ℝ) {E₁ E₂ : ℝ} {B : ℕ} (hB : 1 ≤ B)
    (hE : E₁ ≤ E₂) :
    minBlocklengthBelow h D E₂ B ≤ minBlocklengthBelow h D E₁ B := by
  classical
  have h2_le_B := (minBlocklengthBelow_bounds h D E₂ hB).2
  conv_rhs => rw [minBlocklengthBelow]
  split_ifs with hex₁
  · have hspec := Nat.find_spec hex₁
    exact minBlocklengthBelow_le_of_lt hspec.1 hspec.2.1 (by linarith [hspec.2.2])
  · exact le_trans h2_le_B (le_max_right 1 B)

/-- Initial lower bound $m_1^{\mathrm{lb}(0)}$ for $m_1$ in the relay-assisted scheme
(Section III.C, line 507), using combined packet size $2D$ and channel gain $h_1$. -/
def relayInitialM1Lb (h₁ D E_tot : ℝ) (M : ℕ) : ℕ :=
  minBlocklengthBelow h₁ (2 * D) E_tot (M - 1)

/-- Defining formula for `relayInitialM1Lb`. -/
theorem relayInitialM1Lb_def (h₁ D E_tot : ℝ) (M : ℕ) :
    relayInitialM1Lb h₁ D E_tot M = minBlocklengthBelow h₁ (2 * D) E_tot (M - 1) := by
  rw [relayInitialM1Lb]

/-- Initial lower bound $m_2^{\mathrm{lb}(0)}$ for $m_2$ in the relay-assisted scheme
(Section III.C, line 507), using packet size $D$ and relay channel gain $h_3$. -/
def relayInitialM2Lb (h₃ D E_tot : ℝ) (M : ℕ) : ℕ :=
  minBlocklengthBelow h₃ D E_tot (M - 1)

/-- Defining formula for `relayInitialM2Lb`. -/
theorem relayInitialM2Lb_def (h₃ D E_tot : ℝ) (M : ℕ) :
    relayInitialM2Lb h₃ D E_tot M = minBlocklengthBelow h₃ D E_tot (M - 1) := by
  rw [relayInitialM2Lb]

/-- Generic coupled iterative lower-bound sequence for channel `(hA, D_A)` coupled with
complement channel `(hB, D_B)`. -/
def relayGenLbSeq (hA DA hB DB E_tot : ℝ) (M : ℕ) : ℕ → ℕ
  | 0 => min (minBlocklengthBelow hA DA E_tot (M - 1))
      (M - minBlocklengthBelow hB DB E_tot (M - 1))
  | n + 1 =>
      let prev := relayGenLbSeq hA DA hB DB E_tot M n
      minBlocklengthBelow hA DA
        (E_tot - energyCost hB DB (M - prev : ℕ))
        (M - minBlocklengthBelow hB DB E_tot (M - 1))

/-- Coupled iterative lower-bound sequence $m_1^{\mathrm{lb}(n)}$ for $m_1$ in the relay-assisted
scheme (Section III.C, line 507), bounded above by $M - m_2^{\mathrm{lb}(0)}$. -/
def relayM1LbSeq (h₁ h₃ D E_tot : ℝ) (M : ℕ) : ℕ → ℕ :=
  relayGenLbSeq h₁ (2 * D) h₃ D E_tot M

/-- Coupled iterative lower-bound sequence $m_2^{\mathrm{lb}(n)}$ for $m_2$ in the relay-assisted
scheme (Section III.C, line 507), bounded above by $M - m_1^{\mathrm{lb}(0)}$. -/
def relayM2LbSeq (h₁ h₃ D E_tot : ℝ) (M : ℕ) : ℕ → ℕ :=
  relayGenLbSeq h₃ D h₁ (2 * D) E_tot M

private theorem relayGenLbSeq_bounds (hA DA hB DB E_tot : ℝ) {M : ℕ} (hM : 2 ≤ M)
    (hcap : 1 ≤ M - minBlocklengthBelow hB DB E_tot (M - 1)) (n : ℕ) :
    1 ≤ relayGenLbSeq hA DA hB DB E_tot M n ∧
      relayGenLbSeq hA DA hB DB E_tot M n ≤ M - minBlocklengthBelow hB DB E_tot (M - 1) := by
  cases n with
  | zero =>
      simp only [relayGenLbSeq]
      have hb := minBlocklengthBelow_bounds hA DA E_tot (B := M - 1) (by omega)
      exact ⟨le_min hb.1 hcap, min_le_right _ _⟩
  | succ _ =>
      simp only [relayGenLbSeq]
      exact minBlocklengthBelow_bounds _ _ _ hcap

private theorem monotone_relayGenLbSeq {hA DA hB DB E_tot : ℝ} {M : ℕ} (hhB : 0 < hB)
    (hDB : 0 < DB) (hM : 2 ≤ M)
    (hcap : 1 ≤ M - minBlocklengthBelow hB DB E_tot (M - 1)) :
    Monotone (relayGenLbSeq hA DA hB DB E_tot M) := by
  classical
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero =>
      simp only [relayGenLbSeq]
      set m0 := min (minBlocklengthBelow hA DA E_tot (M - 1))
        (M - minBlocklengthBelow hB DB E_tot (M - 1))
      have hm0_le : m0 ≤ M - minBlocklengthBelow hB DB E_tot (M - 1) := min_le_right _ _
      have h1 := (minBlocklengthBelow_bounds hB DB E_tot (B := M - 1) (by omega)).1
      have hcost_pos : 0 < energyCost hB DB (M - m0 : ℕ) :=
        energyCost_pos hhB hDB (Nat.cast_pos.mpr (by omega))
      rw [minBlocklengthBelow]
      split_ifs with hex
      · have hspec := Nat.find_spec hex
        have hinit_le : minBlocklengthBelow hA DA E_tot (M - 1) ≤ Nat.find hex :=
          minBlocklengthBelow_le_of_lt hspec.1 (by have := hspec.2.1; omega)
            (by linarith [hspec.2.2])
        exact le_trans (min_le_left _ _) hinit_le
      · omega
  | succ k ih =>
      change relayGenLbSeq hA DA hB DB E_tot M (k + 1) ≤
        relayGenLbSeq hA DA hB DB E_tot M (k + 2)
      have hbk1 := relayGenLbSeq_bounds hA DA hB DB E_tot hM hcap (k + 1)
      have h1 := (minBlocklengthBelow_bounds hB DB E_tot (B := M - 1) (by omega)).1
      set ak := relayGenLbSeq hA DA hB DB E_tot M k
      set ak1 := relayGenLbSeq hA DA hB DB E_tot M (k + 1)
      have hsub_le : ((M - ak1 : ℕ) : ℝ) ≤ ((M - ak : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.sub_le_sub_left ih M)
      have hsub_pos : 0 < ((M - ak1 : ℕ) : ℝ) := by
        have := hbk1.2
        exact Nat.cast_pos.mpr (by omega)
      have hcost_le :
          energyCost hB DB (M - ak : ℕ) ≤ energyCost hB DB (M - ak1 : ℕ) := by
        rcases eq_or_lt_of_le hsub_le with heq | hlt
        · rw [heq]
        · exact (strictAntiOn_energyCost hhB hDB hsub_pos (lt_trans hsub_pos hlt) hlt).le
      exact minBlocklengthBelow_anti_energy hA DA hcap (by linarith)

/-- Unconditional positivity `1 ≤ relayM1LbSeq` when `1 ≤ M - m_2^{lb(0)}`. -/
theorem one_le_relayM1LbSeq (h₁ h₃ D E_tot : ℝ) {M : ℕ}
    (hcap : 1 ≤ M - relayInitialM2Lb h₃ D E_tot M) (n : ℕ) :
    1 ≤ relayM1LbSeq h₁ h₃ D E_tot M n := by
  cases n with
  | zero =>
      simp only [relayM1LbSeq, relayGenLbSeq]
      exact le_min (one_le_minBlocklengthBelow _ _ _ _) hcap
  | succ _ =>
      simp only [relayM1LbSeq, relayGenLbSeq]
      exact one_le_minBlocklengthBelow _ _ _ _

/-- When $1 \le M - m_2^{\mathrm{lb}(0)}$, every term of `relayM1LbSeq` lies in
$[1, M - m_2^{\mathrm{lb}(0)}]$. -/
theorem relayM1LbSeq_bounds (h₁ h₃ D E_tot : ℝ) {M : ℕ} (hM : 2 ≤ M)
    (hcap : 1 ≤ M - relayInitialM2Lb h₃ D E_tot M) (n : ℕ) :
    1 ≤ relayM1LbSeq h₁ h₃ D E_tot M n ∧
      relayM1LbSeq h₁ h₃ D E_tot M n ≤ M - relayInitialM2Lb h₃ D E_tot M :=
  relayGenLbSeq_bounds h₁ (2 * D) h₃ D E_tot hM hcap n

/-- When $1 \le M - m_1^{\mathrm{lb}(0)}$, every term of `relayM2LbSeq` lies in
$[1, M - m_1^{\mathrm{lb}(0)}]$. -/
theorem relayM2LbSeq_bounds (h₁ h₃ D E_tot : ℝ) {M : ℕ} (hM : 2 ≤ M)
    (hcap : 1 ≤ M - relayInitialM1Lb h₁ D E_tot M) (n : ℕ) :
    1 ≤ relayM2LbSeq h₁ h₃ D E_tot M n ∧
      relayM2LbSeq h₁ h₃ D E_tot M n ≤ M - relayInitialM1Lb h₁ D E_tot M :=
  relayGenLbSeq_bounds h₃ D h₁ (2 * D) E_tot hM hcap n

/-- Monotonicity of the iterative sequence `relayM1LbSeq` for $h_3 > 0$, $D > 0$, and
$1 \le M - m_2^{\mathrm{lb}(0)}$. -/
theorem monotone_relayM1LbSeq {h₁ h₃ D E_tot : ℝ} {M : ℕ} (hh₃ : 0 < h₃) (hD : 0 < D)
    (hM : 2 ≤ M) (hcap : 1 ≤ M - relayInitialM2Lb h₃ D E_tot M) :
    Monotone (relayM1LbSeq h₁ h₃ D E_tot M) :=
  monotone_relayGenLbSeq hh₃ hD hM hcap

/-- Monotonicity of the iterative sequence `relayM2LbSeq` for $h_1 > 0$, $D > 0$, and
$1 \le M - m_1^{\mathrm{lb}(0)}$. -/
theorem monotone_relayM2LbSeq {h₁ h₃ D E_tot : ℝ} {M : ℕ} (hh₁ : 0 < h₁) (hD : 0 < D)
    (hM : 2 ≤ M) (hcap : 1 ≤ M - relayInitialM1Lb h₁ D E_tot M) :
    Monotone (relayM2LbSeq h₁ h₃ D E_tot M) :=
  monotone_relayGenLbSeq hh₁ (by positivity) hM hcap

/-- Finite-step stabilization of `relayM1LbSeq` within at most $M$ steps (cf.
`exists_eq_succ_of_monotone_le`). -/
theorem relayM1LbSeq_stabilizes {h₁ h₃ D E_tot : ℝ} {M : ℕ} (hh₃ : 0 < h₃) (hD : 0 < D)
    (hM : 2 ≤ M) (hcap : 1 ≤ M - relayInitialM2Lb h₃ D E_tot M) :
    ∃ n ≤ M - relayM1LbSeq h₁ h₃ D E_tot M 0,
      relayM1LbSeq h₁ h₃ D E_tot M n = relayM1LbSeq h₁ h₃ D E_tot M (n + 1) :=
  exists_eq_succ_of_monotone_le (monotone_relayM1LbSeq hh₃ hD hM hcap) fun n ↦
    le_trans (relayM1LbSeq_bounds h₁ h₃ D E_tot hM hcap n).2 (Nat.sub_le M _)

/-- Finite-step stabilization of `relayM2LbSeq` within at most $M$ steps. -/
theorem relayM2LbSeq_stabilizes {h₁ h₃ D E_tot : ℝ} {M : ℕ} (hh₁ : 0 < h₁) (hD : 0 < D)
    (hM : 2 ≤ M) (hcap : 1 ≤ M - relayInitialM1Lb h₁ D E_tot M) :
    ∃ n ≤ M - relayM2LbSeq h₁ h₃ D E_tot M 0,
      relayM2LbSeq h₁ h₃ D E_tot M n = relayM2LbSeq h₁ h₃ D E_tot M (n + 1) :=
  exists_eq_succ_of_monotone_le (monotone_relayM2LbSeq hh₁ hD hM hcap) fun n ↦
    le_trans (relayM2LbSeq_bounds h₁ h₃ D E_tot hM hcap n).2 (Nat.sub_le M _)

/-- Converged iterative lower bound $m_1^{\mathrm{lb}} = m_1^{\mathrm{lb}(M)}$ on $m_1$
(Section III.C, line 507). -/
def relayM1Lb (h₁ h₃ D E_tot : ℝ) (M : ℕ) : ℕ :=
  relayM1LbSeq h₁ h₃ D E_tot M M

/-- Defining formula for `relayM1Lb`. -/
theorem relayM1Lb_def (h₁ h₃ D E_tot : ℝ) (M : ℕ) :
    relayM1Lb h₁ h₃ D E_tot M = relayM1LbSeq h₁ h₃ D E_tot M M := by
  rw [relayM1Lb]

/-- Converged iterative lower bound $m_2^{\mathrm{lb}} = m_2^{\mathrm{lb}(M)}$ on $m_2$
(Section III.C, line 507). -/
def relayM2Lb (h₁ h₃ D E_tot : ℝ) (M : ℕ) : ℕ :=
  relayM2LbSeq h₁ h₃ D E_tot M M

/-- Defining formula for `relayM2Lb`. -/
theorem relayM2Lb_def (h₁ h₃ D E_tot : ℝ) (M : ℕ) :
    relayM2Lb h₁ h₃ D E_tot M = relayM2LbSeq h₁ h₃ D E_tot M M := by
  rw [relayM2Lb]

/-- Upper bound $m_1^{\mathrm{ub}} = M - m_2^{\mathrm{lb}}$ on $m_1$ (Section III.C, line 507). -/
def relayM1Ub (h₁ h₃ D E_tot : ℝ) (M : ℕ) : ℕ :=
  M - relayM2Lb h₁ h₃ D E_tot M

/-- Defining formula for `relayM1Ub`. -/
theorem relayM1Ub_def (h₁ h₃ D E_tot : ℝ) (M : ℕ) :
    relayM1Ub h₁ h₃ D E_tot M = M - relayM2Lb h₁ h₃ D E_tot M := by
  rw [relayM1Ub]

/-- Given-$m_1$ lower bound $\tilde m_2^{\mathrm{lb}}(m_1)$ on $m_2$ from
$E_{\mathrm{tot}} - m_1 p_s^{\mathrm{lb}} \ge g_{h_3, D}(m_2)$ (Algorithm `\label{hgjoijojoj}`,
line 545). -/
def relayGivenM1M2Lb (h₁ h₃ D E_tot ε₁Max : ℝ) (M m₁ : ℕ) : ℕ :=
  minBlocklengthBelow h₃ D
    (E_tot - (m₁ : ℝ) * relaySourcePowerLowerBound h₁ m₁ D ε₁Max)
    (M - m₁)

/-- Defining formula for `relayGivenM1M2Lb`. -/
theorem relayGivenM1M2Lb_def (h₁ h₃ D E_tot ε₁Max : ℝ) (M m₁ : ℕ) :
    relayGivenM1M2Lb h₁ h₃ D E_tot ε₁Max M m₁ =
      minBlocklengthBelow h₃ D
        (E_tot - (m₁ : ℝ) * relaySourcePowerLowerBound h₁ m₁ D ε₁Max)
        (M - m₁) := by
  rw [relayGivenM1M2Lb]

/-- Soundness of the blocklength bounds (`\label{hgjoijojoj}`, lines 507 & 545): for any
feasible tuple $(m_1, m_2, p_s, p_r)$ with $\varepsilon_1^{\max} \in (0, 1/2)$ and
$\varepsilon_2 < 1/2$, we have
$m_1^{\mathrm{lb}} \le m_1 \le m_1^{\mathrm{ub}}$,
$m_2^{\mathrm{lb}} \le m_2 \le M - m_1$, and
$\tilde m_2^{\mathrm{lb}}(m_1) \le m_2 \le M - m_1$. -/
theorem relay_blocklength_bounds_of_feasible {h₁ h₂ h₃ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ}
    {pₛ pᵣ : ℝ} (hh₁ : 0 < h₁) (hh₃ : 0 < h₃) (hD : 0 < D) (hε0 : 0 < ε₁Max)
    (hεHalf : ε₁Max < 1 / 2) (hfeas : RelayFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ pₛ pᵣ)
    (hε₂ : relayPhase2ActuatorErr pᵣ h₃ m₂ D < 1 / 2) :
    relayM1Lb h₁ h₃ D E_tot M ≤ m₁ ∧
      m₁ ≤ relayM1Ub h₁ h₃ D E_tot M ∧
      relayM2Lb h₁ h₃ D E_tot M ≤ m₂ ∧
      relayGivenM1M2Lb h₁ h₃ D E_tot ε₁Max M m₁ ≤ m₂ ∧
      m₂ ≤ M - m₁ := by
  obtain ⟨hcost₁, hcost₂, hcost_sum⟩ :=
    relay_energyCost_lt_of_feasible hh₁ hh₃ hεHalf hfeas hε₂
  obtain ⟨_, hpₛ_lb, _⟩ :=
    relay_power_bounds_of_feasible hh₁ hh₃ hD hε0 (by linarith) hfeas hε₂
  rcases hfeas with ⟨hm₁, hm₂, hsum, _, _, _, hE⟩
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  have hcost₁_pos : 0 < energyCost h₁ (2 * D) m₁ := energyCost_pos hh₁ (by positivity) hm₁_pos
  have hcost₂_pos : 0 < energyCost h₃ D m₂ := energyCost_pos hh₃ hD hm₂_pos
  have hinit1 : minBlocklengthBelow h₁ (2 * D) E_tot (M - 1) ≤ m₁ :=
    minBlocklengthBelow_le_of_lt hm₁ (by omega) (by linarith)
  have hinit2 : minBlocklengthBelow h₃ D E_tot (M - 1) ≤ m₂ :=
    minBlocklengthBelow_le_of_lt hm₂ (by omega) (by linarith)
  have hseq1 : ∀ n : ℕ, relayM1LbSeq h₁ h₃ D E_tot M n ≤ m₁ := by
    intro n
    induction n with
    | zero =>
        simp only [relayM1LbSeq, relayGenLbSeq]
        exact le_trans (min_le_left _ _) hinit1
    | succ k ih =>
        change relayGenLbSeq h₁ (2 * D) h₃ D E_tot M (k + 1) ≤ m₁
        have hm₂_le_subR : (m₂ : ℝ) ≤ ((M - relayM1LbSeq h₁ h₃ D E_tot M k : ℕ) : ℝ) :=
          Nat.cast_le.mpr (by omega)
        have hcost_sub_le :
            energyCost h₃ D (M - relayM1LbSeq h₁ h₃ D E_tot M k : ℕ) ≤ energyCost h₃ D m₂ := by
          rcases eq_or_lt_of_le hm₂_le_subR with heq | hlt
          · rw [← heq]
          · exact (strictAntiOn_energyCost hh₃ hD hm₂_pos (lt_trans hm₂_pos hlt) hlt).le
        dsimp only [relayM1LbSeq] at hcost_sub_le
        exact minBlocklengthBelow_le_of_lt hm₁ (by omega) (by linarith)
  have hseq2 : ∀ n : ℕ, relayM2LbSeq h₁ h₃ D E_tot M n ≤ m₂ := by
    intro n
    induction n with
    | zero =>
        simp only [relayM2LbSeq, relayGenLbSeq]
        exact le_trans (min_le_left _ _) hinit2
    | succ k ih =>
        change relayGenLbSeq h₃ D h₁ (2 * D) E_tot M (k + 1) ≤ m₂
        have hm₁_le_subR : (m₁ : ℝ) ≤ ((M - relayM2LbSeq h₁ h₃ D E_tot M k : ℕ) : ℝ) :=
          Nat.cast_le.mpr (by omega)
        have hcost_sub_le :
            energyCost h₁ (2 * D) (M - relayM2LbSeq h₁ h₃ D E_tot M k : ℕ) ≤
              energyCost h₁ (2 * D) m₁ := by
          rcases eq_or_lt_of_le hm₁_le_subR with heq | hlt
          · rw [← heq]
          · exact (strictAntiOn_energyCost hh₁ (by positivity) hm₁_pos
              (lt_trans hm₁_pos hlt) hlt).le
        dsimp only [relayM2LbSeq] at hcost_sub_le
        exact minBlocklengthBelow_le_of_lt hm₂ (by omega) (by linarith)
  have hgiven_m2 : relayGivenM1M2Lb h₁ h₃ D E_tot ε₁Max M m₁ ≤ m₂ := by
    rw [relayGivenM1M2Lb_def]
    have hmul_le := mul_le_mul_of_nonneg_left hpₛ_lb hm₁_pos.le
    exact minBlocklengthBelow_le_of_lt hm₂ (by omega) (by linarith)
  have hm₁_lb : relayM1Lb h₁ h₃ D E_tot M ≤ m₁ := hseq1 M
  have hm₂_lb : relayM2Lb h₁ h₃ D E_tot M ≤ m₂ := hseq2 M
  exact ⟨hm₁_lb, by rw [relayM1Ub_def]; omega, hm₂_lb, hgiven_m2, by omega⟩

/-! ### Exact One-Dimensional Search Reduction (`\label{idefrefwpro}` & `\label{hgjoijojoj}`) -/

/-- Exact equivalence between feasibility for fixed `(m₁, m₂)` with energy equality
$m_1 p_s + m_2 p_r = E_{\mathrm{tot}}$ and membership
$p_s \in [p_s^{\mathrm{lb}}, E_{\mathrm{tot}} / m_1)$ (when $\varepsilon_1^{\max} \in (0, 1)$). -/
theorem relayFeasible_and_energy_eq_iff {h₁ h₂ h₃ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ}
    {pₛ pᵣ : ℝ} (hh₁ : 0 < h₁) (hD : 0 < D) (hε0 : 0 < ε₁Max) (hε1 : ε₁Max < 1) :
    (RelayFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ pₛ pᵣ ∧
        (m₁ : ℝ) * pₛ + (m₂ : ℝ) * pᵣ = E_tot) ↔
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ + m₂ ≤ M ∧
        relaySourcePowerLowerBound h₁ m₁ D ε₁Max ≤ pₛ ∧
        pₛ < E_tot / (m₁ : ℝ) ∧
        pᵣ = relayRelayPowerOfSource E_tot (m₁ : ℝ) (m₂ : ℝ) pₛ := by
  constructor
  · rintro ⟨⟨hm₁, hm₂, hsum, hpₛ, hpᵣ, hε₁, _⟩, hE_eq⟩
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
    have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
    have hpₛ_lb := (relayPhase1RobotErr_le_iff_lowerBound_le hh₁ hm₁_pos hD hε0 hε1 hpₛ).mp hε₁
    have hpₛ_lt : pₛ < E_tot / (m₁ : ℝ) := by
      rw [lt_div_iff₀ hm₁_pos]
      have := mul_pos hm₂_pos hpᵣ
      linarith
    have hpᵣ_eq : pᵣ = relayRelayPowerOfSource E_tot (m₁ : ℝ) (m₂ : ℝ) pₛ := by
      rw [relayRelayPowerOfSource_def, eq_div_iff hm₂_pos.ne']
      linarith
    exact ⟨hm₁, hm₂, hsum, hpₛ_lb, hpₛ_lt, hpᵣ_eq⟩
  · rintro ⟨hm₁, hm₂, hsum, hpₛ_lb, hpₛ_lt, hpᵣ_eq⟩
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
    have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
    obtain ⟨hpLb_pos, _⟩ := relaySourcePowerLowerBound_spec hh₁ hm₁_pos hD hε0 hε1
    have hpₛ : 0 < pₛ := lt_of_lt_of_le hpLb_pos hpₛ_lb
    have hE_eq : (m₁ : ℝ) * pₛ + (m₂ : ℝ) * pᵣ = E_tot := by
      rw [hpᵣ_eq, relayRelayPowerOfSource_def]
      field_simp [hm₂_pos.ne']
      ring
    have hpᵣ : 0 < pᵣ := by
      rw [hpᵣ_eq, relayRelayPowerOfSource_def]
      have hmul_lt : pₛ * (m₁ : ℝ) < E_tot := (lt_div_iff₀ hm₁_pos).mp hpₛ_lt
      exact div_pos (by linarith) hm₂_pos
    have hε₁ := (relayPhase1RobotErr_le_iff_lowerBound_le hh₁ hm₁_pos hD hε0 hε1 hpₛ).mpr hpₛ_lb
    exact ⟨⟨hm₁, hm₂, hsum, hpₛ, hpᵣ, hε₁, hE_eq.le⟩, hE_eq⟩

/-- Existence of a one-dimensional minimizer on `[p_s^{lb}, p_s^{up}]`:
for fixed `(m₁, m₂)` with $p_s^{\mathrm{lb}} \le p_s^{\mathrm{up}}$, the continuous reduced
objective `relayOneDimObjective` attains its minimum on `[p_s^{lb}, p_s^{up}]`. -/
theorem relay_exists_oneDim_minimizer {h₁ h₂ h₃ D E_tot ε₁Max : ℝ} {m₁ m₂ : ℕ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hh₃ : 0 < h₃) (hD : 0 < D) (hε0 : 0 < ε₁Max)
    (hε1 : ε₁Max < 1) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hle : relaySourcePowerLowerBound h₁ m₁ D ε₁Max ≤
      relaySourcePowerUpperBound h₃ E_tot m₁ m₂ D) :
    ∃ pₛStar ∈ Icc (relaySourcePowerLowerBound h₁ m₁ D ε₁Max)
        (relaySourcePowerUpperBound h₃ E_tot m₁ m₂ D),
      ∀ pₛ ∈ Icc (relaySourcePowerLowerBound h₁ m₁ D ε₁Max)
        (relaySourcePowerUpperBound h₃ E_tot m₁ m₂ D),
        relayOneDimObjective h₁ h₂ h₃ D E_tot m₁ m₂ pₛStar ≤
          relayOneDimObjective h₁ h₂ h₃ D E_tot m₁ m₂ pₛ := by
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  obtain ⟨hpLb_pos, _⟩ := relaySourcePowerLowerBound_spec hh₁ hm₁_pos hD hε0 hε1
  have hpUb_lt := relaySourcePowerUpperBound_lt_div (E_tot := E_tot) hh₃ hm₁_pos hm₂_pos hD
  have hsub :
      Icc (relaySourcePowerLowerBound h₁ m₁ D ε₁Max)
          (relaySourcePowerUpperBound h₃ E_tot m₁ m₂ D) ⊆
        Ioo 0 (E_tot / (m₁ : ℝ)) :=
    fun _ hx ↦ ⟨lt_of_lt_of_le hpLb_pos hx.1, lt_of_le_of_lt hx.2 hpUb_lt⟩
  have hcont := (continuousOn_relayOneDimObjective D E_tot hh₁ hh₂ hh₃ hm₁_pos hm₂_pos).mono hsub
  obtain ⟨pₛStar, hp_mem, hp_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hle) hcont
  exact ⟨pₛStar, hp_mem, fun pₛ hpₛ ↦ hp_min hpₛ⟩

/-- Exact equivalence between `IsRelayOptimal` and minimization of the 1D reduced objective
`relayOneDimObjective`: global optimality `IsRelayOptimal` is equivalent
to minimizing `relayOneDimObjective` over integer blocklengths `(m₁', m₂')` and
$p_s' \in [p_s^{\mathrm{lb}}(m_1'), E_{\mathrm{tot}} / m_1')$ with
$p_r = (E_{\mathrm{tot}} - m_1 p_s) / m_2$. -/
theorem relay_optimal_iff_oneDim_search {h₁ h₂ h₃ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ}
    {pₛ pᵣ : ℝ} (hh₁ : 0 < h₁) (hh₃ : 0 < h₃) (hD : 0 < D)
    (hε0 : 0 < ε₁Max) (hε1 : ε₁Max < 1) :
    IsRelayOptimal h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ pₛ pᵣ ↔
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ + m₂ ≤ M ∧
        relaySourcePowerLowerBound h₁ m₁ D ε₁Max ≤ pₛ ∧
        pₛ < E_tot / (m₁ : ℝ) ∧
        pᵣ = relayRelayPowerOfSource E_tot (m₁ : ℝ) (m₂ : ℝ) pₛ ∧
        ∀ m₁' m₂' : ℕ, 1 ≤ m₁' → 1 ≤ m₂' → m₁' + m₂' ≤ M →
          ∀ pₛ' : ℝ,
            relaySourcePowerLowerBound h₁ m₁' D ε₁Max ≤ pₛ' →
            pₛ' < E_tot / (m₁' : ℝ) →
            relayOneDimObjective h₁ h₂ h₃ D E_tot m₁ m₂ pₛ ≤
              relayOneDimObjective h₁ h₂ h₃ D E_tot m₁' m₂' pₛ' := by
  constructor
  · intro hopt
    have hE_eq := relay_optimal_energy_eq hh₃ hD hopt
    obtain ⟨hm₁, hm₂, hsum, hpₛ_lb, hpₛ_lt, hpᵣ_eq⟩ :=
      (relayFeasible_and_energy_eq_iff (h₂ := h₂) (h₃ := h₃) hh₁ hD hε0 hε1).mp
        ⟨hopt.1, hE_eq⟩
    refine ⟨hm₁, hm₂, hsum, hpₛ_lb, hpₛ_lt, hpᵣ_eq, ?_⟩
    intro m₁' m₂' hm₁' hm₂' hsum' pₛ' hpₛ'_lb hpₛ'_lt
    obtain ⟨hfeas', _⟩ :=
      (relayFeasible_and_energy_eq_iff (h₂ := h₂) (h₃ := h₃) hh₁ hD hε0 hε1).mpr
        ⟨hm₁', hm₂', hsum', hpₛ'_lb, hpₛ'_lt, rfl⟩
    rw [relayOneDimObjective_def, relayOneDimObjective_def, ← hpᵣ_eq]
    exact hopt.2 m₁' m₂' pₛ' _ hfeas'
  · rintro ⟨hm₁, hm₂, hsum, hpₛ_lb, hpₛ_lt, hpᵣ_eq, hmin⟩
    obtain ⟨hfeas, _⟩ :=
      (relayFeasible_and_energy_eq_iff (h₂ := h₂) (h₃ := h₃) hh₁ hD hε0 hε1).mpr
        ⟨hm₁, hm₂, hsum, hpₛ_lb, hpₛ_lt, hpᵣ_eq⟩
    refine ⟨hfeas, ?_⟩
    intro m₁' m₂' pₛ' pᵣ' ⟨hm₁', hm₂', hsum', hpₛ', hpᵣ', hε₁', hE'⟩
    have hm₁'_pos : (0 : ℝ) < (m₁' : ℝ) := Nat.cast_pos.mpr hm₁'
    have hm₂'_pos : (0 : ℝ) < (m₂' : ℝ) := Nat.cast_pos.mpr hm₂'
    let pᵣ'' := relayRelayPowerOfSource E_tot (m₁' : ℝ) (m₂' : ℝ) pₛ'
    have hpᵣ_le : pᵣ' ≤ pᵣ'' := by
      rw [show pᵣ'' = (E_tot - (m₁' : ℝ) * pₛ') / (m₂' : ℝ) from relayRelayPowerOfSource_def ..,
        le_div_iff₀ hm₂'_pos]
      linarith
    have hpₛ'_lb :=
      (relayPhase1RobotErr_le_iff_lowerBound_le hh₁ hm₁'_pos hD hε0 hε1 hpₛ').mp hε₁'
    have hpₛ'_lt : pₛ' < E_tot / (m₁' : ℝ) := by
      rw [lt_div_iff₀ hm₁'_pos]
      have := mul_pos hm₂'_pos hpᵣ'
      linarith
    have h1 := hmin m₁' m₂' hm₁' hm₂' hsum' pₛ' hpₛ'_lb hpₛ'_lt
    rw [relayOneDimObjective_def, relayOneDimObjective_def, ← hpᵣ_eq] at h1
    have h2 :
        relayExpectedActuatorErr pₛ' pᵣ'' h₁ h₂ h₃ m₁' m₂' D ≤
          relayExpectedActuatorErr pₛ' pᵣ' h₁ h₂ h₃ m₁' m₂' D := by
      rcases eq_or_lt_of_le hpᵣ_le with heq | hlt
      · rw [heq]
      · exact (strictAntiOn_relayExpectedActuatorErr_relayPower pₛ' h₁ h₂ hh₃ hm₂'_pos hD.le
          hpᵣ' (lt_trans hpᵣ' hlt) hlt).le
    exact le_trans h1 h2

/-- Algorithm `\label{hgjoijojoj}` compact-interval reduction: whenever a
candidate tuple $(m_1, m_2, p_s, p_r)$ with $p_s \in [p_s^{\mathrm{lb}}, p_s^{\mathrm{up}}]$
and $p_r = (E_{\mathrm{tot}} - m_1 p_s) / m_2$ beats the high-error threshold
$\frac{1}{2} \hat\varepsilon_2(E_{\mathrm{tot}} / m_1', m_1')$ for every feasible $(m_1', m_2')$
and minimizes `relayOneDimObjective` over the pruned blocklength grid
$m_1' \in [m_1^{\mathrm{lb}}, m_1^{\mathrm{ub}}]$,
$m_2' \in [\tilde m_2^{\mathrm{lb}}(m_1'), M - m_1']$, and compact 1D power interval
$p_s' \in [p_s^{\mathrm{lb}}, p_s^{\mathrm{up}}]$, it is globally optimal (`IsRelayOptimal`). -/
theorem relay_alg2_exact_reduction {h₁ h₂ h₃ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {pₛ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hh₃ : 0 < h₃) (hD : 0 < D) (hε0 : 0 < ε₁Max)
    (hεHalf : ε₁Max < 1 / 2) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hsum : m₁ + m₂ ≤ M)
    (hpₛ_mem : pₛ ∈ Icc (relaySourcePowerLowerBound h₁ m₁ D ε₁Max)
      (relaySourcePowerUpperBound h₃ E_tot m₁ m₂ D))
    (hlow_err : ∀ m₁' m₂' : ℕ, 1 ≤ m₁' → 1 ≤ m₂' → m₁' + m₂' ≤ M →
      relayOneDimObjective h₁ h₂ h₃ D E_tot m₁ m₂ pₛ ≤
        (1 / 2) * relayPhase1ActuatorErr (E_tot / (m₁' : ℝ)) h₂ m₁' D)
    (halg : ∀ m₁' m₂' : ℕ,
      relayM1Lb h₁ h₃ D E_tot M ≤ m₁' → m₁' ≤ relayM1Ub h₁ h₃ D E_tot M →
      relayGivenM1M2Lb h₁ h₃ D E_tot ε₁Max M m₁' ≤ m₂' → m₂' ≤ M - m₁' →
      ∀ pₛ' ∈ Icc (relaySourcePowerLowerBound h₁ m₁' D ε₁Max)
          (relaySourcePowerUpperBound h₃ E_tot m₁' m₂' D),
        relayOneDimObjective h₁ h₂ h₃ D E_tot m₁ m₂ pₛ ≤
          relayOneDimObjective h₁ h₂ h₃ D E_tot m₁' m₂' pₛ') :
    IsRelayOptimal h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ pₛ
      (relayRelayPowerOfSource E_tot (m₁ : ℝ) (m₂ : ℝ) pₛ) := by
  have hε1 : ε₁Max < 1 := by linarith
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  have hpₛ_lt := lt_of_le_of_lt hpₛ_mem.2
    (relaySourcePowerUpperBound_lt_div (E_tot := E_tot) hh₃ hm₁_pos hm₂_pos hD)
  rw [relay_optimal_iff_oneDim_search hh₁ hh₃ hD hε0 hε1]
  refine ⟨hm₁, hm₂, hsum, hpₛ_mem.1, hpₛ_lt, rfl, ?_⟩
  intro m₁' m₂' hm₁' hm₂' hsum' pₛ' hpₛ'_lb hpₛ'_lt
  have hm₁'_pos : (0 : ℝ) < (m₁' : ℝ) := Nat.cast_pos.mpr hm₁'
  have hm₂'_pos : (0 : ℝ) < (m₂' : ℝ) := Nat.cast_pos.mpr hm₂'
  by_cases hpₛ'_ub : pₛ' < relaySourcePowerUpperBound h₃ E_tot m₁' m₂' D
  · obtain ⟨hfeas', _⟩ :=
      (relayFeasible_and_energy_eq_iff (h₂ := h₂) (h₃ := h₃) hh₁ hD hε0 hε1).mpr
        ⟨hm₁', hm₂', hsum', hpₛ'_lb, hpₛ'_lt, rfl⟩
    have hε₂_lt :
        relayPhase2ActuatorErr (relayRelayPowerOfSource E_tot m₁' m₂' pₛ') h₃ m₂' D < 1 / 2 := by
      by_contra hge
      push Not at hge
      have hle_half :=
        (relayPhase2ActuatorErr_le_half_iff_le_upperBound hh₃ hm₁'_pos hm₂'_pos hpₛ'_lt).mpr
          hpₛ'_ub.le
      have heq := le_antisymm hle_half hge
      have hpᵣ_pos : 0 < relayRelayPowerOfSource E_tot m₁' m₂' pₛ' := hfeas'.2.2.2.2.1
      have harg_zero :
          D / (m₂' : ℝ) =
            Real.logb 2 (1 + relayRelayPowerOfSource E_tot m₁' m₂' pₛ' * h₃) := by
        have hle1 := (fblErr_le_half_iff hm₂'_pos (mul_pos hpᵣ_pos hh₃)).mp
          (by simpa [relayPhase2ActuatorErr_apply] using heq.le)
        have hnot_lt : ¬ D / (m₂' : ℝ) <
            Real.logb 2 (1 + relayRelayPowerOfSource E_tot m₁' m₂' pₛ' * h₃) := by
          intro hlt_r
          have := (fblErr_lt_half_iff hm₂'_pos (mul_pos hpᵣ_pos hh₃)).mpr hlt_r
          rw [← relayPhase2ActuatorErr_apply, heq] at this
          exact lt_irrefl _ this
        linarith
      have hpow_eq :
          (2 : ℝ) ^ (D / (m₂' : ℝ)) =
            1 + relayRelayPowerOfSource E_tot m₁' m₂' pₛ' * h₃ := by
        rw [harg_zero, Real.rpow_logb zero_lt_two (by norm_num) (by positivity)]
      have hpᵣ_eq_lb :
          relayRelayPowerOfSource E_tot m₁' m₂' pₛ' = relayRelayPowerLowerBound h₃ m₂' D := by
        rw [relayRelayPowerLowerBound_def, eq_div_iff hh₃.ne']
        linarith
      have hpₛ'_eq_ub : pₛ' = relaySourcePowerUpperBound h₃ E_tot m₁' m₂' D := by
        rw [relaySourcePowerUpperBound_def, ← hpᵣ_eq_lb, relayRelayPowerOfSource_def]
        field_simp [hm₁'_pos.ne', hm₂'_pos.ne']
        ring
      linarith
    obtain ⟨hm₁'_lb, hm₁'_ub, _, hgm₂', hm₂'_ub⟩ :=
      relay_blocklength_bounds_of_feasible hh₁ hh₃ hD hε0 hεHalf hfeas' hε₂_lt
    exact halg m₁' m₂' hm₁'_lb hm₁'_ub hgm₂' hm₂'_ub pₛ' ⟨hpₛ'_lb, hpₛ'_ub.le⟩
  · push Not at hpₛ'_ub
    have hε₂_ge :
        1 / 2 ≤ relayPhase2ActuatorErr (relayRelayPowerOfSource E_tot m₁' m₂' pₛ') h₃ m₂' D := by
      by_contra hlt_half
      push Not at hlt_half
      obtain ⟨hfeas', _⟩ :=
        (relayFeasible_and_energy_eq_iff (h₂ := h₂) (h₃ := h₃) hh₁ hD hε0 hε1).mpr
          ⟨hm₁', hm₂', hsum', hpₛ'_lb, hpₛ'_lt, rfl⟩
      obtain ⟨_, _, hlt_ub⟩ :=
        relay_power_bounds_of_feasible hh₁ hh₃ hD hε0 hε1 hfeas' hlt_half
      linarith
    obtain ⟨hpLb'_pos, _⟩ := relaySourcePowerLowerBound_spec hh₁ hm₁'_pos hD hε0 hε1
    have hpₛ'_pos : 0 < pₛ' := lt_of_lt_of_le hpLb'_pos hpₛ'_lb
    have hεh_gt :
        relayPhase1ActuatorErr (E_tot / (m₁' : ℝ)) h₂ m₁' D <
          relayPhase1ActuatorErr pₛ' h₂ m₁' D := by
      rw [relayPhase1ActuatorErr_apply, relayPhase1ActuatorErr_apply]
      exact strictAntiOn_fblErr_snr hm₁'_pos (by positivity) (mul_pos hpₛ'_pos hh₂)
        (mul_pos (lt_trans hpₛ'_pos hpₛ'_lt) hh₂) (mul_lt_mul_of_pos_right hpₛ'_lt hh₂)
    have hcomb_ge :
        1 / 2 ≤
          (1 - relayPhase1RobotErr pₛ' h₁ m₁' D) *
              relayPhase2ActuatorErr (relayRelayPowerOfSource E_tot m₁' m₂' pₛ') h₃ m₂' D +
            relayPhase1RobotErr pₛ' h₁ m₁' D := by
      have hε₁0 : 0 < relayPhase1RobotErr pₛ' h₁ m₁' D := fblErr_pos _ _ _
      have hε₁1 : relayPhase1RobotErr pₛ' h₁ m₁' D < 1 := fblErr_lt_one _ _ _
      have hmul := mul_le_mul_of_nonneg_left hε₂_ge (sub_pos.mpr hε₁1).le
      linarith
    rw [relayOneDimObjective_def (m₁ := m₁') (m₂ := m₂'), relayExpectedActuatorErr_def]
    calc relayOneDimObjective h₁ h₂ h₃ D E_tot m₁ m₂ pₛ
        ≤ (1 / 2) * relayPhase1ActuatorErr (E_tot / (m₁' : ℝ)) h₂ m₁' D :=
          hlow_err m₁' m₂' hm₁' hm₂' hsum'
      _ ≤ (1 / 2) * relayPhase1ActuatorErr pₛ' h₂ m₁' D :=
          mul_le_mul_of_nonneg_left hεh_gt.le (by norm_num)
      _ ≤ ((1 - relayPhase1RobotErr pₛ' h₁ m₁' D) *
              relayPhase2ActuatorErr (relayRelayPowerOfSource E_tot m₁' m₂' pₛ') h₃ m₂' D +
            relayPhase1RobotErr pₛ' h₁ m₁' D) *
          relayPhase1ActuatorErr pₛ' h₂ m₁' D :=
          mul_le_mul_of_nonneg_right hcomb_ge (fblErr_pos _ _ _).le

/-! ### Non-Binding Robot Reliability Constraint at the Global Optimum -/

/-- Helper bound: for $\gamma \ge 128$ and $D \le 1$, `fblErr γ 1 D < 1 / 512`. -/
private theorem fblErr_lt_inv_512_of_ge_128 {γ D : ℝ} (hγ : 128 ≤ γ) (hD1 : D ≤ 1) :
    fblErr γ 1 D < 1 / 512 := by
  have hγ_pos : 0 < γ := by linarith
  have h1p : (2 : ℝ) ^ (7 : ℕ) < 1 + γ := by norm_num; linarith
  have hlog_gt : 7 * Real.log 2 < Real.log (1 + γ) := by
    calc 7 * Real.log 2 = Real.log ((2 : ℝ) ^ (7 : ℕ)) := by simp [Real.log_pow]
      _ < Real.log (1 + γ) := Real.log_lt_log (by positivity) h1p
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hD_mul : (D / 1) * Real.log 2 ≤ 1 * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.log_pos one_lt_two).le
  have hnum : 4 < Real.log (1 + γ) - (D / 1) * Real.log 2 := by linarith
  have hVpos := Real.sqrt_pos.mpr (InformationTheory.channelDispersion_pos hγ_pos)
  have hVle : Real.sqrt (InformationTheory.channelDispersion γ) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (InformationTheory.channelDispersion_lt_one hγ_pos).le
  have harg : 4 < fblArg γ 1 D := by
    rw [fblArg_def, InformationTheory.fblNormalArgScalar_def, Real.sqrt_one, one_mul]
    exact lt_of_lt_of_le hnum (le_div_self (by linarith) hVpos hVle)
  have hexp8_gt : (256 : ℝ) < Real.exp 8 := by
    have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2 : ℝ) ^ (8 : ℕ) < (Real.exp 1) ^ (8 : ℕ) :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hexp_eq : (Real.exp 1) ^ (8 : ℕ) = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    norm_num at hpow; linarith
  have hexp_neg8 : Real.exp (-(4 : ℝ) ^ 2 / 2) < 1 / 256 := by
    rw [show -(4 : ℝ) ^ 2 / 2 = -8 by norm_num, Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) hexp8_gt
  rw [fblErr_eq_gaussianQ]
  calc ProbabilityTheory.gaussianQ (fblArg γ 1 D)
      < ProbabilityTheory.gaussianQ 4 := ProbabilityTheory.strictAnti_gaussianQ harg
    _ < (1 / 2) * Real.exp (-(4 : ℝ) ^ 2 / 2) :=
        ProbabilityTheory.gaussianQ_lt_half_mul_exp_neg_sq_div_two (by norm_num)
    _ < (1 / 2) * (1 / 256) := by linarith
    _ = 1 / 512 := by norm_num

/-- Helper bound: `fblErr 100 1 1 < 1 / 10`. -/
private theorem fblErr_hundred_one_one_lt_one_tenth :
    fblErr 100 1 1 < 1 / 10 := by
  have h1p : (2 : ℝ) ^ (6 : ℕ) < 1 + 100 := by norm_num
  have hlog_gt : 6 * Real.log 2 < Real.log (1 + 100) := by
    calc 6 * Real.log 2 = Real.log ((2 : ℝ) ^ (6 : ℕ)) := by simp [Real.log_pow]
      _ < Real.log (1 + 100) := Real.log_lt_log (by norm_num) h1p
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hnum : 3 < Real.log (1 + 100) - (1 / 1) * Real.log 2 := by rw [div_one]; linarith
  have hVpos : 0 < Real.sqrt (InformationTheory.channelDispersion 100) :=
    Real.sqrt_pos.mpr (InformationTheory.channelDispersion_pos (snr := 100) (by norm_num))
  have hVle : Real.sqrt (InformationTheory.channelDispersion 100) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt
      (InformationTheory.channelDispersion_lt_one (snr := 100) (by norm_num)).le
  have harg : 3 < fblArg 100 1 1 := by
    rw [fblArg_def, InformationTheory.fblNormalArgScalar_def, Real.sqrt_one, one_mul]
    exact lt_of_lt_of_le hnum (le_div_self (by linarith) hVpos hVle)
  have hexp4_gt : (16 : ℝ) < Real.exp 4 := by
    have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hexp_eq : (Real.exp 1) ^ (4 : ℕ) = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    norm_num at hpow; linarith
  have hexp_neg : Real.exp (-(3 : ℝ) ^ 2 / 2) < 1 / 16 := by
    have hle : Real.exp (-(3 : ℝ) ^ 2 / 2) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by norm_num)
    have hlt : Real.exp (-4) < 1 / 16 := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) hexp4_gt
    exact lt_of_le_of_lt hle hlt
  rw [fblErr_eq_gaussianQ]
  calc ProbabilityTheory.gaussianQ (fblArg 100 1 1)
      < ProbabilityTheory.gaussianQ 3 := ProbabilityTheory.strictAnti_gaussianQ harg
    _ < (1 / 2) * Real.exp (-(3 : ℝ) ^ 2 / 2) :=
        ProbabilityTheory.gaussianQ_lt_half_mul_exp_neg_sq_div_two (by norm_num)
    _ < (1 / 2) * (1 / 16) := by linarith
    _ < 1 / 10 := by norm_num

/-- Helper bound: `1 / 48 < fblErr 6 1 1`. -/
private theorem inv_48_lt_fblErr_six_one_one :
    (1 / 48 : ℝ) < fblErr 6 1 1 := by
  have harg_lt : fblArg 6 1 1 < 3 / 2 := by
    have hlog7_lt : Real.log (1 + 6) < 3 * Real.log 2 := by
      have h8 : (1 + 6 : ℝ) < (2 : ℝ) ^ (3 : ℕ) := by norm_num
      calc Real.log (1 + 6) < Real.log ((2 : ℝ) ^ (3 : ℕ)) := Real.log_lt_log (by norm_num) h8
        _ = 3 * Real.log 2 := by simp [Real.log_pow]
    have hlog2_lt : Real.log 2 < 6932 / 10000 :=
      lt_trans Real.log_two_lt_d9 (by norm_num)
    have hnum_lt : Real.log (1 + 6) - (1 / 1) * Real.log 2 < 13864 / 10000 := by
      rw [div_one, one_mul]
      calc Real.log (1 + 6) - Real.log 2 < 3 * Real.log 2 - Real.log 2 :=
            sub_lt_sub_right hlog7_lt _
        _ = 2 * Real.log 2 := by ring
        _ < 13864 / 10000 := by linarith
    have hV_eq : InformationTheory.channelDispersion 6 = 48 / 49 := by
      rw [InformationTheory.channelDispersion_def]; norm_num
    have hsqrtV_gt : (69 / 70 : ℝ) < Real.sqrt (InformationTheory.channelDispersion 6) := by
      rw [hV_eq]
      calc (69 / 70 : ℝ) = Real.sqrt ((69 / 70 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (48 / 49) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [fblArg_def, InformationTheory.fblNormalArgScalar_def, Real.sqrt_one, one_mul,
      div_lt_iff₀ (lt_trans (by norm_num) hsqrtV_gt)]
    nlinarith
  have hbirn := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (3 / 2)
  have hsqrt25 : Real.sqrt ((3 / 2 : ℝ) ^ 2 + 4) = 5 / 2 := by
    rw [show (3 / 2 : ℝ) ^ 2 + 4 = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt25] at hbirn
  have hpdf_gt : (1 / 24 : ℝ) < ProbabilityTheory.gaussianPDFReal 0 1 (3 / 2) := by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    rw [NNReal.coe_one, mul_one, mul_one, sub_zero]
    have hsqrt_pos := Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
    have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 := by
      have hlt9 : 2 * Real.pi < (3 : ℝ) ^ 2 := by have := Real.pi_lt_four; norm_num; linarith
      calc Real.sqrt (2 * Real.pi) < Real.sqrt ((3 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (mul_pos zero_lt_two Real.pi_pos).le hlt9
        _ = 3 := Real.sqrt_sq (by norm_num)
    have hinv_sqrt : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ hsqrt_pos hsqrt_lt
    have hexp2_lt : Real.exp 2 < 8 := by
      have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [he2]; nlinarith [Real.exp_pos 1]
    have hexp_gt : (1 / 8 : ℝ) < Real.exp (-(3 / 2 : ℝ) ^ 2 / 2) := by
      have h1 : (1 / 8 : ℝ) < Real.exp (-2) := by
        rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 2) hexp2_lt
      exact lt_trans h1 (Real.exp_lt_exp.mpr (by norm_num))
    calc (1 / 24 : ℝ) = (1 / 3) * (1 / 8) := by norm_num
      _ < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(3 / 2 : ℝ) ^ 2 / 2) :=
          mul_lt_mul'' hinv_sqrt hexp_gt (by norm_num) (by norm_num)
  rw [fblErr_eq_gaussianQ]
  exact lt_trans (by linarith) (ProbabilityTheory.strictAnti_gaussianQ harg_lt)

/-- Unlike the OMA and NOMA transmission schemes, in the relay-assisted scheme the robot decoding
error constraint `\label{rgdefgue}` ($\varepsilon_1 \le \varepsilon_1^{\max}$) need not hold with
equality at the global optimum (Section III.C, line 505). Specifically, there exist positive
channel gains $0 < h_2 < h_3 < h_1$, packet size $D > 0$, total energy $E_{\mathrm{tot}} > 0$,
target reliability $\varepsilon_1^{\max} \in (0, 1/2)$, and blocklength budget $M$ for which
Problem `\label{inidewdwpro}` admits a global optimum $(m_1^\star, m_2^\star, p_s^\star, p_r^\star)$
satisfying the strict inequality $\varepsilon_1(p_s^\star) < \varepsilon_1^{\max}$. -/
theorem relay_exists_optimal_strict_robotErr :
    ∃ (h₁ h₂ h₃ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (pₛ pᵣ : ℝ),
      0 < h₁ ∧ 0 < h₂ ∧ h₂ < h₃ ∧ h₃ < h₁ ∧ 0 < D ∧ 0 < E_tot ∧
        ε₁Max ∈ Ioo 0 (1 / 2) ∧
        IsRelayOptimal h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ pₛ pᵣ ∧
        relayPhase1RobotErr pₛ h₁ m₁ D < ε₁Max := by
  let h₁ : ℝ := 100
  let h₂ : ℝ := 1
  let h₃ : ℝ := 50
  let D : ℝ := 1 / 2
  let E_tot : ℝ := 6
  let ε₁Max : ℝ := 1 / 10
  let M : ℕ := 2
  have hh₁ : 0 < h₁ := by norm_num [h₁]
  have hh₂ : 0 < h₂ := by norm_num [h₂]
  have hh₃ : 0 < h₃ := by norm_num [h₃]
  have hD : 0 < D := by norm_num [D]
  have hε0 : 0 < ε₁Max := by norm_num [ε₁Max]
  have hεHalf : ε₁Max < 1 / 2 := by norm_num [ε₁Max]
  have hε1 : ε₁Max < 1 := by norm_num [ε₁Max]
  have hpLb_lt_one : relaySourcePowerLowerBound h₁ (1 : ℕ) D ε₁Max < 1 := by
    rw [← relayPhase1RobotErr_lt_iff_lowerBound_lt hh₁ (by norm_num) hD hε0 hε1 zero_lt_one,
      relayPhase1RobotErr_apply]
    convert fblErr_hundred_one_one_lt_one_tenth using 2 <;> norm_num [h₁, D]
  have hthree_le_ub : 3 ≤ relaySourcePowerUpperBound h₃ E_tot (1 : ℕ) (1 : ℕ) D := by
    rw [relaySourcePowerUpperBound_def, relayRelayPowerLowerBound_def]
    have hpow_le : (2 : ℝ) ^ (D / ((1 : ℕ) : ℝ)) ≤ 2 := by
      calc (2 : ℝ) ^ (D / ((1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num [D])
        _ = 2 := Real.rpow_one 2
    norm_num [h₃, E_tot] at hpow_le ⊢
    linarith
  obtain ⟨pₛStar, hp_mem, hp_min⟩ :=
    relay_exists_oneDim_minimizer hh₁ hh₂ hh₃ hD hε0 hε1 le_rfl le_rfl (by linarith)
  have h3_mem :
      (3 : ℝ) ∈ Icc (relaySourcePowerLowerBound h₁ (1 : ℕ) D ε₁Max)
        (relaySourcePowerUpperBound h₃ E_tot (1 : ℕ) (1 : ℕ) D) := ⟨by linarith, hthree_le_ub⟩
  have hobj3_lt : relayOneDimObjective h₁ h₂ h₃ D E_tot (1 : ℕ) (1 : ℕ) 3 < 1 / 256 := by
    rw [relayOneDimObjective_def, relayExpectedActuatorErr_def]
    have hpᵣ3 : relayRelayPowerOfSource E_tot (1 : ℕ) (1 : ℕ) 3 = 3 := by
      rw [relayRelayPowerOfSource_def]; norm_num [E_tot]
    rw [hpᵣ3]
    have hε₁_lt : relayPhase1RobotErr 3 h₁ (1 : ℕ) D < 1 / 512 := by
      rw [relayPhase1RobotErr_apply]
      convert fblErr_lt_inv_512_of_ge_128 (γ := 300) (D := 1) (by norm_num) le_rfl using 2 <;>
        norm_num [h₁, D]
    have hε₂_lt : relayPhase2ActuatorErr 3 h₃ (1 : ℕ) D < 1 / 512 := by
      rw [relayPhase2ActuatorErr_apply]
      convert fblErr_lt_inv_512_of_ge_128 (γ := 150) (D := 1 / 2) (by norm_num) (by norm_num)
        using 2 <;> norm_num [h₃, D]
    have hε₁0 : 0 < relayPhase1RobotErr 3 h₁ (1 : ℕ) D := fblErr_pos _ _ _
    have hε₁1 : relayPhase1RobotErr 3 h₁ (1 : ℕ) D < 1 := fblErr_lt_one _ _ _
    have hε₂0 : 0 < relayPhase2ActuatorErr 3 h₃ (1 : ℕ) D := fblErr_pos _ _ _
    have hεh0 : 0 < relayPhase1ActuatorErr 3 h₂ (1 : ℕ) D := fblErr_pos _ _ _
    have hεh1 : relayPhase1ActuatorErr 3 h₂ (1 : ℕ) D < 1 := fblErr_lt_one _ _ _
    have h1sub : 0 < 1 - relayPhase1RobotErr 3 h₁ (1 : ℕ) D := sub_pos.mpr hε₁1
    have h1 := mul_lt_mul'' (by linarith : 1 - relayPhase1RobotErr 3 h₁ (1 : ℕ) D < 1)
      hε₂_lt h1sub.le hε₂0.le
    have hcomb_lt :
        (1 - relayPhase1RobotErr 3 h₁ (1 : ℕ) D) * relayPhase2ActuatorErr 3 h₃ (1 : ℕ) D +
          relayPhase1RobotErr 3 h₁ (1 : ℕ) D < 1 / 256 := by linarith
    have hcomb_pos :
        0 < (1 - relayPhase1RobotErr 3 h₁ (1 : ℕ) D) * relayPhase2ActuatorErr 3 h₃ (1 : ℕ) D +
          relayPhase1RobotErr 3 h₁ (1 : ℕ) D := by positivity
    calc ((1 - relayPhase1RobotErr 3 h₁ (1 : ℕ) D) * relayPhase2ActuatorErr 3 h₃ (1 : ℕ) D +
            relayPhase1RobotErr 3 h₁ (1 : ℕ) D) * relayPhase1ActuatorErr 3 h₂ (1 : ℕ) D
        < (1 / 256) * 1 := mul_lt_mul'' hcomb_lt hεh1 hcomb_pos.le hεh0.le
      _ = 1 / 256 := by norm_num
  have hstar_lt := lt_of_le_of_lt (hp_min 3 h3_mem) hobj3_lt
  have hopt :
      IsRelayOptimal h₁ h₂ h₃ D E_tot ε₁Max M 1 1 pₛStar
        (relayRelayPowerOfSource E_tot ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) pₛStar) := by
    refine relay_alg2_exact_reduction (M := M) (m₁ := 1) (m₂ := 1)
      hh₁ hh₂ hh₃ hD hε0 hεHalf le_rfl le_rfl (by norm_num [M]) hp_mem ?_ ?_
    · intro m₁' m₂' hm₁' hm₂' hsum'
      have hm₁'_eq : m₁' = 1 := by omega
      subst hm₁'_eq
      have h6_gt :
          (1 / 48 : ℝ) < relayPhase1ActuatorErr (E_tot / ((1 : ℕ) : ℝ)) h₂ (1 : ℕ) D := by
        rw [relayPhase1ActuatorErr_apply]
        convert inv_48_lt_fblErr_six_one_one using 2 <;> norm_num [E_tot, h₂, D]
      linarith
    · intro m₁' m₂' hm₁'_lb _ hm₂'_lb hm₂'_ub pₛ' hpₛ'
      have hcap2 : 1 ≤ M - relayInitialM2Lb h₃ D E_tot M := by
        have hb := minBlocklengthBelow_bounds h₃ D E_tot (B := M - 1) (by norm_num [M])
        rw [← relayInitialM2Lb_def] at hb
        omega
      have hm₁'_ge1 : 1 ≤ m₁' :=
        le_trans (by rw [relayM1Lb_def]; exact one_le_relayM1LbSeq _ _ _ _ hcap2 M) hm₁'_lb
      have hm₂'_ge1 : 1 ≤ m₂' := le_trans (one_le_minBlocklengthBelow _ _ _ _) hm₂'_lb
      have hm₁'_eq : m₁' = 1 := by omega
      have hm₂'_eq : m₂' = 1 := by omega
      subst hm₁'_eq hm₂'_eq
      exact hp_min pₛ' hpₛ'
  have hpLb_obj_gt :
      1 / 20 <
        relayOneDimObjective h₁ h₂ h₃ D E_tot (1 : ℕ) (1 : ℕ)
          (relaySourcePowerLowerBound h₁ (1 : ℕ) D ε₁Max) := by
    obtain ⟨hpLb_pos, hpLb_eq⟩ :=
      relaySourcePowerLowerBound_spec hh₁ (by norm_num : (0 : ℝ) < (1 : ℕ)) hD hε0 hε1
    rw [relayOneDimObjective_def, relayExpectedActuatorErr_def, hpLb_eq]
    have hεh_gt :
        1 / 2 <
          relayPhase1ActuatorErr (relaySourcePowerLowerBound h₁ (1 : ℕ) D ε₁Max)
            h₂ (1 : ℕ) D := by
      rw [relayPhase1ActuatorErr_apply]
      by_contra hle
      push Not at hle
      have hlog :=
        (fblErr_le_half_iff (by norm_num : (0 : ℝ) < (1 : ℕ)) (mul_pos hpLb_pos hh₂)).mp hle
      have hpow :=
        (Real.le_logb_iff_rpow_le one_lt_two
          (by positivity : 0 < 1 + relaySourcePowerLowerBound h₁ (1 : ℕ) D ε₁Max * h₂)).mp hlog
      have h2eq : (2 : ℝ) ^ (2 * D / ((1 : ℕ) : ℝ)) = 2 := by
        rw [show 2 * D / ((1 : ℕ) : ℝ) = 1 by norm_num [D], Real.rpow_one]
      rw [h2eq] at hpow
      have hmul1 : relaySourcePowerLowerBound h₁ (1 : ℕ) D ε₁Max * h₂ =
          relaySourcePowerLowerBound h₁ (1 : ℕ) D ε₁Max := by norm_num [h₂]
      linarith
    have hpos_term :
        0 < (1 - ε₁Max) *
          relayPhase2ActuatorErr
            (relayRelayPowerOfSource E_tot (1 : ℕ) (1 : ℕ)
              (relaySourcePowerLowerBound h₁ (1 : ℕ) D ε₁Max)) h₃ (1 : ℕ) D :=
      mul_pos (by norm_num [ε₁Max]) (fblErr_pos _ _ _)
    calc (1 / 20 : ℝ) = ε₁Max * (1 / 2) := by norm_num [ε₁Max]
      _ < ((1 - ε₁Max) *
            relayPhase2ActuatorErr
              (relayRelayPowerOfSource E_tot (1 : ℕ) (1 : ℕ)
                (relaySourcePowerLowerBound h₁ (1 : ℕ) D ε₁Max)) h₃ (1 : ℕ) D +
          ε₁Max) *
          relayPhase1ActuatorErr (relaySourcePowerLowerBound h₁ (1 : ℕ) D ε₁Max)
            h₂ (1 : ℕ) D :=
        mul_lt_mul'' (by linarith) hεh_gt (by norm_num [ε₁Max]) (by norm_num)
  have hpLb_lt_star : relaySourcePowerLowerBound h₁ (1 : ℕ) D ε₁Max < pₛStar := by
    rcases eq_or_lt_of_le hp_mem.1 with heq | hlt
    · exfalso; rw [← heq] at hstar_lt; linarith
    · exact hlt
  obtain ⟨hpLb_pos, _⟩ :=
    relaySourcePowerLowerBound_spec hh₁ (by norm_num : (0 : ℝ) < (1 : ℕ)) hD hε0 hε1
  have hstrict_err : relayPhase1RobotErr pₛStar h₁ (1 : ℕ) D < ε₁Max :=
    (relayPhase1RobotErr_lt_iff_lowerBound_lt hh₁ (by norm_num) hD hε0 hε1
      (lt_trans hpLb_pos hpLb_lt_star)).mpr hpLb_lt_star
  exact ⟨h₁, h₂, h₃, D, E_tot, ε₁Max, M, 1, 1, pₛStar,
    relayRelayPowerOfSource E_tot ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) pₛStar,
    hh₁, hh₂, by norm_num [h₂, h₃], by norm_num [h₃, h₁], hD, by norm_num [E_tot],
    ⟨hε0, hεHalf⟩, hopt, hstrict_err⟩

end Papers.arxiv_1911_13050

end

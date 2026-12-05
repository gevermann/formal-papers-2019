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
public import Papers.arxiv_1911_13050.Noma
public import Papers.arxiv_1911_13050.Relay

/-!
# Cooperative NOMA (C-NOMA) Transmission Scheme, Bounds, and Search Reduction

This module formalizes Section III.D (`C-NOMA transmission`, `\label{dhewufru}`--`\label{hgjoj}`;
the concluding Remark on feasible-region comparison is in
`Papers.arxiv_1911_13050.CNomaRemark`) of Hong Ren, Cunhua Pan, Yansha Deng, Maged Elkashlan,
and Arumugam Nallanathan, *Joint Power and Blocklength Optimization for URLLC in a Factory
Automation Scenario* (`arXiv:1911.13050v1`), under standard Lean axioms:

1. **C-NOMA Phase 1 and Phase 2 SNRs and decoding error probabilities
   (`\label{dhewufru}`--`\label{edwaew}`)**:
   `cnomaActuatorDirectSnr`, `cnomaActuatorDirectErr`, `cnomaAvgRobotErr`, and
   `cnomaAvgActuatorErr`, reusing `nomaSicDecodeActuatorSnr`, `nomaRobotPerfectSicSnr`,
   `nomaRobotFailedSicSnr` (evaluated at $m_1$) and `relayPhase2ActuatorSnr`,
   `relayPhase2ActuatorErr` (evaluated at $p_r, h_3, m_2, D$).
2. **C-NOMA resource-allocation problem and active energy/reliability constraints
   (`\label{initial-cpro2}`, line 633)**:
   `CNomaFeasible`, `IsCNomaOptimal`, `cnoma_optimal_energy_eq`, and
   `cnoma_optimal_avgRobotErr_eq`.
3. **Phase 1 & 2 power bounds, coupled blocklength bounds, and search reduction
   (`\label{jtefrergt}`--`\label{dewafre}`)**:
   `cnoma_phase1_power_bounds`, `cnoma_relay_power_lower_bound`, `cnomaM1Lb`, `cnomaM2Lb`,
   `cnomaM1Ub`, `cnomaP1Lb`, `cnomaP2Lb`, `cnomaGivenM1M2Lb`, `cnomaTotalPhase1PowerLb`,
   `cnomaTotalPhase1PowerUb`, `cnomaP1Ub`, `cnomaRelayPowerOfTotal`,
   `cnoma_power_and_blocklength_bounds_of_feasible`, and `cnoma_optimal_iff_search`.

## Main declarations

- `cnomaActuatorDirectSnr`, `cnomaActuatorDirectErr`, `cnomaAvgRobotErr`, `cnomaAvgActuatorErr`.
- `CNomaFeasible`, `IsCNomaOptimal`, `cnoma_optimal_energy_eq`, `cnoma_optimal_avgRobotErr_eq`.
- `cnoma_phase1_power_bounds`, `cnoma_relay_power_lower_bound`, `cnomaM1Lb`, `cnomaM2Lb`,
  `cnomaM1Ub`, `cnomaP1Lb`, `cnomaP2Lb`, `cnomaGivenM1M2Lb`, `cnomaTotalPhase1PowerLb`,
  `cnomaTotalPhase1PowerUb`, `cnomaP1Ub`, `cnomaRelayPowerOfTotal`,
  `cnoma_power_and_blocklength_bounds_of_feasible`, `cnoma_optimal_iff_search`.

## Source correspondence

From `arXiv:1911.13050v1`:
- Section III.D (`\label{dhewufru}`--`\label{edwaew}`): `cnomaActuatorDirectSnr`,
  `cnomaActuatorDirectErr`, `cnomaAvgRobotErr`, `cnomaAvgActuatorErr`.
- Section III.D (`\label{initial-cpro2}`, line 633): `CNomaFeasible`, `IsCNomaOptimal`,
  `cnoma_optimal_energy_eq`, `cnoma_optimal_avgRobotErr_eq`.
- Section III.D (`\label{jtefrergt}`--`\label{dewafre}`):
  `cnoma_phase1_power_bounds`, `cnoma_relay_power_lower_bound`, `cnomaM1Lb`, `cnomaM2Lb`,
  `cnomaM1Ub`, `cnomaP1Lb`, `cnomaP2Lb`, `cnomaGivenM1M2Lb`, `cnomaTotalPhase1PowerLb`,
  `cnomaTotalPhase1PowerUb`, `cnomaP1Ub`, `cnomaRelayPowerOfTotal`,
  `cnoma_power_and_blocklength_bounds_of_feasible`, `cnoma_optimal_iff_search`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_13050

open Filter Set
open scoped Topology

/-! ### C-NOMA Phase 1 and Phase 2 SNRs and Error Probabilities -/

/-- Phase-1 direct decoding SINR $\hat\gamma_2 = \frac{p_2 h_2}{p_1 h_2 + 1}$ of $x_2$ at the
actuator. -/
def cnomaActuatorDirectSnr (p₁ p₂ h₂ : ℝ) : ℝ :=
  (p₂ * h₂) / (p₁ * h₂ + 1)

/-- Defining formula for `cnomaActuatorDirectSnr`. -/
theorem cnomaActuatorDirectSnr_def (p₁ p₂ h₂ : ℝ) :
    cnomaActuatorDirectSnr p₁ p₂ h₂ = (p₂ * h₂) / (p₁ * h₂ + 1) := by
  rw [cnomaActuatorDirectSnr]

/-- Simplification rule for `cnomaActuatorDirectSnr`. -/
@[simp] theorem cnomaActuatorDirectSnr_apply (p₁ p₂ h₂ : ℝ) :
    cnomaActuatorDirectSnr p₁ p₂ h₂ = (p₂ * h₂) / (p₁ * h₂ + 1) := by
  rw [cnomaActuatorDirectSnr]

/-- Phase-1 direct decoding error probability $\hat\varepsilon_2 = Q(f(\hat\gamma_2, m_1, D))$
of $x_2$ at the actuator. -/
def cnomaActuatorDirectErr (p₁ p₂ h₂ m₁ D : ℝ) : ℝ :=
  fblErr (cnomaActuatorDirectSnr p₁ p₂ h₂) m₁ D

/-- Defining formula for `cnomaActuatorDirectErr`. -/
theorem cnomaActuatorDirectErr_def (p₁ p₂ h₂ m₁ D : ℝ) :
    cnomaActuatorDirectErr p₁ p₂ h₂ m₁ D = fblErr (cnomaActuatorDirectSnr p₁ p₂ h₂) m₁ D := by
  rw [cnomaActuatorDirectErr]

/-- Simplification rule for `cnomaActuatorDirectErr`. -/
@[simp] theorem cnomaActuatorDirectErr_apply (p₁ p₂ h₂ m₁ D : ℝ) :
    cnomaActuatorDirectErr p₁ p₂ h₂ m₁ D = fblErr ((p₂ * h₂) / (p₁ * h₂ + 1)) m₁ D := by
  rw [cnomaActuatorDirectErr, cnomaActuatorDirectSnr]

/-- Average Phase-1 decoding error probability
$\bar\varepsilon_1 = \varepsilon_1(1 - \varepsilon_2^1) + \hat\varepsilon_1 \varepsilon_2^1$
at the robot under C-NOMA. -/
def cnomaAvgRobotErr (p₁ p₂ h₁ m₁ D : ℝ) : ℝ :=
  nomaAvgRobotErr p₁ p₂ h₁ m₁ D

/-- Defining formula for `cnomaAvgRobotErr`. -/
theorem cnomaAvgRobotErr_def (p₁ p₂ h₁ m₁ D : ℝ) :
    cnomaAvgRobotErr p₁ p₂ h₁ m₁ D = nomaAvgRobotErr p₁ p₂ h₁ m₁ D := by
  rw [cnomaAvgRobotErr]

/-- Simplification rule for `cnomaAvgRobotErr`. -/
@[simp] theorem cnomaAvgRobotErr_apply (p₁ p₂ h₁ m₁ D : ℝ) :
    cnomaAvgRobotErr p₁ p₂ h₁ m₁ D = nomaAvgRobotErr p₁ p₂ h₁ m₁ D := by
  rw [cnomaAvgRobotErr]

/-- Average two-phase decoding error probability
$\bar\varepsilon_2 = ((1 - \varepsilon_2^1)\varepsilon_2 + \varepsilon_2^1)\hat\varepsilon_2$
at the actuator under C-NOMA. -/
def cnomaAvgActuatorErr (p₁ p₂ pᵣ h₁ h₂ h₃ m₁ m₂ D : ℝ) : ℝ :=
  ((1 - nomaSicDecodeActuatorErr p₁ p₂ h₁ m₁ D) * relayPhase2ActuatorErr pᵣ h₃ m₂ D +
      nomaSicDecodeActuatorErr p₁ p₂ h₁ m₁ D) *
    cnomaActuatorDirectErr p₁ p₂ h₂ m₁ D

/-- Defining formula for `cnomaAvgActuatorErr`. -/
theorem cnomaAvgActuatorErr_def (p₁ p₂ pᵣ h₁ h₂ h₃ m₁ m₂ D : ℝ) :
    cnomaAvgActuatorErr p₁ p₂ pᵣ h₁ h₂ h₃ m₁ m₂ D =
      ((1 - nomaSicDecodeActuatorErr p₁ p₂ h₁ m₁ D) * relayPhase2ActuatorErr pᵣ h₃ m₂ D +
          nomaSicDecodeActuatorErr p₁ p₂ h₁ m₁ D) *
        cnomaActuatorDirectErr p₁ p₂ h₂ m₁ D := by
  rw [cnomaAvgActuatorErr]

/-- `cnomaAvgActuatorErr` lies strictly in $(0, 1)$ everywhere. -/
theorem cnomaAvgActuatorErr_mem_Ioo (p₁ p₂ pᵣ h₁ h₂ h₃ m₁ m₂ D : ℝ) :
    cnomaAvgActuatorErr p₁ p₂ pᵣ h₁ h₂ h₃ m₁ m₂ D ∈ Ioo 0 1 := by
  rw [cnomaAvgActuatorErr_def, nomaSicDecodeActuatorErr_def,
    relayPhase2ActuatorErr_def, cnomaActuatorDirectErr_def]
  have hε₂₁_lt : fblErr (nomaSicDecodeActuatorSnr p₁ p₂ h₁) m₁ D < 1 := fblErr_lt_one _ _ _
  have hε₂0 : 0 < fblErr (relayPhase2ActuatorSnr pᵣ h₃) m₂ D := fblErr_pos _ _ _
  have hε₂1 : fblErr (relayPhase2ActuatorSnr pᵣ h₃) m₂ D < 1 := fblErr_lt_one _ _ _
  have hεh0 : 0 < fblErr (cnomaActuatorDirectSnr p₁ p₂ h₂) m₁ D := fblErr_pos _ _ _
  have hεh1 : fblErr (cnomaActuatorDirectSnr p₁ p₂ h₂) m₁ D < 1 := fblErr_lt_one _ _ _
  have h1sub : 0 < 1 - fblErr (nomaSicDecodeActuatorSnr p₁ p₂ h₁) m₁ D := sub_pos.mpr hε₂₁_lt
  have hcomb_pos :
      0 < (1 - fblErr (nomaSicDecodeActuatorSnr p₁ p₂ h₁) m₁ D) *
          fblErr (relayPhase2ActuatorSnr pᵣ h₃) m₂ D +
        fblErr (nomaSicDecodeActuatorSnr p₁ p₂ h₁) m₁ D :=
    add_pos (mul_pos h1sub hε₂0) (fblErr_pos _ _ _)
  have hlt := mul_lt_mul_of_pos_left hε₂1 h1sub
  have hcomb_lt :
      (1 - fblErr (nomaSicDecodeActuatorSnr p₁ p₂ h₁) m₁ D) *
          fblErr (relayPhase2ActuatorSnr pᵣ h₃) m₂ D +
        fblErr (nomaSicDecodeActuatorSnr p₁ p₂ h₁) m₁ D < 1 := by linarith
  refine ⟨mul_pos hcomb_pos hεh0, ?_⟩
  calc ((1 - fblErr (nomaSicDecodeActuatorSnr p₁ p₂ h₁) m₁ D) *
          fblErr (relayPhase2ActuatorSnr pᵣ h₃) m₂ D +
        fblErr (nomaSicDecodeActuatorSnr p₁ p₂ h₁) m₁ D) *
        fblErr (cnomaActuatorDirectSnr p₁ p₂ h₂) m₁ D
      < 1 * fblErr (cnomaActuatorDirectSnr p₁ p₂ h₂) m₁ D := mul_lt_mul_of_pos_right hcomb_lt hεh0
    _ < 1 := by simpa using hεh1

/-- For $h_3 > 0$, $m_2 > 0$, and $D \ge 0$, `pᵣ ↦ cnomaAvgActuatorErr` is strictly decreasing
on $(0, \infty)$. -/
theorem strictAntiOn_cnomaAvgActuatorErr_relayPower (p₁ p₂ h₁ h₂ : ℝ) {h₃ m₁ m₂ D : ℝ}
    (hh₃ : 0 < h₃) (hm₂ : 0 < m₂) (hD : 0 ≤ D) :
    StrictAntiOn (fun pᵣ ↦ cnomaAvgActuatorErr p₁ p₂ pᵣ h₁ h₂ h₃ m₁ m₂ D) (Ioi 0) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  dsimp only
  rw [cnomaAvgActuatorErr_def, cnomaAvgActuatorErr_def,
    nomaSicDecodeActuatorErr_def, cnomaActuatorDirectErr_def]
  have h1sub : 0 < 1 - fblErr (nomaSicDecodeActuatorSnr p₁ p₂ h₁) m₁ D :=
    sub_pos.mpr (fblErr_lt_one _ _ _)
  have hεh : 0 < fblErr (cnomaActuatorDirectSnr p₁ p₂ h₂) m₁ D := fblErr_pos _ _ _
  have hε₂_lt : relayPhase2ActuatorErr q₂ h₃ m₂ D < relayPhase2ActuatorErr q₁ h₃ m₂ D := by
    rw [relayPhase2ActuatorErr_apply, relayPhase2ActuatorErr_apply]
    exact strictAntiOn_fblErr_snr hm₂ hD (mul_pos hq₁ hh₃) (mul_pos hq₂ hh₃)
      (mul_lt_mul_of_pos_right hlt hh₃)
  have hmul_lt := mul_lt_mul_of_pos_left hε₂_lt h1sub
  exact mul_lt_mul_of_pos_right (by linarith) hεh

/-! ### C-NOMA Resource-Allocation Problem and Equality Constraints at Optimum -/

/-- Feasibility predicate for the C-NOMA resource-allocation problem. -/
def CNomaFeasible (h₁ _h₂ _h₃ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (p₁ p₂ pᵣ : ℝ) : Prop :=
  1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ + m₂ ≤ M ∧ 0 < p₁ ∧ p₁ ≤ p₂ ∧ 0 < pᵣ ∧
    cnomaAvgRobotErr p₁ p₂ h₁ m₁ D ≤ ε₁Max ∧
    (m₁ : ℝ) * (p₁ + p₂) + (m₂ : ℝ) * pᵣ ≤ E_tot

/-- Defining equivalence for `CNomaFeasible`. -/
theorem cnomaFeasible_def (h₁ h₂ h₃ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (p₁ p₂ pᵣ : ℝ) :
    CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ p₁ p₂ pᵣ ↔
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ + m₂ ≤ M ∧ 0 < p₁ ∧ p₁ ≤ p₂ ∧ 0 < pᵣ ∧
        cnomaAvgRobotErr p₁ p₂ h₁ m₁ D ≤ ε₁Max ∧
        (m₁ : ℝ) * (p₁ + p₂) + (m₂ : ℝ) * pᵣ ≤ E_tot := by
  rw [CNomaFeasible]

/-- Simplification rule for `CNomaFeasible`. -/
@[simp] theorem cnomaFeasible_iff (h₁ h₂ h₃ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (p₁ p₂ pᵣ : ℝ) :
    CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ p₁ p₂ pᵣ ↔
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ + m₂ ≤ M ∧ 0 < p₁ ∧ p₁ ≤ p₂ ∧ 0 < pᵣ ∧
        cnomaAvgRobotErr p₁ p₂ h₁ m₁ D ≤ ε₁Max ∧
        (m₁ : ℝ) * (p₁ + p₂) + (m₂ : ℝ) * pᵣ ≤ E_tot := by
  rw [CNomaFeasible]

/-- Global optimality predicate for the C-NOMA resource-allocation problem. -/
def IsCNomaOptimal (h₁ h₂ h₃ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (p₁ p₂ pᵣ : ℝ) : Prop :=
  CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ p₁ p₂ pᵣ ∧
    ∀ m₁' m₂' p₁' p₂' pᵣ',
      CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁' m₂' p₁' p₂' pᵣ' →
        cnomaAvgActuatorErr p₁ p₂ pᵣ h₁ h₂ h₃ m₁ m₂ D ≤
          cnomaAvgActuatorErr p₁' p₂' pᵣ' h₁ h₂ h₃ m₁' m₂' D

/-- Defining equivalence for `IsCNomaOptimal`. -/
theorem isCNomaOptimal_def (h₁ h₂ h₃ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (p₁ p₂ pᵣ : ℝ) :
    IsCNomaOptimal h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ p₁ p₂ pᵣ ↔
      CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ p₁ p₂ pᵣ ∧
        ∀ m₁' m₂' p₁' p₂' pᵣ',
          CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁' m₂' p₁' p₂' pᵣ' →
            cnomaAvgActuatorErr p₁ p₂ pᵣ h₁ h₂ h₃ m₁ m₂ D ≤
              cnomaAvgActuatorErr p₁' p₂' pᵣ' h₁ h₂ h₃ m₁' m₂' D := by
  rw [IsCNomaOptimal]

/-- Simplification rule for `IsCNomaOptimal`. -/
@[simp] theorem isCNomaOptimal_iff (h₁ h₂ h₃ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (p₁ p₂ pᵣ : ℝ) :
    IsCNomaOptimal h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ p₁ p₂ pᵣ ↔
      CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ p₁ p₂ pᵣ ∧
        ∀ m₁' m₂' p₁' p₂' pᵣ',
          CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁' m₂' p₁' p₂' pᵣ' →
            cnomaAvgActuatorErr p₁ p₂ pᵣ h₁ h₂ h₃ m₁ m₂ D ≤
              cnomaAvgActuatorErr p₁' p₂' pᵣ' h₁ h₂ h₃ m₁' m₂' D := by
  rw [IsCNomaOptimal]

/-- **Energy equality at C-NOMA optimum (Section III.D, line 633)**: at any global optimum of
Problem `\label{initial-cpro2}` with $h_1, h_2, h_3, D > 0$, the total energy constraint
`\label{fhrihre}` holds with equality: $m_1(p_1 + p_2) + m_2 p_r = E_{\mathrm{tot}}$. -/
theorem cnoma_optimal_energy_eq {h₁ h₂ h₃ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ pᵣ : ℝ}
    (hh₃ : 0 < h₃) (hD : 0 < D)
    (hopt : IsCNomaOptimal h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ p₁ p₂ pᵣ) :
    (m₁ : ℝ) * (p₁ + p₂) + (m₂ : ℝ) * pᵣ = E_tot := by
  rcases hopt with ⟨⟨hm₁, hm₂, hsum, hp₁, hp₁₂, hpᵣ, hε₁, hE⟩, hmin⟩
  by_contra hne
  have hlt : (m₁ : ℝ) * (p₁ + p₂) + (m₂ : ℝ) * pᵣ < E_tot := lt_of_le_of_ne hE hne
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  let pᵣ' : ℝ := (E_tot - (m₁ : ℝ) * (p₁ + p₂)) / (m₂ : ℝ)
  have hpᵣ_lt : pᵣ < pᵣ' := (lt_div_iff₀ hm₂_pos).mpr (by linarith)
  have hpᵣ'_pos : 0 < pᵣ' := lt_trans hpᵣ hpᵣ_lt
  have hE' : (m₁ : ℝ) * (p₁ + p₂) + (m₂ : ℝ) * pᵣ' = E_tot := by
    dsimp [pᵣ']
    field_simp [hm₂_pos.ne']
    ring
  have hfeas' : CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ p₁ p₂ pᵣ' :=
    ⟨hm₁, hm₂, hsum, hp₁, hp₁₂, hpᵣ'_pos, hε₁, hE'.le⟩
  have hle_obj := hmin m₁ m₂ p₁ p₂ pᵣ' hfeas'
  have hlt_obj :=
    strictAntiOn_cnomaAvgActuatorErr_relayPower p₁ p₂ h₁ h₂ (m₁ := (m₁ : ℝ)) hh₃ hm₂_pos
      hD.le hpᵣ hpᵣ'_pos hpᵣ_lt
  linarith

/-- Helper: given fixed Phase-1 sum $t = p_1 + p_2$ with $0 < p_1 \le t / 2$ and
$\bar\varepsilon_1(p_1, t - p_1) < \varepsilon_1^{\max}$, there exists
$x \in (p_1^{\mathrm{lb}}, p_1)$ with $\bar\varepsilon_1(x, t - x) = \varepsilon_1^{\max}$. -/
private theorem exists_cnoma_sum_root_lt {h₁ D ε₁Max t p₁ : ℝ} {m₁ : ℕ}
    (hh₁ : 0 < h₁) (hD : 0 < D) (hm₁ : 1 ≤ m₁) (hε0 : 0 < ε₁Max) (hε1 : ε₁Max < 1)
    (hp₁_pos : 0 < p₁) (hp₁_half : p₁ ≤ t / 2)
    (havg_lt : cnomaAvgRobotErr p₁ (t - p₁) h₁ (m₁ : ℝ) D < ε₁Max) :
    ∃ x : ℝ, nomaP1ExactLb h₁ (m₁ : ℝ) D ε₁Max < x ∧ x < p₁ ∧
      cnomaAvgRobotErr x (t - x) h₁ (m₁ : ℝ) D = ε₁Max := by
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  let E_sub : ℝ := (m₁ : ℝ) * t
  have hbud_eq : ∀ u : ℝ, nomaBudgetActuatorPower E_sub (m₁ : ℝ) u = t - u := by
    intro u
    rw [nomaBudgetActuatorPower_apply]
    dsimp [E_sub]
    field_simp [hm₁_pos.ne']
  have hp₂_pos : 0 < t - p₁ := by linarith
  have hfeas_noma : NomaFeasible h₁ h₁ D E_sub ε₁Max m₁ p₁ (t - p₁) := by
    rw [nomaFeasible_def]
    refine ⟨hp₁_pos, by linarith, ?_, ?_⟩
    · simpa [cnomaAvgRobotErr_apply] using havg_lt.le
    · dsimp [E_sub]; ring_nf; exact le_rfl
  have hpLb_lt : nomaP1ExactLb h₁ (m₁ : ℝ) D ε₁Max < p₁ :=
    noma_p1_exact_lower_bound_lt hh₁ hD hm₁ hε1 hfeas_noma
  obtain ⟨hpLb_pos, hpLb_eq⟩ := nomaP1ExactLb_spec hh₁ hm₁_pos hD hε0 hε1
  set pLb : ℝ := nomaP1ExactLb h₁ (m₁ : ℝ) D ε₁Max
  have hp₂Lb_pos : 0 < t - pLb := by linarith
  have havg_pLb_gt : ε₁Max < nomaAvgRobotErr pLb (t - pLb) h₁ (m₁ : ℝ) D :=
    hpLb_eq.symm.trans_lt
      (nomaRobotPerfectSicErr_lt_nomaAvgRobotErr hpLb_pos hp₂Lb_pos hh₁ hm₁_pos hD.le)
  have ht_eq : E_sub / (m₁ : ℝ) = t := by
    dsimp [E_sub]; field_simp [hm₁_pos.ne']
  have hsub : Icc pLb p₁ ⊆ Ioo 0 (E_sub / (m₁ : ℝ)) := fun u hu ↦
    ⟨lt_of_lt_of_le hpLb_pos hu.1, by rw [ht_eq]; linarith [hu.2]⟩
  have hcont : ContinuousOn (fun u ↦ nomaAvgRobotErr u (t - u) h₁ (m₁ : ℝ) D) (Icc pLb p₁) := by
    have hfun : (fun u ↦ nomaAvgRobotErr u (t - u) h₁ (m₁ : ℝ) D) =
        fun u ↦ nomaAvgRobotErr u (nomaBudgetActuatorPower E_sub (m₁ : ℝ) u) h₁ (m₁ : ℝ) D :=
      funext fun u ↦ by rw [hbud_eq]
    rw [hfun]
    exact (continuousOn_nomaAvgRobotErr_budget hh₁).mono hsub
  have havg_lt' : nomaAvgRobotErr p₁ (t - p₁) h₁ (m₁ : ℝ) D < ε₁Max := by
    simpa [cnomaAvgRobotErr_apply] using havg_lt
  obtain ⟨x, hx_mem, hx_eq⟩ :=
    intermediate_value_Icc' hpLb_lt.le hcont ⟨havg_lt'.le, havg_pLb_gt.le⟩
  refine ⟨x, lt_of_le_of_ne hx_mem.1 ?_, lt_of_le_of_ne hx_mem.2 ?_, ?_⟩
  · intro heq; rw [← heq] at hx_eq; exact havg_pLb_gt.ne hx_eq.symm
  · intro heq; rw [heq] at hx_eq; exact havg_lt'.ne hx_eq
  · simpa [cnomaAvgRobotErr_apply] using hx_eq

/-- **Reliability equality at C-NOMA optimum (Section III.D, line 633)**: at any global optimum of
Problem `\label{initial-cpro2}` with $0 < h_2 < h_1$, $h_3 > 0$, $D > 0$, and
$\varepsilon_1^{\max} \in (0, 1)$, the average robot decoding error constraint `\label{rhfiue}`
holds with equality: $\bar\varepsilon_1(p_1^\star, p_2^\star) = \varepsilon_1^{\max}$. -/
theorem cnoma_optimal_avgRobotErr_eq {h₁ h₂ h₃ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ pᵣ : ℝ}
    (hh₂ : 0 < h₂) (hh₂₁ : h₂ < h₁) (hD : 0 < D)
    (hε0 : 0 < ε₁Max) (hε1 : ε₁Max < 1)
    (hopt : IsCNomaOptimal h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ p₁ p₂ pᵣ) :
    cnomaAvgRobotErr p₁ p₂ h₁ m₁ D = ε₁Max := by
  have hh₁ : 0 < h₁ := lt_trans hh₂ hh₂₁
  rcases hopt with ⟨⟨hm₁, hm₂, hsum, hp₁, hp₁₂, hpᵣ, hε_le, hE⟩, hmin⟩
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  by_contra hne
  have hε_lt : cnomaAvgRobotErr p₁ p₂ h₁ (m₁ : ℝ) D < ε₁Max := lt_of_le_of_ne hε_le hne
  set t : ℝ := p₁ + p₂
  have hp₂_eq : p₂ = t - p₁ := by dsimp [t]; ring
  have hp₁_half : p₁ ≤ t / 2 := by dsimp [t]; linarith
  have hε_lt' : cnomaAvgRobotErr p₁ (t - p₁) h₁ (m₁ : ℝ) D < ε₁Max := by
    rwa [← hp₂_eq]
  obtain ⟨x, hxLb_lt, hx_lt, hx_eq⟩ :=
    exists_cnoma_sum_root_lt hh₁ hD hm₁ hε0 hε1 hp₁ hp₁_half hε_lt'
  obtain ⟨hpLb_pos, _⟩ := nomaP1ExactLb_spec hh₁ hm₁_pos hD hε0 hε1
  have hx_pos : 0 < x := lt_trans hpLb_pos hxLb_lt
  have hfeas' : CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ x (t - x) pᵣ := by
    refine ⟨hm₁, hm₂, hsum, hx_pos, by linarith, hpᵣ, hx_eq.le, ?_⟩
    have : x + (t - x) = p₁ + p₂ := by dsimp [t]; ring
    linarith
  have hle_obj := hmin m₁ m₂ x (t - x) pᵣ hfeas'
  let E_sub : ℝ := (m₁ : ℝ) * t
  have hbud_eq : ∀ u : ℝ, nomaBudgetActuatorPower E_sub (m₁ : ℝ) u = t - u := by
    intro u; rw [nomaBudgetActuatorPower_apply]; dsimp [E_sub]; field_simp [hm₁_pos.ne']
  have ht_eq : E_sub / (m₁ : ℝ) = t := by dsimp [E_sub]; field_simp [hm₁_pos.ne']
  have hp₂_pos : 0 < p₂ := lt_of_lt_of_le hp₁ hp₁₂
  have hp₁_lt_t : p₁ < E_sub / (m₁ : ℝ) := by rw [ht_eq]; dsimp [t]; linarith
  have hx_lt_t : x < E_sub / (m₁ : ℝ) := lt_trans hx_lt hp₁_lt_t
  have hsinr_h₁ : nomaSicDecodeActuatorSnr p₁ p₂ h₁ < nomaSicDecodeActuatorSnr x (t - x) h₁ := by
    rw [nomaSicDecodeActuatorSnr_apply, nomaSicDecodeActuatorSnr_apply, hp₂_eq,
      ← nomaActuatorSnr_apply p₁, ← nomaActuatorSnr_apply x, ← hbud_eq p₁, ← hbud_eq x]
    exact strictAntiOn_nomaActuatorSnr_budget hh₁ ⟨hx_pos, hx_lt_t⟩ ⟨hp₁, hp₁_lt_t⟩ hx_lt
  have hsinr_h₂ : cnomaActuatorDirectSnr p₁ p₂ h₂ < cnomaActuatorDirectSnr x (t - x) h₂ := by
    rw [cnomaActuatorDirectSnr_apply, cnomaActuatorDirectSnr_apply, hp₂_eq,
      ← nomaActuatorSnr_apply p₁, ← nomaActuatorSnr_apply x, ← hbud_eq p₁, ← hbud_eq x]
    exact strictAntiOn_nomaActuatorSnr_budget hh₂ ⟨hx_pos, hx_lt_t⟩ ⟨hp₁, hp₁_lt_t⟩ hx_lt
  have hγ₁_p_pos : 0 < nomaSicDecodeActuatorSnr p₁ p₂ h₁ := by
    rw [nomaSicDecodeActuatorSnr_apply]; exact div_pos (mul_pos hp₂_pos hh₁) (by positivity)
  have hγ₁_x_pos : 0 < nomaSicDecodeActuatorSnr x (t - x) h₁ := lt_trans hγ₁_p_pos hsinr_h₁
  have hγ₂_p_pos : 0 < cnomaActuatorDirectSnr p₁ p₂ h₂ := by
    rw [cnomaActuatorDirectSnr_apply]; exact div_pos (mul_pos hp₂_pos hh₂) (by positivity)
  have hγ₂_x_pos : 0 < cnomaActuatorDirectSnr x (t - x) h₂ := lt_trans hγ₂_p_pos hsinr_h₂
  have hε₂₁_lt : nomaSicDecodeActuatorErr x (t - x) h₁ (m₁ : ℝ) D <
      nomaSicDecodeActuatorErr p₁ p₂ h₁ (m₁ : ℝ) D := by
    rw [nomaSicDecodeActuatorErr_def, nomaSicDecodeActuatorErr_def]
    exact strictAntiOn_fblErr_snr hm₁_pos hD.le hγ₁_p_pos hγ₁_x_pos hsinr_h₁
  have hεh₂_lt : cnomaActuatorDirectErr x (t - x) h₂ (m₁ : ℝ) D <
      cnomaActuatorDirectErr p₁ p₂ h₂ (m₁ : ℝ) D := by
    rw [cnomaActuatorDirectErr_def, cnomaActuatorDirectErr_def]
    exact strictAntiOn_fblErr_snr hm₁_pos hD.le hγ₂_p_pos hγ₂_x_pos hsinr_h₂
  have hε₂_pos : 0 < relayPhase2ActuatorErr pᵣ h₃ (m₂ : ℝ) D := by
    rw [relayPhase2ActuatorErr_def]; exact fblErr_pos _ _ _
  have hε₂_lt1 : relayPhase2ActuatorErr pᵣ h₃ (m₂ : ℝ) D < 1 := by
    rw [relayPhase2ActuatorErr_def]; exact fblErr_lt_one _ _ _
  have hfac1_lt :
      (1 - nomaSicDecodeActuatorErr x (t - x) h₁ (m₁ : ℝ) D) *
          relayPhase2ActuatorErr pᵣ h₃ (m₂ : ℝ) D +
        nomaSicDecodeActuatorErr x (t - x) h₁ (m₁ : ℝ) D <
      (1 - nomaSicDecodeActuatorErr p₁ p₂ h₁ (m₁ : ℝ) D) *
          relayPhase2ActuatorErr pᵣ h₃ (m₂ : ℝ) D +
        nomaSicDecodeActuatorErr p₁ p₂ h₁ (m₁ : ℝ) D := by
    nlinarith
  have hfac1_pos :
      0 < (1 - nomaSicDecodeActuatorErr x (t - x) h₁ (m₁ : ℝ) D) *
          relayPhase2ActuatorErr pᵣ h₃ (m₂ : ℝ) D +
        nomaSicDecodeActuatorErr x (t - x) h₁ (m₁ : ℝ) D := by
    rw [nomaSicDecodeActuatorErr_def]
    exact add_pos (mul_pos (sub_pos.mpr (fblErr_lt_one _ _ _)) hε₂_pos) (fblErr_pos _ _ _)
  have hεh₂_x_pos : 0 < cnomaActuatorDirectErr x (t - x) h₂ (m₁ : ℝ) D := by
    rw [cnomaActuatorDirectErr_def]; exact fblErr_pos _ _ _
  have hobj_lt : cnomaAvgActuatorErr x (t - x) pᵣ h₁ h₂ h₃ (m₁ : ℝ) (m₂ : ℝ) D <
      cnomaAvgActuatorErr p₁ p₂ pᵣ h₁ h₂ h₃ (m₁ : ℝ) (m₂ : ℝ) D := by
    rw [cnomaAvgActuatorErr_def, cnomaAvgActuatorErr_def]
    exact mul_lt_mul'' hfac1_lt hεh₂_lt hfac1_pos.le hεh₂_x_pos.le
  linarith


/-! ### Phase 1 & 2 Power Bounds, Coupled Blocklength Bounds, and Search Reduction -/

/-- **Phase-1 power lower bounds (`\label{jtefrergt}`--`\label{nmjkioijjy}`)**: when
$p_1, p_2, h_1, m_1, D > 0$ and both $\varepsilon_1 < 1/2$ and $\varepsilon_2^1 < 1/2$, we have
$p_1 > (2^{D/m_1} - 1)/h_1$, $p_2 > (2^{D/m_1} - 1)(1 + p_1 h_1)/h_1$,
$p_2 > (2^{D/m_1} - 1) 2^{D/m_1}/h_1$, and $p_1 + p_2 > (2^{2D/m_1} - 1)/h_1$. -/
theorem cnoma_phase1_power_bounds {p₁ p₂ h₁ m₁ D : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hh₁ : 0 < h₁) (hm₁ : 0 < m₁) (hD : 0 < D)
    (hε₁ : nomaRobotPerfectSicErr p₁ h₁ m₁ D < 1 / 2)
    (hε₂₁ : nomaSicDecodeActuatorErr p₁ p₂ h₁ m₁ D < 1 / 2) :
    ((2 : ℝ) ^ (D / m₁) - 1) / h₁ < p₁ ∧
      (((2 : ℝ) ^ (D / m₁) - 1) * (1 + p₁ * h₁)) / h₁ < p₂ ∧
      (((2 : ℝ) ^ (D / m₁) - 1) * (2 : ℝ) ^ (D / m₁)) / h₁ < p₂ ∧
      ((2 : ℝ) ^ (2 * D / m₁) - 1) / h₁ < p₁ + p₂ := by
  rw [nomaRobotPerfectSicErr_apply, fblErr_lt_half_iff hm₁ (mul_pos hp₁ hh₁)] at hε₁
  have hpow₁ : (2 : ℝ) ^ (D / m₁) < 1 + p₁ * h₁ :=
    (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mp hε₁
  have hp₁_lb : ((2 : ℝ) ^ (D / m₁) - 1) / h₁ < p₁ :=
    (div_lt_iff₀ hh₁).mpr (by linarith)
  have hγ₂₁_pos : 0 < nomaSicDecodeActuatorSnr p₁ p₂ h₁ := by
    rw [nomaSicDecodeActuatorSnr_apply]; exact div_pos (mul_pos hp₂ hh₁) (by positivity)
  rw [nomaSicDecodeActuatorErr_def, fblErr_lt_half_iff hm₁ hγ₂₁_pos,
    nomaSicDecodeActuatorSnr_apply] at hε₂₁
  have hpow₂ : (2 : ℝ) ^ (D / m₁) < 1 + (p₂ * h₁) / (p₁ * h₁ + 1) :=
    (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mp hε₂₁
  have hd : 0 < p₁ * h₁ + 1 := by positivity
  have hmul₂ : ((2 : ℝ) ^ (D / m₁) - 1) * (1 + p₁ * h₁) < p₂ * h₁ := by
    have h1 := mul_lt_mul_of_pos_right hpow₂ hd
    have hsimp : (1 + (p₂ * h₁) / (p₁ * h₁ + 1)) * (p₁ * h₁ + 1) = p₁ * h₁ + 1 + p₂ * h₁ := by
      field_simp [hd.ne']
    linarith
  have hp₂_lb1 : (((2 : ℝ) ^ (D / m₁) - 1) * (1 + p₁ * h₁)) / h₁ < p₂ :=
    (div_lt_iff₀ hh₁).mpr hmul₂
  have hr_sub_pos : 0 < (2 : ℝ) ^ (D / m₁) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (div_pos hD hm₁))
  have hp₂_lb2 : (((2 : ℝ) ^ (D / m₁) - 1) * (2 : ℝ) ^ (D / m₁)) / h₁ < p₂ := by
    refine lt_trans ?_ hp₂_lb1
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hpow₁ hr_sub_pos) hh₁
  have hpow_sq : (2 : ℝ) ^ (D / m₁) * (2 : ℝ) ^ (D / m₁) = (2 : ℝ) ^ (2 * D / m₁) := by
    rw [← Real.rpow_add zero_lt_two]
    congr 1; ring
  have hsum_lb : ((2 : ℝ) ^ (2 * D / m₁) - 1) / h₁ < p₁ + p₂ := by
    have hadd := add_lt_add hp₁_lb hp₂_lb2
    have hident :
        ((2 : ℝ) ^ (D / m₁) - 1) / h₁ +
          (((2 : ℝ) ^ (D / m₁) - 1) * (2 : ℝ) ^ (D / m₁)) / h₁ =
        ((2 : ℝ) ^ (2 * D / m₁) - 1) / h₁ := by
      rw [← add_div, ← hpow_sq]
      congr 1; ring
    linarith
  exact ⟨hp₁_lb, hp₂_lb1, hp₂_lb2, hsum_lb⟩

/-- **Phase-2 relay power lower bound**: if $p_r, h_3, m_2, D > 0$ and
$\varepsilon_2 < 1/2$, then $p_r > (2^{D/m_2} - 1)/h_3$. -/
theorem cnoma_relay_power_lower_bound {pᵣ h₃ m₂ D : ℝ} (hpᵣ : 0 < pᵣ) (hh₃ : 0 < h₃)
    (hm₂ : 0 < m₂) (hε₂ : relayPhase2ActuatorErr pᵣ h₃ m₂ D < 1 / 2) :
    relayRelayPowerLowerBound h₃ m₂ D < pᵣ := by
  rw [relayPhase2ActuatorErr_apply, fblErr_lt_half_iff hm₂ (mul_pos hpᵣ hh₃)] at hε₂
  rw [relayRelayPowerLowerBound_def, div_lt_iff₀ hh₃]
  have hpow := (Real.lt_logb_iff_rpow_lt one_lt_two
    (by positivity : 0 < 1 + pᵣ * h₃)).mp hε₂
  linarith

/-- Converged iterative lower bound $m_1^{\mathrm{lb}}$ for $m_1$ in C-NOMA (Section III.D,
line 659), coinciding with the coupled relay-assisted iteration `relayM1Lb`. -/
def cnomaM1Lb (h₁ h₃ D E_tot : ℝ) (M : ℕ) : ℕ :=
  relayM1Lb h₁ h₃ D E_tot M

/-- Defining formula for `cnomaM1Lb`. -/
theorem cnomaM1Lb_def (h₁ h₃ D E_tot : ℝ) (M : ℕ) :
    cnomaM1Lb h₁ h₃ D E_tot M = relayM1Lb h₁ h₃ D E_tot M := by
  rw [cnomaM1Lb]

/-- Converged iterative lower bound $m_2^{\mathrm{lb}}$ for $m_2$ in C-NOMA (Section III.D,
line 659), coinciding with `relayM2Lb`. -/
def cnomaM2Lb (h₁ h₃ D E_tot : ℝ) (M : ℕ) : ℕ :=
  relayM2Lb h₁ h₃ D E_tot M

/-- Defining formula for `cnomaM2Lb`. -/
theorem cnomaM2Lb_def (h₁ h₃ D E_tot : ℝ) (M : ℕ) :
    cnomaM2Lb h₁ h₃ D E_tot M = relayM2Lb h₁ h₃ D E_tot M := by
  rw [cnomaM2Lb]

/-- Upper bound $m_1^{\mathrm{ub}} = M - m_2^{\mathrm{lb}}$ for $m_1$ in C-NOMA (Section III.D,
line 659). -/
def cnomaM1Ub (h₁ h₃ D E_tot : ℝ) (M : ℕ) : ℕ :=
  M - cnomaM2Lb h₁ h₃ D E_tot M

/-- Defining formula for `cnomaM1Ub`. -/
theorem cnomaM1Ub_def (h₁ h₃ D E_tot : ℝ) (M : ℕ) :
    cnomaM1Ub h₁ h₃ D E_tot M = M - cnomaM2Lb h₁ h₃ D E_tot M := by
  rw [cnomaM1Ub]

/-- Lower bound $p_1^{\mathrm{lb}}$ solving $\varepsilon_1(p_1) = \varepsilon_1^{\max}$ for given
$m_1$ (Section III.D, line 659). -/
def cnomaP1Lb (h₁ m₁ D ε₁Max : ℝ) : ℝ :=
  nomaP1ExactLb h₁ m₁ D ε₁Max

/-- Defining formula for `cnomaP1Lb`. -/
theorem cnomaP1Lb_def (h₁ m₁ D ε₁Max : ℝ) :
    cnomaP1Lb h₁ m₁ D ε₁Max = nomaP1ExactLb h₁ m₁ D ε₁Max := by
  rw [cnomaP1Lb]

/-- Given-$m_1$ lower bound $p_2^{\mathrm{lb}} = (2^{D/m_1} - 1)(1 + p_1^{\mathrm{lb}} h_1)/h_1$
on $p_2$. -/
def cnomaP2Lb (h₁ m₁ D ε₁Max : ℝ) : ℝ :=
  (((2 : ℝ) ^ (D / m₁) - 1) * (1 + cnomaP1Lb h₁ m₁ D ε₁Max * h₁)) / h₁

/-- Defining formula for `cnomaP2Lb`. -/
theorem cnomaP2Lb_def (h₁ m₁ D ε₁Max : ℝ) :
    cnomaP2Lb h₁ m₁ D ε₁Max =
      (((2 : ℝ) ^ (D / m₁) - 1) * (1 + cnomaP1Lb h₁ m₁ D ε₁Max * h₁)) / h₁ := by
  rw [cnomaP2Lb]

/-- Given-$m_1$ lower bound $m_2^{\mathrm{lb}}(m_1)$ on $m_2$ from
$E_{\mathrm{tot}} - m_1(p_1^{\mathrm{lb}} + p_2^{\mathrm{lb}}) \ge g_{h_3, D}(m_2)$. -/
def cnomaGivenM1M2Lb (h₁ h₃ D E_tot ε₁Max : ℝ) (M m₁ : ℕ) : ℕ :=
  minBlocklengthBelow h₃ D
    (E_tot - (m₁ : ℝ) * (cnomaP1Lb h₁ m₁ D ε₁Max + cnomaP2Lb h₁ m₁ D ε₁Max))
    (M - m₁)

/-- Defining formula for `cnomaGivenM1M2Lb`. -/
theorem cnomaGivenM1M2Lb_def (h₁ h₃ D E_tot ε₁Max : ℝ) (M m₁ : ℕ) :
    cnomaGivenM1M2Lb h₁ h₃ D E_tot ε₁Max M m₁ =
      minBlocklengthBelow h₃ D
        (E_tot - (m₁ : ℝ) * (cnomaP1Lb h₁ m₁ D ε₁Max + cnomaP2Lb h₁ m₁ D ε₁Max))
        (M - m₁) := by
  rw [cnomaGivenM1M2Lb]

/-- Lower bound $t^{\mathrm{lb}} = p_1^{\mathrm{lb}} + p_2^{\mathrm{lb}}$ on $t = p_1 + p_2$
(Section III.D, line 681). -/
def cnomaTotalPhase1PowerLb (h₁ m₁ D ε₁Max : ℝ) : ℝ :=
  cnomaP1Lb h₁ m₁ D ε₁Max + cnomaP2Lb h₁ m₁ D ε₁Max

/-- Defining formula for `cnomaTotalPhase1PowerLb`. -/
theorem cnomaTotalPhase1PowerLb_def (h₁ m₁ D ε₁Max : ℝ) :
    cnomaTotalPhase1PowerLb h₁ m₁ D ε₁Max =
      cnomaP1Lb h₁ m₁ D ε₁Max + cnomaP2Lb h₁ m₁ D ε₁Max := by
  rw [cnomaTotalPhase1PowerLb]

/-- Upper bound $t^{\mathrm{ub}} = \frac{1}{m_1}\bigl(E_{\mathrm{tot}} -
\frac{m_2}{h_3}(2^{D/m_2} - 1)\bigr)$ on $t = p_1 + p_2$. -/
def cnomaTotalPhase1PowerUb (h₃ E_tot m₁ m₂ D : ℝ) : ℝ :=
  (1 / m₁) * (E_tot - (m₂ / h₃) * ((2 : ℝ) ^ (D / m₂) - 1))

/-- Defining formula for `cnomaTotalPhase1PowerUb`. -/
theorem cnomaTotalPhase1PowerUb_def (h₃ E_tot m₁ m₂ D : ℝ) :
    cnomaTotalPhase1PowerUb h₃ E_tot m₁ m₂ D =
      (1 / m₁) * (E_tot - (m₂ / h₃) * ((2 : ℝ) ^ (D / m₂) - 1)) := by
  rw [cnomaTotalPhase1PowerUb]

/-- Upper bound $p_1^{\mathrm{up}} = \min\{t \cdot 2^{-D/m_1} - \frac{1}{h_1} +
\frac{1}{h_1} 2^{-D/m_1}, \frac{t}{2}\}$ on $p_1$ for fixed $t = p_1 + p_2$ (Section III.D,
line 679). -/
def cnomaP1Ub (h₁ m₁ D t : ℝ) : ℝ :=
  min (t * (2 : ℝ) ^ (-D / m₁) - 1 / h₁ + (2 : ℝ) ^ (-D / m₁) / h₁) (t / 2)

/-- Defining formula for `cnomaP1Ub`. -/
theorem cnomaP1Ub_def (h₁ m₁ D t : ℝ) :
    cnomaP1Ub h₁ m₁ D t =
      min (t * (2 : ℝ) ^ (-D / m₁) - 1 / h₁ + (2 : ℝ) ^ (-D / m₁) / h₁) (t / 2) := by
  rw [cnomaP1Ub]

/-- Relay power $p_r = (E_{\mathrm{tot}} - t m_1) / m_2$ determined by active energy constraint
for $t = p_1 + p_2$ (Section III.D, line 679). -/
def cnomaRelayPowerOfTotal (E_tot m₁ m₂ t : ℝ) : ℝ :=
  (E_tot - t * m₁) / m₂

/-- Defining formula for `cnomaRelayPowerOfTotal`. -/
theorem cnomaRelayPowerOfTotal_def (E_tot m₁ m₂ t : ℝ) :
    cnomaRelayPowerOfTotal E_tot m₁ m₂ t = (E_tot - t * m₁) / m₂ := by
  rw [cnomaRelayPowerOfTotal]

/-- **Soundness of C-NOMA power and blocklength bounds
(`\label{jtefrergt}`--`\label{dewafre}`)**: for any C-NOMA feasible tuple $(m_1, m_2, p_1, p_2,
p_r)$ with
$\varepsilon_1^{\max} \in (0, 1/2)$, $\varepsilon_2^1 < 1/2$, and $\varepsilon_2 < 1/2$, all
power and blocklength bounds hold simultaneously. -/
theorem cnoma_power_and_blocklength_bounds_of_feasible {h₁ h₂ h₃ D E_tot ε₁Max : ℝ}
    {M m₁ m₂ : ℕ} {p₁ p₂ pᵣ : ℝ} (hh₁ : 0 < h₁) (hh₃ : 0 < h₃) (hD : 0 < D)
    (hε0 : 0 < ε₁Max) (hεHalf : ε₁Max < 1 / 2)
    (hfeas : CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ p₁ p₂ pᵣ)
    (hε₂₁ : nomaSicDecodeActuatorErr p₁ p₂ h₁ m₁ D < 1 / 2)
    (hε₂ : relayPhase2ActuatorErr pᵣ h₃ m₂ D < 1 / 2) :
    cnomaM1Lb h₁ h₃ D E_tot M ≤ m₁ ∧
      m₁ ≤ cnomaM1Ub h₁ h₃ D E_tot M ∧
      cnomaM2Lb h₁ h₃ D E_tot M ≤ m₂ ∧
      cnomaGivenM1M2Lb h₁ h₃ D E_tot ε₁Max M m₁ ≤ m₂ ∧
      m₂ ≤ M - m₁ ∧
      cnomaP1Lb h₁ m₁ D ε₁Max < p₁ ∧
      cnomaP2Lb h₁ m₁ D ε₁Max < p₂ ∧
      p₁ ≤ cnomaP1Ub h₁ m₁ D (p₁ + p₂) ∧
      relayRelayPowerLowerBound h₃ m₂ D < pᵣ ∧
      cnomaTotalPhase1PowerLb h₁ m₁ D ε₁Max < p₁ + p₂ ∧
      p₁ + p₂ < cnomaTotalPhase1PowerUb h₃ E_tot m₁ m₂ D := by
  rcases hfeas with ⟨hm₁, hm₂, hsum, hp₁, hp₁₂, hpᵣ, hε_avg, hE⟩
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  have hp₂ : 0 < p₂ := lt_of_lt_of_le hp₁ hp₁₂
  have hε1 : ε₁Max < 1 := by linarith
  have hε_avg' : nomaAvgRobotErr p₁ p₂ h₁ (m₁ : ℝ) D ≤ ε₁Max := by
    simpa [cnomaAvgRobotErr_apply] using hε_avg
  have hε₁_lt : nomaRobotPerfectSicErr p₁ h₁ (m₁ : ℝ) D < ε₁Max :=
    lt_of_lt_of_le (nomaRobotPerfectSicErr_lt_nomaAvgRobotErr hp₁ hp₂ hh₁ hm₁_pos hD.le) hε_avg'
  have hε₁_half : nomaRobotPerfectSicErr p₁ h₁ (m₁ : ℝ) D < 1 / 2 := lt_trans hε₁_lt hεHalf
  obtain ⟨_, hp₂_sinr, _, hsum_lb⟩ :=
    cnoma_phase1_power_bounds hp₁ hp₂ hh₁ hm₁_pos hD hε₁_half hε₂₁
  have hpᵣ_lb := cnoma_relay_power_lower_bound hpᵣ hh₃ hm₂_pos hε₂
  have hp₁_lb : cnomaP1Lb h₁ (m₁ : ℝ) D ε₁Max < p₁ := by
    rw [cnomaP1Lb_def]
    exact noma_p1_exact_lower_bound_lt (h₂ := h₁) hh₁ hD hm₁ hε1
      ((nomaFeasible_def _ _ _ _ _ _ _ _).mpr ⟨hp₁, hp₁₂, hε_avg', le_rfl⟩)
  have hr_sub_pos : 0 < (2 : ℝ) ^ (D / (m₁ : ℝ)) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (div_pos hD hm₁_pos))
  have hp₂_lb : cnomaP2Lb h₁ (m₁ : ℝ) D ε₁Max < p₂ := by
    rw [cnomaP2Lb_def]
    have hmul :
        ((2 : ℝ) ^ (D / (m₁ : ℝ)) - 1) * (1 + cnomaP1Lb h₁ (m₁ : ℝ) D ε₁Max * h₁) <
          ((2 : ℝ) ^ (D / (m₁ : ℝ)) - 1) * (1 + p₁ * h₁) :=
      mul_lt_mul_of_pos_left (by nlinarith) hr_sub_pos
    exact lt_trans (div_lt_div_of_pos_right hmul hh₁) hp₂_sinr
  have hp₁_ub : p₁ ≤ cnomaP1Ub h₁ (m₁ : ℝ) D (p₁ + p₂) := by
    rw [cnomaP1Ub_def, le_min_iff]
    refine ⟨?_, by linarith⟩
    have hmul1 : ((2 : ℝ) ^ (D / (m₁ : ℝ)) - 1) * (1 + p₁ * h₁) < p₂ * h₁ :=
      (div_lt_iff₀ hh₁).mp hp₂_sinr
    have hmul2 : (2 : ℝ) ^ (D / (m₁ : ℝ)) * (p₁ * h₁ + 1) < (p₁ + p₂) * h₁ + 1 := by
      linarith
    have hneg_pow : (2 : ℝ) ^ (-D / (m₁ : ℝ)) * (2 : ℝ) ^ (D / (m₁ : ℝ)) = 1 := by
      rw [← Real.rpow_add zero_lt_two,
        show -D / (m₁ : ℝ) + D / (m₁ : ℝ) = 0 by ring, Real.rpow_zero]
    have hneg_pos : 0 < (2 : ℝ) ^ (-D / (m₁ : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
    have hp₁h_lt : p₁ * h₁ + 1 < (2 : ℝ) ^ (-D / (m₁ : ℝ)) * ((p₁ + p₂) * h₁ + 1) := by
      calc p₁ * h₁ + 1
          = ((2 : ℝ) ^ (-D / (m₁ : ℝ)) * (2 : ℝ) ^ (D / (m₁ : ℝ))) * (p₁ * h₁ + 1) := by
            rw [hneg_pow, one_mul]
        _ = (2 : ℝ) ^ (-D / (m₁ : ℝ)) * ((2 : ℝ) ^ (D / (m₁ : ℝ)) * (p₁ * h₁ + 1)) := by ring
        _ < (2 : ℝ) ^ (-D / (m₁ : ℝ)) * ((p₁ + p₂) * h₁ + 1) :=
            mul_lt_mul_of_pos_left hmul2 hneg_pos
    refine ((le_div_iff₀ hh₁).mpr (by linarith :
      p₁ * h₁ ≤ (2 : ℝ) ^ (-D / (m₁ : ℝ)) * ((p₁ + p₂) * h₁ + 1) - 1)).trans_eq ?_
    field_simp [hh₁.ne']; ring
  have ht_lb : cnomaTotalPhase1PowerLb h₁ (m₁ : ℝ) D ε₁Max < p₁ + p₂ := by
    rw [cnomaTotalPhase1PowerLb_def]; linarith
  have ht_ub : p₁ + p₂ < cnomaTotalPhase1PowerUb h₃ E_tot (m₁ : ℝ) (m₂ : ℝ) D := by
    rw [cnomaTotalPhase1PowerUb_def]
    have hpᵣ_lb' : ((2 : ℝ) ^ (D / (m₂ : ℝ)) - 1) / h₃ < pᵣ := by
      rwa [relayRelayPowerLowerBound_def] at hpᵣ_lb
    have hm₂_mul := mul_lt_mul_of_pos_left hpᵣ_lb' hm₂_pos
    have h1 : (m₁ : ℝ) * (p₁ + p₂) + (m₂ : ℝ) * (((2 : ℝ) ^ (D / (m₂ : ℝ)) - 1) / h₃) < E_tot := by
      linarith
    have h2 : p₁ + p₂ < (E_tot - (m₂ : ℝ) * (((2 : ℝ) ^ (D / (m₂ : ℝ)) - 1) / h₃)) / (m₁ : ℝ) :=
      (lt_div_iff₀ hm₁_pos).mpr (by linarith)
    refine h2.trans_eq ?_
    field_simp [hm₁_pos.ne', hh₃.ne']
  have hrel_err_half : relayPhase1RobotErr (p₁ + p₂) h₁ (m₁ : ℝ) D < 1 / 2 := by
    rw [relayPhase1RobotErr_apply, fblErr_lt_half_iff hm₁_pos (mul_pos (by linarith) hh₁)]
    have h1p : (2 : ℝ) ^ (2 * D / (m₁ : ℝ)) < 1 + (p₁ + p₂) * h₁ := by
      have := (div_lt_iff₀ hh₁).mp hsum_lb; linarith
    exact (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mpr h1p
  set ε₁' : ℝ := max (1 / 4) (relayPhase1RobotErr (p₁ + p₂) h₁ (m₁ : ℝ) D)
  have hfeas_rel : RelayFeasible h₁ h₂ h₃ D E_tot ε₁' M m₁ m₂ (p₁ + p₂) pᵣ :=
    (relayFeasible_iff _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hm₁, hm₂, hsum, by linarith, hpᵣ, le_max_right _ _, hE⟩
  obtain ⟨hm₁_lb, hm₁_ub, hm₂_lb, _, hm₂_ub⟩ :=
    relay_blocklength_bounds_of_feasible hh₁ hh₃ hD (by positivity)
      (max_lt (by norm_num) hrel_err_half) hfeas_rel hε₂
  have hgiven_m2 : cnomaGivenM1M2Lb h₁ h₃ D E_tot ε₁Max M m₁ ≤ m₂ := by
    rw [cnomaGivenM1M2Lb_def]
    have hcost₂ : energyCost h₃ D (m₂ : ℝ) < (m₂ : ℝ) * pᵣ := by
      rw [← mul_relayRelayPowerLowerBound_eq_energyCost]
      exact mul_lt_mul_of_pos_left hpᵣ_lb hm₂_pos
    have hsum_tlb : (m₁ : ℝ) * (cnomaP1Lb h₁ (m₁ : ℝ) D ε₁Max + cnomaP2Lb h₁ (m₁ : ℝ) D ε₁Max) <
        (m₁ : ℝ) * (p₁ + p₂) :=
      mul_lt_mul_of_pos_left (by linarith) hm₁_pos
    exact minBlocklengthBelow_le_of_lt hm₂ (by omega) (by linarith)
  rw [cnomaM1Lb_def, cnomaM1Ub_def, cnomaM2Lb_def]
  rw [relayM1Ub_def] at hm₁_ub
  exact ⟨hm₁_lb, hm₁_ub, hm₂_lb, hgiven_m2, hm₂_ub, hp₁_lb, hp₂_lb, hp₁_ub, hpᵣ_lb, ht_lb, ht_ub⟩

/-- **Search reduction for C-NOMA (`\label{hgjoj}`, Section III.D line 679)**: under
$0 < h_2 < h_1$, $h_3 > 0$, $D > 0$, and $\varepsilon_1^{\max} \in (0, 1)$, global optimality
`IsCNomaOptimal` is equivalent to setting $t = p_1 + p_2$, $p_2 = t - p_1$,
$p_r = (E_{\mathrm{tot}} - t m_1)/m_2$, $\bar\varepsilon_1(p_1, t - p_1) = \varepsilon_1^{\max}$,
and minimizing $\bar\varepsilon_2$ over all feasible $(m_1', m_2', t', p_1')$ satisfying the same
active energy and reliability equations. -/
theorem cnoma_optimal_iff_search {h₁ h₂ h₃ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ pᵣ : ℝ}
    (hh₂ : 0 < h₂) (hh₂₁ : h₂ < h₁) (hh₃ : 0 < h₃) (hD : 0 < D)
    (hε0 : 0 < ε₁Max) (hε1 : ε₁Max < 1) :
    IsCNomaOptimal h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ p₁ p₂ pᵣ ↔
      CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁ m₂ p₁ p₂ pᵣ ∧
        cnomaAvgRobotErr p₁ p₂ h₁ m₁ D = ε₁Max ∧
        pᵣ = cnomaRelayPowerOfTotal E_tot m₁ m₂ (p₁ + p₂) ∧
        ∀ m₁' m₂' : ℕ, ∀ t' p₁' : ℝ,
          CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁' m₂' p₁' (t' - p₁')
            (cnomaRelayPowerOfTotal E_tot m₁' m₂' t') →
          cnomaAvgRobotErr p₁' (t' - p₁') h₁ m₁' D = ε₁Max →
          cnomaAvgActuatorErr p₁ p₂ pᵣ h₁ h₂ h₃ m₁ m₂ D ≤
            cnomaAvgActuatorErr p₁' (t' - p₁')
              (cnomaRelayPowerOfTotal E_tot m₁' m₂' t') h₁ h₂ h₃ m₁' m₂' D := by
  have hh₁ : 0 < h₁ := lt_trans hh₂ hh₂₁
  constructor
  · intro hopt
    have hE_eq := cnoma_optimal_energy_eq hh₃ hD hopt
    have havg_eq := cnoma_optimal_avgRobotErr_eq hh₂ hh₂₁ hD hε0 hε1 hopt
    have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hopt.1.2.1
    have hpᵣ_eq : pᵣ = cnomaRelayPowerOfTotal E_tot (m₁ : ℝ) (m₂ : ℝ) (p₁ + p₂) := by
      rw [cnomaRelayPowerOfTotal_def, eq_div_iff hm₂_pos.ne']
      linarith
    refine ⟨hopt.1, havg_eq, hpᵣ_eq, fun m₁' m₂' t' p₁' hfeas' _ ↦ ?_⟩
    exact hopt.2 m₁' m₂' p₁' (t' - p₁') (cnomaRelayPowerOfTotal E_tot m₁' m₂' t') hfeas'
  · rintro ⟨hfeas, _, _, hmin⟩
    refine ⟨hfeas, fun m₁' m₂' p₁' p₂' pᵣ' hfeas' ↦ ?_⟩
    rcases hfeas' with ⟨hm₁', hm₂', hsum', hp₁', hp₁₂', hpᵣ', hε', hE'⟩
    have hm₁'_pos : (0 : ℝ) < (m₁' : ℝ) := Nat.cast_pos.mpr hm₁'
    have hm₂'_pos : (0 : ℝ) < (m₂' : ℝ) := Nat.cast_pos.mpr hm₂'
    set t' : ℝ := p₁' + p₂'
    have hp₂'_eq : p₂' = t' - p₁' := by dsimp [t']; ring
    set pᵣ'' : ℝ := cnomaRelayPowerOfTotal E_tot (m₁' : ℝ) (m₂' : ℝ) t'
    have hpᵣ'_le : pᵣ' ≤ pᵣ'' := by
      dsimp [pᵣ'', t']
      rw [cnomaRelayPowerOfTotal_def, le_div_iff₀ hm₂'_pos]
      linarith
    have hpᵣ''_pos : 0 < pᵣ'' := lt_of_lt_of_le hpᵣ' hpᵣ'_le
    have hE'' : (m₁' : ℝ) * (p₁' + (t' - p₁')) + (m₂' : ℝ) * pᵣ'' = E_tot := by
      dsimp [pᵣ'', t']
      rw [cnomaRelayPowerOfTotal_def]
      field_simp [hm₂'_pos.ne']
      ring
    have hfeas'' : CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁' m₂' p₁' (t' - p₁') pᵣ'' :=
      ⟨hm₁', hm₂', hsum', hp₁', by linarith, hpᵣ''_pos, by rwa [← hp₂'_eq], hE''.le⟩
    have hobj_le₁ :
        cnomaAvgActuatorErr p₁' (t' - p₁') pᵣ'' h₁ h₂ h₃ m₁' m₂' D ≤
          cnomaAvgActuatorErr p₁' p₂' pᵣ' h₁ h₂ h₃ m₁' m₂' D := by
      rw [hp₂'_eq]
      rcases eq_or_lt_of_le hpᵣ'_le with heq | hlt
      · rw [heq]
      · exact (strictAntiOn_cnomaAvgActuatorErr_relayPower p₁' (t' - p₁') h₁ h₂ hh₃ hm₂'_pos
          hD.le hpᵣ' hpᵣ''_pos hlt).le
    rcases eq_or_lt_of_le (by rwa [← hp₂'_eq] :
        cnomaAvgRobotErr p₁' (t' - p₁') h₁ (m₁' : ℝ) D ≤ ε₁Max) with havg_eq' | havg_lt'
    · exact (hmin m₁' m₂' t' p₁' hfeas'' havg_eq').trans hobj_le₁
    · obtain ⟨x, hxLb_lt, hx_lt, hx_eq⟩ :=
        exists_cnoma_sum_root_lt hh₁ hD hm₁' hε0 hε1 hp₁' (by dsimp [t']; linarith) havg_lt'
      obtain ⟨hpLb'_pos, _⟩ := nomaP1ExactLb_spec hh₁ hm₁'_pos hD hε0 hε1
      have hx_pos : 0 < x := lt_trans hpLb'_pos hxLb_lt
      have hfeas_x : CNomaFeasible h₁ h₂ h₃ D E_tot ε₁Max M m₁' m₂' x (t' - x) pᵣ'' :=
        ⟨hm₁', hm₂', hsum', hx_pos, by linarith, hpᵣ''_pos, hx_eq.le, by
          have : x + (t' - x) = p₁' + (t' - p₁') := by ring
          linarith⟩
      have hmin_x := hmin m₁' m₂' t' x hfeas_x hx_eq
      let E_sub : ℝ := (m₁' : ℝ) * t'
      have hbud_eq : ∀ u : ℝ, nomaBudgetActuatorPower E_sub (m₁' : ℝ) u = t' - u := by
        intro u; rw [nomaBudgetActuatorPower_apply]; dsimp [E_sub]; field_simp [hm₁'_pos.ne']
      have ht'_eq : E_sub / (m₁' : ℝ) = t' := by dsimp [E_sub]; field_simp [hm₁'_pos.ne']
      have hp₂'_pos : 0 < p₂' := lt_of_lt_of_le hp₁' hp₁₂'
      have hp₁'_lt_t : p₁' < E_sub / (m₁' : ℝ) := by rw [ht'_eq]; dsimp [t']; linarith
      have hx_lt_t : x < E_sub / (m₁' : ℝ) := lt_trans hx_lt hp₁'_lt_t
      have hsinr_h₁ : nomaSicDecodeActuatorSnr p₁' (t' - p₁') h₁ <
          nomaSicDecodeActuatorSnr x (t' - x) h₁ := by
        rw [nomaSicDecodeActuatorSnr_apply, nomaSicDecodeActuatorSnr_apply,
          ← nomaActuatorSnr_apply p₁', ← nomaActuatorSnr_apply x, ← hbud_eq p₁', ← hbud_eq x]
        exact strictAntiOn_nomaActuatorSnr_budget hh₁ ⟨hx_pos, hx_lt_t⟩ ⟨hp₁', hp₁'_lt_t⟩ hx_lt
      have hsinr_h₂ : cnomaActuatorDirectSnr p₁' (t' - p₁') h₂ <
          cnomaActuatorDirectSnr x (t' - x) h₂ := by
        rw [cnomaActuatorDirectSnr_apply, cnomaActuatorDirectSnr_apply,
          ← nomaActuatorSnr_apply p₁', ← nomaActuatorSnr_apply x, ← hbud_eq p₁', ← hbud_eq x]
        exact strictAntiOn_nomaActuatorSnr_budget hh₂ ⟨hx_pos, hx_lt_t⟩ ⟨hp₁', hp₁'_lt_t⟩ hx_lt
      have hγ₁_p_pos : 0 < nomaSicDecodeActuatorSnr p₁' (t' - p₁') h₁ := by
        rw [nomaSicDecodeActuatorSnr_apply, ← hp₂'_eq]
        exact div_pos (mul_pos hp₂'_pos hh₁) (by positivity)
      have hγ₂_p_pos : 0 < cnomaActuatorDirectSnr p₁' (t' - p₁') h₂ := by
        rw [cnomaActuatorDirectSnr_apply, ← hp₂'_eq]
        exact div_pos (mul_pos hp₂'_pos hh₂) (by positivity)
      have hε₂₁_lt : nomaSicDecodeActuatorErr x (t' - x) h₁ (m₁' : ℝ) D <
          nomaSicDecodeActuatorErr p₁' (t' - p₁') h₁ (m₁' : ℝ) D := by
        rw [nomaSicDecodeActuatorErr_def, nomaSicDecodeActuatorErr_def]
        exact strictAntiOn_fblErr_snr hm₁'_pos hD.le hγ₁_p_pos
          (lt_trans hγ₁_p_pos hsinr_h₁) hsinr_h₁
      have hεh₂_lt : cnomaActuatorDirectErr x (t' - x) h₂ (m₁' : ℝ) D <
          cnomaActuatorDirectErr p₁' (t' - p₁') h₂ (m₁' : ℝ) D := by
        rw [cnomaActuatorDirectErr_def, cnomaActuatorDirectErr_def]
        exact strictAntiOn_fblErr_snr hm₁'_pos hD.le hγ₂_p_pos
          (lt_trans hγ₂_p_pos hsinr_h₂) hsinr_h₂
      have hε₂_pos : 0 < relayPhase2ActuatorErr pᵣ'' h₃ (m₂' : ℝ) D := by
        rw [relayPhase2ActuatorErr_def]; exact fblErr_pos _ _ _
      have hε₂_lt1 : relayPhase2ActuatorErr pᵣ'' h₃ (m₂' : ℝ) D < 1 := by
        rw [relayPhase2ActuatorErr_def]; exact fblErr_lt_one _ _ _
      have hfac1_pos :
          0 < (1 - nomaSicDecodeActuatorErr x (t' - x) h₁ (m₁' : ℝ) D) *
              relayPhase2ActuatorErr pᵣ'' h₃ (m₂' : ℝ) D +
            nomaSicDecodeActuatorErr x (t' - x) h₁ (m₁' : ℝ) D := by
        rw [nomaSicDecodeActuatorErr_def]
        exact add_pos (mul_pos (sub_pos.mpr (fblErr_lt_one _ _ _)) hε₂_pos) (fblErr_pos _ _ _)
      have hobj_lt_x :
          cnomaAvgActuatorErr x (t' - x) pᵣ'' h₁ h₂ h₃ (m₁' : ℝ) (m₂' : ℝ) D <
            cnomaAvgActuatorErr p₁' (t' - p₁') pᵣ'' h₁ h₂ h₃ (m₁' : ℝ) (m₂' : ℝ) D := by
        rw [cnomaAvgActuatorErr_def, cnomaAvgActuatorErr_def]
        exact mul_lt_mul'' (by nlinarith) hεh₂_lt hfac1_pos.le
          (by rw [cnomaActuatorDirectErr_def]; exact (fblErr_pos _ _ _).le)
      exact hmin_x.trans (hobj_lt_x.le.trans hobj_le₁)

end Papers.arxiv_1911_13050

end

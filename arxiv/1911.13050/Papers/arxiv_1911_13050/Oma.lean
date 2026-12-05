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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Orthogonal Multiple Access (OMA) Transmission and Blocklength-Power Optimization

This module formalizes Section III.A (`\label{scheme}` -> `OMA transmission`) and Appendices A
and B of Hong Ren, Cunhua Pan, Yansha Deng, Maged
Elkashlan, and Arumugam Nallanathan, *Joint Power and Blocklength Optimization for URLLC in a
Factory Automation Scenario* (`arXiv:1911.13050v1`), under standard Lean axioms:

1. **OMA System Model & Resource Allocation Problem (`\label{rejih}`--`\label{initial-pro1}`)**:
   `omaRobotSnr`, `omaActuatorSnr`, `omaRobotErr`, `omaActuatorErr`, `OmaFeasible`, and
   `IsOmaOptimal`.
2. **Lemma 1 (`\label{lemma1}`, Appendix A)**:
   At any optimal solution of the OMA resource allocation problem, both
   the robot reliability constraint and the total energy budget constraint hold with equality
   (`oma_optimal_robotErr_eq`,
   `oma_optimal_energy_eq`).
3. **Blocklength Lower/Upper Bounds & Iterative Tightening (`\label{joihjtj}`--`\label{hgirjoj}`)**:
   Minimum blocklength energy-cost bounds (`oma_blocklength_energyCost_lt`), initial and coupled
   iterative lower-bound sequences `m1LbSeq` and `m2LbSeq`, finite-step stabilization (`m1Lb`,
   `m2Lb`), given-$m_1$ lower bound `omaSecondLowerBound`, and exact global-optimality reduction
   of Algorithm 1 (`oma_alg1_exact_reduction`).
4. **High-SNR Special Case & Theorem 1 (`\label{sfreref}`--`\label{theorem1}`, Appendix B)**:
   Relaxed high-SNR objective `omaHighSnrObj` ($\tilde g(m_2)$), exact first and second derivatives
   (`hasDerivAt_omaHighSnrObj`, `hasDerivAt_deriv_omaHighSnrObj`), concavity inequality
   (`oma_highSnr_concavity_ineq`), strict concavity (`strictConcaveOn_omaHighSnrObj`), and
   endpoint/interior stationary-point trichotomy (`oma_highSnr_optimal_blocklength_trichotomy`).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_13050

open Filter Set
open scoped Topology

/-! ### OMA System Model and Resource Allocation Problem -/

/-- Received SNR $\gamma_1 = p_1 h_1$ at the robot. -/
def omaRobotSnr (p₁ h₁ : ℝ) : ℝ :=
  p₁ * h₁

/-- Defining formula for `omaRobotSnr`. -/
theorem omaRobotSnr_def (p₁ h₁ : ℝ) :
    omaRobotSnr p₁ h₁ = p₁ * h₁ := by
  rw [omaRobotSnr]

/-- Received SNR $\gamma_2 = p_2 h_2$ at the actuator. -/
def omaActuatorSnr (p₂ h₂ : ℝ) : ℝ :=
  p₂ * h₂

/-- Defining formula for `omaActuatorSnr`. -/
theorem omaActuatorSnr_def (p₂ h₂ : ℝ) :
    omaActuatorSnr p₂ h₂ = p₂ * h₂ := by
  rw [omaActuatorSnr]

/-- Finite-blocklength decoding error probability $\varepsilon_1 = Q(f(p_1 h_1, m_1, D))$
at the robot. -/
def omaRobotErr (p₁ h₁ m₁ D : ℝ) : ℝ :=
  fblErr (omaRobotSnr p₁ h₁) m₁ D

/-- Defining formula for `omaRobotErr`. -/
theorem omaRobotErr_def (p₁ h₁ m₁ D : ℝ) :
    omaRobotErr p₁ h₁ m₁ D = fblErr (omaRobotSnr p₁ h₁) m₁ D := by
  rw [omaRobotErr]

/-- Finite-blocklength decoding error probability $\varepsilon_2 = Q(f(p_2 h_2, m_2, D))$
at the actuator. -/
def omaActuatorErr (p₂ h₂ m₂ D : ℝ) : ℝ :=
  fblErr (omaActuatorSnr p₂ h₂) m₂ D

/-- Defining formula for `omaActuatorErr`. -/
theorem omaActuatorErr_def (p₂ h₂ m₂ D : ℝ) :
    omaActuatorErr p₂ h₂ m₂ D = fblErr (omaActuatorSnr p₂ h₂) m₂ D := by
  rw [omaActuatorErr]

/-- Feasibility predicate for the OMA resource allocation problem:
positive integer blocklengths $1 \le m_1, m_2$ with $m_1 + m_2 \le M$, positive transmit
powers $p_1, p_2 > 0$, robot reliability $\varepsilon_1 \le \varepsilon_1^{\max}$, and total
energy budget $m_1 p_1 + m_2 p_2 \le E_{\mathrm{tot}}$. -/
def OmaFeasible (h₁ _h₂ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (p₁ p₂ : ℝ) : Prop :=
  1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ + m₂ ≤ M ∧ 0 < p₁ ∧ 0 < p₂ ∧
    omaRobotErr p₁ h₁ m₁ D ≤ ε₁Max ∧ (m₁ : ℝ) * p₁ + (m₂ : ℝ) * p₂ ≤ E_tot

/-- Defining equivalence for `OmaFeasible`. -/
theorem omaFeasible_def (h₁ h₂ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (p₁ p₂ : ℝ) :
    OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂ ↔
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ + m₂ ≤ M ∧ 0 < p₁ ∧ 0 < p₂ ∧
        omaRobotErr p₁ h₁ m₁ D ≤ ε₁Max ∧ (m₁ : ℝ) * p₁ + (m₂ : ℝ) * p₂ ≤ E_tot := by
  rw [OmaFeasible]

/-- Global optimality predicate for the OMA resource allocation problem:
`(m₁, m₂, p₁, p₂)` is feasible and minimizes `omaActuatorErr p₂ h₂ m₂ D` over all feasible
allocations. -/
def IsOmaOptimal (h₁ h₂ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (p₁ p₂ : ℝ) : Prop :=
  OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂ ∧
    ∀ m₁' m₂' p₁' p₂', OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁' m₂' p₁' p₂' →
      omaActuatorErr p₂ h₂ m₂ D ≤ omaActuatorErr p₂' h₂ m₂' D

/-- Defining equivalence for `IsOmaOptimal`. -/
theorem isOmaOptimal_def (h₁ h₂ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (p₁ p₂ : ℝ) :
    IsOmaOptimal h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂ ↔
      OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂ ∧
        ∀ m₁' m₂' p₁' p₂', OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁' m₂' p₁' p₂' →
          omaActuatorErr p₂ h₂ m₂ D ≤ omaActuatorErr p₂' h₂ m₂' D := by
  rw [IsOmaOptimal]

/-! ### Lemma 1: Tightness of Reliability and Energy Constraints at Optimum -/

/-- **Lemma 1, part 1 (`\label{lemma1}`, Appendix A)**: at any optimal solution of the OMA
problem with $h_1, h_2, D > 0$ and $\varepsilon_1^{\max} < 1$, the robot
decoding error constraint holds with equality:
$\varepsilon_1 = \varepsilon_1^{\max}$. -/
theorem oma_optimal_robotErr_eq {h₁ h₂ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hD : 0 < D) (hε₁Max : ε₁Max < 1)
    (hopt : IsOmaOptimal h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂) :
    omaRobotErr p₁ h₁ m₁ D = ε₁Max := by
  rw [isOmaOptimal_def, omaFeasible_def] at hopt
  obtain ⟨⟨hm₁, hm₂, hm_sum, hp₁, hp₂, herr₁, henergy⟩, hmin⟩ := hopt
  by_contra hne
  have hlt : fblErr (p₁ * h₁) m₁ D < ε₁Max := by
    rw [omaRobotErr_def, omaRobotSnr_def] at herr₁ hne
    exact lt_of_le_of_ne herr₁ hne
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨p₁', hp₁'_pos, hp₁'_le, hp₁'_eq⟩ :=
    exists_power_eq_fblErr_of_le hh₁ hm₁_pos hD hp₁ hε₁Max hlt.le
  have hp₁'_lt : p₁' < p₁ := by
    refine lt_of_le_of_ne hp₁'_le ?_
    intro heq
    rw [heq] at hp₁'_eq
    linarith
  set Δp : ℝ := p₁ - p₁'
  have hΔp : 0 < Δp := sub_pos.mpr hp₁'_lt
  set p₂' : ℝ := p₂ + ((m₁ : ℝ) / (m₂ : ℝ)) * Δp
  have hp₂_lt : p₂ < p₂' := by
    have hadd : 0 < ((m₁ : ℝ) / (m₂ : ℝ)) * Δp := mul_pos (div_pos hm₁_pos hm₂_pos) hΔp
    linarith
  have hp₂'_pos : 0 < p₂' := lt_trans hp₂ hp₂_lt
  have henergy' : (m₁ : ℝ) * p₁' + (m₂ : ℝ) * p₂' ≤ E_tot := by
    have hm₂_ne : (m₂ : ℝ) ≠ 0 := hm₂_pos.ne'
    have hbal : (m₁ : ℝ) * p₁' + (m₂ : ℝ) * p₂' = (m₁ : ℝ) * p₁ + (m₂ : ℝ) * p₂ := by
      dsimp [p₂', Δp]
      field_simp [hm₂_ne]
      ring
    linarith
  have hfeas' : OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁' p₂' := by
    rw [omaFeasible_def]
    refine ⟨hm₁, hm₂, hm_sum, hp₁'_pos, hp₂'_pos, ?_, henergy'⟩
    rw [omaRobotErr_def, omaRobotSnr_def, hp₁'_eq]
  have hle_err := hmin m₁ m₂ p₁' p₂' hfeas'
  have hlt_err : omaActuatorErr p₂' h₂ m₂ D < omaActuatorErr p₂ h₂ m₂ D := by
    rw [omaActuatorErr_def, omaActuatorErr_def, omaActuatorSnr_def, omaActuatorSnr_def]
    exact strictAntiOn_fblErr_snr hm₂_pos hD.le (mul_pos hp₂ hh₂) (mul_pos hp₂'_pos hh₂)
      (mul_lt_mul_of_pos_right hp₂_lt hh₂)
  linarith

/-- **Lemma 1, part 2 (`\label{lemma1}`, Appendix A)**: at any optimal solution of the OMA
problem with $h_2, D > 0$, the total energy constraint holds with equality: $m_1 p_1 + m_2 p_2 =
E_{\mathrm{tot}}$. -/
theorem oma_optimal_energy_eq {h₁ h₂ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ : ℝ}
    (hh₂ : 0 < h₂) (hD : 0 < D)
    (hopt : IsOmaOptimal h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂) :
    (m₁ : ℝ) * p₁ + (m₂ : ℝ) * p₂ = E_tot := by
  rw [isOmaOptimal_def, omaFeasible_def] at hopt
  obtain ⟨⟨hm₁, hm₂, hm_sum, hp₁, hp₂, herr₁, henergy⟩, hmin⟩ := hopt
  by_contra hne
  have hlt : (m₁ : ℝ) * p₁ + (m₂ : ℝ) * p₂ < E_tot := lt_of_le_of_ne henergy hne
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₂_ne : (m₂ : ℝ) ≠ 0 := hm₂_pos.ne'
  set δ : ℝ := (E_tot - ((m₁ : ℝ) * p₁ + (m₂ : ℝ) * p₂)) / (m₂ : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) hm₂_pos
  set p₂' : ℝ := p₂ + δ
  have hp₂_lt : p₂ < p₂' := by linarith
  have hp₂'_pos : 0 < p₂' := lt_trans hp₂ hp₂_lt
  have henergy' : (m₁ : ℝ) * p₁ + (m₂ : ℝ) * p₂' ≤ E_tot := by
    have heq : (m₁ : ℝ) * p₁ + (m₂ : ℝ) * p₂' = E_tot := by
      dsimp [p₂', δ]
      field_simp [hm₂_ne]
      ring
    linarith
  have hfeas' : OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂' := by
    rw [omaFeasible_def]
    exact ⟨hm₁, hm₂, hm_sum, hp₁, hp₂'_pos, herr₁, henergy'⟩
  have hle_err := hmin m₁ m₂ p₁ p₂' hfeas'
  have hlt_err : omaActuatorErr p₂' h₂ m₂ D < omaActuatorErr p₂ h₂ m₂ D := by
    rw [omaActuatorErr_def, omaActuatorErr_def, omaActuatorSnr_def, omaActuatorSnr_def]
    exact strictAntiOn_fblErr_snr hm₂_pos hD.le (mul_pos hp₂ hh₂) (mul_pos hp₂'_pos hh₂)
      (mul_lt_mul_of_pos_right hp₂_lt hh₂)
  linarith

/-! ### Blocklength Lower/Upper Bounds and Iterative Tightening -/

/-- Whenever $h, m, p > 0$ and `fblErr (p * h) m D < 1 / 2`, the blocklength energy cost
satisfies `energyCost h D m < m * p`. -/
theorem energyCost_lt_mul_of_fblErr_lt_half {h m D p : ℝ} (hh : 0 < h) (hm : 0 < m) (hp : 0 < p)
    (herr : fblErr (p * h) m D < 1 / 2) :
    energyCost h D m < m * p := by
  have hlog_lt : D / m < Real.logb 2 (1 + p * h) :=
    (fblErr_lt_half_iff hm (mul_pos hp hh)).mp herr
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1ph : 0 < 1 + p * h := by positivity
  have hmul_lt : Real.log 2 * (D / m) < Real.log (1 + p * h) := by
    rw [Real.logb, lt_div_iff₀ hlog2] at hlog_lt
    linarith
  have hexp_lt : (2 : ℝ) ^ (D / m) < 1 + p * h := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    calc Real.exp (Real.log 2 * (D / m))
        < Real.exp (Real.log (1 + p * h)) := Real.exp_lt_exp.mpr hmul_lt
      _ = 1 + p * h := Real.exp_log h1ph
  rw [energyCost_def]
  calc (m / h) * ((2 : ℝ) ^ (D / m) - 1)
      < (m / h) * (p * h) := mul_lt_mul_of_pos_left (by linarith) (div_pos hm hh)
    _ = m * p := by field_simp [hh.ne']

/-- Non-strict version: if $h, m, p > 0$ and `fblErr (p * h) m D ≤ 1 / 2`, then
`energyCost h D m ≤ m * p`. -/
theorem energyCost_le_mul_of_fblErr_le_half {h m D p : ℝ} (hh : 0 < h) (hm : 0 < m) (hp : 0 < p)
    (herr : fblErr (p * h) m D ≤ 1 / 2) :
    energyCost h D m ≤ m * p := by
  have hlog_le : D / m ≤ Real.logb 2 (1 + p * h) :=
    (fblErr_le_half_iff hm (mul_pos hp hh)).mp herr
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1ph : 0 < 1 + p * h := by positivity
  have hmul_le : Real.log 2 * (D / m) ≤ Real.log (1 + p * h) := by
    rw [Real.logb, le_div_iff₀ hlog2] at hlog_le
    linarith
  have hexp_le : (2 : ℝ) ^ (D / m) ≤ 1 + p * h := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    calc Real.exp (Real.log 2 * (D / m))
        ≤ Real.exp (Real.log (1 + p * h)) := Real.exp_le_exp.mpr hmul_le
      _ = 1 + p * h := Real.exp_log h1ph
  rw [energyCost_def]
  calc (m / h) * ((2 : ℝ) ^ (D / m) - 1)
      ≤ (m / h) * (p * h) := mul_le_mul_of_nonneg_left (by linarith) (div_pos hm hh).le
    _ = m * p := by field_simp [hh.ne']

/-- **Blocklength energy-cost bounds**: for any feasible
OMA allocation with $h_1, h_2 > 0$ and $\varepsilon_1^{\max} < 1/2$, we have
`energyCost h₁ D m₁ < m₁ * p₁` and `energyCost h₁ D m₁ < E_tot`; if additionally
`omaActuatorErr p₂ h₂ m₂ D < 1 / 2`, then `energyCost h₂ D m₂ < m₂ * p₂` and
`energyCost h₂ D m₂ < E_tot`. -/
theorem oma_blocklength_energyCost_lt {h₁ h₂ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hε₁Max : ε₁Max < 1 / 2)
    (hfeas : OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂) :
    energyCost h₁ D m₁ < (m₁ : ℝ) * p₁ ∧ energyCost h₁ D m₁ < E_tot ∧
      (omaActuatorErr p₂ h₂ m₂ D < 1 / 2 →
        energyCost h₂ D m₂ < (m₂ : ℝ) * p₂ ∧ energyCost h₂ D m₂ < E_tot) := by
  rw [omaFeasible_def] at hfeas
  obtain ⟨hm₁, hm₂, _, hp₁, hp₂, herr₁, henergy⟩ := hfeas
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have herr₁_half : fblErr (p₁ * h₁) m₁ D < 1 / 2 := by
    rw [omaRobotErr_def, omaRobotSnr_def] at herr₁
    exact lt_of_le_of_lt herr₁ hε₁Max
  have hc₁ : energyCost h₁ D m₁ < (m₁ : ℝ) * p₁ :=
    energyCost_lt_mul_of_fblErr_lt_half hh₁ hm₁_pos hp₁ herr₁_half
  have hc₁_tot : energyCost h₁ D m₁ < E_tot := by
    have hp₂m₂ : 0 < (m₂ : ℝ) * p₂ := mul_pos hm₂_pos hp₂
    linarith
  refine ⟨hc₁, hc₁_tot, fun herr₂ ↦ ?_⟩
  rw [omaActuatorErr_def, omaActuatorSnr_def] at herr₂
  have hc₂ : energyCost h₂ D m₂ < (m₂ : ℝ) * p₂ :=
    energyCost_lt_mul_of_fblErr_lt_half hh₂ hm₂_pos hp₂ herr₂
  have hc₂_tot : energyCost h₂ D m₂ < E_tot := by
    have hp₁m₁ : 0 < (m₁ : ℝ) * p₁ := mul_pos hm₁_pos hp₁
    linarith
  exact ⟨hc₂, hc₂_tot⟩

/-- Existence of a positive integer blocklength $m \ge 1$ satisfying `energyCost h D m < E`
whenever $h > 0$, $D > 0$, and $D \ln 2 / h < E$. -/
theorem exists_nat_energyCost_lt {h D E : ℝ} (hh : 0 < h) (hD : 0 < D)
    (hE : D * Real.log 2 / h < E) :
    ∃ m : ℕ, 1 ≤ m ∧ energyCost h D m < E := by
  set c : ℝ := D * Real.log 2 / h
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_pos : 0 < c := div_pos (mul_pos hD hlog2) hh
  have hEc_gt : 1 < E / c := (one_lt_div hc_pos).mpr hE
  have hlogEc : 0 < Real.log (E / c) := Real.log_pos hEc_gt
  obtain ⟨N, hN⟩ := exists_nat_gt (D * Real.log 2 / Real.log (E / c))
  refine ⟨max 1 N, le_max_left 1 N, ?_⟩
  have hm_ge1 : (1 : ℝ) ≤ (max 1 N : ℕ) := by exact_mod_cast le_max_left 1 N
  have hm_pos : (0 : ℝ) < (max 1 N : ℕ) := by linarith
  have hm_gt : D * Real.log 2 / Real.log (E / c) < (max 1 N : ℕ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_max_right 1 N)
  set t : ℝ := D * Real.log 2 / (max 1 N : ℕ)
  have ht_pos : 0 < t := div_pos (mul_pos hD hlog2) hm_pos
  have ht_lt : t < Real.log (E / c) := (div_lt_iff₀ hm_pos).mpr (by
    rw [div_lt_iff₀ hlogEc] at hm_gt
    linarith)
  have hexp_bound : Real.exp t - 1 ≤ t * Real.exp t := by
    have h1 : 1 - t ≤ Real.exp (-t) := by
      have := Real.add_one_le_exp (-t)
      linarith
    have h2 : Real.exp t * (1 - t) ≤ 1 := by
      calc Real.exp t * (1 - t)
          ≤ Real.exp t * Real.exp (-t) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have h2pow : (2 : ℝ) ^ (D / (max 1 N : ℕ)) = Real.exp t := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    congr 1
    dsimp [t]
    ring
  rw [energyCost_def, h2pow]
  calc ((max 1 N : ℕ) / h) * (Real.exp t - 1)
      ≤ ((max 1 N : ℕ) / h) * (t * Real.exp t) :=
        mul_le_mul_of_nonneg_left hexp_bound (div_pos hm_pos hh).le
    _ = c * Real.exp t := by
        dsimp [c, t]
        field_simp [hh.ne', hm_pos.ne']
    _ < c * (E / c) := mul_lt_mul_of_pos_left (by
        calc Real.exp t < Real.exp (Real.log (E / c)) := Real.exp_lt_exp.mpr ht_lt
          _ = E / c := Real.exp_log (lt_trans zero_lt_one hEc_gt)) hc_pos
    _ = E := mul_div_cancel₀ E hc_pos.ne'

/-- If `energyCost h D x < E` holds for some positive real $x > 0$, then there exists an
integer $m \ge 1$ satisfying `energyCost h D m < E`. -/
theorem exists_nat_energyCost_lt_of_lt {h D E x : ℝ} (hh : 0 < h) (hD : 0 < D) (hx : 0 < x)
    (hlt : energyCost h D x < E) :
    ∃ m : ℕ, 1 ≤ m ∧ energyCost h D m < E := by
  refine ⟨max 1 (Nat.ceil x), le_max_left 1 _, ?_⟩
  have hx_le : x ≤ (max 1 (Nat.ceil x) : ℕ) :=
    le_trans (Nat.le_ceil x) (by exact_mod_cast le_max_right 1 (Nat.ceil x))
  have hle := (strictAntiOn_energyCost hh hD).antitoneOn hx (lt_of_lt_of_le hx hx_le) hx_le
  exact lt_of_le_of_lt hle hlt

/-- Least positive integer $m \ge 1$ satisfying `energyCost h D m < E`, or `0` if no such
integer exists. -/
def leastEnergyBlocklength (h D E : ℝ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ energyCost h D m < E}

/-- Defining formula for `leastEnergyBlocklength`. -/
theorem leastEnergyBlocklength_def (h D E : ℝ) :
    leastEnergyBlocklength h D E = sInf {m : ℕ | 1 ≤ m ∧ energyCost h D m < E} := by
  rw [leastEnergyBlocklength]

/-- Specification of `leastEnergyBlocklength`: when at least one integer $m \ge 1$ satisfies
`energyCost h D m < E`, `leastEnergyBlocklength h D E` is the minimum such integer. -/
theorem leastEnergyBlocklength_spec {h D E : ℝ}
    (h_ex : ∃ m : ℕ, 1 ≤ m ∧ energyCost h D m < E) :
    1 ≤ leastEnergyBlocklength h D E ∧
      energyCost h D (leastEnergyBlocklength h D E) < E ∧
      ∀ m : ℕ, 1 ≤ m → energyCost h D m < E → leastEnergyBlocklength h D E ≤ m := by
  rw [leastEnergyBlocklength_def]
  have hne : ({m : ℕ | 1 ≤ m ∧ energyCost h D m < E}).Nonempty := h_ex
  obtain ⟨h1, h2⟩ := Nat.sInf_mem hne
  exact ⟨h1, h2, fun m hm1 hm2 ↦ Nat.sInf_le ⟨hm1, hm2⟩⟩

/-- Minimality bound: if $1 \le m$ and `energyCost h D m < E`, then
`leastEnergyBlocklength h D E ≤ m`. -/
theorem leastEnergyBlocklength_le_of_lt {h D E : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hlt : energyCost h D m < E) :
    leastEnergyBlocklength h D E ≤ m :=
  (leastEnergyBlocklength_spec ⟨m, hm, hlt⟩).2.2 m hm hlt

/-- Antitonicity of `leastEnergyBlocklength` in the energy budget $E$: a smaller energy budget
yields a larger minimum blocklength. -/
theorem leastEnergyBlocklength_anti {h D E₁ E₂ : ℝ} (hle : E₁ ≤ E₂)
    (h_ex : ∃ m : ℕ, 1 ≤ m ∧ energyCost h D m < E₁) :
    leastEnergyBlocklength h D E₂ ≤ leastEnergyBlocklength h D E₁ := by
  obtain ⟨h1, h2, _⟩ := leastEnergyBlocklength_spec h_ex
  exact leastEnergyBlocklength_le_of_lt h1 (lt_of_lt_of_le h2 hle)

/-- Initial blocklength lower bound $m^{\mathrm{lb}(0)}$, defined as the
least integer $m \ge 1$ with `energyCost h D m < E_tot`. -/
def omaInitialLowerBound (h D E_tot : ℝ) : ℕ :=
  leastEnergyBlocklength h D E_tot

/-- Defining formula for `omaInitialLowerBound`. -/
theorem omaInitialLowerBound_def (h D E_tot : ℝ) :
    omaInitialLowerBound h D E_tot = leastEnergyBlocklength h D E_tot := by
  rw [omaInitialLowerBound]

/-- Iterative blocklength lower-bound sequence $m_1^{\mathrm{lb}(n)}$ for the robot. -/
def m1LbSeq (h₁ h₂ D E_tot : ℝ) (M : ℕ) : ℕ → ℕ
  | 0 => omaInitialLowerBound h₁ D E_tot
  | n + 1 =>
      leastEnergyBlocklength h₁ D
        (E_tot - energyCost h₂ D ((M - m1LbSeq h₁ h₂ D E_tot M n : ℕ) : ℝ))

/-- Zero-step equation for `m1LbSeq`. -/
theorem m1LbSeq_zero (h₁ h₂ D E_tot : ℝ) (M : ℕ) :
    m1LbSeq h₁ h₂ D E_tot M 0 = omaInitialLowerBound h₁ D E_tot := by
  rw [m1LbSeq]

/-- Recursive step equation for `m1LbSeq`. -/
theorem m1LbSeq_succ (h₁ h₂ D E_tot : ℝ) (M n : ℕ) :
    m1LbSeq h₁ h₂ D E_tot M (n + 1) =
      leastEnergyBlocklength h₁ D
        (E_tot - energyCost h₂ D ((M - m1LbSeq h₁ h₂ D E_tot M n : ℕ) : ℝ)) := by
  rw [m1LbSeq]

/-- Symmetrical iterative blocklength lower-bound sequence $m_2^{\mathrm{lb}(n)}$ for the
actuator. -/
def m2LbSeq (h₁ h₂ D E_tot : ℝ) (M : ℕ) : ℕ → ℕ
  | 0 => omaInitialLowerBound h₂ D E_tot
  | n + 1 =>
      leastEnergyBlocklength h₂ D
        (E_tot - energyCost h₁ D ((M - m2LbSeq h₁ h₂ D E_tot M n : ℕ) : ℝ))

/-- Zero-step equation for `m2LbSeq`. -/
theorem m2LbSeq_zero (h₁ h₂ D E_tot : ℝ) (M : ℕ) :
    m2LbSeq h₁ h₂ D E_tot M 0 = omaInitialLowerBound h₂ D E_tot := by
  rw [m2LbSeq]

/-- Recursive step equation for `m2LbSeq`. -/
theorem m2LbSeq_succ (h₁ h₂ D E_tot : ℝ) (M n : ℕ) :
    m2LbSeq h₁ h₂ D E_tot M (n + 1) =
      leastEnergyBlocklength h₂ D
        (E_tot - energyCost h₁ D ((M - m2LbSeq h₁ h₂ D E_tot M n : ℕ) : ℝ)) := by
  rw [m2LbSeq]

/-- Symmetry identity relating `m2LbSeq` to `m1LbSeq` with swapped channel gains $(h_2, h_1)$. -/
theorem m2LbSeq_eq_m1LbSeq_swap (h₁ h₂ D E_tot : ℝ) (M n : ℕ) :
    m2LbSeq h₁ h₂ D E_tot M n = m1LbSeq h₂ h₁ D E_tot M n := by
  induction n with
  | zero => rw [m2LbSeq_zero, m1LbSeq_zero]
  | succ n ih => rw [m2LbSeq_succ, m1LbSeq_succ, ih]

/-- Soundness of `m1LbSeq`: at every iteration $n$, $m_1^{\mathrm{lb}(n)} \le m_1$ for every
feasible allocation with $\varepsilon_1^{\max} < 1/2$ and $\varepsilon_2 < 1/2$. -/
theorem m1LbSeq_le_of_feasible {h₁ h₂ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hD : 0 < D) (hε₁Max : ε₁Max < 1 / 2)
    (hfeas : OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂)
    (herr₂ : omaActuatorErr p₂ h₂ m₂ D < 1 / 2) (n : ℕ) :
    m1LbSeq h₁ h₂ D E_tot M n ≤ m₁ := by
  obtain ⟨hc₁, hc₁_tot, h2⟩ := oma_blocklength_energyCost_lt hh₁ hh₂ hε₁Max hfeas
  obtain ⟨hc₂, _⟩ := h2 herr₂
  rw [omaFeasible_def] at hfeas
  obtain ⟨hm₁, hm₂, hm_sum, _, _, _, henergy⟩ := hfeas
  induction n with
  | zero =>
    rw [m1LbSeq_zero, omaInitialLowerBound_def]
    exact leastEnergyBlocklength_le_of_lt hm₁ hc₁_tot
  | succ n ih =>
    rw [m1LbSeq_succ]
    have hm₂_le : m₂ ≤ M - m1LbSeq h₁ h₂ D E_tot M n := by omega
    have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast_le : (m₂ : ℝ) ≤ ((M - m1LbSeq h₁ h₂ D E_tot M n : ℕ) : ℝ) :=
      Nat.cast_le.mpr hm₂_le
    have hcost₂_le :
        energyCost h₂ D ((M - m1LbSeq h₁ h₂ D E_tot M n : ℕ) : ℝ) ≤ energyCost h₂ D m₂ :=
      (strictAntiOn_energyCost hh₂ hD).antitoneOn hm₂_pos
        (lt_of_lt_of_le hm₂_pos hcast_le) hcast_le
    exact leastEnergyBlocklength_le_of_lt hm₁ (by linarith)

/-- Symmetrical feasibility helper swapping robot and actuator when $\varepsilon_2 < 1/2$. -/
private theorem omaFeasible_swap_of_lt_half {h₁ h₂ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ : ℝ}
    (hfeas : OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂)
    (herr₂ : omaActuatorErr p₂ h₂ m₂ D < 1 / 2) :
    OmaFeasible h₂ h₁ D E_tot (omaActuatorErr p₂ h₂ m₂ D) M m₂ m₁ p₂ p₁ ∧
      omaActuatorErr p₂ h₂ m₂ D < 1 / 2 ∧
      (ε₁Max < 1 / 2 → omaActuatorErr p₁ h₁ m₁ D < 1 / 2) := by
  rw [omaFeasible_def] at hfeas
  obtain ⟨hm₁, hm₂, hm_sum, hp₁, hp₂, herr₁, henergy⟩ := hfeas
  refine ⟨?_, herr₂, fun hε ↦ ?_⟩
  · rw [omaFeasible_def]
    refine ⟨hm₂, hm₁, by omega, hp₂, hp₁, ?_, by linarith⟩
    rw [omaRobotErr_def, omaRobotSnr_def, ← omaActuatorSnr_def, ← omaActuatorErr_def]
  · rw [omaActuatorErr_def, omaActuatorSnr_def, ← omaRobotSnr_def, ← omaRobotErr_def]
    exact lt_of_le_of_lt herr₁ hε

/-- Soundness of `m2LbSeq`: at every iteration $n$, $m_2^{\mathrm{lb}(n)} \le m_2$ for every
feasible allocation with $\varepsilon_1^{\max} < 1/2$ and $\varepsilon_2 < 1/2$. -/
theorem m2LbSeq_le_of_feasible {h₁ h₂ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hD : 0 < D) (hε₁Max : ε₁Max < 1 / 2)
    (hfeas : OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂)
    (herr₂ : omaActuatorErr p₂ h₂ m₂ D < 1 / 2) (n : ℕ) :
    m2LbSeq h₁ h₂ D E_tot M n ≤ m₂ := by
  obtain ⟨hf_swap, hε_swap, h2_swap⟩ := omaFeasible_swap_of_lt_half hfeas herr₂
  rw [m2LbSeq_eq_m1LbSeq_swap]
  exact m1LbSeq_le_of_feasible hh₂ hh₁ hD hε_swap hf_swap (h2_swap hε₁Max) n

/-- Monotonicity of `m1LbSeq` when at least one feasible allocation with
$\varepsilon_1^{\max}, \varepsilon_2 < 1/2$ exists. -/
theorem monotone_m1LbSeq {h₁ h₂ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hD : 0 < D) (hε₁Max : ε₁Max < 1 / 2)
    (hfeas : OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂)
    (herr₂ : omaActuatorErr p₂ h₂ m₂ D < 1 / 2) :
    Monotone (m1LbSeq h₁ h₂ D E_tot M) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  obtain ⟨hc₁, _, h2⟩ := oma_blocklength_energyCost_lt hh₁ hh₂ hε₁Max hfeas
  obtain ⟨hc₂, _⟩ := h2 herr₂
  have hfeas' := hfeas
  rw [omaFeasible_def] at hfeas'
  obtain ⟨hm₁, hm₂, hm_sum, _, _, _, henergy⟩ := hfeas'
  have hbound : ∀ k, m1LbSeq h₁ h₂ D E_tot M k ≤ m₁ :=
    m1LbSeq_le_of_feasible hh₁ hh₂ hD hε₁Max hfeas herr₂
  have hrem_pos : ∀ k, (0 : ℝ) < ((M - m1LbSeq h₁ h₂ D E_tot M k : ℕ) : ℝ) :=
    fun k ↦ Nat.cast_pos.mpr (by have := hbound k; omega)
  have hex_succ : ∀ k, ∃ m : ℕ, 1 ≤ m ∧
      energyCost h₁ D m < E_tot - energyCost h₂ D ((M - m1LbSeq h₁ h₂ D E_tot M k : ℕ) : ℝ) := by
    intro k
    have hk := hbound k
    have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcost₂_le := (strictAntiOn_energyCost hh₂ hD).antitoneOn hm₂_pos (hrem_pos k)
      (Nat.cast_le.mpr (by omega : m₂ ≤ M - m1LbSeq h₁ h₂ D E_tot M k))
    exact ⟨m₁, hm₁, by linarith⟩
  induction n with
  | zero =>
    rw [m1LbSeq_zero, omaInitialLowerBound_def, m1LbSeq_succ]
    have hpos_cost := energyCost_pos hh₂ hD (hrem_pos 0)
    exact leastEnergyBlocklength_anti (by linarith) (hex_succ 0)
  | succ n ih =>
    rw [m1LbSeq_succ, m1LbSeq_succ]
    have hn1 := hbound (n + 1)
    have hcost_ge := (strictAntiOn_energyCost hh₂ hD).antitoneOn (hrem_pos (n + 1)) (hrem_pos n)
      (Nat.cast_le.mpr (by omega))
    exact leastEnergyBlocklength_anti (by linarith) (hex_succ (n + 1))

/-- Monotonicity of `m2LbSeq` when at least one feasible allocation with
$\varepsilon_1^{\max}, \varepsilon_2 < 1/2$ exists. -/
theorem monotone_m2LbSeq {h₁ h₂ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hD : 0 < D) (hε₁Max : ε₁Max < 1 / 2)
    (hfeas : OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂)
    (herr₂ : omaActuatorErr p₂ h₂ m₂ D < 1 / 2) :
    Monotone (m2LbSeq h₁ h₂ D E_tot M) := by
  obtain ⟨hf_swap, hε_swap, h2_swap⟩ := omaFeasible_swap_of_lt_half hfeas herr₂
  have hmono := monotone_m1LbSeq hh₂ hh₁ hD hε_swap hf_swap (h2_swap hε₁Max)
  exact fun a b hab ↦ by simpa [m2LbSeq_eq_m1LbSeq_swap] using hmono hab

/-- Finite-step stabilization of `m1LbSeq` within at most
$(M - m_2^{\mathrm{lb}(0)}) - m_1^{\mathrm{lb}(0)}$ steps. -/
theorem exists_eq_succ_m1LbSeq {h₁ h₂ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hD : 0 < D) (hε₁Max : ε₁Max < 1 / 2)
    (hfeas : OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂)
    (herr₂ : omaActuatorErr p₂ h₂ m₂ D < 1 / 2) :
    ∃ n ≤ (M - omaInitialLowerBound h₂ D E_tot) - omaInitialLowerBound h₁ D E_tot,
      m1LbSeq h₁ h₂ D E_tot M n = m1LbSeq h₁ h₂ D E_tot M (n + 1) := by
  have hmono := monotone_m1LbSeq hh₁ hh₂ hD hε₁Max hfeas herr₂
  have hb₁ := m1LbSeq_le_of_feasible hh₁ hh₂ hD hε₁Max hfeas herr₂
  have hb₂0 := m2LbSeq_le_of_feasible hh₁ hh₂ hD hε₁Max hfeas herr₂ 0
  rw [m2LbSeq_zero] at hb₂0
  have hfeas' := hfeas
  rw [omaFeasible_def] at hfeas'
  obtain ⟨_, _, hm_sum, _, _, _, _⟩ := hfeas'
  have hbdd : ∀ n, m1LbSeq h₁ h₂ D E_tot M n ≤ M - omaInitialLowerBound h₂ D E_tot :=
    fun n ↦ by have := hb₁ n; omega
  simpa [m1LbSeq_zero] using exists_eq_succ_of_monotone_le hmono hbdd

/-- Finite-step stabilization of `m2LbSeq` within at most
$(M - m_1^{\mathrm{lb}(0)}) - m_2^{\mathrm{lb}(0)}$ steps. -/
theorem exists_eq_succ_m2LbSeq {h₁ h₂ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hD : 0 < D) (hε₁Max : ε₁Max < 1 / 2)
    (hfeas : OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂)
    (herr₂ : omaActuatorErr p₂ h₂ m₂ D < 1 / 2) :
    ∃ n ≤ (M - omaInitialLowerBound h₁ D E_tot) - omaInitialLowerBound h₂ D E_tot,
      m2LbSeq h₁ h₂ D E_tot M n = m2LbSeq h₁ h₂ D E_tot M (n + 1) := by
  obtain ⟨hf_swap, hε_swap, h2_swap⟩ := omaFeasible_swap_of_lt_half hfeas herr₂
  obtain ⟨n, hn, heq⟩ := exists_eq_succ_m1LbSeq hh₂ hh₁ hD hε_swap hf_swap (h2_swap hε₁Max)
  exact ⟨n, hn, by simpa [m2LbSeq_eq_m1LbSeq_swap] using heq⟩

/-- Converged lower bound $m_1^{\mathrm{lb}}$ on the robot blocklength. -/
def m1Lb (h₁ h₂ D E_tot : ℝ) (M : ℕ) : ℕ :=
  m1LbSeq h₁ h₂ D E_tot M M

/-- Defining formula for `m1Lb`. -/
theorem m1Lb_def (h₁ h₂ D E_tot : ℝ) (M : ℕ) :
    m1Lb h₁ h₂ D E_tot M = m1LbSeq h₁ h₂ D E_tot M M := by
  rw [m1Lb]

/-- Converged lower bound $m_2^{\mathrm{lb}}$ on the actuator blocklength. -/
def m2Lb (h₁ h₂ D E_tot : ℝ) (M : ℕ) : ℕ :=
  m2LbSeq h₁ h₂ D E_tot M M

/-- Defining formula for `m2Lb`. -/
theorem m2Lb_def (h₁ h₂ D E_tot : ℝ) (M : ℕ) :
    m2Lb h₁ h₂ D E_tot M = m2LbSeq h₁ h₂ D E_tot M M := by
  rw [m2Lb]

/-- Any feasible allocation with $\varepsilon_1^{\max}, \varepsilon_2 < 1/2$ satisfies
$m_1^{\mathrm{lb}} \le m_1 \le M - m_2^{\mathrm{lb}}$. -/
theorem m1Lb_le_and_le_sub_m2Lb {h₁ h₂ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hD : 0 < D) (hε₁Max : ε₁Max < 1 / 2)
    (hfeas : OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂)
    (herr₂ : omaActuatorErr p₂ h₂ m₂ D < 1 / 2) :
    m1Lb h₁ h₂ D E_tot M ≤ m₁ ∧ m₁ ≤ M - m2Lb h₁ h₂ D E_tot M := by
  have hb₁ := m1LbSeq_le_of_feasible hh₁ hh₂ hD hε₁Max hfeas herr₂ M
  have hb₂ := m2LbSeq_le_of_feasible hh₁ hh₂ hD hε₁Max hfeas herr₂ M
  rw [omaFeasible_def] at hfeas
  obtain ⟨_, _, hm_sum, _, _, _, _⟩ := hfeas
  rw [m1Lb_def, m2Lb_def]
  omega

/-- Lower bound $m_2^{\mathrm{lb}}(m_1)$ on the actuator blocklength for a given robot
blocklength $m_1$ and power $p_1$, defined as the least integer
$m_2 \ge 1$ satisfying `energyCost h₂ D m₂ ≤ E_tot - m₁ * p₁` (or `0` if none exists). -/
def omaSecondLowerBound (h₂ D E_tot : ℝ) (m₁ : ℕ) (p₁ : ℝ) : ℕ :=
  sInf {m₂ : ℕ | 1 ≤ m₂ ∧ energyCost h₂ D m₂ ≤ E_tot - (m₁ : ℝ) * p₁}

/-- Defining formula for `omaSecondLowerBound`. -/
theorem omaSecondLowerBound_def (h₂ D E_tot : ℝ) (m₁ : ℕ) (p₁ : ℝ) :
    omaSecondLowerBound h₂ D E_tot m₁ p₁ =
      sInf {m₂ : ℕ | 1 ≤ m₂ ∧ energyCost h₂ D m₂ ≤ E_tot - (m₁ : ℝ) * p₁} := by
  rw [omaSecondLowerBound]

/-- Soundness of `omaSecondLowerBound`: for any feasible allocation with $h_2 > 0$ and
`omaActuatorErr p₂ h₂ m₂ D ≤ 1 / 2`, we have $m_2^{\mathrm{lb}}(m_1) \le m_2 \le M - m_1$. -/
theorem omaSecondLowerBound_le {h₁ h₂ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ : ℝ}
    (hh₂ : 0 < h₂)
    (hfeas : OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂)
    (herr₂ : omaActuatorErr p₂ h₂ m₂ D ≤ 1 / 2) :
    omaSecondLowerBound h₂ D E_tot m₁ p₁ ≤ m₂ ∧ m₂ ≤ M - m₁ := by
  rw [omaFeasible_def] at hfeas
  obtain ⟨_, hm₂, hm_sum, _, hp₂, _, henergy⟩ := hfeas
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [omaActuatorErr_def, omaActuatorSnr_def] at herr₂
  have hcost₂ : energyCost h₂ D m₂ ≤ (m₂ : ℝ) * p₂ :=
    energyCost_le_mul_of_fblErr_le_half hh₂ hm₂_pos hp₂ herr₂
  refine ⟨?_, by omega⟩
  rw [omaSecondLowerBound_def]
  exact Nat.sInf_le ⟨hm₂, by linarith⟩

/-- Reduced candidate predicate corresponding to the search space of Algorithm 1: $m_1 \in
[m_1^{\mathrm{lb}}, M - m_2^{\mathrm{lb}}]$, $p_1 > 0$ solves
$\varepsilon_1(p_1) = \varepsilon_1^{\max}$ with $m_1 p_1 < E_{\mathrm{tot}}$,
$m_2 \in [m_2^{\mathrm{lb}}(m_1), M - m_1]$, and $p_2 = (E_{\mathrm{tot}} - m_1 p_1) / m_2$. -/
def OmaAlg1Candidate (h₁ h₂ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (p₁ p₂ : ℝ) : Prop :=
  1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m1Lb h₁ h₂ D E_tot M ≤ m₁ ∧ m₁ ≤ M - m2Lb h₁ h₂ D E_tot M ∧
    0 < p₁ ∧ omaRobotErr p₁ h₁ m₁ D = ε₁Max ∧ (m₁ : ℝ) * p₁ < E_tot ∧
    omaSecondLowerBound h₂ D E_tot m₁ p₁ ≤ m₂ ∧ m₂ ≤ M - m₁ ∧
    p₂ = (E_tot - (m₁ : ℝ) * p₁) / (m₂ : ℝ)

/-- Defining equivalence for `OmaAlg1Candidate`. -/
theorem omaAlg1Candidate_def (h₁ h₂ D E_tot ε₁Max : ℝ) (M m₁ m₂ : ℕ) (p₁ p₂ : ℝ) :
    OmaAlg1Candidate h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂ ↔
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m1Lb h₁ h₂ D E_tot M ≤ m₁ ∧ m₁ ≤ M - m2Lb h₁ h₂ D E_tot M ∧
        0 < p₁ ∧ omaRobotErr p₁ h₁ m₁ D = ε₁Max ∧ (m₁ : ℝ) * p₁ < E_tot ∧
        omaSecondLowerBound h₂ D E_tot m₁ p₁ ≤ m₂ ∧ m₂ ≤ M - m₁ ∧
        p₂ = (E_tot - (m₁ : ℝ) * p₁) / (m₂ : ℝ) := by
  rw [OmaAlg1Candidate]

/-- Every Algorithm 1 candidate is feasible for Problem. -/
theorem omaAlg1Candidate_feasible {h₁ h₂ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ : ℝ}
    (hcand : OmaAlg1Candidate h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂) :
    OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂ := by
  rw [omaAlg1Candidate_def] at hcand
  obtain ⟨hm₁, hm₂, _, _, hp₁, herr₁, hp₁_lt, _, hm₂_ub, hp₂_eq⟩ := hcand
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₂_ne : (m₂ : ℝ) ≠ 0 := hm₂_pos.ne'
  have hp₂_pos : 0 < p₂ := by
    rw [hp₂_eq]
    exact div_pos (sub_pos.mpr hp₁_lt) hm₂_pos
  have henergy : (m₁ : ℝ) * p₁ + (m₂ : ℝ) * p₂ ≤ E_tot := by
    have heq : (m₁ : ℝ) * p₁ + (m₂ : ℝ) * p₂ = E_tot := by
      rw [hp₂_eq]
      field_simp [hm₂_ne]
      ring
    linarith
  rw [omaFeasible_def]
  exact ⟨hm₁, hm₂, by omega, hp₁, hp₂_pos, herr₁.le, henergy⟩

/-- **Exact reduction of Algorithm 1**: assuming $h_1, h_2, D > 0$ and
$0 < \varepsilon_1^{\max} < 1/2$, any Algorithm 1 candidate `(m₁, m₂, p₁, p₂)` that minimizes
`omaActuatorErr` over all `OmaAlg1Candidate` tuples is globally optimal among all feasible
allocations achieving $\varepsilon_2 < 1/2$ (and conversely, any global optimum with
$\varepsilon_2 < 1/2$ is an `OmaAlg1Candidate` minimizing `omaActuatorErr`). -/
theorem oma_alg1_exact_reduction {h₁ h₂ D E_tot ε₁Max : ℝ} {M m₁ m₂ : ℕ} {p₁ p₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hD : 0 < D) (hε₁Max : ε₁Max < 1 / 2)
    (hcand : OmaAlg1Candidate h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂)
    (hmin : ∀ m₁' m₂' p₁' p₂', OmaAlg1Candidate h₁ h₂ D E_tot ε₁Max M m₁' m₂' p₁' p₂' →
      omaActuatorErr p₂ h₂ m₂ D ≤ omaActuatorErr p₂' h₂ m₂' D) :
    OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁ m₂ p₁ p₂ ∧
      ∀ m₁' m₂' p₁' p₂', OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁' m₂' p₁' p₂' →
        omaActuatorErr p₂' h₂ m₂' D < 1 / 2 →
        omaActuatorErr p₂ h₂ m₂ D ≤ omaActuatorErr p₂' h₂ m₂' D := by
  refine ⟨omaAlg1Candidate_feasible hcand, fun m₁' m₂' p₁' p₂' hfeas' herr₂' ↦ ?_⟩
  obtain ⟨hm₁'_lb, hm₁'_ub⟩ := m1Lb_le_and_le_sub_m2Lb hh₁ hh₂ hD hε₁Max hfeas' herr₂'
  have hfeas'_copy := hfeas'
  rw [omaFeasible_def] at hfeas'_copy
  obtain ⟨hm₁', hm₂', hm_sum', hp₁', hp₂', herr₁', henergy'⟩ := hfeas'_copy
  have hm₁'_pos : (0 : ℝ) < (m₁' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₂'_pos : (0 : ℝ) < (m₂' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₂'_ne : (m₂' : ℝ) ≠ 0 := hm₂'_pos.ne'
  have hε₁_lt1 : ε₁Max < 1 := by linarith
  rw [omaRobotErr_def, omaRobotSnr_def] at herr₁'
  obtain ⟨p₁Star, hp₁Star_pos, hp₁Star_le, hp₁Star_eq⟩ :=
    exists_power_eq_fblErr_of_le hh₁ hm₁'_pos hD hp₁' hε₁_lt1 herr₁'
  set p₂Star : ℝ := (E_tot - (m₁' : ℝ) * p₁Star) / (m₂' : ℝ)
  have hp₁Star_energy : (m₁' : ℝ) * p₁Star < E_tot := by
    have hm₁p₁_le : (m₁' : ℝ) * p₁Star ≤ (m₁' : ℝ) * p₁' :=
      mul_le_mul_of_nonneg_left hp₁Star_le hm₁'_pos.le
    have hm₂p₂_pos : 0 < (m₂' : ℝ) * p₂' := mul_pos hm₂'_pos hp₂'
    linarith
  have hp₂Star_ge : p₂' ≤ p₂Star := by
    have hm₁p₁_le : (m₁' : ℝ) * p₁Star ≤ (m₁' : ℝ) * p₁' :=
      mul_le_mul_of_nonneg_left hp₁Star_le hm₁'_pos.le
    dsimp [p₂Star]
    rw [le_div_iff₀ hm₂'_pos]
    linarith
  have hfeasStar : OmaFeasible h₁ h₂ D E_tot ε₁Max M m₁' m₂' p₁Star p₂Star := by
    rw [omaFeasible_def]
    refine ⟨hm₁', hm₂', hm_sum', hp₁Star_pos, lt_of_lt_of_le hp₂' hp₂Star_ge, ?_, ?_⟩
    · rw [omaRobotErr_def, omaRobotSnr_def, hp₁Star_eq]
    · have heq : (m₁' : ℝ) * p₁Star + (m₂' : ℝ) * p₂Star = E_tot := by
        dsimp [p₂Star]
        field_simp [hm₂'_ne]
        ring
      linarith
  have herr₂Star_le : omaActuatorErr p₂Star h₂ m₂' D ≤ omaActuatorErr p₂' h₂ m₂' D := by
    rw [omaActuatorErr_def, omaActuatorErr_def, omaActuatorSnr_def, omaActuatorSnr_def]
    exact (strictAntiOn_fblErr_snr hm₂'_pos hD.le).antitoneOn
      (mul_pos hp₂' hh₂) (mul_pos (lt_of_lt_of_le hp₂' hp₂Star_ge) hh₂)
      (mul_le_mul_of_nonneg_right hp₂Star_ge hh₂.le)
  obtain ⟨hm₂'_lb, hm₂'_ub⟩ :=
    omaSecondLowerBound_le hh₂ hfeasStar (le_trans herr₂Star_le herr₂'.le)
  have hcandStar : OmaAlg1Candidate h₁ h₂ D E_tot ε₁Max M m₁' m₂' p₁Star p₂Star := by
    rw [omaAlg1Candidate_def]
    refine ⟨hm₁', hm₂', hm₁'_lb, hm₁'_ub, hp₁Star_pos, ?_, hp₁Star_energy, hm₂'_lb, hm₂'_ub, rfl⟩
    rw [omaRobotErr_def, omaRobotSnr_def, hp₁Star_eq]
  exact le_trans (hmin m₁' m₂' p₁Star p₂Star hcandStar) herr₂Star_le

/-! ### High-SNR Special Case and Theorem 1 -/

/-- Relaxed high-SNR actuator objective $\tilde g(m_2) = \sqrt{m_2}(\log_2(1 + E_2 h_2 / m_2) -
D / m_2)$. -/
def omaHighSnrObj (E₂ h₂ D m₂ : ℝ) : ℝ :=
  Real.sqrt m₂ * (Real.logb 2 (1 + E₂ * h₂ / m₂) - D / m₂)

/-- Defining formula for `omaHighSnrObj`. -/
theorem omaHighSnrObj_def (E₂ h₂ D m₂ : ℝ) :
    omaHighSnrObj E₂ h₂ D m₂ = Real.sqrt m₂ * (Real.logb 2 (1 + E₂ * h₂ / m₂) - D / m₂) := by
  rw [omaHighSnrObj]

/-- Connection between `omaHighSnrObj` and `highSnrArg`:
$\ln 2 \cdot \tilde g(m_2) = \tilde f((E_2 / m_2) h_2, m_2, D)$. -/
theorem mul_log_two_omaHighSnrObj (E₂ h₂ D m₂ : ℝ) :
    Real.log 2 * omaHighSnrObj E₂ h₂ D m₂ = highSnrArg ((E₂ / m₂) * h₂) m₂ D := by
  rw [omaHighSnrObj_def, highSnrArg_eq_logb]
  have heq : 1 + E₂ * h₂ / m₂ = 1 + (E₂ / m₂) * h₂ := by ring
  rw [heq]
  ring

/-- First derivative $\tilde g'(m_2)$ of `omaHighSnrObj E₂ h₂ D` at $m_2 > 0$ (Appendix B). -/
theorem hasDerivAt_omaHighSnrObj {E₂ h₂ : ℝ} (D : ℝ) {m₂ : ℝ} (hE₂ : 0 < E₂) (hh₂ : 0 < h₂)
    (hm₂ : 0 < m₂) :
    HasDerivAt (omaHighSnrObj E₂ h₂ D)
      ((1 / (2 * Real.log 2)) * (1 / Real.sqrt m₂) * Real.log (1 + E₂ * h₂ / m₂) -
        (1 / Real.log 2) * (1 / Real.sqrt m₂) * (E₂ * h₂ / (m₂ + E₂ * h₂)) +
        (D / 2) / (m₂ * Real.sqrt m₂)) m₂ := by
  set c : ℝ := E₂ * h₂
  have hc : 0 < c := mul_pos hE₂ hh₂
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hsm : Real.sqrt m₂ ≠ 0 := (Real.sqrt_pos.mpr hm₂).ne'
  have hmc : m₂ + c ≠ 0 := by linarith
  have h1cm : 0 < 1 + c / m₂ := by positivity
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt m₂)) m₂ := by
    simpa [one_div] using Real.hasDerivAt_sqrt hm₂.ne'
  have hdiv_c : HasDerivAt (fun x : ℝ ↦ 1 + c / x) (-c / m₂ ^ 2) m₂ := by
    simpa using (hasDerivAt_const m₂ (1 : ℝ)).fun_add
      ((hasDerivAt_const m₂ c).fun_div (hasDerivAt_id' m₂) hm₂.ne')
  have hlog := hdiv_c.log h1cm.ne'
  have hdiv_D : HasDerivAt (fun x : ℝ ↦ D / x) (-D / m₂ ^ 2) m₂ := by
    simpa using (hasDerivAt_const m₂ D).fun_div (hasDerivAt_id' m₂) hm₂.ne'
  have hprod := hsqrt.fun_mul ((hlog.div_const (Real.log 2)).fun_sub hdiv_D)
  have heq_fn : (fun x : ℝ ↦ Real.sqrt x * (Real.log (1 + c / x) / Real.log 2 - D / x)) =
      omaHighSnrObj E₂ h₂ D := funext fun x ↦ by rw [omaHighSnrObj_def, Real.logb]
  rw [heq_fn] at hprod
  refine hprod.congr_deriv ?_
  set L : ℝ := Real.log (1 + c / m₂)
  set s : ℝ := Real.sqrt m₂
  have hs2 : s ^ 2 = m₂ := Real.sq_sqrt hm₂.le
  have hdiv_simpl : (-c / m₂ ^ 2) / (1 + c / m₂) = -c / (m₂ * (m₂ + c)) := by
    have h1cm_eq : 1 + c / m₂ = (m₂ + c) / m₂ := by field_simp [hm₂.ne']
    rw [h1cm_eq]; field_simp [hm₂.ne', hmc]
  rw [hdiv_simpl]
  change (1 / (2 * s)) * (L / Real.log 2 - D / m₂) +
      s * ((-c / (m₂ * (m₂ + c))) / Real.log 2 - (-D / m₂ ^ 2)) =
    (1 / (2 * Real.log 2)) * (1 / s) * L -
      (1 / Real.log 2) * (1 / s) * (c / (m₂ + c)) + (D / 2) / (m₂ * s)
  rw [← hs2]
  have hmc' : s ^ 2 + c ≠ 0 := by rw [hs2]; exact hmc
  field_simp [hlog2, hsm, hmc']
  ring

/-- Second derivative $\tilde g''(m_2)$ of `omaHighSnrObj E₂ h₂ D` at $m_2 > 0$ (Appendix B). -/
theorem hasDerivAt_deriv_omaHighSnrObj {E₂ h₂ : ℝ} (D : ℝ) {m₂ : ℝ} (hE₂ : 0 < E₂)
    (hh₂ : 0 < h₂) (hm₂ : 0 < m₂) :
    HasDerivAt (deriv (omaHighSnrObj E₂ h₂ D))
      (-(1 / (4 * Real.log 2)) * (Real.log (1 + E₂ * h₂ / m₂) / (m₂ * Real.sqrt m₂)) +
        (E₂ * h₂) / (Real.log 2 * Real.sqrt m₂ * (m₂ + E₂ * h₂) ^ 2) -
        (3 * D) / (4 * m₂ ^ 2 * Real.sqrt m₂)) m₂ := by
  set c : ℝ := E₂ * h₂
  have hc : 0 < c := mul_pos hE₂ hh₂
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hsm : Real.sqrt m₂ ≠ 0 := (Real.sqrt_pos.mpr hm₂).ne'
  have hmc : m₂ + c ≠ 0 := by linarith
  have h1cm : 0 < 1 + c / m₂ := by positivity
  have hev : deriv (omaHighSnrObj E₂ h₂ D) =ᶠ[𝓝 m₂]
      fun x : ℝ ↦ (1 / (2 * Real.log 2)) * ((1 / Real.sqrt x) * Real.log (1 + c / x)) -
        (1 / Real.log 2) * ((1 / Real.sqrt x) * (c / (x + c))) +
        (D / 2) / (x * Real.sqrt x) := by
    filter_upwards [eventually_gt_nhds hm₂] with x hx
    rw [(hasDerivAt_omaHighSnrObj D hE₂ hh₂ hx).deriv]; ring
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt m₂)) m₂ := by
    simpa [one_div] using Real.hasDerivAt_sqrt hm₂.ne'
  have hinv_sqrt : HasDerivAt (fun x : ℝ ↦ 1 / Real.sqrt x)
      (-(1 / (2 * Real.sqrt m₂)) / Real.sqrt m₂ ^ 2) m₂ := by
    simpa using (hasDerivAt_const m₂ (1 : ℝ)).fun_div hsqrt hsm
  have hdiv_c : HasDerivAt (fun x : ℝ ↦ 1 + c / x) (-c / m₂ ^ 2) m₂ := by
    simpa using (hasDerivAt_const m₂ (1 : ℝ)).fun_add
      ((hasDerivAt_const m₂ c).fun_div (hasDerivAt_id' m₂) hm₂.ne')
  have hterm1 := hinv_sqrt.fun_mul (hdiv_c.log h1cm.ne')
  have hfrac_c : HasDerivAt (fun x : ℝ ↦ c / (x + c)) (-c / (m₂ + c) ^ 2) m₂ := by
    have hden : HasDerivAt (fun x : ℝ ↦ x + c) 1 m₂ := by
      simpa using (hasDerivAt_id' m₂).add_const c
    simpa using (hasDerivAt_const m₂ c).fun_div hden hmc
  have hterm2 := hinv_sqrt.fun_mul hfrac_c
  have hterm3 : HasDerivAt (fun x : ℝ ↦ (D / 2) / (x * Real.sqrt x))
      ((-(D / 2) * (1 * Real.sqrt m₂ + m₂ * (1 / (2 * Real.sqrt m₂)))) /
        (m₂ * Real.sqrt m₂) ^ 2) m₂ := by
    simpa using (hasDerivAt_const m₂ (D / 2)).fun_div ((hasDerivAt_id' m₂).fun_mul hsqrt)
      (mul_ne_zero hm₂.ne' hsm)
  have htot := ((hterm1.const_mul (1 / (2 * Real.log 2))).fun_sub
    (hterm2.const_mul (1 / Real.log 2))).fun_add hterm3
  refine (htot.congr_of_eventuallyEq hev).congr_deriv ?_
  set L : ℝ := Real.log (1 + c / m₂)
  set s : ℝ := Real.sqrt m₂
  have hs2 : s ^ 2 = m₂ := Real.sq_sqrt hm₂.le
  have hdiv_simpl : (-c / m₂ ^ 2) / (1 + c / m₂) = -c / (m₂ * (m₂ + c)) := by
    have h1cm_eq : 1 + c / m₂ = (m₂ + c) / m₂ := by field_simp [hm₂.ne']
    rw [h1cm_eq]; field_simp [hm₂.ne', hmc]
  rw [hdiv_simpl]
  change (1 / (2 * Real.log 2)) *
        ((-(1 / (2 * s)) / s ^ 2) * L + (1 / s) * (-c / (m₂ * (m₂ + c)))) -
      (1 / Real.log 2) *
        ((-(1 / (2 * s)) / s ^ 2) * (c / (m₂ + c)) + (1 / s) * (-c / (m₂ + c) ^ 2)) +
      (-(D / 2) * (1 * s + m₂ * (1 / (2 * s)))) / (m₂ * s) ^ 2 =
    -(1 / (4 * Real.log 2)) * (L / (m₂ * s)) +
      c / (Real.log 2 * s * (m₂ + c) ^ 2) - (3 * D) / (4 * m₂ ^ 2 * s)
  rw [← hs2]
  have hmc' : s ^ 2 + c ≠ 0 := by rw [hs2]; exact hmc
  field_simp [hlog2, hsm, hmc']
  ring

/-- Key concavity inequality: for all $x \ge e - 1$,
$4 \le (x + 2 + 1 / x) \ln(1 + x)$. -/
theorem oma_highSnr_concavity_ineq {x : ℝ} (hx : Real.exp 1 - 1 ≤ x) :
    4 ≤ (x + 2 + 1 / x) * Real.log (1 + x) := by
  set x₀ : ℝ := Real.exp 1 - 1
  have hexp_gt := Real.exp_one_gt_d9
  have hexp_lt := Real.exp_one_lt_d9
  have hx₀_gt1 : 1 < x₀ := by dsimp [x₀]; linarith
  have hx₀_lt2 : x₀ < 2 := by dsimp [x₀]; linarith
  let φ : ℝ → ℝ := fun t ↦ (t + 2 + 1 / t) * Real.log (1 + t)
  have hφ_x₀ : 4 ≤ φ x₀ := by
    dsimp [φ]
    have h1px₀ : 1 + x₀ = Real.exp 1 := by dsimp [x₀]; ring
    rw [h1px₀, Real.log_exp, mul_one]
    have hinv_gt : (1 / 2 : ℝ) < 1 / x₀ := one_div_lt_one_div_of_lt (by linarith) hx₀_lt2
    linarith
  have hderiv : ∀ t ∈ Ioi (1 : ℝ),
      HasDerivAt φ ((1 - 1 / t ^ 2) * Real.log (1 + t) + (t + 1) / t) t := by
    intro t ht
    have ht1 : 1 < t := mem_Ioi.mp ht
    have ht0 : t ≠ 0 := by linarith
    have h1t : 0 < 1 + t := by linarith
    have hlin : HasDerivAt (fun s : ℝ ↦ s + 2 + 1 / s) (1 - 1 / t ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s + 2) 1 t := by
        simpa using (hasDerivAt_id' t).add_const (2 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ 1 / s) (-1 / t ^ 2) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_div (hasDerivAt_id' t) ht0
      convert h1.fun_add h2 using 1; ring
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log h1t.ne'
    refine (hlin.fun_mul hlog).congr_deriv ?_
    field_simp [ht0, h1t.ne']; ring
  have hmono : MonotoneOn φ (Ici x₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici x₀)
      (f' := fun t ↦ (1 - 1 / t ^ 2) * Real.log (1 + t) + (t + 1) / t)
      (fun t ht ↦ (hderiv t
        (lt_of_lt_of_le hx₀_gt1 (mem_Ici.mp ht))).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (lt_trans hx₀_gt1 (by rwa [interior_Ici] at ht))).hasDerivWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht_gt1 : 1 < t := lt_trans hx₀_gt1 (mem_Ioi.mp ht)
    have ht_pos : 0 < t := by linarith
    have hle : 1 / t ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos ht_pos)]; nlinarith
    exact add_nonneg (mul_nonneg (by linarith) (Real.log_pos (by linarith)).le)
      (div_nonneg (by linarith) ht_pos.le)
  exact le_trans hφ_x₀ (hmono self_mem_Ici (mem_Ici.mpr hx) hx)

/-- Negative second derivative of `omaHighSnrObj E₂ h₂ D` at any $m_2 > 0$ satisfying
$E_2 h_2 / m_2 \ge e - 1$ (Appendix B). -/
private theorem deriv_deriv_omaHighSnrObj_neg {E₂ h₂ D m₂ : ℝ} (hE₂ : 0 < E₂) (hh₂ : 0 < h₂)
    (hD : 0 < D) (hm₂_pos : 0 < m₂) (hsnr : Real.exp 1 - 1 ≤ E₂ * h₂ / m₂) :
    -(1 / (4 * Real.log 2)) * (Real.log (1 + E₂ * h₂ / m₂) / (m₂ * Real.sqrt m₂)) +
      (E₂ * h₂) / (Real.log 2 * Real.sqrt m₂ * (m₂ + E₂ * h₂) ^ 2) -
      (3 * D) / (4 * m₂ ^ 2 * Real.sqrt m₂) < 0 := by
  set c : ℝ := E₂ * h₂
  have hc_pos : 0 < c := mul_pos hE₂ hh₂
  set x : ℝ := c / m₂
  have hx_pos : 0 < x := div_pos hc_pos hm₂_pos
  have hineq := oma_highSnr_concavity_ineq hsnr
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsm : 0 < Real.sqrt m₂ := Real.sqrt_pos.mpr hm₂_pos
  have hmc_pos : 0 < m₂ + c := by linarith
  have hfirst_two :
      -(1 / (4 * Real.log 2)) * (Real.log (1 + c / m₂) / (m₂ * Real.sqrt m₂)) +
        c / (Real.log 2 * Real.sqrt m₂ * (m₂ + c) ^ 2) ≤ 0 := by
    have h1 : 4 * x ≤ (1 + x) ^ 2 * Real.log (1 + x) := by
      have hiden : (1 + x) ^ 2 = x * (x + 2 + 1 / x) := by field_simp [hx_pos.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left hineq hx_pos.le
      rw [hiden]; linarith
    have h2 : 4 * (c * m₂) ≤ (m₂ + c) ^ 2 * Real.log (1 + c / m₂) := by
      have hx_sq : (1 + x) ^ 2 = ((m₂ + c) / m₂) ^ 2 := by
        dsimp [x]; congr 1; field_simp [hm₂_pos.ne']
      have h1' : 4 * (c / m₂) ≤ ((m₂ + c) / m₂) ^ 2 * Real.log (1 + c / m₂) := by
        simpa [hx_sq, x] using h1
      have h3 := mul_le_mul_of_nonneg_right h1' (sq_nonneg m₂)
      have h4 : (4 * (c / m₂)) * m₂ ^ 2 = 4 * (c * m₂) := by field_simp [hm₂_pos.ne']
      have h5 : (((m₂ + c) / m₂) ^ 2 * Real.log (1 + c / m₂)) * m₂ ^ 2 =
          (m₂ + c) ^ 2 * Real.log (1 + c / m₂) := by field_simp [hm₂_pos.ne']
      linarith
    have hden_pos : 0 < 4 * Real.log 2 * (m₂ * Real.sqrt m₂) * (m₂ + c) ^ 2 := by positivity
    have hrew :
        -(1 / (4 * Real.log 2)) * (Real.log (1 + c / m₂) / (m₂ * Real.sqrt m₂)) +
          c / (Real.log 2 * Real.sqrt m₂ * (m₂ + c) ^ 2) =
        (4 * (c * m₂) - (m₂ + c) ^ 2 * Real.log (1 + c / m₂)) /
          (4 * Real.log 2 * (m₂ * Real.sqrt m₂) * (m₂ + c) ^ 2) := by
      field_simp [hlog2.ne', hm₂_pos.ne', hsm.ne', hmc_pos.ne']; ring
    rw [hrew]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
  have hthird_neg : 0 < (3 * D) / (4 * m₂ ^ 2 * Real.sqrt m₂) := by positivity
  linarith

/-- **Theorem 1 (`\label{theorem1}`, Appendix B)**: when $E_2, h_2, D > 0$, $1 \le M - m_1$,
and $E_2 h_2 / (M - m_1) \ge e - 1$, the relaxed high-SNR objective `omaHighSnrObj E₂ h₂ D`
is strictly concave on $(0, M - m_1]$. -/
theorem strictConcaveOn_omaHighSnrObj {E₂ h₂ D : ℝ} {M m₁ : ℕ}
    (hE₂ : 0 < E₂) (hh₂ : 0 < h₂) (hD : 0 < D) (hM : 1 ≤ M - m₁)
    (hsnr : Real.exp 1 - 1 ≤ E₂ * h₂ / ((M - m₁ : ℕ) : ℝ)) :
    StrictConcaveOn ℝ (Ioc 0 ((M - m₁ : ℕ) : ℝ)) (omaHighSnrObj E₂ h₂ D) := by
  set b : ℝ := ((M - m₁ : ℕ) : ℝ)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (by omega)
  have hcont : ContinuousOn (omaHighSnrObj E₂ h₂ D) (Ioc 0 b) := fun m₂ hm₂ ↦
    (hasDerivAt_omaHighSnrObj D hE₂ hh₂ (mem_Ioc.mp hm₂).1).continuousAt.continuousWithinAt
  refine strictConcaveOn_of_deriv2_neg (convex_Ioc 0 b) hcont fun m₂ hm₂ ↦ ?_
  rw [interior_Ioc, mem_Ioo] at hm₂
  rw [Function.iterate_succ_apply', Function.iterate_one,
    (hasDerivAt_deriv_omaHighSnrObj D hE₂ hh₂ hm₂.1).deriv]
  exact deriv_deriv_omaHighSnrObj_neg hE₂ hh₂ hD hm₂.1
    (le_trans hsnr (div_le_div_of_nonneg_left (mul_pos hE₂ hh₂).le hm₂.1 hm₂.2.le))

/-- **High-SNR optimal blocklength trichotomy (Section III.A)**: under the
concavity condition of Theorem 1 on `[a, b] ⊆ [1, M - m₁]`, the integer maximizer of
`omaHighSnrObj E₂ h₂ D` over `m₂ ∈ [a, b]` is either:
1. the left endpoint `a` (when `deriv (omaHighSnrObj E₂ h₂ D) a ≤ 0`),
2. the right endpoint `b` (when `0 ≤ deriv (omaHighSnrObj E₂ h₂ D) b`), or
3. one of the two integer neighbors `⌊m₂*⌋` or `⌊m₂*⌋ + 1` of the unique interior stationary
   point `m₂* ∈ (a, b)` satisfying `deriv (omaHighSnrObj E₂ h₂ D) m₂* = 0`. -/
theorem oma_highSnr_optimal_blocklength_trichotomy {E₂ h₂ D : ℝ} {M m₁ a b : ℕ}
    (hE₂ : 0 < E₂) (hh₂ : 0 < h₂) (hD : 0 < D) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ M - m₁)
    (hsnr : Real.exp 1 - 1 ≤ E₂ * h₂ / ((M - m₁ : ℕ) : ℝ)) :
    let g := omaHighSnrObj E₂ h₂ D
    (deriv g (a : ℝ) ≤ 0 → ∀ m₂ : ℕ, a ≤ m₂ → m₂ ≤ b → g (m₂ : ℝ) ≤ g (a : ℝ)) ∧
    (0 ≤ deriv g (b : ℝ) → ∀ m₂ : ℕ, a ≤ m₂ → m₂ ≤ b → g (m₂ : ℝ) ≤ g (b : ℝ)) ∧
    (0 < deriv g (a : ℝ) → deriv g (b : ℝ) < 0 →
      ∃ m₂Star : ℝ, (a : ℝ) < m₂Star ∧ m₂Star < (b : ℝ) ∧ deriv g m₂Star = 0 ∧
        a ≤ Nat.floor m₂Star ∧ Nat.floor m₂Star + 1 ≤ b ∧
        ∀ m₂ : ℕ, a ≤ m₂ → m₂ ≤ b →
          g (m₂ : ℝ) ≤ max (g ((Nat.floor m₂Star : ℕ) : ℝ))
            (g ((Nat.floor m₂Star + 1 : ℕ) : ℝ))) := by
  intro g
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_le_M : (b : ℝ) ≤ ((M - m₁ : ℕ) : ℝ) := Nat.cast_le.mpr hb
  have hhasDeriv : ∀ x : ℝ, 0 < x → HasDerivAt g (deriv g x) x := by
    intro x hx
    have hd := hasDerivAt_omaHighSnrObj D hE₂ hh₂ hx
    rwa [hd.deriv]
  have hanti_deriv : StrictAntiOn (deriv g) (Ioc 0 ((M - m₁ : ℕ) : ℝ)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 ((M - m₁ : ℕ) : ℝ))
      (f' := deriv (deriv g))
      (fun y hy ↦ (hasDerivAt_deriv_omaHighSnrObj D hE₂ hh₂
        (mem_Ioc.mp hy).1).continuousAt.continuousWithinAt)
      (fun y hy ↦ ?_) fun y hy ↦ ?_
    · rw [interior_Ioc, mem_Ioo] at hy
      have hd2 := hasDerivAt_deriv_omaHighSnrObj D hE₂ hh₂ hy.1
      rw [← hd2.deriv] at hd2
      exact hd2.hasDerivWithinAt
    · rw [interior_Ioc, mem_Ioo] at hy
      rw [(hasDerivAt_deriv_omaHighSnrObj D hE₂ hh₂ hy.1).deriv]
      exact deriv_deriv_omaHighSnrObj_neg hE₂ hh₂ hD hy.1
        (le_trans hsnr (div_le_div_of_nonneg_left (mul_pos hE₂ hh₂).le hy.1 hy.2.le))
  have hcont_g : ContinuousOn g (Ioc 0 ((M - m₁ : ℕ) : ℝ)) := fun x hx ↦
    (hasDerivAt_omaHighSnrObj D hE₂ hh₂ (mem_Ioc.mp hx).1).continuousAt.continuousWithinAt
  have hmono_of_nonneg : ∀ u ∈ Ioc 0 ((M - m₁ : ℕ) : ℝ), 0 ≤ deriv g u →
      MonotoneOn g (Ioc 0 u) := by
    intro u hu hdu
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 u)
      (hcont_g.mono (Ioc_subset_Ioc_right hu.2)) (f' := deriv g)
      (fun x hx ↦ (hhasDeriv x (by rw [interior_Ioc] at hx; exact hx.1)).hasDerivWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioc, mem_Ioo] at hx
    have hlt_d := hanti_deriv ⟨hx.1, le_trans hx.2.le hu.2⟩ hu hx.2
    linarith
  have hanti_of_nonpos : ∀ u ∈ Ioo 0 ((M - m₁ : ℕ) : ℝ), deriv g u ≤ 0 →
      AntitoneOn g (Icc u ((M - m₁ : ℕ) : ℝ)) := by
    intro u hu hdu
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u ((M - m₁ : ℕ) : ℝ))
      (hcont_g.mono fun x hx ↦ ⟨lt_of_lt_of_le hu.1 hx.1, hx.2⟩) (f' := deriv g)
      (fun x hx ↦ (hhasDeriv x (by
        rw [interior_Icc] at hx; exact lt_trans hu.1 hx.1)).hasDerivWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc, mem_Ioo] at hx
    have hlt_d := hanti_deriv ⟨hu.1, hu.2.le⟩ ⟨lt_trans hu.1 hx.1, hx.2.le⟩ hx.1
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hda m₂ hm₂_a hm₂_b
    by_cases hma : m₂ = a
    · subst hma; exact le_rfl
    have ha_Ioo : (a : ℝ) ∈ Ioo 0 ((M - m₁ : ℕ) : ℝ) :=
      ⟨ha_pos, lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hb_le_M⟩
    exact hanti_of_nonpos (a : ℝ) ha_Ioo hda ⟨le_rfl, ha_Ioo.2.le⟩
      ⟨Nat.cast_le.mpr hm₂_a, le_trans (Nat.cast_le.mpr hm₂_b) hb_le_M⟩ (Nat.cast_le.mpr hm₂_a)
  · intro hdb m₂ hm₂_a hm₂_b
    exact hmono_of_nonneg (b : ℝ) ⟨hb_pos, hb_le_M⟩ hdb ⟨Nat.cast_pos.mpr (by omega),
      Nat.cast_le.mpr hm₂_b⟩ ⟨hb_pos, le_rfl⟩ (Nat.cast_le.mpr hm₂_b)
  · intro hda hdb
    have hcont_d : ContinuousOn (deriv g) (Icc (a : ℝ) (b : ℝ)) := fun x hx ↦
      (hasDerivAt_deriv_omaHighSnrObj D hE₂ hh₂
        (lt_of_lt_of_le ha_pos hx.1)).continuousAt.continuousWithinAt
    obtain ⟨m₂Star, hm₂Star_mem, hm₂Star_eq⟩ :=
      intermediate_value_Icc' (Nat.cast_le.mpr hab) hcont_d ⟨hdb.le, hda.le⟩
    have ha_lt_star : (a : ℝ) < m₂Star := lt_of_le_of_ne hm₂Star_mem.1
      fun heq ↦ by rw [← heq] at hm₂Star_eq; linarith
    have hstar_lt_b : m₂Star < (b : ℝ) := lt_of_le_of_ne hm₂Star_mem.2
      fun heq ↦ by rw [heq] at hm₂Star_eq; linarith
    have hm₂Star_pos : 0 < m₂Star := lt_trans ha_pos ha_lt_star
    have hm₂Star_Ioo : m₂Star ∈ Ioo 0 ((M - m₁ : ℕ) : ℝ) :=
      ⟨hm₂Star_pos, lt_of_lt_of_le hstar_lt_b hb_le_M⟩
    set k : ℕ := Nat.floor m₂Star
    have hk_ge_a : a ≤ k := Nat.le_floor ha_lt_star.le
    have hk_lt_b : k < b := (Nat.floor_lt hm₂Star_pos.le).mpr hstar_lt_b
    have hk_le : (k : ℝ) ≤ m₂Star := Nat.floor_le hm₂Star_pos.le
    have hk1_gt : m₂Star < ((k + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one m₂Star
    refine ⟨m₂Star, ha_lt_star, hstar_lt_b, hm₂Star_eq, hk_ge_a, by omega,
      fun m₂ hm₂_a hm₂_b ↦ ?_⟩
    by_cases hm₂_le_k : m₂ ≤ k
    · refine le_trans ?_ (le_max_left _ _)
      exact hmono_of_nonneg m₂Star ⟨hm₂Star_pos, hm₂Star_Ioo.2.le⟩ hm₂Star_eq.symm.le
        ⟨Nat.cast_pos.mpr (by omega), le_trans (Nat.cast_le.mpr hm₂_le_k) hk_le⟩
        ⟨Nat.cast_pos.mpr (by omega), hk_le⟩ (Nat.cast_le.mpr hm₂_le_k)
    · refine le_trans ?_ (le_max_right _ _)
      have hk1_le : k + 1 ≤ m₂ := by omega
      exact hanti_of_nonpos m₂Star hm₂Star_Ioo hm₂Star_eq.le
        ⟨hk1_gt.le, le_trans (Nat.cast_le.mpr (by omega)) hb_le_M⟩
        ⟨le_trans hk1_gt.le (Nat.cast_le.mpr hk1_le), le_trans (Nat.cast_le.mpr hm₂_b) hb_le_M⟩
        (Nat.cast_le.mpr hk1_le)

end Papers.arxiv_1911_13050

end

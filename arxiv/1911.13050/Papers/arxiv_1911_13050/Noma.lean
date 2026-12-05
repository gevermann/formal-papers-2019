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

/-!
# Non-Orthogonal Multiple Access (NOMA) Transmission, Power Bounds, and Theorem 2

This module formalizes Section III.B (`NOMA transmission`) and Appendix C
(`Proof of Theorem 2`) of Hong Ren, Cunhua Pan, Yansha Deng, Maged Elkashlan,
and Arumugam Nallanathan, *Joint Power and Blocklength Optimization for URLLC in a Factory
Automation Scenario* (`arXiv:1911.13050v1`), under standard Lean axioms:

1. **NOMA SINRs and finite-blocklength decoding error probabilities
   (`\label{dusdwefru}`--`\label{edwgtrgtrew}`)**:
   `nomaSicDecodeActuatorSnr`, `nomaRobotPerfectSicSnr`, `nomaRobotFailedSicSnr`,
   `nomaActuatorSnr`, `nomaSicDecodeActuatorErr`, `nomaRobotPerfectSicErr`,
   `nomaRobotFailedSicErr`, `nomaAvgRobotErr`, and `nomaActuatorErr`.
2. **NOMA resource-allocation problem, average-error inequality, and energy tightness
   (`\label{initial-pro2}`, line 406)**:
   `NomaFeasible`, `IsNomaOptimal`, `nomaAvgRobotErr_eq_add_mul`,
   `nomaRobotPerfectSicErr_lt_nomaAvgRobotErr`, `nomaRobotPerfectSicErr_le_nomaAvgRobotErr`, and
   `noma_optimal_energy_eq`.
3. **Feasible power range $[p_1^{\mathrm{lb}}, p_1^{\mathrm{ub}}]$
   (`\label{dewde}`--`\label{dehfhur}`)**:
   exact finite-blocklength inverse `nomaP1ExactLb`, high-SNR approximation `nomaP1LowerBound`,
   upper bound `nomaP1UpperBound`, and the interval bounds `noma_p1_exact_lower_bound_le`,
   `noma_p1_lower_bound_le`, `noma_p1_upper_bound_of_sic_half`,
   `noma_p1_upper_bound_of_actuator_half`, and `noma_p1_upper_bound_le`.
4. **Theorem 2 and one-dimensional line-search reduction (`\label{theorem2}`, Appendix C,
   line 448)**:
   `noma_optimal_avgRobotErr_eq` proving $\bar\varepsilon_1(p_1^\star, p_2^\star) =
   \varepsilon_1^{\max}$ at every global optimum, together with `nomaBudgetActuatorPower` and
   `noma_optimal_iff_oneDim_line_search`.

## Main declarations

- `nomaSicDecodeActuatorSnr`, `nomaRobotPerfectSicSnr`, `nomaRobotFailedSicSnr`,
  `nomaActuatorSnr`, `nomaSicDecodeActuatorErr`, `nomaRobotPerfectSicErr`,
  `nomaRobotFailedSicErr`, `nomaAvgRobotErr`, `nomaActuatorErr`.
- `NomaFeasible`, `IsNomaOptimal`, `nomaAvgRobotErr_eq_add_mul`,
  `nomaRobotPerfectSicErr_lt_nomaAvgRobotErr`, `nomaRobotPerfectSicErr_le_nomaAvgRobotErr`,
  `noma_optimal_energy_eq`.
- `nomaP1ExactLb`, `nomaP1LowerBound`, `nomaP1UpperBound`, `noma_p1_exact_lower_bound_le`,
  `noma_p1_lower_bound_le`, `noma_p1_upper_bound_of_sic_half`,
  `noma_p1_upper_bound_of_actuator_half`, `noma_p1_upper_bound_le`.
- `nomaBudgetActuatorPower`, `noma_optimal_avgRobotErr_eq`,
  `noma_optimal_iff_oneDim_line_search`.

## Source correspondence

From `arXiv:1911.13050v1`:
- Section III.B (`\label{denbbvf}`--`\label{edwgtrgtrew}`): `nomaSicDecodeActuatorSnr`,
  `nomaRobotPerfectSicSnr`, `nomaRobotFailedSicSnr`, `nomaActuatorSnr`,
  `nomaSicDecodeActuatorErr`, `nomaRobotPerfectSicErr`, `nomaRobotFailedSicErr`,
  `nomaAvgRobotErr`, `nomaActuatorErr`.
- Section III.B (`\label{initial-pro2}`, line 406): `NomaFeasible`,
  `IsNomaOptimal`, `noma_optimal_energy_eq`, `nomaAvgRobotErr_eq_add_mul`,
  `nomaRobotPerfectSicErr_le_nomaAvgRobotErr`.
- Section III.B (`\label{dewde}`--`\label{dehfhur}`): `nomaP1ExactLb`, `nomaP1LowerBound`,
  `nomaP1UpperBound`, `noma_p1_exact_lower_bound_le`, `noma_p1_lower_bound_le`,
  `noma_p1_upper_bound_of_sic_half`, `noma_p1_upper_bound_of_actuator_half`,
  `noma_p1_upper_bound_le`.
- Section III.B (`\label{theorem2}`, line 444, line 448) and Appendix C:
  `noma_optimal_avgRobotErr_eq`, `nomaBudgetActuatorPower`,
  `noma_optimal_iff_oneDim_line_search`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_13050

open Filter Set
open scoped Topology

/-! ### NOMA SINRs and Decoding Error Probabilities -/

/-- Decoding SINR $\gamma_2^1 = \frac{p_2 h_1}{p_1 h_1 + 1}$ of the actuator's signal $x_2$ at the
robot prior to successive interference cancellation. -/
def nomaSicDecodeActuatorSnr (p₁ p₂ h₁ : ℝ) : ℝ :=
  (p₂ * h₁) / (p₁ * h₁ + 1)

/-- Defining formula for `nomaSicDecodeActuatorSnr`. -/
theorem nomaSicDecodeActuatorSnr_def (p₁ p₂ h₁ : ℝ) :
    nomaSicDecodeActuatorSnr p₁ p₂ h₁ = (p₂ * h₁) / (p₁ * h₁ + 1) := by
  rw [nomaSicDecodeActuatorSnr]

/-- Simplification rule for `nomaSicDecodeActuatorSnr`. -/
@[simp] theorem nomaSicDecodeActuatorSnr_apply (p₁ p₂ h₁ : ℝ) :
    nomaSicDecodeActuatorSnr p₁ p₂ h₁ = (p₂ * h₁) / (p₁ * h₁ + 1) := by
  rw [nomaSicDecodeActuatorSnr]

/-- Decoding SNR $\gamma_1 = p_1 h_1$ of the robot's signal $x_1$ at the robot under successful
SIC. -/
def nomaRobotPerfectSicSnr (p₁ h₁ : ℝ) : ℝ := p₁ * h₁

/-- Defining formula for `nomaRobotPerfectSicSnr`. -/
theorem nomaRobotPerfectSicSnr_def (p₁ h₁ : ℝ) :
    nomaRobotPerfectSicSnr p₁ h₁ = p₁ * h₁ := by rw [nomaRobotPerfectSicSnr]

/-- Simplification rule for `nomaRobotPerfectSicSnr`. -/
@[simp] theorem nomaRobotPerfectSicSnr_apply (p₁ h₁ : ℝ) :
    nomaRobotPerfectSicSnr p₁ h₁ = p₁ * h₁ := by rw [nomaRobotPerfectSicSnr]

/-- Decoding SINR $\hat\gamma_1 = \frac{p_1 h_1}{p_2 h_1 + 1}$ of the robot's signal $x_1$ at the
robot when SIC fails and $x_2$ is treated as interference. -/
def nomaRobotFailedSicSnr (p₁ p₂ h₁ : ℝ) : ℝ := (p₁ * h₁) / (p₂ * h₁ + 1)

/-- Defining formula for `nomaRobotFailedSicSnr`. -/
theorem nomaRobotFailedSicSnr_def (p₁ p₂ h₁ : ℝ) :
    nomaRobotFailedSicSnr p₁ p₂ h₁ = (p₁ * h₁) / (p₂ * h₁ + 1) := by rw [nomaRobotFailedSicSnr]

/-- Simplification rule for `nomaRobotFailedSicSnr`. -/
@[simp] theorem nomaRobotFailedSicSnr_apply (p₁ p₂ h₁ : ℝ) :
    nomaRobotFailedSicSnr p₁ p₂ h₁ = (p₁ * h₁) / (p₂ * h₁ + 1) := by rw [nomaRobotFailedSicSnr]

/-- Decoding SINR $\gamma_2 = \frac{p_2 h_2}{p_1 h_2 + 1}$ of the actuator's signal $x_2$ at the
actuator treating $x_1$ as interference. -/
def nomaActuatorSnr (p₁ p₂ h₂ : ℝ) : ℝ := (p₂ * h₂) / (p₁ * h₂ + 1)

/-- Defining formula for `nomaActuatorSnr`. -/
theorem nomaActuatorSnr_def (p₁ p₂ h₂ : ℝ) :
    nomaActuatorSnr p₁ p₂ h₂ = (p₂ * h₂) / (p₁ * h₂ + 1) := by rw [nomaActuatorSnr]

/-- Simplification rule for `nomaActuatorSnr`. -/
@[simp] theorem nomaActuatorSnr_apply (p₁ p₂ h₂ : ℝ) :
    nomaActuatorSnr p₁ p₂ h₂ = (p₂ * h₂) / (p₁ * h₂ + 1) := by rw [nomaActuatorSnr]

/-- Decoding error probability $\varepsilon_2^1 = Q(f(\gamma_2^1, M, D))$ of $x_2$ at the robot
prior to SIC (Section III.B, line 355). -/
def nomaSicDecodeActuatorErr (p₁ p₂ h₁ M D : ℝ) : ℝ :=
  fblErr (nomaSicDecodeActuatorSnr p₁ p₂ h₁) M D

/-- Defining formula for `nomaSicDecodeActuatorErr`. -/
theorem nomaSicDecodeActuatorErr_def (p₁ p₂ h₁ M D : ℝ) :
    nomaSicDecodeActuatorErr p₁ p₂ h₁ M D = fblErr (nomaSicDecodeActuatorSnr p₁ p₂ h₁) M D := by
  rw [nomaSicDecodeActuatorErr]

/-- Simplification rule for `nomaSicDecodeActuatorErr`. -/
@[simp] theorem nomaSicDecodeActuatorErr_apply (p₁ p₂ h₁ M D : ℝ) :
    nomaSicDecodeActuatorErr p₁ p₂ h₁ M D = fblErr ((p₂ * h₁) / (p₁ * h₁ + 1)) M D := by
  rw [nomaSicDecodeActuatorErr, nomaSicDecodeActuatorSnr]

/-- Decoding error probability $\varepsilon_1 = Q(f(\gamma_1, M, D))$ of $x_1$ at the robot under
perfect SIC (Section III.B, line 362). -/
def nomaRobotPerfectSicErr (p₁ h₁ M D : ℝ) : ℝ := fblErr (nomaRobotPerfectSicSnr p₁ h₁) M D

/-- Defining formula for `nomaRobotPerfectSicErr`. -/
theorem nomaRobotPerfectSicErr_def (p₁ h₁ M D : ℝ) :
    nomaRobotPerfectSicErr p₁ h₁ M D = fblErr (nomaRobotPerfectSicSnr p₁ h₁) M D := by
  rw [nomaRobotPerfectSicErr]

/-- Simplification rule for `nomaRobotPerfectSicErr`. -/
@[simp] theorem nomaRobotPerfectSicErr_apply (p₁ h₁ M D : ℝ) :
    nomaRobotPerfectSicErr p₁ h₁ M D = fblErr (p₁ * h₁) M D := by
  rw [nomaRobotPerfectSicErr, nomaRobotPerfectSicSnr]

/-- Decoding error probability $\hat\varepsilon_1 = Q(f(\hat\gamma_1, M, D))$ of $x_1$ at the
robot when SIC fails (Section III.B, line 369). -/
def nomaRobotFailedSicErr (p₁ p₂ h₁ M D : ℝ) : ℝ := fblErr (nomaRobotFailedSicSnr p₁ p₂ h₁) M D

/-- Defining formula for `nomaRobotFailedSicErr`. -/
theorem nomaRobotFailedSicErr_def (p₁ p₂ h₁ M D : ℝ) :
    nomaRobotFailedSicErr p₁ p₂ h₁ M D = fblErr (nomaRobotFailedSicSnr p₁ p₂ h₁) M D := by
  rw [nomaRobotFailedSicErr]

/-- Simplification rule for `nomaRobotFailedSicErr`. -/
@[simp] theorem nomaRobotFailedSicErr_apply (p₁ p₂ h₁ M D : ℝ) :
    nomaRobotFailedSicErr p₁ p₂ h₁ M D = fblErr ((p₁ * h₁) / (p₂ * h₁ + 1)) M D := by
  rw [nomaRobotFailedSicErr, nomaRobotFailedSicSnr]

/-- Average decoding error probability
$\bar\varepsilon_1 = \varepsilon_1 (1 - \varepsilon_2^1) + \hat\varepsilon_1 \varepsilon_2^1$ of
$x_1$ at the robot under NOMA. -/
def nomaAvgRobotErr (p₁ p₂ h₁ M D : ℝ) : ℝ :=
  nomaRobotPerfectSicErr p₁ h₁ M D * (1 - nomaSicDecodeActuatorErr p₁ p₂ h₁ M D) +
    nomaRobotFailedSicErr p₁ p₂ h₁ M D * nomaSicDecodeActuatorErr p₁ p₂ h₁ M D

/-- Defining formula for `nomaAvgRobotErr`. -/
theorem nomaAvgRobotErr_def (p₁ p₂ h₁ M D : ℝ) :
    nomaAvgRobotErr p₁ p₂ h₁ M D =
      nomaRobotPerfectSicErr p₁ h₁ M D * (1 - nomaSicDecodeActuatorErr p₁ p₂ h₁ M D) +
        nomaRobotFailedSicErr p₁ p₂ h₁ M D * nomaSicDecodeActuatorErr p₁ p₂ h₁ M D := by
  rw [nomaAvgRobotErr]

/-- Decoding error probability $\varepsilon_2 = Q(f(\gamma_2, M, D))$ of $x_2$ at the actuator
under NOMA (`\label{edwgtrgtrew}`, line 385). -/
def nomaActuatorErr (p₁ p₂ h₂ M D : ℝ) : ℝ := fblErr (nomaActuatorSnr p₁ p₂ h₂) M D

/-- Defining formula for `nomaActuatorErr`. -/
theorem nomaActuatorErr_def (p₁ p₂ h₂ M D : ℝ) :
    nomaActuatorErr p₁ p₂ h₂ M D = fblErr (nomaActuatorSnr p₁ p₂ h₂) M D := by
  rw [nomaActuatorErr]

/-- Simplification rule for `nomaActuatorErr`. -/
@[simp] theorem nomaActuatorErr_apply (p₁ p₂ h₂ M D : ℝ) :
    nomaActuatorErr p₁ p₂ h₂ M D = fblErr ((p₂ * h₂) / (p₁ * h₂ + 1)) M D := by
  rw [nomaActuatorErr, nomaActuatorSnr]

/-! ### Algebraic Identities, Positivity, and SINR Monotonicity -/

/-- Rearranged identity $\bar\varepsilon_1 = \varepsilon_1 +
(\hat\varepsilon_1 - \varepsilon_1)\varepsilon_2^1$. -/
theorem nomaAvgRobotErr_eq_add_mul (p₁ p₂ h₁ M D : ℝ) :
    nomaAvgRobotErr p₁ p₂ h₁ M D =
      nomaRobotPerfectSicErr p₁ h₁ M D +
        (nomaRobotFailedSicErr p₁ p₂ h₁ M D - nomaRobotPerfectSicErr p₁ h₁ M D) *
          nomaSicDecodeActuatorErr p₁ p₂ h₁ M D := by
  rw [nomaAvgRobotErr_def]
  ring

/-- `nomaAvgRobotErr` lies strictly in $(0, 1)$ for all arguments. -/
theorem nomaAvgRobotErr_mem_Ioo (p₁ p₂ h₁ M D : ℝ) :
    nomaAvgRobotErr p₁ p₂ h₁ M D ∈ Ioo 0 1 := by
  rw [nomaAvgRobotErr_def]
  have hε₁_pos : 0 < nomaRobotPerfectSicErr p₁ h₁ M D := fblErr_pos _ _ _
  have hε₁_lt : nomaRobotPerfectSicErr p₁ h₁ M D < 1 := fblErr_lt_one _ _ _
  have hεh_pos : 0 < nomaRobotFailedSicErr p₁ p₂ h₁ M D := fblErr_pos _ _ _
  have hεh_lt : nomaRobotFailedSicErr p₁ p₂ h₁ M D < 1 := fblErr_lt_one _ _ _
  have hε₂_pos : 0 < nomaSicDecodeActuatorErr p₁ p₂ h₁ M D := fblErr_pos _ _ _
  have hε₂_lt : nomaSicDecodeActuatorErr p₁ p₂ h₁ M D < 1 := fblErr_lt_one _ _ _
  have h1sub : 0 < 1 - nomaSicDecodeActuatorErr p₁ p₂ h₁ M D := sub_pos.mpr hε₂_lt
  refine ⟨by positivity, ?_⟩
  linarith [mul_lt_mul_of_pos_right hε₁_lt h1sub, mul_lt_mul_of_pos_right hεh_lt hε₂_pos]

/-- Failed-SIC SINR is strictly smaller than perfect-SIC SNR whenever $p_1, p_2, h_1 > 0$:
$\hat\gamma_1 < \gamma_1$. -/
theorem nomaRobotFailedSicSnr_lt_perfectSicSnr {p₁ p₂ h₁ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hh₁ : 0 < h₁) :
    nomaRobotFailedSicSnr p₁ p₂ h₁ < nomaRobotPerfectSicSnr p₁ h₁ := by
  rw [nomaRobotFailedSicSnr_def, nomaRobotPerfectSicSnr_def]
  exact div_lt_self (mul_pos hp₁ hh₁) (by linarith [mul_pos hp₂ hh₁])

/-- Under $p_1, p_2, h_1, M > 0$ and $D \ge 0$, failed-SIC robot error strictly exceeds perfect-SIC
robot error: $\varepsilon_1 < \hat\varepsilon_1$. -/
theorem nomaRobotPerfectSicErr_lt_failedSicErr {p₁ p₂ h₁ M D : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hh₁ : 0 < h₁) (hM : 0 < M) (hD : 0 ≤ D) :
    nomaRobotPerfectSicErr p₁ h₁ M D < nomaRobotFailedSicErr p₁ p₂ h₁ M D := by
  rw [nomaRobotPerfectSicErr_def, nomaRobotFailedSicErr_def]
  have hγh_pos : 0 < nomaRobotFailedSicSnr p₁ p₂ h₁ := by
    rw [nomaRobotFailedSicSnr_def]; exact div_pos (mul_pos hp₁ hh₁) (by positivity)
  have hγ₁_pos : 0 < nomaRobotPerfectSicSnr p₁ h₁ := by
    rw [nomaRobotPerfectSicSnr_def]; exact mul_pos hp₁ hh₁
  exact strictAntiOn_fblErr_snr hM hD hγh_pos hγ₁_pos
    (nomaRobotFailedSicSnr_lt_perfectSicSnr hp₁ hp₂ hh₁)

/-- Strict inequality $\varepsilon_1 < \bar\varepsilon_1$ for $p_1, p_2, h_1, M > 0$ and $D \ge 0$
(`\label{wdedwe}`, Appendix C line 1062). -/
theorem nomaRobotPerfectSicErr_lt_nomaAvgRobotErr {p₁ p₂ h₁ M D : ℝ} (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (hh₁ : 0 < h₁) (hM : 0 < M) (hD : 0 ≤ D) :
    nomaRobotPerfectSicErr p₁ h₁ M D < nomaAvgRobotErr p₁ p₂ h₁ M D := by
  rw [nomaAvgRobotErr_eq_add_mul]
  have hdiff : 0 < nomaRobotFailedSicErr p₁ p₂ h₁ M D - nomaRobotPerfectSicErr p₁ h₁ M D :=
    sub_pos.mpr (nomaRobotPerfectSicErr_lt_failedSicErr hp₁ hp₂ hh₁ hM hD)
  have hε₂ : 0 < nomaSicDecodeActuatorErr p₁ p₂ h₁ M D := by
    rw [nomaSicDecodeActuatorErr_def]; exact fblErr_pos _ _ _
  linarith [mul_pos hdiff hε₂]

/-- Non-strict inequality $\varepsilon_1 \le \bar\varepsilon_1$ for $p_1, p_2, h_1, M > 0$ and
$D \ge 0$. -/
theorem nomaRobotPerfectSicErr_le_nomaAvgRobotErr {p₁ p₂ h₁ M D : ℝ} (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (hh₁ : 0 < h₁) (hM : 0 < M) (hD : 0 ≤ D) :
    nomaRobotPerfectSicErr p₁ h₁ M D ≤ nomaAvgRobotErr p₁ p₂ h₁ M D :=
  (nomaRobotPerfectSicErr_lt_nomaAvgRobotErr hp₁ hp₂ hh₁ hM hD).le

/-! ### NOMA Optimization Problem and Energy Tightness at Optimum -/

/-- Feasibility predicate for the NOMA resource-allocation problem.
Note that `h₂` enters the objective `nomaActuatorErr` optimized over `NomaFeasible`. -/
def NomaFeasible (h₁ _h₂ D E_tot ε₁Max : ℝ) (M : ℕ) (p₁ p₂ : ℝ) : Prop :=
  0 < p₁ ∧ p₁ ≤ p₂ ∧ nomaAvgRobotErr p₁ p₂ h₁ M D ≤ ε₁Max ∧ (M : ℝ) * p₁ + (M : ℝ) * p₂ ≤ E_tot

/-- Defining equivalence for `NomaFeasible`. -/
theorem nomaFeasible_def (h₁ h₂ D E_tot ε₁Max : ℝ) (M : ℕ) (p₁ p₂ : ℝ) :
    NomaFeasible h₁ h₂ D E_tot ε₁Max M p₁ p₂ ↔
      0 < p₁ ∧ p₁ ≤ p₂ ∧ nomaAvgRobotErr p₁ p₂ h₁ M D ≤ ε₁Max ∧
        (M : ℝ) * p₁ + (M : ℝ) * p₂ ≤ E_tot := by rw [NomaFeasible]

/-- Simplification rule for `NomaFeasible`. -/
@[simp] theorem nomaFeasible_iff (h₁ h₂ D E_tot ε₁Max : ℝ) (M : ℕ) (p₁ p₂ : ℝ) :
    NomaFeasible h₁ h₂ D E_tot ε₁Max M p₁ p₂ ↔
      0 < p₁ ∧ p₁ ≤ p₂ ∧ nomaAvgRobotErr p₁ p₂ h₁ M D ≤ ε₁Max ∧
        (M : ℝ) * p₁ + (M : ℝ) * p₂ ≤ E_tot := by rw [NomaFeasible]

/-- Global optimality predicate for the NOMA resource-allocation problem. -/
def IsNomaOptimal (h₁ h₂ D E_tot ε₁Max : ℝ) (M : ℕ) (p₁ p₂ : ℝ) : Prop :=
  NomaFeasible h₁ h₂ D E_tot ε₁Max M p₁ p₂ ∧
    ∀ p₁' p₂', NomaFeasible h₁ h₂ D E_tot ε₁Max M p₁' p₂' →
      nomaActuatorErr p₁ p₂ h₂ M D ≤ nomaActuatorErr p₁' p₂' h₂ M D

/-- Defining equivalence for `IsNomaOptimal`. -/
theorem isNomaOptimal_def (h₁ h₂ D E_tot ε₁Max : ℝ) (M : ℕ) (p₁ p₂ : ℝ) :
    IsNomaOptimal h₁ h₂ D E_tot ε₁Max M p₁ p₂ ↔
      NomaFeasible h₁ h₂ D E_tot ε₁Max M p₁ p₂ ∧
        ∀ p₁' p₂', NomaFeasible h₁ h₂ D E_tot ε₁Max M p₁' p₂' →
          nomaActuatorErr p₁ p₂ h₂ M D ≤ nomaActuatorErr p₁' p₂' h₂ M D := by rw [IsNomaOptimal]

/-- Simplification rule for `IsNomaOptimal`. -/
@[simp] theorem isNomaOptimal_iff (h₁ h₂ D E_tot ε₁Max : ℝ) (M : ℕ) (p₁ p₂ : ℝ) :
    IsNomaOptimal h₁ h₂ D E_tot ε₁Max M p₁ p₂ ↔
      NomaFeasible h₁ h₂ D E_tot ε₁Max M p₁ p₂ ∧
        ∀ p₁' p₂', NomaFeasible h₁ h₂ D E_tot ε₁Max M p₁' p₂' →
          nomaActuatorErr p₁ p₂ h₂ M D ≤ nomaActuatorErr p₁' p₂' h₂ M D := by rw [IsNomaOptimal]

/-- Helper: scaling both powers $(p_1, p_2)$ by $\lambda > 1$ strictly increases
$\frac{a h}{b h + 1}$ for $a, b, h > 0$. -/
private theorem scale_sinr_strict_lt {a b h lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (hlam : 1 < lam) :
    (a * h) / (b * h + 1) < ((lam * a) * h) / ((lam * b) * h + 1) := by
  have hd1 : 0 < b * h + 1 := by positivity
  have hd2 : 0 < (lam * b) * h + 1 := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]; nlinarith [mul_pos ha hh]

/-- Helper: scaling both powers $(p_1, p_2)$ by $\lambda > 1$ strictly decreases
`nomaAvgRobotErr` for $p_1, p_2, h_1, M > 0$ and $D \ge 0$. -/
private theorem nomaAvgRobotErr_scale_lt {p₁ p₂ h₁ M D lam : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hh₁ : 0 < h₁) (hM : 0 < M) (hD : 0 ≤ D) (hlam : 1 < lam) :
    nomaAvgRobotErr (lam * p₁) (lam * p₂) h₁ M D < nomaAvgRobotErr p₁ p₂ h₁ M D := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hp₁' : 0 < lam * p₁ := mul_pos hlam_pos hp₁
  have hp₂' : 0 < lam * p₂ := mul_pos hlam_pos hp₂
  have hε₁_lt : nomaRobotPerfectSicErr (lam * p₁) h₁ M D < nomaRobotPerfectSicErr p₁ h₁ M D := by
    rw [nomaRobotPerfectSicErr_apply, nomaRobotPerfectSicErr_apply]
    refine strictAntiOn_fblErr_snr hM hD (mul_pos hp₁ hh₁) (mul_pos hp₁' hh₁) ?_
    nlinarith [mul_pos hp₁ hh₁]
  have hεh_lt : nomaRobotFailedSicErr (lam * p₁) (lam * p₂) h₁ M D <
      nomaRobotFailedSicErr p₁ p₂ h₁ M D := by
    rw [nomaRobotFailedSicErr_apply, nomaRobotFailedSicErr_apply]
    exact strictAntiOn_fblErr_snr hM hD (div_pos (mul_pos hp₁ hh₁) (by positivity))
      (div_pos (mul_pos hp₁' hh₁) (by positivity)) (scale_sinr_strict_lt hp₁ hp₂ hh₁ hlam)
  have hε₂_lt : nomaSicDecodeActuatorErr (lam * p₁) (lam * p₂) h₁ M D <
      nomaSicDecodeActuatorErr p₁ p₂ h₁ M D := by
    rw [nomaSicDecodeActuatorErr_apply, nomaSicDecodeActuatorErr_apply]
    exact strictAntiOn_fblErr_snr hM hD (div_pos (mul_pos hp₂ hh₁) (by positivity))
      (div_pos (mul_pos hp₂' hh₁) (by positivity)) (scale_sinr_strict_lt hp₂ hp₁ hh₁ hlam)
  have hdiff'_pos : 0 < nomaRobotFailedSicErr (lam * p₁) (lam * p₂) h₁ M D -
      nomaRobotPerfectSicErr (lam * p₁) h₁ M D :=
    sub_pos.mpr (nomaRobotPerfectSicErr_lt_failedSicErr hp₁' hp₂' hh₁ hM hD)
  have hε₂_pos : 0 < nomaSicDecodeActuatorErr p₁ p₂ h₁ M D := fblErr_pos _ _ _
  have h1sub_pos : 0 < 1 - nomaSicDecodeActuatorErr p₁ p₂ h₁ M D :=
    sub_pos.mpr (fblErr_lt_one _ _ _)
  calc nomaAvgRobotErr (lam * p₁) (lam * p₂) h₁ M D
      = nomaRobotPerfectSicErr (lam * p₁) h₁ M D +
          (nomaRobotFailedSicErr (lam * p₁) (lam * p₂) h₁ M D -
            nomaRobotPerfectSicErr (lam * p₁) h₁ M D) *
            nomaSicDecodeActuatorErr (lam * p₁) (lam * p₂) h₁ M D :=
        nomaAvgRobotErr_eq_add_mul _ _ _ _ _
    _ < nomaRobotPerfectSicErr (lam * p₁) h₁ M D +
          (nomaRobotFailedSicErr (lam * p₁) (lam * p₂) h₁ M D -
            nomaRobotPerfectSicErr (lam * p₁) h₁ M D) *
            nomaSicDecodeActuatorErr p₁ p₂ h₁ M D := by
        linarith [mul_lt_mul_of_pos_left hε₂_lt hdiff'_pos]
    _ = nomaRobotPerfectSicErr (lam * p₁) h₁ M D * (1 - nomaSicDecodeActuatorErr p₁ p₂ h₁ M D) +
          nomaRobotFailedSicErr (lam * p₁) (lam * p₂) h₁ M D *
            nomaSicDecodeActuatorErr p₁ p₂ h₁ M D := by ring
    _ < nomaRobotPerfectSicErr p₁ h₁ M D * (1 - nomaSicDecodeActuatorErr p₁ p₂ h₁ M D) +
          nomaRobotFailedSicErr p₁ p₂ h₁ M D * nomaSicDecodeActuatorErr p₁ p₂ h₁ M D := by
        linarith [mul_lt_mul_of_pos_right hε₁_lt h1sub_pos, mul_lt_mul_of_pos_right hεh_lt hε₂_pos]
    _ = nomaAvgRobotErr p₁ p₂ h₁ M D := (nomaAvgRobotErr_def _ _ _ _ _).symm

/-- **Energy tightness at NOMA optimum (Section III.B, line 406)**: at any optimal solution of
Problem `\label{initial-pro2}` with $h_1, h_2, D > 0$ and $1 \le M$, the energy constraint
`\label{fgrSDSEihre}` holds with equality: $M p_1 + M p_2 = E_{\mathrm{tot}}$. -/
theorem noma_optimal_energy_eq {h₁ h₂ D E_tot ε₁Max : ℝ} {M : ℕ} {p₁ p₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hD : 0 < D) (hM : 1 ≤ M)
    (hopt : IsNomaOptimal h₁ h₂ D E_tot ε₁Max M p₁ p₂) :
    (M : ℝ) * p₁ + (M : ℝ) * p₂ = E_tot := by
  rcases hopt with ⟨⟨hp₁, hp₁₂, hε₁, hE⟩, hmin⟩
  by_contra hne
  have hlt : (M : ℝ) * p₁ + (M : ℝ) * p₂ < E_tot := lt_of_le_of_ne hE hne
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp₂ : 0 < p₂ := lt_of_lt_of_le hp₁ hp₁₂
  set E_cur : ℝ := (M : ℝ) * p₁ + (M : ℝ) * p₂
  have hE_cur_pos : 0 < E_cur := by positivity
  set lam : ℝ := E_tot / E_cur
  have hlam_gt : 1 < lam := (one_lt_div hE_cur_pos).mpr hlt
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt
  have hE' : (M : ℝ) * (lam * p₁) + (M : ℝ) * (lam * p₂) = E_tot := by
    calc (M : ℝ) * (lam * p₁) + (M : ℝ) * (lam * p₂) = lam * E_cur := by dsimp [E_cur]; ring
      _ = E_tot := div_mul_cancel₀ E_tot hE_cur_pos.ne'
  have hfeas' : NomaFeasible h₁ h₂ D E_tot ε₁Max M (lam * p₁) (lam * p₂) :=
    ⟨mul_pos hlam_pos hp₁, mul_le_mul_of_nonneg_left hp₁₂ hlam_pos.le,
      (nomaAvgRobotErr_scale_lt hp₁ hp₂ hh₁ hM_pos hD.le hlam_gt).le.trans hε₁, hE'.le⟩
  have hle_obj := hmin (lam * p₁) (lam * p₂) hfeas'
  have hlt_obj : nomaActuatorErr (lam * p₁) (lam * p₂) h₂ M D < nomaActuatorErr p₁ p₂ h₂ M D := by
    rw [nomaActuatorErr_apply, nomaActuatorErr_apply]
    exact strictAntiOn_fblErr_snr hM_pos hD.le (div_pos (mul_pos hp₂ hh₂) (by positivity))
      (div_pos (mul_pos (mul_pos hlam_pos hp₂) hh₂) (by positivity))
      (scale_sinr_strict_lt hp₂ hp₁ hh₂ hlam_gt)
  linarith

/-! ### Feasible Range $[p_1^{\mathrm{lb}}, p_1^{\mathrm{ub}}]$ of $p_1$ -/

/-- Exact finite-blocklength power lower bound
$p_1^{\mathrm{lb}} = \bar f^{-1}(Q^{-1}(\varepsilon_1^{\max})) / h_1$, defined
for $h_1, M, D > 0$ and $\varepsilon_1^{\max} \in (0, 1)$ as the unique positive root of
`fblErr (p * h₁) M D = ε₁Max` (and `0` outside that domain). -/
def nomaP1ExactLb (h₁ M D ε₁Max : ℝ) : ℝ := by
  classical
  exact if h : 0 < h₁ ∧ 0 < M ∧ 0 < D ∧ 0 < ε₁Max ∧ ε₁Max < 1 then
    Classical.choose
      (exists_unique_power_eq_fblErr h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists
  else 0

/-- Exact inversion specification for `nomaP1ExactLb`: when $h_1, M, D > 0$ and
$\varepsilon_1^{\max} \in (0, 1)$, `nomaP1ExactLb h₁ M D ε₁Max > 0` and
`nomaRobotPerfectSicErr (nomaP1ExactLb h₁ M D ε₁Max) h₁ M D = ε₁Max`. -/
theorem nomaP1ExactLb_spec {h₁ M D ε₁Max : ℝ} (hh₁ : 0 < h₁) (hM : 0 < M) (hD : 0 < D)
    (hε0 : 0 < ε₁Max) (hε1 : ε₁Max < 1) :
    0 < nomaP1ExactLb h₁ M D ε₁Max ∧
      nomaRobotPerfectSicErr (nomaP1ExactLb h₁ M D ε₁Max) h₁ M D = ε₁Max := by
  classical
  have hspec := Classical.choose_spec (exists_unique_power_eq_fblErr hh₁ hM hD hε0 hε1).exists
  have heq : nomaP1ExactLb h₁ M D ε₁Max =
      Classical.choose (exists_unique_power_eq_fblErr hh₁ hM hD hε0 hε1).exists := by
    rw [nomaP1ExactLb]; split_ifs with h
    · rfl
    · exact False.elim (h ⟨hh₁, hM, hD, hε0, hε1⟩)
  rw [heq, nomaRobotPerfectSicErr_apply]; exact hspec

/-- Closed-form high-SNR ($V \approx 1$) lower bound on $p_1$:
$(2^{D/M + Q^{-1}(\varepsilon_1^{\max})/(\ln 2 \sqrt{M})} - 1)/h_1$, solving
`highSnrErr (p * h₁) M D = ε₁Max`. -/
def nomaP1LowerBound (h₁ M D ε₁Max : ℝ) : ℝ :=
  ((2 : ℝ) ^ (D / M + qInv ε₁Max / (Real.log 2 * Real.sqrt M)) - 1) / h₁

/-- Defining formula for `nomaP1LowerBound`. -/
theorem nomaP1LowerBound_def (h₁ M D ε₁Max : ℝ) :
    nomaP1LowerBound h₁ M D ε₁Max =
      ((2 : ℝ) ^ (D / M + qInv ε₁Max / (Real.log 2 * Real.sqrt M)) - 1) / h₁ := by
  rw [nomaP1LowerBound]

/-- `nomaP1LowerBound` coincides with `highSnrPower`. -/
theorem nomaP1LowerBound_eq_highSnrPower (h₁ M D ε₁Max : ℝ) :
    nomaP1LowerBound h₁ M D ε₁Max = highSnrPower h₁ M D ε₁Max := by
  rw [nomaP1LowerBound_def, highSnrPower_def]

/-- Exact finite-blocklength lower bound: for any feasible NOMA power pair
$(p_1, p_2)$ with $h_1, D > 0$, $1 \le M$, and $\varepsilon_1^{\max} < 1$, we have strict
inequality `nomaP1ExactLb h₁ M D ε₁Max < p₁`. -/
theorem noma_p1_exact_lower_bound_lt {h₁ h₂ D E_tot ε₁Max : ℝ} {M : ℕ} {p₁ p₂ : ℝ}
    (hh₁ : 0 < h₁) (hD : 0 < D) (hM : 1 ≤ M) (hε1 : ε₁Max < 1)
    (hfeas : NomaFeasible h₁ h₂ D E_tot ε₁Max M p₁ p₂) :
    nomaP1ExactLb h₁ M D ε₁Max < p₁ := by
  rcases hfeas with ⟨hp₁, hp₁₂, hε_avg, _⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp₂ : 0 < p₂ := lt_of_lt_of_le hp₁ hp₁₂
  have hε0 : 0 < ε₁Max := lt_of_lt_of_le (nomaAvgRobotErr_mem_Ioo p₁ p₂ h₁ M D).1 hε_avg
  obtain ⟨hpLb_pos, hpLb_eq⟩ := nomaP1ExactLb_spec hh₁ hM_pos hD hε0 hε1
  have hε₁_lt : nomaRobotPerfectSicErr p₁ h₁ M D < ε₁Max :=
    lt_of_lt_of_le (nomaRobotPerfectSicErr_lt_nomaAvgRobotErr hp₁ hp₂ hh₁ hM_pos hD.le) hε_avg
  rw [← hpLb_eq, nomaRobotPerfectSicErr_apply, nomaRobotPerfectSicErr_apply] at hε₁_lt
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hε₁_lt; exact lt_irrefl _ hε₁_lt
  · linarith [strictAntiOn_fblErr_snr hM_pos hD.le (mul_pos hp₁ hh₁) (mul_pos hpLb_pos hh₁)
      (mul_lt_mul_of_pos_right hlt hh₁)]

/-- Non-strict form of `\label{dewde}`: `nomaP1ExactLb h₁ M D ε₁Max ≤ p₁` for every feasible NOMA
power allocation. -/
theorem noma_p1_exact_lower_bound_le {h₁ h₂ D E_tot ε₁Max : ℝ} {M : ℕ} {p₁ p₂ : ℝ}
    (hh₁ : 0 < h₁) (hD : 0 < D) (hM : 1 ≤ M) (hε1 : ε₁Max < 1)
    (hfeas : NomaFeasible h₁ h₂ D E_tot ε₁Max M p₁ p₂) :
    nomaP1ExactLb h₁ M D ε₁Max ≤ p₁ :=
  (noma_p1_exact_lower_bound_lt hh₁ hD hM hε1 hfeas).le

/-- High-SNR ($V \approx 1$) lower bound on $p_1$: if `highSnrErr (p₁ * h₁) M D ≤ ε₁Max` (the
high-SNR counterpart of $\varepsilon_1 \le \varepsilon_1^{\max}$), then
`nomaP1LowerBound h₁ M D ε₁Max ≤ p₁`. -/
theorem noma_p1_lower_bound_le {h₁ M D ε₁Max p₁ : ℝ} (hh₁ : 0 < h₁) (hM : 0 < M) (hp₁ : 0 < p₁)
    (hε : ε₁Max ∈ Ioo 0 1) (herr : highSnrErr (p₁ * h₁) M D ≤ ε₁Max) :
    nomaP1LowerBound h₁ M D ε₁Max ≤ p₁ := by
  rw [nomaP1LowerBound_eq_highSnrPower]
  exact (highSnrErr_le_iff_highSnrPower_le hh₁ hM hp₁ hε).mp herr

/-- Upper bound $p_1^{\mathrm{ub}} = \min\left\{\frac{E_{\mathrm{tot}} 2^{-D/M}}{M} - \frac{1}{h_2}
+ \frac{2^{-D/M}}{h_2}, \frac{E_{\mathrm{tot}}}{2M}\right\}$ on $p_1$. -/
def nomaP1UpperBound (h₂ E_tot M D : ℝ) : ℝ :=
  min ((E_tot * (2 : ℝ) ^ (-D / M)) / M - 1 / h₂ + (2 : ℝ) ^ (-D / M) / h₂) (E_tot / (2 * M))

/-- Defining formula for `nomaP1UpperBound`. -/
theorem nomaP1UpperBound_def (h₂ E_tot M D : ℝ) :
    nomaP1UpperBound h₂ E_tot M D =
      min ((E_tot * (2 : ℝ) ^ (-D / M)) / M - 1 / h₂ + (2 : ℝ) ^ (-D / M) / h₂)
        (E_tot / (2 * M)) := by rw [nomaP1UpperBound]

/-- Helper deriving $p_1 \le \frac{E_{\mathrm{tot}} 2^{-D/M}}{M} - \frac{1}{h} +
\frac{2^{-D/M}}{h}$ from $M p_1 + M p_2 \le E_{\mathrm{tot}}$ and
$D / M \le \log_2(1 + \frac{p_2 h}{p_1 h + 1})$. -/
private theorem p1_le_of_rate_le_sinr {p₁ p₂ h E_tot M D : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hh : 0 < h) (hM : 0 < M) (hE : M * p₁ + M * p₂ ≤ E_tot)
    (hrate : D / M ≤ Real.logb 2 (1 + (p₂ * h) / (p₁ * h + 1))) :
    p₁ ≤ (E_tot * (2 : ℝ) ^ (-D / M)) / M - 1 / h + (2 : ℝ) ^ (-D / M) / h := by
  have hd : 0 < p₁ * h + 1 := by positivity
  have h1p_pos : 0 < 1 + (p₂ * h) / (p₁ * h + 1) := by
    have : 0 < (p₂ * h) / (p₁ * h + 1) := div_pos (mul_pos hp₂ hh) hd
    linarith
  have hlog_le : Real.log 2 * (D / M) ≤ Real.log (1 + (p₂ * h) / (p₁ * h + 1)) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)] at hrate; linarith
  have hpow_le : (2 : ℝ) ^ (D / M) ≤ 1 + (p₂ * h) / (p₁ * h + 1) := by
    rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log h1p_pos]
    exact Real.exp_le_exp.mpr hlog_le
  have hnum_le : (2 : ℝ) ^ (D / M) * (p₁ * h + 1) ≤ (E_tot / M) * h + 1 := by
    have hmul := mul_le_mul_of_nonneg_right hpow_le hd.le
    have hsimp : (1 + (p₂ * h) / (p₁ * h + 1)) * (p₁ * h + 1) = (p₁ + p₂) * h + 1 := by
      field_simp [hd.ne']; ring
    have hp_sum : p₁ + p₂ ≤ E_tot / M := (le_div_iff₀ hM).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_right hp_sum hh.le]
  have hneg_pow : (2 : ℝ) ^ (-D / M) * (2 : ℝ) ^ (D / M) = 1 := by
    rw [← Real.rpow_add zero_lt_two]
    have : -D / M + D / M = 0 := by ring
    rw [this, Real.rpow_zero]
  have hneg_pos : 0 < (2 : ℝ) ^ (-D / M) := Real.rpow_pos_of_pos zero_lt_two _
  have hp1h_le : p₁ * h + 1 ≤ (2 : ℝ) ^ (-D / M) * ((E_tot / M) * h + 1) := by
    calc p₁ * h + 1 = ((2 : ℝ) ^ (-D / M) * (2 : ℝ) ^ (D / M)) * (p₁ * h + 1) := by
          rw [hneg_pow, one_mul]
      _ = (2 : ℝ) ^ (-D / M) * ((2 : ℝ) ^ (D / M) * (p₁ * h + 1)) := by ring
      _ ≤ (2 : ℝ) ^ (-D / M) * ((E_tot / M) * h + 1) :=
          mul_le_mul_of_nonneg_left hnum_le hneg_pos.le
  refine ((le_div_iff₀ hh).mpr (by linarith :
    p₁ * h ≤ (2 : ℝ) ^ (-D / M) * ((E_tot / M) * h + 1) - 1)).trans_eq ?_
  field_simp [hh.ne', hM.ne']; ring

/-- **SIC meaningfulness upper bound**: if $(p_1, p_2)$ satisfies
$p_1 > 0$, $p_1 \le p_2$, $M p_1 + M p_2 \le E_{\mathrm{tot}}$, and
$\varepsilon_2^1 \le 1/2$ (equivalently $\log_2(1 + \gamma_2^1) \ge D / M$), then
$p_1 \le \frac{E_{\mathrm{tot}} 2^{-D/M}}{M} - \frac{1}{h_1} + \frac{2^{-D/M}}{h_1}$. -/
theorem noma_p1_upper_bound_of_sic_half {h₁ E_tot M D p₁ p₂ : ℝ} (hh₁ : 0 < h₁) (hM : 0 < M)
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) (hE : M * p₁ + M * p₂ ≤ E_tot)
    (hsic : nomaSicDecodeActuatorErr p₁ p₂ h₁ M D ≤ 1 / 2) :
    p₁ ≤ (E_tot * (2 : ℝ) ^ (-D / M)) / M - 1 / h₁ + (2 : ℝ) ^ (-D / M) / h₁ := by
  have hp₂ : 0 < p₂ := lt_of_lt_of_le hp₁ hp₁₂
  have hγ_pos : 0 < nomaSicDecodeActuatorSnr p₁ p₂ h₁ := by
    rw [nomaSicDecodeActuatorSnr_def]; exact div_pos (mul_pos hp₂ hh₁) (by positivity)
  rw [nomaSicDecodeActuatorErr_def, fblErr_le_half_iff hM hγ_pos,
    nomaSicDecodeActuatorSnr_def] at hsic
  exact p1_le_of_rate_le_sinr hp₁ hp₂ hh₁ hM hE hsic

/-- **Actuator meaningfulness upper bound**: if $(p_1, p_2)$ satisfies
$p_1 > 0$, $p_1 \le p_2$, $M p_1 + M p_2 \le E_{\mathrm{tot}}$, and
$\varepsilon_2 \le 1/2$ (equivalently $\log_2(1 + \gamma_2) \ge D / M$), then
$p_1 \le \frac{E_{\mathrm{tot}} 2^{-D/M}}{M} - \frac{1}{h_2} + \frac{2^{-D/M}}{h_2}$. -/
theorem noma_p1_upper_bound_of_actuator_half {h₂ E_tot M D p₁ p₂ : ℝ} (hh₂ : 0 < h₂) (hM : 0 < M)
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) (hE : M * p₁ + M * p₂ ≤ E_tot)
    (hact : nomaActuatorErr p₁ p₂ h₂ M D ≤ 1 / 2) :
    p₁ ≤ (E_tot * (2 : ℝ) ^ (-D / M)) / M - 1 / h₂ + (2 : ℝ) ^ (-D / M) / h₂ := by
  have hp₂ : 0 < p₂ := lt_of_lt_of_le hp₁ hp₁₂
  have hγ_pos : 0 < nomaActuatorSnr p₁ p₂ h₂ := by
    rw [nomaActuatorSnr_def]; exact div_pos (mul_pos hp₂ hh₂) (by positivity)
  rw [nomaActuatorErr_def, fblErr_le_half_iff hM hγ_pos, nomaActuatorSnr_def] at hact
  exact p1_le_of_rate_le_sinr hp₁ hp₂ hh₂ hM hE hact

/-- Comparison between the actuator and SIC upper bounds (`\label{desfearfre}` vs.
`\label{desfrfre}`): for $0 < h_2 < h_1$, $M > 0$, and $D > 0$, the actuator bound is strictly
tighter than the SIC bound because $(2^{-D/M} - 1) / h_2 < (2^{-D/M} - 1) / h_1$. -/
theorem noma_actuator_bound_lt_sic_bound {h₁ h₂ E_tot M D : ℝ} (hh₂ : 0 < h₂) (hh₂₁ : h₂ < h₁)
    (hM : 0 < M) (hD : 0 < D) :
    (E_tot * (2 : ℝ) ^ (-D / M)) / M - 1 / h₂ + (2 : ℝ) ^ (-D / M) / h₂ <
      (E_tot * (2 : ℝ) ^ (-D / M)) / M - 1 / h₁ + (2 : ℝ) ^ (-D / M) / h₁ := by
  have hexp_neg : -D / M < 0 := by rw [neg_div]; exact neg_lt_zero.mpr (div_pos hD hM)
  have hpow_lt : (2 : ℝ) ^ (-D / M) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp_neg
  have hmul_gt : (1 - (2 : ℝ) ^ (-D / M)) * (1 / h₁) < (1 - (2 : ℝ) ^ (-D / M)) * (1 / h₂) :=
    mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hh₂ hh₂₁) (sub_pos.mpr hpow_lt)
  have hdiff : ((E_tot * (2 : ℝ) ^ (-D / M)) / M - 1 / h₁ + (2 : ℝ) ^ (-D / M) / h₁) -
      ((E_tot * (2 : ℝ) ^ (-D / M)) / M - 1 / h₂ + (2 : ℝ) ^ (-D / M) / h₂) =
      (1 - (2 : ℝ) ^ (-D / M)) * (1 / h₂) - (1 - (2 : ℝ) ^ (-D / M)) * (1 / h₁) := by ring
  linarith

/-- **Combined upper bound $p_1 \le p_1^{\mathrm{ub}}$**: for $0 < h_2 < h_1$,
$D > 0$, and $1 \le M$, `nomaP1UpperBound` equals the minimum of the SIC bound, the actuator
bound, and $E_{\mathrm{tot}} / (2M)$,
and upper-bounds $p_1$ for every feasible NOMA power pair $(p_1, p_2)$ with
$\varepsilon_2 \le 1/2$ (which also implies $\varepsilon_2^1 < \varepsilon_2 \le 1/2$). -/
theorem noma_p1_upper_bound_le {h₁ h₂ D E_tot ε₁Max : ℝ} {M : ℕ} {p₁ p₂ : ℝ}
    (hh₂ : 0 < h₂) (hh₂₁ : h₂ < h₁) (hD : 0 < D) (hM : 1 ≤ M)
    (hfeas : NomaFeasible h₁ h₂ D E_tot ε₁Max M p₁ p₂)
    (hact : nomaActuatorErr p₁ p₂ h₂ M D ≤ 1 / 2) :
    p₁ ≤ nomaP1UpperBound h₂ E_tot M D ∧
      nomaP1UpperBound h₂ E_tot M D =
        min ((E_tot * (2 : ℝ) ^ (-D / (M : ℝ))) / (M : ℝ) - 1 / h₁ +
            (2 : ℝ) ^ (-D / (M : ℝ)) / h₁)
          (min ((E_tot * (2 : ℝ) ^ (-D / (M : ℝ))) / (M : ℝ) - 1 / h₂ +
              (2 : ℝ) ^ (-D / (M : ℝ)) / h₂)
            (E_tot / (2 * (M : ℝ)))) := by
  rcases hfeas with ⟨hp₁, hp₁₂, _, hE⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt_bds := noma_actuator_bound_lt_sic_bound (E_tot := E_tot) hh₂ hh₂₁ hM_pos hD
  refine ⟨?_, ?_⟩
  · rw [nomaP1UpperBound_def, le_min_iff]
    refine ⟨noma_p1_upper_bound_of_actuator_half hh₂ hM_pos hp₁ hp₁₂ hE hact, ?_⟩
    rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [nomaP1UpperBound_def, eq_comm, min_eq_right_iff]
    exact (min_le_left _ _).trans hlt_bds.le

/-! ### Budget-Line Parameterization and Proof of Theorem 2 -/

/-- Actuator power $p_2(p_1) = E_{\mathrm{tot}} / M - p_1$ along the active energy-budget line
$M p_1 + M p_2 = E_{\mathrm{tot}}$ (Appendix C, line 1064). -/
def nomaBudgetActuatorPower (E_tot M p₁ : ℝ) : ℝ := E_tot / M - p₁

/-- Defining formula for `nomaBudgetActuatorPower`. -/
theorem nomaBudgetActuatorPower_def (E_tot M p₁ : ℝ) :
    nomaBudgetActuatorPower E_tot M p₁ = E_tot / M - p₁ := by rw [nomaBudgetActuatorPower]

/-- Simplification rule for `nomaBudgetActuatorPower`. -/
@[simp] theorem nomaBudgetActuatorPower_apply (E_tot M p₁ : ℝ) :
    nomaBudgetActuatorPower E_tot M p₁ = E_tot / M - p₁ := by rw [nomaBudgetActuatorPower]

/-- Along the energy-budget line $p_2(x) = E_{\mathrm{tot}} / M - x$, the actuator SINR
$\gamma_2(x)$ is strictly decreasing on $(0, E_{\mathrm{tot}} / M)$. -/
theorem strictAntiOn_nomaActuatorSnr_budget {h₂ E_tot M : ℝ} (hh₂ : 0 < h₂) :
    StrictAntiOn (fun x ↦ nomaActuatorSnr x (nomaBudgetActuatorPower E_tot M x) h₂)
      (Ioo 0 (E_tot / M)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  dsimp only
  rw [nomaActuatorSnr_apply, nomaActuatorSnr_apply, nomaBudgetActuatorPower_apply,
    nomaBudgetActuatorPower_apply]
  have hx₁_pos : 0 < x₁ := hx₁.1
  have hx₂_pos : 0 < x₂ := hx₂.1
  have hd₁ : 0 < x₁ * h₂ + 1 := by positivity
  have hd₂ : 0 < x₂ * h₂ + 1 := by positivity
  rw [div_lt_div_iff₀ hd₂ hd₁]
  have hpos_sum : 0 < (E_tot / M) * h₂ + 1 := by
    have : 0 < E_tot / M := lt_trans hx₂_pos hx₂.2
    positivity
  have hdiff : ((E_tot / M - x₂) * h₂) * (x₁ * h₂ + 1) -
      ((E_tot / M - x₁) * h₂) * (x₂ * h₂ + 1) = -(x₂ - x₁) * h₂ * ((E_tot / M) * h₂ + 1) := by
    ring
  linarith [mul_pos (mul_pos (sub_pos.mpr hlt) hh₂) hpos_sum]

/-- Along the energy-budget line $p_2(x) = E_{\mathrm{tot}} / M - x$, the actuator decoding error
$\varepsilon_2(x)$ is strictly increasing on $(0, E_{\mathrm{tot}} / M)$ (Appendix C, line 1064).
-/
theorem strictMonoOn_nomaActuatorErr_budget {h₂ E_tot M D : ℝ} (hh₂ : 0 < h₂) (hM : 0 < M)
    (hD : 0 ≤ D) :
    StrictMonoOn (fun x ↦ nomaActuatorErr x (nomaBudgetActuatorPower E_tot M x) h₂ M D)
      (Ioo 0 (E_tot / M)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  dsimp only
  rw [nomaActuatorErr_def, nomaActuatorErr_def]
  have hγ₂_pos : 0 < nomaActuatorSnr x₂ (nomaBudgetActuatorPower E_tot M x₂) h₂ := by
    rw [nomaActuatorSnr_apply, nomaBudgetActuatorPower_apply]
    have : 0 < x₂ := hx₂.1
    exact div_pos (mul_pos (sub_pos.mpr hx₂.2) hh₂) (by positivity)
  have hγ₁_pos : 0 < nomaActuatorSnr x₁ (nomaBudgetActuatorPower E_tot M x₁) h₂ := by
    rw [nomaActuatorSnr_apply, nomaBudgetActuatorPower_apply]
    have : 0 < x₁ := hx₁.1
    exact div_pos (mul_pos (sub_pos.mpr (lt_trans hlt hx₂.2)) hh₂) (by positivity)
  exact strictAntiOn_fblErr_snr hM hD hγ₂_pos hγ₁_pos
    (strictAntiOn_nomaActuatorSnr_budget hh₂ hx₁ hx₂ hlt)

/-- Continuity of $x \mapsto \bar\varepsilon_1(x, E_{\mathrm{tot}} / M - x)$ on the open budget
interval $(0, E_{\mathrm{tot}} / M)$ (Appendix C, line 1064). -/
theorem continuousOn_nomaAvgRobotErr_budget {h₁ E_tot M D : ℝ} (hh₁ : 0 < h₁) :
    ContinuousOn (fun x ↦ nomaAvgRobotErr x (nomaBudgetActuatorPower E_tot M x) h₁ M D)
      (Ioo 0 (E_tot / M)) := by
  have hc_p2 : Continuous (fun x : ℝ ↦ nomaBudgetActuatorPower E_tot M x) := by
    rw [show (fun x : ℝ ↦ nomaBudgetActuatorPower E_tot M x) = fun x : ℝ ↦ E_tot / M - x from
      funext fun x ↦ nomaBudgetActuatorPower_apply E_tot M x]
    exact continuous_const.sub continuous_id
  have hc_ε₁ : ContinuousOn (fun x : ℝ ↦ nomaRobotPerfectSicErr x h₁ M D) (Ioo 0 (E_tot / M)) := by
    rw [show (fun x : ℝ ↦ nomaRobotPerfectSicErr x h₁ M D) =
        fun x : ℝ ↦ fblErr (x * h₁) M D from funext fun x ↦ nomaRobotPerfectSicErr_apply x h₁ M D]
    exact (continuousOn_fblErr_snr M D).comp (continuous_id.mul continuous_const).continuousOn
      fun x hx ↦ mul_pos hx.1 hh₁
  have hc_ε₂₁ : ContinuousOn
      (fun x : ℝ ↦ nomaSicDecodeActuatorErr x (nomaBudgetActuatorPower E_tot M x) h₁ M D)
      (Ioo 0 (E_tot / M)) := by
    rw [show (fun x : ℝ ↦ nomaSicDecodeActuatorErr x (nomaBudgetActuatorPower E_tot M x) h₁ M D) =
        fun x : ℝ ↦ fblErr ((nomaBudgetActuatorPower E_tot M x * h₁) / (x * h₁ + 1)) M D from
      funext fun x ↦ nomaSicDecodeActuatorErr_apply x _ h₁ M D]
    refine (continuousOn_fblErr_snr M D).comp
      (ContinuousOn.div (hc_p2.mul continuous_const).continuousOn
        ((continuous_id.mul continuous_const).add continuous_const).continuousOn
        fun x hx ↦ by have := hx.1; positivity) fun x hx ↦ ?_
    rw [mem_Ioi, nomaBudgetActuatorPower_apply]
    have := hx.1; exact div_pos (mul_pos (sub_pos.mpr hx.2) hh₁) (by positivity)
  have hc_εh₁ : ContinuousOn
      (fun x : ℝ ↦ nomaRobotFailedSicErr x (nomaBudgetActuatorPower E_tot M x) h₁ M D)
      (Ioo 0 (E_tot / M)) := by
    rw [show (fun x : ℝ ↦ nomaRobotFailedSicErr x (nomaBudgetActuatorPower E_tot M x) h₁ M D) =
        fun x : ℝ ↦ fblErr ((x * h₁) / (nomaBudgetActuatorPower E_tot M x * h₁ + 1)) M D from
      funext fun x ↦ nomaRobotFailedSicErr_apply x _ h₁ M D]
    refine (continuousOn_fblErr_snr M D).comp
      (ContinuousOn.div (continuous_id.mul continuous_const).continuousOn
        ((hc_p2.mul continuous_const).add continuous_const).continuousOn fun x hx ↦ by
          rw [nomaBudgetActuatorPower_apply]; have := sub_pos.mpr hx.2; positivity) fun x hx ↦ ?_
    rw [mem_Ioi, nomaBudgetActuatorPower_apply]
    have := sub_pos.mpr hx.2; exact div_pos (mul_pos hx.1 hh₁) (by positivity)
  rw [show (fun x : ℝ ↦ nomaAvgRobotErr x (nomaBudgetActuatorPower E_tot M x) h₁ M D) =
      fun x : ℝ ↦ nomaRobotPerfectSicErr x h₁ M D *
          (1 - nomaSicDecodeActuatorErr x (nomaBudgetActuatorPower E_tot M x) h₁ M D) +
        nomaRobotFailedSicErr x (nomaBudgetActuatorPower E_tot M x) h₁ M D *
          nomaSicDecodeActuatorErr x (nomaBudgetActuatorPower E_tot M x) h₁ M D from
    funext fun x ↦ nomaAvgRobotErr_def x _ h₁ M D]
  exact (hc_ε₁.mul (continuousOn_const.sub hc_ε₂₁)).add (hc_εh₁.mul hc_ε₂₁)

/-- Helper: if $p_{\mathrm{lb}} < q \le E_{\mathrm{tot}} / (2M)$ satisfies
$\bar\varepsilon_1(q, E_{\mathrm{tot}}/M - q) \le \varepsilon_1^{\max}$, then there exists a root
$r \in (p_{\mathrm{lb}}, q]$ with $\bar\varepsilon_1(r, E_{\mathrm{tot}}/M - r) =
\varepsilon_1^{\max}$ (Appendix C, lines 1061--1064). -/
private theorem exists_budget_avgRobotErr_eq_of_le {h₁ E_tot D ε₁Max q : ℝ} {M : ℕ}
    (hh₁ : 0 < h₁) (hD : 0 < D) (hM : 1 ≤ M) (hε0 : 0 < ε₁Max) (hε1 : ε₁Max < 1)
    (hpLb_lt : nomaP1ExactLb h₁ M D ε₁Max < q) (hq_ub : q ≤ E_tot / (2 * (M : ℝ)))
    (havg_le : nomaAvgRobotErr q (nomaBudgetActuatorPower E_tot M q) h₁ M D ≤ ε₁Max) :
    ∃ r : ℝ, nomaP1ExactLb h₁ M D ε₁Max < r ∧ r ≤ q ∧
      nomaAvgRobotErr r (nomaBudgetActuatorPower E_tot M r) h₁ M D = ε₁Max := by
  rcases eq_or_lt_of_le havg_le with heq | hlt
  · exact ⟨q, hpLb_lt, le_rfl, heq⟩
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hpLb_pos, hpLb_eq⟩ := nomaP1ExactLb_spec hh₁ hM_pos hD hε0 hε1
    set pLb : ℝ := nomaP1ExactLb h₁ M D ε₁Max
    have hq_pos : 0 < q := lt_trans hpLb_pos hpLb_lt
    have hq_lt_tot : q < E_tot / (M : ℝ) := by
      rw [le_div_iff₀ (by positivity)] at hq_ub
      rw [lt_div_iff₀ hM_pos]; nlinarith [mul_pos hM_pos hq_pos]
    have hp₂Lb_pos : 0 < nomaBudgetActuatorPower E_tot M pLb := by
      rw [nomaBudgetActuatorPower_apply]; linarith
    have havg_pLb_gt : ε₁Max < nomaAvgRobotErr pLb (nomaBudgetActuatorPower E_tot M pLb) h₁ M D :=
      hpLb_eq.symm.trans_lt
        (nomaRobotPerfectSicErr_lt_nomaAvgRobotErr hpLb_pos hp₂Lb_pos hh₁ hM_pos hD.le)
    have hsub : Icc pLb q ⊆ Ioo 0 (E_tot / (M : ℝ)) := fun x hx ↦
      ⟨lt_of_lt_of_le hpLb_pos hx.1, lt_of_le_of_lt hx.2 hq_lt_tot⟩
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hpLb_lt.le
      ((continuousOn_nomaAvgRobotErr_budget hh₁).mono hsub) ⟨hlt.le, havg_pLb_gt.le⟩
    refine ⟨r, lt_of_le_of_ne hr_mem.1 fun heq ↦ ?_, hr_mem.2, hr_eq⟩
    rw [← heq] at hr_eq; exact havg_pLb_gt.ne hr_eq.symm

/-- Helper converting a budget-line point $x \in (0, E_{\mathrm{tot}} / (2M)]$ with
$\bar\varepsilon_1(x, E_{\mathrm{tot}}/M - x) \le \varepsilon_1^{\max}$ into a feasible NOMA pair.
-/
private theorem nomaFeasible_budget_of_le {h₁ h₂ D E_tot ε₁Max x : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hx_pos : 0 < x) (hx_ub : x ≤ E_tot / (2 * (M : ℝ)))
    (havg_le : nomaAvgRobotErr x (nomaBudgetActuatorPower E_tot M x) h₁ M D ≤ ε₁Max) :
    NomaFeasible h₁ h₂ D E_tot ε₁Max M x (nomaBudgetActuatorPower E_tot M x) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hx_pos, ?_, havg_le, ?_⟩
  · rw [nomaBudgetActuatorPower_apply]; rw [le_div_iff₀ (by positivity)] at hx_ub
    have hdiv : 2 * x ≤ E_tot / (M : ℝ) := (le_div_iff₀ hM_pos).mpr (by linarith)
    linarith
  · rw [nomaBudgetActuatorPower_apply]
    exact (show (M : ℝ) * x + (M : ℝ) * (E_tot / (M : ℝ) - x) = E_tot by
      field_simp [hM_pos.ne']; ring).le

/-- **Theorem 2 (`\label{theorem2}`, Section III.B line 444 & Appendix C)**: at any optimal
solution $(p_1^\star, p_2^\star)$ of the NOMA problem with
$0 < h_2 < h_1$, $D > 0$, $1 \le M$, and $0 < \varepsilon_1^{\max} < 1$, the average robot
decoding error constraint holds with equality:
$\bar\varepsilon_1(p_1^\star, p_2^\star) = \varepsilon_1^{\max}$. -/
theorem noma_optimal_avgRobotErr_eq {h₁ h₂ D E_tot ε₁Max : ℝ} {M : ℕ} {p₁ p₂ : ℝ}
    (hh₂ : 0 < h₂) (hh₂₁ : h₂ < h₁) (hD : 0 < D) (hM : 1 ≤ M)
    (hε0 : 0 < ε₁Max) (hε1 : ε₁Max < 1)
    (hopt : IsNomaOptimal h₁ h₂ D E_tot ε₁Max M p₁ p₂) :
    nomaAvgRobotErr p₁ p₂ h₁ M D = ε₁Max := by
  have hh₁ : 0 < h₁ := lt_trans hh₂ hh₂₁
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE_eq := noma_optimal_energy_eq hh₁ hh₂ hD hM hopt
  rcases hopt with ⟨hfeas, hmin⟩
  have hpLb_lt := noma_p1_exact_lower_bound_lt hh₁ hD hM hε1 hfeas
  rcases hfeas with ⟨hp₁, hp₁₂, hε_le, _⟩
  by_contra hne
  have hε_lt : nomaAvgRobotErr p₁ p₂ h₁ M D < ε₁Max := lt_of_le_of_ne hε_le hne
  have hp₂_eq : p₂ = nomaBudgetActuatorPower E_tot M p₁ := by
    rw [nomaBudgetActuatorPower_apply, eq_sub_iff_add_eq, eq_div_iff hM_pos.ne']; linarith
  have hp₁_ub : p₁ ≤ E_tot / (2 * (M : ℝ)) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hε_bud : nomaAvgRobotErr p₁ (nomaBudgetActuatorPower E_tot M p₁) h₁ M D < ε₁Max := by
    rwa [← hp₂_eq]
  obtain ⟨pAmp, hpLb_lt_Amp, hpAmp_le, hpAmp_eq⟩ :=
    exists_budget_avgRobotErr_eq_of_le hh₁ hD hM hε0 hε1 hpLb_lt hp₁_ub hε_bud.le
  have hpAmp_lt : pAmp < p₁ := lt_of_le_of_ne hpAmp_le fun heq ↦ by
    rw [heq] at hpAmp_eq; exact hε_bud.ne hpAmp_eq
  obtain ⟨hpLb_pos, _⟩ := nomaP1ExactLb_spec hh₁ hM_pos hD hε0 hε1
  have hpAmp_pos : 0 < pAmp := lt_trans hpLb_pos hpLb_lt_Amp
  have hle_obj := hmin pAmp (nomaBudgetActuatorPower E_tot M pAmp)
    (nomaFeasible_budget_of_le hM hpAmp_pos (hpAmp_le.trans hp₁_ub) hpAmp_eq.le)
  have hp₁_lt_tot : p₁ < E_tot / (M : ℝ) := by
    have hp₂_pos : 0 < p₂ := lt_of_lt_of_le hp₁ hp₁₂
    rw [lt_div_iff₀ hM_pos]; nlinarith [mul_pos hM_pos hp₂_pos]
  have hlt_obj : nomaActuatorErr pAmp (nomaBudgetActuatorPower E_tot M pAmp) h₂ M D <
      nomaActuatorErr p₁ p₂ h₂ M D := by
    rw [hp₂_eq]
    exact strictMonoOn_nomaActuatorErr_budget hh₂ hM_pos hD.le
      ⟨hpAmp_pos, lt_trans hpAmp_lt hp₁_lt_tot⟩ ⟨hp₁, hp₁_lt_tot⟩ hpAmp_lt
  linarith

/-- **One-dimensional line-search reduction of NOMA (Section III.B, line 448)**: under
$0 < h_2 < h_1$, $D > 0$, $1 \le M$, and $0 < \varepsilon_1^{\max} < 1$, because
$\varepsilon_2(p_1, E_{\mathrm{tot}}/M - p_1)$ is strictly increasing in $p_1$, a power pair
$(p_1^\star, p_2^\star)$ is globally optimal for Problem `\label{initial-pro2}` if and only if
$p_2^\star = E_{\mathrm{tot}} / M - p_1^\star$, $p_1^{\mathrm{lb}} < p_1^\star \le
E_{\mathrm{tot}} / (2M)$, $\bar\varepsilon_1(p_1^\star, p_2^\star) = \varepsilon_1^{\max}$, and
$p_1^\star$ is the minimum root of $\bar\varepsilon_1(p_1, E_{\mathrm{tot}}/M - p_1) =
\varepsilon_1^{\max}$ in $(p_1^{\mathrm{lb}}, E_{\mathrm{tot}} / (2M)]$. -/
theorem noma_optimal_iff_oneDim_line_search {h₁ h₂ D E_tot ε₁Max : ℝ} {M : ℕ} {p₁ p₂ : ℝ}
    (hh₂ : 0 < h₂) (hh₂₁ : h₂ < h₁) (hD : 0 < D) (hM : 1 ≤ M)
    (hε0 : 0 < ε₁Max) (hε1 : ε₁Max < 1) :
    IsNomaOptimal h₁ h₂ D E_tot ε₁Max M p₁ p₂ ↔
      p₂ = nomaBudgetActuatorPower E_tot M p₁ ∧
        nomaP1ExactLb h₁ M D ε₁Max < p₁ ∧
        p₁ ≤ E_tot / (2 * (M : ℝ)) ∧
        nomaAvgRobotErr p₁ p₂ h₁ M D = ε₁Max ∧
        ∀ p₁', nomaP1ExactLb h₁ M D ε₁Max < p₁' → p₁' ≤ E_tot / (2 * (M : ℝ)) →
          nomaAvgRobotErr p₁' (nomaBudgetActuatorPower E_tot M p₁') h₁ M D = ε₁Max →
          p₁ ≤ p₁' := by
  have hh₁ : 0 < h₁ := lt_trans hh₂ hh₂₁
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hpLb_pos, _⟩ := nomaP1ExactLb_spec hh₁ hM_pos hD hε0 hε1
  constructor
  · intro hopt
    have hE_eq := noma_optimal_energy_eq hh₁ hh₂ hD hM hopt
    have havg_eq := noma_optimal_avgRobotErr_eq hh₂ hh₂₁ hD hM hε0 hε1 hopt
    have hpLb_lt := noma_p1_exact_lower_bound_lt hh₁ hD hM hε1 hopt.1
    rcases hopt with ⟨⟨hp₁, hp₁₂, _, _⟩, hmin⟩
    have hp₂_eq : p₂ = nomaBudgetActuatorPower E_tot M p₁ := by
      rw [nomaBudgetActuatorPower_apply, eq_sub_iff_add_eq, eq_div_iff hM_pos.ne']; linarith
    have hp₁_ub : p₁ ≤ E_tot / (2 * (M : ℝ)) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    refine ⟨hp₂_eq, hpLb_lt, hp₁_ub, havg_eq, fun p₁' hpLb_lt' hp₁'_ub havg_eq' ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hp₁'_pos : 0 < p₁' := lt_trans hpLb_pos hpLb_lt'
    have hle_obj := hmin p₁' (nomaBudgetActuatorPower E_tot M p₁')
      (nomaFeasible_budget_of_le hM hp₁'_pos hp₁'_ub havg_eq'.le)
    have hp₁_lt_tot : p₁ < E_tot / (M : ℝ) := by
      have hp₂_pos : 0 < p₂ := lt_of_lt_of_le hp₁ hp₁₂
      rw [lt_div_iff₀ hM_pos]; nlinarith [mul_pos hM_pos hp₂_pos]
    have hlt_obj : nomaActuatorErr p₁' (nomaBudgetActuatorPower E_tot M p₁') h₂ M D <
        nomaActuatorErr p₁ p₂ h₂ M D := by
      rw [hp₂_eq]
      exact strictMonoOn_nomaActuatorErr_budget hh₂ hM_pos hD.le
        ⟨hp₁'_pos, lt_trans hlt hp₁_lt_tot⟩ ⟨hp₁, hp₁_lt_tot⟩ hlt
    linarith
  · rintro ⟨hp₂_eq, hpLb_lt, hp₁_ub, havg_eq, hmin_root⟩
    have hp₁_pos : 0 < p₁ := lt_trans hpLb_pos hpLb_lt
    have havg_bud : nomaAvgRobotErr p₁ (nomaBudgetActuatorPower E_tot M p₁) h₁ M D = ε₁Max := by
      rwa [← hp₂_eq]
    have hfeas : NomaFeasible h₁ h₂ D E_tot ε₁Max M p₁ p₂ := by
      rw [hp₂_eq]; exact nomaFeasible_budget_of_le hM hp₁_pos hp₁_ub havg_bud.le
    refine ⟨hfeas, fun q₁ q₂ hfeas_q ↦ ?_⟩
    have hq₁_pos : 0 < q₁ := hfeas_q.1
    have hq₂_pos : 0 < q₂ := lt_of_lt_of_le hq₁_pos hfeas_q.2.1
    set E_q : ℝ := (M : ℝ) * q₁ + (M : ℝ) * q₂
    have hE_q_pos : 0 < E_q := by positivity
    set lam : ℝ := E_tot / E_q
    have hlam_ge : 1 ≤ lam := (one_le_div hE_q_pos).mpr hfeas_q.2.2.2
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge
    set q₁' : ℝ := lam * q₁
    set q₂' : ℝ := lam * q₂
    have hq₁'_pos : 0 < q₁' := mul_pos hlam_pos hq₁_pos
    have hq₁₂' : q₁' ≤ q₂' := mul_le_mul_of_nonneg_left hfeas_q.2.1 hlam_pos.le
    have hE_q' : (M : ℝ) * q₁' + (M : ℝ) * q₂' = E_tot := by
      calc (M : ℝ) * (lam * q₁) + (M : ℝ) * (lam * q₂) = lam * E_q := by dsimp [E_q]; ring
        _ = E_tot := div_mul_cancel₀ E_tot hE_q_pos.ne'
    have hq₂'_eq : q₂' = nomaBudgetActuatorPower E_tot M q₁' := by
      rw [nomaBudgetActuatorPower_apply, eq_sub_iff_add_eq, eq_div_iff hM_pos.ne']; linarith
    have hq₁'_ub : q₁' ≤ E_tot / (2 * (M : ℝ)) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have havg_q' : nomaAvgRobotErr q₁' q₂' h₁ M D ≤ ε₁Max := by
      rcases eq_or_lt_of_le hlam_ge with hlam_eq | hlam_gt
      · simp [q₁', q₂', ← hlam_eq, hfeas_q.2.2.1]
      · exact (nomaAvgRobotErr_scale_lt hq₁_pos hq₂_pos hh₁ hM_pos hD.le hlam_gt).le.trans
          hfeas_q.2.2.1
    have hobj_q' : nomaActuatorErr q₁' q₂' h₂ M D ≤ nomaActuatorErr q₁ q₂ h₂ M D := by
      rcases eq_or_lt_of_le hlam_ge with hlam_eq | hlam_gt
      · simp [q₁', q₂', ← hlam_eq]
      · rw [nomaActuatorErr_apply, nomaActuatorErr_apply]
        exact (strictAntiOn_fblErr_snr hM_pos hD.le (div_pos (mul_pos hq₂_pos hh₂) (by positivity))
          (div_pos (mul_pos (mul_pos hlam_pos hq₂_pos) hh₂) (by positivity))
          (scale_sinr_strict_lt hq₂_pos hq₁_pos hh₂ hlam_gt)).le
    have hpLb_lt_q' := noma_p1_exact_lower_bound_lt (h₂ := h₂) hh₁ hD hM hε1
      ⟨hq₁'_pos, hq₁₂', havg_q', hE_q'.le⟩
    obtain ⟨r, hpLb_lt_r, hr_le_q', hr_eq⟩ := exists_budget_avgRobotErr_eq_of_le hh₁ hD hM hε0
      hε1 hpLb_lt_q' hq₁'_ub (hq₂'_eq ▸ havg_q')
    have hp₁_le_q₁' : p₁ ≤ q₁' := (hmin_root r hpLb_lt_r (hr_le_q'.trans hq₁'_ub) hr_eq).trans
      hr_le_q'
    have hobj_le : nomaActuatorErr p₁ p₂ h₂ M D ≤ nomaActuatorErr q₁' q₂' h₂ M D := by
      rcases eq_or_lt_of_le hp₁_le_q₁' with heq | hlt
      · rw [hp₂_eq, hq₂'_eq, heq]
      · rw [hp₂_eq, hq₂'_eq]
        have hq₁'_lt_tot : q₁' < E_tot / (M : ℝ) := by
          have hq₂'_pos : 0 < q₂' := lt_of_lt_of_le hq₁'_pos hq₁₂'
          rw [lt_div_iff₀ hM_pos]; nlinarith [mul_pos hM_pos hq₂'_pos]
        exact (strictMonoOn_nomaActuatorErr_budget hh₂ hM_pos hD.le
          ⟨hp₁_pos, lt_trans hlt hq₁'_lt_tot⟩ ⟨hq₁'_pos, hq₁'_lt_tot⟩ hlt).le
    exact hobj_le.trans hobj_q'

end Papers.arxiv_1911_13050

end

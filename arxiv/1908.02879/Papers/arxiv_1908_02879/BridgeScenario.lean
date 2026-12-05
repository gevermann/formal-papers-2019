module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Jafarzadeh, Cody Fleming, "Learning
   Model Predictive Control for Connected Autonomous Vehicles", arXiv:1908.02879v1,
   https://arxiv.org/abs/1908.02879. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.ZeroOrderHold
public import Papers.arxiv_1908_02879.ShortRangeLMPC
public import Papers.arxiv_1908_02879.UncertainChannel

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge Overpass Scenario and Discrepancy Counterexamples

Formalization under standard Lean axioms of the bridge overpass car-following scenario from
Section V (`example.tex`, compiled lines 1–57, Table I) together with compiling counterexamples on
genuine carriers for the two statement discrepancies in Hassan Jafarzadeh and Cody Fleming,
*Learning Model Predictive Control for Connected Autonomous Vehicles* (`arXiv:1908.02879v1`):

1. **Point-mass kinematics and ZOH discretization (`pointMassA`, `pointMassB`,
   `zohStateMat_pointMassA`, `zohInputMat_pointMass`, `pointMassStep`, `pointMassStep_eq_zoh`,
   `pointMassStep_eq_continuous_ode`, `stateRollout_pointMassStep_const`)**:
   nilpotent double-integrator matrices (`pointMassA * pointMassA = 0`), closed-form matrix
   exponential $\Phi(dt) = \begin{bmatrix} 1 & dt \\ 0 & 1 \end{bmatrix}$ and Duhamel input
   matrix $B_d(dt) = \begin{bmatrix} dt^2 / 2 \\ dt \end{bmatrix}$, discrete transition
   `pointMassStep`, and closed-form constant-input trajectory rollout.
2. **Table I parameters and bridge dropout zone (`BridgeParameters`, `bridgeTableParams`,
   `bridgeDeadZone`, `bothInBridgeDeadZone`)**:
   scenario parameters ($\underline{u} = -6$, $\overline{u} = 6$, $N = 70$, $\nu = 60$, $dt = 1/5$,
   $v_{\ell}^{ss} = 30$, $v_{f,0} = 35$, $\Omega_d = [435, 480]$), braking velocity-matching
   kinematics (`bridge_braking_velocity_match`: $30.2\ \mathrm{m/s}$ at step 4,
   $29 < 30\ \mathrm{m/s}$ at step 5, and $30\ \mathrm{m/s}$ at $t = 5/6\ \mathrm{s}$ with
   relative closing distance $25/12\ \mathrm{m}$), and simultaneous dead-zone exclusion for headway
   $> 45\ \mathrm{m}$ (`bridge_deadZone_disjoint_of_headway_gt`).
3. **Safe non-dead-zone policy and joint CAV-MPC / SR-LMPC instantiation (`bridgeSafeControl`,
   `bridge_safe_nonDeadZone_policy`, `bridge_unbraked_enters_bothDeadZone`, `bridgeCavMpcSpec`,
   `bridgeSrLmpcSpec`, `bridge_cavMpc_and_srLmpc_witness`)**:
   input-saturated policy on $N = 70$ maintaining headway $> 45\ \mathrm{m}$, zero simultaneous
   dead-zone dropouts, and $\mathrm{TTC} \ge 1\ \mathrm{s}$ across all 71 steps (contrasted with
   an unbraked follower entering $[435, 480]$ simultaneously with the leader at step $65$), plus
   joint feasibility of `CavMpcSpec 2 1 1 70` and `SrLmpcSpec 2 1 1 70 60 1`.
4. **Statement discrepancy counterexamples on genuine carriers
   (`erratum_upperTriComp_counterexample`, `isBinarySimplexSelector_iff_diag_complementarity`,
   `erratum_commCostToGo_counterexample`)**:
   compiling witnesses for the upper-triangular complementarity over-constraint in Section IV-C,
   Eq. (34f) and the discount-exponent discrepancy in Section IV-B, Eq. (31).

## Main declarations

- `pointMassA`, `pointMassB`, `pointMassA_sq`, `zohStateMat_pointMassA`, `zohInputMat_pointMass`,
  `pointMassStep`, `pointMassStep_eq_zoh`, `pointMassStep_eq_continuous_ode`, `pointMassPos`,
  `pointMassVel`, `stateRollout_pointMassStep_const`.
- `BridgeParameters`, `bridgeTableParams`, `bridgeDeadZone`, `bothInBridgeDeadZone`,
  `bridge_braking_velocity_match`, `bridge_deadZone_disjoint_of_headway_gt`.
- `bridgeSafeControl`, `bridgeFollowTraj`, `bridgeLeadTraj`, `bridge_safe_nonDeadZone_policy`,
  `bridge_unbraked_enters_bothDeadZone`, `bridgeCavMpcSpec`, `bridgeSrLmpcSpec`,
  `bridge_cavMpc_and_srLmpc_witness`.
- `erratum_upperTriComp_counterexample`, `isBinarySimplexSelector_iff_diag_complementarity`,
  `erratum_commCostToGo_counterexample`.

## Source correspondence

- **Point-mass kinematics (`example.tex`, line 7)**: `pointMassA`, `pointMassB`,
  `zohStateMat_pointMassA`, `zohInputMat_pointMass`, `pointMassStep`, `pointMassStep_eq_zoh`,
  `pointMassStep_eq_continuous_ode`, `pointMassPos`, `pointMassVel`.
- **Table I (`example.tex`, lines 11–24)**: `BridgeParameters`, `bridgeTableParams`.
- **Bridge dead zone and scenario (`example.tex`, lines 3–5, 28–57)**: `bridgeDeadZone`,
  `bothInBridgeDeadZone`, `bridge_braking_velocity_match`, `bridge_deadZone_disjoint_of_headway_gt`,
  `bridgeSafeControl`, `bridge_safe_nonDeadZone_policy`, `bridge_unbraked_enters_bothDeadZone`,
  `bridgeCavMpcSpec`, `bridgeSrLmpcSpec`, `bridge_cavMpc_and_srLmpc_witness`.

## Formalization notes

- **Upper-triangular complementarity (Section IV-C, Eq. (34f), `lmpc_cavs.tex`, line 265)**:
  The printed NLP replaces $\zeta_i^\ell(\eta) \in \{0, 1\}$ by
  $\zeta_i^\ell(\eta)(1 - \zeta_i^\ell(\eta')) = 0$ ($\eta' \ge \eta$) with
  $0 \le \zeta_i^\ell(\eta) \le 1$ (Eq. (34g)) and $\sum_{\ell, \eta} \zeta_i^\ell(\eta) = 1$
  (Eq. (34e)). When a feasible MINLP solution selects $\eta < N$ ($\zeta_i^\ell(\eta) = 1$,
  $\zeta_i^\ell(N) = 0$), $(\eta, N)$ yields $\zeta_i^\ell(\eta)(1 - \zeta_i^\ell(N)) = 1 \ne 0$
  (`erratum_upperTriComp_counterexample`); restricting to $\eta' = \eta$ restores equivalence
  (`isBinarySimplexSelector_iff_diag_complementarity`).
- **Backward cost-to-go exponent (Section IV-B, Eq. (31), `lmpc_cavs.tex`, line 222)**:
  The printed recurrence uses $\alpha^{j - k}$ instead of $\alpha^{j - k - 1}$ for
  $j \in \{k + 1, \dots, t + N\}$. For $N = 1$, $\alpha = 1/2$, $\omega = [1, 1]$
  ($\mathrm{PDR} = 1$), and $z = [0, 0]$ at $k = 0$, `commCostToGoSum` and `commCostToGoCorr` equal
  $3/2$, while `commCostToGoPrinted` equals $7/4 \ne 3/2$ (`erratum_commCostToGo_counterexample`).
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_1908_02879

/-! ### 1. Point-Mass Longitudinal Vehicle Kinematics and Zero-Order Hold Discretization -/

section PointMassKinematics

/-- Continuous-time longitudinal point-mass state matrix $A = \begin{bmatrix} 0 & 1 \\ 0 & 0
\end{bmatrix}$ mapping $(p, v)$ to $(\dot{p}, \dot{v})$. -/
def pointMassA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional expression for `pointMassA`. -/
theorem pointMassA_def :
    pointMassA = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `pointMassA`. -/
@[simp, grind =]
lemma pointMassA_apply (i j : Fin 2) :
    pointMassA i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- Continuous-time longitudinal point-mass input matrix $B = \begin{bmatrix} 0 \\ 1
\end{bmatrix}$ mapping scalar acceleration $u$ to $(\dot{p}, \dot{v})$. -/
def pointMassB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Definitional expression for `pointMassB`. -/
theorem pointMassB_def :
    pointMassB = Matrix.of fun i _ ↦ if i = 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `pointMassB`. -/
@[simp, grind =]
lemma pointMassB_apply (i : Fin 2) (j : Fin 1) :
    pointMassB i j = if i = 1 then 1 else 0 := rfl

/-- Nilpotency of `pointMassA`: $A^2 = 0$. -/
@[simp]
theorem pointMassA_sq : pointMassA * pointMassA = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma smul_pointMassA_pow_of_two_le (dt : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (dt • pointMassA) ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_add, pow_two]
  have hsq : (dt • pointMassA) * (dt • pointMassA) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, pointMassA_sq, smul_zero, smul_zero]
  rw [hsq, mul_zero]

/-- Exact closed-form state-transition matrix $\Phi(dt) = \exp(dt \cdot A) = \begin{bmatrix}
1 & dt \\ 0 & 1 \end{bmatrix}$ for the longitudinal point-mass system. -/
theorem zohStateMat_pointMassA (dt : ℝ) :
    Dynamics.zohStateMat pointMassA dt =
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then dt else 0 := by
  rw [Dynamics.zohStateMat_def, NormedSpace.exp_eq_tsum ℝ]; dsimp only
  have hfinite :
      (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (dt • pointMassA) ^ k) =
        ∑ k ∈ Finset.range 2, ((k.factorial : ℝ)⁻¹) • (dt • pointMassA) ^ k :=
    tsum_eq_sum fun k hk ↦ by
      rw [smul_pointMassA_pow_of_two_le dt (not_lt.mp (Finset.mem_range.not.mp hk)), smul_zero]
  rw [hfinite, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
    Nat.factorial_one, pow_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Entrywise evaluation of `Dynamics.zohStateMat pointMassA dt`. -/
@[simp, grind =]
lemma zohStateMat_pointMassA_apply (dt : ℝ) (i j : Fin 2) :
    Dynamics.zohStateMat pointMassA dt i j =
      if i = j then 1 else if i = 0 ∧ j = 1 then dt else 0 := by
  rw [zohStateMat_pointMassA, Matrix.of_apply]

/-- Exact closed-form zero-order hold input matrix
$B_d(dt) = \begin{bmatrix} dt^2 / 2 \\ dt \end{bmatrix}$ for the longitudinal point-mass
system. -/
theorem zohInputMat_pointMass (dt : ℝ) :
    Dynamics.zohInputMat pointMassA pointMassB dt =
      Matrix.of fun i _ ↦ if i = 0 then dt ^ 2 / 2 else dt := by
  open scoped Matrix.Norms.L2Operator in
  rw [Dynamics.zohInputMat_eq_integral_exp_mul]
  have hint : IntervalIntegrable (fun τ : ℝ ↦ NormedSpace.exp (τ • pointMassA)) volume 0 dt :=
    (Dynamics.continuous_zohStateMat pointMassA).intervalIntegrable 0 dt
  have hcol1 : ∀ i : Fin 2, (∫ τ in (0 : ℝ)..dt, NormedSpace.exp (τ • pointMassA)) i 1 =
      if i = 0 then dt ^ 2 / 2 else dt := fun i ↦ by
    let ev : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      (Matrix.entryLinearMap ℝ ℝ i (1 : Fin 2)).toContinuousLinearMap
    change ev (∫ τ in (0 : ℝ)..dt, NormedSpace.exp (τ • pointMassA)) = _
    rw [← ev.intervalIntegral_comp_comm hint]
    fin_cases i <;> dsimp
    · have hcongr : (∫ τ in (0 : ℝ)..dt, ev (NormedSpace.exp (τ • pointMassA))) =
          ∫ τ in (0 : ℝ)..dt, τ := intervalIntegral.integral_congr fun τ _ ↦ by
        change (Dynamics.zohStateMat pointMassA τ) 0 1 = τ; simp
      have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) dt, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) τ τ :=
        fun τ _ ↦ (((hasDerivAt_id τ).pow 2).div_const 2).congr_deriv (by simp)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuous_id.intervalIntegrable 0 dt)]
      ring
    · have hcongr : (∫ τ in (0 : ℝ)..dt, ev (NormedSpace.exp (τ • pointMassA))) =
          ∫ _ in (0 : ℝ)..dt, (1 : ℝ) := intervalIntegral.integral_congr fun τ _ ↦ by
        change (Dynamics.zohStateMat pointMassA τ) 1 1 = 1; simp
      rw [hcongr]; simp
  ext i j; fin_cases j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [pointMassB_apply, Fin.isValue, Fin.zero_eta, Fin.reduceEq, ↓reduceIte, mul_zero,
    mul_one, zero_add, Matrix.of_apply]
  exact hcol1 i

/-- Entrywise evaluation of `Dynamics.zohInputMat pointMassA pointMassB dt`. -/
@[simp, grind =]
lemma zohInputMat_pointMass_apply (dt : ℝ) (i : Fin 2) (j : Fin 1) :
    Dynamics.zohInputMat pointMassA pointMassB dt i j = if i = 0 then dt ^ 2 / 2 else dt := by
  rw [zohInputMat_pointMass, Matrix.of_apply]

/-- Discrete-time zero-order hold transition map for the point-mass longitudinal vehicle model
over sampling step `dt`: $(p, v) \mapsto (p + dt \cdot v + \frac{dt^2}{2} u, v + dt \cdot u)$. -/
noncomputable def pointMassStep (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + dt * x 1 + (dt ^ 2 / 2) * u 0, x 1 + dt * u 0]

/-- Definitional expression for `pointMassStep`. -/
theorem pointMassStep_def (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    pointMassStep dt x u =
      WithLp.toLp 2 ![x 0 + dt * x 1 + (dt ^ 2 / 2) * u 0, x 1 + dt * u 0] := rfl

/-- Position coordinate of `pointMassStep dt x u`. -/
@[simp, grind =]
lemma pointMassStep_zero (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    pointMassStep dt x u 0 = x 0 + dt * x 1 + (dt ^ 2 / 2) * u 0 := rfl

/-- Velocity coordinate of `pointMassStep dt x u`. -/
@[simp, grind =]
lemma pointMassStep_one (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    pointMassStep dt x u 1 = x 1 + dt * u 0 := rfl

/-- Exact equivalence between `pointMassStep dt` and zero-order hold matrix discretization
$(\Phi(dt), B_d(dt))$ of the continuous-time point-mass system `(pointMassA, pointMassB)`. -/
theorem pointMassStep_eq_zoh (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    pointMassStep dt x u =
      WithLp.toLp 2 (Dynamics.zohStateMat pointMassA dt *ᵥ x.ofLp +
        Dynamics.zohInputMat pointMassA pointMassB dt *ᵥ u.ofLp) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Continuous-time variation-of-constants bridge: any continuous trajectory on $[t_0, t_0 + dt]$
($0 \le dt$) satisfying $\dot{x}(t) = A x(t) + B u$ on $(t_0, t_0 + dt)$ agrees at $t_0 + dt$
with `pointMassStep dt` applied to its initial state and constant input $u$. -/
theorem pointMassStep_eq_continuous_ode {x : ℝ → Fin 2 → ℝ} {u : Fin 1 → ℝ} {t₀ dt : ℝ}
    (hdt : 0 ≤ dt) (hx : ContinuousOn x (Set.Icc t₀ (t₀ + dt)))
    (hderiv : ∀ t ∈ Set.Ioo t₀ (t₀ + dt),
      HasDerivAt x (pointMassA *ᵥ x t + pointMassB *ᵥ u) t) :
    WithLp.toLp 2 (x (t₀ + dt)) =
      pointMassStep dt (WithLp.toLp 2 (x t₀)) (WithLp.toLp 2 u) := by
  have hzoh := Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_of_hasDerivAt
    (le_add_of_nonneg_right hdt) hx hderiv
  rw [add_sub_cancel_left] at hzoh; rw [pointMassStep_eq_zoh]; congr 1

/-- Longitudinal position readout $p \in \mathbb{R}^1$ from 2-dimensional point-mass state
$(p, v)$. -/
def pointMassPos (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x 0]

/-- Definitional expression for `pointMassPos`. -/
theorem pointMassPos_def (x : EuclideanSpace ℝ (Fin 2)) :
    pointMassPos x = WithLp.toLp 2 ![x 0] := rfl

/-- Coordinate evaluation of `pointMassPos`. -/
@[simp, grind =]
lemma pointMassPos_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    pointMassPos x i = x 0 := by fin_cases i; rfl

/-- Longitudinal velocity readout $v \in \mathbb{R}$ from 2-dimensional point-mass state
$(p, v)$. -/
def pointMassVel (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1

/-- Definitional expression for `pointMassVel`. -/
theorem pointMassVel_def (x : EuclideanSpace ℝ (Fin 2)) : pointMassVel x = x 1 := rfl

/-- Evaluation of `pointMassVel`. -/
@[simp, grind =]
lemma pointMassVel_apply (x : EuclideanSpace ℝ (Fin 2)) : pointMassVel x = x 1 := rfl

/-- Closed-form multi-step rollout of `pointMassStep dt` under constant acceleration input `u₀`. -/
theorem stateRollout_pointMassStep_const (dt p₀ v₀ u₀ : ℝ) (k : ℕ) :
    Dynamics.stateRollout (fun _ ↦ pointMassStep dt)
      (WithLp.toLp 2 ![p₀, v₀]) (fun _ ↦ WithLp.toLp 2 ![u₀]) k =
      WithLp.toLp 2 ![p₀ + (k : ℝ) * dt * v₀ + ((k : ℝ) * dt) ^ 2 / 2 * u₀,
        v₀ + (k : ℝ) * dt * u₀] := by
  induction k with
  | zero => ext i; fin_cases i <;> simp
  | succ k ih => rw [Dynamics.stateRollout_succ, ih]; ext i; fin_cases i <;> (simp; ring)

end PointMassKinematics

/-! ### 2. Table I Scenario Parameters and Bridge Communication Dropout Zone -/

section BridgeParametersAndDeadZone

/-- Scenario and vehicle model parameter bundle for the bridge overpass car-following problem. -/
@[ext]
structure BridgeParameters where
  /-- Lower control acceleration bound $\underline{u}$ ($\mathrm{m/s}^2$). -/
  uMin : ℝ
  /-- Upper control acceleration bound $\overline{u}$ ($\mathrm{m/s}^2$). -/
  uMax : ℝ
  /-- Outer-loop MPC prediction horizon $N$. -/
  horizonN : ℕ
  /-- Short-range LMPC prediction horizon $\nu$. -/
  shortHorizonNu : ℕ
  /-- Discretization sampling interval $dt$ ($\mathrm{s}$). -/
  dt : ℝ
  /-- Constant steady-state lead vehicle velocity $v_{\ell}^{ss}$ ($\mathrm{m/s}$). -/
  vLeadSS : ℝ
  /-- Initial follower vehicle velocity $v_{f,0}$ ($\mathrm{m/s}$). -/
  vFollowInit : ℝ
  /-- Lower longitudinal coordinate of the bridge communication dropout zone ($\mathrm{m}$). -/
  deadZoneLo : ℝ
  /-- Upper longitudinal coordinate of the bridge communication dropout zone ($\mathrm{m}$). -/
  deadZoneHi : ℝ

/-- Exact scenario and model parameters for the bridge overpass leader-follower problem. -/
noncomputable def bridgeTableParams : BridgeParameters where
  uMin := -6; uMax := 6; horizonN := 70; shortHorizonNu := 60; dt := 1 / 5
  vLeadSS := 30; vFollowInit := 35; deadZoneLo := 435; deadZoneHi := 480

/-- Definitional unfolding of `bridgeTableParams`. -/
theorem bridgeTableParams_def :
    bridgeTableParams =
      { uMin := -6, uMax := 6, horizonN := 70, shortHorizonNu := 60, dt := 1 / 5,
        vLeadSS := 30, vFollowInit := 35, deadZoneLo := 435, deadZoneHi := 480 } := rfl

@[simp] lemma bridgeTableParams_uMin : bridgeTableParams.uMin = -6 := rfl
@[simp] lemma bridgeTableParams_uMax : bridgeTableParams.uMax = 6 := rfl
@[simp] lemma bridgeTableParams_horizonN : bridgeTableParams.horizonN = 70 := rfl
@[simp] lemma bridgeTableParams_shortHorizonNu : bridgeTableParams.shortHorizonNu = 60 := rfl
@[simp] lemma bridgeTableParams_dt : bridgeTableParams.dt = 1 / 5 := rfl
@[simp] lemma bridgeTableParams_vLeadSS : bridgeTableParams.vLeadSS = 30 := rfl
@[simp] lemma bridgeTableParams_vFollowInit : bridgeTableParams.vFollowInit = 35 := rfl
@[simp] lemma bridgeTableParams_deadZoneLo : bridgeTableParams.deadZoneLo = 435 := rfl
@[simp] lemma bridgeTableParams_deadZoneHi : bridgeTableParams.deadZoneHi = 480 := rfl

/-- Bridge overpass communication dropout zone $\Omega_d = \{x \in \mathbb{R}^2 \mid
435 \le x_0 \le 480\}$ where multi-path interference degrades V2V communication. -/
def bridgeDeadZone : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | bridgeTableParams.deadZoneLo ≤ x 0 ∧ x 0 ≤ bridgeTableParams.deadZoneHi}

/-- Definitional expression for `bridgeDeadZone`. -/
theorem bridgeDeadZone_def :
    bridgeDeadZone =
      {x : EuclideanSpace ℝ (Fin 2) |
        bridgeTableParams.deadZoneLo ≤ x 0 ∧ x 0 ≤ bridgeTableParams.deadZoneHi} := rfl

/-- Membership characterization for `bridgeDeadZone`. -/
@[simp, grind =]
lemma mem_bridgeDeadZone_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ bridgeDeadZone ↔ 435 ≤ x 0 ∧ x 0 ≤ 480 := Iff.rfl

/-- Simultaneous bridge dead-zone occupancy predicate: both leader and follower vehicle positions
lie in $\Omega_d = [435, 480]$ at the same instant, causing V2V packet dropout. -/
def bothInBridgeDeadZone (xLead xFollow : EuclideanSpace ℝ (Fin 2)) : Prop :=
  xLead ∈ bridgeDeadZone ∧ xFollow ∈ bridgeDeadZone

/-- Definitional expression for `bothInBridgeDeadZone`. -/
theorem bothInBridgeDeadZone_def (xLead xFollow : EuclideanSpace ℝ (Fin 2)) :
    bothInBridgeDeadZone xLead xFollow = (xLead ∈ bridgeDeadZone ∧ xFollow ∈ bridgeDeadZone) :=
  rfl

/-- Coordinate characterization for `bothInBridgeDeadZone`. -/
@[simp, grind =]
lemma bothInBridgeDeadZone_iff (xLead xFollow : EuclideanSpace ℝ (Fin 2)) :
    bothInBridgeDeadZone xLead xFollow ↔
      (435 ≤ xLead 0 ∧ xLead 0 ≤ 480) ∧ (435 ≤ xFollow 0 ∧ xFollow 0 ≤ 480) := Iff.rfl

/-- Simultaneous dead-zone exclusion: because the bridge dropout zone $[435, 480]$ has length
$45\ \mathrm{m}$, any longitudinal headway `45 < xLead 0 - xFollow 0` prevents both vehicles from
occupying `bridgeDeadZone` at the same time. -/
theorem bridge_deadZone_disjoint_of_headway_gt
    {xLead xFollow : EuclideanSpace ℝ (Fin 2)} (hgap : 45 < xLead 0 - xFollow 0) :
    ¬ bothInBridgeDeadZone xLead xFollow := by
  rw [bothInBridgeDeadZone_iff]; rintro ⟨⟨_, hLhi⟩, ⟨hFlo, _⟩⟩; linarith

/-- Braking velocity-matching kinematics under maximum deceleration $u_{\min} = -6\ \mathrm{m/s}^2$
and sample step $dt = 1/5\ \mathrm{s}$ from initial follower speed $v_{f,0} = 35\ \mathrm{m/s}$
against steady leader speed $v_{\ell}^{ss} = 30\ \mathrm{m/s}$:
1. After 4 discrete steps ($0.8\ \mathrm{s}$), follower speed is $151/5 = 30.2 > 30\ \mathrm{m/s}$.
2. After 5 discrete steps ($1.0\ \mathrm{s}$), follower speed is $29 < 30\ \mathrm{m/s}$.
3. In continuous time, the point-mass ODE trajectory matches $v_{\ell}^{ss} = 30\ \mathrm{m/s}$ at
   $t = 5/6\ \mathrm{s}$ with relative closing distance $25/12\ \mathrm{m}$ and coincides with
   the discrete zero-order hold rollout at steps 4 and 5. -/
theorem bridge_braking_velocity_match (pFollowInit pLeadInit : ℝ) :
    let xFollowDisc : ℕ → EuclideanSpace ℝ (Fin 2) :=
      Dynamics.stateRollout (fun _ ↦ pointMassStep bridgeTableParams.dt)
        (WithLp.toLp 2 ![pFollowInit, bridgeTableParams.vFollowInit])
        (fun _ ↦ WithLp.toLp 2 ![bridgeTableParams.uMin])
    let xFollowCont : ℝ → Fin 2 → ℝ := fun t ↦
      ![pFollowInit + bridgeTableParams.vFollowInit * t + bridgeTableParams.uMin * t ^ 2 / 2,
        bridgeTableParams.vFollowInit + bridgeTableParams.uMin * t]
    let xLeadCont : ℝ → Fin 2 → ℝ := fun t ↦
      ![pLeadInit + bridgeTableParams.vLeadSS * t, bridgeTableParams.vLeadSS]
    (pointMassVel (xFollowDisc 4) = 151 / 5 ∧
      bridgeTableParams.vLeadSS < pointMassVel (xFollowDisc 4)) ∧
    (pointMassVel (xFollowDisc 5) = 29 ∧
      pointMassVel (xFollowDisc 5) < bridgeTableParams.vLeadSS) ∧
    (∀ t : ℝ,
      HasDerivAt xFollowCont (pointMassA *ᵥ xFollowCont t +
        pointMassB *ᵥ ![bridgeTableParams.uMin]) t) ∧
    xFollowCont (5 / 6) 1 = bridgeTableParams.vLeadSS ∧
    (xLeadCont 0 0 - xFollowCont 0 0) -
      (xLeadCont (5 / 6) 0 - xFollowCont (5 / 6) 0) = 25 / 12 ∧
    WithLp.toLp 2 (xFollowCont (4 * bridgeTableParams.dt)) = xFollowDisc 4 ∧
    WithLp.toLp 2 (xFollowCont (5 * bridgeTableParams.dt)) = xFollowDisc 5 := by
  intro xFollowDisc xFollowCont xLeadCont
  have hdisc4 : xFollowDisc 4 = WithLp.toLp 2 ![pFollowInit + 652 / 25, 151 / 5] := by
    dsimp only [xFollowDisc]; rw [stateRollout_pointMassStep_const]
    ext i; fin_cases i <;> (simp; ring)
  have hdisc5 : xFollowDisc 5 = WithLp.toLp 2 ![pFollowInit + 32, 29] := by
    dsimp only [xFollowDisc]; rw [stateRollout_pointMassStep_const]
    ext i; fin_cases i <;> (simp; ring)
  have hderiv :
      ∀ t : ℝ,
        HasDerivAt xFollowCont
          (pointMassA *ᵥ xFollowCont t + pointMassB *ᵥ ![bridgeTableParams.uMin]) t := by
    intro t; rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp
    · rw [show (fun s : ℝ ↦ xFollowCont s 0) =
          fun s : ℝ ↦ pFollowInit + 35 * s + (-6) * s ^ 2 / 2 from
        funext fun s ↦ by simp [xFollowCont]]
      refine (((hasDerivAt_const t pFollowInit).add ((hasDerivAt_id t).const_mul 35)).add
        ((((hasDerivAt_id t).pow 2).const_mul (-6 : ℝ)).div_const 2)).congr_deriv ?_
      simp [Matrix.mulVec, dotProduct, xFollowCont]; ring
    · rw [show (fun s : ℝ ↦ xFollowCont s 1) = fun s : ℝ ↦ 35 + (-6) * s from
        funext fun s ↦ by simp [xFollowCont]]
      refine ((hasDerivAt_const t (35 : ℝ)).add
        ((hasDerivAt_id t).const_mul (-6 : ℝ))).congr_deriv ?_
      simp [Matrix.mulVec, dotProduct]
  refine ⟨⟨by rw [hdisc4]; simp, by rw [hdisc4]; simp; norm_num⟩,
    ⟨by rw [hdisc5]; simp, by rw [hdisc5]; simp; norm_num⟩, hderiv,
    by dsimp only [xFollowCont]; simp; norm_num,
    by dsimp only [xLeadCont, xFollowCont]; simp; ring, ?_, ?_⟩
  · rw [hdisc4]; ext i; fin_cases i <;> dsimp only [xFollowCont] <;> simp
    · ring
    · norm_num
  · rw [hdisc5]; ext i; fin_cases i <;> dsimp only [xFollowCont] <;> simp
    · ring
    · norm_num

end BridgeParametersAndDeadZone

/-! ### 3. Safe Non-Dead-Zone Policy and Joint CAV-MPC / SR-LMPC Instantiation -/

section BridgePolicyAndWitness

/-- Explicit input-saturated control sequence over horizon $N = 70$ (`Fin 71`) applying maximum
deceleration $u_{\min} = -6\ \mathrm{m/s}^2$ for the first 5 steps ($1.0\ \mathrm{s}$) and zero
acceleration thereafter. -/
noncomputable def bridgeSafeControl (k : Fin 71) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![if k.1 < 5 then bridgeTableParams.uMin else 0]

/-- Definitional expression for `bridgeSafeControl`. -/
theorem bridgeSafeControl_def (k : Fin 71) :
    bridgeSafeControl k =
      WithLp.toLp 2 ![if k.1 < 5 then bridgeTableParams.uMin else 0] := rfl

/-- Coordinate evaluation of `bridgeSafeControl`. -/
@[simp, grind =]
lemma bridgeSafeControl_apply (k : Fin 71) (i : Fin 1) :
    bridgeSafeControl k i = if k.1 < 5 then -6 else 0 := by
  fin_cases i; rfl

/-- Follower vehicle trajectory over horizon $N = 70$ (`Fin 71`) rolled out from $(0, 35)$ under
`pointMassStep bridgeTableParams.dt` and `bridgeSafeControl`. -/
noncomputable def bridgeFollowTraj (k : Fin 71) : EuclideanSpace ℝ (Fin 2) :=
  Dynamics.stateRollout (fun _ ↦ pointMassStep bridgeTableParams.dt)
    (WithLp.toLp 2 ![0, bridgeTableParams.vFollowInit])
    (fun j ↦ if h : j < 71 then bridgeSafeControl ⟨j, h⟩ else 0) k.val

/-- Definitional expression for `bridgeFollowTraj`. -/
theorem bridgeFollowTraj_def (k : Fin 71) :
    bridgeFollowTraj k =
      Dynamics.stateRollout (fun _ ↦ pointMassStep bridgeTableParams.dt)
        (WithLp.toLp 2 ![0, bridgeTableParams.vFollowInit])
        (fun j ↦ if h : j < 71 then bridgeSafeControl ⟨j, h⟩ else 0) k.val := rfl

/-- Lead vehicle trajectory over horizon $N = 70$ (`Fin 71`) cruising at constant velocity
$v_{\ell}^{ss} = 30\ \mathrm{m/s}$ from initial position $50\ \mathrm{m}$. -/
noncomputable def bridgeLeadTraj (k : Fin 71) : EuclideanSpace ℝ (Fin 2) :=
  Dynamics.stateRollout (fun _ ↦ pointMassStep bridgeTableParams.dt)
    (WithLp.toLp 2 ![50, bridgeTableParams.vLeadSS])
    (fun _ ↦ WithLp.toLp 2 ![0]) k.val

/-- Definitional expression for `bridgeLeadTraj`. -/
theorem bridgeLeadTraj_def (k : Fin 71) :
    bridgeLeadTraj k =
      Dynamics.stateRollout (fun _ ↦ pointMassStep bridgeTableParams.dt)
        (WithLp.toLp 2 ![50, bridgeTableParams.vLeadSS])
        (fun _ ↦ WithLp.toLp 2 ![0]) k.val := rfl

private lemma bridgeLeadTraj_eq (k : Fin 71) :
    bridgeLeadTraj k = WithLp.toLp 2 ![50 + 6 * (k.1 : ℝ), 30] := by
  rw [bridgeLeadTraj_def, stateRollout_pointMassStep_const]
  ext i; fin_cases i <;> simp; ring

private lemma bridgeFollowTraj_eq_of_le_five {k : Fin 71} (hk : k.1 ≤ 5) :
    bridgeFollowTraj k =
      WithLp.toLp 2
        ![7 * (k.1 : ℝ) - (3 / 25 : ℝ) * (k.1 : ℝ) ^ 2, 35 - (6 / 5 : ℝ) * (k.1 : ℝ)] := by
  rw [bridgeFollowTraj_def]
  have hcongr :
      Dynamics.stateRollout (fun _ ↦ pointMassStep bridgeTableParams.dt)
          (WithLp.toLp 2 ![0, bridgeTableParams.vFollowInit])
          (fun j ↦ if h : j < 71 then bridgeSafeControl ⟨j, h⟩ else 0) k.val =
        Dynamics.stateRollout (fun _ ↦ pointMassStep bridgeTableParams.dt)
          (WithLp.toLp 2 ![0, bridgeTableParams.vFollowInit])
          (fun _ ↦ WithLp.toLp 2 ![bridgeTableParams.uMin]) k.val :=
    Dynamics.stateRollout_congr_control fun j hj ↦ by
      rw [dite_eq_left (lt_of_lt_of_le hj (le_trans hk (by omega)))]
      ext i; simp [lt_of_lt_of_le hj hk]
  rw [hcongr, stateRollout_pointMassStep_const]
  ext i; fin_cases i
  · simp; ring
  · simp; ring

private lemma bridgeFollowTraj_eq_of_five_le {k : Fin 71} (hk : 5 ≤ k.1) :
    bridgeFollowTraj k =
      WithLp.toLp 2 ![32 + (29 / 5 : ℝ) * ((k.1 : ℝ) - 5), 29] := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  have h5_raw :
      Dynamics.stateRollout (fun _ ↦ pointMassStep bridgeTableParams.dt)
        (WithLp.toLp 2 ![0, bridgeTableParams.vFollowInit])
        (fun j ↦ if h : j < 71 then bridgeSafeControl ⟨j, h⟩ else 0) 5 =
        WithLp.toLp 2 ![32, 29] := by
    change bridgeFollowTraj ⟨5, Nat.lt_succ_of_le (by decide)⟩ = _
    rw [bridgeFollowTraj_eq_of_le_five (by decide)]
    ext i; fin_cases i <;> (simp; norm_num)
  rw [bridgeFollowTraj_def, hm, Dynamics.stateRollout_add, h5_raw]
  have hcongr :
      Dynamics.stateRollout (fun _ ↦ pointMassStep bridgeTableParams.dt)
          (WithLp.toLp 2 ![32, 29])
          (fun j ↦ if h : 5 + j < 71 then bridgeSafeControl ⟨5 + j, h⟩ else 0) m =
        Dynamics.stateRollout (fun _ ↦ pointMassStep bridgeTableParams.dt)
          (WithLp.toLp 2 ![32, 29]) (fun _ ↦ WithLp.toLp 2 ![0]) m :=
    Dynamics.stateRollout_congr_control fun j hj ↦ by
      rw [dite_eq_left (by omega : 5 + j < 71)]
      ext i; simp [show ¬ (5 + j < 5) by omega]
  rw [hcongr, stateRollout_pointMassStep_const]
  ext i; fin_cases i
  · simp; ring
  · simp

private lemma bridgeFollowTraj_bounds (k : Fin 71) :
    (0 ≤ bridgeFollowTraj k 0 ∧ bridgeFollowTraj k 0 ≤ 409) ∧
    (29 ≤ bridgeFollowTraj k 1 ∧ bridgeFollowTraj k 1 ≤ bridgeTableParams.vFollowInit) := by
  rcases le_or_gt k.1 5 with hk | hk
  · rw [bridgeFollowTraj_eq_of_le_five hk]
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
    have hk5 : (k.1 : ℝ) ≤ 5 := by exact_mod_cast hk
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      bridgeTableParams_vFollowInit]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [bridgeFollowTraj_eq_of_five_le (Nat.le_of_lt hk)]
    have hk5 : (5 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast (Nat.le_of_lt hk)
    have hk70 : (k.1 : ℝ) ≤ 70 := by exact_mod_cast (Nat.lt_succ_iff.mp k.isLt)
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      bridgeTableParams_vFollowInit]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩

private lemma bridge_ttc_of_le {xEgo xLead : EuclideanSpace ℝ (Fin 2)}
    (h : pointMassVel xEgo - pointMassVel xLead ≤ xLead 0 - xEgo 0) :
    ((1 : ℝ) : WithTop ℝ) ≤ timeToCollision pointMassPos pointMassVel xEgo xLead := by
  rw [timeToCollision_ge_coe_iff_of_nonneg _ _ _ _ zero_le_one, one_mul]
  calc
    pointMassVel xEgo - pointMassVel xLead ≤ xLead 0 - xEgo 0 := h
    _ = -(xEgo 0 - xLead 0) := by ring
    _ ≤ |xEgo 0 - xLead 0| := neg_le_abs _
    _ = ‖(pointMassPos xEgo - pointMassPos xLead) (0 : Fin 1)‖ := by
      simp [pointMassPos, Real.norm_eq_abs]
    _ ≤ ‖pointMassPos xEgo - pointMassPos xLead‖ :=
      PiLp.norm_apply_le (pointMassPos xEgo - pointMassPos xLead) (0 : Fin 1)

/-- Safe non-dead-zone control policy verification on horizon $N = 70$:
from initial follower state $(0, 35)$ and constant-speed leader $(50, 30)$ with $dt = 1/5$,
`bridgeSafeControl` satisfies:
(a) control input box admissibility `InBox` in `[-6, 6]` for all `k : Fin 71`,
(b) strict headway `45 < bridgeLeadTraj k 0 - bridgeFollowTraj k 0` for all `k : Fin 71`,
(c) zero simultaneous dead-zone dropouts `¬ bothInBridgeDeadZone (bridgeLeadTraj k)
    (bridgeFollowTraj k)` for all `k : Fin 71`, and
(d) time-to-collision safety `1 ≤ timeToCollision pointMassPos pointMassVel (bridgeFollowTraj k)
    (bridgeLeadTraj k)` for all `k : Fin 71`. -/
theorem bridge_safe_nonDeadZone_policy :
    bridgeFollowTraj 0 = WithLp.toLp 2 ![0, bridgeTableParams.vFollowInit] ∧
    bridgeLeadTraj 0 = WithLp.toLp 2 ![50, bridgeTableParams.vLeadSS] ∧
    (∀ k : Fin 70,
      bridgeFollowTraj k.succ =
        pointMassStep bridgeTableParams.dt (bridgeFollowTraj k.castSucc)
          (bridgeSafeControl k.castSucc)) ∧
    (∀ k : Fin 70,
      bridgeLeadTraj k.succ =
        pointMassStep bridgeTableParams.dt (bridgeLeadTraj k.castSucc) (WithLp.toLp 2 ![0])) ∧
    (∀ k : Fin 71,
      InBox (WithLp.toLp 2 ![bridgeTableParams.uMin]) (WithLp.toLp 2 ![bridgeTableParams.uMax])
        (bridgeSafeControl k)) ∧
    (∀ k : Fin 71, 45 < bridgeLeadTraj k 0 - bridgeFollowTraj k 0) ∧
    (∀ k : Fin 71, ¬ bothInBridgeDeadZone (bridgeLeadTraj k) (bridgeFollowTraj k)) ∧
    (∀ k : Fin 71,
      ((1 : ℝ) : WithTop ℝ) ≤
        timeToCollision pointMassPos pointMassVel (bridgeFollowTraj k) (bridgeLeadTraj k)) := by
  have hF0 : bridgeFollowTraj 0 = WithLp.toLp 2 ![0, bridgeTableParams.vFollowInit] :=
    (bridgeFollowTraj_eq_of_le_five (by omega)).trans (by ext i; fin_cases i <;> simp)
  have hL0 : bridgeLeadTraj 0 = WithLp.toLp 2 ![50, bridgeTableParams.vLeadSS] :=
    (bridgeLeadTraj_eq 0).trans (by ext i; fin_cases i <;> simp)
  have hFstep :
      ∀ k : Fin 70,
        bridgeFollowTraj k.succ =
          pointMassStep bridgeTableParams.dt (bridgeFollowTraj k.castSucc)
            (bridgeSafeControl k.castSucc) := fun k ↦ by
    rw [bridgeFollowTraj_def, bridgeFollowTraj_def, Fin.val_succ, Dynamics.stateRollout_succ,
      Fin.val_castSucc, dite_eq_left (Nat.lt_succ_of_lt k.isLt)]; rfl
  have hLstep :
      ∀ k : Fin 70,
        bridgeLeadTraj k.succ =
          pointMassStep bridgeTableParams.dt (bridgeLeadTraj k.castSucc)
            (WithLp.toLp 2 ![0]) := fun k ↦ by
    rw [bridgeLeadTraj_def, bridgeLeadTraj_def, Fin.val_succ, Dynamics.stateRollout_succ,
      Fin.val_castSucc]
  have hubox :
      ∀ k : Fin 71,
        InBox (WithLp.toLp 2 ![bridgeTableParams.uMin]) (WithLp.toLp 2 ![bridgeTableParams.uMax])
          (bridgeSafeControl k) := fun k i ↦ by
    fin_cases i
    simp only [bridgeTableParams_uMin, bridgeTableParams_uMax, bridgeSafeControl_apply,
      Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    split_ifs <;> norm_num
  have hgap : ∀ k : Fin 71, 45 < bridgeLeadTraj k 0 - bridgeFollowTraj k 0 := fun k ↦ by
    rw [bridgeLeadTraj_eq]
    rcases le_or_gt k.1 5 with hk | hk
    · rw [bridgeFollowTraj_eq_of_le_five hk]; simp only [Fin.isValue, Matrix.cons_val_zero]
      nlinarith [sq_nonneg ((k.1 : ℝ) - 25 / 6)]
    · rw [bridgeFollowTraj_eq_of_five_le (Nat.le_of_lt hk)]
      simp only [Fin.isValue, Matrix.cons_val_zero]
      have hk_real : (5 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast (Nat.le_of_lt hk)
      linarith
  have hnodz : ∀ k : Fin 71, ¬ bothInBridgeDeadZone (bridgeLeadTraj k) (bridgeFollowTraj k) :=
    fun k ↦ bridge_deadZone_disjoint_of_headway_gt (hgap k)
  have httc :
      ∀ k : Fin 71,
        ((1 : ℝ) : WithTop ℝ) ≤
          timeToCollision pointMassPos pointMassVel (bridgeFollowTraj k) (bridgeLeadTraj k) :=
    fun k ↦ bridge_ttc_of_le <| by
      have hgk := hgap k
      have hv := (bridgeFollowTraj_bounds k).2.2
      have hLvel : pointMassVel (bridgeLeadTraj k) = 30 := by rw [bridgeLeadTraj_eq]; simp
      have hFvel : pointMassVel (bridgeFollowTraj k) ≤ 35 := hv
      linarith
  exact ⟨hF0, hL0, hFstep, hLstep, hubox, hgap, hnodz, httc⟩

/-- Contrast witness showing why anticipatory braking is required: an unbraked follower starting
from $(0, 35)$ with zero control input overtakes the $30\ \mathrm{m/s}$ leader and enters the
bridge dropout zone $[435, 480]$ at step $k = 65$ ($p_f(65) = 455\ \mathrm{m}$) simultaneously
with the leader ($p_{\ell}(65) = 440\ \mathrm{m}$), triggering `bothInBridgeDeadZone`. -/
theorem bridge_unbraked_enters_bothDeadZone :
    let xFollowUnbraked : Fin 71 → EuclideanSpace ℝ (Fin 2) := fun k ↦
      Dynamics.stateRollout (fun _ ↦ pointMassStep bridgeTableParams.dt)
        (WithLp.toLp 2 ![0, bridgeTableParams.vFollowInit])
        (fun _ ↦ WithLp.toLp 2 ![0]) k.val
    bothInBridgeDeadZone (bridgeLeadTraj ⟨65, by omega⟩) (xFollowUnbraked ⟨65, by omega⟩) := by
  intro xFollowUnbraked
  have hL65 : bridgeLeadTraj ⟨65, by omega⟩ = WithLp.toLp 2 ![440, 30] := by
    rw [bridgeLeadTraj_eq]; ext i; fin_cases i <;> simp; norm_num
  have hF65 : xFollowUnbraked ⟨65, by omega⟩ = WithLp.toLp 2 ![455, 35] := by
    dsimp only [xFollowUnbraked]; rw [stateRollout_pointMassStep_const]
    ext i; fin_cases i <;> simp; norm_num
  rw [bothInBridgeDeadZone_iff, hL65, hF65]; norm_num

/-- Full-horizon CAV MPC specification (`N = 70, dt = 1/5`) instantiated on `bridgeTableParams`
with point-mass kinematics, TTC threshold $1\ \mathrm{s}$, state bounds, and input saturation
$[-6, 6]$. -/
noncomputable def bridgeCavMpcSpec : CavMpcSpec 2 1 1 70 where
  step := pointMassStep bridgeTableParams.dt; pos := pointMassPos; vel := pointMassVel
  xInit := WithLp.toLp 2 ![0, bridgeTableParams.vFollowInit]
  xLead := bridgeLeadTraj; xRef := bridgeLeadTraj; P1 := 1; P2 := 1; P3 := 1
  Q := fun x ↦ weightedNormSq 1 (x - bridgeLeadTraj (Fin.last 70))
  ttcMin := fun _ ↦ 1
  xMin := WithLp.toLp 2 ![0, 0]; xMax := WithLp.toLp 2 ![500, bridgeTableParams.vFollowInit]
  uMin := WithLp.toLp 2 ![bridgeTableParams.uMin]; uMax := WithLp.toLp 2 ![bridgeTableParams.uMax]

/-- Historical backward cost-to-go table for `bridgeFollowTraj` over horizon $N = 70$. -/
noncomputable def bridgeHistCostToGo (_ : Fin 1) (η : Fin 71) : ℝ :=
  backwardCostToGo 70
    (fun k : Fin 70 ↦
      weightedNormSq 1 (bridgeFollowTraj k.succ - bridgeLeadTraj k.succ) +
        weightedNormSq 1 (bridgeSafeControl k.castSucc))
    (l1TerminalApprox (bridgeFollowTraj (Fin.last 70)) (bridgeLeadTraj (Fin.last 70))) η

/-- Short-range LMPC specification (`N = 70, nu = 60, L = 1, dt = 1/5`) instantiated on
`bridgeTableParams` at window offset $\tau = 0$. -/
noncomputable def bridgeSrLmpcSpec : SrLmpcSpec 2 1 1 70 60 1 where
  step := pointMassStep bridgeTableParams.dt; pos := pointMassPos; vel := pointMassVel
  xInit := WithLp.toLp 2 ![0, bridgeTableParams.vFollowInit]
  xLead := fun k ↦ bridgeLeadTraj ⟨k.1, by omega⟩
  P1 := 1; P2 := 1; ttcMin := fun _ ↦ 1
  xMin := WithLp.toLp 2 ![0, 0]; xMax := WithLp.toLp 2 ![500, bridgeTableParams.vFollowInit]
  uMin := WithLp.toLp 2 ![bridgeTableParams.uMin]; uMax := WithLp.toLp 2 ![bridgeTableParams.uMax]
  histStates := fun _ ↦ bridgeFollowTraj; histCostToGo := bridgeHistCostToGo

/-- Short-horizon restriction of `bridgeSafeControl` to `Fin 60`. -/
noncomputable def bridgeSrControl (k : Fin 60) : EuclideanSpace ℝ (Fin 1) :=
  bridgeSafeControl ⟨k.1, by omega⟩

/-- Binary terminal selector choosing stored trajectory `ℓ = 0` at step `η = 60` (`Fin 71`). -/
def bridgeSrSelector : Fin 1 → Fin 71 → ℝ :=
  indicatorSelector 0 ⟨60, by omega⟩

private lemma bridgeFollowTraj_inBox (k : Fin 71) :
    InBox (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![500, bridgeTableParams.vFollowInit])
      (bridgeFollowTraj k) := by
  obtain ⟨⟨hp0, hp1⟩, ⟨_, hv1⟩⟩ := bridgeFollowTraj_bounds k
  intro i; fin_cases i <;> dsimp
  · exact ⟨hp0, by linarith⟩
  · exact ⟨by linarith, hv1⟩

private lemma bridge_posSemidef_one {k : ℕ} : (1 : Matrix (Fin k) (Fin k) ℝ).PosSemidef :=
  ⟨Matrix.isHermitian_one, fun x ↦ Finsupp.sum_nonneg fun i _ ↦ Finsupp.sum_nonneg fun j _ ↦ by
    by_cases h : i = j
    · subst h; simp only [Matrix.one_apply_eq, mul_one]; exact mul_self_nonneg _
    · simp only [Matrix.one_apply_ne h, mul_zero, zero_mul, le_rfl]⟩

/-- Joint intended-domain witness on `bridgeTableParams` ($N = 70, \nu = 60, dt = 1/5$):
1. `bridgeSafeControl` is feasible (`IsCavMpcFeasible`) for `bridgeCavMpcSpec`.
2. The rolled-out follower trajectory never enters `bridgeDeadZone` (`IsDeadZoneFree`), and
   `¬ bothInBridgeDeadZone (bridgeLeadTraj k) (horizonStates bridgeCavMpcSpec bridgeSafeControl k)`
   holds for all `k : Fin 71`, even though the leader enters `bridgeDeadZone` at `k = 70`
   ($p_{\ell}(70) = 470 \in [435, 480]$).
3. `cavMpcCost bridgeCavMpcSpec bridgeSafeControl` is nonnegative.
4. `(bridgeSrControl, bridgeSrSelector)` is MINLP-feasible (`IsSrLmpcMinlpFeasible`) for
   `bridgeSrLmpcSpec` with nonnegative `srLmpcMinlpCost`. -/
theorem bridge_cavMpc_and_srLmpc_witness :
    IsCavMpcFeasible bridgeCavMpcSpec bridgeSafeControl ∧
    IsDeadZoneFree (fun _ ↦ bridgeDeadZone)
      (horizonStates bridgeCavMpcSpec bridgeSafeControl) ∧
    (∀ k : Fin 71,
      ¬ bothInBridgeDeadZone (bridgeLeadTraj k)
        (horizonStates bridgeCavMpcSpec bridgeSafeControl k)) ∧
    bridgeLeadTraj (Fin.last 70) ∈ bridgeDeadZone ∧
    0 ≤ cavMpcCost bridgeCavMpcSpec bridgeSafeControl ∧
    IsSrLmpcMinlpFeasible bridgeSrLmpcSpec bridgeSrControl bridgeSrSelector ∧
    0 ≤ srLmpcMinlpCost bridgeSrLmpcSpec bridgeSrControl bridgeSrSelector := by
  obtain ⟨hF0, _, hFstep, _, hubox, _, hnodz, httc⟩ := bridge_safe_nonDeadZone_policy
  have hroll : horizonStates bridgeCavMpcSpec bridgeSafeControl = bridgeFollowTraj :=
    ((eq_horizonStates_iff bridgeCavMpcSpec bridgeSafeControl bridgeFollowTraj).mp
      ⟨hF0, hFstep⟩).symm
  have hsrFeas : IsSrLmpcMinlpFeasible bridgeSrLmpcSpec bridgeSrControl bridgeSrSelector :=
    srLmpc_feasible_at_tau_zero bridgeSrLmpcSpec (by omega : 0 < 1) (by omega : 60 ≤ 70)
      bridgeLeadTraj (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ rfl)
      bridgeFollowTraj (fun k : Fin 70 ↦ bridgeSafeControl k.castSucc)
      hF0 hFstep rfl httc bridgeFollowTraj_inBox (fun k : Fin 70 ↦ hubox k.castSucc)
  refine ⟨?_, ?_, ?_, ?_, ?_, hsrFeas, ?_⟩
  · rw [isCavMpcFeasible_iff, hroll]; exact ⟨httc, bridgeFollowTraj_inBox, hubox⟩
  · rw [isDeadZoneFree_iff, hroll]; intro k; rw [mem_bridgeDeadZone_iff]; rintro ⟨hlo, _⟩
    have hp := (bridgeFollowTraj_bounds k).1.2; linarith
  · rw [hroll]; exact hnodz
  · rw [mem_bridgeDeadZone_iff, bridgeLeadTraj_eq]
    simp only [Fin.val_last, Nat.cast_ofNat, Fin.isValue, Matrix.cons_val_zero]; norm_num
  · exact cavMpcCost_nonneg bridgeCavMpcSpec bridge_posSemidef_one bridge_posSemidef_one
      bridge_posSemidef_one (fun _ ↦ weightedNormSq_nonneg bridge_posSemidef_one _)
      bridgeSafeControl
  · refine srLmpcMinlpCost_nonneg bridgeSrLmpcSpec bridge_posSemidef_one bridge_posSemidef_one
      (fun ℓ η ↦ backwardCostToGo_nonneg 70 _ _ (fun k ↦ add_nonneg
        (weightedNormSq_nonneg bridge_posSemidef_one _)
        (weightedNormSq_nonneg bridge_posSemidef_one _)) (l1TerminalApprox_nonneg _ _) η)
      hsrFeas.2.2.2.2

end BridgePolicyAndWitness

/-! ### 4. Compiling Counterexamples for Statement Discrepancies -/

section SourceErrataCounterexamples

private lemma fin1_forall {P : Fin 1 → Prop} (h0 : P 0) : ∀ k : Fin 1, P k := fun k ↦ by
  fin_cases k; assumption

private lemma fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ k : Fin 2, P k :=
  fun k ↦ by fin_cases k <;> assumption

/-- Concrete 1-dimensional vehicle `SrLmpcSpec 1 1 1 2 1 1` ($L = 1, N = 2, \nu = 1$) with linear
dynamics $x_{k+1} = x_k + u_k$ from $x_0 = 0$ and stored trajectory $x^0 = [0, 1, 2]$. -/
def erratumSrSpec : SrLmpcSpec 1 1 1 2 1 1 where
  step := fun x u ↦ x + u; pos := fun x ↦ x; vel := fun x ↦ x 0
  xInit := WithLp.toLp 2 ![0]; xLead := ![WithLp.toLp 2 ![10], WithLp.toLp 2 ![11]]
  P1 := 1; P2 := 1; ttcMin := fun _ ↦ 1
  xMin := WithLp.toLp 2 ![-10]; xMax := WithLp.toLp 2 ![10]
  uMin := WithLp.toLp 2 ![-2]; uMax := WithLp.toLp 2 ![2]
  histStates := fun _ ↦ ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], WithLp.toLp 2 ![2]]
  histCostToGo := fun _ ↦ ![2, 1, 0]

/-- Counterexample for the printed upper-triangular complementarity constraint in the NLP
reformulation: on `erratumSrSpec` (`SrLmpcSpec 1 1 1 2 1 1`, $x_{k+1} = x_k + u_k$ from $x_0 = 0$
with $x^0 = [0, 1, 2]$), the control sequence `u = ![WithLp.toLp 2 ![1]]` and selector
`zeta = indicatorSelector 0 1` satisfy `IsSrLmpcMinlpFeasible erratumSrSpec u zeta` together with
the unit-box bounds `0 ≤ zeta ℓ η ≤ 1` and simplex sum `∑ ℓ, ∑ η, zeta ℓ η = 1`, yet fail the
upper-triangular complementarity condition
`∀ ℓ (η η' : Fin 3), η ≤ η' → zeta ℓ η * (1 - zeta ℓ η') = 0` at `(ℓ, η, η') = (0, 1, 2)`. -/
theorem erratum_upperTriComp_counterexample :
    let u : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1]]
    let zeta : Fin 1 → Fin 3 → ℝ := indicatorSelector 0 1
    IsSrLmpcMinlpFeasible erratumSrSpec u zeta ∧
    (∀ (ℓ : Fin 1) (η : Fin 3), 0 ≤ zeta ℓ η ∧ zeta ℓ η ≤ 1) ∧
    (∑ ℓ : Fin 1, ∑ η : Fin 3, zeta ℓ η) = 1 ∧
    ¬ (∀ (ℓ : Fin 1) (η η' : Fin 3), η ≤ η' → zeta ℓ η * (1 - zeta ℓ η') = 0) := by
  intro u zeta
  have hx0 : srHorizonStates erratumSrSpec u 0 = WithLp.toLp 2 ![0] := rfl
  have hx1 : srHorizonStates erratumSrSpec u 1 = WithLp.toLp 2 ![1] := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, srHorizonStates_succ]
    change srHorizonStates erratumSrSpec u 0 + u 0 = WithLp.toLp 2 ![1]
    rw [hx0]; ext i; fin_cases i; simp [u]
  have hfeas : IsSrLmpcMinlpFeasible erratumSrSpec u zeta := by
    rw [isSrLmpcMinlpFeasible_indicatorSelector_iff, isSrLmpcDiscreteFeasible_iff]
    refine ⟨fin2_forall ?_ ?_, fin2_forall (fin1_forall ?_) (fin1_forall ?_),
      fin1_forall (fin1_forall ?_), ?_⟩
    · rw [hx0, timeToCollision_of_le erratumSrSpec.pos erratumSrSpec.vel
        (by simp [erratumSrSpec])]; exact le_top
    · rw [hx1, timeToCollision_of_le erratumSrSpec.pos erratumSrSpec.vel
        (by simp [erratumSrSpec])]; exact le_top
    · rw [hx0]; simp [erratumSrSpec]
    · rw [hx1]; simp [erratumSrSpec]; norm_num
    · simp [erratumSrSpec, u]; norm_num
    · rw [show Fin.last 1 = (1 : Fin 2) from rfl, hx1]; rfl
  have hbox : ∀ (ℓ : Fin 1) (η : Fin 3), 0 ≤ zeta ℓ η ∧ zeta ℓ η ≤ 1 := fun ℓ η ↦ by
    rcases hfeas.2.2.2.2.1 ℓ η with h0 | h1 <;> constructor <;> linarith
  have hnot : ¬ (∀ (ℓ : Fin 1) (η η' : Fin 3), η ≤ η' → zeta ℓ η * (1 - zeta ℓ η') = 0) := by
    intro hcomp; have h12 := hcomp 0 1 2 (by decide); dsimp only [zeta] at h12
    rw [indicatorSelector_apply_self 0 1, indicatorSelector_apply_ne (by decide)] at h12
    norm_num at h12
  exact ⟨hfeas, hbox, hfeas.2.2.2.2.2, hnot⟩

/-- Repaired complementarity characterization: restricting complementarity to the diagonal
$\eta' = \eta$ ($\zeta_i^\ell(\eta)(1 - \zeta_i^\ell(\eta)) = 0$) alongside
$0 \le \zeta_i^\ell(\eta) \le 1$ and $\sum_{\ell, \eta} \zeta_i^\ell(\eta) = 1$ is equivalent to
`IsBinarySimplexSelector zeta`. -/
theorem isBinarySimplexSelector_iff_diag_complementarity {L N : ℕ}
    (zeta : Fin L → Fin (N + 1) → ℝ) :
    IsBinarySimplexSelector zeta ↔
      (∀ ℓ : Fin L, ∀ η : Fin (N + 1), 0 ≤ zeta ℓ η ∧ zeta ℓ η ≤ 1) ∧
      (∑ ℓ : Fin L, ∑ η : Fin (N + 1), zeta ℓ η = 1) ∧
      (∀ ℓ : Fin L, ∀ η : Fin (N + 1), zeta ℓ η * (1 - zeta ℓ η) = 0) := by
  rw [isBinarySimplexSelector_iff]
  refine ⟨fun ⟨hbin, hsum⟩ ↦ ⟨fun ℓ η ↦ ?_, hsum, fun ℓ η ↦ ?_⟩,
    fun ⟨_, hsum, hcomp⟩ ↦ ⟨fun ℓ η ↦ ?_, hsum⟩⟩
  · rcases hbin ℓ η with h0 | h1 <;> constructor <;> linarith
  · rcases hbin ℓ η with h | h <;> simp [h]
  · rcases mul_eq_zero.mp (hcomp ℓ η) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1).symm

/-- Counterexample for the printed discount exponent in the communication-aware backward
cost-to-go recurrence: for $N = 1$, $\alpha = 1/2$, $\omega = [1, 1]$ ($\mathrm{PDR} = 1$), and
$z = [0, 0]$ at step $k = 0$, the closed-form sum `commCostToGoSum` and corrected recurrence
`commCostToGoCorr` equal $3/2$, whereas the literal printed recurrence `commCostToGoPrinted`
equals $7/4 \ne 3/2$. -/
theorem erratum_commCostToGo_counterexample :
    let alpha : ℝ := 1 / 2
    let omega : Fin 2 → ℝ := ![1, 1]
    let z : Fin 2 → ℝ := ![0, 0]
    (0 < alpha ∧ alpha < 1) ∧ (∀ k : Fin 2, omega k = packetDeliveryTime 1) ∧
    commCostToGoSum 1 alpha omega z 0 = 3 / 2 ∧
    commCostToGoCorr 1 alpha omega z 0 = 3 / 2 ∧
    commCostToGoPrinted 1 alpha omega z 0 = 7 / 4 ∧
    commCostToGoPrinted 1 alpha omega z 0 ≠ commCostToGoSum 1 alpha omega z 0 := by
  intro alpha omega z
  have hsum : commCostToGoSum 1 alpha omega z 0 = 3 / 2 := by
    rw [commCostToGoSum_def, show (0 : Fin 2).val = 0 from rfl,
      (Finset.insert_Icc_add_one_left_eq_Icc (by omega : 0 ≤ 1)).symm,
      Finset.sum_insert (by simp), zero_add, Finset.Icc_self, Finset.sum_singleton,
      dite_eq_left (by omega : 0 < 2), dite_eq_left (by omega : 1 < 2)]
    norm_num [alpha, omega, z]
  have hprint : commCostToGoPrinted 1 alpha omega z 0 = 7 / 4 := by
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, commCostToGoPrinted_castSucc,
      show (0 : Fin 1).succ = Fin.last 1 from rfl, commCostToGoPrinted_last,
      show (0 : Fin 1).val = 0 from rfl, zero_add, Finset.Icc_self, Finset.sum_singleton,
      dite_eq_left (by omega : 1 < 2)]
    norm_num [alpha, omega, z]
  exact ⟨⟨by norm_num, by norm_num⟩,
    fun k ↦ by fin_cases k <;> norm_num [omega, packetDeliveryTime_def],
    hsum, (commCostToGoCorr_eq_sum 1 alpha omega z 0).trans hsum, hprint,
    by rw [hprint, hsum]; norm_num⟩

end SourceErrataCounterexamples

end Papers.arxiv_1908_02879

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Krug, Volker Mehrmann, Martin
   Schmidt, "Nonlinear Optimization of District Heating Networks", arXiv:1910.06453 (v2),
   https://arxiv.org/abs/1910.06453v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# One-Dimensional Pipe Physics and Stationary Solutions (`arXiv:1910.06453v2`)

This module formalizes the one-dimensional fluid-dynamical and thermal pipe equations of
*Nonlinear Optimization of District Heating Networks* by Richard Krug, Volker Mehrmann, and
Martin Schmidt (`arXiv:1910.06453v2`):

1. **Pipe and fluid specifications (`Pipe`, `Fluid`)**: pipe geometry, water and ambient
   soil parameters, Nikuradse's turbulent friction law (`nikuradseFriction`, `Pipe.friction`),
   the signed Darcy--Weisbach friction term (`pipeFrictionTerm`), and the radial thermal loss rate
   (`pipeThermalLossRate`).
2. **Compressible vs. incompressible 1D Euler equations**: pointwise continuity, momentum, and
   incompressibility (`IsContinuityEqAt`, `IsCompressibleMomentumEqAt`, `IsIncompressibleEqAt`,
   `IsIncompressibleContinuityAt`, `IsIncompressibleMomentumAt`), exact pointwise equivalence under
   positive density, and spatial velocity uniformity along $[0, L_a]$.
3. **Thermal PDE and constant-density integrated momentum ODE**: pipe thermal transport
   (`IsThermalEnergyEqAt`, `IsConstDensityThermalEqAt`, `IsConstDensityThermalOn`), integrated
   momentum (`IsConstDensityMomentumAt`, `IsConstDensityMomentumOn`), affine spatial pressure
   (`affinePipePressure`), and equivalence with the spatially distributed momentum PDE.
4. **Stationary equations and closed-form solution**: `IsStationaryMomentum`,
   `IsStationaryThermalAt`, `IsStationaryThermalOn`, existence and uniqueness of
   `stationaryTempCurve` on $[0, L_a]$, interval bounds, and `standardWaterFluid` and
   `samplePipe`.

## Main declarations

- `Pipe`, `Fluid`, `nikuradseFriction`,
  `Pipe.friction`, `pipeFrictionTerm`,
  `pipeThermalLossRate`.
- `IsContinuityEqAt`, `IsCompressibleMomentumEqAt`,
  `IsIncompressibleEqAt`, `IsIncompressibleContinuityAt`,
  `IsIncompressibleMomentumAt`,
  `isContinuityEqAt_and_isIncompressibleEqAt_iff`,
  `compressible_euler_iff_incompressible_euler`,
  `vel_eq_at_zero_of_isIncompressibleContinuityAt_Ioo`,
  `vel_eq_at_zero_of_isIncompressibleContinuityAt_Icc`.
- `IsThermalEnergyEqAt`, `IsConstDensityThermalEqAt`,
  `IsConstDensityThermalOn`, `IsConstDensityMomentumAt`,
  `IsConstDensityMomentumOn`, `affinePipePressure`,
  `press_eq_affinePipePressure_and_isConstDensityMomentumAt_of_Ioo`,
  `press_eq_affinePipePressure_and_isConstDensityMomentumAt_of_Icc`,
  `isIncompressibleMomentumAt_affinePipePressure`,
  `isConstDensityMomentumAt_iff_exists_press`.
- `IsStationaryMomentum`, `IsStationaryThermalAt`,
  `IsStationaryThermalOn`, `stationaryTempCurve`,
  `isStationaryThermalAt_stationaryTempCurve`,
  `eq_stationaryTempCurve_of_isStationaryThermalAt_Icc`,
  `standardWaterFluid`, `samplePipe`.

## Source correspondence

- `model.tex`, Section 2.1, Table 1,
  , ,
  , ,
  ,
  (lines 60--268).
- `optimization-techniques.tex`, Section 5.4 (, lines 374--403).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1910_06453

/-! ### 1. Physical Pipe and Fluid Specifications, Friction, and Thermal Loss -/

/-- Geometric and thermal parameters of a cylindrical district heating pipe. -/
@[ext]
structure Pipe where
  /-- Axial length $L > 0$ of the pipe. -/
  length : ℝ
  /-- Inner diameter $D > 0$ of the pipe. -/
  diam : ℝ
  /-- Inner-wall roughness $k > 0$ of the pipe. -/
  roughness : ℝ
  /-- Constant elevation slope $h'$ of the pipe. -/
  slope : ℝ
  /-- Wall heat-transfer coefficient $U \ge 0$ of the pipe. -/
  heatTransfer : ℝ
  /-- Strict positivity of the pipe length. -/
  length_pos : 0 < length
  /-- Strict positivity of the pipe diameter. -/
  diam_pos : 0 < diam
  /-- Strict positivity of the inner-wall roughness. -/
  roughness_pos : 0 < roughness
  /-- Nonnegativity of the wall heat-transfer coefficient. -/
  heatTransfer_nonneg : 0 ≤ heatTransfer

/-- The axial length of a `Pipe` is nonzero. -/
theorem Pipe.length_ne_zero (P : Pipe) : P.length ≠ 0 := P.length_pos.ne'
/-- The inner diameter of a `Pipe` is nonzero. -/
theorem Pipe.diam_ne_zero (P : Pipe) : P.diam ≠ 0 := P.diam_pos.ne'
/-- The inner-wall roughness of a `Pipe` is nonzero. -/
theorem Pipe.roughness_ne_zero (P : Pipe) : P.roughness ≠ 0 := P.roughness_pos.ne'

/-- Circular cross-sectional area $A = \pi (D / 2)^2$ of a pipe `P`. -/
noncomputable def Pipe.crossSectionArea (P : Pipe) : ℝ := Real.pi * (P.diam / 2) ^ 2

theorem Pipe.crossSectionArea_def (P : Pipe) :
    P.crossSectionArea = Real.pi * (P.diam / 2) ^ 2 := by rfl

/-- Strict positivity of the cross-sectional area of any `Pipe`. -/
theorem Pipe.crossSectionArea_pos (P : Pipe) : 0 < P.crossSectionArea := by
  rw [Pipe.crossSectionArea_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd : 0 < P.diam := P.diam_pos
  positivity

/-- Thermophysical and environmental parameters of the incompressible heat-carrier fluid. -/
@[ext]
structure Fluid where
  /-- Constant reference fluid density $\rho > 0$. -/
  density : ℝ
  /-- Specific isobaric heat capacity $c_p > 0$ of the fluid. -/
  heatCapacity : ℝ
  /-- Gravitational acceleration $g$. -/
  gravity : ℝ
  /-- Ambient surrounding soil temperature $T_{\mathrm{soil}}$. -/
  soilTemp : ℝ
  /-- Strict positivity of the reference fluid density. -/
  density_pos : 0 < density
  /-- Strict positivity of the specific heat capacity. -/
  heatCapacity_pos : 0 < heatCapacity

/-- The reference density of a `Fluid` is nonzero. -/
theorem Fluid.density_ne_zero (F : Fluid) : F.density ≠ 0 := F.density_pos.ne'
/-- The specific heat capacity of a `Fluid` is nonzero. -/
theorem Fluid.heatCapacity_ne_zero (F : Fluid) : F.heatCapacity ≠ 0 :=
  F.heatCapacity_pos.ne'

/-- Flow-independent turbulent friction factor $\lambda = (2 \log_{10}(D / k) + 1.138)^{-2}$
modeled by Nikuradse's law for pipe diameter `diam` and wall roughness `roughness`. -/
noncomputable def nikuradseFriction (diam roughness : ℝ) : ℝ :=
  ((2 * Real.logb 10 (diam / roughness) + 1.138) ^ 2)⁻¹

theorem nikuradseFriction_def (diam roughness : ℝ) :
    nikuradseFriction diam roughness =
      ((2 * Real.logb 10 (diam / roughness) + 1.138) ^ 2)⁻¹ := by rfl

/-- Nikuradse turbulent friction factor associated with a `Pipe`. -/
noncomputable def Pipe.friction (P : Pipe) : ℝ := nikuradseFriction P.diam P.roughness

theorem Pipe.friction_def (P : Pipe) :
    P.friction = nikuradseFriction P.diam P.roughness := by rfl

/-- The Nikuradse friction factor is nonnegative for all real arguments. -/
theorem nikuradseFriction_nonneg (diam roughness : ℝ) : 0 ≤ nikuradseFriction diam roughness := by
  rw [nikuradseFriction_def]; positivity

/-- Strict positivity of `nikuradseFriction` when $2 \log_{10}(D / k) + 1.138 \neq 0$. -/
theorem nikuradseFriction_pos_of_ne_zero {diam roughness : ℝ}
    (h : 2 * Real.logb 10 (diam / roughness) + 1.138 ≠ 0) :
    0 < nikuradseFriction diam roughness := by
  rw [nikuradseFriction_def]; exact inv_pos.mpr (sq_pos_of_ne_zero h)

/-- When $0 < k \le D$, $D / k \ge 1$ gives $\log_{10}(D / k) \ge 0$ and positive friction. -/
theorem nikuradseFriction_pos {diam roughness : ℝ}
    (hk : 0 < roughness) (hkd : roughness ≤ diam) : 0 < nikuradseFriction diam roughness := by
  have hlog : 0 ≤ Real.logb 10 (diam / roughness) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 10) ((one_le_div hk).mpr hkd)
  exact nikuradseFriction_pos_of_ne_zero (by linarith)

/-- Strict monotonicity of `nikuradseFriction` with respect to roughness on $(0, D]$. -/
theorem nikuradseFriction_lt_of_roughness_lt {diam k₁ k₂ : ℝ}
    (hk₁ : 0 < k₁) (hk : k₁ < k₂) (hk₂ : k₂ ≤ diam) :
    nikuradseFriction diam k₁ < nikuradseFriction diam k₂ := by
  rw [nikuradseFriction_def, nikuradseFriction_def]
  have hk₂_pos : 0 < k₂ := hk₁.trans hk
  have hd_pos : 0 < diam := hk₂_pos.trans_le hk₂
  have hlog₂ : 0 ≤ Real.logb 10 (diam / k₂) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 10) ((one_le_div hk₂_pos).mpr hk₂)
  have hlog_lt : Real.logb 10 (diam / k₂) < Real.logb 10 (diam / k₁) :=
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) (div_pos hd_pos hk₂_pos)
      (div_lt_div_of_pos_left hd_pos hk₁ hk)
  have ha₂_pos : 0 < 2 * Real.logb 10 (diam / k₂) + 1.138 := by linarith
  exact inv_strictAnti₀ (sq_pos_of_pos ha₂_pos) (by nlinarith)

/-- Nonnegativity of `Pipe.friction`. -/
theorem Pipe.friction_nonneg (P : Pipe) : 0 ≤ P.friction :=
  nikuradseFriction_nonneg P.diam P.roughness

/-- Strict positivity of `Pipe.friction` when wall roughness does not exceed diameter. -/
theorem Pipe.friction_pos {P : Pipe} (h : P.roughness ≤ P.diam) : 0 < P.friction :=
  nikuradseFriction_pos P.roughness_pos h

/-- Signed turbulent pipe friction momentum term $\lambda \frac{|v| v \rho}{2 D}$. -/
noncomputable def pipeFrictionTerm (fric diam rho vel : ℝ) : ℝ :=
  fric * (|vel| * vel * rho) / (2 * diam)

theorem pipeFrictionTerm_def (fric diam rho vel : ℝ) :
    pipeFrictionTerm fric diam rho vel = fric * (|vel| * vel * rho) / (2 * diam) := by rfl
@[simp, grind =] theorem pipeFrictionTerm_zero_vel (fric diam rho : ℝ) :
    pipeFrictionTerm fric diam rho 0 = 0 := by simp [pipeFrictionTerm_def]
@[simp, grind =] theorem pipeFrictionTerm_zero_fric (diam rho vel : ℝ) :
    pipeFrictionTerm 0 diam rho vel = 0 := by simp [pipeFrictionTerm_def]
@[simp, grind =] theorem pipeFrictionTerm_neg_vel (fric diam rho vel : ℝ) :
    pipeFrictionTerm fric diam rho (-vel) = -pipeFrictionTerm fric diam rho vel := by
  rw [pipeFrictionTerm_def, pipeFrictionTerm_def, abs_neg]; ring

/-- Smooth quadratic form of `pipeFrictionTerm` for nonnegative velocity $v \ge 0$. -/
theorem pipeFrictionTerm_of_nonneg {fric diam rho vel : ℝ} (hv : 0 ≤ vel) :
    pipeFrictionTerm fric diam rho vel = fric * (vel ^ 2 * rho) / (2 * diam) := by
  rw [pipeFrictionTerm_def, abs_of_nonneg hv]; ring

/-- Smooth quadratic form of `pipeFrictionTerm` for nonpositive velocity $v \le 0$. -/
theorem pipeFrictionTerm_of_nonpos {fric diam rho vel : ℝ} (hv : vel ≤ 0) :
    pipeFrictionTerm fric diam rho vel = -(fric * (vel ^ 2 * rho) / (2 * diam)) := by
  rw [pipeFrictionTerm_def, abs_of_nonpos hv]; ring

/-- Nonnegativity of `pipeFrictionTerm` for $v \ge 0$ under nonnegative parameters. -/
theorem pipeFrictionTerm_nonneg {fric diam rho vel : ℝ}
    (hfric : 0 ≤ fric) (hdiam : 0 ≤ diam) (hrho : 0 ≤ rho) (hvel : 0 ≤ vel) :
    0 ≤ pipeFrictionTerm fric diam rho vel := by
  rw [pipeFrictionTerm_of_nonneg hvel]
  exact div_nonneg (mul_nonneg hfric (mul_nonneg (sq_nonneg vel) hrho))
    (mul_nonneg zero_le_two hdiam)

/-- Nonpositivity of `pipeFrictionTerm` for $v \le 0$ under nonnegative parameters. -/
theorem pipeFrictionTerm_nonpos {fric diam rho vel : ℝ}
    (hfric : 0 ≤ fric) (hdiam : 0 ≤ diam) (hrho : 0 ≤ rho) (hvel : vel ≤ 0) :
    pipeFrictionTerm fric diam rho vel ≤ 0 := by
  have h := pipeFrictionTerm_nonneg hfric hdiam hrho (neg_nonneg.mpr hvel)
  rw [pipeFrictionTerm_neg_vel] at h; linarith

/-- Strict positivity of `pipeFrictionTerm` for $v > 0$ under positive parameters. -/
theorem pipeFrictionTerm_pos {fric diam rho vel : ℝ}
    (hfric : 0 < fric) (hdiam : 0 < diam) (hrho : 0 < rho) (hvel : 0 < vel) :
    0 < pipeFrictionTerm fric diam rho vel := by
  rw [pipeFrictionTerm_of_nonneg hvel.le]
  exact div_pos (mul_pos hfric (mul_pos (sq_pos_of_pos hvel) hrho)) (mul_pos zero_lt_two hdiam)

/-- Strict negativity of `pipeFrictionTerm` for $v < 0$ under positive parameters. -/
theorem pipeFrictionTerm_neg {fric diam rho vel : ℝ}
    (hfric : 0 < fric) (hdiam : 0 < diam) (hrho : 0 < rho) (hvel : vel < 0) :
    pipeFrictionTerm fric diam rho vel < 0 := by
  have hpos := pipeFrictionTerm_pos hfric hdiam hrho (neg_pos.mpr hvel)
  rw [pipeFrictionTerm_neg_vel] at hpos; linarith

private lemma abs_mul_self_strictMono : StrictMono (fun v : ℝ ↦ |v| * v) := by
  intro u v huv; dsimp only
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_pos (hu.trans_lt huv)]; nlinarith
  · rcases le_or_gt v 0 with hv | hv
    · rw [abs_of_neg hu, abs_of_nonpos hv]; nlinarith
    · rw [abs_of_neg hu, abs_of_pos hv]; nlinarith [mul_pos hv hv]

/-- Strict monotonicity of `pipeFrictionTerm` in velocity when `fric > 0`, `diam > 0`, `rho > 0`. -/
theorem strictMono_pipeFrictionTerm {fric diam rho : ℝ}
    (hfric : 0 < fric) (hdiam : 0 < diam) (hrho : 0 < rho) :
    StrictMono (pipeFrictionTerm fric diam rho) := fun u v huv ↦ by
  rw [pipeFrictionTerm_def, pipeFrictionTerm_def]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (abs_mul_self_strictMono huv) hrho) hfric)
    (mul_pos zero_lt_two hdiam)

/-- Thermal loss rate coefficient $\frac{4 U}{c_p \rho D}$ for pipe `P`, fluid `F`, and `rhoVal`. -/
noncomputable def pipeThermalLossRate (P : Pipe) (F : Fluid) (rhoVal : ℝ) : ℝ :=
  4 * P.heatTransfer / (F.heatCapacity * rhoVal * P.diam)

theorem pipeThermalLossRate_def (P : Pipe) (F : Fluid) (rhoVal : ℝ) :
    pipeThermalLossRate P F rhoVal = 4 * P.heatTransfer / (F.heatCapacity * rhoVal * P.diam) := by
  rfl

/-- Nonnegativity of `pipeThermalLossRate` for positive local fluid density `rhoVal > 0`. -/
theorem pipeThermalLossRate_nonneg (P : Pipe) (F : Fluid) {rhoVal : ℝ}
    (hrho : 0 < rhoVal) : 0 ≤ pipeThermalLossRate P F rhoVal := by
  rw [pipeThermalLossRate_def]
  exact div_nonneg (mul_nonneg (by norm_num) P.heatTransfer_nonneg)
    (mul_pos (mul_pos F.heatCapacity_pos hrho) P.diam_pos).le

/-- Nonnegativity of `pipeThermalLossRate` at the fluid's constant reference density. -/
theorem pipeThermalLossRate_constDensity_nonneg (P : Pipe) (F : Fluid) :
    0 ≤ pipeThermalLossRate P F F.density := pipeThermalLossRate_nonneg P F F.density_pos

/-- Strict positivity of `pipeThermalLossRate` when `0 < P.heatTransfer` and `0 < rhoVal`. -/
theorem pipeThermalLossRate_pos {P : Pipe} (F : Fluid) {rhoVal : ℝ}
    (hU : 0 < P.heatTransfer) (hrho : 0 < rhoVal) : 0 < pipeThermalLossRate P F rhoVal := by
  rw [pipeThermalLossRate_def]
  exact div_pos (mul_pos (by norm_num) hU) (mul_pos (mul_pos F.heatCapacity_pos hrho) P.diam_pos)

/-- Strict positivity of `pipeThermalLossRate` at reference density when `0 < P.heatTransfer`. -/
theorem pipeThermalLossRate_constDensity_pos {P : Pipe} (F : Fluid)
    (hU : 0 < P.heatTransfer) : 0 < pipeThermalLossRate P F F.density :=
  pipeThermalLossRate_pos F hU F.density_pos

/-- Vanishing of `pipeThermalLossRate` for an adiabatic pipe (`P.heatTransfer = 0`). -/
theorem pipeThermalLossRate_eq_zero_of_heatTransfer_eq_zero {P : Pipe} (F : Fluid)
    (rhoVal : ℝ) (hU : P.heatTransfer = 0) : pipeThermalLossRate P F rhoVal = 0 := by
  rw [pipeThermalLossRate_def, hU]; ring

/-! ### 2. One-Dimensional Compressible vs. Incompressible Euler Equations -/

/-- Pointwise 1D compressible continuity equation $\partial_t \rho + \partial_x (\rho v) = 0$
bundled with partial differentiability at $(x, t)$. -/
def IsContinuityEqAt (rho vel : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun t' ↦ rho x t') t ∧
    DifferentiableAt ℝ (fun x' ↦ rho x' t * vel x' t) x ∧
    deriv (fun t' ↦ rho x t') t + deriv (fun x' ↦ rho x' t * vel x' t) x = 0

@[simp, grind =] theorem isContinuityEqAt_iff {rho vel : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsContinuityEqAt rho vel x t ↔ DifferentiableAt ℝ (fun t' ↦ rho x t') t ∧
      DifferentiableAt ℝ (fun x' ↦ rho x' t * vel x' t) x ∧
      deriv (fun t' ↦ rho x t') t + deriv (fun x' ↦ rho x' t * vel x' t) x = 0 := by rfl

/-- Pointwise 1D compressible Euler momentum balance in a cylindrical pipe bundled with partial
differentiability of each differentiated flux and pressure term. -/
def IsCompressibleMomentumEqAt (P : Pipe) (fric grav : ℝ)
    (rho vel press : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun t' ↦ rho x t' * vel x t') t ∧
    DifferentiableAt ℝ (fun x' ↦ press x' t) x ∧
    DifferentiableAt ℝ (fun x' ↦ rho x' t * vel x' t ^ 2) x ∧
    deriv (fun t' ↦ rho x t' * vel x t') t + deriv (fun x' ↦ press x' t) x +
      deriv (fun x' ↦ rho x' t * vel x' t ^ 2) x + grav * rho x t * P.slope +
      pipeFrictionTerm fric P.diam (rho x t) (vel x t) = 0

@[simp, grind =] theorem isCompressibleMomentumEqAt_iff {P : Pipe} {fric grav : ℝ}
    {rho vel press : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsCompressibleMomentumEqAt P fric grav rho vel press x t ↔
      DifferentiableAt ℝ (fun t' ↦ rho x t' * vel x t') t ∧
        DifferentiableAt ℝ (fun x' ↦ press x' t) x ∧
        DifferentiableAt ℝ (fun x' ↦ rho x' t * vel x' t ^ 2) x ∧
        deriv (fun t' ↦ rho x t' * vel x t') t + deriv (fun x' ↦ press x' t) x +
          deriv (fun x' ↦ rho x' t * vel x' t ^ 2) x + grav * rho x t * P.slope +
          pipeFrictionTerm fric P.diam (rho x t) (vel x t) = 0 := by rfl

/-- Pointwise 1D material incompressibility equation $\partial_t \rho + v \partial_x \rho = 0$
bundled with temporal and spatial differentiability of $\rho$. -/
def IsIncompressibleEqAt (rho vel : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun t' ↦ rho x t') t ∧ DifferentiableAt ℝ (fun x' ↦ rho x' t) x ∧
    deriv (fun t' ↦ rho x t') t + vel x t * deriv (fun x' ↦ rho x' t) x = 0

@[simp, grind =] theorem isIncompressibleEqAt_iff {rho vel : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsIncompressibleEqAt rho vel x t ↔ DifferentiableAt ℝ (fun t' ↦ rho x t') t ∧
      DifferentiableAt ℝ (fun x' ↦ rho x' t) x ∧
      deriv (fun t' ↦ rho x t') t + vel x t * deriv (fun x' ↦ rho x' t) x = 0 := by rfl

/-- Pointwise simplified 1D incompressible continuity equation $\partial_x v(x, t) = 0$ bundled
with spatial differentiability of $v$. -/
def IsIncompressibleContinuityAt (vel : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun x' ↦ vel x' t) x ∧ deriv (fun x' ↦ vel x' t) x = 0

@[simp, grind =] theorem isIncompressibleContinuityAt_iff {vel : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsIncompressibleContinuityAt vel x t ↔
      DifferentiableAt ℝ (fun x' ↦ vel x' t) x ∧ deriv (fun x' ↦ vel x' t) x = 0 := by rfl

/-- Pointwise simplified 1D incompressible Euler momentum equation bundled with temporal
differentiability of $v$ and spatial differentiability of $p$. -/
def IsIncompressibleMomentumAt (P : Pipe) (fric grav : ℝ)
    (rho vel press : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun t' ↦ vel x t') t ∧ DifferentiableAt ℝ (fun x' ↦ press x' t) x ∧
    rho x t * deriv (fun t' ↦ vel x t') t + deriv (fun x' ↦ press x' t) x +
      grav * rho x t * P.slope + pipeFrictionTerm fric P.diam (rho x t) (vel x t) = 0

@[simp, grind =] theorem isIncompressibleMomentumAt_iff {P : Pipe} {fric grav : ℝ}
    {rho vel press : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsIncompressibleMomentumAt P fric grav rho vel press x t ↔
      DifferentiableAt ℝ (fun t' ↦ vel x t') t ∧ DifferentiableAt ℝ (fun x' ↦ press x' t) x ∧
        rho x t * deriv (fun t' ↦ vel x t') t + deriv (fun x' ↦ press x' t) x +
          grav * rho x t * P.slope + pipeFrictionTerm fric P.diam (rho x t) (vel x t) = 0 := by rfl

private lemma differentiableAt_right_of_mul {f g : ℝ → ℝ} {z : ℝ}
    (hprod : DifferentiableAt ℝ (fun s ↦ f s * g s) z)
    (hf : DifferentiableAt ℝ f z) (hfz : f z ≠ 0) : DifferentiableAt ℝ g z := by
  have heq : (fun s ↦ (f s * g s) / f s) =ᶠ[nhds z] g := by
    filter_upwards [hf.continuousAt.eventually_ne hfz] with s hs
    exact mul_div_cancel_left₀ (g s) hs
  exact (hprod.div hf hfz).congr_of_eventuallyEq heq.symm

private lemma deriv_continuity_decomp {rho vel : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrho_x : DifferentiableAt ℝ (fun x' ↦ rho x' t) x)
    (hvel_x : DifferentiableAt ℝ (fun x' ↦ vel x' t) x) :
    deriv (fun t' ↦ rho x t') t + deriv (fun x' ↦ rho x' t * vel x' t) x =
      (deriv (fun t' ↦ rho x t') t + vel x t * deriv (fun x' ↦ rho x' t) x) +
        rho x t * deriv (fun x' ↦ vel x' t) x := by
  rw [deriv_fun_mul hrho_x hvel_x]; ring

private lemma deriv_momentum_convective_decomp {rho vel : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrho_t : DifferentiableAt ℝ (fun t' ↦ rho x t') t)
    (hrho_x : DifferentiableAt ℝ (fun x' ↦ rho x' t) x)
    (hvel_t : DifferentiableAt ℝ (fun t' ↦ vel x t') t)
    (hvel_x : DifferentiableAt ℝ (fun x' ↦ vel x' t) x) :
    deriv (fun t' ↦ rho x t' * vel x t') t + deriv (fun x' ↦ rho x' t * vel x' t ^ 2) x =
      rho x t * deriv (fun t' ↦ vel x t') t +
        vel x t * (deriv (fun t' ↦ rho x t') t + deriv (fun x' ↦ rho x' t * vel x' t) x) +
        rho x t * vel x t * deriv (fun x' ↦ vel x' t) x := by
  have hrv_x : DifferentiableAt ℝ (fun x' ↦ rho x' t * vel x' t) x := hrho_x.mul hvel_x
  have hsq_eq : (fun x' ↦ rho x' t * vel x' t ^ 2) = fun x' ↦ (rho x' t * vel x' t) * vel x' t := by
    funext x'; ring
  rw [deriv_fun_mul hrho_t hvel_t, hsq_eq, deriv_fun_mul hrv_x hvel_x]; ring

/-- Exact pointwise equivalence between compressible continuity plus material incompressibility
and material incompressibility plus $\partial_x v(x, t) = 0$ when $\rho(x, t) > 0$. -/
theorem isContinuityEqAt_and_isIncompressibleEqAt_iff {rho vel : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrho_pos : 0 < rho x t) :
    (IsContinuityEqAt rho vel x t ∧ IsIncompressibleEqAt rho vel x t) ↔
      (IsIncompressibleEqAt rho vel x t ∧ IsIncompressibleContinuityAt vel x t) := by
  constructor
  · rintro ⟨⟨_, hrv_x, hcont_eq⟩, hrho_t, hrho_x, hinc_eq⟩
    have hvel_x := differentiableAt_right_of_mul hrv_x hrho_x hrho_pos.ne'
    have hdecomp := deriv_continuity_decomp hrho_x hvel_x
    rw [hcont_eq, hinc_eq, zero_add] at hdecomp
    exact ⟨⟨hrho_t, hrho_x, hinc_eq⟩, hvel_x,
      (mul_eq_zero.mp hdecomp.symm).resolve_left hrho_pos.ne'⟩
  · rintro ⟨⟨hrho_t, hrho_x, hinc_eq⟩, hvel_x, hdv_zero⟩
    have hdecomp := deriv_continuity_decomp hrho_x hvel_x
    rw [hinc_eq, hdv_zero, mul_zero, add_zero] at hdecomp
    exact ⟨⟨hrho_t, hrho_x.mul hvel_x, hdecomp⟩, hrho_t, hrho_x, hinc_eq⟩

/-- Exact pointwise equivalence between the 1D compressible Euler system coupled with material
incompressibility and the simplified 1D incompressible Euler system when $\rho(x, t) > 0$. -/
theorem compressible_euler_iff_incompressible_euler (P : Pipe) (fric grav : ℝ)
    {rho vel press : ℝ → ℝ → ℝ} {x t : ℝ} (hrho_pos : 0 < rho x t) :
    (IsContinuityEqAt rho vel x t ∧ IsCompressibleMomentumEqAt P fric grav rho vel press x t ∧
        IsIncompressibleEqAt rho vel x t) ↔
      (IsIncompressibleEqAt rho vel x t ∧ IsIncompressibleContinuityAt vel x t ∧
        IsIncompressibleMomentumAt P fric grav rho vel press x t) := by
  constructor
  · rintro ⟨hcont, hcmom, hinc⟩
    obtain ⟨hinc', hinccont⟩ :=
      (isContinuityEqAt_and_isIncompressibleEqAt_iff hrho_pos).mp ⟨hcont, hinc⟩
    have ⟨hrho_t, hrho_x, _⟩ := hinc'
    have ⟨hvel_x, hdv_x⟩ := hinccont
    obtain ⟨hrv_t, hpress_x, _, hcmom_eq⟩ := hcmom
    have hvel_t := differentiableAt_right_of_mul hrv_t hrho_t hrho_pos.ne'
    have hconv := deriv_momentum_convective_decomp hrho_t hrho_x hvel_t hvel_x
    rw [hcont.2.2, hdv_x, mul_zero, mul_zero, add_zero, add_zero] at hconv
    exact ⟨hinc', hinccont, hvel_t, hpress_x, by linarith⟩
  · rintro ⟨hinc, hinccont, hvel_t, hpress_x, himom_eq⟩
    obtain ⟨hcont, hinc'⟩ :=
      (isContinuityEqAt_and_isIncompressibleEqAt_iff hrho_pos).mpr ⟨hinc, hinccont⟩
    have ⟨hrho_t, hrho_x, _⟩ := hinc'
    have ⟨hvel_x, hdv_x⟩ := hinccont
    have hconv := deriv_momentum_convective_decomp hrho_t hrho_x hvel_t hvel_x
    rw [hcont.2.2, hdv_x, mul_zero, mul_zero, add_zero, add_zero] at hconv
    exact ⟨hcont, ⟨hrho_t.mul hvel_t, hpress_x, hrho_x.mul (hvel_x.pow 2), by linarith⟩, hinc'⟩

private lemma eq_at_zero_of_deriv_eq_zero_Ioo {L : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 L))
    (hderiv : ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ f x ∧ deriv f x = 0) :
    ∀ x ∈ Set.Icc 0 L, f x = f 0 := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · rfl
  · have hsub_Ioo : Set.Ioo 0 x ⊆ Set.Ioo 0 L := Set.Ioo_subset_Ioo_right hx.2
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hx_pos
      (hcont.mono (Set.Icc_subset_Icc_right hx.2))
      (fun z hz ↦ (hderiv z (hsub_Ioo hz)).1.differentiableWithinAt)
    rw [(hderiv c (hsub_Ioo hc_mem)).2, eq_comm, div_eq_zero_iff] at hc_eq
    exact hc_eq.elim sub_eq_zero.mp fun hne ↦ absurd (sub_eq_zero.mp hne) hx_pos.ne'

/-- Spatial velocity uniformity along $[0, L_a]$ from continuity on $[0, L_a]$ and
`IsIncompressibleContinuityAt` on $(0, L_a)$. -/
theorem vel_eq_at_zero_of_isIncompressibleContinuityAt_Ioo (P : Pipe)
    {vel : ℝ → ℝ → ℝ} {t : ℝ} (hcont : ContinuousOn (fun x' ↦ vel x' t) (Set.Icc 0 P.length))
    (hinc : ∀ x ∈ Set.Ioo 0 P.length, IsIncompressibleContinuityAt vel x t) :
    ∀ x ∈ Set.Icc 0 P.length, vel x t = vel 0 t :=
  eq_at_zero_of_deriv_eq_zero_Ioo hcont hinc

/-- Closed-interval spatial velocity uniformity when `IsIncompressibleContinuityAt` holds across
$[0, L_a]$. -/
theorem vel_eq_at_zero_of_isIncompressibleContinuityAt_Icc (P : Pipe)
    {vel : ℝ → ℝ → ℝ} {t : ℝ}
    (hinc : ∀ x ∈ Set.Icc 0 P.length, IsIncompressibleContinuityAt vel x t) :
    ∀ x ∈ Set.Icc 0 P.length, vel x t = vel 0 t :=
  vel_eq_at_zero_of_isIncompressibleContinuityAt_Ioo P
    (fun x hx ↦ (hinc x hx).1.continuousAt.continuousWithinAt)
    (fun x hx ↦ hinc x (Set.Ioo_subset_Icc_self hx))

/-- Any spatially uniform velocity profile $(x, t) \mapsto v(t)$ satisfies
`IsIncompressibleContinuityAt` everywhere. -/
theorem isIncompressibleContinuityAt_const_space (v : ℝ → ℝ) (x t : ℝ) :
    IsIncompressibleContinuityAt (fun _ t' ↦ v t') x t :=
  ⟨differentiableAt_const (v t), deriv_const x (v t)⟩

/-- Exact characterization of spatial velocity uniformity on $[0, L_a]$. -/
theorem continuousOn_and_isIncompressibleContinuityAt_Ioo_iff (P : Pipe)
    {vel : ℝ → ℝ → ℝ} {t : ℝ} :
    (ContinuousOn (fun x' ↦ vel x' t) (Set.Icc 0 P.length) ∧
        ∀ x ∈ Set.Ioo 0 P.length, IsIncompressibleContinuityAt vel x t) ↔
      ∀ x ∈ Set.Icc 0 P.length, vel x t = vel 0 t := by
  refine ⟨fun h ↦ vel_eq_at_zero_of_isIncompressibleContinuityAt_Ioo P h.1 h.2, fun hconst ↦ ?_⟩
  refine ⟨continuousOn_const.congr fun x hx ↦ hconst x hx, fun x hx ↦ ?_⟩
  have heq : (fun x' ↦ vel x' t) =ᶠ[nhds x] fun _ ↦ vel 0 t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with x' hx'
    exact hconst x' (Set.Ioo_subset_Icc_self hx')
  have hd := (hasDerivAt_const x (vel 0 t)).congr_of_eventuallyEq heq
  exact ⟨hd.differentiableAt, hd.deriv⟩

/-! ### 3. Thermal Energy PDE and Constant-Density Integrated Momentum ODE -/

/-- Pointwise 1D pipe thermal energy equation under positive local density $\rho(x, t) > 0$ and
temporal and spatial differentiability of $T$. -/
def IsThermalEnergyEqAt (P : Pipe) (F : Fluid)
    (rho : ℝ → ℝ → ℝ) (vel : ℝ → ℝ) (temp : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  0 < rho x t ∧ DifferentiableAt ℝ (fun t' ↦ temp x t') t ∧
    DifferentiableAt ℝ (fun x' ↦ temp x' t) x ∧
    deriv (fun t' ↦ temp x t') t + vel t * deriv (fun x' ↦ temp x' t) x +
      pipeThermalLossRate P F (rho x t) * (temp x t - F.soilTemp) = 0

@[simp, grind =] theorem isThermalEnergyEqAt_iff {P : Pipe} {F : Fluid}
    {rho : ℝ → ℝ → ℝ} {vel : ℝ → ℝ} {temp : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsThermalEnergyEqAt P F rho vel temp x t ↔
      0 < rho x t ∧ DifferentiableAt ℝ (fun t' ↦ temp x t') t ∧
        DifferentiableAt ℝ (fun x' ↦ temp x' t) x ∧
        deriv (fun t' ↦ temp x t') t + vel t * deriv (fun x' ↦ temp x' t) x +
          pipeThermalLossRate P F (rho x t) * (temp x t - F.soilTemp) = 0 := by rfl

/-- Pointwise constant-density 1D pipe thermal energy equation bundled with temporal and spatial
differentiability of $T$. -/
def IsConstDensityThermalEqAt (P : Pipe) (F : Fluid)
    (vel : ℝ → ℝ) (temp : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun t' ↦ temp x t') t ∧ DifferentiableAt ℝ (fun x' ↦ temp x' t) x ∧
    deriv (fun t' ↦ temp x t') t + vel t * deriv (fun x' ↦ temp x' t) x +
      pipeThermalLossRate P F F.density * (temp x t - F.soilTemp) = 0

@[simp, grind =] theorem isConstDensityThermalEqAt_iff {P : Pipe} {F : Fluid}
    {vel : ℝ → ℝ} {temp : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsConstDensityThermalEqAt P F vel temp x t ↔
      DifferentiableAt ℝ (fun t' ↦ temp x t') t ∧ DifferentiableAt ℝ (fun x' ↦ temp x' t) x ∧
        deriv (fun t' ↦ temp x t') t + vel t * deriv (fun x' ↦ temp x' t) x +
          pipeThermalLossRate P F F.density * (temp x t - F.soilTemp) = 0 := by rfl

/-- Specialization of `IsThermalEnergyEqAt` to constant density `F.density`. -/
theorem isThermalEnergyEqAt_const_density_iff (P : Pipe) (F : Fluid)
    (vel : ℝ → ℝ) (temp : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsThermalEnergyEqAt P F (fun _ _ ↦ F.density) vel temp x t ↔
      IsConstDensityThermalEqAt P F vel temp x t :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨F.density_pos, h⟩⟩

/-- Domain-wide constant-density 1D pipe thermal energy equation on
$[0, L_a] \times [0, t_{\mathrm{end}}]$ with positive final time $0 < t_{\mathrm{end}}$. -/
def IsConstDensityThermalOn (P : Pipe) (F : Fluid) (tEnd : ℝ)
    (vel : ℝ → ℝ) (temp : ℝ → ℝ → ℝ) : Prop :=
  0 < tEnd ∧
    ∀ x ∈ Set.Icc 0 P.length, ∀ t ∈ Set.Icc 0 tEnd, IsConstDensityThermalEqAt P F vel temp x t

@[simp, grind =] theorem isConstDensityThermalOn_iff {P : Pipe} {F : Fluid} {tEnd : ℝ}
    {vel : ℝ → ℝ} {temp : ℝ → ℝ → ℝ} :
    IsConstDensityThermalOn P F tEnd vel temp ↔
      0 < tEnd ∧ ∀ x ∈ Set.Icc 0 P.length, ∀ t ∈ Set.Icc 0 tEnd,
        IsConstDensityThermalEqAt P F vel temp x t := by rfl

/-- Pointwise constant-density integrated 1D pipe momentum equation bundled with temporal
differentiability of $v$ at $t$. -/
def IsConstDensityMomentumAt (P : Pipe) (F : Fluid) (fric : ℝ)
    (vel pStart pEnd : ℝ → ℝ) (t : ℝ) : Prop :=
  DifferentiableAt ℝ vel t ∧
    (pEnd t - pStart t) / P.length = -F.density * deriv vel t - F.gravity * F.density * P.slope -
      pipeFrictionTerm fric P.diam F.density (vel t)

@[simp, grind =] theorem isConstDensityMomentumAt_iff {P : Pipe} {F : Fluid} {fric : ℝ}
    {vel pStart pEnd : ℝ → ℝ} {t : ℝ} :
    IsConstDensityMomentumAt P F fric vel pStart pEnd t ↔ DifferentiableAt ℝ vel t ∧
      (pEnd t - pStart t) / P.length = -F.density * deriv vel t - F.gravity * F.density * P.slope -
        pipeFrictionTerm fric P.diam F.density (vel t) := by rfl

/-- Horizon-wide constant-density integrated 1D pipe momentum ODE on $[0, t_{\mathrm{end}}]$ with
positive final time $0 < t_{\mathrm{end}}$. -/
def IsConstDensityMomentumOn (P : Pipe) (F : Fluid) (fric tEnd : ℝ)
    (vel pStart pEnd : ℝ → ℝ) : Prop :=
  0 < tEnd ∧ ∀ t ∈ Set.Icc 0 tEnd, IsConstDensityMomentumAt P F fric vel pStart pEnd t

@[simp, grind =] theorem isConstDensityMomentumOn_iff {P : Pipe} {F : Fluid} {fric tEnd : ℝ}
    {vel pStart pEnd : ℝ → ℝ} :
    IsConstDensityMomentumOn P F fric tEnd vel pStart pEnd ↔
      0 < tEnd ∧ ∀ t ∈ Set.Icc 0 tEnd, IsConstDensityMomentumAt P F fric vel pStart pEnd t := by
  rfl

/-- Affine spatial pressure profile interpolating `pStart t` at $0$ and `pEnd t` at $L_a$. -/
noncomputable def affinePipePressure (P : Pipe) (pStart pEnd : ℝ → ℝ) (x t : ℝ) : ℝ :=
  pStart t + x * ((pEnd t - pStart t) / P.length)

theorem affinePipePressure_def (P : Pipe) (pStart pEnd : ℝ → ℝ) (x t : ℝ) :
    affinePipePressure P pStart pEnd x t = pStart t + x * ((pEnd t - pStart t) / P.length) := by rfl
@[simp, grind =] theorem affinePipePressure_zero (P : Pipe) (pStart pEnd : ℝ → ℝ) (t : ℝ) :
    affinePipePressure P pStart pEnd 0 t = pStart t := by simp [affinePipePressure_def]
@[simp, grind =] theorem affinePipePressure_length (P : Pipe) (pStart pEnd : ℝ → ℝ) (t : ℝ) :
    affinePipePressure P pStart pEnd P.length t = pEnd t := by
  rw [affinePipePressure_def, mul_div_cancel₀ _ P.length_ne_zero]; ring

/-- Exact spatial derivative of `affinePipePressure` at any $x \in \mathbb{R}$. -/
theorem hasDerivAt_affinePipePressure (P : Pipe) (pStart pEnd : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun x' ↦ affinePipePressure P pStart pEnd x' t)
      ((pEnd t - pStart t) / P.length) x := by
  have hd : HasDerivAt (fun x' ↦ pStart t + x' * ((pEnd t - pStart t) / P.length))
      (1 * ((pEnd t - pStart t) / P.length)) x :=
    ((hasDerivAt_id' x).mul_const ((pEnd t - pStart t) / P.length)).const_add (pStart t)
  rw [one_mul] at hd; exact hd

@[simp] theorem deriv_affinePipePressure (P : Pipe) (pStart pEnd : ℝ → ℝ) (x t : ℝ) :
    deriv (fun x' ↦ affinePipePressure P pStart pEnd x' t) x = (pEnd t - pStart t) / P.length :=
  (hasDerivAt_affinePipePressure P pStart pEnd x t).deriv

/-- Spatial pressure linearity and integrated momentum deduction (interior PDE form): under
constant density and spatially uniform velocity, continuity of $p(\cdot, t)$ on $[0, L_a]$ plus
`IsIncompressibleMomentumAt` on $(0, L_a)$ yields affine pressure and `IsConstDensityMomentumAt`. -/
theorem press_eq_affinePipePressure_and_isConstDensityMomentumAt_of_Ioo
    (P : Pipe) (F : Fluid) (fric : ℝ) {vel : ℝ → ℝ} {press : ℝ → ℝ → ℝ} {t : ℝ}
    (hcont : ContinuousOn (fun x ↦ press x t) (Set.Icc 0 P.length))
    (hmom : ∀ x ∈ Set.Ioo 0 P.length, IsIncompressibleMomentumAt P fric F.gravity
      (fun _ _ ↦ F.density) (fun _ t' ↦ vel t') press x t) :
    (∀ x ∈ Set.Icc 0 P.length,
        press x t = press 0 t + x * ((press P.length t - press 0 t) / P.length)) ∧
      IsConstDensityMomentumAt P F fric vel (press 0) (press P.length) t := by
  have hL : 0 < P.length := P.length_pos
  have hvel_t : DifferentiableAt ℝ vel t := (hmom (P.length / 2) ⟨by linarith, by linarith⟩).1
  set rhs : ℝ := -F.density * deriv vel t - F.gravity * F.density * P.slope -
    pipeFrictionTerm fric P.diam F.density (vel t)
  set g : ℝ → ℝ := fun x ↦ press x t - (press 0 t + x * rhs)
  have hg_cont : ContinuousOn g (Set.Icc 0 P.length) :=
    hcont.sub (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
  have hg_deriv : ∀ x ∈ Set.Ioo 0 P.length, DifferentiableAt ℝ g x ∧ deriv g x = 0 := by
    intro x hx
    obtain ⟨_, hpx, heq⟩ := hmom x hx
    have hdp : deriv (fun x' ↦ press x' t) x = rhs := by linarith
    have hlin : HasDerivAt (fun x' ↦ press 0 t + x' * rhs) (1 * rhs) x :=
      ((hasDerivAt_id' x).mul_const rhs).const_add (press 0 t)
    rw [one_mul] at hlin
    have hgd := hpx.hasDerivAt.sub hlin
    rw [hdp, sub_self] at hgd; exact ⟨hgd.differentiableAt, hgd.deriv⟩
  have hpress_lin : ∀ x ∈ Set.Icc 0 P.length, press x t = press 0 t + x * rhs := fun x hx ↦ by
    have hx0 := eq_at_zero_of_deriv_eq_zero_Ioo hg_cont hg_deriv x hx
    dsimp only [g] at hx0; linarith
  have hlen_eq : press P.length t = press 0 t + P.length * rhs :=
    hpress_lin P.length ⟨hL.le, le_rfl⟩
  have hslope_eq : (press P.length t - press 0 t) / P.length = rhs := by
    have hsub : press P.length t - press 0 t = P.length * rhs := by linarith
    rw [hsub, mul_div_cancel_left₀ rhs P.length_ne_zero]
  refine ⟨fun x hx ↦ ?_, hvel_t, hslope_eq⟩
  rw [hslope_eq]; exact hpress_lin x hx

/-- Spatial pressure linearity and integrated momentum deduction when `IsIncompressibleMomentumAt`
holds on all of $[0, L_a]$. -/
theorem press_eq_affinePipePressure_and_isConstDensityMomentumAt_of_Icc
    (P : Pipe) (F : Fluid) (fric : ℝ) {vel : ℝ → ℝ} {press : ℝ → ℝ → ℝ} {t : ℝ}
    (hmom : ∀ x ∈ Set.Icc 0 P.length, IsIncompressibleMomentumAt P fric F.gravity
      (fun _ _ ↦ F.density) (fun _ t' ↦ vel t') press x t) :
    (∀ x ∈ Set.Icc 0 P.length,
        press x t = press 0 t + x * ((press P.length t - press 0 t) / P.length)) ∧
      IsConstDensityMomentumAt P F fric vel (press 0) (press P.length) t :=
  press_eq_affinePipePressure_and_isConstDensityMomentumAt_of_Ioo P F fric
    (fun x hx ↦ (hmom x hx).2.1.continuousAt.continuousWithinAt)
    (fun x hx ↦ hmom x (Set.Ioo_subset_Icc_self hx))

/-- Converse spatial reconstruction: if `IsConstDensityMomentumAt` holds at $t$, then
`affinePipePressure P pStart pEnd` solves `IsIncompressibleMomentumAt` across $\mathbb{R}$. -/
theorem isIncompressibleMomentumAt_affinePipePressure
    (P : Pipe) (F : Fluid) (fric : ℝ) {vel pStart pEnd : ℝ → ℝ} {t : ℝ}
    (hmom : IsConstDensityMomentumAt P F fric vel pStart pEnd t) (x : ℝ) :
    IsIncompressibleMomentumAt P fric F.gravity
      (fun _ _ ↦ F.density) (fun _ t' ↦ vel t') (affinePipePressure P pStart pEnd) x t := by
  obtain ⟨hvel_t, heq⟩ := hmom
  refine ⟨hvel_t, (hasDerivAt_affinePipePressure P pStart pEnd x t).differentiableAt, ?_⟩
  rw [deriv_affinePipePressure, heq]; ring

/-- Exact equivalence between `IsConstDensityMomentumAt` and the existence of a spatial pressure
field matching `pStart t` and `pEnd t` that solves `IsIncompressibleMomentumAt` on $[0, L_a]$. -/
theorem isConstDensityMomentumAt_iff_exists_press
    (P : Pipe) (F : Fluid) (fric : ℝ) (vel pStart pEnd : ℝ → ℝ) (t : ℝ) :
    IsConstDensityMomentumAt P F fric vel pStart pEnd t ↔
      ∃ press : ℝ → ℝ → ℝ, press 0 t = pStart t ∧ press P.length t = pEnd t ∧
        ∀ x ∈ Set.Icc 0 P.length, IsIncompressibleMomentumAt P fric F.gravity
          (fun _ _ ↦ F.density) (fun _ t' ↦ vel t') press x t := by
  refine ⟨fun hmom ↦ ⟨affinePipePressure P pStart pEnd, affinePipePressure_zero P pStart pEnd t,
    affinePipePressure_length P pStart pEnd t,
    fun x _ ↦ isIncompressibleMomentumAt_affinePipePressure P F fric hmom x⟩, ?_⟩
  rintro ⟨press, h0, hL, hmom⟩
  obtain ⟨_, hvt, heq⟩ :=
    press_eq_affinePipePressure_and_isConstDensityMomentumAt_of_Icc P F fric hmom
  rw [h0, hL] at heq; exact ⟨hvt, heq⟩

/-! ### 4. Stationary Pipe Equations and Exact Closed-Form Solution -/

/-- Stationary constant-density 1D pipe momentum balance with zero temporal velocity derivative. -/
def IsStationaryMomentum (P : Pipe) (F : Fluid) (fric vel0 pStart0 pEnd0 : ℝ) : Prop :=
  (pEnd0 - pStart0) / P.length =
    -F.gravity * F.density * P.slope - pipeFrictionTerm fric P.diam F.density vel0

@[simp, grind =] theorem isStationaryMomentum_iff {P : Pipe} {F : Fluid}
    {fric vel0 pStart0 pEnd0 : ℝ} :
    IsStationaryMomentum P F fric vel0 pStart0 pEnd0 ↔ (pEnd0 - pStart0) / P.length =
      -F.gravity * F.density * P.slope - pipeFrictionTerm fric P.diam F.density vel0 := by rfl

/-- Explicit outlet-pressure characterization of `IsStationaryMomentum`. -/
theorem isStationaryMomentum_iff_pEnd_eq (P : Pipe) (F : Fluid)
    (fric vel0 pStart0 pEnd0 : ℝ) :
    IsStationaryMomentum P F fric vel0 pStart0 pEnd0 ↔ pEnd0 = pStart0 - P.length *
      (F.gravity * F.density * P.slope + pipeFrictionTerm fric P.diam F.density vel0) := by
  rw [isStationaryMomentum_iff, div_eq_iff P.length_ne_zero]
  constructor <;> intro h <;> linarith

/-- Equivalence between `IsConstDensityMomentumAt` on constant-in-time profiles and
`IsStationaryMomentum`. -/
theorem isConstDensityMomentumAt_const_iff (P : Pipe) (F : Fluid)
    (fric vel0 pStart0 pEnd0 t : ℝ) :
    IsConstDensityMomentumAt P F fric (fun _ ↦ vel0) (fun _ ↦ pStart0) (fun _ ↦ pEnd0) t ↔
      IsStationaryMomentum P F fric vel0 pStart0 pEnd0 := by
  rw [isConstDensityMomentumAt_iff, isStationaryMomentum_iff, deriv_const]
  exact ⟨fun ⟨_, h⟩ ↦ by linarith, fun h ↦ ⟨differentiableAt_const vel0, by linarith⟩⟩

/-- Reduction of `IsConstDensityMomentumAt` to `IsStationaryMomentum` when $v'(t) = 0$. -/
theorem isConstDensityMomentumAt_iff_isStationaryMomentum_of_deriv_eq_zero
    (P : Pipe) (F : Fluid) (fric : ℝ) {vel pStart pEnd : ℝ → ℝ} {t : ℝ}
    (hvel : DifferentiableAt ℝ vel t) (hdv : deriv vel t = 0) :
    IsConstDensityMomentumAt P F fric vel pStart pEnd t ↔
      IsStationaryMomentum P F fric (vel t) (pStart t) (pEnd t) := by
  rw [isConstDensityMomentumAt_iff, isStationaryMomentum_iff, hdv]
  exact ⟨fun ⟨_, h⟩ ↦ by linarith, fun h ↦ ⟨hvel, by linarith⟩⟩

/-- Pointwise stationary constant-density 1D pipe thermal energy equation bundled with spatial
differentiability of $T_0$ at $x$. -/
def IsStationaryThermalAt (P : Pipe) (F : Fluid) (vel0 : ℝ) (temp0 : ℝ → ℝ) (x : ℝ) :
    Prop :=
  DifferentiableAt ℝ temp0 x ∧
    vel0 * deriv temp0 x + pipeThermalLossRate P F F.density * (temp0 x - F.soilTemp) = 0

@[simp, grind =] theorem isStationaryThermalAt_iff {P : Pipe} {F : Fluid}
    {vel0 : ℝ} {temp0 : ℝ → ℝ} {x : ℝ} :
    IsStationaryThermalAt P F vel0 temp0 x ↔ DifferentiableAt ℝ temp0 x ∧
      vel0 * deriv temp0 x + pipeThermalLossRate P F F.density * (temp0 x - F.soilTemp) = 0 :=
  Iff.rfl

/-- Domain-wide stationary constant-density pipe thermal energy equation across $[0, L_a]$. -/
def IsStationaryThermalOn (P : Pipe) (F : Fluid) (vel0 : ℝ) (temp0 : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 P.length, IsStationaryThermalAt P F vel0 temp0 x

@[simp, grind =] theorem isStationaryThermalOn_iff {P : Pipe} {F : Fluid}
    {vel0 : ℝ} {temp0 : ℝ → ℝ} :
    IsStationaryThermalOn P F vel0 temp0 ↔
      ∀ x ∈ Set.Icc 0 P.length, IsStationaryThermalAt P F vel0 temp0 x := by rfl

/-- Equivalence between `IsConstDensityThermalEqAt` on time-independent profiles and
`IsStationaryThermalAt`. -/
theorem isConstDensityThermalEqAt_const_time_iff (P : Pipe) (F : Fluid)
    (vel0 : ℝ) (temp0 : ℝ → ℝ) (x t : ℝ) :
    IsConstDensityThermalEqAt P F (fun _ ↦ vel0) (fun x' _ ↦ temp0 x') x t ↔
      IsStationaryThermalAt P F vel0 temp0 x := by
  rw [isConstDensityThermalEqAt_iff, isStationaryThermalAt_iff, deriv_const, zero_add]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨differentiableAt_const (temp0 x), h⟩⟩

/-- Horizon-wide equivalence between `IsConstDensityThermalOn` on time-independent profiles and
`IsStationaryThermalOn` when $0 < t_{\mathrm{end}}$. -/
theorem isConstDensityThermalOn_const_time_iff (P : Pipe) (F : Fluid)
    {tEnd : ℝ} (htEnd : 0 < tEnd) (vel0 : ℝ) (temp0 : ℝ → ℝ) :
    IsConstDensityThermalOn P F tEnd (fun _ ↦ vel0) (fun x' _ ↦ temp0 x') ↔
      IsStationaryThermalOn P F vel0 temp0 :=
  ⟨fun ⟨_, h⟩ x hx ↦ (isConstDensityThermalEqAt_const_time_iff P F vel0 temp0 x 0).mp
      (h x hx 0 ⟨le_rfl, htEnd.le⟩),
   fun h ↦ ⟨htEnd, fun x hx t _ ↦
      (isConstDensityThermalEqAt_const_time_iff P F vel0 temp0 x t).mpr (h x hx)⟩⟩

/-- Closed-form exponential spatial temperature decay profile for stationary pipe flow. -/
noncomputable def stationaryTempCurve (P : Pipe) (F : Fluid) (vel0 tin x : ℝ) : ℝ :=
  F.soilTemp + (tin - F.soilTemp) * Real.exp (-(pipeThermalLossRate P F F.density / vel0) * x)

theorem stationaryTempCurve_def (P : Pipe) (F : Fluid) (vel0 tin x : ℝ) :
    stationaryTempCurve P F vel0 tin x = F.soilTemp +
      (tin - F.soilTemp) * Real.exp (-(pipeThermalLossRate P F F.density / vel0) * x) := by rfl
@[simp, grind =] theorem stationaryTempCurve_zero (P : Pipe) (F : Fluid) (vel0 tin : ℝ) :
    stationaryTempCurve P F vel0 tin 0 = tin := by simp [stationaryTempCurve_def]
@[simp, grind =] theorem stationaryTempCurve_soilTemp (P : Pipe) (F : Fluid) (vel0 x : ℝ) :
    stationaryTempCurve P F vel0 F.soilTemp x = F.soilTemp := by simp [stationaryTempCurve_def]

/-- Exact spatial derivative of `stationaryTempCurve` at any $x \in \mathbb{R}$. -/
theorem hasDerivAt_stationaryTempCurve (P : Pipe) (F : Fluid) (vel0 tin x : ℝ) :
    HasDerivAt (stationaryTempCurve P F vel0 tin)
      ((tin - F.soilTemp) * (Real.exp (-(pipeThermalLossRate P F F.density / vel0) * x) *
        (-(pipeThermalLossRate P F F.density / vel0)))) x := by
  set c : ℝ := -(pipeThermalLossRate P F F.density / vel0)
  have hexp : HasDerivAt (fun x' ↦ Real.exp (c * x')) (Real.exp (c * x) * (c * 1)) x :=
    ((hasDerivAt_id' x).const_mul c).exp
  rw [mul_one] at hexp
  exact (hexp.const_mul (tin - F.soilTemp)).const_add F.soilTemp

/-- For any nonzero velocity $v_0 \neq 0$, `stationaryTempCurve P F vel0 tin` solves
`IsStationaryThermalAt` at every $x \in \mathbb{R}$. -/
theorem isStationaryThermalAt_stationaryTempCurve (P : Pipe) (F : Fluid)
    {vel0 : ℝ} (hvel : vel0 ≠ 0) (tin x : ℝ) :
    IsStationaryThermalAt P F vel0 (stationaryTempCurve P F vel0 tin) x := by
  have hd := hasDerivAt_stationaryTempCurve P F vel0 tin x
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, stationaryTempCurve_def]
  have hscaled := congr_arg
    (fun z ↦ z * (tin - F.soilTemp) *
      Real.exp (-(pipeThermalLossRate P F F.density / vel0) * x))
    (mul_div_cancel₀ (pipeThermalLossRate P F F.density) hvel)
  linarith

/-- Uniqueness of the stationary pipe temperature profile (interior ODE + boundary continuity
form) on $[0, L_a]$ when $v_0 \neq 0$. -/
theorem eq_stationaryTempCurve_of_isStationaryThermalAt_Ioo (P : Pipe) (F : Fluid)
    {vel0 tin : ℝ} {temp0 : ℝ → ℝ} (hvel : vel0 ≠ 0) (h0 : temp0 0 = tin)
    (hcont : ContinuousOn temp0 (Set.Icc 0 P.length))
    (htemp : ∀ x ∈ Set.Ioo 0 P.length, IsStationaryThermalAt P F vel0 temp0 x) :
    ∀ x ∈ Set.Icc 0 P.length, temp0 x = stationaryTempCurve P F vel0 tin x := by
  set rate : ℝ := pipeThermalLossRate P F F.density / vel0
  set g : ℝ → ℝ := fun x ↦ (temp0 x - F.soilTemp) * Real.exp (rate * x)
  have hg_cont : ContinuousOn g (Set.Icc 0 P.length) := (hcont.sub continuousOn_const).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_deriv : ∀ x ∈ Set.Ioo 0 P.length, DifferentiableAt ℝ g x ∧ deriv g x = 0 := by
    intro x hx
    obtain ⟨hd_temp, hode⟩ := htemp x hx
    have hdt : deriv temp0 x = -rate * (temp0 x - F.soilTemp) := by
      rw [← mul_div_cancel_left₀ (deriv temp0 x) hvel, eq_neg_of_add_eq_zero_left hode]
      dsimp only [rate]; ring
    have hexp : HasDerivAt (fun x' ↦ Real.exp (rate * x')) (Real.exp (rate * x) * (rate * 1)) x :=
      ((hasDerivAt_id' x).const_mul rate).exp
    rw [mul_one] at hexp
    have hgd := (hd_temp.hasDerivAt.sub_const F.soilTemp).mul hexp
    have hzero : deriv temp0 x * Real.exp (rate * x) +
        (temp0 x - F.soilTemp) * (Real.exp (rate * x) * rate) = 0 := by rw [hdt]; ring
    rw [hzero] at hgd; exact ⟨hgd.differentiableAt, hgd.deriv⟩
  intro x hx
  have hx_eq := eq_at_zero_of_deriv_eq_zero_Ioo hg_cont hg_deriv x hx
  dsimp only [g] at hx_eq; rw [h0, mul_zero, Real.exp_zero, mul_one] at hx_eq
  have hmul_exp := congr_arg (· * Real.exp (-rate * x)) hx_eq
  have hexp_cancel : Real.exp (rate * x) * Real.exp (-rate * x) = 1 := by
    have hsum : rate * x + -rate * x = 0 := by ring
    rw [← Real.exp_add, hsum, Real.exp_zero]
  have hprod_eq : (temp0 x - F.soilTemp) * Real.exp (rate * x) * Real.exp (-rate * x) =
      (temp0 x - F.soilTemp) * (Real.exp (rate * x) * Real.exp (-rate * x)) := by ring
  rw [hprod_eq, hexp_cancel, mul_one] at hmul_exp
  rw [stationaryTempCurve_def]; dsimp only [rate] at hmul_exp; linarith

/-- Uniqueness of the stationary pipe temperature profile on $[0, L_a]$ when $v_0 \neq 0$ and
`IsStationaryThermalAt` holds across $[0, L_a]$. -/
theorem eq_stationaryTempCurve_of_isStationaryThermalAt_Icc (P : Pipe) (F : Fluid)
    {vel0 tin : ℝ} {temp0 : ℝ → ℝ} (hvel : vel0 ≠ 0) (h0 : temp0 0 = tin)
    (htemp : ∀ x ∈ Set.Icc 0 P.length, IsStationaryThermalAt P F vel0 temp0 x) :
    ∀ x ∈ Set.Icc 0 P.length, temp0 x = stationaryTempCurve P F vel0 tin x :=
  eq_stationaryTempCurve_of_isStationaryThermalAt_Ioo P F hvel h0
    (fun x hx ↦ (htemp x hx).1.continuousAt.continuousWithinAt)
    (fun x hx ↦ htemp x (Set.Ioo_subset_Icc_self hx))

/-- Physical interval containment for forward stationary flow ($v_0 > 0$, $x \ge 0$,
$T_{\mathrm{in}} \ge T_{\mathrm{soil}}$). -/
theorem stationaryTempCurve_mem_Icc_of_soilTemp_le (P : Pipe) (F : Fluid)
    {vel0 tin x : ℝ} (hvel : 0 < vel0) (htin : F.soilTemp ≤ tin) (hx : 0 ≤ x) :
    stationaryTempCurve P F vel0 tin x ∈ Set.Icc F.soilTemp tin := by
  rw [stationaryTempCurve_def]
  have hrate : 0 ≤ pipeThermalLossRate P F F.density / vel0 :=
    div_nonneg (pipeThermalLossRate_constDensity_nonneg P F) hvel.le
  have hexp_pos : 0 < Real.exp (-(pipeThermalLossRate P F F.density / vel0) * x) := Real.exp_pos _
  have hexp_le : Real.exp (-(pipeThermalLossRate P F F.density / vel0) * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hdiff : 0 ≤ tin - F.soilTemp := sub_nonneg.mpr htin
  exact ⟨by linarith [mul_nonneg hdiff hexp_pos.le],
    by linarith [mul_le_mul_of_nonneg_left hexp_le hdiff]⟩

/-! ### 5. Concrete Physical Instantiations and Joint Non-Vacuity -/

/-- Standard liquid water and ambient soil parameters for district heating operation
($\rho = 1000\,\mathrm{kg/m^3}$, $c_p = 4180\,\mathrm{J/(kg\cdot K)}$,
$g = 9.81\,\mathrm{m/s^2}$, $T_{\mathrm{soil}} = 280\,\mathrm{K}$). -/
def standardWaterFluid : Fluid where
  density := 1000
  heatCapacity := 4180
  gravity := 9.81
  soilTemp := 280
  density_pos := by norm_num
  heatCapacity_pos := by norm_num

@[simp, grind =] theorem standardWaterFluid_density : standardWaterFluid.density = 1000 := by rfl
@[simp, grind =] theorem standardWaterFluid_heatCapacity :
    standardWaterFluid.heatCapacity = 4180 := by rfl
@[simp, grind =] theorem standardWaterFluid_gravity : standardWaterFluid.gravity = 9.81 := by rfl
@[simp, grind =] theorem standardWaterFluid_soilTemp : standardWaterFluid.soilTemp = 280 := by rfl

/-- Representative insulated district heating pipe ($L = 150\,\mathrm{m}$, $D = 0.2\,\mathrm{m}$,
$k = 10^{-4}\,\mathrm{m}$, $h' = 0$, $U = 0.5\,\mathrm{W/(m^2\cdot K)}$). -/
def samplePipe : Pipe where
  length := 150
  diam := 0.2
  roughness := 0.0001
  slope := 0
  heatTransfer := 0.5
  length_pos := by norm_num
  diam_pos := by norm_num
  roughness_pos := by norm_num
  heatTransfer_nonneg := by norm_num

@[simp, grind =] theorem samplePipe_length : samplePipe.length = 150 := by rfl
@[simp, grind =] theorem samplePipe_diam : samplePipe.diam = 0.2 := by rfl
@[simp, grind =] theorem samplePipe_roughness : samplePipe.roughness = 0.0001 := by rfl
@[simp, grind =] theorem samplePipe_slope : samplePipe.slope = 0 := by rfl
@[simp, grind =] theorem samplePipe_heatTransfer : samplePipe.heatTransfer = 0.5 := by rfl

/-- Strict positivity of the Nikuradse friction factor for `samplePipe`. -/
theorem samplePipe_friction_pos : 0 < samplePipe.friction :=
  samplePipe.friction_pos (by norm_num [samplePipe_roughness, samplePipe_diam])

/-- Strict positivity of the constant-density thermal loss rate on `samplePipe` and
`standardWaterFluid`. -/
theorem samplePipe_thermalLossRate_pos :
    0 < pipeThermalLossRate samplePipe standardWaterFluid standardWaterFluid.density :=
  pipeThermalLossRate_constDensity_pos standardWaterFluid
    (by norm_num [samplePipe_heatTransfer])

/-- Joint non-vacuity of the unsteady PDE and stationary ODE pipe hierarchy on `samplePipe`
and `standardWaterFluid` over any positive horizon `0 < tEnd` with positive velocity, strict
friction pressure drop, and strict axial cooling toward soil temperature. -/
theorem exists_nontrivial_pipe_flow_solution {tEnd : ℝ} (htEnd : 0 < tEnd) :
    ∃ (vel pStart pEnd : ℝ → ℝ) (press temp : ℝ → ℝ → ℝ),
      0 < vel 0 ∧ pEnd 0 < pStart 0 ∧
        standardWaterFluid.soilTemp < temp samplePipe.length 0 ∧
        temp samplePipe.length 0 < temp 0 0 ∧
        IsConstDensityMomentumOn samplePipe standardWaterFluid samplePipe.friction tEnd
          vel pStart pEnd ∧
        IsConstDensityThermalOn samplePipe standardWaterFluid tEnd vel temp ∧
        IsStationaryMomentum samplePipe standardWaterFluid samplePipe.friction
          (vel 0) (pStart 0) (pEnd 0) ∧
        IsStationaryThermalOn samplePipe standardWaterFluid (vel 0) (fun x ↦ temp x 0) ∧
        ∀ x ∈ Set.Icc 0 samplePipe.length, ∀ t ∈ Set.Icc 0 tEnd,
          IsContinuityEqAt (fun _ _ ↦ standardWaterFluid.density) (fun _ t' ↦ vel t') x t ∧
            IsCompressibleMomentumEqAt samplePipe samplePipe.friction
              standardWaterFluid.gravity (fun _ _ ↦ standardWaterFluid.density)
              (fun _ t' ↦ vel t') press x t ∧
            IsIncompressibleEqAt (fun _ _ ↦ standardWaterFluid.density)
              (fun _ t' ↦ vel t') x t := by
  let vel0 : ℝ := 2
  let pIn : ℝ := 600000
  let tIn : ℝ := 360
  let pOut : ℝ := pIn - samplePipe.length *
    (standardWaterFluid.gravity * standardWaterFluid.density * samplePipe.slope +
      pipeFrictionTerm samplePipe.friction samplePipe.diam standardWaterFluid.density vel0)
  let temp0 : ℝ → ℝ := stationaryTempCurve samplePipe standardWaterFluid vel0 tIn
  have hstat_mom : IsStationaryMomentum samplePipe standardWaterFluid
      samplePipe.friction vel0 pIn pOut :=
    (isStationaryMomentum_iff_pEnd_eq samplePipe standardWaterFluid
      samplePipe.friction vel0 pIn pOut).mpr rfl
  have hfric_pos := pipeFrictionTerm_pos samplePipe_friction_pos samplePipe.diam_pos
    standardWaterFluid.density_pos (by norm_num : (0 : ℝ) < vel0)
  have hp_lt : pOut < pIn := by
    dsimp only [pOut]; rw [samplePipe_slope, mul_zero, zero_add]
    nlinarith [samplePipe.length_pos]
  have harg_neg :
      -(pipeThermalLossRate samplePipe standardWaterFluid standardWaterFluid.density / vel0) *
        samplePipe.length < 0 := by
    nlinarith [div_pos samplePipe_thermalLossRate_pos (by norm_num : (0 : ℝ) < vel0),
      samplePipe.length_pos]
  have hdiff : 0 < tIn - standardWaterFluid.soilTemp := by
    rw [standardWaterFluid_soilTemp]; norm_num [tIn]
  have htemp_gt : standardWaterFluid.soilTemp < temp0 samplePipe.length := by
    dsimp only [temp0]; rw [stationaryTempCurve_def]
    linarith [mul_pos hdiff (Real.exp_pos (-(pipeThermalLossRate samplePipe standardWaterFluid
      standardWaterFluid.density / vel0) * samplePipe.length))]
  have htemp_lt : temp0 samplePipe.length < temp0 0 := by
    dsimp only [temp0]; rw [stationaryTempCurve_zero, stationaryTempCurve_def]
    linarith [mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr harg_neg) hdiff]
  refine ⟨fun _ ↦ vel0, fun _ ↦ pIn, fun _ ↦ pOut,
    affinePipePressure samplePipe (fun _ ↦ pIn) (fun _ ↦ pOut), fun x _ ↦ temp0 x,
    by norm_num [vel0], hp_lt, htemp_gt, htemp_lt,
    ⟨htEnd, fun t _ ↦ (isConstDensityMomentumAt_const_iff samplePipe standardWaterFluid
      samplePipe.friction vel0 pIn pOut t).mpr hstat_mom⟩,
    ⟨htEnd, fun x _ t _ ↦ (isConstDensityThermalEqAt_const_time_iff samplePipe standardWaterFluid
      vel0 temp0 x t).mpr (isStationaryThermalAt_stationaryTempCurve samplePipe
        standardWaterFluid (by norm_num : vel0 ≠ 0) tIn x)⟩,
    hstat_mom,
    fun x _ ↦ isStationaryThermalAt_stationaryTempCurve samplePipe standardWaterFluid
      (by norm_num : vel0 ≠ 0) tIn x, fun x _ t _ ↦ ?_⟩
  have hcd_mom := (isConstDensityMomentumAt_const_iff samplePipe standardWaterFluid
    samplePipe.friction vel0 pIn pOut t).mpr hstat_mom
  have hinc_eq : IsIncompressibleEqAt (fun _ _ ↦ standardWaterFluid.density)
      (fun _ _ ↦ vel0) x t := ⟨differentiableAt_const _, differentiableAt_const _, by simp⟩
  exact (compressible_euler_iff_incompressible_euler samplePipe samplePipe.friction
    standardWaterFluid.gravity standardWaterFluid.density_pos).mpr
    ⟨hinc_eq, isIncompressibleContinuityAt_const_space (fun _ ↦ vel0) x t,
      isIncompressibleMomentumAt_affinePipePressure samplePipe standardWaterFluid
        samplePipe.friction hcd_mom x⟩

end Papers.arxiv_1910_06453

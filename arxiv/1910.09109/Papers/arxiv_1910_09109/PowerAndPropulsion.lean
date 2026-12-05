module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Taheri, John L. Junkins, Ilya
   Kolmanovsky, Anouck Girard, "A Novel Approach for Optimal Trajectory Design with Multiple
   Operation Modes of Propulsion System, Part 1", arXiv:1910.09109 (v1),
   https://arxiv.org/abs/1910.09109. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fintype.Sum
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic


/-!
# Heliocentric Power, VIVT Propulsion, LVLH Frame, and MEE Equations of Motion

Formalization of the spacecraft power subsystem, variable-$I_{\mathrm{sp}}$, variable-thrust (VIVT)
propulsion model, osculating Local Vertical Local Horizontal (LVLH) frame, $N$-body planetary
perturbation accelerations, and modified equinoctial orbital element (MEE) equations of motion
from `arXiv:1910.09109v1` (Section 2, `ProblemFormulation.tex`).

## Main declarations

1. **Solar array & PPU power subsystem**:
   - `Papers.arxiv_1910_09109.SolarArray`, `Papers.arxiv_1910_09109.SpacecraftPpuLoad`,
     `Papers.arxiv_1910_09109.solarRadialFactor`,
     `Papers.arxiv_1910_09109.solarRadialFactor_one_eq_one_iff`,
     `Papers.arxiv_1910_09109.inverseSquareSolarArray`,
     `Papers.arxiv_1910_09109.laipertSolarArray`,
     `Papers.arxiv_1910_09109.solarRadialFactor_laipert_one`,
     `Papers.arxiv_1910_09109.solarRadialFactor_laipert_half_au`,
     `Papers.arxiv_1910_09109.contDiffOn_solarRadialFactor`,
     `Papers.arxiv_1910_09109.solarDegradation`,
     `Papers.arxiv_1910_09109.solarDegradation_strictAnti`,
     `Papers.arxiv_1910_09109.solarArrayPower`,
     `Papers.arxiv_1910_09109.spacecraftPpuPower`,
     `Papers.arxiv_1910_09109.availablePower`,
     `Papers.arxiv_1910_09109.availablePower_lt_zeroDecay`
2. **Variable-$I_{\mathrm{sp}}$, variable-thrust (VIVT) engine**:
   - `Papers.arxiv_1910_09109.VivtThruster`, `Papers.arxiv_1910_09109.exhaustVelocity`,
     `Papers.arxiv_1910_09109.vivtThrust`, `Papers.arxiv_1910_09109.vivtPropulsiveAccel`,
     `Papers.arxiv_1910_09109.vivtMassRate`,
     `Papers.arxiv_1910_09109.IsAdmissibleVivtControl`,
     `Papers.arxiv_1910_09109.norm_vivtPropulsiveAccel`,
     `Papers.arxiv_1910_09109.vivtMassRate_eq_neg_thrust_div`,
     `Papers.arxiv_1910_09109.kineticJetPower_eq`,
     `Papers.arxiv_1910_09109.vivtThrust_bounds`,
     `Papers.arxiv_1910_09109.vivtThrust_strictMono_power`,
     `Papers.arxiv_1910_09109.vivtThrust_strictAntiOn_exhaustVel`,
     `Papers.arxiv_1910_09109.abs_vivtMassRate_strictAntiOn`
3. **Osculating LVLH frame & $\mathrm{SO}(3)$ direction cosine matrix**:
   - `Papers.arxiv_1910_09109.vecCross`, `Papers.arxiv_1910_09109.lvlhRadial`,
     `Papers.arxiv_1910_09109.lvlhNormal`, `Papers.arxiv_1910_09109.lvlhTransverse`,
     `Papers.arxiv_1910_09109.inertialToLvlhMatrix`,
     `Papers.arxiv_1910_09109.orthonormal_lvlhFrame`,
     `Papers.arxiv_1910_09109.inertialToLvlhMatrix_mem_orthogonalGroup`,
     `Papers.arxiv_1910_09109.det_inertialToLvlhMatrix`,
     `Papers.arxiv_1910_09109.inertialToLvlhMatrix_mem_specialOrthogonalGroup`,
     `Papers.arxiv_1910_09109.norm_inertialToLvlhMatrix_mulVec`
4. **Secondary-body perturbations, MEE kinematics, & equations of motion**:
   - `Papers.arxiv_1910_09109.SecondaryBody`,
     `Papers.arxiv_1910_09109.secondaryBodyInertialAccel`,
     `Papers.arxiv_1910_09109.secondaryBodyLvlhAccel`,
     `Papers.arxiv_1910_09109.norm_secondaryBodyLvlhAccel_le`,
     `Papers.arxiv_1910_09109.meePosition`, `Papers.arxiv_1910_09109.norm_meePosition`,
     `Papers.arxiv_1910_09109.meeVelocity`,
     `Papers.arxiv_1910_09109.vecCross_meePosition_meeVelocity`,
     `Papers.arxiv_1910_09109.vecCross_meePosition_meeVelocity_ne_zero`,
     `Papers.arxiv_1910_09109.meeDrift`, `Papers.arxiv_1910_09109.meeControlMat`,
     `Papers.arxiv_1910_09109.meeStateRHS`, `Papers.arxiv_1910_09109.totalLvlhAccel`,
     `Papers.arxiv_1910_09109.vivtStateMassRHS`,
     `Papers.arxiv_1910_09109.exists_earthDeparture_vivt_witness`

## Source correspondence

From `ProblemFormulation.tex` (Section 2, `arXiv:1910.09109v1`):
- Eqs. (1)–(5) and Figure 1: `SolarArray`, `SpacecraftPpuLoad`, `solarRadialFactor`,
  `inverseSquareSolarArray`, `laipertSolarArray`, `solarDegradation`, `solarArrayPower`,
  `spacecraftPpuPower`, `availablePower`.
- Eqs. (6)–(9): `VivtThruster`, `exhaustVelocity`, `vivtThrust`, `vivtPropulsiveAccel`,
  `vivtMassRate`, `IsAdmissibleVivtControl`.
- Eqs. (10)–(11): `vecCross`, `lvlhRadial`, `lvlhNormal`, `lvlhTransverse`,
  `inertialToLvlhMatrix`, `SecondaryBody`, `secondaryBodyInertialAccel`, `secondaryBodyLvlhAccel`.
- Eqs. (12)–(15) and MEE kinematics: `meePosition`, `meeVelocity`, `meeDrift`, `meeControlMat`,
  `meeStateRHS`, `totalLvlhAccel`, `vivtStateMassRHS`.
-/

public section

open Matrix

noncomputable section

namespace Papers.arxiv_1910_09109

/-! ### 1. Solar Array and Power Subsystem -/

/-- Parametric specification of a heliocentric solar array: beginning-of-life power `p0Bol` at
$1\ \mathrm{AU}$, annual degradation fraction `sigma`, and rational distance-variation coefficients
`a1, ..., a5`. -/
@[ext]
structure SolarArray where
  /-- Beginning-of-life array output power at $1\ \mathrm{AU}$. -/
  p0Bol : ℝ
  /-- Annual solar-cell degradation fraction per year. -/
  sigma : ℝ
  /-- Numerator constant coefficient in the radial intensity factor. -/
  a1 : ℝ
  /-- Numerator $r^{-1}$ coefficient in the radial intensity factor. -/
  a2 : ℝ
  /-- Numerator $r^{-2}$ coefficient in the radial intensity factor. -/
  a3 : ℝ
  /-- Denominator linear coefficient in the radial intensity factor. -/
  a4 : ℝ
  /-- Denominator quadratic coefficient in the radial intensity factor. -/
  a5 : ℝ

/-- Parametric specification of the spacecraft Power Processing Unit (PPU) and non-propulsive
subsystem load as an inverse-power polynomial in heliocentric distance. -/
@[ext]
structure SpacecraftPpuLoad where
  /-- Constant baseline PPU and bus power draw. -/
  d1 : ℝ
  /-- Distance-reciprocal $r^{-1}$ power draw coefficient. -/
  d2 : ℝ
  /-- Inverse-square $r^{-2}$ power draw coefficient. -/
  d3 : ℝ

/-- Radial solar-intensity and cell-efficiency factor $\phi(r)$ as a function of heliocentric
distance $r$ (in $\mathrm{AU}$). -/
@[expose] def solarRadialFactor (spec : SolarArray) (r : ℝ) : ℝ :=
  (1 / r ^ 2) *
    ((spec.a1 + spec.a2 / r + spec.a3 / r ^ 2) / (1 + spec.a4 * r + spec.a5 * r ^ 2))

/-- Definitional unfolding of `solarRadialFactor`. -/
theorem solarRadialFactor_def (spec : SolarArray) (r : ℝ) :
    solarRadialFactor spec r =
      (1 / r ^ 2) *
        ((spec.a1 + spec.a2 / r + spec.a3 / r ^ 2) / (1 + spec.a4 * r + spec.a5 * r ^ 2)) :=
  rfl

/-- Evaluation of the radial solar factor at $r = 1\ \mathrm{AU}$. -/
@[simp]
theorem solarRadialFactor_one (spec : SolarArray) :
    solarRadialFactor spec 1 =
      (spec.a1 + spec.a2 + spec.a3) / (1 + spec.a4 + spec.a5) := by
  simp [solarRadialFactor]

/-- Unit normalization $\phi(1) = 1$ at $r = 1\ \mathrm{AU}$ holds if and only if the five fitting
coefficients satisfy $A_1 + A_2 + A_3 - A_4 - A_5 = 1$, provided $1 + A_4 + A_5 \neq 0$. -/
theorem solarRadialFactor_one_eq_one_iff (spec : SolarArray)
    (hden : 1 + spec.a4 + spec.a5 ≠ 0) :
    solarRadialFactor spec 1 = 1 ↔
      spec.a1 + spec.a2 + spec.a3 - spec.a4 - spec.a5 = 1 := by
  rw [solarRadialFactor_one, div_eq_one_iff_eq hden]
  constructor <;> intro h <;> linarith

/-- Pure inverse-square solar array specification with $A_1 = 1$ and $A_2 = A_3 = A_4 = A_5 = 0$. -/
@[expose] def inverseSquareSolarArray (p0 sigma : ℝ) : SolarArray where
  p0Bol := p0
  sigma := sigma
  a1 := 1
  a2 := 0
  a3 := 0
  a4 := 0
  a5 := 0

/-- Definitional unfolding of `inverseSquareSolarArray`. -/
theorem inverseSquareSolarArray_def (p0 sigma : ℝ) :
    inverseSquareSolarArray p0 sigma = ⟨p0, sigma, 1, 0, 0, 0, 0⟩ :=
  rfl

/-- Beginning-of-life power field of `inverseSquareSolarArray`. -/
@[simp]
theorem inverseSquareSolarArray_p0Bol (p0 sigma : ℝ) :
    (inverseSquareSolarArray p0 sigma).p0Bol = p0 :=
  rfl

/-- Annual degradation fraction field of `inverseSquareSolarArray`. -/
@[simp]
theorem inverseSquareSolarArray_sigma (p0 sigma : ℝ) :
    (inverseSquareSolarArray p0 sigma).sigma = sigma :=
  rfl

/-- For `inverseSquareSolarArray`, the radial factor reduces to $1 / r^2$ for every
$r \in \mathbb{R}$. -/
@[simp]
theorem solarRadialFactor_inverseSquare (p0 sigma r : ℝ) :
    solarRadialFactor (inverseSquareSolarArray p0 sigma) r = 1 / r ^ 2 := by
  simp [solarRadialFactor, inverseSquareSolarArray]

/-- Empirical Laipert solar-array radial model ($A_1 = 1.321$, $A_2 = -0.108$,
$A_3 = -0.117$, $A_4 = 0.108$, $A_5 = -0.013$) used in the Section 2.1 comparison against
$1 / r^2$. -/
@[expose] def laipertSolarArray (p0 sigma : ℝ) : SolarArray where
  p0Bol := p0
  sigma := sigma
  a1 := 1321 / 1000
  a2 := -108 / 1000
  a3 := -117 / 1000
  a4 := 108 / 1000
  a5 := -13 / 1000

/-- Definitional unfolding of `laipertSolarArray`. -/
theorem laipertSolarArray_def (p0 sigma : ℝ) :
    laipertSolarArray p0 sigma =
      ⟨p0, sigma, 1321 / 1000, -108 / 1000, -117 / 1000, 108 / 1000, -13 / 1000⟩ :=
  rfl

/-- At $r = 1\ \mathrm{AU}$, the empirical Laipert radial factor equals $1096 / 1095$, within
$0.1\%$ of unit normalization. -/
theorem solarRadialFactor_laipert_one (p0 sigma : ℝ) :
    solarRadialFactor (laipertSolarArray p0 sigma) 1 = 1096 / 1095 := by
  rw [solarRadialFactor_one]
  norm_num [laipertSolarArray]

/-- At $r = 0.5\ \mathrm{AU}$, the empirical Laipert radial factor evaluates to
$10192 / 4203 < 3$, exhibiting more than $25\%$ sub-inverse-square power reduction relative to
$(1 / 2)^{-2} = 4$. -/
theorem solarRadialFactor_laipert_half_au (p0 sigma : ℝ) :
    solarRadialFactor (laipertSolarArray p0 sigma) (1 / 2) = 10192 / 4203 ∧
      solarRadialFactor (laipertSolarArray p0 sigma) (1 / 2) <
        (3 / 4 : ℝ) * solarRadialFactor (inverseSquareSolarArray p0 sigma) (1 / 2) := by
  have hval : solarRadialFactor (laipertSolarArray p0 sigma) (1 / 2) = 10192 / 4203 := by
    rw [solarRadialFactor_def]
    norm_num [laipertSolarArray]
  refine ⟨hval, ?_⟩
  rw [hval, solarRadialFactor_inverseSquare]
  norm_num

/-- Rational clearing identity for `solarRadialFactor` away from $r = 0$. -/
theorem solarRadialFactor_eq_div (spec : SolarArray) {r : ℝ} (hr : r ≠ 0) :
    solarRadialFactor spec r =
      (spec.a1 * r ^ 2 + spec.a2 * r + spec.a3) /
        (r ^ 4 * (1 + spec.a4 * r + spec.a5 * r ^ 2)) := by
  rw [solarRadialFactor]
  field_simp

/-- Cleared polynomial product identity for `solarRadialFactor` away from denominator roots. -/
theorem solarRadialFactor_mul_denom (spec : SolarArray) {r : ℝ} (hr : r ≠ 0)
    (hden : 1 + spec.a4 * r + spec.a5 * r ^ 2 ≠ 0) :
    solarRadialFactor spec r * (r ^ 4 * (1 + spec.a4 * r + spec.a5 * r ^ 2)) =
      spec.a1 * r ^ 2 + spec.a2 * r + spec.a3 := by
  rw [solarRadialFactor_eq_div spec hr, div_mul_cancel₀]
  exact mul_ne_zero (pow_ne_zero 4 hr) hden

/-- Positivity of `solarRadialFactor` when both numerator and denominator polynomials are positive
and $r \neq 0$. -/
theorem solarRadialFactor_pos (spec : SolarArray) {r : ℝ} (hr : r ≠ 0)
    (hnum : 0 < spec.a1 * r ^ 2 + spec.a2 * r + spec.a3)
    (hden : 0 < 1 + spec.a4 * r + spec.a5 * r ^ 2) :
    0 < solarRadialFactor spec r := by
  rw [solarRadialFactor_eq_div spec hr]
  have hr4 : 0 < r ^ 4 := by
    have hsq : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    have h4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
    rw [h4]
    exact sq_pos_of_pos hsq
  exact div_pos hnum (mul_pos hr4 hden)

/-- Higher-order differentiability (`ContDiffOn ℝ n`) of `solarRadialFactor` on any set avoiding
$r = 0$ and the roots of $1 + A_4 r + A_5 r^2$. -/
theorem contDiffOn_solarRadialFactor (spec : SolarArray) (n : WithTop ℕ∞)
    {s : Set ℝ} (hs : ∀ r ∈ s, r ≠ 0 ∧ 1 + spec.a4 * r + spec.a5 * r ^ 2 ≠ 0) :
    ContDiffOn ℝ n (solarRadialFactor spec) s := by
  have hcongr : Set.EqOn (solarRadialFactor spec)
      (fun r : ℝ => (spec.a1 * r ^ 2 + spec.a2 * r + spec.a3) /
        (r ^ 4 * (1 + spec.a4 * r + spec.a5 * r ^ 2))) s :=
    fun r hr => solarRadialFactor_eq_div spec (hs r hr).1
  refine ContDiffOn.congr ?_ hcongr
  refine ContDiffOn.div ?_ ?_ fun r hr => mul_ne_zero (pow_ne_zero 4 (hs r hr).1) (hs r hr).2
  · exact ((contDiffOn_const.mul (contDiffOn_id.pow 2)).add
      (contDiffOn_const.mul contDiffOn_id)).add contDiffOn_const
  · exact (contDiffOn_id.pow 4).mul
      ((contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).add
        (contDiffOn_const.mul (contDiffOn_id.pow 2)))

/-- Time-dependent solar-array degradation factor $\psi(\tau) = (1 - \sigma)^{\tau}$ for annual
decay fraction $\sigma < 1$ and elapsed flight time $\tau$ in years. -/
@[expose] def solarDegradation (sigma tau : ℝ) : ℝ :=
  (1 - sigma) ^ tau

/-- Definitional unfolding of `solarDegradation`. -/
theorem solarDegradation_def (sigma tau : ℝ) :
    solarDegradation sigma tau = (1 - sigma) ^ tau :=
  rfl

/-- Zero annual decay ($\sigma = 0$) leaves the degradation factor identically equal to $1$. -/
@[simp]
theorem solarDegradation_zero_left (tau : ℝ) :
    solarDegradation 0 tau = 1 := by
  simp [solarDegradation]

/-- At launch ($\tau = 0$), the solar-array degradation factor equals $1$. -/
@[simp]
theorem solarDegradation_zero_right (sigma : ℝ) :
    solarDegradation sigma 0 = 1 := by
  simp [solarDegradation]

/-- Strict positivity of `solarDegradation` whenever $\sigma < 1$. -/
theorem solarDegradation_pos {sigma : ℝ} (hsigma : sigma < 1) (tau : ℝ) :
    0 < solarDegradation sigma tau :=
  Real.rpow_pos_of_pos (sub_pos.mpr hsigma) tau

/-- Upper bound $\psi(\tau) \le 1$ for $0 \le \sigma < 1$ and $\tau \ge 0$. -/
theorem solarDegradation_le_one {sigma tau : ℝ} (hsigma0 : 0 ≤ sigma) (hsigma1 : sigma < 1)
    (htau : 0 ≤ tau) :
    solarDegradation sigma tau ≤ 1 :=
  Real.rpow_le_one (sub_nonneg.mpr (le_of_lt hsigma1)) (sub_le_self 1 hsigma0) htau

/-- Strict bound $\psi(\tau) < 1$ under positive decay rate $0 < \sigma < 1$ and positive
elapsed time $\tau > 0$. -/
theorem solarDegradation_lt_one_of_pos {sigma tau : ℝ} (hsigma0 : 0 < sigma)
    (hsigma1 : sigma < 1) (htau : 0 < tau) :
    solarDegradation sigma tau < 1 :=
  Real.rpow_lt_one (sub_nonneg.mpr (le_of_lt hsigma1)) (sub_lt_self 1 hsigma0) htau

/-- Strict monotone decay of `solarDegradation` in elapsed time $\tau$ for $0 < \sigma < 1$. -/
theorem solarDegradation_strictAnti {sigma : ℝ} (hsigma0 : 0 < sigma) (hsigma1 : sigma < 1) :
    StrictAnti (solarDegradation sigma) :=
  fun _ _ htau =>
    Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr hsigma1) (sub_lt_self 1 hsigma0) htau

/-- Total electric power generated by the solar arrays at elapsed time $\tau$ and distance $r$. -/
@[expose] def solarArrayPower (spec : SolarArray) (tau r : ℝ) : ℝ :=
  solarDegradation spec.sigma tau * solarRadialFactor spec r * spec.p0Bol

/-- Definitional unfolding of `solarArrayPower`. -/
theorem solarArrayPower_def (spec : SolarArray) (tau r : ℝ) :
    solarArrayPower spec tau r =
      solarDegradation spec.sigma tau * solarRadialFactor spec r * spec.p0Bol :=
  rfl

/-- At $\tau = 0$, generated solar-array power simplifies to $\phi(r) P_{0,\mathrm{BOL}}$. -/
@[simp]
theorem solarArrayPower_zero_tau (spec : SolarArray) (r : ℝ) :
    solarArrayPower spec 0 r = solarRadialFactor spec r * spec.p0Bol := by
  simp [solarArrayPower]

/-- When $\sigma = 0$, generated solar-array power simplifies to $\phi(r) P_{0,\mathrm{BOL}}$. -/
theorem solarArrayPower_zero_sigma (spec : SolarArray) (hsigma : spec.sigma = 0)
    (tau r : ℝ) :
    solarArrayPower spec tau r = solarRadialFactor spec r * spec.p0Bol := by
  simp [solarArrayPower, hsigma]

/-- Power consumed by the spacecraft PPU and non-propulsive subsystems at distance $r$. -/
@[expose] def spacecraftPpuPower (load : SpacecraftPpuLoad) (r : ℝ) : ℝ :=
  load.d1 + load.d2 / r + load.d3 / r ^ 2

/-- Definitional unfolding of `spacecraftPpuPower`. -/
theorem spacecraftPpuPower_def (load : SpacecraftPpuLoad) (r : ℝ) :
    spacecraftPpuPower load r = load.d1 + load.d2 / r + load.d3 / r ^ 2 :=
  rfl

/-- Constant-PPU simplification when $D_2 = D_3 = 0$. -/
@[simp]
theorem spacecraftPpuPower_const (d1 r : ℝ) :
    spacecraftPpuPower ⟨d1, 0, 0⟩ r = d1 := by
  simp [spacecraftPpuPower]

/-- Constant-PPU simplification from explicit vanishing hypotheses $D_2 = 0$ and $D_3 = 0$. -/
theorem spacecraftPpuPower_eq_d1_of_zero (load : SpacecraftPpuLoad)
    (hd2 : load.d2 = 0) (hd3 : load.d3 = 0) (r : ℝ) :
    spacecraftPpuPower load r = load.d1 := by
  simp [spacecraftPpuPower, hd2, hd3]

/-- Net available power $P_{\mathrm{ava}}(\tau, r) = P_{\mathrm{SA}}(\tau, r) - P_{\mathrm{s/c}}(r)$
deliverable to the electric propulsion system. -/
@[expose] def availablePower (spec : SolarArray) (load : SpacecraftPpuLoad) (tau r : ℝ) : ℝ :=
  solarArrayPower spec tau r - spacecraftPpuPower load r

/-- Definitional unfolding of `availablePower`. -/
theorem availablePower_def (spec : SolarArray) (load : SpacecraftPpuLoad) (tau r : ℝ) :
    availablePower spec load tau r = solarArrayPower spec tau r - spacecraftPpuPower load r :=
  rfl

/-- Undegraded available power at $\tau = 0$. -/
@[simp]
theorem availablePower_zero_tau (spec : SolarArray) (load : SpacecraftPpuLoad) (r : ℝ) :
    availablePower spec load 0 r =
      solarRadialFactor spec r * spec.p0Bol - spacecraftPpuPower load r := by
  simp [availablePower]

/-- Nonzero solar-array degradation ($0 < \sigma < 1$) strictly reduces available thruster power at
any positive elapsed time $\tau > 0$ when $\phi(r) > 0$ and $P_{0,\mathrm{BOL}} > 0$. -/
theorem availablePower_lt_zeroDecay (spec : SolarArray) (load : SpacecraftPpuLoad)
    {tau r : ℝ} (hsigma0 : 0 < spec.sigma) (hsigma1 : spec.sigma < 1) (htau : 0 < tau)
    (hrad : 0 < solarRadialFactor spec r) (hp0 : 0 < spec.p0Bol) :
    availablePower spec load tau r < availablePower spec load 0 r := by
  rw [availablePower_def, availablePower_zero_tau, solarArrayPower_def]
  have hdeg : solarDegradation spec.sigma tau < 1 :=
    solarDegradation_lt_one_of_pos hsigma0 hsigma1 htau
  have hprod : solarDegradation spec.sigma tau * solarRadialFactor spec r * spec.p0Bol <
      solarRadialFactor spec r * spec.p0Bol := by
    have h1 : solarDegradation spec.sigma tau * solarRadialFactor spec r <
        1 * solarRadialFactor spec r :=
      mul_lt_mul_of_pos_right hdeg hrad
    rw [one_mul] at h1
    exact mul_lt_mul_of_pos_right h1 hp0
  exact sub_lt_sub_right hprod (spacecraftPpuPower load r)

/-- Available power simplification for a constant PPU load ($D_2 = D_3 = 0$). -/
theorem availablePower_constPpu (spec : SolarArray) (d1 tau r : ℝ) :
    availablePower spec ⟨d1, 0, 0⟩ tau r = solarArrayPower spec tau r - d1 := by
  simp [availablePower]

/-- Available power simplification from explicit vanishing hypotheses $D_2 = 0$ and $D_3 = 0$. -/
theorem availablePower_constPpu_of_zero (spec : SolarArray) (load : SpacecraftPpuLoad)
    (hd2 : load.d2 = 0) (hd3 : load.d3 = 0) (tau r : ℝ) :
    availablePower spec load tau r = solarArrayPower spec tau r - load.d1 := by
  rw [availablePower_def, spacecraftPpuPower_eq_d1_of_zero load hd2 hd3 r]

/-! ### 2. Variable-$I_{\mathrm{sp}}$, Variable-Thrust (VIVT) Engine -/

/-- Variable-$I_{\mathrm{sp}}$, variable-thrust (VIVT) electric thruster specification with constant
efficiency $\eta$, admissible input power interval $[P_{\min}, P_{\max}]$, admissible exhaust
velocity interval $[c_{\min}, c_{\max}]$, and sea-level standard gravity $g_0$. -/
@[ext]
structure VivtThruster where
  /-- Constant thruster conversion efficiency $\eta$. -/
  eta : ℝ
  /-- Minimum admissible thruster input power $P_{\min}$. -/
  pMin : ℝ
  /-- Maximum admissible thruster input power $P_{\max}$. -/
  pMax : ℝ
  /-- Minimum admissible exhaust velocity $c_{\min}$. -/
  cMin : ℝ
  /-- Maximum admissible exhaust velocity $c_{\max}$. -/
  cMax : ℝ
  /-- Standard gravitational acceleration $g_0$ at sea level. -/
  g0 : ℝ

/-- Effective exhaust velocity $c = I_{\mathrm{sp}} g_0$. -/
@[expose] def exhaustVelocity (g0 isp : ℝ) : ℝ :=
  isp * g0

/-- Definitional unfolding of `exhaustVelocity`. -/
theorem exhaustVelocity_def (g0 isp : ℝ) :
    exhaustVelocity g0 isp = isp * g0 :=
  rfl

/-- Strict positivity of effective exhaust velocity for $g_0 > 0$ and $I_{\mathrm{sp}} > 0$. -/
theorem exhaustVelocity_pos {g0 isp : ℝ} (hg0 : 0 < g0) (hisp : 0 < isp) :
    0 < exhaustVelocity g0 isp :=
  mul_pos hisp hg0

/-- VIVT thrust magnitude $T = 2 \eta P / c$. -/
@[expose] def vivtThrust (eta P c : ℝ) : ℝ :=
  2 * eta * P / c

/-- Definitional unfolding of `vivtThrust`. -/
theorem vivtThrust_def (eta P c : ℝ) :
    vivtThrust eta P c = 2 * eta * P / c :=
  rfl

/-- Nonnegativity of `vivtThrust` for $\eta \ge 0$, $P \ge 0$, and $c \ge 0$. -/
theorem vivtThrust_nonneg {eta P c : ℝ} (heta : 0 ≤ eta) (hP : 0 ≤ P) (hc : 0 ≤ c) :
    0 ≤ vivtThrust eta P c := by
  rw [vivtThrust_def]
  positivity

/-- Strict positivity of `vivtThrust` for $\eta > 0$, $P > 0$, and $c > 0$. -/
theorem vivtThrust_pos {eta P c : ℝ} (heta : 0 < eta) (hP : 0 < P) (hc : 0 < c) :
    0 < vivtThrust eta P c := by
  rw [vivtThrust_def]
  positivity

/-- Propulsive acceleration vector $\mathbf{u}_{\mathrm{prop}} = \frac{1}{m}\frac{2\eta P}{c}
\hat{\bm{\alpha}}$ in $\mathbb{R}^3$. -/
@[expose] def vivtPropulsiveAccel (eta P c m : ℝ) (alphaHat : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ((1 / m) * (2 * eta * P / c)) • alphaHat

/-- Definitional unfolding of `vivtPropulsiveAccel`. -/
theorem vivtPropulsiveAccel_def (eta P c m : ℝ) (alphaHat : EuclideanSpace ℝ (Fin 3)) :
    vivtPropulsiveAccel eta P c m alphaHat = ((1 / m) * (2 * eta * P / c)) • alphaHat :=
  rfl

/-- Propellant mass flow rate $\dot{m} = -2 \eta P / c^2$. -/
@[expose] def vivtMassRate (eta P c : ℝ) : ℝ :=
  -(2 * eta * P / c ^ 2)

/-- Definitional unfolding of `vivtMassRate`. -/
theorem vivtMassRate_def (eta P c : ℝ) :
    vivtMassRate eta P c = -(2 * eta * P / c ^ 2) :=
  rfl

/-- Nonpositivity of `vivtMassRate` for $\eta \ge 0$ and $P \ge 0$. -/
theorem vivtMassRate_nonpos {eta P : ℝ} (heta : 0 ≤ eta) (hP : 0 ≤ P) (c : ℝ) :
    vivtMassRate eta P c ≤ 0 := by
  rw [vivtMassRate_def]
  have hnonneg : 0 ≤ 2 * eta * P / c ^ 2 := by positivity
  linarith

/-- Strict negativity of `vivtMassRate` for $\eta > 0$, $P > 0$, and $c \neq 0$. -/
theorem vivtMassRate_neg {eta P c : ℝ} (heta : 0 < eta) (hP : 0 < P) (hc : c ≠ 0) :
    vivtMassRate eta P c < 0 := by
  rw [vivtMassRate_def]
  have hpos : 0 < 2 * eta * P / c ^ 2 := div_pos (by positivity) (sq_pos_of_ne_zero hc)
  linarith

/-- Admissibility predicate for VIVT control inputs $(\hat{\bm{\alpha}}, P, c)$: unit steering
direction $\|\hat{\bm{\alpha}}\| = 1$ and box bounds $P \in [P_{\min}, P_{\max}]$,
$c \in [c_{\min}, c_{\max}]$. -/
@[expose] def IsAdmissibleVivtControl (eng : VivtThruster) (alphaHat : EuclideanSpace ℝ (Fin 3))
    (P c : ℝ) : Prop :=
  ‖alphaHat‖ = 1 ∧ eng.pMin ≤ P ∧ P ≤ eng.pMax ∧ eng.cMin ≤ c ∧ c ≤ eng.cMax

/-- Equivalence unfolding `IsAdmissibleVivtControl`. -/
theorem isAdmissibleVivtControl_iff (eng : VivtThruster)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (P c : ℝ) :
    IsAdmissibleVivtControl eng alphaHat P c ↔
      ‖alphaHat‖ = 1 ∧ eng.pMin ≤ P ∧ P ≤ eng.pMax ∧ eng.cMin ≤ c ∧ c ≤ eng.cMax :=
  Iff.rfl

/-- Euclidean norm of the propulsive acceleration equals $T / m$ when $\|\hat{\bm{\alpha}}\| = 1$
and $\eta \ge 0$, $P \ge 0$, $c > 0$, $m > 0$. -/
theorem norm_vivtPropulsiveAccel {eta P c m : ℝ} (heta : 0 ≤ eta) (hP : 0 ≤ P)
    (hc : 0 < c) (hm : 0 < m) {alphaHat : EuclideanSpace ℝ (Fin 3)}
    (halpha : ‖alphaHat‖ = 1) :
    ‖vivtPropulsiveAccel eta P c m alphaHat‖ = vivtThrust eta P c / m := by
  rw [vivtPropulsiveAccel_def, norm_smul, halpha, mul_one,
    Real.norm_of_nonneg (by positivity), vivtThrust_def]
  ring

/-- Identity $\dot{m} = -T / c$ relating propellant mass rate to thrust and exhaust velocity. -/
theorem vivtMassRate_eq_neg_thrust_div (eta P c : ℝ) :
    vivtMassRate eta P c = -vivtThrust eta P c / c := by
  rw [vivtMassRate_def, vivtThrust_def, neg_div, div_div, sq]

/-- Kinetic jet power identity $\frac{1}{2} (-\dot{m}) c^2 = \eta P$ for nonzero exhaust
velocity $c \neq 0$. -/
theorem kineticJetPower_eq {eta P c : ℝ} (hc : c ≠ 0) :
    (1 / 2 : ℝ) * (-vivtMassRate eta P c) * c ^ 2 = eta * P := by
  rw [vivtMassRate_def, neg_neg]
  field_simp

/-- Envelope bounds on VIVT thrust
$T \in [2 \eta P_{\min} / c_{\max},\, 2 \eta P_{\max} / c_{\min}]$
across the admissible $(P, c)$ rectangle. -/
theorem vivtThrust_bounds (eng : VivtThruster) {eta P c : ℝ} (heta : 0 ≤ eta)
    (hpMin : 0 ≤ eng.pMin) (hP1 : eng.pMin ≤ P) (hP2 : P ≤ eng.pMax)
    (hcMin : 0 < eng.cMin) (hc1 : eng.cMin ≤ c) (hc2 : c ≤ eng.cMax) :
    vivtThrust eta eng.pMin eng.cMax ≤ vivtThrust eta P c ∧
      vivtThrust eta P c ≤ vivtThrust eta eng.pMax eng.cMin := by
  have hc : 0 < c := lt_of_lt_of_le hcMin hc1
  have hcMax : 0 < eng.cMax := lt_of_lt_of_le hcMin (le_trans hc1 hc2)
  have hPnonneg : 0 ≤ P := le_trans hpMin hP1
  have hpMaxNonneg : 0 ≤ eng.pMax := le_trans hpMin (le_trans hP1 hP2)
  simp only [vivtThrust_def]
  refine ⟨?_, ?_⟩
  · calc
      2 * eta * eng.pMin / eng.cMax ≤ 2 * eta * P / eng.cMax :=
        div_le_div_of_nonneg_right (by gcongr) (le_of_lt hcMax)
      _ ≤ 2 * eta * P / c :=
        div_le_div_of_nonneg_left (by positivity) hc hc2
  · calc
      2 * eta * P / c ≤ 2 * eta * eng.pMax / c :=
        div_le_div_of_nonneg_right (by gcongr) (le_of_lt hc)
      _ ≤ 2 * eta * eng.pMax / eng.cMin :=
        div_le_div_of_nonneg_left (by positivity) hcMin hc1

/-- Thrust envelope bounds expressed directly from `IsAdmissibleVivtControl`. -/
theorem vivtThrust_bounds_of_admissible (eng : VivtThruster)
    {alphaHat : EuclideanSpace ℝ (Fin 3)} {P c : ℝ}
    (heta : 0 ≤ eng.eta) (hpMin : 0 ≤ eng.pMin) (hcMin : 0 < eng.cMin)
    (hadm : IsAdmissibleVivtControl eng alphaHat P c) :
    vivtThrust eng.eta eng.pMin eng.cMax ≤ vivtThrust eng.eta P c ∧
      vivtThrust eng.eta P c ≤ vivtThrust eng.eta eng.pMax eng.cMin :=
  vivtThrust_bounds eng heta hpMin hadm.2.1 hadm.2.2.1 hcMin hadm.2.2.2.1 hadm.2.2.2.2

/-- VIVT thrust is strictly increasing in input power $P$ when $\eta > 0$ and $c > 0$. -/
theorem vivtThrust_strictMono_power {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    StrictMono (fun P => vivtThrust eta P c) := by
  intro P₁ P₂ hP
  simp only [vivtThrust_def]
  exact div_lt_div_of_pos_right (by gcongr) hc

/-- VIVT thrust is strictly decreasing in exhaust velocity $c > 0$ when $\eta > 0$ and $P > 0$. -/
theorem vivtThrust_strictAntiOn_exhaustVel {eta P : ℝ} (heta : 0 < eta) (hP : 0 < P) :
    StrictAntiOn (fun c => vivtThrust eta P c) (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  simp only [vivtThrust_def]
  exact div_lt_div_of_pos_left (by positivity) hc₁ hlt

/-- Magnitude of propellant mass flow rate equals $2 \eta P (1 / c^2)$ for
$\eta \ge 0$ and $P \ge 0$. -/
theorem abs_vivtMassRate_eq {eta P : ℝ} (heta : 0 ≤ eta) (hP : 0 ≤ P) (c : ℝ) :
    |vivtMassRate eta P c| = 2 * eta * P * (1 / c ^ 2) := by
  rw [vivtMassRate_def, abs_neg, abs_of_nonneg (by positivity), div_eq_mul_one_div]

/-- Magnitude of propellant mass flow rate decreases strictly as $1 / c^2$ on $c > 0$ when
$\eta > 0$ and $P > 0$. -/
theorem abs_vivtMassRate_strictAntiOn {eta P : ℝ} (heta : 0 < eta) (hP : 0 < P) :
    StrictAntiOn (fun c => |vivtMassRate eta P c|) (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  dsimp only
  rw [abs_vivtMassRate_eq (le_of_lt heta) (le_of_lt hP) c₁,
    abs_vivtMassRate_eq (le_of_lt heta) (le_of_lt hP) c₂]
  have hsq : c₁ ^ 2 < c₂ ^ 2 := sq_lt_sq' (by linarith [Set.mem_Ioi.mp hc₁]) hlt
  have hinv : 1 / c₂ ^ 2 < 1 / c₁ ^ 2 := one_div_lt_one_div_of_lt (sq_pos_of_pos hc₁) hsq
  exact mul_lt_mul_of_pos_left hinv (by positivity)

/-! ### 3. Osculating LVLH Frame and $\mathrm{SO}(3)$ Direction Cosine Matrix -/

/-- Three-dimensional Euclidean cross product lifted to `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def vecCross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

/-- Definitional unfolding of `vecCross`. -/
theorem vecCross_def (u v : EuclideanSpace ℝ (Fin 3)) :
    vecCross u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) :=
  rfl

private lemma inner_eq_dotProduct (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma norm_sq_eq_dotProduct (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct]

private lemma norm_eq_one_iff_dotProduct (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ = 1 ↔ x.ofLp ⬝ᵥ x.ofLp = 1 := by
  rw [← norm_sq_eq_dotProduct]
  exact ⟨fun h => by rw [h, one_pow], fun h => by nlinarith [norm_nonneg x]⟩

private lemma inner_vecCross_self_left (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (vecCross u v) u = 0 := by
  rw [inner_eq_dotProduct]
  change (u.ofLp ⨯₃ v.ofLp) ⬝ᵥ u.ofLp = 0
  rw [dotProduct_comm, dot_self_cross]

private lemma inner_vecCross_self_right (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (vecCross u v) v = 0 := by
  rw [inner_eq_dotProduct]
  change (u.ofLp ⨯₃ v.ofLp) ⬝ᵥ v.ofLp = 0
  rw [dotProduct_comm, dot_cross_self]

private lemma norm_vecCross_of_orthonormal {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    ‖vecCross u v‖ = 1 := by
  rw [norm_eq_one_iff_dotProduct]
  change (u.ofLp ⨯₃ v.ofLp) ⬝ᵥ (u.ofLp ⨯₃ v.ofLp) = 1
  rw [cross_dot_cross, (norm_eq_one_iff_dotProduct u).1 hu,
    (norm_eq_one_iff_dotProduct v).1 hv, dotProduct_comm v.ofLp u.ofLp,
    ← inner_eq_dotProduct, huv]
  ring

/-- Osculating LVLH radial unit vector $\hat{\mathbf{u}}_r = \mathbf{r} / \|\mathbf{r}\|$. -/
@[expose] def lvlhRadial (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖r‖⁻¹) • r

/-- Definitional unfolding of `lvlhRadial`. -/
theorem lvlhRadial_def (r : EuclideanSpace ℝ (Fin 3)) :
    lvlhRadial r = (‖r‖⁻¹) • r :=
  rfl

/-- Osculating LVLH orbit-normal unit vector
$\hat{\mathbf{u}}_h = (\mathbf{r} \times \mathbf{v}) / \|\mathbf{r} \times \mathbf{v}\|$. -/
@[expose] def lvlhNormal (r v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖vecCross r v‖⁻¹) • vecCross r v

/-- Definitional unfolding of `lvlhNormal`. -/
theorem lvlhNormal_def (r v : EuclideanSpace ℝ (Fin 3)) :
    lvlhNormal r v = (‖vecCross r v‖⁻¹) • vecCross r v :=
  rfl

/-- Osculating LVLH transverse unit vector
$\hat{\mathbf{u}}_t = \hat{\mathbf{u}}_h \times \hat{\mathbf{u}}_r$. -/
@[expose] def lvlhTransverse (r v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vecCross (lvlhNormal r v) (lvlhRadial r)

/-- Definitional unfolding of `lvlhTransverse`. -/
theorem lvlhTransverse_def (r v : EuclideanSpace ℝ (Fin 3)) :
    lvlhTransverse r v = vecCross (lvlhNormal r v) (lvlhRadial r) :=
  rfl

/-- Inertial-to-LVLH direction cosine matrix
$\mathbf{C}_{I}^{\mathrm{LVLH}} =
[\hat{\mathbf{u}}_r, \hat{\mathbf{u}}_t, \hat{\mathbf{u}}_h]^{\top}$
whose rows are the LVLH basis vectors expressed in inertial coordinates. -/
@[expose] def inertialToLvlhMatrix (r v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![(lvlhRadial r).ofLp, (lvlhTransverse r v).ofLp, (lvlhNormal r v).ofLp]

/-- Definitional unfolding of `inertialToLvlhMatrix`. -/
theorem inertialToLvlhMatrix_def (r v : EuclideanSpace ℝ (Fin 3)) :
    inertialToLvlhMatrix r v =
      Matrix.of ![(lvlhRadial r).ofLp, (lvlhTransverse r v).ofLp, (lvlhNormal r v).ofLp] :=
  rfl

/-- Non-collinearity $\mathbf{r} \times \mathbf{v} \neq \mathbf{0}$ implies
$\mathbf{r} \neq \mathbf{0}$. -/
theorem r_ne_zero_of_vecCross_ne_zero {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) : r ≠ 0 := by
  intro hr
  apply hrv
  ext i
  simp [vecCross_def, hr]

/-- Non-collinearity $\mathbf{r} \times \mathbf{v} \neq \mathbf{0}$ implies
$\mathbf{v} \neq \mathbf{0}$. -/
theorem v_ne_zero_of_vecCross_ne_zero {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) : v ≠ 0 := by
  intro hv
  apply hrv
  ext i
  simp [vecCross_def, hv]

/-- The radial LVLH vector has unit Euclidean norm whenever
$\mathbf{r} \times \mathbf{v} \neq \mathbf{0}$. -/
theorem norm_lvlhRadial {r v : EuclideanSpace ℝ (Fin 3)} (hrv : vecCross r v ≠ 0) :
    ‖lvlhRadial r‖ = 1 :=
  norm_smul_inv_norm (r_ne_zero_of_vecCross_ne_zero hrv)

/-- The orbit-normal LVLH vector has unit Euclidean norm whenever
$\mathbf{r} \times \mathbf{v} \neq \mathbf{0}$. -/
theorem norm_lvlhNormal {r v : EuclideanSpace ℝ (Fin 3)} (hrv : vecCross r v ≠ 0) :
    ‖lvlhNormal r v‖ = 1 :=
  norm_smul_inv_norm hrv

/-- Orthogonality of $\hat{\mathbf{u}}_r$ and $\hat{\mathbf{u}}_h$. -/
theorem inner_lvlhRadial_lvlhNormal (r v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (lvlhRadial r) (lvlhNormal r v) = 0 := by
  rw [lvlhRadial_def, lvlhNormal_def, inner_smul_left, inner_smul_right, real_inner_comm,
    inner_vecCross_self_left, mul_zero, mul_zero]

/-- The transverse LVLH vector has unit Euclidean norm whenever
$\mathbf{r} \times \mathbf{v} \neq \mathbf{0}$. -/
theorem norm_lvlhTransverse {r v : EuclideanSpace ℝ (Fin 3)} (hrv : vecCross r v ≠ 0) :
    ‖lvlhTransverse r v‖ = 1 := by
  rw [lvlhTransverse_def]
  refine norm_vecCross_of_orthonormal (norm_lvlhNormal hrv) (norm_lvlhRadial hrv) ?_
  rw [real_inner_comm]
  exact inner_lvlhRadial_lvlhNormal r v

/-- Orthogonality of $\hat{\mathbf{u}}_r$ and $\hat{\mathbf{u}}_t$. -/
theorem inner_lvlhRadial_lvlhTransverse (r v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (lvlhRadial r) (lvlhTransverse r v) = 0 := by
  rw [lvlhTransverse_def, real_inner_comm, inner_vecCross_self_right]

/-- Orthogonality of $\hat{\mathbf{u}}_t$ and $\hat{\mathbf{u}}_h$. -/
theorem inner_lvlhTransverse_lvlhNormal (r v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (lvlhTransverse r v) (lvlhNormal r v) = 0 := by
  rw [lvlhTransverse_def, inner_vecCross_self_left]

/-- The osculating LVLH triad $(\hat{\mathbf{u}}_r, \hat{\mathbf{u}}_t, \hat{\mathbf{u}}_h)$ is
orthonormal in `EuclideanSpace ℝ (Fin 3)` whenever
$\mathbf{r} \times \mathbf{v} \neq \mathbf{0}$. -/
theorem orthonormal_lvlhFrame {r v : EuclideanSpace ℝ (Fin 3)} (hrv : vecCross r v ≠ 0) :
    Orthonormal ℝ ![lvlhRadial r, lvlhTransverse r v, lvlhNormal r v] := by
  have htr : inner ℝ (lvlhTransverse r v) (lvlhRadial r) = 0 := by
    rw [real_inner_comm]
    exact inner_lvlhRadial_lvlhTransverse r v
  have hhr : inner ℝ (lvlhNormal r v) (lvlhRadial r) = 0 := by
    rw [real_inner_comm]
    exact inner_lvlhRadial_lvlhNormal r v
  have hht : inner ℝ (lvlhNormal r v) (lvlhTransverse r v) = 0 := by
    rw [real_inner_comm]
    exact inner_lvlhTransverse_lvlhNormal r v
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [norm_lvlhRadial hrv, norm_lvlhTransverse hrv, norm_lvlhNormal hrv,
      inner_lvlhRadial_lvlhTransverse, htr, inner_lvlhRadial_lvlhNormal, hhr,
      inner_lvlhTransverse_lvlhNormal, hht]

private lemma cross_lvlhRadial_lvlhTransverse {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) :
    (lvlhRadial r).ofLp ⨯₃ (lvlhTransverse r v).ofLp = (lvlhNormal r v).ofLp := by
  change (lvlhRadial r).ofLp ⨯₃ ((lvlhNormal r v).ofLp ⨯₃ (lvlhRadial r).ofLp) =
    (lvlhNormal r v).ofLp
  rw [cross_cross_eq_smul_sub_smul']
  have hur : (lvlhRadial r).ofLp ⬝ᵥ (lvlhRadial r).ofLp = 1 :=
    (norm_eq_one_iff_dotProduct (lvlhRadial r)).1 (norm_lvlhRadial hrv)
  have huhr : (lvlhNormal r v).ofLp ⬝ᵥ (lvlhRadial r).ofLp = 0 := by
    rw [← inner_eq_dotProduct, real_inner_comm]
    exact inner_lvlhRadial_lvlhNormal r v
  rw [hur, huhr, one_smul, zero_smul, sub_zero]

private lemma ofFrame_lvlh_eq_transpose {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) :
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
        (lvlhRadial r).ofLp (lvlhTransverse r v).ofLp =
      (inertialToLvlhMatrix r v)ᵀ := by
  ext i j
  fin_cases j <;>
    simp [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply,
      cross_lvlhRadial_lvlhTransverse hrv, inertialToLvlhMatrix_def]

private lemma ofFrame_lvlh_mem_so {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) :
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
        (lvlhRadial r).ofLp (lvlhTransverse r v).ofLp ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff]
  refine ⟨(norm_eq_one_iff_dotProduct (lvlhRadial r)).1 (norm_lvlhRadial hrv),
    (norm_eq_one_iff_dotProduct (lvlhTransverse r v)).1 (norm_lvlhTransverse hrv), ?_⟩
  rw [← inner_eq_dotProduct]
  exact inner_lvlhRadial_lvlhTransverse r v

/-- The inertial-to-LVLH direction cosine matrix belongs to the orthogonal group
$\mathrm{O}(3, \mathbb{R})$ whenever $\mathbf{r} \times \mathbf{v} \neq \mathbf{0}$. -/
theorem inertialToLvlhMatrix_mem_orthogonalGroup {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) :
    inertialToLvlhMatrix r v ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  have hso := (Matrix.mem_specialOrthogonalGroup_iff.1 (ofFrame_lvlh_mem_so hrv)).1
  rw [ofFrame_lvlh_eq_transpose hrv, Matrix.mem_orthogonalGroup_iff'] at hso
  rw [Matrix.mem_orthogonalGroup_iff]
  simpa using hso

/-- The inertial-to-LVLH direction cosine matrix has determinant $+1$ whenever
$\mathbf{r} \times \mathbf{v} \neq \mathbf{0}$. -/
theorem det_inertialToLvlhMatrix {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) :
    (inertialToLvlhMatrix r v).det = 1 := by
  have hdet := (Matrix.mem_specialOrthogonalGroup_iff.1 (ofFrame_lvlh_mem_so hrv)).2
  rw [ofFrame_lvlh_eq_transpose hrv, Matrix.det_transpose] at hdet
  exact hdet

/-- The inertial-to-LVLH direction cosine matrix belongs to the special orthogonal group
$\mathrm{SO}(3, \mathbb{R})$ whenever $\mathbf{r} \times \mathbf{v} \neq \mathbf{0}$. -/
theorem inertialToLvlhMatrix_mem_specialOrthogonalGroup {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) :
    inertialToLvlhMatrix r v ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨inertialToLvlhMatrix_mem_orthogonalGroup hrv, det_inertialToLvlhMatrix hrv⟩

/-- Transforming an inertial vector by `inertialToLvlhMatrix` preserves its Euclidean norm. -/
theorem norm_inertialToLvlhMatrix_mulVec {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) (w : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (inertialToLvlhMatrix r v *ᵥ w.ofLp)‖ = ‖w‖ := by
  have horth := Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.1
    (inertialToLvlhMatrix_mem_orthogonalGroup hrv) w.ofLp w.ofLp
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_dotProduct,
    norm_sq_eq_dotProduct]
  exact horth

/-- `inertialToLvlhMatrix` maps $\hat{\mathbf{u}}_r$ to $[1, 0, 0]^{\top}$. -/
theorem inertialToLvlhMatrix_mulVec_radial {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) :
    inertialToLvlhMatrix r v *ᵥ (lvlhRadial r).ofLp = ![1, 0, 0] := by
  have hur : (lvlhRadial r).ofLp ⬝ᵥ (lvlhRadial r).ofLp = 1 :=
    (norm_eq_one_iff_dotProduct (lvlhRadial r)).1 (norm_lvlhRadial hrv)
  have hut : (lvlhTransverse r v).ofLp ⬝ᵥ (lvlhRadial r).ofLp = 0 := by
    rw [← inner_eq_dotProduct, real_inner_comm]
    exact inner_lvlhRadial_lvlhTransverse r v
  have huh : (lvlhNormal r v).ofLp ⬝ᵥ (lvlhRadial r).ofLp = 0 := by
    rw [← inner_eq_dotProduct, real_inner_comm]
    exact inner_lvlhRadial_lvlhNormal r v
  ext i
  fin_cases i <;> simp [inertialToLvlhMatrix_def, Matrix.mulVec, hur, hut, huh]

/-- `inertialToLvlhMatrix` maps $\hat{\mathbf{u}}_t$ to $[0, 1, 0]^{\top}$. -/
theorem inertialToLvlhMatrix_mulVec_transverse {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) :
    inertialToLvlhMatrix r v *ᵥ (lvlhTransverse r v).ofLp = ![0, 1, 0] := by
  have hur : (lvlhRadial r).ofLp ⬝ᵥ (lvlhTransverse r v).ofLp = 0 := by
    rw [← inner_eq_dotProduct]
    exact inner_lvlhRadial_lvlhTransverse r v
  have hut : (lvlhTransverse r v).ofLp ⬝ᵥ (lvlhTransverse r v).ofLp = 1 :=
    (norm_eq_one_iff_dotProduct (lvlhTransverse r v)).1 (norm_lvlhTransverse hrv)
  have huh : (lvlhNormal r v).ofLp ⬝ᵥ (lvlhTransverse r v).ofLp = 0 := by
    rw [← inner_eq_dotProduct, real_inner_comm]
    exact inner_lvlhTransverse_lvlhNormal r v
  ext i
  fin_cases i <;> simp [inertialToLvlhMatrix_def, Matrix.mulVec, hur, hut, huh]

/-- `inertialToLvlhMatrix` maps $\hat{\mathbf{u}}_h$ to $[0, 0, 1]^{\top}$. -/
theorem inertialToLvlhMatrix_mulVec_normal {r v : EuclideanSpace ℝ (Fin 3)}
    (hrv : vecCross r v ≠ 0) :
    inertialToLvlhMatrix r v *ᵥ (lvlhNormal r v).ofLp = ![0, 0, 1] := by
  have hur : (lvlhRadial r).ofLp ⬝ᵥ (lvlhNormal r v).ofLp = 0 := by
    rw [← inner_eq_dotProduct]
    exact inner_lvlhRadial_lvlhNormal r v
  have hut : (lvlhTransverse r v).ofLp ⬝ᵥ (lvlhNormal r v).ofLp = 0 := by
    rw [← inner_eq_dotProduct]
    exact inner_lvlhTransverse_lvlhNormal r v
  have huh : (lvlhNormal r v).ofLp ⬝ᵥ (lvlhNormal r v).ofLp = 1 :=
    (norm_eq_one_iff_dotProduct (lvlhNormal r v)).1 (norm_lvlhNormal hrv)
  ext i
  fin_cases i <;> simp [inertialToLvlhMatrix_def, Matrix.mulVec, hur, hut, huh]

/-! ### 4. Secondary-Body Perturbations and Modified Equinoctial Elements Dynamics -/

/-- Perturbing secondary celestial body with gravitational parameter $\mu_j$ and inertial
position vector $\mathbf{r}_j$. -/
@[ext]
structure SecondaryBody where
  /-- Gravitational parameter $\mu_j = G m_j$ of the secondary body. -/
  mu : ℝ
  /-- Inertial position vector $\mathbf{r}_j$ of the secondary body. -/
  pos : EuclideanSpace ℝ (Fin 3)

/-- Sum of secondary-body gravitational perturbation terms in the inertial frame
$\sum_j \mu_j \bigl[ (\mathbf{r} - \mathbf{r}_{\odot}) / \|\mathbf{r} - \mathbf{r}_{\odot}\|^3
+ (\mathbf{r} - \mathbf{r}_j) / \|\mathbf{r} - \mathbf{r}_j\|^3 \bigr]$. -/
@[expose] def secondaryBodyInertialAccel {ι : Type*} [Fintype ι]
    (bodies : ι → SecondaryBody) (rSun r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ j : ι, (bodies j).mu •
    ((‖r - rSun‖ ^ 3)⁻¹ • (r - rSun) +
      (‖r - (bodies j).pos‖ ^ 3)⁻¹ • (r - (bodies j).pos))

/-- Definitional unfolding of `secondaryBodyInertialAccel`. -/
theorem secondaryBodyInertialAccel_def {ι : Type*} [Fintype ι]
    (bodies : ι → SecondaryBody) (rSun r : EuclideanSpace ℝ (Fin 3)) :
    secondaryBodyInertialAccel bodies rSun r =
      ∑ j : ι, (bodies j).mu •
        ((‖r - rSun‖ ^ 3)⁻¹ • (r - rSun) +
          (‖r - (bodies j).pos‖ ^ 3)⁻¹ • (r - (bodies j).pos)) :=
  rfl

/-- Secondary-body perturbing acceleration vector $\mathbf{a}_{\mathrm{sb}}$ expressed in the
osculating LVLH frame. -/
@[expose] def secondaryBodyLvlhAccel {ι : Type*} [Fintype ι]
    (bodies : ι → SecondaryBody) (rSun r v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  -(WithLp.toLp 2 (inertialToLvlhMatrix r v *ᵥ (secondaryBodyInertialAccel bodies rSun r).ofLp))

/-- Definitional unfolding of `secondaryBodyLvlhAccel`. -/
theorem secondaryBodyLvlhAccel_def {ι : Type*} [Fintype ι]
    (bodies : ι → SecondaryBody) (rSun r v : EuclideanSpace ℝ (Fin 3)) :
    secondaryBodyLvlhAccel bodies rSun r v =
      -(WithLp.toLp 2
        (inertialToLvlhMatrix r v *ᵥ (secondaryBodyInertialAccel bodies rSun r).ofLp)) :=
  rfl

/-- When no secondary bodies are included (`IsEmpty ι`), the secondary-body perturbing
acceleration vanishes identically. -/
theorem secondaryBodyLvlhAccel_empty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (bodies : ι → SecondaryBody) (rSun r v : EuclideanSpace ℝ (Fin 3)) :
    secondaryBodyLvlhAccel bodies rSun r v = 0 := by
  have hinert : secondaryBodyInertialAccel bodies rSun r = 0 := by
    simp [secondaryBodyInertialAccel_def]
  rw [secondaryBodyLvlhAccel_def, hinert]
  ext i
  simp

/-- Additive decomposition of `secondaryBodyLvlhAccel` over disjoint body families `ι ⊕ κ`
(for example, inner and outer planets). -/
theorem secondaryBodyLvlhAccel_sum_elim {ι κ : Type*} [Fintype ι] [Fintype κ]
    (inner : ι → SecondaryBody) (outer : κ → SecondaryBody)
    (rSun r v : EuclideanSpace ℝ (Fin 3)) :
    secondaryBodyLvlhAccel (Sum.elim inner outer) rSun r v =
      secondaryBodyLvlhAccel inner rSun r v + secondaryBodyLvlhAccel outer rSun r v := by
  have hinert : secondaryBodyInertialAccel (Sum.elim inner outer) rSun r =
      secondaryBodyInertialAccel inner rSun r + secondaryBodyInertialAccel outer rSun r := by
    simp [secondaryBodyInertialAccel_def, Fintype.sum_sum_type]
  rw [secondaryBodyLvlhAccel_def, secondaryBodyLvlhAccel_def, secondaryBodyLvlhAccel_def, hinert]
  ext i
  simp [PiLp.add_apply, Matrix.mulVec_add]
  ring

private lemma norm_inv_cube_smul {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ‖(‖x‖ ^ 3)⁻¹ • x‖ = (‖x‖ ^ 2)⁻¹ := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- Triangle-inequality upper bound on the Euclidean norm of `secondaryBodyLvlhAccel` when
$\mathbf{r} \times \mathbf{v} \neq \mathbf{0}$, $\mu_j \ge 0$, $\mathbf{r} \neq \mathbf{r}_{\odot}$,
and $\mathbf{r} \neq \mathbf{r}_j$. -/
theorem norm_secondaryBodyLvlhAccel_le {ι : Type*} [Fintype ι]
    (bodies : ι → SecondaryBody) (rSun r v : EuclideanSpace ℝ (Fin 3))
    (hrv : vecCross r v ≠ 0) (hmu : ∀ j, 0 ≤ (bodies j).mu)
    (hrSun : r ≠ rSun) (hrj : ∀ j, r ≠ (bodies j).pos) :
    ‖secondaryBodyLvlhAccel bodies rSun r v‖ ≤
      ∑ j : ι, (bodies j).mu * ((‖r - rSun‖ ^ 2)⁻¹ + (‖r - (bodies j).pos‖ ^ 2)⁻¹) := by
  rw [secondaryBodyLvlhAccel_def, norm_neg, norm_inertialToLvlhMatrix_mulVec hrv,
    secondaryBodyInertialAccel_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hmu j)]
  refine mul_le_mul_of_nonneg_left ?_ (hmu j)
  refine (norm_add_le _ _).trans ?_
  rw [norm_inv_cube_smul (sub_ne_zero.mpr hrSun), norm_inv_cube_smul (sub_ne_zero.mpr (hrj j))]

/-- Canonical MEE-to-Cartesian position vector $\mathbf{r}(\mathbf{x}) \in \mathbb{R}^3$ for
Modified Equinoctial Orbital Elements $\mathbf{x} = [p, f, g, h, k, l]^{\top}$: with
$s^2 = 1 + h^2 + k^2$, $\alpha^2 = h^2 - k^2$, $w = 1 + f\cos l + g\sin l$, and $r = p / w$,
$\mathbf{r}(\mathbf{x}) = (r / s^2)[(1 + \alpha^2)\cos l + 2hk\sin l,\;
(1 - \alpha^2)\sin l + 2hk\cos l,\; 2(h\sin l - k\cos l)]^{\top}$. -/
@[expose] def meePosition (x : Fin 6 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let p := x 0; let f := x 1; let g := x 2; let h := x 3; let k := x 4; let l := x 5
  let sl := Real.sin l; let cl := Real.cos l
  let w := 1 + f * cl + g * sl
  let sSq := 1 + h ^ 2 + k ^ 2; let aSq := h ^ 2 - k ^ 2
  let coeff := p / (w * sSq)
  !₂[coeff * ((1 + aSq) * cl + 2 * h * k * sl),
     coeff * ((1 - aSq) * sl + 2 * h * k * cl),
     coeff * (2 * (h * sl - k * cl))]

/-- Definitional unfolding of `meePosition`. -/
theorem meePosition_def (x : Fin 6 → ℝ) :
    meePosition x =
      (let p := x 0; let f := x 1; let g := x 2; let h := x 3; let k := x 4; let l := x 5
       let sl := Real.sin l; let cl := Real.cos l
       let w := 1 + f * cl + g * sl
       let sSq := 1 + h ^ 2 + k ^ 2; let aSq := h ^ 2 - k ^ 2
       let coeff := p / (w * sSq)
       !₂[coeff * ((1 + aSq) * cl + 2 * h * k * sl),
          coeff * ((1 - aSq) * sl + 2 * h * k * cl),
          coeff * (2 * (h * sl - k * cl))]) := rfl

/-- Exact radial distance identity $\|\mathbf{r}(\mathbf{x})\| = p / w$ whenever $p \ge 0$ and
$w = 1 + f\cos l + g\sin l > 0$. -/
theorem norm_meePosition {x : Fin 6 → ℝ} (hp : 0 ≤ x 0)
    (hw : 0 < 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5)) :
    ‖meePosition x‖ = x 0 / (1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5)) := by
  have hsSq : 0 < 1 + x 3 ^ 2 + x 4 ^ 2 := by positivity
  have htrig : Real.cos (x 5) ^ 2 + Real.sin (x 5) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 5)
  have hsq : ‖meePosition x‖ ^ 2 =
      (x 0 / (1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5))) ^ 2 := by
    rw [norm_sq_eq_dotProduct, meePosition_def]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hpoly :
        ((1 + (x 3 ^ 2 - x 4 ^ 2)) * Real.cos (x 5) + 2 * x 3 * x 4 * Real.sin (x 5)) ^ 2 +
          ((1 - (x 3 ^ 2 - x 4 ^ 2)) * Real.sin (x 5) + 2 * x 3 * x 4 * Real.cos (x 5)) ^ 2 +
          (2 * (x 3 * Real.sin (x 5) - x 4 * Real.cos (x 5))) ^ 2 =
        (1 + x 3 ^ 2 + x 4 ^ 2) ^ 2 * (Real.cos (x 5) ^ 2 + Real.sin (x 5) ^ 2) := by ring
    calc
      _ = (x 0 / ((1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5)) *
            (1 + x 3 ^ 2 + x 4 ^ 2))) ^ 2 *
          (((1 + (x 3 ^ 2 - x 4 ^ 2)) * Real.cos (x 5) + 2 * x 3 * x 4 * Real.sin (x 5)) ^ 2 +
            ((1 - (x 3 ^ 2 - x 4 ^ 2)) * Real.sin (x 5) + 2 * x 3 * x 4 * Real.cos (x 5)) ^ 2 +
            (2 * (x 3 * Real.sin (x 5) - x 4 * Real.cos (x 5))) ^ 2) := by ring
      _ = (x 0 / ((1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5)) *
            (1 + x 3 ^ 2 + x 4 ^ 2))) ^ 2 * ((1 + x 3 ^ 2 + x 4 ^ 2) ^ 2 * 1) := by
        rw [hpoly, htrig]
      _ = (x 0 / (1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5))) ^ 2 := by
        field_simp [hw.ne', hsSq.ne']
  exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg hp hw.le)).mp hsq

/-- Canonical MEE-to-Cartesian velocity vector $\mathbf{v}(\mu, \mathbf{x}) \in \mathbb{R}^3$ for
Modified Equinoctial Orbital Elements $\mathbf{x} = [p, f, g, h, k, l]^{\top}$ with gravitational
parameter $\mu$. -/
@[expose] def meeVelocity (mu : ℝ) (x : Fin 6 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let p := x 0; let f := x 1; let g := x 2; let h := x 3; let k := x 4; let l := x 5
  let sl := Real.sin l; let cl := Real.cos l
  let sSq := 1 + h ^ 2 + k ^ 2; let aSq := h ^ 2 - k ^ 2
  let fac := -(Real.sqrt (mu / p) / sSq)
  !₂[fac * ((1 + aSq) * sl - 2 * h * k * cl + g - 2 * f * h * k + aSq * g),
     fac * (-(1 - aSq) * cl + 2 * h * k * sl - f + 2 * g * h * k + aSq * f),
     fac * (-2 * (h * cl + k * sl + f * h + g * k))]

/-- Definitional unfolding of `meeVelocity`. -/
theorem meeVelocity_def (mu : ℝ) (x : Fin 6 → ℝ) :
    meeVelocity mu x =
      (let p := x 0; let f := x 1; let g := x 2; let h := x 3; let k := x 4; let l := x 5
       let sl := Real.sin l; let cl := Real.cos l
       let sSq := 1 + h ^ 2 + k ^ 2; let aSq := h ^ 2 - k ^ 2
       let fac := -(Real.sqrt (mu / p) / sSq)
       !₂[fac * ((1 + aSq) * sl - 2 * h * k * cl + g - 2 * f * h * k + aSq * g),
          fac * (-(1 - aSq) * cl + 2 * h * k * sl - f + 2 * g * h * k + aSq * f),
          fac * (-2 * (h * cl + k * sl + f * h + g * k))]) := rfl

/-- Specific angular momentum cross-product identity
$\mathbf{r}(\mathbf{x}) \times \mathbf{v}(\mu, \mathbf{x}) =
\frac{\sqrt{\mu p}}{1 + h^2 + k^2}\,[2k,\; -2h,\; 1 - h^2 - k^2]^{\top}$ for every
$\mu \in \mathbb{R}$, $p > 0$, and $w = 1 + f\cos l + g\sin l \neq 0$. -/
theorem vecCross_meePosition_meeVelocity {mu : ℝ} {x : Fin 6 → ℝ} (hp : 0 < x 0)
    (hw : 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) ≠ 0) :
    vecCross (meePosition x) (meeVelocity mu x) =
      (Real.sqrt (mu * x 0) / (1 + x 3 ^ 2 + x 4 ^ 2)) •
        !₂[2 * x 4, -(2 * x 3), 1 - x 3 ^ 2 - x 4 ^ 2] := by
  have hsSq : 1 + x 3 ^ 2 + x 4 ^ 2 ≠ 0 := by positivity
  have hmul : x 0 * Real.sqrt (mu / x 0) = Real.sqrt (mu * x 0) := by
    rw [← Real.sqrt_sq hp.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le]
    congr 1; field_simp [hp.ne']
  have hsin2 : Real.sin (x 5) ^ 2 = 1 - Real.cos (x 5) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (x 5)]
  ext i
  fin_cases i
  · change ((meePosition x).ofLp ⨯₃ (meeVelocity mu x).ofLp) 0 =
      Real.sqrt (mu * x 0) / (1 + x 3 ^ 2 + x 4 ^ 2) * (2 * x 4)
    simp only [cross_apply, meePosition_def, meeVelocity_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [← hmul]; field_simp [hw, hsSq]; ring_nf; rw [hsin2]; ring
  · change ((meePosition x).ofLp ⨯₃ (meeVelocity mu x).ofLp) 1 =
      Real.sqrt (mu * x 0) / (1 + x 3 ^ 2 + x 4 ^ 2) * -(2 * x 3)
    simp only [cross_apply, meePosition_def, meeVelocity_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [← hmul]; field_simp [hw, hsSq]; ring_nf; rw [hsin2]; ring
  · change ((meePosition x).ofLp ⨯₃ (meeVelocity mu x).ofLp) 2 =
      Real.sqrt (mu * x 0) / (1 + x 3 ^ 2 + x 4 ^ 2) * (1 - x 3 ^ 2 - x 4 ^ 2)
    simp only [cross_apply, meePosition_def, meeVelocity_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [← hmul]; field_simp [hw, hsSq]; ring_nf; rw [hsin2]; ring

/-- Non-collinearity $\mathbf{r}(\mathbf{x}) \times \mathbf{v}(\mu, \mathbf{x}) \neq \mathbf{0}$
holds automatically on the regular MEE domain ($\mu > 0$, $p > 0$,
$1 + f\cos l + g\sin l \neq 0$). -/
theorem vecCross_meePosition_meeVelocity_ne_zero {mu : ℝ} {x : Fin 6 → ℝ}
    (hmu : 0 < mu) (hp : 0 < x 0)
    (hw : 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) ≠ 0) :
    vecCross (meePosition x) (meeVelocity mu x) ≠ 0 := by
  rw [vecCross_meePosition_meeVelocity hp hw]
  have hfac : Real.sqrt (mu * x 0) / (1 + x 3 ^ 2 + x 4 ^ 2) ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.mpr (mul_pos hmu hp)).ne' (by positivity)
  intro h
  have hv := (smul_eq_zero.mp h).resolve_left hfac
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 0) hv
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 1) hv
  have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 2) hv
  simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  nlinarith

/-- Canonical two-body drift vector $\mathbf{A}(\mathbf{x})$ for Modified Equinoctial Orbital
Elements $\mathbf{x} = [p, f, g, h, k, l]^{\top}$ with central gravitational parameter $\mu$. -/
@[expose] def meeDrift (mu : ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![0, 0, 0, 0, 0,
    Real.sqrt (mu * x 0) * ((1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5)) / x 0) ^ 2]

/-- Definitional unfolding of `meeDrift`. -/
theorem meeDrift_def (mu : ℝ) (x : Fin 6 → ℝ) :
    meeDrift mu x =
      ![0, 0, 0, 0, 0,
        Real.sqrt (mu * x 0) * ((1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5)) / x 0) ^ 2] :=
  rfl

/-- The first five MEE drift components ($\dot{p}, \dot{f}, \dot{g}, \dot{h}, \dot{k}$) vanish. -/
@[simp] theorem meeDrift_zero (mu : ℝ) (x : Fin 6 → ℝ) : meeDrift mu x 0 = 0 := rfl
@[simp] theorem meeDrift_one (mu : ℝ) (x : Fin 6 → ℝ) : meeDrift mu x 1 = 0 := rfl
@[simp] theorem meeDrift_two (mu : ℝ) (x : Fin 6 → ℝ) : meeDrift mu x 2 = 0 := rfl
@[simp] theorem meeDrift_three (mu : ℝ) (x : Fin 6 → ℝ) : meeDrift mu x 3 = 0 := rfl
@[simp] theorem meeDrift_four (mu : ℝ) (x : Fin 6 → ℝ) : meeDrift mu x 4 = 0 := rfl

/-- The sixth MEE drift component gives the Keplerian true-longitude angular rate
$\sqrt{\mu p} (w / p)^2$. -/
@[simp]
theorem meeDrift_five (mu : ℝ) (x : Fin 6 → ℝ) :
    meeDrift mu x 5 =
      Real.sqrt (mu * x 0) * ((1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5)) / x 0) ^ 2 :=
  rfl

/-- Strict positivity of the Keplerian true-longitude drift rate for $\mu > 0$, $p > 0$, and
$w \neq 0$. -/
theorem meeDrift_five_pos {mu : ℝ} {x : Fin 6 → ℝ} (hmu : 0 < mu) (hp : 0 < x 0)
    (hw : 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) ≠ 0) :
    0 < meeDrift mu x 5 := by
  rw [meeDrift_five]
  exact mul_pos (Real.sqrt_pos.mpr (mul_pos hmu hp)) (sq_pos_of_ne_zero (div_ne_zero hw hp.ne'))

/-- Canonical Walker–Junkins–Taheri $6 \times 3$ control influence matrix $\mathbb{B}(\mathbf{x})$
mapping LVLH accelerations $[a_r, a_t, a_n]^{\top}$ to MEE time derivatives. -/
@[expose] def meeControlMat (mu : ℝ) (x : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  let p := x 0; let f := x 1; let g := x 2; let h := x 3; let k := x 4; let l := x 5
  let sl := Real.sin l; let cl := Real.cos l; let w := 1 + f * cl + g * sl
  let sSq := 1 + h ^ 2 + k ^ 2; let m1 := Real.sqrt (p / mu); let m2 := h * sl - k * cl
  Matrix.of
    ![ ![0, (2 * p / w) * m1, 0],
       ![m1 * sl, m1 * (((w + 1) * cl + f) / w), -(g / w) * m1 * m2],
       ![-(m1 * cl), m1 * (((w + 1) * sl + g) / w), (f / w) * m1 * m2],
       ![0, 0, m1 * (sSq * cl / (2 * w))],
       ![0, 0, m1 * (sSq * sl / (2 * w))],
       ![0, 0, (1 / w) * m1 * m2] ]

/-- Definitional unfolding of `meeControlMat`. -/
theorem meeControlMat_def (mu : ℝ) (x : Fin 6 → ℝ) :
    meeControlMat mu x =
      (let p := x 0; let f := x 1; let g := x 2; let h := x 3; let k := x 4; let l := x 5
       let sl := Real.sin l; let cl := Real.cos l; let w := 1 + f * cl + g * sl
       let sSq := 1 + h ^ 2 + k ^ 2; let m1 := Real.sqrt (p / mu); let m2 := h * sl - k * cl
       Matrix.of
         ![ ![0, (2 * p / w) * m1, 0],
            ![m1 * sl, m1 * (((w + 1) * cl + f) / w), -(g / w) * m1 * m2],
            ![-(m1 * cl), m1 * (((w + 1) * sl + g) / w), (f / w) * m1 * m2],
            ![0, 0, m1 * (sSq * cl / (2 * w))],
            ![0, 0, m1 * (sSq * sl / (2 * w))],
            ![0, 0, (1 / w) * m1 * m2] ]) := rfl

/-- Circular equatorial specialization ($f = g = h = k = 0$) of the MEE control influence matrix. -/
theorem meeControlMat_circularEquatorial (mu p l : ℝ) :
    meeControlMat mu ![p, 0, 0, 0, 0, l] =
      let m1 := Real.sqrt (p / mu)
      Matrix.of
        ![ ![0, 2 * p * m1, 0],
           ![m1 * Real.sin l, 2 * m1 * Real.cos l, 0],
           ![-(m1 * Real.cos l), 2 * m1 * Real.sin l, 0],
           ![0, 0, m1 * (Real.cos l / 2)],
           ![0, 0, m1 * (Real.sin l / 2)],
           ![0, 0, 0] ] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [meeControlMat_def] <;> ring

/-- General MEE state right-hand side $\dot{\mathbf{x}} = \mathbf{A}(\mathbf{x}, t) +
\mathbb{B}(\mathbf{x}, t)\mathbf{a}$ for LVLH non-two-body acceleration $\mathbf{a}$. -/
@[expose] def meeStateRHS (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Fin 6 → ℝ :=
  A x t + B x t *ᵥ a.ofLp

/-- Definitional unfolding of `meeStateRHS`. -/
theorem meeStateRHS_def (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    meeStateRHS A B x a t = A x t + B x t *ᵥ a.ofLp := rfl

/-- Zero non-two-body acceleration reduces `meeStateRHS` to the unforced drift
$\mathbf{A}(\mathbf{x}, t)$. -/
@[simp]
theorem meeStateRHS_zero_accel (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (x : Fin 6 → ℝ) (t : ℝ) :
    meeStateRHS A B x 0 t = A x t := by simp [meeStateRHS_def]

/-- Additivity of `meeStateRHS` with respect to LVLH acceleration perturbations. -/
theorem meeStateRHS_add_accel (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    meeStateRHS A B x (a₁ + a₂) t = meeStateRHS A B x a₁ t + B x t *ᵥ a₂.ofLp := by
  simp [meeStateRHS_def, Matrix.mulVec_add, add_assoc]

/-- Total non-two-body LVLH acceleration $\mathbf{a} = \mathbf{u}_{\mathrm{prop}} +
\mathbf{a}_{\mathrm{sb}}$ combining VIVT thrust acceleration and secondary-body perturbations. -/
@[expose] def totalLvlhAccel {ι : Type*} [Fintype ι] (eta P c m : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (bodies : ι → SecondaryBody)
    (rSun r v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vivtPropulsiveAccel eta P c m alphaHat + secondaryBodyLvlhAccel bodies rSun r v

/-- Definitional unfolding of `totalLvlhAccel`. -/
theorem totalLvlhAccel_def {ι : Type*} [Fintype ι] (eta P c m : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (bodies : ι → SecondaryBody)
    (rSun r v : EuclideanSpace ℝ (Fin 3)) :
    totalLvlhAccel eta P c m alphaHat bodies rSun r v =
      vivtPropulsiveAccel eta P c m alphaHat + secondaryBodyLvlhAccel bodies rSun r v := rfl

/-- Complete coupled state-and-mass right-hand side $(\dot{\mathbf{x}}, \dot{m})$ for a spacecraft
with VIVT propulsion and secondary-body perturbations in Modified Equinoctial Elements, evaluating
$\mathbf{a}_{\mathrm{sb}}$ at the state-coupled Cartesian coordinates
$(\mathbf{r}(\mathbf{x}), \mathbf{v}(\mu, \mathbf{x}))$. -/
@[expose] def vivtStateMassRHS {ι : Type*} [Fintype ι] (mu : ℝ)
    (bodies : ι → SecondaryBody) (rSun : EuclideanSpace ℝ (Fin 3))
    (eta P c : ℝ) (alphaHat : EuclideanSpace ℝ (Fin 3))
    (x : Fin 6 → ℝ) (m : ℝ) (t : ℝ) : (Fin 6 → ℝ) × ℝ :=
  (meeStateRHS (fun y _ => meeDrift mu y) (fun y _ => meeControlMat mu y) x
    (totalLvlhAccel eta P c m alphaHat bodies rSun (meePosition x) (meeVelocity mu x)) t,
   vivtMassRate eta P c)

/-- Definitional unfolding of `vivtStateMassRHS`. -/
theorem vivtStateMassRHS_def {ι : Type*} [Fintype ι] (mu : ℝ)
    (bodies : ι → SecondaryBody) (rSun : EuclideanSpace ℝ (Fin 3))
    (eta P c : ℝ) (alphaHat : EuclideanSpace ℝ (Fin 3))
    (x : Fin 6 → ℝ) (m : ℝ) (t : ℝ) :
    vivtStateMassRHS mu bodies rSun eta P c alphaHat x m t =
      (meeStateRHS (fun y _ => meeDrift mu y) (fun y _ => meeControlMat mu y) x
        (totalLvlhAccel eta P c m alphaHat bodies rSun (meePosition x) (meeVelocity mu x)) t,
       vivtMassRate eta P c) := rfl

/-- Additive splitting of the MEE state derivative in `vivtStateMassRHS` into two-body drift,
VIVT propulsive term, and state-coupled secondary-body perturbation term. -/
theorem vivtStateMassRHS_fst_eq {ι : Type*} [Fintype ι] (mu : ℝ)
    (bodies : ι → SecondaryBody) (rSun : EuclideanSpace ℝ (Fin 3))
    (eta P c : ℝ) (alphaHat : EuclideanSpace ℝ (Fin 3))
    (x : Fin 6 → ℝ) (m : ℝ) (t : ℝ) :
    (vivtStateMassRHS mu bodies rSun eta P c alphaHat x m t).1 =
      meeDrift mu x + meeControlMat mu x *ᵥ (vivtPropulsiveAccel eta P c m alphaHat).ofLp +
        meeControlMat mu x *ᵥ
          (secondaryBodyLvlhAccel bodies rSun (meePosition x) (meeVelocity mu x)).ofLp := by
  rw [vivtStateMassRHS_def, meeStateRHS_def, totalLvlhAccel_def]
  change meeDrift mu x + meeControlMat mu x *ᵥ
      ((vivtPropulsiveAccel eta P c m alphaHat).ofLp +
        (secondaryBodyLvlhAccel bodies rSun (meePosition x) (meeVelocity mu x)).ofLp) = _
  rw [Matrix.mulVec_add, add_assoc]

/-- Two-body specialization (`IsEmpty ι`) of `vivtStateMassRHS`, omitting secondary-body
perturbations. -/
theorem vivtStateMassRHS_twoBody_fst {ι : Type*} [Fintype ι] [IsEmpty ι] (mu : ℝ)
    (bodies : ι → SecondaryBody) (rSun : EuclideanSpace ℝ (Fin 3))
    (eta P c : ℝ) (alphaHat : EuclideanSpace ℝ (Fin 3))
    (x : Fin 6 → ℝ) (m : ℝ) (t : ℝ) :
    (vivtStateMassRHS mu bodies rSun eta P c alphaHat x m t).1 =
      meeDrift mu x + meeControlMat mu x *ᵥ (vivtPropulsiveAccel eta P c m alphaHat).ofLp := by
  rw [vivtStateMassRHS_fst_eq, secondaryBodyLvlhAccel_empty]; simp

/-- Zero-power coast-arc specialization ($P = 0$) of `vivtStateMassRHS`: mass rate vanishes and
the MEE derivative reduces to two-body drift plus state-coupled secondary-body perturbations. -/
theorem vivtStateMassRHS_zeroPower {ι : Type*} [Fintype ι] (mu : ℝ)
    (bodies : ι → SecondaryBody) (rSun : EuclideanSpace ℝ (Fin 3))
    (eta c : ℝ) (alphaHat : EuclideanSpace ℝ (Fin 3))
    (x : Fin 6 → ℝ) (m : ℝ) (t : ℝ) :
    vivtStateMassRHS mu bodies rSun eta 0 c alphaHat x m t =
      (meeDrift mu x + meeControlMat mu x *ᵥ
        (secondaryBodyLvlhAccel bodies rSun (meePosition x) (meeVelocity mu x)).ofLp, 0) := by
  rw [Prod.ext_iff]
  refine ⟨?_, by simp [vivtStateMassRHS_def, vivtMassRate_def]⟩
  rw [vivtStateMassRHS_fst_eq]
  have hprop : vivtPropulsiveAccel eta 0 c m alphaHat = 0 := by simp [vivtPropulsiveAccel_def]
  rw [hprop]; simp

/-- Non-degenerate intended-domain witness instantiating `SolarArray`, `SpacecraftPpuLoad`,
`VivtThruster`, `IsAdmissibleVivtControl`, `meePosition`, `meeVelocity`,
`inertialToLvlhMatrix ∈ specialOrthogonalGroup (Fin 3) ℝ`, and `vivtStateMassRHS` on
$1\ \mathrm{AU}$ heliocentric Earth-departure parameters. -/
theorem exists_earthDeparture_vivt_witness :
    ∃ (spec : SolarArray) (load : SpacecraftPpuLoad) (eng : VivtThruster)
      (alphaHat : EuclideanSpace ℝ (Fin 3)) (P c : ℝ)
      (rSun : EuclideanSpace ℝ (Fin 3)) (bodies : Fin 1 → SecondaryBody)
      (x : Fin 6 → ℝ) (m t : ℝ),
      0 < spec.p0Bol ∧ 0 < spec.sigma ∧ spec.sigma < 1 ∧
      availablePower spec load 1 1 < availablePower spec load 0 1 ∧
      IsAdmissibleVivtControl eng alphaHat P c ∧ 0 < vivtThrust eng.eta P c ∧
      vecCross (meePosition x) (meeVelocity 132712440018 x) ≠ 0 ∧
      inertialToLvlhMatrix (meePosition x) (meeVelocity 132712440018 x) ∈
        Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      0 < (vivtStateMassRHS (132712440018 : ℝ) bodies rSun eng.eta P c alphaHat x m t).1 5 ∧
      (vivtStateMassRHS (132712440018 : ℝ) bodies rSun eng.eta P c alphaHat x m t).2 < 0 := by
  let spec : SolarArray := laipertSolarArray 10000 (1 / 50)
  let load : SpacecraftPpuLoad := ⟨400, 0, 0⟩
  let g0 : ℝ := 980665 / 100000
  let eng : VivtThruster := ⟨65 / 100, 0, 9600, 3000 * g0, 6000 * g0, g0⟩
  let alphaHat : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  let bodies : Fin 1 → SecondaryBody := fun _ => ⟨126686534, !₂[778000000, 0, 0]⟩
  let x : Fin 6 → ℝ := ![149597870, 1 / 50, -1 / 100, 1 / 20, -1 / 25, 0]
  let mu : ℝ := 132712440018
  have hrad : 0 < solarRadialFactor spec 1 := by
    rw [solarRadialFactor_laipert_one]; norm_num
  have hdeg : availablePower spec load 1 1 < availablePower spec load 0 1 :=
    availablePower_lt_zeroDecay spec load (by norm_num [spec, laipertSolarArray_def])
      (by norm_num [spec, laipertSolarArray_def]) zero_lt_one hrad
      (by norm_num [spec, laipertSolarArray_def])
  have hadm : IsAdmissibleVivtControl eng alphaHat 9600 (4500 * g0) := by
    rw [isAdmissibleVivtControl_iff]
    refine ⟨?_, by norm_num [eng], by norm_num [eng], by norm_num [eng, g0], by norm_num [eng, g0]⟩
    rw [norm_eq_one_iff_dotProduct]; simp [alphaHat, dotProduct, Fin.sum_univ_three]
  have hrv : vecCross (meePosition x) (meeVelocity mu x) ≠ 0 :=
    vecCross_meePosition_meeVelocity_ne_zero (by norm_num [mu]) (by norm_num [x]) (by norm_num [x])
  have hmrate : (vivtStateMassRHS mu bodies 0 eng.eta 9600 (4500 * g0) alphaHat x 4000 0).2 < 0 :=
    vivtMassRate_neg (by norm_num [eng]) (by norm_num) (by norm_num [g0])
  have hldot :
      0 < (vivtStateMassRHS mu bodies 0 eng.eta 9600 (4500 * g0) alphaHat x 4000 0).1 5 := by
    rw [vivtStateMassRHS_fst_eq]
    have hprop5 : (meeControlMat mu x *ᵥ
        (vivtPropulsiveAccel eng.eta 9600 (4500 * g0) 4000 alphaHat).ofLp) 5 = 0 := by
      simp [meeControlMat, vivtPropulsiveAccel, alphaHat, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    set asb := secondaryBodyLvlhAccel bodies 0 (meePosition x) (meeVelocity mu x)
    have hr_norm : ‖meePosition x‖ = 149597870 / (51 / 50) := by
      rw [norm_meePosition (by norm_num [x]) (by norm_num [x])]; norm_num [x]
    have hr0_lt : (meePosition x).ofLp (0 : Fin 3) < 200000000 := by
      simp [meePosition_def, x]; norm_num
    have hrJ_lb : (500000000 : ℝ) ≤ ‖meePosition x - (bodies 0).pos‖ := by
      have h0 : |(meePosition x - (bodies 0).pos).ofLp (0 : Fin 3)| ≤
          ‖meePosition x - (bodies 0).pos‖ :=
        PiLp.norm_apply_le (meePosition x - (bodies 0).pos) (0 : Fin 3)
      have hdiff : 778000000 - (meePosition x).ofLp (0 : Fin 3) ≤
          |(meePosition x - (bodies 0).pos).ofLp (0 : Fin 3)| := by
        simp only [PiLp.sub_apply, bodies, Matrix.cons_val_zero]
        linarith [neg_le_abs ((meePosition x).ofLp (0 : Fin 3) - 778000000)]
      linarith
    have hasb_norm : ‖asb‖ ≤ 1 / 1000000 := by
      have hle := norm_secondaryBodyLvlhAccel_le bodies 0 (meePosition x) (meeVelocity mu x) hrv
        (fun _ => by norm_num [bodies])
        (by intro h; have hn := congrArg norm h; simp [hr_norm] at hn)
        (fun _ h => by
          have hn := sub_eq_zero.mpr h; rw [hn, norm_zero] at hrJ_lb; norm_num at hrJ_lb)
      have h1 : (‖meePosition x - (0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2)⁻¹ ≤
          (140000000 ^ 2 : ℝ)⁻¹ := by
        rw [sub_zero, hr_norm]; norm_num
      have h2 : (‖meePosition x - (bodies 0).pos‖ ^ 2)⁻¹ ≤ (500000000 ^ 2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hrJ_lb 2)
      have hle' : ‖asb‖ ≤ 126686534 * ((‖meePosition x - 0‖ ^ 2)⁻¹ +
          (‖meePosition x - (bodies 0).pos‖ ^ 2)⁻¹) := by simpa [asb, bodies] using hle
      linarith
    have hasb2_neg : -(1 / 1000000 : ℝ) ≤ asb.ofLp (2 : Fin 3) :=
      (abs_le.mp ((PiLp.norm_apply_le asb (2 : Fin 3)).trans hasb_norm)).1
    have hmu_sq : √mu * √mu = mu := Real.mul_self_sqrt (by norm_num [mu])
    have hsqrt_mu_pos : 0 < √mu := Real.sqrt_pos.mpr (by norm_num [mu])
    have hdrift_val : meeDrift mu x 5 = √mu * √149597870 * ((51 / 50 : ℝ) / 149597870) ^ 2 := by
      have hraw : meeDrift mu x 5 = √mu * √149597870 * ((1 + 50⁻¹) / 149597870) ^ 2 := by
        simp [meeDrift_five, x, mu]
      rw [hraw]; ring
    have hsb_val : (meeControlMat mu x *ᵥ asb.ofLp) 5 =
        √mu * √149597870 * (((50 / 51 : ℝ) * 25⁻¹ / mu) * asb.ofLp 2) := by
      have hraw : (meeControlMat mu x *ᵥ asb.ofLp) 5 =
          -((1 + 50⁻¹)⁻¹ * (√149597870 / √mu) * (-1 / 25) * asb.ofLp 2) := by
        simp [meeControlMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, x]
      rw [hraw]
      calc _ = √mu * √149597870 * (50 / 51 * 25⁻¹ / (√mu * √mu) * asb.ofLp 2) := by
            field_simp [hsqrt_mu_pos.ne']; ring
        _ = _ := by rw [hmu_sq]
    have hcoeff_pos : 0 < ((51 / 50 : ℝ) / 149597870) ^ 2 +
        ((50 / 51 : ℝ) * 25⁻¹ / mu) * asb.ofLp 2 := by
      have hbound := mul_le_mul_of_nonneg_left hasb2_neg
        (by norm_num [mu] : (0 : ℝ) ≤ (50 / 51 : ℝ) * 25⁻¹ / mu)
      norm_num [mu] at hbound ⊢; linarith
    simp only [Pi.add_apply]; rw [hprop5, add_zero]
    change 0 < meeDrift mu x 5 + (meeControlMat mu x *ᵥ asb.ofLp) 5
    rw [hdrift_val, hsb_val, ← mul_add]
    exact mul_pos (mul_pos hsqrt_mu_pos (Real.sqrt_pos.mpr (by norm_num))) hcoeff_pos
  exact ⟨spec, load, eng, alphaHat, 9600, 4500 * g0, 0, bodies, x, 4000, 0,
    by norm_num [spec, laipertSolarArray_def], by norm_num [spec, laipertSolarArray_def],
    by norm_num [spec, laipertSolarArray_def], hdeg, hadm,
    vivtThrust_pos (by norm_num [eng]) (by norm_num) (by norm_num [g0]),
    hrv, inertialToLvlhMatrix_mem_specialOrthogonalGroup hrv, hldot, hmrate⟩

end Papers.arxiv_1910_09109

module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amin Talaeizadeh, Duarte Antunes, Hossein Nejat Pishkenari, and Aria Alasty, "Optimal-time
Quadcopter Descent Trajectories Avoiding the Vortex Ring and Autorotation States", arXiv:1909.09069
(v1), https://arxiv.org/abs/1909.09069v1. Original paper copyright (c) 2019 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
models, definitions, theorems, and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Carriers, Parameters, and Admissible Bounds for Quadcopter VRS Avoidance

This module establishes the canonical Euclidean state and control carriers, physical quadcopter
parameter bundles, simplified Vortex Ring State (VRS) critical-angle constants, and 2D trajectory
box bounds for the formalization of Talaeizadeh, Antunes, Nejat Pishkenari, and Alasty,
*Optimal-time Quadcopter Descent Trajectories Avoiding the Vortex Ring and Autorotation States*
(`arXiv:1909.09069v1`).

## Main declarations

* `Papers.arxiv_1909_09069.Vec3`, `Papers.arxiv_1909_09069.QuadMotorThrusts`,
  `Papers.arxiv_1909_09069.QuadMotorTorques`, `Papers.arxiv_1909_09069.mkVec3`,
  `Papers.arxiv_1909_09069.norm_sq_mkVec3`: 3D Euclidean vector carrier and four-motor
  thrust/torque carriers.
* `Papers.arxiv_1909_09069.PlanarState`, `Papers.arxiv_1909_09069.PlanarControl`,
  `Papers.arxiv_1909_09069.mkPlanarState`, `Papers.arxiv_1909_09069.PlanarState.posY`,
  `Papers.arxiv_1909_09069.PlanarState.velY`, `Papers.arxiv_1909_09069.PlanarState.posZ`,
  `Papers.arxiv_1909_09069.PlanarState.velZ`, `Papers.arxiv_1909_09069.PlanarState.roll`,
  `Papers.arxiv_1909_09069.mkPlanarControl`,
  `Papers.arxiv_1909_09069.PlanarControl.collectiveAccel`,
  `Papers.arxiv_1909_09069.PlanarControl.rollRate`: canonical 5-dimensional planar state and
  2-dimensional planar control carriers.
* `Papers.arxiv_1909_09069.standardGravity`, `Papers.arxiv_1909_09069.standardAirDensity`,
  `Papers.arxiv_1909_09069.vrsCriticalAngleDeg`, `Papers.arxiv_1909_09069.vrsCriticalAngle`,
  `Papers.arxiv_1909_09069.vrsSlope`, `Papers.arxiv_1909_09069.vrsSlope_lt_inv_sqrt_three`,
  `Papers.arxiv_1909_09069.vrsSlope_lt_one`: physical environment constants and the VRS critical
  angle `20° = π / 9` and slope `tan (π / 9)`.
* `Papers.arxiv_1909_09069.QuadcopterParams`,
  `Papers.arxiv_1909_09069.QuadcopterParams.IsPhysical`,
  `Papers.arxiv_1909_09069.standardQuadcopterParams`,
  `Papers.arxiv_1909_09069.section2RotorParams`, `Papers.arxiv_1909_09069.mamboQuadcopterParams`,
  `Papers.arxiv_1909_09069.exists_not_isPhysical_quadcopterParams`: physical quadcopter parameter
  bundle with positive-definiteness of the inertia tensor and concrete paper parameter
  instantiations plus a non-physical sharpness witness.
* `Papers.arxiv_1909_09069.PlanarBounds`, `Papers.arxiv_1909_09069.PlanarBounds.IsConsistent`,
  `Papers.arxiv_1909_09069.PlanarBounds.AdmitsState`,
  `Papers.arxiv_1909_09069.PlanarBounds.AdmitsControl`,
  `Papers.arxiv_1909_09069.PlanarBounds.admissibleStateSet`,
  `Papers.arxiv_1909_09069.PlanarBounds.admissibleControlSet`,
  `Papers.arxiv_1909_09069.PlanarBounds.convex_admissibleStateSet`,
  `Papers.arxiv_1909_09069.PlanarBounds.convex_admissibleControlSet`,
  `Papers.arxiv_1909_09069.table1Bounds`, `Papers.arxiv_1909_09069.table2NarrowBounds`,
  `Papers.arxiv_1909_09069.table2MediumBounds`, `Papers.arxiv_1909_09069.table2WideBounds`,
  `Papers.arxiv_1909_09069.table2FlipFixedYBounds`,
  `Papers.arxiv_1909_09069.table2FlipFreeYBounds`: box constraints for the 2D optimal descent
  problem, convexity of admissible state and control sets, and concrete Table 1 / Table 2
  instantiations.

## Source correspondence

* Section II (`\label{sec:Problem Formulation}`), Eq. `\label{eq:InducedVelHover}`, and
  Figures 4–5 captions (lines 173–205): `standardAirDensity`, `section2RotorParams`,
  `isPhysical_section2RotorParams`.
* Section III (`\label{sec:Identification}`), Definition 1 (`\label{eq:Constraint}`):
  `vrsCriticalAngleDeg`, `vrsCriticalAngle`, `vrsSlope`, `vrsCriticalAngle_eq_pi_div_nine`,
  `vrsSlope_pos`, `vrsSlope_lt_inv_sqrt_three`, `vrsSlope_lt_one`.
* Section IV-A (`\label{subsec:QuadEoM}`), Eqs. `\label{eq:DOA}`, `\label{eq:XshapeTorques}`,
  `\label{eq:AngularMomentum}`, `\label{eq:eom}`: `Vec3`, `QuadMotorThrusts`,
  `QuadMotorTorques`, `QuadcopterParams`, `QuadcopterParams.IsPhysical`.
* Section IV-B (`\label{sec:2Danal}`), Eq. `\label{2Deom}`, Eq. `\label{eq:constraintHamilton}`,
  Table 1 (`\label{table:ICBound}`), Table 2 (`\label{table:review}`): `PlanarState`,
  `PlanarControl`, `PlanarBounds`, `table1Bounds`, `table2NarrowBounds`, `table2MediumBounds`,
  `table2WideBounds`, `table2FlipFixedYBounds`, `table2FlipFreeYBounds`,
  `table1Bounds_admits_hover_init`, `table1Bounds_admits_hover_final`,
  `table1Bounds_admits_hover_control`.
* Section V (`\label{sec:Experiments}`), Parrot Mambo parameters (line 804):
  `mamboQuadcopterParams`, `isPhysical_mamboQuadcopterParams`.
-/

@[expose] public section

namespace Papers.arxiv_1909_09069

noncomputable section

/-! ### Canonical Euclidean 3D and 2D state/control carriers -/

/-- Three-dimensional Euclidean vector carrier for positions, velocities, forces, torques, and
angular velocities in inertial or body-fixed coordinates. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Thrust output vector `(T₁, T₂, T₃, T₄)` across the four quadcopter motors. -/
abbrev QuadMotorThrusts : Type := Fin 4 → ℝ

/-- Reaction torque vector `(M₁, M₂, M₃, M₄)` across the four quadcopter motors. -/
abbrev QuadMotorTorques : Type := Fin 4 → ℝ

/-- Constructs a 3D Euclidean vector from Cartesian coordinates `(x, y, z)`. -/
def mkVec3 (x y z : ℝ) : Vec3 := WithLp.toLp 2 ![x, y, z]

theorem mkVec3_def (x y z : ℝ) : mkVec3 x y z = WithLp.toLp 2 ![x, y, z] := rfl

theorem mkVec3_apply (x y z : ℝ) (i : Fin 3) : mkVec3 x y z i = ![x, y, z] i := rfl

@[simp, grind =]
theorem mkVec3_apply_zero (x y z : ℝ) : mkVec3 x y z 0 = x := rfl

@[simp, grind =]
theorem mkVec3_apply_one (x y z : ℝ) : mkVec3 x y z 1 = y := rfl

@[simp, grind =]
theorem mkVec3_apply_two (x y z : ℝ) : mkVec3 x y z 2 = z := rfl

@[simp]
theorem mkVec3_eta (v : Vec3) : mkVec3 (v 0) (v 1) (v 2) = v := by
  ext i
  fin_cases i <;> rfl

/-- Squared Euclidean norm of `mkVec3 x y z` in `Vec3`. -/
theorem norm_sq_mkVec3 (x y z : ℝ) : ‖mkVec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mkVec3_apply_zero, mkVec3_apply_one,
    mkVec3_apply_two, add_assoc]

/-- Five-dimensional planar quadcopter state vector `S = (Y, V_Y, Z, V_Z, φ)` in `ℝ⁵`. -/
abbrev PlanarState : Type := EuclideanSpace ℝ (Fin 5)

/-- Two-dimensional planar quadcopter control vector `U = (f_coll, ω_x)` in `ℝ²`. -/
abbrev PlanarControl : Type := EuclideanSpace ℝ (Fin 2)

/-- Constructs a planar quadcopter state `(Y, V_Y, Z, V_Z, φ)` in `PlanarState`. -/
def mkPlanarState (y vy z vz phi : ℝ) : PlanarState := WithLp.toLp 2 ![y, vy, z, vz, phi]

theorem mkPlanarState_def (y vy z vz phi : ℝ) :
    mkPlanarState y vy z vz phi = WithLp.toLp 2 ![y, vy, z, vz, phi] := rfl

theorem mkPlanarState_apply (y vy z vz phi : ℝ) (i : Fin 5) :
    mkPlanarState y vy z vz phi i = ![y, vy, z, vz, phi] i := rfl

@[simp, grind =]
theorem mkPlanarState_apply_zero (y vy z vz phi : ℝ) : mkPlanarState y vy z vz phi 0 = y := rfl

@[simp, grind =]
theorem mkPlanarState_apply_one (y vy z vz phi : ℝ) : mkPlanarState y vy z vz phi 1 = vy := rfl

@[simp, grind =]
theorem mkPlanarState_apply_two (y vy z vz phi : ℝ) : mkPlanarState y vy z vz phi 2 = z := rfl

@[simp, grind =]
theorem mkPlanarState_apply_three (y vy z vz phi : ℝ) : mkPlanarState y vy z vz phi 3 = vz := rfl

@[simp, grind =]
theorem mkPlanarState_apply_four (y vy z vz phi : ℝ) : mkPlanarState y vy z vz phi 4 = phi := rfl

/-- Horizontal inertial position `Y` of a planar state. -/
def PlanarState.posY (S : PlanarState) : ℝ := S 0

/-- Horizontal inertial velocity `V_Y` of a planar state. -/
def PlanarState.velY (S : PlanarState) : ℝ := S 1

/-- Downward inertial position `Z` of a planar state (NED convention). -/
def PlanarState.posZ (S : PlanarState) : ℝ := S 2

/-- Downward inertial velocity `V_Z` of a planar state (NED convention). -/
def PlanarState.velZ (S : PlanarState) : ℝ := S 3

/-- Roll angle `φ` of a planar state. -/
def PlanarState.roll (S : PlanarState) : ℝ := S 4

theorem PlanarState.posY_def (S : PlanarState) : S.posY = S 0 := rfl

theorem PlanarState.velY_def (S : PlanarState) : S.velY = S 1 := rfl

theorem PlanarState.posZ_def (S : PlanarState) : S.posZ = S 2 := rfl

theorem PlanarState.velZ_def (S : PlanarState) : S.velZ = S 3 := rfl

theorem PlanarState.roll_def (S : PlanarState) : S.roll = S 4 := rfl

@[simp, grind =]
theorem mkPlanarState_posY (y vy z vz phi : ℝ) : (mkPlanarState y vy z vz phi).posY = y := rfl

@[simp, grind =]
theorem mkPlanarState_velY (y vy z vz phi : ℝ) : (mkPlanarState y vy z vz phi).velY = vy := rfl

@[simp, grind =]
theorem mkPlanarState_posZ (y vy z vz phi : ℝ) : (mkPlanarState y vy z vz phi).posZ = z := rfl

@[simp, grind =]
theorem mkPlanarState_velZ (y vy z vz phi : ℝ) : (mkPlanarState y vy z vz phi).velZ = vz := rfl

@[simp, grind =]
theorem mkPlanarState_roll (y vy z vz phi : ℝ) : (mkPlanarState y vy z vz phi).roll = phi := rfl

@[simp]
theorem mkPlanarState_eta (S : PlanarState) :
    mkPlanarState S.posY S.velY S.posZ S.velZ S.roll = S := by
  ext i
  fin_cases i <;> rfl

/-- Extensionality of `PlanarState` in terms of its five named coordinates. -/
theorem PlanarState.ext_coords {S T : PlanarState} (hy : S.posY = T.posY)
    (hvy : S.velY = T.velY) (hz : S.posZ = T.posZ) (hvz : S.velZ = T.velZ)
    (hphi : S.roll = T.roll) : S = T := by
  rw [← mkPlanarState_eta S, ← mkPlanarState_eta T, hy, hvy, hz, hvz, hphi]

/-- Constructs a planar quadcopter control input `(f_coll, ω_x)` in `PlanarControl`. -/
def mkPlanarControl (fColl omegaX : ℝ) : PlanarControl := WithLp.toLp 2 ![fColl, omegaX]

theorem mkPlanarControl_def (fColl omegaX : ℝ) :
    mkPlanarControl fColl omegaX = WithLp.toLp 2 ![fColl, omegaX] := rfl

theorem mkPlanarControl_apply (fColl omegaX : ℝ) (i : Fin 2) :
    mkPlanarControl fColl omegaX i = ![fColl, omegaX] i := rfl

@[simp, grind =]
theorem mkPlanarControl_apply_zero (fColl omegaX : ℝ) :
    mkPlanarControl fColl omegaX 0 = fColl := rfl

@[simp, grind =]
theorem mkPlanarControl_apply_one (fColl omegaX : ℝ) :
    mkPlanarControl fColl omegaX 1 = omegaX := rfl

/-- Mass-normalized collective thrust acceleration `f_coll` of a planar control input. -/
def PlanarControl.collectiveAccel (U : PlanarControl) : ℝ := U 0

/-- Body roll angular rate `ω_x` of a planar control input. -/
def PlanarControl.rollRate (U : PlanarControl) : ℝ := U 1

theorem PlanarControl.collectiveAccel_def (U : PlanarControl) : U.collectiveAccel = U 0 := rfl

theorem PlanarControl.rollRate_def (U : PlanarControl) : U.rollRate = U 1 := rfl

@[simp, grind =]
theorem mkPlanarControl_collectiveAccel (fColl omegaX : ℝ) :
    (mkPlanarControl fColl omegaX).collectiveAccel = fColl := rfl

@[simp, grind =]
theorem mkPlanarControl_rollRate (fColl omegaX : ℝ) :
    (mkPlanarControl fColl omegaX).rollRate = omegaX := rfl

@[simp]
theorem mkPlanarControl_eta (U : PlanarControl) :
    mkPlanarControl U.collectiveAccel U.rollRate = U := by
  ext i
  fin_cases i <;> rfl

/-- Extensionality of `PlanarControl` in terms of its two named coordinates. -/
theorem PlanarControl.ext_coords {U V : PlanarControl}
    (hf : U.collectiveAccel = V.collectiveAccel) (ho : U.rollRate = V.rollRate) : U = V := by
  rw [← mkPlanarControl_eta U, ← mkPlanarControl_eta V, hf, ho]

/-! ### Environment and VRS critical angle constants -/

/-- Standard sea-level gravitational acceleration (`9.81 m/s²`). -/
def standardGravity : ℝ := 9.81

theorem standardGravity_def : standardGravity = 9.81 := rfl

/-- Positivity of `standardGravity`. -/
theorem standardGravity_pos : 0 < standardGravity := by
  rw [standardGravity_def]
  norm_num

/-- Standard sea-level air density (`1.2 kg/m³`). -/
def standardAirDensity : ℝ := 1.2

theorem standardAirDensity_def : standardAirDensity = 1.2 := rfl

/-- Positivity of `standardAirDensity`. -/
theorem standardAirDensity_pos : 0 < standardAirDensity := by
  rw [standardAirDensity_def]
  norm_num

/-- Critical VRS avoidance glide-slope angle in degrees (`20°`). -/
def vrsCriticalAngleDeg : ℝ := 20

theorem vrsCriticalAngleDeg_def : vrsCriticalAngleDeg = 20 := rfl

/-- Critical VRS avoidance glide-slope angle in radians (`20° = 20 * π / 180`). -/
def vrsCriticalAngle : ℝ := 20 * Real.pi / 180

theorem vrsCriticalAngle_def : vrsCriticalAngle = 20 * Real.pi / 180 := rfl

/-- Critical VRS avoidance glide-slope tangent `tan (20°)`. -/
def vrsSlope : ℝ := Real.tan vrsCriticalAngle

theorem vrsSlope_def : vrsSlope = Real.tan vrsCriticalAngle := rfl

/-- Simplifies `vrsCriticalAngle` to `π / 9`. -/
theorem vrsCriticalAngle_eq_pi_div_nine : vrsCriticalAngle = Real.pi / 9 := by
  rw [vrsCriticalAngle_def]
  ring

/-- Positivity of `vrsCriticalAngle`. -/
theorem vrsCriticalAngle_pos : 0 < vrsCriticalAngle := by
  rw [vrsCriticalAngle_eq_pi_div_nine]
  positivity

/-- Upper bound `vrsCriticalAngle < π / 6` (`20° < 30°`). -/
theorem vrsCriticalAngle_lt_pi_div_six : vrsCriticalAngle < Real.pi / 6 := by
  rw [vrsCriticalAngle_eq_pi_div_nine]
  linarith [Real.pi_pos]

/-- Upper bound `vrsCriticalAngle < π / 4` (`20° < 45°`). -/
theorem vrsCriticalAngle_lt_pi_div_four : vrsCriticalAngle < Real.pi / 4 := by
  linarith [vrsCriticalAngle_lt_pi_div_six, Real.pi_pos]

/-- Positivity of `vrsSlope`. -/
theorem vrsSlope_pos : 0 < vrsSlope := by
  rw [vrsSlope_def]
  exact Real.tan_pos_of_pos_of_lt_pi_div_two vrsCriticalAngle_pos
    (by linarith [vrsCriticalAngle_lt_pi_div_four, Real.pi_pos])

/-- Upper bound `vrsSlope < 1 / √3` (`tan (π / 9) < tan (π / 6)`). -/
theorem vrsSlope_lt_inv_sqrt_three : vrsSlope < 1 / √3 := by
  rw [vrsSlope_def, ← Real.tan_pi_div_six]
  exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two vrsCriticalAngle_pos.le
    (by linarith [Real.pi_pos]) vrsCriticalAngle_lt_pi_div_six

/-- Upper bound `vrsSlope < 1` (`tan (π / 9) < tan (π / 4)`). -/
theorem vrsSlope_lt_one : vrsSlope < 1 := by
  rw [vrsSlope_def, ← Real.tan_pi_div_four]
  exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two vrsCriticalAngle_pos.le
    (by linarith [Real.pi_pos]) vrsCriticalAngle_lt_pi_div_four

/-! ### Physical quadcopter parameter bundles -/

/-- Geometric, inertial, and aerodynamic parameters of a quadcopter and its rotor disks. -/
@[ext]
structure QuadcopterParams where
  /-- Total vehicle mass `m` (kg). -/
  mass : ℝ
  /-- Gravitational acceleration `g` (m/s²). -/
  gravity : ℝ
  /-- Distance `b` from the center of mass to each motor axis (m). -/
  armLength : ℝ
  /-- Single-motor hover thrust `T_Hover` (N). -/
  hoverThrust : ℝ
  /-- Ambient air density `ρ` (kg/m³). -/
  airDensity : ℝ
  /-- Swept area `A` of a single rotor blade disk (m²). -/
  diskArea : ℝ
  /-- Body-frame `3 × 3` inertia tensor `I` (kg·m²). -/
  inertia : Matrix (Fin 3) (Fin 3) ℝ

namespace QuadcopterParams

/-- Physical admissibility predicate requiring strictly positive scalar parameters and a positive
definite inertia tensor. -/
def IsPhysical (p : QuadcopterParams) : Prop :=
  0 < p.mass ∧ 0 < p.gravity ∧ 0 < p.armLength ∧ 0 < p.hoverThrust ∧
    0 < p.airDensity ∧ 0 < p.diskArea ∧ p.inertia.PosDef

@[simp, grind =]
theorem isPhysical_iff (p : QuadcopterParams) :
    p.IsPhysical ↔
      0 < p.mass ∧ 0 < p.gravity ∧ 0 < p.armLength ∧ 0 < p.hoverThrust ∧
        0 < p.airDensity ∧ 0 < p.diskArea ∧ p.inertia.PosDef :=
  Iff.rfl

/-- Strict positivity of vehicle mass for physical quadcopter parameters. -/
theorem mass_pos {p : QuadcopterParams} (hp : p.IsPhysical) : 0 < p.mass := hp.1

/-- Strict positivity of gravitational acceleration for physical quadcopter parameters. -/
theorem gravity_pos {p : QuadcopterParams} (hp : p.IsPhysical) : 0 < p.gravity := hp.2.1

/-- Strict positivity of motor arm length for physical quadcopter parameters. -/
theorem armLength_pos {p : QuadcopterParams} (hp : p.IsPhysical) : 0 < p.armLength := hp.2.2.1

/-- Strict positivity of hover thrust for physical quadcopter parameters. -/
theorem hoverThrust_pos {p : QuadcopterParams} (hp : p.IsPhysical) : 0 < p.hoverThrust :=
  hp.2.2.2.1

/-- Strict positivity of air density for physical quadcopter parameters. -/
theorem airDensity_pos {p : QuadcopterParams} (hp : p.IsPhysical) : 0 < p.airDensity :=
  hp.2.2.2.2.1

/-- Strict positivity of rotor disk area for physical quadcopter parameters. -/
theorem diskArea_pos {p : QuadcopterParams} (hp : p.IsPhysical) : 0 < p.diskArea :=
  hp.2.2.2.2.2.1

/-- Positive definiteness of the inertia tensor for physical quadcopter parameters. -/
theorem inertia_posDef {p : QuadcopterParams} (hp : p.IsPhysical) : p.inertia.PosDef :=
  hp.2.2.2.2.2.2

/-- Symmetry of the inertia tensor for physical quadcopter parameters. -/
theorem inertia_isSymm {p : QuadcopterParams} (hp : p.IsPhysical) : p.inertia.IsSymm :=
  (inertia_posDef hp).isHermitian.isSymm

/-- Strict positivity of the roll principal moment of inertia `I_{xx}`. -/
theorem inertia_xx_pos {p : QuadcopterParams} (hp : p.IsPhysical) : 0 < p.inertia 0 0 :=
  (inertia_posDef hp).diag_pos

end QuadcopterParams

open scoped ComplexOrder in
private lemma posDef_diagonal_fin3 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (Matrix.diagonal ![a, b, c]).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> assumption

/-- Representative 1 kg quadcopter parameter instantiation. -/
def standardQuadcopterParams : QuadcopterParams where
  mass := 1
  gravity := standardGravity
  armLength := 0.25
  hoverThrust := 9.81 / 4
  airDensity := standardAirDensity
  diskArea := Real.pi * 0.1 ^ 2
  inertia := Matrix.diagonal ![0.01, 0.01, 0.02]

theorem standardQuadcopterParams_def :
    standardQuadcopterParams =
      { mass := 1
        gravity := standardGravity
        armLength := 0.25
        hoverThrust := 9.81 / 4
        airDensity := standardAirDensity
        diskArea := Real.pi * 0.1 ^ 2
        inertia := Matrix.diagonal ![0.01, 0.01, 0.02] } := rfl

/-- Rotor disk parameters (`T_Hover = 0.5 kgf`, `ρ = 1.2 kg/m³`, disk diameter `0.2 m`) used in
the numerical Onera VRS/TWS plots. -/
def section2RotorParams : QuadcopterParams where
  mass := 2
  gravity := standardGravity
  armLength := 0.25
  hoverThrust := 0.5 * standardGravity
  airDensity := 1.2
  diskArea := Real.pi * 0.1 ^ 2
  inertia := Matrix.diagonal ![0.02, 0.02, 0.04]

theorem section2RotorParams_def :
    section2RotorParams =
      { mass := 2
        gravity := standardGravity
        armLength := 0.25
        hoverThrust := 0.5 * standardGravity
        airDensity := 1.2
        diskArea := Real.pi * 0.1 ^ 2
        inertia := Matrix.diagonal ![0.02, 0.02, 0.04] } := rfl

/-- Parrot Minidrone Mambo experimental parameter instantiation
(`63 g`, rotor diameter `6.5 cm`). -/
def mamboQuadcopterParams : QuadcopterParams where
  mass := 0.063
  gravity := standardGravity
  armLength := 0.06
  hoverThrust := 0.063 * standardGravity / 4
  airDensity := standardAirDensity
  diskArea := Real.pi * 0.0325 ^ 2
  inertia := Matrix.diagonal ![0.0001, 0.0001, 0.0002]

theorem mamboQuadcopterParams_def :
    mamboQuadcopterParams =
      { mass := 0.063
        gravity := standardGravity
        armLength := 0.06
        hoverThrust := 0.063 * standardGravity / 4
        airDensity := standardAirDensity
        diskArea := Real.pi * 0.0325 ^ 2
        inertia := Matrix.diagonal ![0.0001, 0.0001, 0.0002] } := rfl

/-- Physicality of `standardQuadcopterParams`. -/
theorem isPhysical_standardQuadcopterParams : standardQuadcopterParams.IsPhysical := by
  rw [QuadcopterParams.isPhysical_iff, standardQuadcopterParams_def]
  refine ⟨by norm_num, standardGravity_pos, by norm_num, by norm_num, standardAirDensity_pos,
    by positivity, posDef_diagonal_fin3 (by norm_num) (by norm_num) (by norm_num)⟩

/-- Physicality of `section2RotorParams`. -/
theorem isPhysical_section2RotorParams : section2RotorParams.IsPhysical := by
  rw [QuadcopterParams.isPhysical_iff, section2RotorParams_def]
  refine ⟨by norm_num, standardGravity_pos, by norm_num,
    mul_pos (by norm_num) standardGravity_pos, by norm_num,
    by positivity, posDef_diagonal_fin3 (by norm_num) (by norm_num) (by norm_num)⟩

/-- Physicality of `mamboQuadcopterParams`. -/
theorem isPhysical_mamboQuadcopterParams : mamboQuadcopterParams.IsPhysical := by
  rw [QuadcopterParams.isPhysical_iff, mamboQuadcopterParams_def]
  refine ⟨by norm_num, standardGravity_pos, by norm_num,
    div_pos (mul_pos (by norm_num) standardGravity_pos) (by norm_num),
    standardAirDensity_pos, by positivity,
    posDef_diagonal_fin3 (by norm_num) (by norm_num) (by norm_num)⟩

/-- Negative witness demonstrating that `QuadcopterParams.IsPhysical` is non-vacuous: setting the
mass to `0` violates `IsPhysical` even when all remaining parameters are physical. -/
theorem exists_not_isPhysical_quadcopterParams : ∃ p : QuadcopterParams, ¬ p.IsPhysical := by
  refine ⟨{ standardQuadcopterParams with mass := 0 }, ?_⟩
  intro hp
  have hm : (0 : ℝ) < 0 := QuadcopterParams.mass_pos hp
  exact lt_irrefl 0 hm

/-! ### Planar admissible state and control bounds -/

/-- Box bounds on the planar state `(Y, V_Y, Z, V_Z, φ)` and control `(f_coll, ω_x)`. When
`phiBounds = some (phiMin, phiMax)`, the roll angle satisfies `phiMin ≤ φ ≤ phiMax`; when
`phiBounds = none`, the roll angle `φ ∈ ℝ` is unrestricted (`free`). -/
@[ext]
structure PlanarBounds where
  /-- Lower bound on horizontal position `Y`. -/
  yMin : ℝ
  /-- Upper bound on horizontal position `Y`. -/
  yMax : ℝ
  /-- Lower bound on horizontal velocity `V_Y`. -/
  vyMin : ℝ
  /-- Upper bound on horizontal velocity `V_Y`. -/
  vyMax : ℝ
  /-- Lower bound on downward position `Z`. -/
  zMin : ℝ
  /-- Upper bound on downward position `Z`. -/
  zMax : ℝ
  /-- Lower bound on downward velocity `V_Z`. -/
  vzMin : ℝ
  /-- Upper bound on downward velocity `V_Z`. -/
  vzMax : ℝ
  /-- Optional lower/upper bounds `(phiMin, phiMax)` on roll angle `φ` (`none` means free). -/
  phiBounds : Option (ℝ × ℝ)
  /-- Lower bound on collective thrust acceleration `f_coll`. -/
  fCollMin : ℝ
  /-- Upper bound on collective thrust acceleration `f_coll`. -/
  fCollMax : ℝ
  /-- Lower bound on body roll rate `ω_x`. -/
  omegaMin : ℝ
  /-- Upper bound on body roll rate `ω_x`. -/
  omegaMax : ℝ

namespace PlanarBounds

/-- Predicate asserting that a roll angle `phi : ℝ` satisfies an optional roll interval
`phiBounds : Option (ℝ × ℝ)` (`none` imposes no restriction). -/
def AdmitsRoll (phiBounds : Option (ℝ × ℝ)) (phi : ℝ) : Prop :=
  match phiBounds with
  | none => True
  | some (phiMin, phiMax) => phiMin ≤ phi ∧ phi ≤ phiMax

theorem admitsRoll_def (phiBounds : Option (ℝ × ℝ)) (phi : ℝ) :
    AdmitsRoll phiBounds phi =
      (match phiBounds with
      | none => True
      | some (phiMin, phiMax) => phiMin ≤ phi ∧ phi ≤ phiMax) := rfl

@[simp, grind =]
theorem admitsRoll_none (phi : ℝ) : AdmitsRoll none phi ↔ True := Iff.rfl

@[simp, grind =]
theorem admitsRoll_some (phiMin phiMax phi : ℝ) :
    AdmitsRoll (some (phiMin, phiMax)) phi ↔ phiMin ≤ phi ∧ phi ≤ phiMax := Iff.rfl

/-- Consistency of a `PlanarBounds` box: every lower bound is at most the corresponding upper
bound (and `phiMin ≤ phiMax` when `phiBounds = some (phiMin, phiMax)`). -/
def IsConsistent (b : PlanarBounds) : Prop :=
  b.yMin ≤ b.yMax ∧ b.vyMin ≤ b.vyMax ∧ b.zMin ≤ b.zMax ∧ b.vzMin ≤ b.vzMax ∧
    (match b.phiBounds with
    | none => True
    | some (phiMin, phiMax) => phiMin ≤ phiMax) ∧
    b.fCollMin ≤ b.fCollMax ∧ b.omegaMin ≤ b.omegaMax

@[simp, grind =]
theorem isConsistent_iff (b : PlanarBounds) :
    b.IsConsistent ↔
      b.yMin ≤ b.yMax ∧ b.vyMin ≤ b.vyMax ∧ b.zMin ≤ b.zMax ∧ b.vzMin ≤ b.vzMax ∧
        (match b.phiBounds with
        | none => True
        | some (phiMin, phiMax) => phiMin ≤ phiMax) ∧
        b.fCollMin ≤ b.fCollMax ∧ b.omegaMin ≤ b.omegaMax :=
  Iff.rfl

/-- State admissibility predicate for a planar state `S = (Y, V_Y, Z, V_Z, φ)` against `b`. -/
def AdmitsState (b : PlanarBounds) (S : PlanarState) : Prop :=
  b.yMin ≤ S.posY ∧ S.posY ≤ b.yMax ∧
    b.vyMin ≤ S.velY ∧ S.velY ≤ b.vyMax ∧
    b.zMin ≤ S.posZ ∧ S.posZ ≤ b.zMax ∧
    b.vzMin ≤ S.velZ ∧ S.velZ ≤ b.vzMax ∧
    AdmitsRoll b.phiBounds S.roll

/-- Control admissibility predicate for a planar control `U = (f_coll, ω_x)` against `b`. -/
def AdmitsControl (b : PlanarBounds) (U : PlanarControl) : Prop :=
  b.fCollMin ≤ U.collectiveAccel ∧ U.collectiveAccel ≤ b.fCollMax ∧
    b.omegaMin ≤ U.rollRate ∧ U.rollRate ≤ b.omegaMax

@[simp, grind =]
theorem admitsState_iff (b : PlanarBounds) (S : PlanarState) :
    b.AdmitsState S ↔
      b.yMin ≤ S.posY ∧ S.posY ≤ b.yMax ∧
        b.vyMin ≤ S.velY ∧ S.velY ≤ b.vyMax ∧
        b.zMin ≤ S.posZ ∧ S.posZ ≤ b.zMax ∧
        b.vzMin ≤ S.velZ ∧ S.velZ ≤ b.vzMax ∧
        AdmitsRoll b.phiBounds S.roll :=
  Iff.rfl

@[simp, grind =]
theorem admitsControl_iff (b : PlanarBounds) (U : PlanarControl) :
    b.AdmitsControl U ↔
      b.fCollMin ≤ U.collectiveAccel ∧ U.collectiveAccel ≤ b.fCollMax ∧
        b.omegaMin ≤ U.rollRate ∧ U.rollRate ≤ b.omegaMax :=
  Iff.rfl

/-- Set of admissible planar states defined by `b`. -/
def admissibleStateSet (b : PlanarBounds) : Set PlanarState := {S | b.AdmitsState S}

theorem admissibleStateSet_def (b : PlanarBounds) :
    b.admissibleStateSet = {S | b.AdmitsState S} := rfl

@[simp, grind =]
theorem mem_admissibleStateSet_iff (b : PlanarBounds) (S : PlanarState) :
    S ∈ b.admissibleStateSet ↔ b.AdmitsState S :=
  Iff.rfl

/-- Set of admissible planar controls defined by `b`. -/
def admissibleControlSet (b : PlanarBounds) : Set PlanarControl := {U | b.AdmitsControl U}

theorem admissibleControlSet_def (b : PlanarBounds) :
    b.admissibleControlSet = {U | b.AdmitsControl U} := rfl

@[simp, grind =]
theorem mem_admissibleControlSet_iff (b : PlanarBounds) (U : PlanarControl) :
    U ∈ b.admissibleControlSet ↔ b.AdmitsControl U :=
  Iff.rfl

private lemma convex_interval_bounds {n : ℕ} (lo hi : Fin n → ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i, lo i ≤ x i ∧ x i ≤ hi i} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  have hlo1 : a * lo i ≤ a * x i := mul_le_mul_of_nonneg_left hxi.1 ha
  have hlo2 : b * lo i ≤ b * y i := mul_le_mul_of_nonneg_left hyi.1 hb
  have hhi1 : a * x i ≤ a * hi i := mul_le_mul_of_nonneg_left hxi.2 ha
  have hhi2 : b * y i ≤ b * hi i := mul_le_mul_of_nonneg_left hyi.2 hb
  have hloEq : a * lo i + b * lo i = lo i := by linear_combination lo i * hab
  have hhiEq : a * hi i + b * hi i = hi i := by linear_combination hi i * hab
  change lo i ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ hi i
  exact ⟨by linarith, by linarith⟩

/-- Convexity of the admissible planar state box `b.admissibleStateSet` (both for bounded and free
roll angle `φ`). -/
theorem convex_admissibleStateSet (b : PlanarBounds) : Convex ℝ b.admissibleStateSet := by
  cases hphi : b.phiBounds with
  | none =>
    have hproj : b.admissibleStateSet =
        {S : PlanarState |
          ∀ i : Fin 4,
            ![b.yMin, b.vyMin, b.zMin, b.vzMin] i ≤
                WithLp.toLp 2 (fun j : Fin 4 ↦ S j.castSucc) i ∧
              WithLp.toLp 2 (fun j : Fin 4 ↦ S j.castSucc) i ≤
                ![b.yMax, b.vyMax, b.zMax, b.vzMax] i} := by
      ext S
      rw [mem_admissibleStateSet_iff, admitsState_iff, hphi, admitsRoll_none, and_true,
        PlanarState.posY_def, PlanarState.velY_def, PlanarState.posZ_def, PlanarState.velZ_def]
      simp [Fin.forall_fin_succ, and_assoc]
    rw [hproj]
    have hlin : LinearMap.id (R := ℝ) (M := PlanarState) = LinearMap.id := rfl
    let L : PlanarState →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      { toFun := fun S ↦ WithLp.toLp 2 (fun j : Fin 4 ↦ S j.castSucc)
        map_add' := fun S T ↦ by ext i; rfl
        map_smul' := fun c S ↦ by ext i; rfl }
    exact (convex_interval_bounds ![b.yMin, b.vyMin, b.zMin, b.vzMin]
      ![b.yMax, b.vyMax, b.zMax, b.vzMax]).linear_preimage L
  | some p =>
    rcases p with ⟨phiMin, phiMax⟩
    have hset : b.admissibleStateSet =
        {S : PlanarState |
          ∀ i : Fin 5,
            ![b.yMin, b.vyMin, b.zMin, b.vzMin, phiMin] i ≤ S i ∧
            S i ≤ ![b.yMax, b.vyMax, b.zMax, b.vzMax, phiMax] i} := by
      ext S
      rw [mem_admissibleStateSet_iff, admitsState_iff, hphi, admitsRoll_some,
        PlanarState.posY_def, PlanarState.velY_def, PlanarState.posZ_def, PlanarState.velZ_def,
        PlanarState.roll_def]
      simp [Fin.forall_fin_succ, and_assoc]
    rw [hset]
    exact convex_interval_bounds _ _

/-- Convexity of the admissible planar control box `b.admissibleControlSet`. -/
theorem convex_admissibleControlSet (b : PlanarBounds) : Convex ℝ b.admissibleControlSet := by
  have hset : b.admissibleControlSet =
      {U : PlanarControl |
        ∀ i : Fin 2,
          ![b.fCollMin, b.omegaMin] i ≤ U i ∧ U i ≤ ![b.fCollMax, b.omegaMax] i} := by
    ext U
    rw [mem_admissibleControlSet_iff, admitsControl_iff, PlanarControl.collectiveAccel_def,
      PlanarControl.rollRate_def]
    simp [Fin.forall_fin_succ, and_assoc]
  rw [hset]
  exact convex_interval_bounds _ _

end PlanarBounds

/-- Baseline admissible state and control bounds for the 2D planar optimal descent problem:
`Y ∈ [-15, 15]`, `V_Y ∈ [-10, 10]`, `Z ∈ [-15, 15]`, `V_Z ∈ [-10, 10]`, `φ ∈ [-π/3, π/3]`,
`f_coll ∈ [-20, 20]`, and `ω_x ∈ [-1, 1]`. -/
def table1Bounds : PlanarBounds where
  yMin := -15
  yMax := 15
  vyMin := -10
  vyMax := 10
  zMin := -15
  zMax := 15
  vzMin := -10
  vzMax := 10
  phiBounds := some (-(Real.pi / 3), Real.pi / 3)
  fCollMin := -20
  fCollMax := 20
  omegaMin := -1
  omegaMax := 1

theorem table1Bounds_def :
    table1Bounds =
      { yMin := -15, yMax := 15
        vyMin := -10, vyMax := 10
        zMin := -15, zMax := 15
        vzMin := -10, vzMax := 10
        phiBounds := some (-(Real.pi / 3), Real.pi / 3)
        fCollMin := -20, fCollMax := 20
        omegaMin := -1, omegaMax := 1 } := rfl

/-- Narrow horizontal-corridor bounds `Y ∈ [-2, 2]` with `φ ∈ [-π/3, π/3]`. -/
def table2NarrowBounds : PlanarBounds :=
  { table1Bounds with yMin := -2, yMax := 2 }

theorem table2NarrowBounds_def :
    table2NarrowBounds = { table1Bounds with yMin := -2, yMax := 2 } := rfl

/-- Medium horizontal-corridor bounds `Y ∈ [-5, 5]` with `φ ∈ [-π/3, π/3]`. -/
def table2MediumBounds : PlanarBounds :=
  { table1Bounds with yMin := -5, yMax := 5 }

theorem table2MediumBounds_def :
    table2MediumBounds = { table1Bounds with yMin := -5, yMax := 5 } := rfl

/-- Wide horizontal-corridor bounds `Y ∈ [-10, 10]` with `φ ∈ [-π/3, π/3]`. -/
def table2WideBounds : PlanarBounds :=
  { table1Bounds with yMin := -10, yMax := 10 }

theorem table2WideBounds_def :
    table2WideBounds = { table1Bounds with yMin := -10, yMax := 10 } := rfl

/-- Flip-enabled planar bounds for fixed terminal horizontal position (`Y ∈ [-15, 15]`,
unrestricted `φ ∈ ℝ`). -/
def table2FlipFixedYBounds : PlanarBounds :=
  { table1Bounds with phiBounds := none }

theorem table2FlipFixedYBounds_def :
    table2FlipFixedYBounds = { table1Bounds with phiBounds := none } := rfl

/-- Flip-enabled planar bounds for free terminal horizontal position (`Y ∈ [-15, 15]`,
unrestricted `φ ∈ ℝ`). -/
def table2FlipFreeYBounds : PlanarBounds :=
  { table1Bounds with phiBounds := none }

theorem table2FlipFreeYBounds_def :
    table2FlipFreeYBounds = { table1Bounds with phiBounds := none } := rfl

/-- Consistency of `table1Bounds`. -/
theorem isConsistent_table1Bounds : table1Bounds.IsConsistent := by
  rw [PlanarBounds.isConsistent_iff, table1Bounds_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith [Real.pi_pos],
    by norm_num, by norm_num⟩

/-- Consistency of `table2NarrowBounds`. -/
theorem isConsistent_table2NarrowBounds : table2NarrowBounds.IsConsistent := by
  rw [PlanarBounds.isConsistent_iff, table2NarrowBounds_def, table1Bounds_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith [Real.pi_pos],
    by norm_num, by norm_num⟩

/-- Consistency of `table2MediumBounds`. -/
theorem isConsistent_table2MediumBounds : table2MediumBounds.IsConsistent := by
  rw [PlanarBounds.isConsistent_iff, table2MediumBounds_def, table1Bounds_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith [Real.pi_pos],
    by norm_num, by norm_num⟩

/-- Consistency of `table2WideBounds`. -/
theorem isConsistent_table2WideBounds : table2WideBounds.IsConsistent := by
  rw [PlanarBounds.isConsistent_iff, table2WideBounds_def, table1Bounds_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith [Real.pi_pos],
    by norm_num, by norm_num⟩

/-- Consistency of `table2FlipFixedYBounds`. -/
theorem isConsistent_table2FlipFixedYBounds : table2FlipFixedYBounds.IsConsistent := by
  rw [PlanarBounds.isConsistent_iff, table2FlipFixedYBounds_def, table1Bounds_def]
  norm_num

/-- Consistency of `table2FlipFreeYBounds`. -/
theorem isConsistent_table2FlipFreeYBounds : table2FlipFreeYBounds.IsConsistent := by
  rw [PlanarBounds.isConsistent_iff, table2FlipFreeYBounds_def, table1Bounds_def]
  norm_num

/-- Initial hover state `(0, 0, 0, 0, 0)` is admissible under `table1Bounds`. -/
theorem table1Bounds_admits_hover_init :
    table1Bounds.AdmitsState (mkPlanarState 0 0 0 0 0) := by
  simp only [PlanarBounds.admitsState_iff, PlanarBounds.admitsRoll_some, mkPlanarState_posY,
    mkPlanarState_velY, mkPlanarState_posZ, mkPlanarState_velZ, mkPlanarState_roll,
    table1Bounds_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Terminal 5 m descent hover state `(0, 0, 5, 0, 0)` is admissible under `table1Bounds`. -/
theorem table1Bounds_admits_hover_final :
    table1Bounds.AdmitsState (mkPlanarState 0 0 5 0 0) := by
  simp only [PlanarBounds.admitsState_iff, PlanarBounds.admitsRoll_some, mkPlanarState_posY,
    mkPlanarState_velY, mkPlanarState_posZ, mkPlanarState_velZ, mkPlanarState_roll,
    table1Bounds_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Hover trim control `(g, 0)` is admissible under `table1Bounds`. -/
theorem table1Bounds_admits_hover_control :
    table1Bounds.AdmitsControl (mkPlanarControl standardGravity 0) := by
  simp only [PlanarBounds.admitsControl_iff, mkPlanarControl_collectiveAccel,
    mkPlanarControl_rollRate, table1Bounds_def, standardGravity_def]
  norm_num

end

end Papers.arxiv_1909_09069

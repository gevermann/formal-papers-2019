module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amin Talaeizadeh, Duarte Antunes, Hossein Nejat Pishkenari, and Aria Alasty, "Optimal-time
Quadcopter Descent Trajectories Avoiding the Vortex Ring and Autorotation States", arXiv:1909.09069
(v1), https://arxiv.org/abs/1909.09069v1. Original paper copyright (c) 2019 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
models, definitions, theorems, and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Papers.arxiv_1909_09069.RigidBody3D
public import Papers.arxiv_1909_09069.VRSModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# 2D Planar Quadcopter Dynamics, Body-Frame VRS Safety, and Minimum-Time OCP

This module formalizes Section IV-B (`\label{sec:2Danal}`) of Talaeizadeh, Antunes, Nejat
Pishkenari, and Alasty, *Optimal-time Quadcopter Descent Trajectories Avoiding the Vortex Ring and
Autorotation States* (`arXiv:1909.09069v1`):

- 2D planar state-space dynamics `\label{eq:2DEoM2}` and `\label{2Deom}`, its control-affine
  decomposition, hover trim equilibrium, and exact agreement with the 3D Newton–Euler reduction
  along roll rotations `R_x(φ)`.
- Inertial-to-body planar velocity transformation `(R_x(φ))ᵀ` (`planarBodyVel`), Euclidean speed
  norm invariance, body-frame VRS safety `IsPlanarVRSSafe`, and formal verification of the
  frame-transpose discrepancy in the printed rotation matrix at lines 500–504.
- Exact analysis and counterexamples for the printed path constraint `C(V_Y, V_Z, φ)` in
  `\label{eq:constraintHamilton}` (line 516): proving `C(V_Y, V_Z, φ) = (v_z - v_H tan 20°) / cos φ`
  whenever `cos φ ≠ 0`, and showing it spuriously accepts pure vertical descent while rejecting
  safe climbs and right-oblique descents.
- Minimum-time running cost (`\label{eq:cost}`), Pontryagin Hamiltonian (`\label{eq:Hamilton}`)
  via `Dynamics.pontryaginHamiltonian`, exact partial derivatives via `HasDerivAt` (including the
  sign discrepancy in `λ̇_φ` at line 579), and admissible planar descent processes via
  `Dynamics.IsPiecewiseAdmissibleProcess`.

## Main declarations

* `Papers.arxiv_1909_09069.planarDynamics`, `Papers.arxiv_1909_09069.planarDriftMatrix`,
  `Papers.arxiv_1909_09069.planarControlMatrix`, `Papers.arxiv_1909_09069.planarGravityVec`,
  `Papers.arxiv_1909_09069.planarDynamics_eq_affine`,
  `Papers.arxiv_1909_09069.planarDynamics_vel_eq_inertialAccel_rollSO3`: planar 2D state-space
  dynamics and connection to the 3D rigid-body model.
* `Papers.arxiv_1909_09069.planarBodyVel`, `Papers.arxiv_1909_09069.paperLiteralPlanarBodyVel`,
  `IsPlanarVRSSafe`, `isPlanarVRSSafe_zero_roll_iff`,
  `Papers.arxiv_1909_09069.isPlanarVRSSafe_pi_roll_iff`: planar body velocity and VRS avoidance
  predicate.
* `Papers.arxiv_1909_09069.paperLiteralConstraintC`,
  `Papers.arxiv_1909_09069.paperLiteralConstraintC_eq_div_cos`,
  `Papers.arxiv_1909_09069.paperLiteralConstraintC_accepts_vertical_descent`,
  `Papers.arxiv_1909_09069.paperLiteralConstraintC_rejects_safe_vertical_climb`,
  `Papers.arxiv_1909_09069.paperLiteralConstraintC_rejects_right_oblique_descent`: literal
  constraint `C(V_Y, V_Z, φ)` and compiling counterexamples.
* `Papers.arxiv_1909_09069.planarRunningCost`, `Papers.arxiv_1909_09069.planarHamiltonian`,
  `Papers.arxiv_1909_09069.planarHamiltonian_eq_paper`,
  `Papers.arxiv_1909_09069.hasDerivAt_planarHamiltonian_roll`,
  `Papers.arxiv_1909_09069.paperLiteralCostatePhiDeriv`,
  `Papers.arxiv_1909_09069.costatePhiDeriv_discrepancy_example`: Pontryagin Hamiltonian, exact
  costate derivatives, and `λ̇_φ` sign discrepancy.
* `Papers.arxiv_1909_09069.IsFeasiblePlanarDescentProcess`,
  `Papers.arxiv_1909_09069.PlanarBounds.Subbox`, `Papers.arxiv_1909_09069.bolzaCost_minTime_eq_tf`,
  `Papers.arxiv_1909_09069.infPlanarDescentTime`: piecewise-`C¹` / admissible minimum-time descent
  processes and infimal descent time.

## Source correspondence

* Section IV-B (`\label{sec:2Danal}`), Eqs. `\label{eq:2DEoM2}`–`\label{2Deom}` (lines 406–482):
  `planarDynamics`, `planarDriftMatrix`, `planarControlMatrix`, `planarGravityVec`,
  `planarDynamics_eq_affine`, `planarDynamics_hover_trim`.
* Section IV-B, Eqs. `\label{eq:cost}`–`\label{eq:Hamilton}` and costate ODEs (lines 485–584):
  `planarBodyVel`, `paperLiteralPlanarBodyVel`, `IsPlanarVRSSafe`, `paperLiteralConstraintC`,
  `planarRunningCost`, `planarHamiltonian`, `hasDerivAt_planarHamiltonian_posY`,
  `hasDerivAt_planarHamiltonian_velY`, `hasDerivAt_planarHamiltonian_posZ`,
  `hasDerivAt_planarHamiltonian_velZ`, `hasDerivAt_planarHamiltonian_roll`,
  `paperLiteralCostatePhiDeriv`.
-/

@[expose] public section

namespace Papers.arxiv_1909_09069

open Matrix MeasureTheory Set

noncomputable section

/-! ### Planar 2D state-space dynamics and 3D reduction -/

/-- Planar 2D quadcopter state-space dynamics (`\label{eq:2DEoM2}`, `\label{2Deom}`):
`Ṡ = (V_Y, f_coll sin φ, V_Z, -f_coll cos φ + g, ω_x)`. -/
def planarDynamics (g : ℝ) (S : PlanarState) (U : PlanarControl) : PlanarState :=
  mkPlanarState S.velY (U.collectiveAccel * Real.sin S.roll) S.velZ
    (-U.collectiveAccel * Real.cos S.roll + g) U.rollRate

theorem planarDynamics_def (g : ℝ) (S : PlanarState) (U : PlanarControl) :
    planarDynamics g S U =
      mkPlanarState S.velY (U.collectiveAccel * Real.sin S.roll) S.velZ
        (-U.collectiveAccel * Real.cos S.roll + g) U.rollRate := rfl

@[simp, grind =]
theorem planarDynamics_posY (g : ℝ) (S : PlanarState) (U : PlanarControl) :
    (planarDynamics g S U).posY = S.velY := rfl

@[simp, grind =]
theorem planarDynamics_velY (g : ℝ) (S : PlanarState) (U : PlanarControl) :
    (planarDynamics g S U).velY = U.collectiveAccel * Real.sin S.roll := rfl

@[simp, grind =]
theorem planarDynamics_posZ (g : ℝ) (S : PlanarState) (U : PlanarControl) :
    (planarDynamics g S U).posZ = S.velZ := rfl

@[simp, grind =]
theorem planarDynamics_velZ (g : ℝ) (S : PlanarState) (U : PlanarControl) :
    (planarDynamics g S U).velZ = -U.collectiveAccel * Real.cos S.roll + g := rfl

@[simp, grind =]
theorem planarDynamics_roll (g : ℝ) (S : PlanarState) (U : PlanarControl) :
    (planarDynamics g S U).roll = U.rollRate := rfl

/-- Linear drift matrix `A` in Eq. `\label{2Deom}`. -/
def planarDriftMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0]]

theorem planarDriftMatrix_def :
    planarDriftMatrix =
      Matrix.of
        ![![0, 1, 0, 0, 0],
          ![0, 0, 0, 0, 0],
          ![0, 0, 0, 1, 0],
          ![0, 0, 0, 0, 0],
          ![0, 0, 0, 0, 0]] := rfl

/-- Control input matrix `B(φ)` in Eq. `\label{2Deom}`. -/
def planarControlMatrix (phi : ℝ) : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of
    ![![0, 0],
      ![Real.sin phi, 0],
      ![0, 0],
      ![-Real.cos phi, 0],
      ![0, 1]]

theorem planarControlMatrix_def (phi : ℝ) :
    planarControlMatrix phi =
      Matrix.of
        ![![0, 0],
          ![Real.sin phi, 0],
          ![0, 0],
          ![-Real.cos phi, 0],
          ![0, 1]] := rfl

/-- Constant gravity vector `[0, 0, 0, g, 0]ᵀ` in Eq. `\label{2Deom}`. -/
def planarGravityVec (g : ℝ) : PlanarState :=
  mkPlanarState 0 0 0 g 0

theorem planarGravityVec_def (g : ℝ) :
    planarGravityVec g = mkPlanarState 0 0 0 g 0 := rfl

/-- Exact agreement between `planarDynamics` and the affine matrix decomposition `A S + B(φ) U + G`
in Eq. `\label{2Deom}`. -/
theorem planarDynamics_eq_affine (g : ℝ) (S : PlanarState) (U : PlanarControl) :
    planarDynamics g S U =
      WithLp.toLp 2 (planarDriftMatrix *ᵥ S.ofLp + planarControlMatrix S.roll *ᵥ U.ofLp) +
        planarGravityVec g := by
  ext i
  fin_cases i <;>
    simp [planarDynamics_def, planarDriftMatrix_def, planarControlMatrix_def,
      planarGravityVec_def, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two,
      PlanarState.velY_def, PlanarState.velZ_def, PlanarState.roll_def,
      PlanarControl.collectiveAccel_def, PlanarControl.rollRate_def]
  · ring
  · ring

/-- Exact consistency of the 2D translational accelerations `(V̇_Y, V̇_Z)` with the 3D inertial
force balance `totalInertialForce` evaluated at `rollSO3 S.roll`. -/
theorem planarDynamics_vel_eq_inertialAccel_rollSO3 {p : QuadcopterParams} (hp : p.IsPhysical)
    (S : PlanarState) (U : PlanarControl) {T : QuadMotorThrusts}
    (hT : ∑ i : Fin 4, T i = p.mass * U.collectiveAccel) :
    mkVec3 0 (planarDynamics p.gravity S U).velY (planarDynamics p.gravity S U).velZ =
      (1 / p.mass) • totalInertialForce p (rollSO3 S.roll) T 0 := by
  rw [inertialAccel_rollSO3_eq_planar hp hT]
  rfl

/-- Hover trim equilibrium: at `(Y, 0, Z, 0, 0)` with control `(g, 0)`, `planarDynamics` vanishes
identically. -/
theorem planarDynamics_hover_trim (g y z : ℝ) :
    planarDynamics g (mkPlanarState y 0 z 0 0) (mkPlanarControl g 0) = 0 := by
  ext i
  fin_cases i <;> simp [planarDynamics_def]

/-! ### Body-frame planar velocity and VRS safety -/

/-- Inertial-to-body planar velocity transformation `(R_x(φ))ᵀ [V_Y, V_Z]ᵀ`:
`v_H = cos φ V_Y + sin φ V_Z`, `v_z = -sin φ V_Y + cos φ V_Z`. -/
def planarBodyVel (phi vY vZ : ℝ) : ℝ × ℝ :=
  (Real.cos phi * vY + Real.sin phi * vZ, -Real.sin phi * vY + Real.cos phi * vZ)

theorem planarBodyVel_def (phi vY vZ : ℝ) :
    planarBodyVel phi vY vZ =
      (Real.cos phi * vY + Real.sin phi * vZ, -Real.sin phi * vY + Real.cos phi * vZ) := rfl

/-- `planarBodyVel` matches the 3D transpose rotation
`(rollRotationMatrix φ)ᵀ *ᵥ [0, V_Y, V_Z]ᵀ`. -/
theorem planarBodyVel_eq_rollTranspose (phi vY vZ : ℝ) :
    mkVec3 0 (planarBodyVel phi vY vZ).1 (planarBodyVel phi vY vZ).2 =
      WithLp.toLp 2 ((rollRotationMatrix phi)ᵀ *ᵥ ![0, vY, vZ]) := by
  rw [rollRotationMatrix_transpose_mulVec_planar, planarBodyVel_def]
  rfl

/-- The inertial-to-body planar transformation preserves squared Euclidean speed. -/
theorem planarBodyVel_norm_sq (phi vY vZ : ℝ) :
    (planarBodyVel phi vY vZ).1 ^ 2 + (planarBodyVel phi vY vZ).2 ^ 2 = vY ^ 2 + vZ ^ 2 := by
  rw [planarBodyVel_def]
  have hsc : Real.sin phi ^ 2 + Real.cos phi ^ 2 = 1 := Real.sin_sq_add_cos_sq phi
  linear_combination (vY ^ 2 + vZ ^ 2) * hsc

/-- Literal rotation matrix printed at lines 500–504 (`R_b^I(φ)` instead of `R_I^b(φ)`). -/
def paperLiteralPlanarBodyVel (phi vY vZ : ℝ) : ℝ × ℝ :=
  (Real.cos phi * vY - Real.sin phi * vZ, Real.sin phi * vY + Real.cos phi * vZ)

theorem paperLiteralPlanarBodyVel_def (phi vY vZ : ℝ) :
    paperLiteralPlanarBodyVel phi vY vZ =
      (Real.cos phi * vY - Real.sin phi * vZ, Real.sin phi * vY + Real.cos phi * vZ) := rfl

/-- Witness showing `paperLiteralPlanarBodyVel` differs from `planarBodyVel` (`R_I^b`) during pure
vertical descent `(0, 1)` at roll angle `π / 6`. -/
theorem paperLiteralPlanarBodyVel_ne_planarBodyVel :
    paperLiteralPlanarBodyVel (Real.pi / 6) 0 1 ≠ planarBodyVel (Real.pi / 6) 0 1 := by
  intro heq
  have hfst := congrArg Prod.fst heq
  simp only [paperLiteralPlanarBodyVel_def, planarBodyVel_def, mul_zero, zero_sub, zero_add,
    mul_one, Real.sin_pi_div_six] at hfst
  norm_num at hfst

/-- Body-frame VRS safety predicate for a 2D planar state `S = (Y, V_Y, Z, V_Z, φ)`:
`v_z ≤ |v_H| tan 20°` where `(v_H, v_z) = planarBodyVel φ V_Y V_Z`. -/
def IsPlanarVRSSafe (S : PlanarState) : Prop :=
  IsBodyFrameVRSSafe (planarBodyVel S.roll S.velY S.velZ).1 (planarBodyVel S.roll S.velY S.velZ).2

theorem isPlanarVRSSafe_def (S : PlanarState) :
    IsPlanarVRSSafe S =
      IsBodyFrameVRSSafe (planarBodyVel S.roll S.velY S.velZ).1
        (planarBodyVel S.roll S.velY S.velZ).2 := rfl

@[simp, grind =]
theorem isPlanarVRSSafe_iff (S : PlanarState) :
    IsPlanarVRSSafe S ↔
      -Real.sin S.roll * S.velY + Real.cos S.roll * S.velZ ≤
        |Real.cos S.roll * S.velY + Real.sin S.roll * S.velZ| * vrsSlope := by
  rw [isPlanarVRSSafe_def, planarBodyVel_def, isBodyFrameVRSSafe_iff]

/-- At level roll (`φ = 0`), `IsPlanarVRSSafe` simplifies to `V_Z ≤ |V_Y| tan 20°`. -/
theorem isPlanarVRSSafe_zero_roll_iff (y vy z vz : ℝ) :
    IsPlanarVRSSafe (mkPlanarState y vy z vz 0) ↔ vz ≤ |vy| * vrsSlope := by
  simp [isPlanarVRSSafe_iff]

/-- At inverted roll (`φ = π`), `IsPlanarVRSSafe` simplifies to `-V_Z ≤ |V_Y| tan 20°`, which holds
for every downward velocity `0 ≤ V_Z`. -/
theorem isPlanarVRSSafe_pi_roll_iff (y vy z vz : ℝ) :
    IsPlanarVRSSafe (mkPlanarState y vy z vz Real.pi) ↔ -vz ≤ |vy| * vrsSlope := by
  simp [isPlanarVRSSafe_iff]

/-- At inverted attitude (`φ = π`), every downward descent velocity (`0 ≤ V_Z`) is VRS-safe. -/
theorem isPlanarVRSSafe_pi_roll_of_nonneg (y vy z : ℝ) {vz : ℝ} (hvz : 0 ≤ vz) :
    IsPlanarVRSSafe (mkPlanarState y vy z vz Real.pi) := by
  rw [isPlanarVRSSafe_pi_roll_iff]
  exact (neg_nonpos.mpr hvz).trans (mul_nonneg (abs_nonneg vy) vrsSlope_pos.le)

/-! ### Literal Eq. (17) constraint and counterexamples -/

/-- Literal path constraint function `C(V_Y, V_Z, φ) = V_Z (1 - B tan φ) - V_Y (B + tan φ)`
from Eq. `\label{eq:constraintHamilton}` (line 516). -/
def paperLiteralConstraintC (vY vZ phi : ℝ) : ℝ :=
  vZ * (1 - vrsSlope * Real.tan phi) - vY * (vrsSlope + Real.tan phi)

theorem paperLiteralConstraintC_def (vY vZ phi : ℝ) :
    paperLiteralConstraintC vY vZ phi =
      vZ * (1 - vrsSlope * Real.tan phi) - vY * (vrsSlope + Real.tan phi) := rfl

/-- Exact algebraic relation between `paperLiteralConstraintC` and the body-frame velocity pair
`planarBodyVel φ V_Y V_Z`: whenever `cos φ ≠ 0`, `C(V_Y, V_Z, φ) = (v_z - v_H B) / cos φ`. -/
theorem paperLiteralConstraintC_eq_div_cos (vY vZ phi : ℝ) (hcos : Real.cos phi ≠ 0) :
    paperLiteralConstraintC vY vZ phi =
      ((planarBodyVel phi vY vZ).2 - (planarBodyVel phi vY vZ).1 * vrsSlope) / Real.cos phi := by
  rw [paperLiteralConstraintC_def, planarBodyVel_def, Real.tan_eq_sin_div_cos]
  field_simp
  ring

/-- Counterexample 1: `C(0, 2, 0) = 2 ≥ 0` falsely accepts pure vertical descent at `2 m/s`, which
violates `IsPlanarVRSSafe`. -/
theorem paperLiteralConstraintC_accepts_vertical_descent :
    0 ≤ paperLiteralConstraintC 0 2 0 ∧ ¬ IsPlanarVRSSafe (mkPlanarState 0 0 0 2 0) := by
  refine ⟨?_, ?_⟩
  · simp [paperLiteralConstraintC_def]
  · rw [isPlanarVRSSafe_zero_roll_iff]
    norm_num

/-- Counterexample 2: `C(0, -1, 0) = -1 < 0` falsely rejects pure vertical climb at `1 m/s`, which
satisfies `IsPlanarVRSSafe`. -/
theorem paperLiteralConstraintC_rejects_safe_vertical_climb :
    paperLiteralConstraintC 0 (-1) 0 < 0 ∧ IsPlanarVRSSafe (mkPlanarState 0 0 0 (-1) 0) := by
  refine ⟨?_, ?_⟩
  · simp [paperLiteralConstraintC_def]
  · rw [isPlanarVRSSafe_zero_roll_iff]
    norm_num

/-- Counterexample 3: `C(10, 1, 0) = 1 - 10 tan 20° < 0` falsely rejects a safe right-oblique
descent `(V_Y, V_Z, φ) = (10, 1, 0)`. -/
theorem paperLiteralConstraintC_rejects_right_oblique_descent :
    paperLiteralConstraintC 10 1 0 < 0 ∧ IsPlanarVRSSafe (mkPlanarState 0 10 0 1 0) := by
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hvrs_gt : (0.3 : ℝ) < vrsSlope := by
    have hlt := Real.lt_tan vrsCriticalAngle_pos
      (by linarith [vrsCriticalAngle_lt_pi_div_four, Real.pi_pos])
    rw [← vrsSlope_def] at hlt
    have hlow : (0.3 : ℝ) < vrsCriticalAngle := by
      rw [vrsCriticalAngle_eq_pi_div_nine]
      linarith
    linarith
  refine ⟨?_, ?_⟩
  · simp only [paperLiteralConstraintC_def, Real.tan_zero]
    linarith
  · rw [isPlanarVRSSafe_zero_roll_iff]
    have habs : |(10 : ℝ)| = 10 := by norm_num
    rw [habs]
    linarith

/-! ### Minimum-time Pontryagin Hamiltonian and costate derivatives -/

/-- Minimum-time running Lagrangian `g(S, U) = 1` (`\label{eq:cost}`). -/
def planarRunningCost (_ : ℝ) (_ : PlanarState) (_ : PlanarControl) : ℝ := 1

theorem planarRunningCost_def (t : ℝ) (S : PlanarState) (U : PlanarControl) :
    planarRunningCost t S U = 1 := rfl

/-- Augmented Pontryagin Hamiltonian `\label{eq:Hamilton}` built from Layer 3
`Dynamics.pontryaginHamiltonian` plus the path multiplier term `λ_C C(V_Y, V_Z, φ)`. -/
def planarHamiltonian (g : ℝ) (S : PlanarState) (U : PlanarControl) (lam : PlanarState)
    (lamC : ℝ) : ℝ :=
  Dynamics.pontryaginHamiltonian (fun _ ↦ planarDynamics g) planarRunningCost 0 S lam U +
    lamC * paperLiteralConstraintC S.velY S.velZ S.roll

theorem planarHamiltonian_def (g : ℝ) (S : PlanarState) (U : PlanarControl) (lam : PlanarState)
    (lamC : ℝ) :
    planarHamiltonian g S U lam lamC =
      Dynamics.pontryaginHamiltonian (fun _ ↦ planarDynamics g) planarRunningCost 0 S lam U +
        lamC * paperLiteralConstraintC S.velY S.velZ S.roll := rfl

/-- Explicit coordinate expansion of `planarHamiltonian` matching Eq. `\label{eq:Hamilton}`. -/
theorem planarHamiltonian_eq_paper (g : ℝ) (S : PlanarState) (U : PlanarControl)
    (lam : PlanarState) (lamC : ℝ) :
    planarHamiltonian g S U lam lamC =
      1 + lam.posY * S.velY + lam.velY * (U.collectiveAccel * Real.sin S.roll) +
        lam.posZ * S.velZ + lam.velZ * (-U.collectiveAccel * Real.cos S.roll + g) +
        lam.roll * U.rollRate +
        lamC *
          (S.velZ * (1 - vrsSlope * Real.tan S.roll) - S.velY * (vrsSlope + Real.tan S.roll)) := by
  rw [planarHamiltonian_def, Dynamics.pontryaginHamiltonian_apply, planarRunningCost_def,
    PiLp.inner_apply, Fin.sum_univ_five]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, planarDynamics_def,
    mkPlanarState_apply_zero, mkPlanarState_apply_one, mkPlanarState_apply_two,
    mkPlanarState_apply_three, mkPlanarState_apply_four, paperLiteralConstraintC_def,
    PlanarState.posY_def, PlanarState.velY_def, PlanarState.posZ_def, PlanarState.velZ_def,
    PlanarState.roll_def]
  ring

/-- Partial derivative of `planarHamiltonian` with respect to `Y` vanishes identically (`λ̇_Y = 0`).
-/
theorem hasDerivAt_planarHamiltonian_posY (g y vy z vz phi : ℝ) (U : PlanarControl)
    (lam : PlanarState) (lamC : ℝ) :
    HasDerivAt (fun y' ↦ planarHamiltonian g (mkPlanarState y' vy z vz phi) U lam lamC) 0 y := by
  have hconst : (fun y' ↦ planarHamiltonian g (mkPlanarState y' vy z vz phi) U lam lamC) =
      fun _ ↦ planarHamiltonian g (mkPlanarState y vy z vz phi) U lam lamC := by
    ext y'
    simp [planarHamiltonian_eq_paper]
  rw [hconst]
  exact hasDerivAt_const y _

/-- Partial derivative of `planarHamiltonian` with respect to `V_Y`, giving
`-∂H/∂V_Y = -λ_Y + λ_C (B + tan φ)`. -/
theorem hasDerivAt_planarHamiltonian_velY (g y vy z vz phi : ℝ) (U : PlanarControl)
    (lam : PlanarState) (lamC : ℝ) :
    HasDerivAt (fun vy' ↦ planarHamiltonian g (mkPlanarState y vy' z vz phi) U lam lamC)
      (lam.posY - lamC * (vrsSlope + Real.tan phi)) vy := by
  let cSlope := lam.posY - lamC * (vrsSlope + Real.tan phi)
  let cRest :=
    1 + lam.velY * (U.collectiveAccel * Real.sin phi) + lam.posZ * vz +
      lam.velZ * (-U.collectiveAccel * Real.cos phi + g) + lam.roll * U.rollRate +
      lamC * (vz * (1 - vrsSlope * Real.tan phi))
  have hlin :
      (fun vy' ↦ planarHamiltonian g (mkPlanarState y vy' z vz phi) U lam lamC) =
        fun vy' ↦ cSlope * vy' + cRest := by
    ext vy'
    rw [planarHamiltonian_eq_paper]
    simp only [mkPlanarState_velY, mkPlanarState_velZ, mkPlanarState_roll, cSlope, cRest]
    ring
  rw [hlin]
  have hd := ((hasDerivAt_id vy).const_mul cSlope).fun_add (hasDerivAt_const vy cRest)
  simpa only [id_eq, mul_one, add_zero] using hd

/-- Partial derivative of `planarHamiltonian` with respect to `Z` vanishes identically (`λ̇_Z = 0`).
-/
theorem hasDerivAt_planarHamiltonian_posZ (g y vy z vz phi : ℝ) (U : PlanarControl)
    (lam : PlanarState) (lamC : ℝ) :
    HasDerivAt (fun z' ↦ planarHamiltonian g (mkPlanarState y vy z' vz phi) U lam lamC) 0 z := by
  have hconst : (fun z' ↦ planarHamiltonian g (mkPlanarState y vy z' vz phi) U lam lamC) =
      fun _ ↦ planarHamiltonian g (mkPlanarState y vy z vz phi) U lam lamC := by
    ext z'
    simp [planarHamiltonian_eq_paper]
  rw [hconst]
  exact hasDerivAt_const z _

/-- Partial derivative of `planarHamiltonian` with respect to `V_Z`, giving
`-∂H/∂V_Z = -λ_Z - λ_C (1 - B tan φ)`. -/
theorem hasDerivAt_planarHamiltonian_velZ (g y vy z vz phi : ℝ) (U : PlanarControl)
    (lam : PlanarState) (lamC : ℝ) :
    HasDerivAt (fun vz' ↦ planarHamiltonian g (mkPlanarState y vy z vz' phi) U lam lamC)
      (lam.posZ + lamC * (1 - vrsSlope * Real.tan phi)) vz := by
  let cSlope := lam.posZ + lamC * (1 - vrsSlope * Real.tan phi)
  let cRest :=
    1 + lam.posY * vy + lam.velY * (U.collectiveAccel * Real.sin phi) +
      lam.velZ * (-U.collectiveAccel * Real.cos phi + g) + lam.roll * U.rollRate -
      lamC * (vy * (vrsSlope + Real.tan phi))
  have hlin :
      (fun vz' ↦ planarHamiltonian g (mkPlanarState y vy z vz' phi) U lam lamC) =
        fun vz' ↦ cSlope * vz' + cRest := by
    ext vz'
    rw [planarHamiltonian_eq_paper]
    simp only [mkPlanarState_velY, mkPlanarState_velZ, mkPlanarState_roll, cSlope, cRest]
    ring
  rw [hlin]
  have hd := ((hasDerivAt_id vz).const_mul cSlope).fun_add (hasDerivAt_const vz cRest)
  simpa only [id_eq, mul_one, add_zero] using hd

/-- Exact partial derivative `∂H/∂φ` of `planarHamiltonian` when `cos φ ≠ 0`:
`∂H/∂φ = f_coll (λ_{V_Y} cos φ + λ_{V_Z} sin φ) - λ_C / cos² φ * (V_Z B + V_Y)`. -/
theorem hasDerivAt_planarHamiltonian_roll (g y vy z vz phi : ℝ) (U : PlanarControl)
    (lam : PlanarState) (lamC : ℝ) (hcos : Real.cos phi ≠ 0) :
    HasDerivAt (fun phi' ↦ planarHamiltonian g (mkPlanarState y vy z vz phi') U lam lamC)
      (U.collectiveAccel * (lam.velY * Real.cos phi + lam.velZ * Real.sin phi) -
        lamC / Real.cos phi ^ 2 * (vz * vrsSlope + vy)) phi := by
  have hfn :
      (fun phi' ↦ planarHamiltonian g (mkPlanarState y vy z vz phi') U lam lamC) =
        fun phi' ↦
          (1 + lam.posY * vy + lam.posZ * vz + lam.velZ * g + lam.roll * U.rollRate +
            lamC * (vz - vy * vrsSlope)) +
            (lam.velY * U.collectiveAccel) * Real.sin phi' +
            (-(lam.velZ * U.collectiveAccel)) * Real.cos phi' +
            (-(lamC * (vz * vrsSlope + vy))) * Real.tan phi' := by
    ext phi'
    rw [planarHamiltonian_eq_paper]
    simp only [mkPlanarState_velY, mkPlanarState_velZ, mkPlanarState_roll]
    ring
  rw [hfn]
  have h1 := (hasDerivAt_const phi
    (1 + lam.posY * vy + lam.posZ * vz + lam.velZ * g + lam.roll * U.rollRate +
      lamC * (vz - vy * vrsSlope))).fun_add
    ((Real.hasDerivAt_sin phi).const_mul (lam.velY * U.collectiveAccel))
  have h2 := h1.fun_add ((Real.hasDerivAt_cos phi).const_mul (-(lam.velZ * U.collectiveAccel)))
  have h3 := h2.fun_add ((Real.hasDerivAt_tan hcos).const_mul (-(lamC * (vz * vrsSlope + vy))))
  have hder :
      0 + lam.velY * U.collectiveAccel * Real.cos phi +
          -(lam.velZ * U.collectiveAccel) * -Real.sin phi +
          -(lamC * (vz * vrsSlope + vy)) * (1 / Real.cos phi ^ 2) =
        U.collectiveAccel * (lam.velY * Real.cos phi + lam.velZ * Real.sin phi) -
          lamC / Real.cos phi ^ 2 * (vz * vrsSlope + vy) := by
    ring
  rwa [hder] at h3

/-- Literal costate formula for `λ̇_φ` printed at lines 578–579:
`f_coll (-λ_{V_Y} cos φ - λ_{V_Z} sin φ) - λ_C / cos² φ * (V_Z B - V_Y)`. -/
def paperLiteralCostatePhiDeriv (fColl phi lamVY lamVZ lamC vY vZ : ℝ) : ℝ :=
  fColl * (-lamVY * Real.cos phi - lamVZ * Real.sin phi) -
    lamC / Real.cos phi ^ 2 * (vZ * vrsSlope - vY)

theorem paperLiteralCostatePhiDeriv_def (fColl phi lamVY lamVZ lamC vY vZ : ℝ) :
    paperLiteralCostatePhiDeriv fColl phi lamVY lamVZ lamC vY vZ =
      fColl * (-lamVY * Real.cos phi - lamVZ * Real.sin phi) -
        lamC / Real.cos phi ^ 2 * (vZ * vrsSlope - vY) := rfl

/-- Discrepancy witness for `λ̇_φ` (lines 578–579): at `f_coll = 0, φ = 0, V_Y = 0, V_Z = 1`,
`λ_C = 1`, the true `-∂H/∂φ` is `+tan 20° > 0` whereas the printed formula gives `-tan 20° < 0`. -/
theorem costatePhiDeriv_discrepancy_example :
    let exactPhiDeriv :=
      -(0 * (0 * Real.cos 0 + 0 * Real.sin 0) - 1 / Real.cos 0 ^ 2 * (1 * vrsSlope + 0))
    let printedPhiDeriv := paperLiteralCostatePhiDeriv 0 0 0 0 1 0 1
    exactPhiDeriv = vrsSlope ∧ printedPhiDeriv = -vrsSlope ∧ printedPhiDeriv < exactPhiDeriv := by
  dsimp [paperLiteralCostatePhiDeriv]
  simp only [Real.cos_zero, Real.sin_zero, zero_mul, add_zero, neg_zero, sub_zero, one_pow,
    div_one, one_mul]
  refine ⟨by ring, zero_sub vrsSlope, by linarith [vrsSlope_pos]⟩

/-! ### Feasible planar minimum-time descent processes -/

/-- A piecewise admissible planar descent process on `[0, tf]` starting at `S₀` under box bounds
`b` and body-frame VRS safety `IsPlanarVRSSafe`. -/
def IsFeasiblePlanarDescentProcess (g : ℝ) (b : PlanarBounds) (S₀ : PlanarState) (tf : ℝ)
    (S : ℝ → PlanarState) (U : ℝ → PlanarControl) : Prop :=
  0 ≤ tf ∧
    Dynamics.IsPiecewiseAdmissibleProcess (fun _ ↦ planarDynamics g) planarRunningCost
      b.admissibleControlSet 0 tf S₀ S U ∧
    ∀ t ∈ Set.Icc 0 tf, b.AdmitsState (S t) ∧ IsPlanarVRSSafe (S t)

theorem isFeasiblePlanarDescentProcess_def (g : ℝ) (b : PlanarBounds) (S₀ : PlanarState)
    (tf : ℝ) (S : ℝ → PlanarState) (U : ℝ → PlanarControl) :
    IsFeasiblePlanarDescentProcess g b S₀ tf S U =
      (0 ≤ tf ∧
        Dynamics.IsPiecewiseAdmissibleProcess (fun _ ↦ planarDynamics g) planarRunningCost
          b.admissibleControlSet 0 tf S₀ S U ∧
        ∀ t ∈ Set.Icc 0 tf, b.AdmitsState (S t) ∧ IsPlanarVRSSafe (S t)) := rfl

@[simp, grind =]
theorem isFeasiblePlanarDescentProcess_iff (g : ℝ) (b : PlanarBounds) (S₀ : PlanarState)
    (tf : ℝ) (S : ℝ → PlanarState) (U : ℝ → PlanarControl) :
    IsFeasiblePlanarDescentProcess g b S₀ tf S U ↔
      0 ≤ tf ∧
        Dynamics.IsPiecewiseAdmissibleProcess (fun _ ↦ planarDynamics g) planarRunningCost
          b.admissibleControlSet 0 tf S₀ S U ∧
        ∀ t ∈ Set.Icc 0 tf, b.AdmitsState (S t) ∧ IsPlanarVRSSafe (S t) := Iff.rfl

/-- For the minimum-time running cost `planarRunningCost = 1` and zero terminal cost,
`Dynamics.bolzaCost` on `[0, tf]` equals `tf`. -/
theorem bolzaCost_minTime_eq_tf (tf : ℝ) (S : ℝ → PlanarState) (U : ℝ → PlanarControl) :
    Dynamics.bolzaCost planarRunningCost (fun _ ↦ 0) 0 tf S U = tf := by
  rw [Dynamics.bolzaCost_apply]
  have hfn : (fun t ↦ planarRunningCost t (S t) (U t)) = fun _ ↦ (1 : ℝ) := rfl
  rw [hfn, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, add_zero]

/-- Inclusion `p₁ ⊆ p₂` of optional roll intervals (`none` represents all of `ℝ`). -/
def PlanarBounds.SubRollBounds (p₁ p₂ : Option (ℝ × ℝ)) : Prop :=
  match p₁, p₂ with
  | _, none => True
  | none, some _ => False
  | some (lo₁, hi₁), some (lo₂, hi₂) => lo₂ ≤ lo₁ ∧ hi₁ ≤ hi₂

theorem PlanarBounds.subRollBounds_def (p₁ p₂ : Option (ℝ × ℝ)) :
    PlanarBounds.SubRollBounds p₁ p₂ =
      (match p₁, p₂ with
      | _, none => True
      | none, some _ => False
      | some (lo₁, hi₁), some (lo₂, hi₂) => lo₂ ≤ lo₁ ∧ hi₁ ≤ hi₂) := rfl

@[simp, grind =]
theorem PlanarBounds.subRollBounds_none (p₁ : Option (ℝ × ℝ)) :
    PlanarBounds.SubRollBounds p₁ none ↔ True := by
  cases p₁ <;> rfl

@[simp, grind =]
theorem PlanarBounds.subRollBounds_some (lo₁ hi₁ lo₂ hi₂ : ℝ) :
    PlanarBounds.SubRollBounds (some (lo₁, hi₁)) (some (lo₂, hi₂)) ↔ lo₂ ≤ lo₁ ∧ hi₁ ≤ hi₂ :=
  Iff.rfl

/-- Inclusion of optional roll intervals implies roll admissibility preservation. -/
theorem PlanarBounds.SubRollBounds.admitsRoll {p₁ p₂ : Option (ℝ × ℝ)}
    (hsub : PlanarBounds.SubRollBounds p₁ p₂) {phi : ℝ} (hphi : PlanarBounds.AdmitsRoll p₁ phi) :
    PlanarBounds.AdmitsRoll p₂ phi := by
  cases p₁ with
  | none =>
    cases p₂ with
    | none => trivial
    | some _ => exact False.elim hsub
  | some r₁ =>
    rcases r₁ with ⟨lo₁, hi₁⟩
    cases p₂ with
    | none => trivial
    | some r₂ =>
      rcases r₂ with ⟨lo₂, hi₂⟩
      rw [PlanarBounds.subRollBounds_some] at hsub
      rw [PlanarBounds.admitsRoll_some] at hphi ⊢
      exact ⟨hsub.1.trans hphi.1, hphi.2.trans hsub.2⟩

/-- Reflexivity of `PlanarBounds.SubRollBounds`. -/
theorem PlanarBounds.subRollBounds_refl (p : Option (ℝ × ℝ)) :
    PlanarBounds.SubRollBounds p p := by
  cases p with
  | none => trivial
  | some r => exact ⟨le_rfl, le_rfl⟩

/-- Componentwise inclusion `b₁ ⊆ b₂` of planar state and control box bounds. -/
def PlanarBounds.Subbox (b₁ b₂ : PlanarBounds) : Prop :=
  b₂.yMin ≤ b₁.yMin ∧ b₁.yMax ≤ b₂.yMax ∧
    b₂.vyMin ≤ b₁.vyMin ∧ b₁.vyMax ≤ b₂.vyMax ∧
    b₂.zMin ≤ b₁.zMin ∧ b₁.zMax ≤ b₂.zMax ∧
    b₂.vzMin ≤ b₁.vzMin ∧ b₁.vzMax ≤ b₂.vzMax ∧
    PlanarBounds.SubRollBounds b₁.phiBounds b₂.phiBounds ∧
    b₂.fCollMin ≤ b₁.fCollMin ∧ b₁.fCollMax ≤ b₂.fCollMax ∧
    b₂.omegaMin ≤ b₁.omegaMin ∧ b₁.omegaMax ≤ b₂.omegaMax

theorem PlanarBounds.subbox_def (b₁ b₂ : PlanarBounds) :
    b₁.Subbox b₂ =
      (b₂.yMin ≤ b₁.yMin ∧ b₁.yMax ≤ b₂.yMax ∧
        b₂.vyMin ≤ b₁.vyMin ∧ b₁.vyMax ≤ b₂.vyMax ∧
        b₂.zMin ≤ b₁.zMin ∧ b₁.zMax ≤ b₂.zMax ∧
        b₂.vzMin ≤ b₁.vzMin ∧ b₁.vzMax ≤ b₂.vzMax ∧
        PlanarBounds.SubRollBounds b₁.phiBounds b₂.phiBounds ∧
        b₂.fCollMin ≤ b₁.fCollMin ∧ b₁.fCollMax ≤ b₂.fCollMax ∧
        b₂.omegaMin ≤ b₁.omegaMin ∧ b₁.omegaMax ≤ b₂.omegaMax) := rfl

@[simp, grind =]
theorem PlanarBounds.subbox_iff (b₁ b₂ : PlanarBounds) :
    b₁.Subbox b₂ ↔
      b₂.yMin ≤ b₁.yMin ∧ b₁.yMax ≤ b₂.yMax ∧
        b₂.vyMin ≤ b₁.vyMin ∧ b₁.vyMax ≤ b₂.vyMax ∧
        b₂.zMin ≤ b₁.zMin ∧ b₁.zMax ≤ b₂.zMax ∧
        b₂.vzMin ≤ b₁.vzMin ∧ b₁.vzMax ≤ b₂.vzMax ∧
        PlanarBounds.SubRollBounds b₁.phiBounds b₂.phiBounds ∧
        b₂.fCollMin ≤ b₁.fCollMin ∧ b₁.fCollMax ≤ b₂.fCollMax ∧
        b₂.omegaMin ≤ b₁.omegaMin ∧ b₁.omegaMax ≤ b₂.omegaMax := Iff.rfl

/-- Subbox inclusion `b₁ ⊆ b₂` preserves state admissibility. -/
theorem PlanarBounds.Subbox.admitsState {b₁ b₂ : PlanarBounds} (hsub : b₁.Subbox b₂)
    {S : PlanarState} (hS : b₁.AdmitsState S) : b₂.AdmitsState S := by
  rcases hsub with ⟨hy1, hy2, hvy1, hvy2, hz1, hz2, hvz1, hvz2, hphi, -⟩
  rcases hS with ⟨sy1, sy2, svy1, svy2, sz1, sz2, svz1, svz2, sp⟩
  exact ⟨hy1.trans sy1, sy2.trans hy2, hvy1.trans svy1, svy2.trans hvy2,
    hz1.trans sz1, sz2.trans hz2, hvz1.trans svz1, svz2.trans hvz2, hphi.admitsRoll sp⟩

/-- Subbox inclusion `b₁ ⊆ b₂` preserves control admissibility. -/
theorem PlanarBounds.Subbox.admitsControl {b₁ b₂ : PlanarBounds} (hsub : b₁.Subbox b₂)
    {U : PlanarControl} (hU : b₁.AdmitsControl U) : b₂.AdmitsControl U := by
  rcases hsub with ⟨-, -, -, -, -, -, -, -, -, hf1, hf2, ho1, ho2⟩
  rcases hU with ⟨uf1, uf2, uo1, uo2⟩
  exact ⟨hf1.trans uf1, uf2.trans hf2, ho1.trans uo1, uo2.trans ho2⟩

/-- Widening the state and control bounds preserves `IsFeasiblePlanarDescentProcess`. -/
theorem IsFeasiblePlanarDescentProcess.mono_bounds {g : ℝ} {b₁ b₂ : PlanarBounds}
    (hsub : b₁.Subbox b₂) {S₀ : PlanarState} {tf : ℝ}
    {S : ℝ → PlanarState} {U : ℝ → PlanarControl}
    (h : IsFeasiblePlanarDescentProcess g b₁ S₀ tf S U) :
    IsFeasiblePlanarDescentProcess g b₂ S₀ tf S U := by
  rcases h with ⟨htf, ⟨hinit, hcont, hu, hfint, hLint, F, hderiv⟩, hstate⟩
  refine ⟨htf, ⟨hinit, hcont, fun t ht ↦ hsub.admitsControl (hu t ht), hfint, hLint, F, hderiv⟩,
    fun t ht ↦ ⟨hsub.admitsState (hstate t ht).1, (hstate t ht).2⟩⟩

/-- Infimal feasible descent time for trajectories starting at `S₀` and reaching a terminal
state predicate `Term` within box bounds `b` while avoiding VRS. -/
def infPlanarDescentTime (g : ℝ) (b : PlanarBounds) (S₀ : PlanarState)
    (Term : PlanarState → Prop) : ℝ :=
  sInf {tf : ℝ | ∃ S U, IsFeasiblePlanarDescentProcess g b S₀ tf S U ∧ Term (S tf)}

theorem infPlanarDescentTime_def (g : ℝ) (b : PlanarBounds) (S₀ : PlanarState)
    (Term : PlanarState → Prop) :
    infPlanarDescentTime g b S₀ Term =
      sInf {tf : ℝ | ∃ S U, IsFeasiblePlanarDescentProcess g b S₀ tf S U ∧ Term (S tf)} := rfl

/-- Monotonicity of `infPlanarDescentTime`: widening box bounds `b₁ ⊆ b₂` and weakening the
terminal condition `Term₁ → Term₂` can only decrease the infimal descent time (when the smaller
problem is nonempty). -/
theorem infPlanarDescentTime_anti {g : ℝ} {b₁ b₂ : PlanarBounds} (hsub : b₁.Subbox b₂)
    {S₀ : PlanarState} {Term₁ Term₂ : PlanarState → Prop}
    (hTerm : ∀ S, Term₁ S → Term₂ S)
    (hne : ∃ tf S U, IsFeasiblePlanarDescentProcess g b₁ S₀ tf S U ∧ Term₁ (S tf)) :
    infPlanarDescentTime g b₂ S₀ Term₂ ≤ infPlanarDescentTime g b₁ S₀ Term₁ := by
  rw [infPlanarDescentTime_def, infPlanarDescentTime_def]
  refine csInf_le_csInf ?_ hne ?_
  · refine ⟨0, fun tf htf ↦ ?_⟩
    rcases htf with ⟨S, U, hfeas, -⟩
    exact hfeas.1
  · intro tf htf
    rcases htf with ⟨S, U, hfeas, hterm⟩
    exact ⟨S, U, hfeas.mono_bounds hsub, hTerm (S tf) hterm⟩

end

end Papers.arxiv_1909_09069

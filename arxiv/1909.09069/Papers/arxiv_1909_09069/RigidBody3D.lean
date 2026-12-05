module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amin Talaeizadeh, Duarte Antunes, Hossein Nejat Pishkenari, and Aria Alasty, "Optimal-time
Quadcopter Descent Trajectories Avoiding the Vortex Ring and Autorotation States", arXiv:1909.09069
(v1), https://arxiv.org/abs/1909.09069v1. Original paper copyright (c) 2019 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
models, definitions, theorems, and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_1909_09069.Defs
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# 3D Rigid-Body Quadcopter Equations of Motion, Quaternions, and 2D Reduction

This module formalizes Section IV-A (`\label{subsec:QuadEoM}`) and the 3D-to-2D reduction in
Section IV-B (`\label{sec:2Danal}`) of Talaeizadeh, Antunes, Nejat Pishkenari, and Alasty,
*Optimal-time Quadcopter Descent Trajectories Avoiding the Vortex Ring and Autorotation States*
(`arXiv:1909.09069v1`):

- Inertial force balance (`\label{eq:DOA}`) on `Matrix.specialOrthogonalGroup (Fin 3) ℝ` and hover
  trim equilibrium.
- X-shaped quadcopter motor torque allocation (`\label{eq:XshapeTorques}`), angular momentum
  `H = I ω` (`\label{eq:AngularMomentum}`), skew-symmetric cross-product matrix `S(ω)`
  (`\label{eq:scewsym}` via `TauCeti.crossProductMatrix ℝ`), and Euler rotational dynamics
  (`\label{eq:Newton2}`, `\label{eq:Newton3}`, `\label{eq:eom}`), including rotational kinetic
  energy conservation under torque-free motion and `SO(3)` preservation along `Ṙ = R S(ω)`.
- Unit-quaternion attitude kinematics `q̇ = G(q) ω` on Mathlib's `Quaternion ℝ`, unit-norm
  preservation (`HasDerivAt (normSq ∘ q) 0`), the unit-quaternion homomorphism into `SO(3)`, and
  roll quaternion correspondence.
- Exact reduction of the 3D Newton–Euler equations under roll rotation `R_x(φ) ∈ SO(3)` to the
  planar 2D equations of motion (`\label{eq:2DEoM2}`, `\label{2Deom}`).

## Main declarations

* `Papers.arxiv_1909_09069.rotMulVec`, `Papers.arxiv_1909_09069.bodyThrustVec`,
  `Papers.arxiv_1909_09069.gravityForceVec`, `Papers.arxiv_1909_09069.totalInertialForce`,
  `Papers.arxiv_1909_09069.totalInertialForce_hover_eq_zero`: 3D rotational action on `Vec3` and
  inertial force balance.
* `Papers.arxiv_1909_09069.xShapeMotorTorques`, `Papers.arxiv_1909_09069.skewSymMatrix`,
  `Papers.arxiv_1909_09069.angularMomentum`, `Papers.arxiv_1909_09069.eulerTorqueRHS`,
  `Papers.arxiv_1909_09069.rotationalKineticEnergy`,
  `Papers.arxiv_1909_09069.hasDerivAt_rotationalKineticEnergy_zero_of_euler`,
  `Papers.arxiv_1909_09069.so3_preserved_along_skew_ode`: X-configuration torques, Newton–Euler
  rotational dynamics, kinetic energy conservation, and `SO(3)` invariance.
* `Papers.arxiv_1909_09069.pureQuat`, `Papers.arxiv_1909_09069.quatKinematicsG`,
  `Papers.arxiv_1909_09069.hasDerivAt_normSq_of_quatKinematics`,
  `Papers.arxiv_1909_09069.quatToRotationMatrix`,
  `Papers.arxiv_1909_09069.quatToRotationMatrix_mem_SO3`: quaternion kinematics and `SO(3)`
  representation.
* `Papers.arxiv_1909_09069.rollRotationMatrix`, `Papers.arxiv_1909_09069.rollSO3`,
  `Papers.arxiv_1909_09069.rollQuat`, `Papers.arxiv_1909_09069.inertialAccel_rollSO3_eq_planar`,
  `Papers.arxiv_1909_09069.rollRotationMatrix_transpose_mulVec_planar`: roll rotation `R_x(φ)` and
  exact reduction from 3D to 2D planar dynamics.

## Source correspondence

* Section IV-A (`\label{subsec:QuadEoM}`), Eqs. `\label{eq:DOA}`, `\label{eq:Newton2}`,
  `\label{eq:XshapeTorques}`, `\label{eq:AngularMomentum}`, `\label{eq:omega}`,
  `\label{eq:Newton3}`, `\label{eq:scewsym}`, `\label{eq:eom}`, and quaternion kinematics
  `q̇ = G(q) ω` (lines 281–393): `totalInertialForce`, `xShapeMotorTorques`, `angularMomentum`,
  `skewSymMatrix`, `eulerTorqueRHS`, `so3_preserved_along_skew_ode`, `quatKinematicsG`,
  `hasDerivAt_normSq_of_quatKinematics`.
* Section IV-B (`\label{sec:2Danal}`), Eq. `\label{eq:2DEoM2}` (lines 395–420):
  `rollSO3`, `xShapeMotorTorques_planarRoll_eq`, `inertialAccel_rollSO3_eq_planar`.
-/

@[expose] public section

namespace Papers.arxiv_1909_09069

open Matrix

noncomputable section

/-! ### 3D rotational action, forces, and X-shape motor torques -/

/-- Applies a `3 × 3` matrix `R` to a `Vec3` vector. -/
def rotMulVec (R : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) : Vec3 :=
  WithLp.toLp 2 (R *ᵥ v.ofLp)

theorem rotMulVec_def (R : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) :
    rotMulVec R v = WithLp.toLp 2 (R *ᵥ v.ofLp) := rfl

@[simp, grind =]
theorem rotMulVec_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) (i : Fin 3) :
    rotMulVec R v i = (R *ᵥ v.ofLp) i := rfl

@[simp]
theorem rotMulVec_one (v : Vec3) : rotMulVec (1 : Matrix (Fin 3) (Fin 3) ℝ) v = v := by
  ext i
  simp [rotMulVec_apply]

/-- Multiplicative compatibility of `rotMulVec` with `3 × 3` matrix multiplication. -/
theorem rotMulVec_mul (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) :
    rotMulVec (R₁ * R₂) v = rotMulVec R₁ (rotMulVec R₂ v) := by
  ext i
  rw [rotMulVec_apply, rotMulVec_apply, ← Matrix.mulVec_mulVec]
  rfl

/-- Orthogonal matrices preserve the Euclidean norm on `Vec3` under `rotMulVec`. -/
theorem norm_rotMulVec_of_mem_orthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : Vec3) :
    ‖rotMulVec R v‖ = ‖v‖ := by
  have hsq : ‖rotMulVec R v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hdot : (R *ᵥ v.ofLp) ⬝ᵥ (R *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp := by
      rw [Matrix.mem_orthogonalGroup_iff'] at hR
      calc
        (R *ᵥ v.ofLp) ⬝ᵥ (R *ᵥ v.ofLp) = v.ofLp ⬝ᵥ ((R *ᵥ v.ofLp) ᵥ* R) := by
          rw [Matrix.dotProduct_mulVec, dotProduct_comm]
        _ = v.ofLp ⬝ᵥ (Rᵀ *ᵥ (R *ᵥ v.ofLp)) := by rw [← Matrix.mulVec_transpose]
        _ = v.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ v.ofLp) := by rw [Matrix.mulVec_mulVec]
        _ = v.ofLp ⬝ᵥ v.ofLp := by rw [hR, Matrix.one_mulVec]
    simpa [dotProduct, rotMulVec_apply, sq] using hdot
  nlinarith [norm_nonneg (rotMulVec R v), norm_nonneg v]

/-- Body-frame net thrust vector `[0, 0, -∑ T_i]ᵀ` in the NED body frame (`\label{eq:DOA}`). -/
def bodyThrustVec (T : QuadMotorThrusts) : Vec3 :=
  mkVec3 0 0 (-(∑ i : Fin 4, T i))

theorem bodyThrustVec_def (T : QuadMotorThrusts) :
    bodyThrustVec T = mkVec3 0 0 (-(∑ i : Fin 4, T i)) := rfl

@[simp, grind =]
theorem bodyThrustVec_zero_coord (T : QuadMotorThrusts) : bodyThrustVec T 0 = 0 := rfl

@[simp, grind =]
theorem bodyThrustVec_one_coord (T : QuadMotorThrusts) : bodyThrustVec T 1 = 0 := rfl

@[simp, grind =]
theorem bodyThrustVec_two_coord (T : QuadMotorThrusts) :
    bodyThrustVec T 2 = -(∑ i : Fin 4, T i) := rfl

/-- Inertial-frame gravitational force vector `[0, 0, m g]ᵀ` in the NED frame. -/
def gravityForceVec (p : QuadcopterParams) : Vec3 :=
  mkVec3 0 0 (p.mass * p.gravity)

theorem gravityForceVec_def (p : QuadcopterParams) :
    gravityForceVec p = mkVec3 0 0 (p.mass * p.gravity) := rfl

@[simp, grind =]
theorem gravityForceVec_zero_coord (p : QuadcopterParams) : gravityForceVec p 0 = 0 := rfl

@[simp, grind =]
theorem gravityForceVec_one_coord (p : QuadcopterParams) : gravityForceVec p 1 = 0 := rfl

@[simp, grind =]
theorem gravityForceVec_two_coord (p : QuadcopterParams) :
    gravityForceVec p 2 = p.mass * p.gravity := rfl

/-- Total external force `∑ F^I = R_b^I [0, 0, -∑ T_i]ᵀ + [0, 0, m g]ᵀ + F_ext`
(`\label{eq:DOA}`) with `R_b^I ∈ SO(3)`. -/
def totalInertialForce (p : QuadcopterParams) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (T : QuadMotorThrusts) (fExt : Vec3) : Vec3 :=
  rotMulVec (R : Matrix (Fin 3) (Fin 3) ℝ) (bodyThrustVec T) + gravityForceVec p + fExt

theorem totalInertialForce_def (p : QuadcopterParams) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (T : QuadMotorThrusts) (fExt : Vec3) :
    totalInertialForce p R T fExt =
      rotMulVec (R : Matrix (Fin 3) (Fin 3) ℝ) (bodyThrustVec T) + gravityForceVec p + fExt :=
  rfl

/-- At upright hover attitude (`R = 1`) with no external disturbance (`F_ext = 0`) and balanced
total thrust `∑ T_i = m g`, the net inertial force vanishes. -/
theorem totalInertialForce_hover_eq_zero {p : QuadcopterParams} {T : QuadMotorThrusts}
    (hT : ∑ i : Fin 4, T i = p.mass * p.gravity) :
    totalInertialForce p 1 T 0 = 0 := by
  have hcoe : ((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    rfl
  rw [totalInertialForce_def, hcoe, rotMulVec_one, add_zero]
  ext i
  fin_cases i <;> simp [hT]

/-- Net body-frame torque `M = [b(-T₁+T₂+T₃-T₄), b(T₁+T₂-T₃-T₄), -M₁+M₂-M₃+M₄]ᵀ + M_ext`
for an X-shaped quadcopter (`\label{eq:XshapeTorques}`). -/
def xShapeMotorTorques (p : QuadcopterParams) (T : QuadMotorThrusts) (Q : QuadMotorTorques)
    (mExt : Vec3) : Vec3 :=
  mkVec3 (p.armLength * (-T 0 + T 1 + T 2 - T 3))
    (p.armLength * (T 0 + T 1 - T 2 - T 3))
    (-Q 0 + Q 1 - Q 2 + Q 3) + mExt

theorem xShapeMotorTorques_def (p : QuadcopterParams) (T : QuadMotorThrusts)
    (Q : QuadMotorTorques) (mExt : Vec3) :
    xShapeMotorTorques p T Q mExt =
      mkVec3 (p.armLength * (-T 0 + T 1 + T 2 - T 3))
        (p.armLength * (T 0 + T 1 - T 2 - T 3))
        (-Q 0 + Q 1 - Q 2 + Q 3) + mExt := rfl

/-- Equal motor thrusts, equal motor reaction torques, and zero external torque produce zero net
torque on an X-shaped quadcopter. -/
theorem xShapeMotorTorques_balanced_eq_zero (p : QuadcopterParams) {t0 q0 : ℝ}
    {T : QuadMotorThrusts} {Q : QuadMotorTorques}
    (hT : ∀ i, T i = t0) (hQ : ∀ i, Q i = q0) :
    xShapeMotorTorques p T Q 0 = 0 := by
  rw [xShapeMotorTorques_def, add_zero]
  ext i
  fin_cases i <;> simp [hT, hQ]

/-- Pairing left (`1, 2`) and right (`0, 3`) motors with `f_a = (T₁ + T₂)/m`, `f_c = (T₀ + T₃)/m`
and balanced yaw torques produces a pure roll torque `m b (f_a - f_c)` (`\label{eq:2DEoM2}`). -/
theorem xShapeMotorTorques_planarRoll_eq {p : QuadcopterParams} (hp : p.IsPhysical)
    {T : QuadMotorThrusts} {Q : QuadMotorTorques}
    (hT03 : T 0 = T 3) (hT12 : T 1 = T 2) (hQ01 : Q 0 = Q 1) (hQ23 : Q 2 = Q 3) :
    let fa := (T 1 + T 2) / p.mass
    let fc := (T 0 + T 3) / p.mass
    xShapeMotorTorques p T Q 0 = mkVec3 (p.armLength * p.mass * (fa - fc)) 0 0 := by
  have hm : p.mass ≠ 0 := (QuadcopterParams.mass_pos hp).ne'
  rw [xShapeMotorTorques_def, add_zero]
  ext i
  fin_cases i <;> simp [hT03, hT12, hQ01, hQ23]
  · field_simp
    ring

/-! ### Skew-symmetric angular-velocity matrix, Euler equations, and SO(3) preservation -/

/-- Skew-symmetric matrix `S(ω)` (`\label{eq:scewsym}`) via `TauCeti.crossProductMatrix ℝ`. -/
def skewSymMatrix (omega : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ omega.ofLp

theorem skewSymMatrix_def (omega : Vec3) :
    skewSymMatrix omega = TauCeti.crossProductMatrix ℝ omega.ofLp := rfl

/-- Explicit entrywise matrix form of `S(ω)` matching Eq. `\label{eq:scewsym}`. -/
theorem skewSymMatrix_entries (omega : Vec3) :
    skewSymMatrix omega =
      Matrix.of ![![0, -omega 2, omega 1], ![omega 2, 0, -omega 0], ![-omega 1, omega 0, 0]] := by
  rw [skewSymMatrix_def, TauCeti.crossProductMatrix_apply]

/-- `S(ω)` is skew-symmetric: `S(ω)ᵀ = -S(ω)`. -/
@[simp]
theorem transpose_skewSymMatrix (omega : Vec3) :
    (skewSymMatrix omega)ᵀ = -skewSymMatrix omega :=
  TauCeti.transpose_crossProductMatrix omega.ofLp

/-- `S(ω)` acts on `Fin 3 → ℝ` by the 3D cross product `ω ⨯₃ v`. -/
@[simp]
theorem skewSymMatrix_mulVec (omega : Vec3) (v : Fin 3 → ℝ) :
    skewSymMatrix omega *ᵥ v = omega.ofLp ⨯₃ v :=
  TauCeti.crossProductMatrix_mulVec omega.ofLp v

/-- Body-frame angular momentum `H = I ω` (`\label{eq:AngularMomentum}`). -/
def angularMomentum (p : QuadcopterParams) (omega : Vec3) : Vec3 :=
  WithLp.toLp 2 (p.inertia *ᵥ omega.ofLp)

theorem angularMomentum_def (p : QuadcopterParams) (omega : Vec3) :
    angularMomentum p omega = WithLp.toLp 2 (p.inertia *ᵥ omega.ofLp) := rfl

@[simp, grind =]
theorem angularMomentum_apply (p : QuadcopterParams) (omega : Vec3) (i : Fin 3) :
    angularMomentum p omega i = (p.inertia *ᵥ omega.ofLp) i := rfl

/-- Euler rotational equation right-hand side `I ω̇ + S(ω) I ω` (`\label{eq:Newton3}`). -/
def eulerTorqueRHS (p : QuadcopterParams) (omega omegaDot : Vec3) : Vec3 :=
  WithLp.toLp 2 (p.inertia *ᵥ omegaDot.ofLp + skewSymMatrix omega *ᵥ (p.inertia *ᵥ omega.ofLp))

theorem eulerTorqueRHS_def (p : QuadcopterParams) (omega omegaDot : Vec3) :
    eulerTorqueRHS p omega omegaDot =
      WithLp.toLp 2
        (p.inertia *ᵥ omegaDot.ofLp + skewSymMatrix omega *ᵥ (p.inertia *ᵥ omega.ofLp)) :=
  rfl

/-- Equivalence between `I ω̇ + S(ω) I ω` and `I ω̇ + ω × (I ω)`
(`\label{eq:Newton2}`–`\label{eq:Newton3}`). -/
theorem eulerTorqueRHS_eq_cross (p : QuadcopterParams) (omega omegaDot : Vec3) :
    eulerTorqueRHS p omega omegaDot =
      WithLp.toLp 2 (p.inertia *ᵥ omegaDot.ofLp + omega.ofLp ⨯₃ (p.inertia *ᵥ omega.ofLp)) := by
  rw [eulerTorqueRHS_def, skewSymMatrix_mulVec]

/-- Rotational kinetic energy `(1 / 2) ωᵀ I ω` of the rigid body. -/
def rotationalKineticEnergy (p : QuadcopterParams) (omega : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (omega.ofLp ⬝ᵥ (p.inertia *ᵥ omega.ofLp))

theorem rotationalKineticEnergy_def (p : QuadcopterParams) (omega : Vec3) :
    rotationalKineticEnergy p omega = (1 / 2 : ℝ) * (omega.ofLp ⬝ᵥ (p.inertia *ᵥ omega.ofLp)) :=
  rfl

/-- Rotational kinetic energy is strictly positive for any nonzero angular velocity when `p` is
physical (`p.inertia.PosDef`). -/
theorem rotationalKineticEnergy_pos_of_ne_zero {p : QuadcopterParams} (hp : p.IsPhysical)
    {omega : Vec3} (hω : omega ≠ 0) : 0 < rotationalKineticEnergy p omega := by
  have hof : omega.ofLp ≠ 0 := by
    intro hzero
    apply hω
    ext i
    exact congrFun hzero i
  have hdot : 0 < star omega.ofLp ⬝ᵥ (p.inertia *ᵥ omega.ofLp) :=
    (QuadcopterParams.inertia_posDef hp).dotProduct_mulVec_pos hof
  rw [rotationalKineticEnergy_def]
  simpa using mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hdot

/-- **Conservation of rotational kinetic energy**: along any differentiable angular velocity curve
`ω(t)` satisfying the torque-free Euler equations `I ω̇ + S(ω) I ω = 0`, the time derivative of
`(1 / 2) ω(t)ᵀ I ω(t)` vanishes identically. -/
theorem hasDerivAt_rotationalKineticEnergy_zero_of_euler {p : QuadcopterParams}
    (hp : p.IsPhysical) {omega omegaDot : ℝ → Vec3} {t : ℝ}
    (hω : ∀ i : Fin 3, HasDerivAt (fun s ↦ omega s i) (omegaDot t i) t)
    (heuler : eulerTorqueRHS p (omega t) (omegaDot t) = 0) :
    HasDerivAt (fun s ↦ rotationalKineticEnergy p (omega s)) 0 t := by
  have hquad :
      HasDerivAt (fun s ↦ (omega s).ofLp ⬝ᵥ (p.inertia *ᵥ (omega s).ofLp))
        ((omegaDot t).ofLp ⬝ᵥ (p.inertia *ᵥ (omega t).ofLp) +
          (omega t).ofLp ⬝ᵥ (p.inertia *ᵥ (omegaDot t).ofLp)) t := by
    simp only [dotProduct, Matrix.mulVec]
    have hsum :
        HasDerivAt
          (fun s ↦ ∑ i : Fin 3, omega s i * ∑ j : Fin 3, p.inertia i j * omega s j)
          (∑ i : Fin 3,
            (omegaDot t i * ∑ j : Fin 3, p.inertia i j * omega t j +
              omega t i * ∑ j : Fin 3, p.inertia i j * omegaDot t j)) t := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      refine (hω i).mul (HasDerivAt.fun_sum fun j _ ↦ ?_)
      exact (hω j).const_mul (p.inertia i j)
    have hEq :
        (∑ i : Fin 3,
          (omegaDot t i * ∑ j : Fin 3, p.inertia i j * omega t j +
            omega t i * ∑ j : Fin 3, p.inertia i j * omegaDot t j)) =
          (∑ i : Fin 3, omegaDot t i * ∑ j : Fin 3, p.inertia i j * omega t j) +
            ∑ i : Fin 3, omega t i * ∑ j : Fin 3, p.inertia i j * omegaDot t j :=
      Finset.sum_add_distrib
    simpa only [hEq] using hsum
  have hsym :
      (omegaDot t).ofLp ⬝ᵥ (p.inertia *ᵥ (omega t).ofLp) =
        (omega t).ofLp ⬝ᵥ (p.inertia *ᵥ (omegaDot t).ofLp) := by
    have hI : p.inertiaᵀ = p.inertia := (QuadcopterParams.inertia_isSymm hp).eq
    calc
      (omegaDot t).ofLp ⬝ᵥ (p.inertia *ᵥ (omega t).ofLp)
          = (omega t).ofLp ⬝ᵥ ((omegaDot t).ofLp ᵥ* p.inertia) := by
            rw [Matrix.dotProduct_mulVec, dotProduct_comm]
      _ = (omega t).ofLp ⬝ᵥ (p.inertiaᵀ *ᵥ (omegaDot t).ofLp) := by
            rw [← Matrix.mulVec_transpose]
      _ = (omega t).ofLp ⬝ᵥ (p.inertia *ᵥ (omegaDot t).ofLp) := by rw [hI]
  have heuler0 :
      p.inertia *ᵥ (omegaDot t).ofLp = -((omega t).ofLp ⨯₃ (p.inertia *ᵥ (omega t).ofLp)) := by
    have hvec : (eulerTorqueRHS p (omega t) (omegaDot t)).ofLp = 0 := congrArg WithLp.ofLp heuler
    rw [eulerTorqueRHS_eq_cross] at hvec
    exact eq_neg_of_add_eq_zero_left hvec
  have hzero :
      (omegaDot t).ofLp ⬝ᵥ (p.inertia *ᵥ (omega t).ofLp) +
        (omega t).ofLp ⬝ᵥ (p.inertia *ᵥ (omegaDot t).ofLp) = 0 := by
    rw [hsym, heuler0, dotProduct_neg, dot_self_cross, neg_zero, add_zero]
  rw [hzero] at hquad
  simpa [rotationalKineticEnergy_def] using hquad.const_mul (1 / 2 : ℝ)

/-- **`SO(3)` invariance along the attitude kinematics `Ṙ = R S(ω)`** (`\label{eq:eom}`): if
`R : ℝ → M₃(ℝ)` is continuous on `[a, b]`, satisfies `Ṙ = R S(ω)` on `(a, b)`, and `R a ∈ SO(3)`,
then `R t ∈ SO(3)` for every `t ∈ [a, b]`. -/
theorem so3_preserved_along_skew_ode {a b : ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {omega : ℝ → Vec3}
    (hcont : ∀ i j : Fin 3, ContinuousOn (fun s ↦ R s i j) (Set.Icc a b))
    (hode : ∀ t ∈ Set.Ioo a b, ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ R s i j) ((R t * skewSymMatrix (omega t)) i j) t)
    (hinit : R a ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∀ t ∈ Set.Icc a b, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have horth : ∀ t ∈ Set.Icc a b, R t ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    intro t ht
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have hRRt_cont : ContinuousOn (fun s ↦ (R s * (R s)ᵀ) i j) (Set.Icc a b) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      exact (((hcont i 0).mul (hcont j 0)).add ((hcont i 1).mul (hcont j 1))).add
        ((hcont i 2).mul (hcont j 2))
    have hRRt_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun u ↦ (R u * (R u)ᵀ) i j) 0 s := by
      intro s hs
      have hsum :
          HasDerivAt (fun u ↦ ∑ k : Fin 3, R u i k * R u j k)
            (∑ k : Fin 3,
              ((R s * skewSymMatrix (omega s)) i k * R s j k +
                R s i k * (R s * skewSymMatrix (omega s)) j k)) s :=
        HasDerivAt.fun_sum fun k _ ↦ (hode s hs i k).mul (hode s hs j k)
      have halg :
          (∑ k : Fin 3,
            ((R s * skewSymMatrix (omega s)) i k * R s j k +
              R s i k * (R s * skewSymMatrix (omega s)) j k)) = 0 := by
        have hS : (skewSymMatrix (omega s))ᵀ = -skewSymMatrix (omega s) :=
          transpose_skewSymMatrix (omega s)
        have hmat :
            (R s * skewSymMatrix (omega s)) * (R s)ᵀ +
              R s * (R s * skewSymMatrix (omega s))ᵀ = 0 := by
          rw [Matrix.transpose_mul, hS, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
            add_neg_cancel]
        have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) hmat
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
          Fin.sum_univ_three] at hij ⊢
        linarith
      rw [halg] at hsum
      simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hsum
    have hconst : (R t * (R t)ᵀ) i j = (R a * (R a)ᵀ) i j := by
      rcases eq_or_lt_of_le ht.1 with rfl | hat
      · rfl
      · have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
        have hoo : Set.Ioo a t ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo_right ht.2
        obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (R s * (R s)ᵀ) i j) 0 hat
          (hRRt_cont.mono hsub) (fun s hs ↦ hRRt_deriv s (hoo hs))
        have hdiff : ((R t * (R t)ᵀ) i j - (R a * (R a)ᵀ) i j) / (t - a) = 0 := hc.symm
        rw [div_eq_zero_iff] at hdiff
        rcases hdiff with hnum | hden
        · linarith
        · linarith
    have ha : (R a * (R a)ᵀ) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      have hinit1 : R a ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
        (Matrix.mem_specialOrthogonalGroup_iff.mp hinit).1
      rw [Matrix.mem_orthogonalGroup_iff] at hinit1
      rw [hinit1]
    exact hconst.trans ha
  have hdet_sq : ∀ t ∈ Set.Icc a b, (R t).det ^ 2 = 1 := by
    intro t ht
    have hmul := horth t ht
    rw [Matrix.mem_orthogonalGroup_iff] at hmul
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hdet
    exact hdet
  have hdet_cont : ContinuousOn (fun s ↦ (R s).det) (Set.Icc a b) := by
    have hfn : (fun s ↦ (R s).det) =
        fun s ↦ R s 0 0 * (R s 1 1 * R s 2 2 - R s 1 2 * R s 2 1) -
          R s 0 1 * (R s 1 0 * R s 2 2 - R s 1 2 * R s 2 0) +
          R s 0 2 * (R s 1 0 * R s 2 1 - R s 1 1 * R s 2 0) := by
      ext s
      rw [Matrix.det_fin_three]
      ring
    rw [hfn]
    refine (((hcont 0 0).mul (((hcont 1 1).mul (hcont 2 2)).sub
      ((hcont 1 2).mul (hcont 2 1)))).sub ((hcont 0 1).mul (((hcont 1 0).mul (hcont 2 2)).sub
      ((hcont 1 2).mul (hcont 2 0))))).add ((hcont 0 2).mul (((hcont 1 0).mul (hcont 2 1)).sub
      ((hcont 1 1).mul (hcont 2 0))))
  intro t ht
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨horth t ht, ?_⟩
  rcases sq_eq_one_iff.mp (hdet_sq t ht) with hpos | hneg
  · exact hpos
  · exfalso
    have hdet_a : (R a).det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hinit).2
    have hmem : (0 : ℝ) ∈ Set.Icc ((R t).det) ((R a).det) := by
      rw [hneg, hdet_a]
      norm_num
    obtain ⟨c, hc_mem, hc_zero⟩ :=
      intermediate_value_Icc' ht.1 (hdet_cont.mono (Set.Icc_subset_Icc_right ht.2)) hmem
    dsimp at hc_zero
    have hc_sq := hdet_sq c ⟨hc_mem.1, hc_mem.2.trans ht.2⟩
    rw [hc_zero] at hc_sq
    norm_num at hc_sq

/-! ### Quaternion attitude kinematics and SO(3) representation -/

/-- Purely imaginary quaternion `⟨0, ω_x, ω_y, ω_z⟩` associated with an angular velocity
`ω : Vec3`. -/
def pureQuat (omega : Vec3) : Quaternion ℝ :=
  ⟨0, omega 0, omega 1, omega 2⟩

theorem pureQuat_def (omega : Vec3) : pureQuat omega = ⟨0, omega 0, omega 1, omega 2⟩ := rfl

@[simp, grind =]
theorem pureQuat_re (omega : Vec3) : (pureQuat omega).re = 0 := rfl

@[simp, grind =]
theorem pureQuat_imI (omega : Vec3) : (pureQuat omega).imI = omega 0 := rfl

@[simp, grind =]
theorem pureQuat_imJ (omega : Vec3) : (pureQuat omega).imJ = omega 1 := rfl

@[simp, grind =]
theorem pureQuat_imK (omega : Vec3) : (pureQuat omega).imK = omega 2 := rfl

/-- Quaternion attitude kinematics matrix `G(q) ∈ ℝ^{4 × 3}` such that `q̇ = G(q) ω = (1/2) q ω_q`.
-/
def quatKinematicsG (q : Quaternion ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • Matrix.of
    ![![-q.imI, -q.imJ, -q.imK],
      ![q.re, -q.imK, q.imJ],
      ![q.imK, q.re, -q.imI],
      ![-q.imJ, q.imI, q.re]]

theorem quatKinematicsG_def (q : Quaternion ℝ) :
    quatKinematicsG q = (1 / 2 : ℝ) • Matrix.of
      ![![-q.imI, -q.imJ, -q.imK],
        ![q.re, -q.imK, q.imJ],
        ![q.imK, q.re, -q.imI],
        ![-q.imJ, q.imI, q.re]] := rfl

/-- Equivalence between the matrix product `G(q) ω` and the quaternion product
`(1/2) • (q * pureQuat ω)`. -/
theorem quatKinematicsG_mulVec_eq (q : Quaternion ℝ) (omega : Vec3) :
    quatKinematicsG q *ᵥ omega.ofLp =
      Quaternion.equivTuple ℝ ((1 / 2 : ℝ) • (q * pureQuat omega)) := by
  ext i
  fin_cases i <;>
    simp [quatKinematicsG_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pureQuat_def] <;>
    ring

/-- **Unit-norm preservation of quaternion kinematics**: along any curve `q(t)` satisfying
`q̇ = (1/2) q ω_q`, the squared quaternion norm `q.normSq` has zero time derivative. -/
theorem hasDerivAt_normSq_of_quatKinematics {q : ℝ → Quaternion ℝ} {omega : ℝ → Vec3} {t : ℝ}
    (hq : HasDerivAt q ((1 / 2 : ℝ) • (q t * pureQuat (omega t))) t) :
    HasDerivAt (fun s ↦ Quaternion.normSq (q s)) 0 t := by
  have hinner :
      HasDerivAt (fun s ↦ inner ℝ (q s) (q s))
        (inner ℝ (q t) ((1 / 2 : ℝ) • (q t * pureQuat (omega t))) +
          inner ℝ ((1 / 2 : ℝ) • (q t * pureQuat (omega t))) (q t)) t :=
    hq.inner ℝ hq
  have hre :
      inner ℝ (q t) ((1 / 2 : ℝ) • (q t * pureQuat (omega t))) = 0 := by
    rw [Quaternion.inner_def]
    simp [pureQuat_def]
    ring
  have hsym :
      inner ℝ ((1 / 2 : ℝ) • (q t * pureQuat (omega t))) (q t) = 0 := by
    rw [real_inner_comm, hre]
  rw [hre, hsym, add_zero] at hinner
  simpa only [Quaternion.inner_self] using hinner

/-- Rotation matrix `R(q) ∈ M₃(ℝ)` induced by a quaternion `q` via conjugation `v ↦ q v q*`. -/
def quatToRotationMatrix (q : Quaternion ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2,
        2 * (q.imI * q.imJ - q.re * q.imK),
        2 * (q.imI * q.imK + q.re * q.imJ)],
      ![2 * (q.imI * q.imJ + q.re * q.imK),
        q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
        2 * (q.imJ * q.imK - q.re * q.imI)],
      ![2 * (q.imI * q.imK - q.re * q.imJ),
        2 * (q.imJ * q.imK + q.re * q.imI),
        q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]]

theorem quatToRotationMatrix_def (q : Quaternion ℝ) :
    quatToRotationMatrix q = Matrix.of
      ![![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2,
          2 * (q.imI * q.imJ - q.re * q.imK),
          2 * (q.imI * q.imK + q.re * q.imJ)],
        ![2 * (q.imI * q.imJ + q.re * q.imK),
          q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
          2 * (q.imJ * q.imK - q.re * q.imI)],
        ![2 * (q.imI * q.imK - q.re * q.imJ),
          2 * (q.imJ * q.imK + q.re * q.imI),
          q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]] := rfl

/-- Quaternion conjugation `q * pureQuat v * star q` matches the matrix action
`quatToRotationMatrix q *ᵥ v`. -/
theorem pureQuat_quatToRotationMatrix_mulVec (q : Quaternion ℝ) (v : Vec3) :
    pureQuat (rotMulVec (quatToRotationMatrix q) v) = q * pureQuat v * star q := by
  ext <;>
    simp [pureQuat_def, rotMulVec_apply, quatToRotationMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    ring

/-- Any unit quaternion (`q.normSq = 1`) induces a special orthogonal matrix in `SO(3)`. -/
theorem quatToRotationMatrix_mem_SO3 {q : Quaternion ℝ} (hq : q.normSq = 1) :
    quatToRotationMatrix q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  have h1 : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    simpa [Quaternion.normSq_def', add_assoc] using hq
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quatToRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [h1]
  · rw [Matrix.det_fin_three]
    simp only [quatToRotationMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hcube : (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ^ 3 = 1 := by rw [h1, one_pow]
    linear_combination hcube

/-! ### Roll rotation `R_x(φ)` and exact 3D-to-2D planar reduction -/

/-- Elementary roll rotation matrix `R_x(φ)` about the body `x`-axis. -/
def rollRotationMatrix (phi : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, Real.cos phi, -Real.sin phi], ![0, Real.sin phi, Real.cos phi]]

theorem rollRotationMatrix_def (phi : ℝ) :
    rollRotationMatrix phi =
      Matrix.of
        ![![1, 0, 0], ![0, Real.cos phi, -Real.sin phi], ![0, Real.sin phi, Real.cos phi]] :=
  rfl

/-- Every roll rotation `R_x(φ)` belongs to `SO(3)`. -/
theorem rollRotationMatrix_mem_SO3 (phi : ℝ) :
    rollRotationMatrix phi ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  have hsc : Real.sin phi ^ 2 + Real.cos phi ^ 2 = 1 := Real.sin_sq_add_cos_sq phi
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rollRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [hsc]
  · rw [Matrix.det_fin_three]
    simp only [rollRotationMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    nlinarith [hsc]

/-- Bundles `rollRotationMatrix phi` as an element of `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
def rollSO3 (phi : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rollRotationMatrix phi, rollRotationMatrix_mem_SO3 phi⟩

theorem rollSO3_def (phi : ℝ) :
    rollSO3 phi = ⟨rollRotationMatrix phi, rollRotationMatrix_mem_SO3 phi⟩ := rfl

theorem rollSO3_coe (phi : ℝ) : (rollSO3 phi : Matrix (Fin 3) (Fin 3) ℝ) = rollRotationMatrix phi :=
  rfl

/-- Pure-roll unit quaternion `cos(φ / 2) + sin(φ / 2) i`. -/
def rollQuat (phi : ℝ) : Quaternion ℝ :=
  ⟨Real.cos (phi / 2), Real.sin (phi / 2), 0, 0⟩

theorem rollQuat_def (phi : ℝ) : rollQuat phi = ⟨Real.cos (phi / 2), Real.sin (phi / 2), 0, 0⟩ :=
  rfl

/-- `rollQuat phi` has unit norm squared. -/
@[simp]
theorem normSq_rollQuat (phi : ℝ) : (rollQuat phi).normSq = 1 := by
  rw [rollQuat_def, Quaternion.normSq_def']
  simp [Real.cos_sq_add_sin_sq]

/-- `quatToRotationMatrix (rollQuat phi)` equals `rollRotationMatrix phi` by the double-angle
formulas. -/
theorem quatToRotationMatrix_rollQuat (phi : ℝ) :
    quatToRotationMatrix (rollQuat phi) = rollRotationMatrix phi := by
  have hcos : Real.cos phi = Real.cos (phi / 2) ^ 2 - Real.sin (phi / 2) ^ 2 := by
    have h := Real.cos_two_mul (phi / 2)
    have h2 : 2 * (phi / 2) = phi := by ring
    rw [h2] at h
    rw [h, ← Real.cos_sq_add_sin_sq (phi / 2)]
    ring
  have hsin : Real.sin phi = 2 * Real.sin (phi / 2) * Real.cos (phi / 2) := by
    have h := Real.sin_two_mul (phi / 2)
    have h2 : 2 * (phi / 2) = phi := by ring
    rw [h2] at h
    exact h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatToRotationMatrix_def, rollRotationMatrix_def, rollQuat_def, hcos, hsin] <;>
    ring

/-- Entrywise derivative of `R_x(φ(t))` satisfies `Ṙ_x = R_x S([ω_x, 0, 0]ᵀ)` whenever
`φ̇ = ω_x`. -/
theorem hasDerivAt_rollRotationMatrix {phi : ℝ → ℝ} {omegaX t : ℝ}
    (hphi : HasDerivAt phi omegaX t) (i j : Fin 3) :
    HasDerivAt (fun s ↦ rollRotationMatrix (phi s) i j)
      ((rollRotationMatrix (phi t) * skewSymMatrix (mkVec3 omegaX 0 0)) i j) t := by
  fin_cases i <;> fin_cases j
  · simpa [rollRotationMatrix_def, skewSymMatrix_entries, Matrix.mul_apply, Fin.sum_univ_three]
      using hasDerivAt_const t (1 : ℝ)
  · simpa [rollRotationMatrix_def, skewSymMatrix_entries, Matrix.mul_apply, Fin.sum_univ_three]
      using hasDerivAt_const t (0 : ℝ)
  · simpa [rollRotationMatrix_def, skewSymMatrix_entries, Matrix.mul_apply, Fin.sum_univ_three]
      using hasDerivAt_const t (0 : ℝ)
  · simpa [rollRotationMatrix_def, skewSymMatrix_entries, Matrix.mul_apply, Fin.sum_univ_three]
      using hasDerivAt_const t (0 : ℝ)
  · simpa [rollRotationMatrix_def, skewSymMatrix_entries, Matrix.mul_apply, Fin.sum_univ_three,
      mul_comm, mul_neg] using hphi.cos
  · simpa [rollRotationMatrix_def, skewSymMatrix_entries, Matrix.mul_apply, Fin.sum_univ_three,
      mul_comm, neg_mul] using hphi.sin.fun_neg
  · simpa [rollRotationMatrix_def, skewSymMatrix_entries, Matrix.mul_apply, Fin.sum_univ_three]
      using hasDerivAt_const t (0 : ℝ)
  · simpa [rollRotationMatrix_def, skewSymMatrix_entries, Matrix.mul_apply, Fin.sum_univ_three,
      mul_comm] using hphi.sin
  · simpa [rollRotationMatrix_def, skewSymMatrix_entries, Matrix.mul_apply, Fin.sum_univ_three,
      mul_comm, mul_neg] using hphi.cos

/-- **Exact 3D-to-2D translational dynamics reduction (`\label{eq:2DEoM2}`, `\label{2Deom}`):**
Under roll attitude `R_x(φ)` with zero disturbance (`F_ext = 0`) and collective thrust
`∑ T_i = m f_coll`, dividing the 3D inertial force balance (`\label{eq:DOA}`) by `m > 0` yields
`[0, f_coll sin φ, -f_coll cos φ + g]ᵀ`. -/
theorem inertialAccel_rollSO3_eq_planar {p : QuadcopterParams} (hp : p.IsPhysical)
    {T : QuadMotorThrusts} {fColl phi : ℝ} (hT : ∑ i : Fin 4, T i = p.mass * fColl) :
    (1 / p.mass) • totalInertialForce p (rollSO3 phi) T 0 =
      mkVec3 0 (fColl * Real.sin phi) (-fColl * Real.cos phi + p.gravity) := by
  have hm : p.mass ≠ 0 := (QuadcopterParams.mass_pos hp).ne'
  rw [totalInertialForce_def, add_zero, rollSO3_coe]
  ext i
  fin_cases i <;>
    simp [rotMulVec_apply, rollRotationMatrix_def, bodyThrustVec_def, gravityForceVec_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, hT] <;>
    field_simp

/-- Body-frame projection `(R_x(φ))ᵀ [0, V_Y, V_Z]ᵀ` equals
`[0, V_Y cos φ + V_Z sin φ, -V_Y sin φ + V_Z cos φ]ᵀ` for transforming inertial planar velocity
to the body-fixed frame. -/
theorem rollRotationMatrix_transpose_mulVec_planar (phi vY vZ : ℝ) :
    (rollRotationMatrix phi)ᵀ *ᵥ ![0, vY, vZ] =
      ![0, Real.cos phi * vY + Real.sin phi * vZ, -Real.sin phi * vY + Real.cos phi * vZ] := by
  ext i
  fin_cases i <;>
    simp [rollRotationMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end

end Papers.arxiv_1909_09069

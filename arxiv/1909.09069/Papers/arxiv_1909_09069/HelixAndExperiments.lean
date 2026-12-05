module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amin Talaeizadeh, Duarte Antunes, Hossein Nejat Pishkenari, and Aria Alasty, "Optimal-time
Quadcopter Descent Trajectories Avoiding the Vortex Ring and Autorotation States", arXiv:1909.09069
(v1), https://arxiv.org/abs/1909.09069v1. Original paper copyright (c) 2019 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
models, definitions, theorems, and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_1909_09069.PlanarDynamicsOCP

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# 3D Helix Trajectories, Wind-Relative VRS Safety, and Experimental Validation

This module formalizes Section IV-C (`\label{sec:3Danal}`) and Section V
(`\label{sec:Experiments}`) of Talaeizadeh, Antunes, Nejat Pishkenari, and Alasty, *Optimal-time
Quadcopter Descent Trajectories Avoiding the Vortex Ring and Autorotation States*
(`arXiv:1909.09069v1`):

- 3D relative wind velocity `V_{W_rel}^I = W - V`, body-frame transformation `R_I^b = (R_b^I)ᵀ`,
  `SO(3)` Euclidean norm invariance, horizontal body speed `V_{W_H}^b = √((v_x^b)² + (v_y^b)²)`,
  3D VRS safety predicate `IsThreeDimVRSSafe`, and exact equivalence with `IsPlanarVRSSafe` under
  `rollSO3`.
- Analytic 3D circular helix trajectory `helixPos`, `helixVel`, `helixAccel`, centripetal force
  magnitude `m V_horiz² / r` (lines 703–710), exact banked `SO(3)` attitude `helixAttitude`,
  verification of the 3D Newton–Euler translational force balance (`\label{eq:DOA}`), and VRS
  safety characterization `vz0 ≤ |r ω| tan 20°` for both level and banked attitudes.
- Variable-frequency sinusoidal vertical chirp reference `chirpDesiredZ` (`\label{eq:Zsin}`),
  exact velocity `2 A ω₀ t cos(ω₀ t²)`, unbounded growth exceeding any critical descent threshold,
  and the Section V 5 m descent comparison (`2.5 s` VRS-safe helix vs `8.33 s` pure vertical
  descent at `0.6 m/s`).

## Main declarations

* `Papers.arxiv_1909_09069.relWindInertial`, `Papers.arxiv_1909_09069.relWindBody`,
  `Papers.arxiv_1909_09069.relAirspeedBody`, `Papers.arxiv_1909_09069.bodyHorizontalSpeed`,
  `Papers.arxiv_1909_09069.IsThreeDimVRSSafe`,
  `Papers.arxiv_1909_09069.isThreeDimVRSSafe_rollSO3_iff_planar`: 3D body-frame wind-relative
  velocity and VRS safety criterion.
* `Papers.arxiv_1909_09069.yawRotationMatrix`, `Papers.arxiv_1909_09069.yawSO3`,
  `Papers.arxiv_1909_09069.helixPos`, `Papers.arxiv_1909_09069.helixVel`,
  `Papers.arxiv_1909_09069.helixAccel`, `Papers.arxiv_1909_09069.helixBankAngle`,
  `Papers.arxiv_1909_09069.helixAttitude`, `Papers.arxiv_1909_09069.helix_centripetal_force_norm`,
  `Papers.arxiv_1909_09069.helix_satisfies_3D_newton_euler`,
  `Papers.arxiv_1909_09069.isThreeDimVRSSafe_helix_banked`: 3D helix trajectory, centripetal
  force, exact 3D Newton–Euler dynamics, and VRS safety.
* `Papers.arxiv_1909_09069.chirpDesiredZ`, `Papers.arxiv_1909_09069.hasDerivAt_chirpDesiredZ`,
  `Papers.arxiv_1909_09069.chirpDesiredZ_exceeds_critical_speed`,
  `Papers.arxiv_1909_09069.section5_pure_descent_five_meters_time`,
  `Papers.arxiv_1909_09069.section5_helix_five_meters_demo`: Section V chirp reference and 5 m
  descent speedup comparison.

## Source correspondence

* Section IV-C (`\label{sec:3Danal}`), lines 690–790: `relWindInertial`, `relWindBody`,
  `bodyHorizontalSpeed`, `IsThreeDimVRSSafe`, `helixPos`, `helixVel`, `helixAccel`,
  `helix_centripetal_force_norm`, `helixAttitude`, `helix_satisfies_3D_newton_euler`.
* Section V (`\label{sec:Experiments}`), Eq. `\label{eq:Zsin}` and lines 806–868: `chirpDesiredZ`,
  `hasDerivAt_chirpDesiredZ`, `chirpDesiredZ_exceeds_critical_speed`,
  `section5_pure_descent_five_meters_time`, `section5_helix_five_meters_demo`.
-/

@[expose] public section

namespace Papers.arxiv_1909_09069

open Matrix

noncomputable section

/-! ### 3D wind-relative velocity and VRS safety -/

/-- Inertial-frame relative wind velocity `V_{W_rel}^I = W - V` (line 715). -/
def relWindInertial (W V : Vec3) : Vec3 := W - V

theorem relWindInertial_def (W V : Vec3) : relWindInertial W V = W - V := rfl

/-- Body-frame relative wind velocity `V_{W_rel}^b = (R_b^I)ᵀ (W - V)` (line 721). -/
def relWindBody (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (W V : Vec3) : Vec3 :=
  rotMulVec (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ (relWindInertial W V)

theorem relWindBody_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (W V : Vec3) :
    relWindBody R W V = rotMulVec (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ (relWindInertial W V) := rfl

/-- Body-frame quadcopter airspeed `R_I^b (V - W)` matching `(v_x^b, v_y^b, v_z^b) = R_I^b V`
when ambient wind `W = 0` (lines 735–750). -/
def relAirspeedBody (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (W V : Vec3) : Vec3 :=
  rotMulVec (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ (V - W)

theorem relAirspeedBody_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (W V : Vec3) :
    relAirspeedBody R W V = rotMulVec (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ (V - W) := rfl

/-- `relWindBody` and `relAirspeedBody` are negatives of each other. -/
theorem relWindBody_eq_neg_relAirspeedBody (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (W V : Vec3) : relWindBody R W V = -relAirspeedBody R W V := by
  ext i
  simp only [relWindBody_def, relAirspeedBody_def, relWindInertial_def, rotMulVec_apply,
    PiLp.neg_apply]
  have hsub : W - V = -(V - W) := by abel
  rw [hsub, WithLp.ofLp_neg, Matrix.mulVec_neg]
  rfl

private lemma transpose_mem_orthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Rᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  have horth : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  rw [Matrix.mem_orthogonalGroup_iff]
  rw [Matrix.mem_orthogonalGroup_iff'] at horth
  simpa [Matrix.transpose_transpose] using horth

/-- `SO(3)` transformation preserves the Euclidean norm of the relative wind velocity. -/
theorem norm_relWindBody (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (W V : Vec3) :
    ‖relWindBody R W V‖ = ‖W - V‖ := by
  rw [relWindBody_def, relWindInertial_def]
  exact norm_rotMulVec_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup R.2) (W - V)

/-- `SO(3)` transformation preserves the Euclidean norm of the relative airspeed. -/
theorem norm_relAirspeedBody (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (W V : Vec3) :
    ‖relAirspeedBody R W V‖ = ‖V - W‖ := by
  rw [relAirspeedBody_def]
  exact norm_rotMulVec_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup R.2) (V - W)

/-- Horizontal body-frame speed magnitude `V_{W_H}^b = √((v_x^b)² + (v_y^b)²)` (line 756). -/
def bodyHorizontalSpeed (v : Vec3) : ℝ :=
  √(v 0 ^ 2 + v 1 ^ 2)

theorem bodyHorizontalSpeed_def (v : Vec3) :
    bodyHorizontalSpeed v = √(v 0 ^ 2 + v 1 ^ 2) := rfl

/-- Nonnegativity of `bodyHorizontalSpeed v`. -/
theorem bodyHorizontalSpeed_nonneg (v : Vec3) : 0 ≤ bodyHorizontalSpeed v :=
  Real.sqrt_nonneg _

/-- Squared horizontal body-frame speed identity `bodyHorizontalSpeed v ^ 2 = v₀² + v₁²`. -/
theorem bodyHorizontalSpeed_sq (v : Vec3) :
    bodyHorizontalSpeed v ^ 2 = v 0 ^ 2 + v 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- 3D body-frame VRS safety criterion (`|V_{W_H}^b| tan 20° ≥ V_{W_z}^b`, line 729). -/
def IsThreeDimVRSSafe (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (W V : Vec3) : Prop :=
  IsBodyFrameVRSSafe (bodyHorizontalSpeed (relAirspeedBody R W V)) (relAirspeedBody R W V 2)

theorem isThreeDimVRSSafe_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (W V : Vec3) :
    IsThreeDimVRSSafe R W V =
      IsBodyFrameVRSSafe (bodyHorizontalSpeed (relAirspeedBody R W V))
        (relAirspeedBody R W V 2) := rfl

@[simp, grind =]
theorem isThreeDimVRSSafe_iff (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (W V : Vec3) :
    IsThreeDimVRSSafe R W V ↔
      relAirspeedBody R W V 2 ≤ bodyHorizontalSpeed (relAirspeedBody R W V) * vrsSlope := by
  rw [isThreeDimVRSSafe_def, isBodyFrameVRSSafe_iff, abs_of_nonneg (bodyHorizontalSpeed_nonneg _)]

/-- At level attitude `R = 1` and zero ambient wind `W = 0`, `IsThreeDimVRSSafe` simplifies to
`V_Z ≤ √(V_X² + V_Y²) tan 20°`. -/
theorem isThreeDimVRSSafe_one_zero_wind_iff (V : Vec3) :
    IsThreeDimVRSSafe 1 0 V ↔ V 2 ≤ √(V 0 ^ 2 + V 1 ^ 2) * vrsSlope := by
  have h1 : ((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
    simp
  rw [isThreeDimVRSSafe_iff, relAirspeedBody_def, h1, sub_zero, rotMulVec_one,
    bodyHorizontalSpeed_def]

/-- Exact equivalence between 3D VRS safety at `rollSO3 φ` (with zero wind and `V_X = 0`) and
2D planar VRS safety `IsPlanarVRSSafe`. -/
theorem isThreeDimVRSSafe_rollSO3_iff_planar (phi y vY z vZ : ℝ) :
    IsThreeDimVRSSafe (rollSO3 phi) 0 (mkVec3 0 vY vZ) ↔
      IsPlanarVRSSafe (mkPlanarState y vY z vZ phi) := by
  rw [isThreeDimVRSSafe_iff, relAirspeedBody_def, sub_zero, rollSO3_coe]
  have hmul : rotMulVec (rollRotationMatrix phi)ᵀ (mkVec3 0 vY vZ) =
      mkVec3 0 (Real.cos phi * vY + Real.sin phi * vZ)
        (-Real.sin phi * vY + Real.cos phi * vZ) := by
    ext i
    rw [rotMulVec_apply]
    have hvec : (mkVec3 0 vY vZ).ofLp = ![0, vY, vZ] := rfl
    rw [hvec, rollRotationMatrix_transpose_mulVec_planar]
    fin_cases i <;> rfl
  rw [hmul, bodyHorizontalSpeed_def, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two,
    zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, isPlanarVRSSafe_iff]
  simp

/-! ### Yaw rotation, 3D helix trajectory, centripetal force, and Newton–Euler solution -/

/-- Elementary yaw rotation matrix `R_z(ψ)` about the inertial vertical axis. -/
def yawRotationMatrix (psi : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos psi, -Real.sin psi, 0], ![Real.sin psi, Real.cos psi, 0], ![0, 0, 1]]

theorem yawRotationMatrix_def (psi : ℝ) :
    yawRotationMatrix psi = Matrix.of
      ![![Real.cos psi, -Real.sin psi, 0], ![Real.sin psi, Real.cos psi, 0], ![0, 0, 1]] := rfl

/-- Every yaw rotation `R_z(ψ)` belongs to `SO(3)`. -/
theorem yawRotationMatrix_mem_SO3 (psi : ℝ) :
    yawRotationMatrix psi ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  have hsc : Real.sin psi ^ 2 + Real.cos psi ^ 2 = 1 := Real.sin_sq_add_cos_sq psi
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [yawRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [hsc]
  · rw [Matrix.det_fin_three]
    simp only [yawRotationMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    nlinarith [hsc]

/-- Bundles `yawRotationMatrix psi` as an element of `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
def yawSO3 (psi : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨yawRotationMatrix psi, yawRotationMatrix_mem_SO3 psi⟩

theorem yawSO3_def (psi : ℝ) :
    yawSO3 psi = ⟨yawRotationMatrix psi, yawRotationMatrix_mem_SO3 psi⟩ := rfl

theorem yawSO3_coe (psi : ℝ) :
    (yawSO3 psi : Matrix (Fin 3) (Fin 3) ℝ) = yawRotationMatrix psi := rfl

/-- Circular helix position `[r cos(ω t), r sin(ω t), v_{z0} t]ᵀ` in the 3D NED inertial frame. -/
def helixPos (r ω vz0 t : ℝ) : Vec3 :=
  mkVec3 (r * Real.cos (ω * t)) (r * Real.sin (ω * t)) (vz0 * t)

/-- Circular helix velocity `[-r ω sin(ω t), r ω cos(ω t), v_{z0}]ᵀ`. -/
def helixVel (r ω vz0 t : ℝ) : Vec3 :=
  mkVec3 (-r * ω * Real.sin (ω * t)) (r * ω * Real.cos (ω * t)) vz0

/-- Circular helix centripetal acceleration `[-r ω² cos(ω t), -r ω² sin(ω t), 0]ᵀ`. -/
def helixAccel (r ω _vz0 t : ℝ) : Vec3 :=
  mkVec3 (-r * ω ^ 2 * Real.cos (ω * t)) (-r * ω ^ 2 * Real.sin (ω * t)) 0

theorem helixPos_def (r ω vz0 t : ℝ) :
    helixPos r ω vz0 t = mkVec3 (r * Real.cos (ω * t)) (r * Real.sin (ω * t)) (vz0 * t) := rfl

theorem helixVel_def (r ω vz0 t : ℝ) :
    helixVel r ω vz0 t = mkVec3 (-r * ω * Real.sin (ω * t)) (r * ω * Real.cos (ω * t)) vz0 := rfl

theorem helixAccel_def (r ω vz0 t : ℝ) :
    helixAccel r ω vz0 t =
      mkVec3 (-r * ω ^ 2 * Real.cos (ω * t)) (-r * ω ^ 2 * Real.sin (ω * t)) 0 := rfl

private lemma hasDerivAt_vec3 {f0 f1 f2 : ℝ → ℝ} {d0 d1 d2 t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t) (h2 : HasDerivAt f2 d2 t) :
    HasDerivAt (fun s ↦ mkVec3 (f0 s) (f1 s) (f2 s)) (mkVec3 d0 d1 d2) t := by
  let L0 : ℝ →L[ℝ] Vec3 := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ mkVec3 x 0 0
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  let L1 : ℝ →L[ℝ] Vec3 := LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ mkVec3 0 y 0
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  let L2 : ℝ →L[ℝ] Vec3 := LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ mkVec3 0 0 z
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  have hfn : (fun s ↦ mkVec3 (f0 s) (f1 s) (f2 s)) =
      fun s ↦ L0 (f0 s) + L1 (f1 s) + L2 (f2 s) := by
    funext s
    ext i
    fin_cases i <;> simp [L0, L1, L2]
  have hd : mkVec3 d0 d1 d2 = L0 d0 + L1 d1 + L2 d2 := by
    ext i
    fin_cases i <;> simp [L0, L1, L2]
  rw [hfn, hd]
  exact ((L0.hasFDerivAt.comp_hasDerivAt t h0).add
    (L1.hasFDerivAt.comp_hasDerivAt t h1)).add
    (L2.hasFDerivAt.comp_hasDerivAt t h2)

/-- Time derivative of `helixPos` equals `helixVel`. -/
theorem hasDerivAt_helixPos (r ω vz0 t : ℝ) :
    HasDerivAt (helixPos r ω vz0) (helixVel r ω vz0 t) t := by
  have hwt : HasDerivAt (fun s ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h0 : HasDerivAt (fun s ↦ r * Real.cos (ω * s)) (-r * ω * Real.sin (ω * t)) t := by
    have hval : r * (-Real.sin (ω * t) * ω) = -r * ω * Real.sin (ω * t) := by ring
    simpa only [hval] using (hwt.cos).const_mul r
  have h1 : HasDerivAt (fun s ↦ r * Real.sin (ω * s)) (r * ω * Real.cos (ω * t)) t := by
    have hval : r * (Real.cos (ω * t) * ω) = r * ω * Real.cos (ω * t) := by ring
    simpa only [hval] using (hwt.sin).const_mul r
  have h2 : HasDerivAt (fun s ↦ vz0 * s) vz0 t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul vz0
  exact hasDerivAt_vec3 h0 h1 h2

/-- Time derivative of `helixVel` equals `helixAccel`. -/
theorem hasDerivAt_helixVel (r ω vz0 t : ℝ) :
    HasDerivAt (helixVel r ω vz0) (helixAccel r ω vz0 t) t := by
  have hwt : HasDerivAt (fun s ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h0 : HasDerivAt (fun s ↦ -r * ω * Real.sin (ω * s))
      (-r * ω ^ 2 * Real.cos (ω * t)) t := by
    have hval : -r * ω * (Real.cos (ω * t) * ω) = -r * ω ^ 2 * Real.cos (ω * t) := by ring
    simpa only [hval] using (hwt.sin).const_mul (-r * ω)
  have h1 : HasDerivAt (fun s ↦ r * ω * Real.cos (ω * s))
      (-r * ω ^ 2 * Real.sin (ω * t)) t := by
    have hval : r * ω * (-Real.sin (ω * t) * ω) = -r * ω ^ 2 * Real.sin (ω * t) := by ring
    simpa only [hval] using (hwt.cos).const_mul (r * ω)
  have h2 : HasDerivAt (fun _ ↦ vz0) 0 t := hasDerivAt_const t vz0
  exact hasDerivAt_vec3 h0 h1 h2

/-- Horizontal inertial speed along the helix equals `|r ω|`. -/
theorem helixVel_horizontalSpeed (r ω vz0 t : ℝ) :
    bodyHorizontalSpeed (helixVel r ω vz0 t) = |r * ω| := by
  rw [bodyHorizontalSpeed_def, helixVel_def, mkVec3_apply_zero, mkVec3_apply_one]
  have hsq : (-r * ω * Real.sin (ω * t)) ^ 2 + (r * ω * Real.cos (ω * t)) ^ 2 = (r * ω) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (ω * t)
    linear_combination (r * ω) ^ 2 * hsc
  rw [hsq, Real.sqrt_sq_eq_abs]

/-- Squared Euclidean speed along the helix equals `(r ω)² + v_{z0}²`. -/
theorem helixVel_norm_sq (r ω vz0 t : ℝ) :
    ‖helixVel r ω vz0 t‖ ^ 2 = (r * ω) ^ 2 + vz0 ^ 2 := by
  rw [helixVel_def, norm_sq_mkVec3]
  have hsc := Real.sin_sq_add_cos_sq (ω * t)
  linear_combination (r * ω) ^ 2 * hsc

/-- **Centripetal force magnitude (Eq. lines 703–710):** along a circular helix of radius `r > 0`,
`‖m • helixAccel r ω vz0 t‖ = |m| * (r ω)² / r`. -/
theorem helix_centripetal_force_norm (m : ℝ) {r : ℝ} (hr : 0 < r) (ω vz0 t : ℝ) :
    ‖m • helixAccel r ω vz0 t‖ = |m| * (r * ω) ^ 2 / r := by
  have hnorm_a : ‖helixAccel r ω vz0 t‖ = r * ω ^ 2 := by
    have hsq : ‖helixAccel r ω vz0 t‖ ^ 2 = (r * ω ^ 2) ^ 2 := by
      rw [helixAccel_def, norm_sq_mkVec3]
      have hsc := Real.cos_sq_add_sin_sq (ω * t)
      linear_combination (r * ω ^ 2) ^ 2 * hsc
    have hnn : 0 ≤ r * ω ^ 2 := mul_nonneg hr.le (sq_nonneg ω)
    nlinarith [norm_nonneg (helixAccel r ω vz0 t)]
  rw [norm_smul, Real.norm_eq_abs, hnorm_a]
  field_simp

/-- Mass-normalized total thrust acceleration `√((r ω²)² + g²)` required to track a banked helix.
-/
def helixTotalThrustAccel (r ω g : ℝ) : ℝ :=
  √((r * ω ^ 2) ^ 2 + g ^ 2)

theorem helixTotalThrustAccel_def (r ω g : ℝ) :
    helixTotalThrustAccel r ω g = √((r * ω ^ 2) ^ 2 + g ^ 2) := rfl

/-- Steady bank angle `φ = arctan(r ω² / g)` for the circular helix. -/
def helixBankAngle (r ω g : ℝ) : ℝ :=
  Real.arctan (r * ω ^ 2 / g)

theorem helixBankAngle_def (r ω g : ℝ) :
    helixBankAngle r ω g = Real.arctan (r * ω ^ 2 / g) := rfl

/-- Banked `SO(3)` attitude `R_z(ω t + π / 2) R_x(φ)` for the 3D helix trajectory. -/
def helixAttitude (r ω g t : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  yawSO3 (ω * t + Real.pi / 2) * rollSO3 (helixBankAngle r ω g)

theorem helixAttitude_def (r ω g t : ℝ) :
    helixAttitude r ω g t = yawSO3 (ω * t + Real.pi / 2) * rollSO3 (helixBankAngle r ω g) := rfl

/-- **Exact 3D Newton–Euler feasibility of the circular helix:** under `helixAttitude` and
balanced four-motor thrust `∑ T_i = m √((r ω²)² + g²)`, the 3D inertial force balance
`\label{eq:DOA}` yields `helixAccel` identically at every time `t`. -/
theorem helix_satisfies_3D_newton_euler {p : QuadcopterParams} (hp : p.IsPhysical)
    (r ω vz0 t : ℝ) {T : QuadMotorThrusts}
    (hT : ∑ i : Fin 4, T i = p.mass * helixTotalThrustAccel r ω p.gravity) :
    (1 / p.mass) • totalInertialForce p (helixAttitude r ω p.gravity t) T 0 =
      helixAccel r ω vz0 t := by
  have hm : p.mass ≠ 0 := (QuadcopterParams.mass_pos hp).ne'
  have hg : p.gravity ≠ 0 := (QuadcopterParams.gravity_pos hp).ne'
  have hg_pos : 0 < p.gravity := QuadcopterParams.gravity_pos hp
  set fTot := helixTotalThrustAccel r ω p.gravity
  set phi := helixBankAngle r ω p.gravity
  have hden : √(1 + (r * ω ^ 2 / p.gravity) ^ 2) = fTot / p.gravity := by
    have hrw : 1 + (r * ω ^ 2 / p.gravity) ^ 2 =
        ((r * ω ^ 2) ^ 2 + p.gravity ^ 2) / p.gravity ^ 2 := by
      field_simp
      ring
    rw [hrw, Real.sqrt_div (by positivity), Real.sqrt_sq hg_pos.le]
    rfl
  have hfTot_ne : fTot ≠ 0 := by
    have hpos : 0 < fTot := Real.sqrt_pos.mpr (by positivity)
    exact hpos.ne'
  have hphi_eq : phi = Real.arctan (r * ω ^ 2 / p.gravity) := rfl
  have hcos : Real.cos phi = p.gravity / fTot := by
    rw [hphi_eq, Real.cos_arctan, hden]
    field_simp
  have hsin : Real.sin phi = r * ω ^ 2 / fTot := by
    rw [hphi_eq, Real.sin_arctan, hden]
    field_simp
  have hR : ((helixAttitude r ω p.gravity t : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) =
      yawRotationMatrix (ω * t + Real.pi / 2) * rollRotationMatrix phi := rfl
  rw [totalInertialForce_def, add_zero, hR, rotMulVec_mul]
  have hroll : rotMulVec (rollRotationMatrix phi) (bodyThrustVec T) =
      mkVec3 0 (p.mass * (r * ω ^ 2)) (-p.mass * p.gravity) := by
    ext i
    rw [rotMulVec_apply]
    have hvec : (bodyThrustVec T).ofLp = ![0, 0, -(∑ j : Fin 4, T j)] := rfl
    rw [hvec, hT]
    fin_cases i <;>
      simp [rollRotationMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hsin, hcos]
    · field_simp
    · field_simp
  rw [hroll]
  ext i
  fin_cases i <;>
    simp [rotMulVec_apply, yawRotationMatrix_def, gravityForceVec_def, helixAccel_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]
  · field_simp
  · field_simp

/-- At level attitude `R = 1`, the 3D helix satisfies `IsThreeDimVRSSafe` iff
`v_{z0} ≤ |r ω| tan 20°`. -/
theorem isThreeDimVRSSafe_helix_level (r ω vz0 t : ℝ) :
    IsThreeDimVRSSafe 1 0 (helixVel r ω vz0 t) ↔ vz0 ≤ |r * ω| * vrsSlope := by
  rw [isThreeDimVRSSafe_one_zero_wind_iff]
  have hhor : √(helixVel r ω vz0 t 0 ^ 2 + helixVel r ω vz0 t 1 ^ 2) = |r * ω| := by
    simpa [bodyHorizontalSpeed_def] using helixVel_horizontalSpeed r ω vz0 t
  rw [hhor, helixVel_def, mkVec3_apply_two]

/-- Along the banked 3D helix attitude `helixAttitude r ω g t`, whenever `0 ≤ v_{z0}` and
`v_{z0} ≤ |r ω| tan 20°`, the trajectory is VRS-safe at every time `t`. -/
theorem isThreeDimVRSSafe_helix_banked (r ω g : ℝ) {vz0 : ℝ} (hvz_nn : 0 ≤ vz0)
    (hvz_safe : vz0 ≤ |r * ω| * vrsSlope) (t : ℝ) :
    IsThreeDimVRSSafe (helixAttitude r ω g t) 0 (helixVel r ω vz0 t) := by
  set phi := helixBankAngle r ω g
  have hcos_le : Real.cos phi ≤ 1 := Real.cos_le_one phi
  have hRt : ((helixAttitude r ω g t : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      (rollRotationMatrix phi)ᵀ * (yawRotationMatrix (ω * t + Real.pi / 2))ᵀ := by
    have hcoe : (helixAttitude r ω g t : Matrix (Fin 3) (Fin 3) ℝ) =
        yawRotationMatrix (ω * t + Real.pi / 2) * rollRotationMatrix phi := rfl
    rw [hcoe, Matrix.transpose_mul]
  have hyaw_vel : rotMulVec (yawRotationMatrix (ω * t + Real.pi / 2))ᵀ (helixVel r ω vz0 t) =
      mkVec3 (r * ω) 0 vz0 := by
    have hsc := Real.sin_sq_add_cos_sq (ω * t)
    ext i
    rw [rotMulVec_apply]
    fin_cases i <;>
      simp [yawRotationMatrix_def, helixVel_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    · linear_combination r * ω * hsc
    · ring
  have hair : relAirspeedBody (helixAttitude r ω g t) 0 (helixVel r ω vz0 t) =
      mkVec3 (r * ω) (Real.sin phi * vz0) (Real.cos phi * vz0) := by
    rw [relAirspeedBody_def, sub_zero, hRt, rotMulVec_mul, hyaw_vel]
    ext i
    rw [rotMulVec_apply]
    fin_cases i <;>
      simp [rollRotationMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [isThreeDimVRSSafe_iff, hair, bodyHorizontalSpeed_def, mkVec3_apply_zero, mkVec3_apply_one,
    mkVec3_apply_two]
  have hhor_ge : |r * ω| ≤ √((r * ω) ^ 2 + (Real.sin phi * vz0) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs (r * ω)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hvz_le : Real.cos phi * vz0 ≤ vz0 :=
    mul_le_of_le_one_left hvz_nn hcos_le
  exact hvz_le.trans (hvz_safe.trans (mul_le_mul_of_nonneg_right hhor_ge vrsSlope_pos.le))

/-! ### Section V flight-test chirp trajectory and 5 m descent comparison -/

/-- Variable-frequency sinusoidal vertical reference `Z_des(t) = A sin((ω₀ t) t) + Z₀`
(`\label{eq:Zsin}`, lines 808–812). -/
def chirpDesiredZ (A ω₀ Z₀ t : ℝ) : ℝ :=
  A * Real.sin ((ω₀ * t) * t) + Z₀

theorem chirpDesiredZ_def (A ω₀ Z₀ t : ℝ) :
    chirpDesiredZ A ω₀ Z₀ t = A * Real.sin ((ω₀ * t) * t) + Z₀ := rfl

/-- Exact time derivative of `chirpDesiredZ`: `2 A ω₀ t cos(ω₀ t²)`. -/
theorem hasDerivAt_chirpDesiredZ (A ω₀ Z₀ t : ℝ) :
    HasDerivAt (chirpDesiredZ A ω₀ Z₀) (2 * A * ω₀ * t * Real.cos (ω₀ * t ^ 2)) t := by
  have hfn : chirpDesiredZ A ω₀ Z₀ = fun s ↦ A * Real.sin (ω₀ * s ^ 2) + Z₀ := by
    funext s
    rw [chirpDesiredZ_def, mul_assoc, sq]
  rw [hfn]
  have harg : HasDerivAt (fun s ↦ ω₀ * s ^ 2) (ω₀ * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul ω₀)
  have hsin := (harg.sin).const_mul A
  have hadd := hsin.add_const Z₀
  have hval : A * (Real.cos (ω₀ * t ^ 2) * (ω₀ * (2 * t))) =
      2 * A * ω₀ * t * Real.cos (ω₀ * t ^ 2) := by ring
  simpa only [hval] using hadd

/-- Along `chirpDesiredZ` (`A > 0, ω₀ > 0`), the instantaneous vertical reference velocity grows
unboundedly and eventually exceeds any critical descent speed threshold `vCrit > 0`. -/
theorem chirpDesiredZ_exceeds_critical_speed {A ω₀ : ℝ} (hA : 0 < A) (hω₀ : 0 < ω₀)
    (Z₀ : ℝ) (vCrit : ℝ) :
    ∃ k : ℕ,
      let t := √(2 * (k : ℝ) * Real.pi / ω₀)
      0 < t ∧ vCrit < deriv (chirpDesiredZ A ω₀ Z₀) t := by
  obtain ⟨k, hk⟩ := exists_nat_gt (vCrit ^ 2 / (8 * Real.pi * A ^ 2 * ω₀))
  refine ⟨k + 1, ?_⟩
  set n : ℝ := ((k + 1 : ℕ) : ℝ)
  have hn_pos : 0 < n := by positivity
  set t := √(2 * n * Real.pi / ω₀)
  have ht_sq : t ^ 2 = 2 * n * Real.pi / ω₀ := Real.sq_sqrt (by positivity)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hcos : Real.cos (ω₀ * t ^ 2) = 1 := by
    have harg : ω₀ * t ^ 2 = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [ht_sq]
      have : ω₀ * (2 * n * Real.pi / ω₀) = n * (2 * Real.pi) := by
        field_simp
      rw [this]
    rw [harg, Real.cos_nat_mul_two_pi]
  have hderiv : deriv (chirpDesiredZ A ω₀ Z₀) t = 2 * A * ω₀ * t := by
    rw [(hasDerivAt_chirpDesiredZ A ω₀ Z₀ t).deriv, hcos, mul_one]
  refine ⟨ht_pos, ?_⟩
  rw [hderiv]
  have hgt_sq : vCrit ^ 2 < (2 * A * ω₀ * t) ^ 2 := by
    have hsq_eq : (2 * A * ω₀ * t) ^ 2 = n * (8 * Real.pi * A ^ 2 * ω₀) := by
      calc
        (2 * A * ω₀ * t) ^ 2 = 4 * A ^ 2 * ω₀ ^ 2 * t ^ 2 := by ring
        _ = 4 * A ^ 2 * ω₀ ^ 2 * (2 * n * Real.pi / ω₀) := by rw [ht_sq]
        _ = n * (8 * Real.pi * A ^ 2 * ω₀) := by field_simp; ring
    rw [hsq_eq]
    have hden_pos : 0 < 8 * Real.pi * A ^ 2 * ω₀ := by positivity
    have hn_gt : vCrit ^ 2 / (8 * Real.pi * A ^ 2 * ω₀) < n := by
      have : (k : ℝ) < n := by simp [n]
      linarith
    exact (div_lt_iff₀ hden_pos).mp hn_gt
  nlinarith [sq_nonneg vCrit, mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hA) (mul_pos hω₀ ht_pos)]

/-- Section V regular pure-descent baseline: descending `5 m` at `0.6 m/s` takes `25 / 3 > 8.3 s`
(line 867). -/
theorem section5_pure_descent_five_meters_time :
    (8.3 : ℝ) < (5 : ℝ) / 0.6 := by
  norm_num

/-- **Section V 5 m helix speedup demonstration (line 867):** a circular helix with `r = 2 m`,
`ω = 4 rad/s`, and `v_{z0} = 2 m/s` descends `5 m` in `2.5 s < 5 / 0.6 s`, admits strictly
positive balanced motor thrusts solving the 3D Newton–Euler force balance `\label{eq:DOA}`, and
satisfies `IsThreeDimVRSSafe` under `helixAttitude` for every physical quadcopter at all times `t`.
-/
theorem section5_helix_five_meters_demo {p : QuadcopterParams} (hp : p.IsPhysical) :
    (helixPos 2 4 2 2.5) 2 = 5 ∧
      (2.5 : ℝ) < 5 / 0.6 ∧
      ∃ T : QuadMotorThrusts,
        (∀ i : Fin 4, 0 < T i) ∧
        ∀ t : ℝ,
          (1 / p.mass) • totalInertialForce p (helixAttitude 2 4 p.gravity t) T 0 =
            helixAccel 2 4 2 t ∧
          IsThreeDimVRSSafe (helixAttitude 2 4 p.gravity t) 0 (helixVel 2 4 2 t) := by
  have hvrs_gt : (0.3 : ℝ) < vrsSlope := by
    have hlt := Real.lt_tan vrsCriticalAngle_pos
      (by linarith [vrsCriticalAngle_lt_pi_div_four, Real.pi_pos])
    rw [← vrsSlope_def] at hlt
    have hpi : 3.14 < Real.pi := Real.pi_gt_d2
    have hlow : (0.3 : ℝ) < vrsCriticalAngle := by
      rw [vrsCriticalAngle_eq_pi_div_nine]
      linarith
    linarith
  have hvz_safe : (2 : ℝ) ≤ |(2 : ℝ) * 4| * vrsSlope := by
    have habs : |(2 : ℝ) * 4| = 8 := by norm_num
    rw [habs]
    linarith
  let T : QuadMotorThrusts := fun _ ↦ p.mass * helixTotalThrustAccel 2 4 p.gravity / 4
  have hT_pos : ∀ i : Fin 4, 0 < T i := by
    intro i
    have hm_pos : 0 < p.mass := QuadcopterParams.mass_pos hp
    have hf_pos : 0 < helixTotalThrustAccel 2 4 p.gravity := by
      rw [helixTotalThrustAccel_def]
      exact Real.sqrt_pos.mpr (by positivity)
    dsimp [T]
    positivity
  have hT_sum : ∑ i : Fin 4, T i = p.mass * helixTotalThrustAccel 2 4 p.gravity := by
    simp [T]
    ring
  refine ⟨by norm_num [helixPos_def], by norm_num, T, hT_pos, fun t ↦ ?_⟩
  exact ⟨helix_satisfies_3D_newton_euler hp 2 4 2 t hT_sum,
    isThreeDimVRSSafe_helix_banked 2 4 p.gravity (by norm_num) hvz_safe t⟩

end

end Papers.arxiv_1909_09069

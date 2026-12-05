module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay Sathya, Pantelis Sopasakis,
   Ruben Van Parys, Andreas Themelis, Goele Pipeleers, and Panagiotis Patrinos, "Embedded
   nonlinear model predictive control for obstacle avoidance using PANOC", arXiv:1904.10546 (v1),
   https://arxiv.org/abs/1904.10546 (DOI: https://doi.org/10.23919/ECC.2018.8550253). Original
   paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Trailer Kinematic Model, Discretizations, Nonconvex Obstacles, and Experimental Setup

Formalizes the continuous-time nonlinear kinematic model of a holonomic mobile robot carrying a
trailer, its explicit Euler and fourth-order Runge–Kutta (RK4) discretizations, the nonconvex
parabolic and trigonometric obstacle sets from the numerical simulations, and the physical
experimental parameters from Sections 4 and 5 (`simulations.tex` and `experimental.tex`) of
Sathya et al. (arXiv:1904.10546v1).

## Main declarations

* `Papers.arxiv_1904_10546.trailerVectorField`,
  `Papers.arxiv_1904_10546.trailerVectorField_ofLp_zero_eq`,
  `Papers.arxiv_1904_10546.trailerVectorField_ofLp_one_eq`,
  `Papers.arxiv_1904_10546.trailerVectorField_zero_slip`,
  `Papers.arxiv_1904_10546.trailerVectorField_hitch_velocity`,
  `Papers.arxiv_1904_10546.trailerVectorField_add_right`,
  `Papers.arxiv_1904_10546.trailerVectorField_smul_right`,
  `Papers.arxiv_1904_10546.trailerVectorField_zero_right`,
  `Papers.arxiv_1904_10546.contDiff_trailerVectorField`,
  `Papers.arxiv_1904_10546.norm_trailerVectorField_sub_le`:
  continuous-time trailer kinematics on `EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)`,
  zero lateral wheel-slip constraint, towing-hitch velocity identity, control linearity,
  $C^\infty$ smoothness, and the sharp global state-Lipschitz bound
  $\sqrt{1 + L^{-2}} \|u\| \|x_1 - x_2\|$.
* `Papers.arxiv_1904_10546.trailerEulerStep`,
  `Papers.arxiv_1904_10546.contDiff_trailerEulerStep`,
  `Papers.arxiv_1904_10546.norm_trailerEulerStep_sub_le`,
  `Papers.arxiv_1904_10546.trailerRK4Step`,
  `Papers.arxiv_1904_10546.contDiff_trailerRK4Step`,
  `Papers.arxiv_1904_10546.norm_trailerRK4Step_sub_le`,
  `Papers.arxiv_1904_10546.trailerRK4Trajectory`,
  `Papers.arxiv_1904_10546.norm_trailerRK4Trajectory_sub_le`:
  explicit Euler and RK4 discretizations built on `rk4Step` and `rk4Trajectory`, with
  zero-step consistency, zero-input stationarity, $C^\infty$ smoothness, and state-Lipschitz
  stability bounds.
* `Papers.arxiv_1904_10546.parabolicObstacleConstraints`,
  `Papers.arxiv_1904_10546.parabolicObstacleGrads`,
  `Papers.arxiv_1904_10546.parabolicObstacleSet`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_parabolicObstacleConstraints`,
  `Papers.arxiv_1904_10546.parabolicObstacleSet_nonempty`,
  `Papers.arxiv_1904_10546.isBounded_parabolicObstacleSet`,
  `Papers.arxiv_1904_10546.not_convex_parabolicObstacleSet`:
  the parabolic crescent obstacle $O = \{(x, y) : y > x^2,\, y < 1 + x^2 / 2\}$, with exact
  $C^{1,1}$ gradients (Lipschitz constants $2$ and $1$), openness, nonemptiness, boundedness, and
  strict nonconvexity.
* `Papers.arxiv_1904_10546.trigObstacleConstraints`,
  `Papers.arxiv_1904_10546.trigObstacleGrads`,
  `Papers.arxiv_1904_10546.trigObstacleSet`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_trigObstacleConstraints`,
  `Papers.arxiv_1904_10546.trigObstacleSet_nonempty`,
  `Papers.arxiv_1904_10546.isBounded_trigObstacleSet`:
  the trigonometric wave obstacle
  $O = \{(x, y) : y > 2\sin(-x/2),\, y < 3\sin(x/2 - 1),\, 1 < x < 8\}$, with exact $C^{1,1}$
  gradients (Lipschitz constants $1/2$, $3/4$, $0$, $0$), openness, nonemptiness, and boundedness.
* `Papers.arxiv_1904_10546.expTrailerLength`, `Papers.arxiv_1904_10546.expHorizon`,
  `Papers.arxiv_1904_10546.expRefState`,
  `Papers.arxiv_1904_10546.expQ`, `Papers.arxiv_1904_10546.expR`,
  `Papers.arxiv_1904_10546.expInputBox`,
  `Papers.arxiv_1904_10546.expQ_posDef`, `Papers.arxiv_1904_10546.expR_posDef`,
  `Papers.arxiv_1904_10546.expInputBox_nonempty`,
  `Papers.arxiv_1904_10546.isClosed_expInputBox`, `Papers.arxiv_1904_10546.convex_expInputBox`,
  `Papers.arxiv_1904_10546.isCompact_expInputBox`:
  experimental trailer parameters, positive-definite quadratic weights, and compact convex input
  box $[-0.8, 0.8]^2$.

## Source correspondence

From `simulations.tex` and `experimental.tex` (`arXiv:1904.10546v1`):

* Equations (25a)–(25c) (`simulations.tex`, lines 9–16):
  `Papers.arxiv_1904_10546.trailerVectorField`,
  `Papers.arxiv_1904_10546.trailerVectorField_ofLp_zero_eq`,
  `Papers.arxiv_1904_10546.trailerVectorField_ofLp_one_eq`,
  `Papers.arxiv_1904_10546.trailerVectorField_zero_slip`,
  `Papers.arxiv_1904_10546.trailerVectorField_hitch_velocity`,
  `Papers.arxiv_1904_10546.trailerVectorField_add_right`,
  `Papers.arxiv_1904_10546.trailerVectorField_smul_right`,
  `Papers.arxiv_1904_10546.trailerVectorField_zero_right`,
  `Papers.arxiv_1904_10546.contDiff_trailerVectorField`,
  `Papers.arxiv_1904_10546.norm_trailerVectorField_sub_le`.
* RK4 and Euler discretizations (`simulations.tex` line 17, `experimental.tex` line 19):
  `Papers.arxiv_1904_10546.trailerEulerStep`,
  `Papers.arxiv_1904_10546.trailerEulerStep_zero_dt`,
  `Papers.arxiv_1904_10546.trailerEulerStep_zero_input`,
  `Papers.arxiv_1904_10546.contDiff_trailerEulerStep`,
  `Papers.arxiv_1904_10546.norm_trailerEulerStep_sub_le`,
  `Papers.arxiv_1904_10546.trailerRK4Step`,
  `Papers.arxiv_1904_10546.trailerRK4Step_zero_dt`,
  `Papers.arxiv_1904_10546.trailerRK4Step_zero_input`,
  `Papers.arxiv_1904_10546.contDiff_trailerRK4Step`,
  `Papers.arxiv_1904_10546.norm_trailerRK4Step_sub_le`,
  `Papers.arxiv_1904_10546.trailerRK4Trajectory`,
  `Papers.arxiv_1904_10546.trailerRK4Trajectory_zero_input`,
  `Papers.arxiv_1904_10546.norm_trailerRK4Trajectory_sub_le`.
* Figure 3 (`simulations.tex`, lines 25–28):
  `Papers.arxiv_1904_10546.parabolicObstacleConstraints`,
  `Papers.arxiv_1904_10546.parabolicObstacleGrads`,
  `Papers.arxiv_1904_10546.parabolicObstacleSet`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_parabolicObstacleConstraints_zero`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_parabolicObstacleConstraints_one`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_parabolicObstacleConstraints`,
  `Papers.arxiv_1904_10546.isOpen_parabolicObstacleSet`,
  `Papers.arxiv_1904_10546.parabolicObstacleSet_nonempty`,
  `Papers.arxiv_1904_10546.isBounded_parabolicObstacleSet`,
  `Papers.arxiv_1904_10546.not_convex_parabolicObstacleSet`,
  `Papers.arxiv_1904_10546.trigObstacleConstraints`,
  `Papers.arxiv_1904_10546.trigObstacleGrads`,
  `Papers.arxiv_1904_10546.trigObstacleSet`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_trigObstacleConstraints_zero`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_trigObstacleConstraints_one`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_trigObstacleConstraints_two`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_trigObstacleConstraints_three`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_trigObstacleConstraints`,
  `Papers.arxiv_1904_10546.isOpen_trigObstacleSet`,
  `Papers.arxiv_1904_10546.trigObstacleSet_nonempty`,
  `Papers.arxiv_1904_10546.isBounded_trigObstacleSet`.
* Experimental parameters (`simulations.tex` line 16, `experimental.tex` lines 18–22):
  `Papers.arxiv_1904_10546.expTrailerLength`, `Papers.arxiv_1904_10546.expHorizon`,
  `Papers.arxiv_1904_10546.expRefState`,
  `Papers.arxiv_1904_10546.expQ`, `Papers.arxiv_1904_10546.expR`,
  `Papers.arxiv_1904_10546.expInputBox`,
  `Papers.arxiv_1904_10546.expQ_posDef`, `Papers.arxiv_1904_10546.expR_posDef`,
  `Papers.arxiv_1904_10546.expInputBox_nonempty`,
  `Papers.arxiv_1904_10546.isClosed_expInputBox`, `Papers.arxiv_1904_10546.convex_expInputBox`,
  `Papers.arxiv_1904_10546.isBounded_expInputBox`,
  `Papers.arxiv_1904_10546.isCompact_expInputBox`,
  `Papers.arxiv_1904_10546.norm_trailerEulerStep_sub_le_of_mem_expInputBox`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_1904_10546

/-! ### Continuous-time trailer kinematics -/

section TrailerKinematics

/-- Continuous-time nonlinear kinematic vector field of a holonomic mobile robot carrying a
trailer of hitch-to-center-of-mass length `L`, mapping state `x = (p_x, p_y, θ)` and velocity
reference `u = (u_x, u_y)` to `(ṗ_x, ṗ_y, θ̇)`. -/
noncomputable def trailerVectorField (L : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let dθ : ℝ := L⁻¹ * (u.ofLp 1 * Real.cos (x.ofLp 2) - u.ofLp 0 * Real.sin (x.ofLp 2))
  WithLp.toLp 2 ![
    u.ofLp 0 + L * Real.sin (x.ofLp 2) * dθ,
    u.ofLp 1 - L * Real.cos (x.ofLp 2) * dθ,
    dθ]

/-- Defining formula for `Papers.arxiv_1904_10546.trailerVectorField`. -/
theorem trailerVectorField_def (L : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    trailerVectorField L x u =
      let dθ : ℝ := L⁻¹ * (u.ofLp 1 * Real.cos (x.ofLp 2) - u.ofLp 0 * Real.sin (x.ofLp 2))
      WithLp.toLp 2 ![
        u.ofLp 0 + L * Real.sin (x.ofLp 2) * dθ,
        u.ofLp 1 - L * Real.cos (x.ofLp 2) * dθ,
        dθ] := rfl

/-- First coordinate `ṗ_x` of `Papers.arxiv_1904_10546.trailerVectorField`. -/
@[simp, grind =]
theorem trailerVectorField_ofLp_zero (L : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    (trailerVectorField L x u).ofLp 0 =
      u.ofLp 0 + L * Real.sin (x.ofLp 2) *
        (L⁻¹ * (u.ofLp 1 * Real.cos (x.ofLp 2) - u.ofLp 0 * Real.sin (x.ofLp 2))) := rfl

/-- Second coordinate `ṗ_y` of `Papers.arxiv_1904_10546.trailerVectorField`. -/
@[simp, grind =]
theorem trailerVectorField_ofLp_one (L : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    (trailerVectorField L x u).ofLp 1 =
      u.ofLp 1 - L * Real.cos (x.ofLp 2) *
        (L⁻¹ * (u.ofLp 1 * Real.cos (x.ofLp 2) - u.ofLp 0 * Real.sin (x.ofLp 2))) := rfl

/-- Third coordinate `θ̇` of `Papers.arxiv_1904_10546.trailerVectorField`. -/
@[simp, grind =]
theorem trailerVectorField_ofLp_two (L : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    (trailerVectorField L x u).ofLp 2 =
      L⁻¹ * (u.ofLp 1 * Real.cos (x.ofLp 2) - u.ofLp 0 * Real.sin (x.ofLp 2)) := rfl

/-- For `L ≠ 0`, the horizontal velocity `ṗ_x` is the `x`-component of the orthogonal projection
of `u` onto the trailer heading `(cos θ, sin θ)`. -/
theorem trailerVectorField_ofLp_zero_eq {L : ℝ} (hL : L ≠ 0) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    (trailerVectorField L x u).ofLp 0 =
      (u.ofLp 0 * Real.cos (x.ofLp 2) + u.ofLp 1 * Real.sin (x.ofLp 2)) *
        Real.cos (x.ofLp 2) := by
  rw [trailerVectorField_ofLp_zero]
  have hsc := Real.sin_sq_add_cos_sq (x.ofLp 2)
  have hmul : L * L⁻¹ = 1 := mul_inv_cancel₀ hL
  linear_combination
    (Real.sin (x.ofLp 2) * (u.ofLp 1 * Real.cos (x.ofLp 2) - u.ofLp 0 * Real.sin (x.ofLp 2))) *
      hmul - u.ofLp 0 * hsc

/-- For `L ≠ 0`, the vertical velocity `ṗ_y` is the `y`-component of the orthogonal projection
of `u` onto the trailer heading `(cos θ, sin θ)`. -/
theorem trailerVectorField_ofLp_one_eq {L : ℝ} (hL : L ≠ 0) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    (trailerVectorField L x u).ofLp 1 =
      (u.ofLp 0 * Real.cos (x.ofLp 2) + u.ofLp 1 * Real.sin (x.ofLp 2)) *
        Real.sin (x.ofLp 2) := by
  rw [trailerVectorField_ofLp_one]
  have hsc := Real.sin_sq_add_cos_sq (x.ofLp 2)
  have hmul : L * L⁻¹ = 1 := mul_inv_cancel₀ hL
  linear_combination
    -(Real.cos (x.ofLp 2) * (u.ofLp 1 * Real.cos (x.ofLp 2) - u.ofLp 0 * Real.sin (x.ofLp 2))) *
      hmul - u.ofLp 1 * hsc

/-- Nonholonomic zero lateral wheel-slip constraint: for `L ≠ 0`, the trailer velocity
`(ṗ_x, ṗ_y)` is orthogonal to the lateral unit normal `(-sin θ, cos θ)`. -/
theorem trailerVectorField_zero_slip {L : ℝ} (hL : L ≠ 0) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    -(trailerVectorField L x u).ofLp 0 * Real.sin (x.ofLp 2) +
      (trailerVectorField L x u).ofLp 1 * Real.cos (x.ofLp 2) = 0 := by
  rw [trailerVectorField_ofLp_zero_eq hL, trailerVectorField_ofLp_one_eq hL]
  ring

/-- Towing-hitch velocity identity: the time derivative of the hitch position
`(p_x + L cos θ, p_y + L sin θ)` equals the towing-vehicle velocity reference `(u_x, u_y)`. -/
theorem trailerVectorField_hitch_velocity (L : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    ((trailerVectorField L x u).ofLp 0 -
        L * Real.sin (x.ofLp 2) * (trailerVectorField L x u).ofLp 2 = u.ofLp 0) ∧
      ((trailerVectorField L x u).ofLp 1 +
        L * Real.cos (x.ofLp 2) * (trailerVectorField L x u).ofLp 2 = u.ofLp 1) := by
  constructor <;> simp

/-- Additivity of `Papers.arxiv_1904_10546.trailerVectorField` in the velocity input `u`. -/
theorem trailerVectorField_add_right (L : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    trailerVectorField L x (u + v) = trailerVectorField L x u + trailerVectorField L x v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Homogeneity of `Papers.arxiv_1904_10546.trailerVectorField` in the velocity input `u`. -/
theorem trailerVectorField_smul_right (L c : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    trailerVectorField L x (c • u) = c • trailerVectorField L x u := by
  ext i
  fin_cases i <;> simp <;> ring

/-- At zero input velocity `u = 0`, `Papers.arxiv_1904_10546.trailerVectorField` vanishes for
every state. -/
@[simp, grind =]
theorem trailerVectorField_zero_right (L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    trailerVectorField L x 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Joint $C^\infty$ smoothness of `Papers.arxiv_1904_10546.trailerVectorField` on state-control
space
`EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_trailerVectorField (L : ℝ) :
    ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        trailerVectorField L p.1 p.2) := by
  have heq :
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        trailerVectorField L p.1 p.2) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘
        fun p i ↦ (trailerVectorField L p.1 p.2).ofLp i := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have hθ : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ p.1.ofLp 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst
  have hu0 : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ p.2.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hu1 : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ p.2.ofLp 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  have hsin : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ Real.sin (p.1.ofLp 2)) :=
    Real.contDiff_sin.comp hθ
  have hcos : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ Real.cos (p.1.ofLp 2)) :=
    Real.contDiff_cos.comp hθ
  have hdθ : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        L⁻¹ * (p.2.ofLp 1 * Real.cos (p.1.ofLp 2) - p.2.ofLp 0 * Real.sin (p.1.ofLp 2))) :=
    ((hu1.mul hcos).sub (hu0.mul hsin)).const_smul L⁻¹
  match i with
  | 0 =>
    have hc0 : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        (trailerVectorField L p.1 p.2).ofLp 0) = fun p ↦ p.2.ofLp 0 +
          L • Real.sin (p.1.ofLp 2) *
            (L⁻¹ * (p.2.ofLp 1 * Real.cos (p.1.ofLp 2) - p.2.ofLp 0 * Real.sin (p.1.ofLp 2))) :=
      funext fun p ↦ trailerVectorField_ofLp_zero L p.1 p.2
    rw [hc0]
    exact hu0.add ((hsin.const_smul L).mul hdθ)
  | 1 =>
    have hc1 : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        (trailerVectorField L p.1 p.2).ofLp 1) = fun p ↦ p.2.ofLp 1 -
          L • Real.cos (p.1.ofLp 2) *
            (L⁻¹ * (p.2.ofLp 1 * Real.cos (p.1.ofLp 2) - p.2.ofLp 0 * Real.sin (p.1.ofLp 2))) :=
      funext fun p ↦ trailerVectorField_ofLp_one L p.1 p.2
    rw [hc1]
    exact hu1.sub ((hcos.const_smul L).mul hdθ)
  | 2 =>
    have hc2 : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        (trailerVectorField L p.1 p.2).ofLp 2) = fun p ↦
          L⁻¹ * (p.2.ofLp 1 * Real.cos (p.1.ofLp 2) - p.2.ofLp 0 * Real.sin (p.1.ofLp 2)) :=
      funext fun p ↦ trailerVectorField_ofLp_two L p.1 p.2
    rw [hc2]
    exact hdθ

private lemma sin_sq_le_sq (t : ℝ) : Real.sin t ^ 2 ≤ t ^ 2 := by
  have habs : |Real.sin t| ≤ |t| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul t 0
  nlinarith [sq_abs (Real.sin t), sq_abs t, abs_nonneg (Real.sin t), abs_nonneg t]

private lemma proj_heading_sub_sq (u₀ u₁ θ₁ θ₂ : ℝ) :
    ((u₀ * Real.cos θ₁ + u₁ * Real.sin θ₁) * Real.cos θ₁ -
      (u₀ * Real.cos θ₂ + u₁ * Real.sin θ₂) * Real.cos θ₂) ^ 2 +
    ((u₀ * Real.cos θ₁ + u₁ * Real.sin θ₁) * Real.sin θ₁ -
      (u₀ * Real.cos θ₂ + u₁ * Real.sin θ₂) * Real.sin θ₂) ^ 2 =
      (u₀ ^ 2 + u₁ ^ 2) * Real.sin (θ₁ - θ₂) ^ 2 := by
  rw [Real.sin_sub]
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  set s₁ := Real.sin θ₁; set c₁ := Real.cos θ₁
  set s₂ := Real.sin θ₂; set c₂ := Real.cos θ₂
  linear_combination
    ((u₀ * c₁ + u₁ * s₁) ^ 2 - (u₀ ^ 2 * c₂ ^ 2 + 2 * u₀ * u₁ * c₂ * s₂ + u₁ ^ 2 * s₂ ^ 2)) * h1 +
    ((u₀ * c₂ + u₁ * s₂) ^ 2 - (u₀ ^ 2 * c₁ ^ 2 + 2 * u₀ * u₁ * c₁ * s₁ + u₁ ^ 2 * s₁ ^ 2)) * h2

/-- Sharp global state-Lipschitz bound for `Papers.arxiv_1904_10546.trailerVectorField` at fixed
input `u`:
`‖trailerVectorField L x₁ u - trailerVectorField L x₂ u‖ ≤ √(1 + L⁻¹ ^ 2) * ‖u‖ * ‖x₁ - x₂‖`. -/
theorem norm_trailerVectorField_sub_le (L : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖trailerVectorField L x₁ u - trailerVectorField L x₂ u‖ ≤
      Real.sqrt (1 + L⁻¹ ^ 2) * ‖u‖ * ‖x₁ - x₂‖ := by
  by_cases hL : L = 0
  · subst hL
    have heq : trailerVectorField 0 x₁ u = trailerVectorField 0 x₂ u := by
      ext i
      fin_cases i <;> simp
    rw [heq, sub_self, norm_zero]
    positivity
  · set θ₁ := x₁.ofLp 2; set θ₂ := x₂.ofLp 2
    set u₀ := u.ofLp 0; set u₁ := u.ofLp 1
    set d := trailerVectorField L x₁ u - trailerVectorField L x₂ u
    have hu_sq : u₀ ^ 2 + u₁ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [u₀, u₁]
    have hθ_sq : (θ₁ - θ₂) ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 := by
      have hc : |θ₁ - θ₂| ≤ ‖x₁ - x₂‖ := by
        simpa [Real.norm_eq_abs, θ₁, θ₂] using PiLp.norm_apply_le (x₁ - x₂) (2 : Fin 3)
      nlinarith [sq_abs (θ₁ - θ₂), abs_nonneg (θ₁ - θ₂), norm_nonneg (x₁ - x₂)]
    have h01_le : d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2 ≤ (u₀ ^ 2 + u₁ ^ 2) * (θ₁ - θ₂) ^ 2 := by
      have h0 : d.ofLp 0 = (u₀ * Real.cos θ₁ + u₁ * Real.sin θ₁) * Real.cos θ₁ -
          (u₀ * Real.cos θ₂ + u₁ * Real.sin θ₂) * Real.cos θ₂ := by
        change (trailerVectorField L x₁ u).ofLp 0 - (trailerVectorField L x₂ u).ofLp 0 = _
        rw [trailerVectorField_ofLp_zero_eq hL, trailerVectorField_ofLp_zero_eq hL]
      have h1 : d.ofLp 1 = (u₀ * Real.cos θ₁ + u₁ * Real.sin θ₁) * Real.sin θ₁ -
          (u₀ * Real.cos θ₂ + u₁ * Real.sin θ₂) * Real.sin θ₂ := by
        change (trailerVectorField L x₁ u).ofLp 1 - (trailerVectorField L x₂ u).ofLp 1 = _
        rw [trailerVectorField_ofLp_one_eq hL, trailerVectorField_ofLp_one_eq hL]
      rw [h0, h1, proj_heading_sub_sq]
      exact mul_le_mul_of_nonneg_left (sin_sq_le_sq (θ₁ - θ₂)) (by positivity)
    have hchord_le : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 ≤
        (θ₁ - θ₂) ^ 2 := by
      have hmid := Real.sin_sq_add_cos_sq ((θ₁ + θ₂) / 2)
      have heq : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
          4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
        rw [Real.cos_sub_cos, Real.sin_sub_sin]
        linear_combination 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 * hmid
      rw [heq]
      linarith [sin_sq_le_sq ((θ₁ - θ₂) / 2)]
    have hd2_le : d.ofLp 2 ^ 2 ≤ L⁻¹ ^ 2 * ((u₀ ^ 2 + u₁ ^ 2) * (θ₁ - θ₂) ^ 2) := by
      have h2 : d.ofLp 2 =
          L⁻¹ * (u₁ * (Real.cos θ₁ - Real.cos θ₂) - u₀ * (Real.sin θ₁ - Real.sin θ₂)) := by
        change (trailerVectorField L x₁ u).ofLp 2 - (trailerVectorField L x₂ u).ofLp 2 = _
        rw [trailerVectorField_ofLp_two, trailerVectorField_ofLp_two]; ring
      rw [h2, mul_pow]
      have hcs :
          (u₁ * (Real.cos θ₁ - Real.cos θ₂) - u₀ * (Real.sin θ₁ - Real.sin θ₂)) ^ 2 ≤
            (u₀ ^ 2 + u₁ ^ 2) *
              ((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) := by
        nlinarith [sq_nonneg (u₀ * (Real.cos θ₁ - Real.cos θ₂) + u₁ * (Real.sin θ₁ - Real.sin θ₂))]
      exact mul_le_mul_of_nonneg_left
        (hcs.trans (mul_le_mul_of_nonneg_left hchord_le (by positivity))) (sq_nonneg _)
    have hnorm_sq : ‖d‖ ^ 2 ≤ (Real.sqrt (1 + L⁻¹ ^ 2) * ‖u‖ * ‖x₁ - x₂‖) ^ 2 := by
      have hd_sq : ‖d‖ ^ 2 = d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2 + d.ofLp 2 ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
        simp
      rw [hd_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hsum : d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2 + d.ofLp 2 ^ 2 ≤
          (1 + L⁻¹ ^ 2) * (‖u‖ ^ 2 * (θ₁ - θ₂) ^ 2) := by
        rw [← hu_sq]; linarith
      have hstep : (1 + L⁻¹ ^ 2) * (‖u‖ ^ 2 * (θ₁ - θ₂) ^ 2) ≤
          (1 + L⁻¹ ^ 2) * (‖u‖ ^ 2 * ‖x₁ - x₂‖ ^ 2) := by gcongr
      linarith
    exact le_of_sq_le_sq hnorm_sq (by positivity)

end TrailerKinematics

/-! ### Euler and RK4 discretizations -/

section TrailerDiscretization

/-- Explicit forward Euler one-step discretization of `Papers.arxiv_1904_10546.trailerVectorField`
with step
size `dt`. -/
noncomputable def trailerEulerStep (L dt : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  x + dt • trailerVectorField L x u

/-- Defining formula for `Papers.arxiv_1904_10546.trailerEulerStep`. -/
theorem trailerEulerStep_def (L dt : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    trailerEulerStep L dt x u = x + dt • trailerVectorField L x u := rfl

/-- Zero-step consistency of `Papers.arxiv_1904_10546.trailerEulerStep`. -/
@[simp, grind =]
theorem trailerEulerStep_zero_dt (L : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    trailerEulerStep L 0 x u = x := by
  simp [trailerEulerStep_def]

/-- Zero-input stationarity of `Papers.arxiv_1904_10546.trailerEulerStep`. -/
@[simp, grind =]
theorem trailerEulerStep_zero_input (L dt : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    trailerEulerStep L dt x 0 = x := by
  simp [trailerEulerStep_def]

/-- Joint $C^\infty$ smoothness of `Papers.arxiv_1904_10546.trailerEulerStep` on state-control
space. -/
theorem contDiff_trailerEulerStep (L dt : ℝ) :
    ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        trailerEulerStep L dt p.1 p.2) :=
  contDiff_fst.add ((contDiff_trailerVectorField L).const_smul dt)

/-- One-step state-Lipschitz bound for `Papers.arxiv_1904_10546.trailerEulerStep` at fixed input
`u`. -/
theorem norm_trailerEulerStep_sub_le (L dt : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖trailerEulerStep L dt x₁ u - trailerEulerStep L dt x₂ u‖ ≤
      (1 + |dt| * (Real.sqrt (1 + L⁻¹ ^ 2) * ‖u‖)) * ‖x₁ - x₂‖ := by
  rw [trailerEulerStep_def, trailerEulerStep_def]
  calc ‖(x₁ + dt • trailerVectorField L x₁ u) - (x₂ + dt • trailerVectorField L x₂ u)‖
      ≤ ‖x₁ - x₂‖ + |dt| * ‖trailerVectorField L x₁ u - trailerVectorField L x₂ u‖ :=
        norm_add_smul_sub_le dt x₁ x₂ _ _
    _ ≤ ‖x₁ - x₂‖ + |dt| * (Real.sqrt (1 + L⁻¹ ^ 2) * ‖u‖ * ‖x₁ - x₂‖) := by
        gcongr
        exact norm_trailerVectorField_sub_le L u x₁ x₂
    _ = (1 + |dt| * (Real.sqrt (1 + L⁻¹ ^ 2) * ‖u‖)) * ‖x₁ - x₂‖ := by ring

/-- Explicit fourth-order Runge–Kutta (RK4) one-step discretization of
`Papers.arxiv_1904_10546.trailerVectorField` with step size `dt`, constructed via `rk4Step`. -/
noncomputable def trailerRK4Step (L dt : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  rk4Step (fun _ z ↦ trailerVectorField L z u) dt 0 x

/-- Defining formula for `Papers.arxiv_1904_10546.trailerRK4Step`. -/
theorem trailerRK4Step_def (L dt : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    trailerRK4Step L dt x u = rk4Step (fun _ z ↦ trailerVectorField L z u) dt 0 x := rfl

/-- Zero-step consistency of `Papers.arxiv_1904_10546.trailerRK4Step`. -/
@[simp, grind =]
theorem trailerRK4Step_zero_dt (L : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    trailerRK4Step L 0 x u = x :=
  rk4Step_zero (fun _ z ↦ trailerVectorField L z u) 0 x

/-- Zero-input stationarity of `Papers.arxiv_1904_10546.trailerRK4Step`. -/
@[simp, grind =]
theorem trailerRK4Step_zero_input (L dt : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    trailerRK4Step L dt x 0 = x :=
  rk4Step_eq_self_of_equilibrium (fun _ ↦ trailerVectorField_zero_right L x) dt 0

/-- Joint $C^\infty$ smoothness of `Papers.arxiv_1904_10546.trailerRK4Step` on state-control
space. -/
theorem contDiff_trailerRK4Step (L dt : ℝ) :
    ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        trailerRK4Step L dt p.1 p.2) := by
  have hF := contDiff_trailerVectorField L
  let k1 : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ trailerVectorField L p.1 p.2
  let k2 : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ trailerVectorField L (p.1 + (dt / 2) • k1 p) p.2
  let k3 : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ trailerVectorField L (p.1 + (dt / 2) • k2 p) p.2
  let k4 : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ trailerVectorField L (p.1 + dt • k3 p) p.2
  have hk1 : ContDiff ℝ ⊤ k1 := hF
  have hk2 : ContDiff ℝ ⊤ k2 :=
    hF.comp ((contDiff_fst.add (hk1.const_smul (dt / 2))).prodMk contDiff_snd)
  have hk3 : ContDiff ℝ ⊤ k3 :=
    hF.comp ((contDiff_fst.add (hk2.const_smul (dt / 2))).prodMk contDiff_snd)
  have hk4 : ContDiff ℝ ⊤ k4 :=
    hF.comp ((contDiff_fst.add (hk3.const_smul dt)).prodMk contDiff_snd)
  have heq :
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        trailerRK4Step L dt p.1 p.2) =
      fun p ↦ p.1 + dt • ((1 / 6 : ℝ) •
        (k1 p + (2 : ℝ) • k2 p + (2 : ℝ) • k3 p + k4 p)) := by
    funext p
    simp only [trailerRK4Step_def, rk4Step_apply, rk4Increment_apply, rk4Stage4_apply,
      rk4Stage3_apply, rk4Stage2_apply, rk4Stage1_apply, k1, k2, k3, k4]
  rw [heq]
  exact contDiff_fst.add
    ((((hk1.add (hk2.const_smul (2 : ℝ))).add (hk3.const_smul (2 : ℝ))).add hk4).const_smul
      (1 / 6 : ℝ) |>.const_smul dt)

/-- One-step state-Lipschitz stability bound for `Papers.arxiv_1904_10546.trailerRK4Step` at fixed
input `u`,
governed by `rk4StabilityPoly`. -/
theorem norm_trailerRK4Step_sub_le (L dt : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖trailerRK4Step L dt x₁ u - trailerRK4Step L dt x₂ u‖ ≤
      rk4StabilityPoly (|dt| * (Real.sqrt (1 + L⁻¹ ^ 2) * ‖u‖)) * ‖x₁ - x₂‖ :=
  norm_rk4Step_sub_le (fun _ ↦ norm_trailerVectorField_sub_le L u) dt 0 x₁ x₂

/-- Discrete constant-input RK4 trajectory rollout for
`Papers.arxiv_1904_10546.trailerVectorField` with step
size `dt`, constructed via `rk4Trajectory`. -/
noncomputable def trailerRK4Trajectory (L dt : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (x0 : EuclideanSpace ℝ (Fin 3)) : ℕ → EuclideanSpace ℝ (Fin 3) :=
  rk4Trajectory (fun _ z ↦ trailerVectorField L z u) dt 0 x0

/-- Defining formula for `Papers.arxiv_1904_10546.trailerRK4Trajectory`. -/
theorem trailerRK4Trajectory_def (L dt : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (x0 : EuclideanSpace ℝ (Fin 3)) :
    trailerRK4Trajectory L dt u x0 =
      rk4Trajectory (fun _ z ↦ trailerVectorField L z u) dt 0 x0 := rfl

/-- Initial value of `Papers.arxiv_1904_10546.trailerRK4Trajectory`. -/
@[simp, grind =]
theorem trailerRK4Trajectory_zero (L dt : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (x0 : EuclideanSpace ℝ (Fin 3)) :
    trailerRK4Trajectory L dt u x0 0 = x0 := rfl

/-- One-step recurrence of `Papers.arxiv_1904_10546.trailerRK4Trajectory` in terms of
`Papers.arxiv_1904_10546.trailerRK4Step`. -/
@[simp, grind =]
theorem trailerRK4Trajectory_succ (L dt : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (x0 : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    trailerRK4Trajectory L dt u x0 (k + 1) =
      trailerRK4Step L dt (trailerRK4Trajectory L dt u x0 k) u :=
  rk4Step_autonomous_eq (fun z ↦ trailerVectorField L z u) dt (0 + (k : ℝ) * dt) 0 _

/-- Zero-input stationarity of `Papers.arxiv_1904_10546.trailerRK4Trajectory`. -/
@[simp, grind =]
theorem trailerRK4Trajectory_zero_input (L dt : ℝ) (x0 : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    trailerRK4Trajectory L dt 0 x0 k = x0 :=
  rk4Trajectory_eq_self_of_equilibrium (fun _ ↦ trailerVectorField_zero_right L x0) dt 0 k

/-- Multi-step state-Lipschitz stability bound for `Papers.arxiv_1904_10546.trailerRK4Trajectory`
at fixed
input `u`. -/
theorem norm_trailerRK4Trajectory_sub_le (L dt : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    ‖trailerRK4Trajectory L dt u x₁ k - trailerRK4Trajectory L dt u x₂ k‖ ≤
      (rk4StabilityPoly (|dt| * (Real.sqrt (1 + L⁻¹ ^ 2) * ‖u‖))) ^ k * ‖x₁ - x₂‖ :=
  norm_rk4Trajectory_sub_le (fun _ ↦ norm_trailerVectorField_sub_le L u) dt 0 x₁ x₂ k

end TrailerDiscretization

/-! ### Nonconvex simulation obstacle constraint functions -/

section SimulationObstacles

private lemma hasLipschitzGrad_coord_add_mul {L c : ℝ} {φ φ' : ℝ → ℝ}
    (hL : 0 ≤ L) (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hlip : ∀ s t, |φ' s - φ' t| ≤ L * |s - t|) :
    TauCeti.HasLipschitzGrad L
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ φ (w.ofLp 0) + c * w.ofLp 1)
      (fun w ↦ WithLp.toLp 2 ![φ' (w.ofLp 0), c]) := by
  refine ⟨hL, fun z ↦ ?_, fun x y ↦ ?_⟩
  · have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ φ (w.ofLp 0))
        (φ' (z.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z :=
      (hφ (z.ofLp 0)).comp_hasFDerivAt z (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ c * w.ofLp 1)
        (c • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul c
    refine (h0.add h1).congr_fderiv ?_
    ext v
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, innerSL_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    change φ' (z.ofLp 0) * v.ofLp 0 + c * v.ofLp 1 = v.ofLp 0 * φ' (z.ofLp 0) + v.ofLp 1 * c
    ring
  · have hnorm :
        ‖WithLp.toLp 2 ![φ' (x.ofLp 0), c] - WithLp.toLp 2 ![φ' (y.ofLp 0), c]‖ =
          |φ' (x.ofLp 0) - φ' (y.ofLp 0)| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    have hcoord : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 2)
    rw [hnorm]
    exact (hlip (x.ofLp 0) (y.ofLp 0)).trans (mul_le_mul_of_nonneg_left hcoord hL)

/-- Constraint functions defining the parabolic crescent obstacle
`O = {(x, y) : y > x^2, y < 1 + x^2 / 2}`:
`h_0(z) = z_1 - z_0^2` and `h_1(z) = 1 + z_0^2 / 2 - z_1`. -/
noncomputable def parabolicObstacleConstraints : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun z ↦ z.ofLp 1 - z.ofLp 0 ^ 2
  | 1 => fun z ↦ 1 + z.ofLp 0 ^ 2 / 2 - z.ofLp 1

/-- Defining formula for `Papers.arxiv_1904_10546.parabolicObstacleConstraints`. -/
theorem parabolicObstacleConstraints_def (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    parabolicObstacleConstraints i z =
      match i with
      | 0 => z.ofLp 1 - z.ofLp 0 ^ 2
      | 1 => 1 + z.ofLp 0 ^ 2 / 2 - z.ofLp 1 := by
  fin_cases i <;> rfl

/-- First parabolic obstacle constraint `h_0(z) = z_1 - z_0^2`. -/
@[simp, grind =]
theorem parabolicObstacleConstraints_zero (z : EuclideanSpace ℝ (Fin 2)) :
    parabolicObstacleConstraints 0 z = z.ofLp 1 - z.ofLp 0 ^ 2 := rfl

/-- Second parabolic obstacle constraint `h_1(z) = 1 + z_0^2 / 2 - z_1`. -/
@[simp, grind =]
theorem parabolicObstacleConstraints_one (z : EuclideanSpace ℝ (Fin 2)) :
    parabolicObstacleConstraints 1 z = 1 + z.ofLp 0 ^ 2 / 2 - z.ofLp 1 := rfl

/-- Exact Euclidean gradients of `Papers.arxiv_1904_10546.parabolicObstacleConstraints`:
`∇h_0(z) = (-2 z_0, 1)` and `∇h_1(z) = (z_0, -1)`. -/
def parabolicObstacleGrads : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun z ↦ WithLp.toLp 2 ![-2 * z.ofLp 0, 1]
  | 1 => fun z ↦ WithLp.toLp 2 ![z.ofLp 0, -1]

/-- Defining formula for `Papers.arxiv_1904_10546.parabolicObstacleGrads`. -/
theorem parabolicObstacleGrads_def (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    parabolicObstacleGrads i z =
      match i with
      | 0 => WithLp.toLp 2 ![-2 * z.ofLp 0, 1]
      | 1 => WithLp.toLp 2 ![z.ofLp 0, -1] := by
  fin_cases i <;> rfl

/-- Gradient of the first parabolic obstacle constraint. -/
@[simp, grind =]
theorem parabolicObstacleGrads_zero (z : EuclideanSpace ℝ (Fin 2)) :
    parabolicObstacleGrads 0 z = WithLp.toLp 2 ![-2 * z.ofLp 0, 1] := rfl

/-- Gradient of the second parabolic obstacle constraint. -/
@[simp, grind =]
theorem parabolicObstacleGrads_one (z : EuclideanSpace ℝ (Fin 2)) :
    parabolicObstacleGrads 1 z = WithLp.toLp 2 ![z.ofLp 0, -1] := rfl

/-- Open parabolic crescent obstacle `{z | ∀ i, 0 < parabolicObstacleConstraints i z}`. -/
def parabolicObstacleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∀ i : Fin 2, 0 < parabolicObstacleConstraints i z}

/-- Defining formula for `Papers.arxiv_1904_10546.parabolicObstacleSet`. -/
theorem parabolicObstacleSet_def :
    parabolicObstacleSet = {z | ∀ i : Fin 2, 0 < parabolicObstacleConstraints i z} := rfl

/-- Membership characterization for `Papers.arxiv_1904_10546.parabolicObstacleSet`. -/
@[simp, grind =]
theorem mem_parabolicObstacleSet_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ parabolicObstacleSet ↔ ∀ i : Fin 2, 0 < parabolicObstacleConstraints i z := Iff.rfl

/-- The first parabolic constraint `h_0(z) = z_1 - z_0^2` has a globally `2`-Lipschitz gradient. -/
theorem hasLipschitzGrad_parabolicObstacleConstraints_zero :
    TauCeti.HasLipschitzGrad 2
      (parabolicObstacleConstraints 0) (parabolicObstacleGrads 0) := by
  have heq : parabolicObstacleConstraints 0 =
      fun w : EuclideanSpace ℝ (Fin 2) ↦ -(w.ofLp 0 ^ 2) + 1 * w.ofLp 1 := by
    funext w; rw [parabolicObstacleConstraints_zero]; ring
  rw [heq]
  refine hasLipschitzGrad_coord_add_mul (by norm_num)
    (fun t ↦ (hasDerivAt_pow 2 t).neg.congr_deriv (by ring)) (fun s t ↦ ?_)
  rw [show -2 * s - -2 * t = (-2 : ℝ) * (s - t) by ring, abs_mul, abs_neg, abs_two]

/-- The second parabolic constraint `h_1(z) = 1 + z_0^2 / 2 - z_1` has a globally `1`-Lipschitz
gradient. -/
theorem hasLipschitzGrad_parabolicObstacleConstraints_one :
    TauCeti.HasLipschitzGrad 1
      (parabolicObstacleConstraints 1) (parabolicObstacleGrads 1) := by
  have heq : parabolicObstacleConstraints 1 =
      fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 + w.ofLp 0 ^ 2 / 2) + (-1 : ℝ) * w.ofLp 1 := by
    funext w; rw [parabolicObstacleConstraints_one]; ring
  rw [heq]
  exact hasLipschitzGrad_coord_add_mul (L := 1) (by norm_num)
    (fun t ↦ (((hasDerivAt_pow 2 t).div_const 2).const_add 1).congr_deriv (by ring))
    (fun s t ↦ by rw [one_mul])

/-- Exact per-component $C^{1,1}$ smoothness of
`Papers.arxiv_1904_10546.parabolicObstacleConstraints`
with Lipschitz constants `2` and `1`. -/
theorem hasLipschitzGrad_parabolicObstacleConstraints (i : Fin 2) :
    TauCeti.HasLipschitzGrad (if i = 0 then 2 else 1)
      (parabolicObstacleConstraints i) (parabolicObstacleGrads i) := by
  fin_cases i
  · simpa using hasLipschitzGrad_parabolicObstacleConstraints_zero
  · simpa using hasLipschitzGrad_parabolicObstacleConstraints_one

/-- The parabolic crescent obstacle `Papers.arxiv_1904_10546.parabolicObstacleSet` is open. -/
theorem isOpen_parabolicObstacleSet : IsOpen parabolicObstacleSet := by
  have heq : parabolicObstacleSet =
      ⋂ i : Fin 2, parabolicObstacleConstraints i ⁻¹' Set.Ioi 0 := by
    ext z; simp [parabolicObstacleSet_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage (hasLipschitzGrad_parabolicObstacleConstraints i).continuous

/-- The point `(0, 1/2)` lies in `Papers.arxiv_1904_10546.parabolicObstacleSet`. -/
theorem mem_parabolicObstacleSet_zero_half :
    WithLp.toLp 2 ![(0 : ℝ), 1 / 2] ∈ parabolicObstacleSet := by
  rw [mem_parabolicObstacleSet_iff]
  intro i
  fin_cases i <;> norm_num

/-- The parabolic crescent obstacle `Papers.arxiv_1904_10546.parabolicObstacleSet` is nonempty. -/
theorem parabolicObstacleSet_nonempty : parabolicObstacleSet.Nonempty :=
  ⟨WithLp.toLp 2 ![(0 : ℝ), 1 / 2], mem_parabolicObstacleSet_zero_half⟩

/-- The parabolic crescent obstacle `Papers.arxiv_1904_10546.parabolicObstacleSet` is bounded. -/
theorem isBounded_parabolicObstacleSet : Bornology.IsBounded parabolicObstacleSet := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨3, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0 : 0 < z.ofLp 1 - z.ofLp 0 ^ 2 := mem_parabolicObstacleSet_iff.mp hz 0
  have h1 : 0 < 1 + z.ofLp 0 ^ 2 / 2 - z.ofLp 1 := mem_parabolicObstacleSet_iff.mp hz 1
  have hsq : ‖z‖ ^ 2 ≤ 3 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z.ofLp 0)]
  exact le_of_sq_le_sq hsq (by norm_num)

/-- The parabolic crescent obstacle `Papers.arxiv_1904_10546.parabolicObstacleSet` is strictly
nonconvex:
both `(-1, 5/4)` and `(1, 5/4)` belong to the obstacle while their midpoint `(0, 5/4)` does not. -/
theorem not_convex_parabolicObstacleSet : ¬ Convex ℝ parabolicObstacleSet := by
  intro hconv
  let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 5 / 4]
  let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 5 / 4]
  have hz₁ : z₁ ∈ parabolicObstacleSet := by
    rw [mem_parabolicObstacleSet_iff]; intro i; fin_cases i <;> norm_num [z₁]
  have hz₂ : z₂ ∈ parabolicObstacleSet := by
    rw [mem_parabolicObstacleSet_iff]; intro i; fin_cases i <;> norm_num [z₂]
  have hmid : (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂ ∈ parabolicObstacleSet :=
    hconv hz₁ hz₂ (by norm_num) (by norm_num) (by norm_num)
  have h1 := mem_parabolicObstacleSet_iff.mp hmid 1
  simp only [parabolicObstacleConstraints_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    z₁, z₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  norm_num at h1

/-- Constraint functions defining the trigonometric wave obstacle
`O = {(x, y) : y > 2 sin(-x/2), y < 3 sin(x/2 - 1), 1 < x < 8}`. -/
noncomputable def trigObstacleConstraints : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun z ↦ z.ofLp 1 - 2 * Real.sin (-z.ofLp 0 / 2)
  | 1 => fun z ↦ 3 * Real.sin (z.ofLp 0 / 2 - 1) - z.ofLp 1
  | 2 => fun z ↦ z.ofLp 0 - 1
  | 3 => fun z ↦ 8 - z.ofLp 0

/-- Defining formula for `Papers.arxiv_1904_10546.trigObstacleConstraints`. -/
theorem trigObstacleConstraints_def (i : Fin 4) (z : EuclideanSpace ℝ (Fin 2)) :
    trigObstacleConstraints i z =
      match i with
      | 0 => z.ofLp 1 - 2 * Real.sin (-z.ofLp 0 / 2)
      | 1 => 3 * Real.sin (z.ofLp 0 / 2 - 1) - z.ofLp 1
      | 2 => z.ofLp 0 - 1
      | 3 => 8 - z.ofLp 0 := by
  fin_cases i <;> rfl

/-- First trigonometric obstacle constraint `h_0(z) = z_1 - 2 sin(-z_0 / 2)`. -/
@[simp, grind =]
theorem trigObstacleConstraints_zero (z : EuclideanSpace ℝ (Fin 2)) :
    trigObstacleConstraints 0 z = z.ofLp 1 - 2 * Real.sin (-z.ofLp 0 / 2) := rfl

/-- Second trigonometric obstacle constraint `h_1(z) = 3 sin(z_0 / 2 - 1) - z_1`. -/
@[simp, grind =]
theorem trigObstacleConstraints_one (z : EuclideanSpace ℝ (Fin 2)) :
    trigObstacleConstraints 1 z = 3 * Real.sin (z.ofLp 0 / 2 - 1) - z.ofLp 1 := rfl

/-- Third trigonometric obstacle constraint `h_2(z) = z_0 - 1`. -/
@[simp, grind =]
theorem trigObstacleConstraints_two (z : EuclideanSpace ℝ (Fin 2)) :
    trigObstacleConstraints 2 z = z.ofLp 0 - 1 := rfl

/-- Fourth trigonometric obstacle constraint `h_3(z) = 8 - z_0`. -/
@[simp, grind =]
theorem trigObstacleConstraints_three (z : EuclideanSpace ℝ (Fin 2)) :
    trigObstacleConstraints 3 z = 8 - z.ofLp 0 := rfl

/-- Exact Euclidean gradients of `Papers.arxiv_1904_10546.trigObstacleConstraints`. -/
noncomputable def trigObstacleGrads : Fin 4 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun z ↦ WithLp.toLp 2 ![Real.cos (z.ofLp 0 / 2), 1]
  | 1 => fun z ↦ WithLp.toLp 2 ![(3 / 2 : ℝ) * Real.cos (z.ofLp 0 / 2 - 1), -1]
  | 2 => fun _ ↦ WithLp.toLp 2 ![1, 0]
  | 3 => fun _ ↦ WithLp.toLp 2 ![-1, 0]

/-- Defining formula for `Papers.arxiv_1904_10546.trigObstacleGrads`. -/
theorem trigObstacleGrads_def (i : Fin 4) (z : EuclideanSpace ℝ (Fin 2)) :
    trigObstacleGrads i z =
      match i with
      | 0 => WithLp.toLp 2 ![Real.cos (z.ofLp 0 / 2), 1]
      | 1 => WithLp.toLp 2 ![(3 / 2 : ℝ) * Real.cos (z.ofLp 0 / 2 - 1), -1]
      | 2 => WithLp.toLp 2 ![1, 0]
      | 3 => WithLp.toLp 2 ![-1, 0] := by
  fin_cases i <;> rfl

/-- Gradient of the first trigonometric obstacle constraint. -/
@[simp, grind =]
theorem trigObstacleGrads_zero (z : EuclideanSpace ℝ (Fin 2)) :
    trigObstacleGrads 0 z = WithLp.toLp 2 ![Real.cos (z.ofLp 0 / 2), 1] := rfl

/-- Gradient of the second trigonometric obstacle constraint. -/
@[simp, grind =]
theorem trigObstacleGrads_one (z : EuclideanSpace ℝ (Fin 2)) :
    trigObstacleGrads 1 z = WithLp.toLp 2 ![(3 / 2 : ℝ) * Real.cos (z.ofLp 0 / 2 - 1), -1] := rfl

/-- Gradient of the third trigonometric obstacle constraint. -/
@[simp, grind =]
theorem trigObstacleGrads_two (z : EuclideanSpace ℝ (Fin 2)) :
    trigObstacleGrads 2 z = WithLp.toLp 2 ![1, 0] := rfl

/-- Gradient of the fourth trigonometric obstacle constraint. -/
@[simp, grind =]
theorem trigObstacleGrads_three (z : EuclideanSpace ℝ (Fin 2)) :
    trigObstacleGrads 3 z = WithLp.toLp 2 ![-1, 0] := rfl

/-- Open trigonometric wave obstacle `{z | ∀ i, 0 < trigObstacleConstraints i z}`. -/
def trigObstacleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∀ i : Fin 4, 0 < trigObstacleConstraints i z}

/-- Defining formula for `Papers.arxiv_1904_10546.trigObstacleSet`. -/
theorem trigObstacleSet_def :
    trigObstacleSet = {z | ∀ i : Fin 4, 0 < trigObstacleConstraints i z} := rfl

/-- Membership characterization for `Papers.arxiv_1904_10546.trigObstacleSet`. -/
@[simp, grind =]
theorem mem_trigObstacleSet_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ trigObstacleSet ↔ ∀ i : Fin 4, 0 < trigObstacleConstraints i z := Iff.rfl

/-- The first trigonometric constraint `h_0(z) = z_1 - 2 sin(-z_0 / 2)` has a globally
`(1 / 2)`-Lipschitz gradient. -/
theorem hasLipschitzGrad_trigObstacleConstraints_zero :
    TauCeti.HasLipschitzGrad (1 / 2)
      (trigObstacleConstraints 0) (trigObstacleGrads 0) := by
  have heq : trigObstacleConstraints 0 =
      fun w : EuclideanSpace ℝ (Fin 2) ↦
        -(2 * Real.sin (-w.ofLp 0 / 2)) + 1 * w.ofLp 1 := by
    funext w; rw [trigObstacleConstraints_zero]; ring
  have hg : trigObstacleGrads 0 =
      fun w : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![Real.cos (w.ofLp 0 / 2), 1] :=
    funext trigObstacleGrads_zero
  rw [heq, hg]
  refine hasLipschitzGrad_coord_add_mul (L := 1 / 2) (c := 1)
    (φ := fun t ↦ -(2 * Real.sin (-t / 2))) (φ' := fun t ↦ Real.cos (t / 2))
    (by norm_num) (fun t ↦ ?_) (fun s t ↦ ?_)
  · have harg : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2 : ℝ)) t :=
      ((hasDerivAt_id t).neg.div_const 2).congr_deriv (by ring)
    have hcomp := (((Real.hasDerivAt_sin (-t / 2)).comp t harg).const_mul 2).neg
    refine hcomp.congr_deriv ?_
    rw [neg_div, Real.cos_neg]
    ring
  · have hcos : |Real.cos (s / 2) - Real.cos (t / 2)| ≤ |s / 2 - t / 2| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (s / 2) (t / 2)
    refine hcos.trans_eq ?_
    rw [← sub_div, abs_div, abs_two]
    ring

/-- The second trigonometric constraint `h_1(z) = 3 sin(z_0 / 2 - 1) - z_1` has a globally
`(3 / 4)`-Lipschitz gradient. -/
theorem hasLipschitzGrad_trigObstacleConstraints_one :
    TauCeti.HasLipschitzGrad (3 / 4)
      (trigObstacleConstraints 1) (trigObstacleGrads 1) := by
  have heq : trigObstacleConstraints 1 =
      fun w : EuclideanSpace ℝ (Fin 2) ↦
        3 * Real.sin (w.ofLp 0 / 2 - 1) + (-1 : ℝ) * w.ofLp 1 := by
    funext w; rw [trigObstacleConstraints_one]; ring
  have hg : trigObstacleGrads 1 =
      fun w : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![(3 / 2 : ℝ) * Real.cos (w.ofLp 0 / 2 - 1), -1] :=
    funext trigObstacleGrads_one
  rw [heq, hg]
  refine hasLipschitzGrad_coord_add_mul (L := 3 / 4) (c := -1)
    (φ := fun t ↦ 3 * Real.sin (t / 2 - 1))
    (φ' := fun t ↦ (3 / 2 : ℝ) * Real.cos (t / 2 - 1))
    (by norm_num) (fun t ↦ ?_) (fun s t ↦ ?_)
  · have harg : HasDerivAt (fun s : ℝ ↦ s / 2 - 1) (1 / 2 : ℝ) t :=
      ((hasDerivAt_id t).div_const 2).sub_const 1
    have hcomp := ((Real.hasDerivAt_sin (t / 2 - 1)).comp t harg).const_mul 3
    refine hcomp.congr_deriv ?_
    ring
  · have hcos : |Real.cos (s / 2 - 1) - Real.cos (t / 2 - 1)| ≤ |(s / 2 - 1) - (t / 2 - 1)| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (s / 2 - 1) (t / 2 - 1)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    calc (3 / 2 : ℝ) * |Real.cos (s / 2 - 1) - Real.cos (t / 2 - 1)|
        ≤ (3 / 2 : ℝ) * |(s / 2 - 1) - (t / 2 - 1)| := by gcongr
      _ = (3 / 4 : ℝ) * |s - t| := by
        rw [show (s / 2 - 1) - (t / 2 - 1) = (s - t) / 2 by ring, abs_div, abs_two]; ring

/-- The third trigonometric constraint `h_2(z) = z_0 - 1` is affine with `0`-Lipschitz gradient. -/
theorem hasLipschitzGrad_trigObstacleConstraints_two :
    TauCeti.HasLipschitzGrad 0
      (trigObstacleConstraints 2) (trigObstacleGrads 2) := by
  have heq : trigObstacleConstraints 2 =
      fun w : EuclideanSpace ℝ (Fin 2) ↦ (w.ofLp 0 - 1) + 0 * w.ofLp 1 := by
    funext w; rw [trigObstacleConstraints_two]; ring
  rw [heq]
  exact hasLipschitzGrad_coord_add_mul le_rfl (fun t ↦ (hasDerivAt_id t).sub_const 1)
    (fun _ _ ↦ by simp)

/-- The fourth trigonometric constraint `h_3(z) = 8 - z_0` is affine with `0`-Lipschitz
gradient. -/
theorem hasLipschitzGrad_trigObstacleConstraints_three :
    TauCeti.HasLipschitzGrad 0
      (trigObstacleConstraints 3) (trigObstacleGrads 3) := by
  have heq : trigObstacleConstraints 3 =
      fun w : EuclideanSpace ℝ (Fin 2) ↦ (8 - w.ofLp 0) + 0 * w.ofLp 1 := by
    funext w; rw [trigObstacleConstraints_three]; ring
  rw [heq]
  exact hasLipschitzGrad_coord_add_mul le_rfl (fun t ↦ (hasDerivAt_id t).const_sub 8)
    (fun _ _ ↦ by simp)

/-- Uniform $C^{1,1}$ smoothness of all four trigonometric obstacle constraint functions with
common gradient Lipschitz constant `3 / 4`. -/
theorem hasLipschitzGrad_trigObstacleConstraints (i : Fin 4) :
    TauCeti.HasLipschitzGrad (3 / 4)
      (trigObstacleConstraints i) (trigObstacleGrads i) := by
  fin_cases i
  · exact hasLipschitzGrad_trigObstacleConstraints_zero.mono (by norm_num)
  · exact hasLipschitzGrad_trigObstacleConstraints_one
  · exact hasLipschitzGrad_trigObstacleConstraints_two.mono (by norm_num)
  · exact hasLipschitzGrad_trigObstacleConstraints_three.mono (by norm_num)

/-- The trigonometric wave obstacle `Papers.arxiv_1904_10546.trigObstacleSet` is open. -/
theorem isOpen_trigObstacleSet : IsOpen trigObstacleSet := by
  have heq : trigObstacleSet =
      ⋂ i : Fin 4, trigObstacleConstraints i ⁻¹' Set.Ioi 0 := by
    ext z; simp [trigObstacleSet_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage (hasLipschitzGrad_trigObstacleConstraints i).continuous

/-- The point `(π + 2, 1)` lies in `Papers.arxiv_1904_10546.trigObstacleSet`. -/
theorem mem_trigObstacleSet_pi_add_two_one :
    WithLp.toLp 2 ![Real.pi + 2, 1] ∈ trigObstacleSet := by
  rw [mem_trigObstacleSet_iff]
  intro i
  match i with
  | 0 =>
    simp only [trigObstacleConstraints_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hsin : Real.sin (-(Real.pi + 2) / 2) = -Real.cos 1 := by
      rw [show -(Real.pi + 2) / 2 = -(1 + Real.pi / 2) by ring, Real.sin_neg,
        Real.sin_add_pi_div_two]
    have hcos : 0 < Real.cos 1 :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    linarith
  | 1 =>
    simp only [trigObstacleConstraints_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [show (Real.pi + 2) / 2 - 1 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  | 2 =>
    simp only [trigObstacleConstraints_two, Matrix.cons_val_zero]
    linarith [Real.pi_gt_three]
  | 3 =>
    simp only [trigObstacleConstraints_three, Matrix.cons_val_zero]
    linarith [Real.pi_lt_four]

/-- The trigonometric wave obstacle `Papers.arxiv_1904_10546.trigObstacleSet` is nonempty. -/
theorem trigObstacleSet_nonempty : trigObstacleSet.Nonempty :=
  ⟨WithLp.toLp 2 ![Real.pi + 2, 1], mem_trigObstacleSet_pi_add_two_one⟩

/-- The trigonometric wave obstacle `Papers.arxiv_1904_10546.trigObstacleSet` is bounded. -/
theorem isBounded_trigObstacleSet : Bornology.IsBounded trigObstacleSet := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨9, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0 : 0 < z.ofLp 1 - 2 * Real.sin (-z.ofLp 0 / 2) := mem_trigObstacleSet_iff.mp hz 0
  have h1 : 0 < 3 * Real.sin (z.ofLp 0 / 2 - 1) - z.ofLp 1 := mem_trigObstacleSet_iff.mp hz 1
  have h2 : 0 < z.ofLp 0 - 1 := mem_trigObstacleSet_iff.mp hz 2
  have h3 : 0 < 8 - z.ofLp 0 := mem_trigObstacleSet_iff.mp hz 3
  have hy_low : -2 < z.ofLp 1 := by linarith [Real.neg_one_le_sin (-z.ofLp 0 / 2)]
  have hy_high : z.ofLp 1 < 3 := by linarith [Real.sin_le_one (z.ofLp 0 / 2 - 1)]
  have hsq : ‖z‖ ^ 2 ≤ 9 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  exact le_of_sq_le_sq hsq (by norm_num)

end SimulationObstacles

/-! ### Experimental setup parameters -/

section ExperimentalSetup

/-- Experimental trailer hitch-to-center-of-mass length $L = 0.5\text{ m}$. -/
noncomputable def expTrailerLength : ℝ := 1 / 2

/-- Defining value of `Papers.arxiv_1904_10546.expTrailerLength`. -/
theorem expTrailerLength_def : expTrailerLength = 1 / 2 := rfl

/-- Positivity of `Papers.arxiv_1904_10546.expTrailerLength`. -/
theorem expTrailerLength_pos : 0 < expTrailerLength := by
  norm_num [expTrailerLength_def]

/-- Nonvanishing of `Papers.arxiv_1904_10546.expTrailerLength`. -/
theorem expTrailerLength_ne_zero : expTrailerLength ≠ 0 :=
  expTrailerLength_pos.ne'

/-- Experimental NMPC prediction horizon $N = 50$. -/
def expHorizon : ℕ := 50

/-- Defining value of `Papers.arxiv_1904_10546.expHorizon`. -/
theorem expHorizon_def : expHorizon = 50 := rfl

/-- Experimental destination reference state $x_{\mathrm{ref}} = (3.77, 1.40, 0.0)$. -/
noncomputable def expRefState : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![377 / 100, 7 / 5, 0]

/-- Defining formula for `Papers.arxiv_1904_10546.expRefState`. -/
theorem expRefState_def :
    expRefState = WithLp.toLp 2 ![377 / 100, 7 / 5, 0] := rfl

/-- First coordinate of `Papers.arxiv_1904_10546.expRefState`. -/
@[simp, grind =]
theorem expRefState_ofLp_zero : expRefState.ofLp 0 = 377 / 100 := rfl

/-- Second coordinate of `Papers.arxiv_1904_10546.expRefState`. -/
@[simp, grind =]
theorem expRefState_ofLp_one : expRefState.ofLp 1 = 7 / 5 := rfl

/-- Third coordinate of `Papers.arxiv_1904_10546.expRefState`. -/
@[simp, grind =]
theorem expRefState_ofLp_two : expRefState.ofLp 2 = 0 := rfl

/-- Experimental stage and terminal state cost weight $Q_k = Q_N = 0.1 \cdot I_3$. -/
noncomputable def expQ : Matrix (Fin 3) (Fin 3) ℝ := (1 / 10 : ℝ) • 1

/-- Defining formula for `Papers.arxiv_1904_10546.expQ`. -/
theorem expQ_def : expQ = (1 / 10 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl

/-- The experimental state weighting matrix `Papers.arxiv_1904_10546.expQ` is positive
definite. -/
theorem expQ_posDef : expQ.PosDef :=
  Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 10)

/-- Experimental input cost weight $R_k = 0.01 \cdot I_2$. -/
noncomputable def expR : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • 1

/-- Defining formula for `Papers.arxiv_1904_10546.expR`. -/
theorem expR_def : expR = (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- The experimental input weighting matrix `Papers.arxiv_1904_10546.expR` is positive
definite. -/
theorem expR_posDef : expR.PosDef :=
  Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 100)

/-- Experimental input box constraint set $U = [-0.8, 0.8]^2 \subset \mathbb{R}^2$. -/
def expInputBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | ∀ i : Fin 2, -(4 / 5 : ℝ) ≤ u.ofLp i ∧ u.ofLp i ≤ 4 / 5}

/-- Defining formula for `Papers.arxiv_1904_10546.expInputBox`. -/
theorem expInputBox_def :
    expInputBox = {u | ∀ i : Fin 2, -(4 / 5 : ℝ) ≤ u.ofLp i ∧ u.ofLp i ≤ 4 / 5} := rfl

/-- Membership characterization for `Papers.arxiv_1904_10546.expInputBox`. -/
@[simp, grind =]
theorem mem_expInputBox_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ expInputBox ↔ ∀ i : Fin 2, -(4 / 5 : ℝ) ≤ u.ofLp i ∧ u.ofLp i ≤ 4 / 5 := Iff.rfl

/-- The zero velocity reference belongs to `Papers.arxiv_1904_10546.expInputBox`. -/
theorem zero_mem_expInputBox : (0 : EuclideanSpace ℝ (Fin 2)) ∈ expInputBox := by
  intro i
  simp only [PiLp.zero_apply]
  norm_num

/-- The experimental input box `Papers.arxiv_1904_10546.expInputBox` is nonempty. -/
theorem expInputBox_nonempty : expInputBox.Nonempty :=
  ⟨0, zero_mem_expInputBox⟩

/-- The experimental input box `Papers.arxiv_1904_10546.expInputBox` is closed. -/
theorem isClosed_expInputBox : IsClosed expInputBox := by
  have heq : expInputBox =
      ⋂ i : Fin 2, EuclideanSpace.proj (𝕜 := ℝ) i ⁻¹' Set.Icc (-(4 / 5 : ℝ)) (4 / 5) := by
    ext u
    simp [expInputBox_def, EuclideanSpace.proj]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- The experimental input box `Papers.arxiv_1904_10546.expInputBox` is convex. -/
theorem convex_expInputBox : Convex ℝ expInputBox := by
  intro u hu v hv a b ha hb hab i
  obtain ⟨hu_lo, hu_hi⟩ := hu i
  obtain ⟨hv_lo, hv_hi⟩ := hv i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

/-- Euclidean norm bound on `Papers.arxiv_1904_10546.expInputBox`: every admissible control
satisfies
`‖u‖ ≤ 4 * √2 / 5`. -/
theorem norm_le_of_mem_expInputBox {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ expInputBox) :
    ‖u‖ ≤ 4 * Real.sqrt 2 / 5 := by
  obtain ⟨h0_lo, h0_hi⟩ := hu 0
  obtain ⟨h1_lo, h1_hi⟩ := hu 1
  have hsq : ‖u‖ ^ 2 ≤ (4 * Real.sqrt 2 / 5) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h2 : (4 * Real.sqrt 2 / 5) ^ 2 = 32 / 25 := by
      have hrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linear_combination (16 / 25 : ℝ) * hrt
    rw [h2]
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- The experimental input box `Papers.arxiv_1904_10546.expInputBox` is bounded. -/
theorem isBounded_expInputBox : Bornology.IsBounded expInputBox := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨4 * Real.sqrt 2 / 5, fun u hu ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_mem_expInputBox hu

/-- The experimental input box `Papers.arxiv_1904_10546.expInputBox` is compact. -/
theorem isCompact_expInputBox : IsCompact expInputBox :=
  Metric.isCompact_of_isClosed_isBounded isClosed_expInputBox isBounded_expInputBox

/-- Uniform state-Lipschitz bound for the experimental Euler step over admissible inputs
`u ∈ expInputBox`, specializing `L = expTrailerLength = 1 / 2` so `√(1 + L⁻¹ ^ 2) = √5`. -/
theorem norm_trailerEulerStep_sub_le_of_mem_expInputBox {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ expInputBox) (dt : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖trailerEulerStep expTrailerLength dt x₁ u - trailerEulerStep expTrailerLength dt x₂ u‖ ≤
      (1 + |dt| * (4 * Real.sqrt 10 / 5)) * ‖x₁ - x₂‖ := by
  have hbase := norm_trailerEulerStep_sub_le expTrailerLength dt u x₁ x₂
  have hL : Real.sqrt (1 + expTrailerLength⁻¹ ^ 2) = Real.sqrt 5 := by
    rw [expTrailerLength_def]; norm_num
  have hu_norm := norm_le_of_mem_expInputBox hu
  have hprod : Real.sqrt 5 * (4 * Real.sqrt 2 / 5) = 4 * Real.sqrt 10 / 5 := by
    have h52 : Real.sqrt 5 * Real.sqrt 2 = Real.sqrt 10 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    linear_combination (4 / 5 : ℝ) * h52
  rw [hL] at hbase
  calc ‖trailerEulerStep expTrailerLength dt x₁ u - trailerEulerStep expTrailerLength dt x₂ u‖
      ≤ (1 + |dt| * (Real.sqrt 5 * ‖u‖)) * ‖x₁ - x₂‖ := hbase
    _ ≤ (1 + |dt| * (Real.sqrt 5 * (4 * Real.sqrt 2 / 5))) * ‖x₁ - x₂‖ := by gcongr
    _ = (1 + |dt| * (4 * Real.sqrt 10 / 5)) * ‖x₁ - x₂‖ := by rw [hprod]

end ExperimentalSetup

end Papers.arxiv_1904_10546

end

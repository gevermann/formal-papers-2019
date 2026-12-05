module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Dupuy, Laurent Belcour, Eric
   Heitz, "Integration and Simulation of Bivariate Projective-Cauchy Distributions within
   Arbitrary Polygonal Domains", arXiv:1909.07605v1 (2019-09-17),
   https://arxiv.org/abs/1909.07605v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Papers.arxiv_1909_07605.StandardCauchy

/-!
# Location-Scale-Correlation Generalization (Elliptical Bivariate Cauchy)

This module formalizes Section 4 of the paper, generalizing `cauchyStdPDF` and `cauchyStdMeasure`
via the location-scale-correlation (LSC) affine transformation $g_{\mathcal{E}}$ parameterized by
$a_1, a_2 \in \mathbb{R}$, $b_1, b_2 > 0$, and $\rho \in (-1, 1)$:

* `Papers.arxiv_1909_07605.lscForward`, `Papers.arxiv_1909_07605.lscInverse`,
  `Papers.arxiv_1909_07605.lscLinearEquiv`, `Papers.arxiv_1909_07605.lscForwardAffineEquiv`,
  `Papers.arxiv_1909_07605.lscForwardContinuousAffineEquiv`,
  `Papers.arxiv_1909_07605.lscForwardMeasEquiv`: forward (Eq. (11)) and inverse (Eq. (14)) LSC
  transformations and their equivalences on $\mathbb{R}^2$.
* `Papers.arxiv_1909_07605.eq_jacobian`: exact Fréchet derivative, determinant, and geometric
  Jacobian `normDet` of $g_{\mathcal{E}}^{-1}$, equal to $(b_1 b_2 \sqrt{1 - \rho^2})^{-1}$
  (Eq. (13)).
* `Papers.arxiv_1909_07605.cauchyEllipticPDF`, `Papers.arxiv_1909_07605.ellipticQuadForm`,
  `Papers.arxiv_1909_07605.cauchyEllipticPDF_closedForm`: the elliptical bivariate Cauchy density
  (Eq. (12)) and its closed-form quadratic-form expression (Eqs. (15)–(16)).
* `Papers.arxiv_1909_07605.cauchyEllipticMeasure`,
  `Papers.arxiv_1909_07605.map_lscForward_cauchyStdMeasure`,
  `Papers.arxiv_1909_07605.cauchyElliptic_truncated_simulation_hasLaw`,
  `Papers.arxiv_1909_07605.eq_integral_elliptical`: measure transport, simulation, and bounded
  integration (Eqs. (17)–(19)).

## Source correspondence

* Section 4 (Eqs. (11)–(19), closed form, Variate Simulation, Bounded Integration): all declarations
  below.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1909_07605

noncomputable section

open MeasureTheory Measure Metric ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal ProbabilityTheory

section LSCMaps

/-- Positive scaling-correlation determinant `b₁ * b₂ * √(1 - ρ²)`. -/
def lscDet (b₁ b₂ ρ : ℝ) : ℝ :=
  b₁ * b₂ * √(1 - ρ ^ 2)

/-- Definitional unfolding of `lscDet`. -/
theorem lscDet_def (b₁ b₂ ρ : ℝ) : lscDet b₁ b₂ ρ = b₁ * b₂ * √(1 - ρ ^ 2) := rfl

private lemma one_sub_sq_pos_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - ρ ^ 2 := by
  nlinarith [hρ.1, hρ.2]

/-- Positivity of `lscDet b₁ b₂ ρ` when `0 < b₁`, `0 < b₂`, and `ρ ∈ (-1, 1)`. -/
theorem lscDet_pos {b₁ b₂ ρ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    0 < lscDet b₁ b₂ ρ := by
  rw [lscDet_def]
  exact mul_pos (mul_pos hb₁ hb₂) (Real.sqrt_pos.mpr (one_sub_sq_pos_of_mem_Ioo hρ))

/-- Location translation vector `(a₁, a₂) ∈ ℝ²`. -/
def lscShift (a₁ a₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a₁, a₂]

/-- Coordinate evaluations of `lscShift a₁ a₂`. -/
@[simp, grind =]
theorem lscShift_zero (a₁ a₂ : ℝ) : lscShift a₁ a₂ 0 = a₁ := rfl

/-- Second coordinate evaluation of `lscShift a₁ a₂`. -/
@[simp, grind =]
theorem lscShift_one (a₁ a₂ : ℝ) : lscShift a₁ a₂ 1 = a₂ := rfl

/-- Forward location-scale-correlation transformation `g_ℰ` on `ℝ²` (`eq_warp`). -/
def lscForward (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![b₁ * x 0 + a₁, b₂ * (ρ * x 0 + x 1 * √(1 - ρ ^ 2)) + a₂]

/-- Definitional unfolding of `lscForward`. -/
theorem lscForward_def (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lscForward a₁ a₂ b₁ b₂ ρ x =
      WithLp.toLp 2 ![b₁ * x 0 + a₁, b₂ * (ρ * x 0 + x 1 * √(1 - ρ ^ 2)) + a₂] := rfl

/-- Coordinate 0 of `lscForward`. -/
@[simp, grind =]
theorem lscForward_zero (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lscForward a₁ a₂ b₁ b₂ ρ x 0 = b₁ * x 0 + a₁ := rfl

/-- Coordinate 1 of `lscForward`. -/
@[simp, grind =]
theorem lscForward_one (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lscForward a₁ a₂ b₁ b₂ ρ x 1 = b₂ * (ρ * x 0 + x 1 * √(1 - ρ ^ 2)) + a₂ := rfl

/-- Forward LSC map lifted into the `ℝ² × {1}` hyperplane (`eq_warp`). -/
def lscForwardPlane (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  planePoint (lscForward a₁ a₂ b₁ b₂ ρ x)

/-- Inverse location-scale-correlation transformation `g_ℰ⁻¹` on `ℝ²` (`eq_warp_inverse`). -/
def lscInverse (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(x 0 - a₁) / b₁,
      (b₁ * (x 1 - a₂) - ρ * b₂ * (x 0 - a₁)) / (b₁ * b₂ * √(1 - ρ ^ 2))]

/-- Definitional unfolding of `lscInverse`. -/
theorem lscInverse_def (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lscInverse a₁ a₂ b₁ b₂ ρ x =
      WithLp.toLp 2
        ![(x 0 - a₁) / b₁,
          (b₁ * (x 1 - a₂) - ρ * b₂ * (x 0 - a₁)) / (b₁ * b₂ * √(1 - ρ ^ 2))] := rfl

/-- Coordinate 0 of `lscInverse`. -/
@[simp, grind =]
theorem lscInverse_zero (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lscInverse a₁ a₂ b₁ b₂ ρ x 0 = (x 0 - a₁) / b₁ := rfl

/-- Coordinate 1 of `lscInverse`. -/
@[simp, grind =]
theorem lscInverse_one (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lscInverse a₁ a₂ b₁ b₂ ρ x 1 =
      (b₁ * (x 1 - a₂) - ρ * b₂ * (x 0 - a₁)) / (b₁ * b₂ * √(1 - ρ ^ 2)) := rfl

/-- Inverse LSC map lifted into the `ℝ² × {1}` hyperplane (`eq_warp_inverse`). -/
def lscInversePlane (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  planePoint (lscInverse a₁ a₂ b₁ b₂ ρ x)

/-- Left inverse identity: `lscInverse ... (lscForward ... x) = x`. -/
@[simp]
theorem lscInverse_lscForward (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    lscInverse a₁ a₂ b₁ b₂ ρ (lscForward a₁ a₂ b₁ b₂ ρ x) = x := by
  have hsqrt : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (one_sub_sq_pos_of_mem_Ioo hρ)).ne'
  ext i
  fin_cases i
  · change lscInverse a₁ a₂ b₁ b₂ ρ (lscForward a₁ a₂ b₁ b₂ ρ x) 0 = x 0
    rw [lscInverse_zero, lscForward_zero]
    field_simp [hb₁.ne']
    ring
  · change lscInverse a₁ a₂ b₁ b₂ ρ (lscForward a₁ a₂ b₁ b₂ ρ x) 1 = x 1
    rw [lscInverse_one, lscForward_zero, lscForward_one]
    field_simp [hb₁.ne', hb₂.ne', hsqrt]
    ring

/-- Right inverse identity: `lscForward ... (lscInverse ... x) = x`. -/
@[simp]
theorem lscForward_lscInverse (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    lscForward a₁ a₂ b₁ b₂ ρ (lscInverse a₁ a₂ b₁ b₂ ρ x) = x := by
  have hsqrt : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (one_sub_sq_pos_of_mem_Ioo hρ)).ne'
  ext i
  fin_cases i
  · change lscForward a₁ a₂ b₁ b₂ ρ (lscInverse a₁ a₂ b₁ b₂ ρ x) 0 = x 0
    rw [lscForward_zero, lscInverse_zero]
    field_simp [hb₁.ne']
    ring
  · change lscForward a₁ a₂ b₁ b₂ ρ (lscInverse a₁ a₂ b₁ b₂ ρ x) 1 = x 1
    rw [lscForward_one, lscInverse_zero, lscInverse_one]
    field_simp [hb₁.ne', hb₂.ne', hsqrt]
    ring

/-- Standard parameter specialization: `lscForward 0 0 1 1 0 = id`. -/
@[simp]
theorem lscForward_std (x : EuclideanSpace ℝ (Fin 2)) :
    lscForward 0 0 1 1 0 x = x := by
  ext i
  fin_cases i <;> simp

/-- Standard parameter specialization: `lscInverse 0 0 1 1 0 = id`. -/
@[simp]
theorem lscInverse_std (x : EuclideanSpace ℝ (Fin 2)) :
    lscInverse 0 0 1 1 0 x = x := by
  ext i
  fin_cases i <;> simp

/-- Linear part of `lscForward` bundled as a continuous linear equivalence `ℝ² ≃L[ℝ] ℝ²`. -/
def lscLinearEquiv {b₁ b₂ ρ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := lscForward 0 0 b₁ b₂ ρ x
  invFun x := lscInverse 0 0 b₁ b₂ ρ x
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv x := lscInverse_lscForward 0 0 hb₁ hb₂ hρ x
  right_inv x := lscForward_lscInverse 0 0 hb₁ hb₂ hρ x
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const.mul (PiLp.continuous_apply 2 _ 0) |>.add continuous_const
    · exact (continuous_const.mul
        ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
          ((PiLp.continuous_apply 2 _ 1).mul continuous_const))).add continuous_const
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact ((PiLp.continuous_apply 2 _ 0).sub continuous_const).div_const _
    · exact (((continuous_const.mul ((PiLp.continuous_apply 2 _ 1).sub continuous_const)).sub
        (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).sub continuous_const)))).div_const _

/-- Evaluation of `lscLinearEquiv`. -/
@[simp, grind =]
theorem lscLinearEquiv_apply {b₁ b₂ ρ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    lscLinearEquiv hb₁ hb₂ hρ x = lscForward 0 0 b₁ b₂ ρ x := rfl

/-- Evaluation of `(lscLinearEquiv hb₁ hb₂ hρ).symm`. -/
@[simp, grind =]
theorem lscLinearEquiv_symm_apply {b₁ b₂ ρ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    (lscLinearEquiv hb₁ hb₂ hρ).symm x = lscInverse 0 0 b₁ b₂ ρ x := rfl

/-- Relation between `lscForward` and `lscLinearEquiv`. -/
theorem lscForward_eq_lscLinearEquiv_add (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    lscForward a₁ a₂ b₁ b₂ ρ x = lscLinearEquiv hb₁ hb₂ hρ x + lscShift a₁ a₂ := by
  ext i
  fin_cases i <;> simp

/-- Relation between `lscInverse` and `(lscLinearEquiv ...).symm`. -/
theorem lscInverse_eq_lscLinearEquiv_symm_sub (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    lscInverse a₁ a₂ b₁ b₂ ρ x = (lscLinearEquiv hb₁ hb₂ hρ).symm (x - lscShift a₁ a₂) := by
  ext i
  fin_cases i <;> simp

/-- Continuous affine equivalence bundling `lscForward` and `lscInverse`. -/
def lscForwardContinuousAffineEquiv (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    EuclideanSpace ℝ (Fin 2) ≃ᴬ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (lscLinearEquiv hb₁ hb₂ hρ).toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (lscShift a₁ a₂))

/-- Affine equivalence bundling `lscForward` and `lscInverse`. -/
def lscForwardAffineEquiv (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (lscForwardContinuousAffineEquiv a₁ a₂ hb₁ hb₂ hρ).toAffineEquiv

/-- Measurable equivalence bundling `lscForward` and `lscInverse`. -/
def lscForwardMeasEquiv (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (lscForwardContinuousAffineEquiv a₁ a₂ hb₁ hb₂ hρ).toHomeomorph.toMeasurableEquiv

/-- Evaluation of `lscForwardContinuousAffineEquiv`. -/
@[simp, grind =]
theorem coe_lscForwardContinuousAffineEquiv (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    ⇑(lscForwardContinuousAffineEquiv a₁ a₂ hb₁ hb₂ hρ) = lscForward a₁ a₂ b₁ b₂ ρ := by
  funext x
  change lscShift a₁ a₂ +ᵥ (lscLinearEquiv hb₁ hb₂ hρ) x = lscForward a₁ a₂ b₁ b₂ ρ x
  rw [vadd_eq_add, add_comm, ← lscForward_eq_lscLinearEquiv_add a₁ a₂ hb₁ hb₂ hρ x]

/-- Evaluation of `(lscForwardContinuousAffineEquiv ...).symm`. -/
@[simp, grind =]
theorem coe_symm_lscForwardContinuousAffineEquiv (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    ⇑(lscForwardContinuousAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm = lscInverse a₁ a₂ b₁ b₂ ρ := by
  funext x
  have hL : (lscForwardContinuousAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm x =
      (lscLinearEquiv hb₁ hb₂ hρ).symm (-lscShift a₁ a₂ + x) := rfl
  rw [hL, show -lscShift a₁ a₂ + x = x - lscShift a₁ a₂ by abel,
    ← lscInverse_eq_lscLinearEquiv_symm_sub]

/-- Evaluation of `lscForwardAffineEquiv`. -/
@[simp, grind =]
theorem coe_lscForwardAffineEquiv (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    ⇑(lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ) = lscForward a₁ a₂ b₁ b₂ ρ :=
  coe_lscForwardContinuousAffineEquiv a₁ a₂ hb₁ hb₂ hρ

/-- Evaluation of `(lscForwardAffineEquiv ...).symm`. -/
@[simp, grind =]
theorem coe_symm_lscForwardAffineEquiv (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    ⇑(lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm = lscInverse a₁ a₂ b₁ b₂ ρ :=
  coe_symm_lscForwardContinuousAffineEquiv a₁ a₂ hb₁ hb₂ hρ

/-- Evaluation of `lscForwardMeasEquiv`. -/
@[simp, grind =]
theorem coe_lscForwardMeasEquiv (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    ⇑(lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ) = lscForward a₁ a₂ b₁ b₂ ρ :=
  coe_lscForwardContinuousAffineEquiv a₁ a₂ hb₁ hb₂ hρ

/-- Evaluation of `(lscForwardMeasEquiv ...).symm`. -/
@[simp, grind =]
theorem coe_symm_lscForwardMeasEquiv (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    ⇑(lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ).symm = lscInverse a₁ a₂ b₁ b₂ ρ :=
  coe_symm_lscForwardContinuousAffineEquiv a₁ a₂ hb₁ hb₂ hρ

/-- Measurability of `lscForward`. -/
@[fun_prop]
theorem measurable_lscForward (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    Measurable (lscForward a₁ a₂ b₁ b₂ ρ) :=
  (coe_lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ) ▸
    (lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ).measurable

/-- Measurability of `lscInverse`. -/
@[fun_prop]
theorem measurable_lscInverse (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    Measurable (lscInverse a₁ a₂ b₁ b₂ ρ) :=
  (coe_symm_lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ) ▸
    (lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ).symm.measurable

end LSCMaps

section LSCJacobian

/-- Determinant of `lscLinearEquiv` equals `b₁ * b₂ * √(1 - ρ²)`. -/
theorem det_lscLinearEquiv {b₁ b₂ ρ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    LinearMap.det ((lscLinearEquiv hb₁ hb₂ hρ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2))) = lscDet b₁ b₂ ρ := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (lscLinearEquiv hb₁ hb₂ hρ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
  rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_two]
  have hb0 : b 0 = EuclideanSpace.single 0 1 := by
    simp [b, OrthonormalBasis.coe_toBasis]
  have hb1 : b 1 = EuclideanSpace.single 1 1 := by
    simp [b, OrthonormalBasis.coe_toBasis]
  have hcol0 : L (b 0) = lscForward 0 0 b₁ b₂ ρ (EuclideanSpace.single 0 1) := by
    rw [hb0]; rfl
  have hcol1 : L (b 1) = lscForward 0 0 b₁ b₂ ρ (EuclideanSpace.single 1 1) := by
    rw [hb1]; rfl
  have hrepr : ∀ (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), b.repr v i = v i := fun v i ↦ by
    simp [b, OrthonormalBasis.coe_toBasis_repr_apply]
  have h00 : LinearMap.toMatrix b b L 0 0 = b₁ := by
    rw [LinearMap.toMatrix_apply, hcol0, hrepr]
    simp [EuclideanSpace.single]
  have h10 : LinearMap.toMatrix b b L 1 0 = b₂ * ρ := by
    rw [LinearMap.toMatrix_apply, hcol0, hrepr]
    simp [EuclideanSpace.single]
  have h01 : LinearMap.toMatrix b b L 0 1 = 0 := by
    rw [LinearMap.toMatrix_apply, hcol1, hrepr]
    simp [EuclideanSpace.single]
  have h11 : LinearMap.toMatrix b b L 1 1 = b₂ * √(1 - ρ ^ 2) := by
    rw [LinearMap.toMatrix_apply, hcol1, hrepr]
    simp [EuclideanSpace.single]
  rw [h00, h10, h01, h11, lscDet_def]
  ring

/-- Fréchet derivative of `lscForward` at any point is `lscLinearEquiv`. -/
theorem hasFDerivAt_lscForward (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (lscForward a₁ a₂ b₁ b₂ ρ)
      (lscLinearEquiv hb₁ hb₂ hρ).toContinuousLinearMap x := by
  have hfn : lscForward a₁ a₂ b₁ b₂ ρ =
      fun y ↦ (lscLinearEquiv hb₁ hb₂ hρ).toContinuousLinearMap y + lscShift a₁ a₂ :=
    funext (lscForward_eq_lscLinearEquiv_add a₁ a₂ hb₁ hb₂ hρ)
  rw [hfn]
  exact ((lscLinearEquiv hb₁ hb₂ hρ).toContinuousLinearMap.hasFDerivAt (x := x)).add_const
    (lscShift a₁ a₂)

/-- Fréchet derivative of `lscInverse` at any point is `(lscLinearEquiv ...).symm`. -/
theorem hasFDerivAt_lscInverse (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (lscInverse a₁ a₂ b₁ b₂ ρ)
      (lscLinearEquiv hb₁ hb₂ hρ).symm.toContinuousLinearMap x := by
  have hfn : lscInverse a₁ a₂ b₁ b₂ ρ =
      fun y ↦ (lscLinearEquiv hb₁ hb₂ hρ).symm.toContinuousLinearMap y -
        (lscLinearEquiv hb₁ hb₂ hρ).symm (lscShift a₁ a₂) := by
    ext y
    rw [lscInverse_eq_lscLinearEquiv_symm_sub a₁ a₂ hb₁ hb₂ hρ y, map_sub]
    rfl
  rw [hfn]
  exact ((lscLinearEquiv hb₁ hb₂ hρ).symm.toContinuousLinearMap.hasFDerivAt
    (x := x)).sub_const _

/-- `fderiv` of `lscForward`. -/
@[simp]
theorem fderiv_lscForward (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (lscForward a₁ a₂ b₁ b₂ ρ) x =
      (lscLinearEquiv hb₁ hb₂ hρ).toContinuousLinearMap :=
  (hasFDerivAt_lscForward a₁ a₂ hb₁ hb₂ hρ x).fderiv

/-- `fderiv` of `lscInverse`. -/
@[simp]
theorem fderiv_lscInverse (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (lscInverse a₁ a₂ b₁ b₂ ρ) x =
      (lscLinearEquiv hb₁ hb₂ hρ).symm.toContinuousLinearMap :=
  (hasFDerivAt_lscInverse a₁ a₂ hb₁ hb₂ hρ x).fderiv

/-- **Forward LSC Jacobian**: `‖dg_ℰ/dx‖ = b₁ * b₂ * √(1 - ρ²)`. -/
theorem normDet_fderiv_lscForward (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ (lscForward a₁ a₂ b₁ b₂ ρ) x).normDet = b₁ * b₂ * √(1 - ρ ^ 2) := by
  rw [fderiv_lscForward a₁ a₂ hb₁ hb₂ hρ x]
  change ((lscLinearEquiv hb₁ hb₂ hρ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 2))).normDet = b₁ * b₂ * √(1 - ρ ^ 2)
  rw [LinearMap.normDet_eq_abs_det, det_lscLinearEquiv hb₁ hb₂ hρ,
    abs_of_pos (lscDet_pos hb₁ hb₂ hρ), lscDet_def]

/-- **Section 4 Jacobian (`eq_jacobian`)**: `‖dg_ℰ⁻¹/dx‖ = (b₁ * b₂ * √(1 - ρ²))⁻¹`. -/
theorem eq_jacobian (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ (lscInverse a₁ a₂ b₁ b₂ ρ) x).normDet = (b₁ * b₂ * √(1 - ρ ^ 2))⁻¹ := by
  rw [fderiv_lscInverse a₁ a₂ hb₁ hb₂ hρ x]
  change (((lscLinearEquiv hb₁ hb₂ hρ).toLinearEquiv.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 2))).normDet = (b₁ * b₂ * √(1 - ρ ^ 2))⁻¹
  rw [LinearMap.normDet_eq_abs_det, LinearEquiv.det_coe_symm,
    det_lscLinearEquiv hb₁ hb₂ hρ, abs_inv, abs_of_pos (lscDet_pos hb₁ hb₂ hρ), lscDet_def]

end LSCJacobian

section EllipticalDensity

/-- Elliptical quadratic form `z(x₁, x₂)` from Section 4 closed-form density. -/
def ellipticQuadForm (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 - a₁) ^ 2 / b₁ ^ 2 + (x 1 - a₂) ^ 2 / b₂ ^ 2 -
    2 * ρ * (x 0 - a₁) * (x 1 - a₂) / (b₁ * b₂)

/-- Definitional unfolding of `ellipticQuadForm`. -/
theorem ellipticQuadForm_def (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ellipticQuadForm a₁ a₂ b₁ b₂ ρ x =
      (x 0 - a₁) ^ 2 / b₁ ^ 2 + (x 1 - a₂) ^ 2 / b₂ ^ 2 -
        2 * ρ * (x 0 - a₁) * (x 1 - a₂) / (b₁ * b₂) := rfl

/-- The elliptical bivariate Cauchy probability density `f(x; a₁, a₂, b₁, b₂, ρ)` (`eq_pdf`). -/
def cauchyEllipticPDF (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  cauchyStdPDF (lscInverse a₁ a₂ b₁ b₂ ρ x) * (b₁ * b₂ * √(1 - ρ ^ 2))⁻¹

/-- Definitional unfolding of `cauchyEllipticPDF`. -/
theorem cauchyEllipticPDF_def (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ x =
      cauchyStdPDF (lscInverse a₁ a₂ b₁ b₂ ρ x) * (b₁ * b₂ * √(1 - ρ ^ 2))⁻¹ := rfl

/-- Equation (`eq_pdf`) stated directly with the geometric Jacobian `‖dg_ℰ⁻¹/dx‖`. -/
theorem eq_pdf (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ x =
      cauchyStdPDF (lscInverse a₁ a₂ b₁ b₂ ρ x) *
        (fderiv ℝ (lscInverse a₁ a₂ b₁ b₂ ρ) x).normDet := by
  rw [cauchyEllipticPDF_def, eq_jacobian a₁ a₂ hb₁ hb₂ hρ x]

/-- Squared Euclidean norm of `lscInverse` equals `ellipticQuadForm / (1 - ρ²)`. -/
theorem norm_sq_lscInverse (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    lscInverse a₁ a₂ b₁ b₂ ρ x 0 ^ 2 + lscInverse a₁ a₂ b₁ b₂ ρ x 1 ^ 2 =
      ellipticQuadForm a₁ a₂ b₁ b₂ ρ x / (1 - ρ ^ 2) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_mem_Ioo hρ
  have hsqrt : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1ρ).ne'
  simp only [lscInverse_zero, lscInverse_one, ellipticQuadForm_def]
  rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt h1ρ.le]
  field_simp [hb₁.ne', hb₂.ne', h1ρ.ne']
  ring

/-- **Section 4 closed-form density equivalence**:
`f(x; a₁, a₂, b₁, b₂, ρ) = (2π b₁ b₂ √(1 - ρ²))⁻¹ * (1 + z / (1 - ρ²))^(-3/2)`. -/
theorem cauchyEllipticPDF_closedForm (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ x =
      (2 * Real.pi * b₁ * b₂ * √(1 - ρ ^ 2))⁻¹ *
        (1 + ellipticQuadForm a₁ a₂ b₁ b₂ ρ x / (1 - ρ ^ 2)) ^ (-(3 : ℝ) / 2) := by
  rw [cauchyEllipticPDF_def, eq_pdf_std, norm_sq_lscInverse a₁ a₂ hb₁ hb₂ hρ x]
  ring_nf

/-- Standard parameter specialization (`a₁ = a₂ = 0`, `b₁ = b₂ = 1`, `ρ = 0`) recovers
`cauchyStdPDF`. -/
@[simp]
theorem cauchyEllipticPDF_std (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyEllipticPDF 0 0 1 1 0 x = cauchyStdPDF x := by
  simp [cauchyEllipticPDF_def]

/-- Positivity of `cauchyEllipticPDF`. -/
theorem cauchyEllipticPDF_pos (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ x :=
  mul_pos (cauchyStdPDF_pos _) (inv_pos.mpr (lscDet_pos hb₁ hb₂ hρ))

/-- Nonnegativity of `cauchyEllipticPDF`. -/
theorem cauchyEllipticPDF_nonneg (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ x :=
  (cauchyEllipticPDF_pos a₁ a₂ hb₁ hb₂ hρ x).le

/-- Measurability of `cauchyEllipticPDF`. -/
@[fun_prop]
theorem measurable_cauchyEllipticPDF (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    Measurable (cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ) :=
  (measurable_cauchyStdPDF.comp (measurable_lscInverse a₁ a₂ hb₁ hb₂ hρ)).mul_const _

end EllipticalDensity

section EllipticalMeasureAndIntegration

/-- The elliptical bivariate Cauchy measure on `ℝ²`. -/
def cauchyEllipticMeasure (a₁ a₂ b₁ b₂ ρ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ x)

/-- Definitional unfolding of `cauchyEllipticMeasure`. -/
theorem cauchyEllipticMeasure_def (a₁ a₂ b₁ b₂ ρ : ℝ) :
    cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ =
      volume.withDensity fun x ↦ ENNReal.ofReal (cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ x) := rfl

/-- Standard parameter specialization recovers `cauchyStdMeasure`. -/
@[simp]
theorem cauchyEllipticMeasure_std :
    cauchyEllipticMeasure 0 0 1 1 0 = cauchyStdMeasure := by
  simp [cauchyEllipticMeasure_def, cauchyStdMeasure_def, cauchyNDMeasure_def, cauchyStdPDF_def]

/-- Lebesgue measure pushforward under `lscForwardMeasEquiv` scales by `(b₁ * b₂ * √(1 - ρ²))⁻¹`. -/
theorem map_lscForwardMeasEquiv_volume (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    Measure.map (lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ) volume =
      ENNReal.ofReal (lscDet b₁ b₂ ρ)⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  let L := lscLinearEquiv hb₁ hb₂ hρ
  ext s hs
  rw [(lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ).map_apply, _root_.smul_apply, smul_eq_mul]
  have hpre : (lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ) ⁻¹' s =
      L ⁻¹' ((fun y ↦ y + lscShift a₁ a₂) ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, coe_lscForwardMeasEquiv]
    rw [lscForward_eq_lscLinearEquiv_add a₁ a₂ hb₁ hb₂ hρ]
  rw [hpre, Measure.addHaar_preimage_continuousLinearEquiv,
    measure_preimage_add_right volume (lscShift a₁ a₂) s]
  change ENNReal.ofReal |LinearMap.det (((lscLinearEquiv hb₁ hb₂ hρ).toLinearEquiv.symm :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))| * volume s =
    ENNReal.ofReal (lscDet b₁ b₂ ρ)⁻¹ * volume s
  rw [LinearEquiv.det_coe_symm, det_lscLinearEquiv hb₁ hb₂ hρ,
    abs_inv, abs_of_pos (lscDet_pos hb₁ hb₂ hρ)]

/-- **Pushforward invariance of the elliptical Cauchy law**: `g_ℰ` maps `cauchyStdMeasure` to
`cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ`. -/
theorem map_lscForward_cauchyStdMeasure (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    Measure.map (lscForward a₁ a₂ b₁ b₂ ρ) cauchyStdMeasure =
      cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ := by
  let e := lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ
  have he_eq : lscForward a₁ a₂ b₁ b₂ ρ = ⇑e :=
    (coe_lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ).symm
  rw [he_eq]
  ext s hs
  rw [e.map_apply, cauchyStdMeasure_def, cauchyNDMeasure_def,
    withDensity_apply _ (e.measurable hs), cauchyEllipticMeasure_def, withDensity_apply _ hs]
  have hind : ∫⁻ x in e ⁻¹' s, ENNReal.ofReal (cauchyNDPDF 2 x) =
      ∫⁻ x, s.indicator (fun y ↦ ENNReal.ofReal (cauchyStdPDF (e.symm y))) (e x) := by
    rw [← lintegral_indicator (e.measurable hs)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : e x ∈ s <;> simp [hx, cauchyStdPDF_def]
  have hm : Measurable fun y ↦ ENNReal.ofReal (cauchyStdPDF (e.symm y)) :=
    (measurable_cauchyStdPDF.comp e.symm.measurable).ennreal_ofReal
  rw [hind, ← lintegral_map_equiv _ e, map_lscForwardMeasEquiv_volume a₁ a₂ hb₁ hb₂ hρ,
    lintegral_smul_measure, smul_eq_mul, lintegral_indicator hs, ← lintegral_const_mul _ hm]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (lscDet_pos hb₁ hb₂ hρ).le), mul_comm,
    cauchyEllipticPDF_def, lscDet_def, coe_symm_lscForwardMeasEquiv]

/-- Pulling back `cauchyEllipticMeasure` along `lscInverse` recovers `cauchyStdMeasure`. -/
theorem map_lscInverse_cauchyEllipticMeasure (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    Measure.map (lscInverse a₁ a₂ b₁ b₂ ρ) (cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ) =
      cauchyStdMeasure := by
  rw [← map_lscForward_cauchyStdMeasure a₁ a₂ hb₁ hb₂ hρ,
    Measure.map_map (measurable_lscInverse a₁ a₂ hb₁ hb₂ hρ)
      (measurable_lscForward a₁ a₂ hb₁ hb₂ hρ)]
  have hcomp : lscInverse a₁ a₂ b₁ b₂ ρ ∘ lscForward a₁ a₂ b₁ b₂ ρ = id :=
    funext (lscInverse_lscForward a₁ a₂ hb₁ hb₂ hρ)
  rw [hcomp, Measure.map_id]

/-- `cauchyEllipticMeasure` is a probability measure on `ℝ²`. -/
theorem isProbabilityMeasure_cauchyEllipticMeasure (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    IsProbabilityMeasure (cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ) := by
  constructor
  have h1 := congrArg (fun ν ↦ ν Set.univ)
    (map_lscForward_cauchyStdMeasure a₁ a₂ hb₁ hb₂ hρ)
  rw [Measure.map_apply (measurable_lscForward a₁ a₂ hb₁ hb₂ hρ) MeasurableSet.univ,
    Set.preimage_univ, measure_univ] at h1
  exact h1.symm

/-- `cauchyEllipticPDF` is Lebesgue integrable on `ℝ²`. -/
theorem integrable_cauchyEllipticPDF (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    Integrable (cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ) volume := by
  refine ⟨(measurable_cauchyEllipticPDF a₁ a₂ hb₁ hb₂ hρ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (cauchyEllipticPDF_nonneg a₁ a₂ hb₁ hb₂ hρ))]
  have hprob := isProbabilityMeasure_cauchyEllipticMeasure a₁ a₂ hb₁ hb₂ hρ
  have h1 : (cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ) Set.univ = 1 := @measure_univ _ _ _ hprob
  rw [cauchyEllipticMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h1
  rw [h1]
  exact ENNReal.one_lt_top

/-- Conditioning `cauchyStdMeasure` on `D_std = g_ℰ⁻¹(D)` and mapping by `g_ℰ` produces
`cauchyEllipticMeasure` conditioned on `D`. -/
theorem map_lscForward_cond_lscInverse_image (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : MeasurableSet D) :
    Measure.map (lscForward a₁ a₂ b₁ b₂ ρ)
        (cauchyStdMeasure[|lscInverse a₁ a₂ b₁ b₂ ρ '' D]) =
      (cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ)[|D] := by
  let e := lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ
  have hfwd : lscForward a₁ a₂ b₁ b₂ ρ = ⇑e := (coe_lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ).symm
  have hinv_img : lscInverse a₁ a₂ b₁ b₂ ρ '' D = e ⁻¹' D := by
    rw [← coe_symm_lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ]
    exact e.image_symm_eq_preimage D
  have hD_std : MeasurableSet (e ⁻¹' D) := e.measurable hD
  rw [hfwd, hinv_img, ← map_lscForward_cauchyStdMeasure a₁ a₂ hb₁ hb₂ hρ, hfwd]
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ e.measurable.aemeasurable,
    e.measurableEmbedding.restrict_map, ← e.map_apply D]

/-- **Section 4 Variate Simulation (full plane)**: generating a standard spherical uniform variate
on `S²` (or upper hemisphere), projecting via `g_⊥`, and warping by `g_ℰ` simulates
`cauchyEllipticMeasure`. -/
theorem cauchyElliptic_simulation_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {W : Ω → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hW : HasLaw W (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) P) :
    HasLaw (fun ω ↦ lscForward a₁ a₂ b₁ b₂ ρ (gnomonic (W ω)))
      (cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ) P :=
  (⟨(measurable_lscForward a₁ a₂ hb₁ hb₂ hρ).aemeasurable,
    map_lscForward_cauchyStdMeasure a₁ a₂ hb₁ hb₂ hρ⟩ :
      HasLaw (lscForward a₁ a₂ b₁ b₂ ρ) (cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ) _).fun_comp
    (cauchyStd_simulation_hasLaw hW)

/-- **Section 4 Variate Simulation (truncated domain)**: uniformly sampling
`Ω = g_⊥⁻¹(g_ℰ⁻¹(D))`, projecting via `g_⊥`, and warping via `g_ℰ` simulates
`cauchyEllipticMeasure` conditioned on `D`. -/
theorem cauchyElliptic_truncated_simulation_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : MeasurableSet D)
    {W : Ω → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hW : HasLaw W
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))[|gnomonicInv ''
        (lscInverse a₁ a₂ b₁ b₂ ρ '' D)]) P) :
    HasLaw (fun ω ↦ lscForward a₁ a₂ b₁ b₂ ρ (gnomonic (W ω)))
      ((cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ)[|D]) P := by
  have hD_std : MeasurableSet (lscInverse a₁ a₂ b₁ b₂ ρ '' D) :=
    ((coe_symm_lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ) ▸
      (lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ).symm.measurableEmbedding.measurableSet_image).mpr hD
  have hstd := cauchyStd_truncated_simulation_hasLaw hD_std hW
  exact (⟨(measurable_lscForward a₁ a₂ hb₁ hb₂ hρ).aemeasurable,
    map_lscForward_cond_lscInverse_image a₁ a₂ hb₁ hb₂ hρ hD⟩ :
      HasLaw (lscForward a₁ a₂ b₁ b₂ ρ) ((cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ)[|D]) _).fun_comp
    hstd

/-- **Section 4 Bounded Integration (`eq_integral_elliptical`)**: for any measurable domain
`D ⊆ ℝ²`, letting `D_std = g_ℰ⁻¹(D)` and `Ω = g_⊥⁻¹(D_std)`:
`∫ y in D, f(y; a₁, a₂, b₁, b₂, ρ) dy = ∫ x in D_std, f_std(x) dx = ∫ ω in Ω, (2π)⁻¹ dω =
(2π)⁻¹ * solid_angle(Ω)`. -/
theorem eq_integral_elliptical (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : MeasurableSet D) :
    let Dstd := lscInverse a₁ a₂ b₁ b₂ ρ '' D
    let Ω := gnomonicInv (d := 2) '' Dstd
    ∫ y in D, cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y = ∫ x in Dstd, cauchyStdPDF x ∧
    ∫ y in D, cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y =
      ∫ _ in Ω, (2 * Real.pi)⁻¹ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ∧
    ∫ y in D, cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y =
      (2 * Real.pi)⁻¹ * ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Ω).toReal := by
  intro Dstd Ω
  let e := lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ
  have hDstd : MeasurableSet Dstd :=
    ((coe_symm_lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ) ▸
      e.symm.measurableEmbedding.measurableSet_image).mpr hD
  have hpre : e ⁻¹' D = Dstd := by
    dsimp only [Dstd]
    rw [← coe_symm_lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ]
    exact (e.image_symm_eq_preimage D).symm
  have hI : ∫ y in D, cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y = ∫ x in Dstd, cauchyStdPDF x := by
    have h1 : (cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ).real D =
        cauchyStdMeasure.real Dstd := by
      have hfwd : lscForward a₁ a₂ b₁ b₂ ρ = ⇑e :=
        (coe_lscForwardMeasEquiv a₁ a₂ hb₁ hb₂ hρ).symm
      rw [← map_lscForward_cauchyStdMeasure a₁ a₂ hb₁ hb₂ hρ,
        Measure.real_def, Measure.real_def,
        Measure.map_apply (measurable_lscForward a₁ a₂ hb₁ hb₂ hρ) hD, hfwd, hpre]
    have hL_ofReal : ENNReal.ofReal (∫ y in D, cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y) =
        (cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ) D := by
      rw [cauchyEllipticMeasure_def, withDensity_apply _ hD]
      exact ofReal_integral_eq_lintegral_ofReal
        (integrable_cauchyEllipticPDF a₁ a₂ hb₁ hb₂ hρ).integrableOn
        (Filter.Eventually.of_forall fun y ↦ cauchyEllipticPDF_nonneg a₁ a₂ hb₁ hb₂ hρ y)
    have hL : (cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ).real D =
        ∫ y in D, cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y := by
      rw [Measure.real_def, ← hL_ofReal,
        ENNReal.toReal_ofReal (setIntegral_nonneg hD fun y _ ↦
          cauchyEllipticPDF_nonneg a₁ a₂ hb₁ hb₂ hρ y)]
    have hR_ofReal : ENNReal.ofReal (∫ x in Dstd, cauchyStdPDF x) =
        cauchyStdMeasure Dstd := by
      rw [cauchyStdMeasure_def, cauchyNDMeasure_def, withDensity_apply _ hDstd]
      simpa only [cauchyStdPDF_def] using ofReal_integral_eq_lintegral_ofReal
        (integrable_cauchyNDPDF 2).integrableOn
        (Filter.Eventually.of_forall fun x ↦ cauchyNDPDF_nonneg 2 x)
    have hR : cauchyStdMeasure.real Dstd = ∫ x in Dstd, cauchyStdPDF x := by
      rw [Measure.real_def, ← hR_ofReal,
        ENNReal.toReal_ofReal (setIntegral_nonneg hDstd fun x _ ↦ cauchyStdPDF_nonneg x)]
    rw [← hL, ← hR, h1]
  have hstd := eq_integral_std_result hDstd
  exact ⟨hI, hI.trans hstd.1, hI.trans hstd.2⟩

end EllipticalMeasureAndIntegration

end

end Papers.arxiv_1909_07605

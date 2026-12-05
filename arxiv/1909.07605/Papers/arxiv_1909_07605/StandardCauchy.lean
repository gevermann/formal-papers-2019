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

public import PaperLib.Geometry.Sphere.Girard
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_1909_07605.SurfaceJacobian
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Standard Projective-Cauchy Distribution, Simulation, and Bounded Integration

This module formalizes the projective construction, density normalization, variate simulation,
and bounded integration results for the $d$-dimensional and standard bivariate projective-Cauchy
distributions:

* `Papers.arxiv_1909_07605.cauchyNDConstant`, `Papers.arxiv_1909_07605.cauchyNDPDF`,
  `Papers.arxiv_1909_07605.cauchyStdPDF`: the $d$-dimensional projective-Cauchy normalization
  $\Gamma(\alpha)/\pi^\alpha$ ($\alpha = (d+1)/2$, Eq. (2)) and its $d = 2$ specialization
  $f_\mathrm{std}(x) = (2\pi)^{-1}(x_1^2 + x_2^2 + 1)^{-3/2}$ (Eq. (3)).
* `Papers.arxiv_1909_07605.eq_main_result`: exact identification of the standard bivariate
  projective-Cauchy density with $(2\pi)^{-1} \|dg_\perp^{-1}/dx\|$ (Eq. (5)), and its
  arbitrary-dimension analogue.
* `Papers.arxiv_1909_07605.cauchyNDMeasure`, `Papers.arxiv_1909_07605.cauchyStdMeasure`,
  `Papers.arxiv_1909_07605.map_gnomonicInv_cauchyNDMeasure`,
  `Papers.arxiv_1909_07605.map_gnomonic_uniformSphereMeasure`: proof that `cauchyNDMeasure d` is
  a probability measure whose pushforward under `gnomonicInv` is the uniform measure conditioned on
  `openUpperHemisphere d`, and whose pullback under `gnomonic` recovers `cauchyNDMeasure d` from
  both the open upper hemisphere and the full sphere `S^d` (Footnote 1).
* `Papers.arxiv_1909_07605.cauchyStd_simulation_hasLaw`,
  `Papers.arxiv_1909_07605.cauchyStd_truncated_simulation_hasLaw`,
  `Papers.arxiv_1909_07605.eq_integral_std_result`: Section 3 simulation and bounded integration
  over arbitrary measurable domains $\mathbb{D} \subseteq \mathbb{R}^2$.

## Source correspondence

* Section 1 (Eqs. (2)–(3), Footnote 1): `cauchyNDPDF`,
  `cauchyNDPDF_eq_div`, `cauchyStdPDF`, `eq_pdf_std`, `map_gnomonic_uniformSphereMeasure`.
* Section 2 (Eq. (5)): `eq_main_result`, `cauchyNDPDF_eq_normDet`.
* Section 3 (Eqs. (9)–(10)): `cauchyStd_simulation_hasLaw`,
  `cauchyStd_truncated_simulation_hasLaw`, `eq_integral_std_result`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1909_07605

noncomputable section

open MeasureTheory Measure Metric ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

section DensityAndArea

/-- Normalization constant `Γ((d + 1) / 2) / π^((d + 1) / 2)` of the `d`-dimensional
projective-Cauchy distribution (`eq_pdf_nd`). -/
def cauchyNDConstant (d : ℕ) : ℝ :=
  Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)

/-- Definitional unfolding of `cauchyNDConstant`. -/
theorem cauchyNDConstant_def (d : ℕ) :
    cauchyNDConstant d = Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) := rfl

/-- `cauchyNDConstant d` is strictly positive for all `d : ℕ`. -/
theorem cauchyNDConstant_pos (d : ℕ) : 0 < cauchyNDConstant d := by
  rw [cauchyNDConstant_def]
  have hhalf : 0 < (((d : ℝ) + 1) / 2) := by positivity
  exact div_pos (Real.Gamma_pos_of_pos hhalf) (Real.rpow_pos_of_pos Real.pi_pos _)

/-- `cauchyNDConstant 1 = π⁻¹` in dimension `d = 1` (`fig_ctor_gnomonic_1d.tex`). -/
@[simp]
theorem cauchyNDConstant_one : cauchyNDConstant 1 = Real.pi⁻¹ := by
  simp only [cauchyNDConstant_def, Nat.cast_one]
  norm_num [Real.Gamma_one, Real.rpow_one]

/-- `cauchyNDConstant 2 = (2π)⁻¹` in dimension `d = 2` (`eq_pdf_std`). -/
@[simp]
theorem cauchyNDConstant_two : cauchyNDConstant 2 = (2 * Real.pi)⁻¹ := by
  rw [cauchyNDConstant_def]
  have hG : Real.Gamma ((((2 : ℕ) : ℝ) + 1) / 2) = √Real.pi / 2 := by
    rw [show ((((2 : ℕ) : ℝ) + 1) / 2) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hp : Real.pi ^ ((((2 : ℕ) : ℝ) + 1) / 2) = Real.pi * √Real.pi := by
    rw [show ((((2 : ℕ) : ℝ) + 1) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at hG hp ⊢
  rw [hG, hp]
  field_simp

/-- Surface area of `openUpperHemisphere d` in `EuclideanSpace ℝ (Fin (d + 1))` equals
`π^((d+1)/2) / Γ((d+1)/2) = (cauchyNDConstant d)⁻¹`. -/
theorem toSphere_volume_openUpperHemisphere (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere (openUpperHemisphere d) =
      ENNReal.ofReal (cauchyNDConstant d)⁻¹ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let μ := (volume : Measure E).toSphere
  have hhalf := congrArg ENNReal.toReal
    (InnerProductGeometry.two_mul_toSphere_volume_openHemisphere (northPole_ne_zero d))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, TauCeti.toSphere_volume_apply_univ,
    finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one,
    ENNReal.toReal_ofReal (by positivity)] at hhalf
  have hreal : (μ (openUpperHemisphere d)).toReal = (cauchyNDConstant d)⁻¹ := by
    dsimp only [μ]
    rw [mul_div_assoc] at hhalf
    rw [openUpperHemisphere_def, cauchyNDConstant_def, inv_div]
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (openUpperHemisphere d)), hreal]

/-- In dimension `d = 2`, `openUpperHemisphere 2` has surface area `2π`. -/
theorem toSphere_volume_openUpperHemisphere_two :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (openUpperHemisphere 2) =
      ENNReal.ofReal (2 * Real.pi) := by
  rw [toSphere_volume_openUpperHemisphere, cauchyNDConstant_two, inv_inv]

/-- For every `d : ℕ`, `openUpperHemisphere d` has uniform sphere measure `1 / 2`. -/
theorem uniformSphereMeasure_openUpperHemisphere_self (d : ℕ) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) (openUpperHemisphere d) = 2⁻¹ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let σ := uniformSphereMeasure E
  have h2 : (2 : ℝ≥0∞) * σ (openUpperHemisphere d) = 1 := by
    dsimp only [σ]
    calc (2 : ℝ≥0∞) * uniformSphereMeasure E (openUpperHemisphere d)
        = (2 : ℝ≥0∞) * (((volume : Measure E).toSphere Set.univ)⁻¹ *
            (volume : Measure E).toSphere (openUpperHemisphere d)) := by
          rw [uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul]
      _ = ((volume : Measure E).toSphere Set.univ)⁻¹ *
            (2 * (volume : Measure E).toSphere (openUpperHemisphere d)) := by ring
      _ = ((volume : Measure E).toSphere Set.univ)⁻¹ *
            (volume : Measure E).toSphere Set.univ := by
          rw [openUpperHemisphere_def,
            InnerProductGeometry.two_mul_toSphere_volume_openHemisphere (northPole_ne_zero d)]
      _ = 1 := ENNReal.inv_mul_cancel
            (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
            (measure_ne_top _ _)
  calc uniformSphereMeasure E (openUpperHemisphere d)
      = (2⁻¹ : ℝ≥0∞) * (2 * σ (openUpperHemisphere d)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ = 2⁻¹ := by rw [h2, mul_one]

/-- The `d`-dimensional projective-Cauchy density `p_std(x)` (`eq_pdf_nd`). -/
def cauchyNDPDF (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cauchyNDConstant d * gnomonicJacobian d x

/-- Definitional unfolding of `cauchyNDPDF`. -/
theorem cauchyNDPDF_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    cauchyNDPDF d x = cauchyNDConstant d * gnomonicJacobian d x := rfl

/-- Explicit `eq_pdf_nd` formula for `cauchyNDPDF d x` using coordinate sums and exponent
`α = (d + 1) / 2`. -/
theorem cauchyNDPDF_eq_div (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := ((d : ℝ) + 1) / 2
    cauchyNDPDF d x =
      (Real.Gamma α / Real.pi ^ α) * (1 / (∑ i : Fin d, x i ^ 2 + 1) ^ α) := by
  intro α
  have hsum : ∑ i : Fin d, x i ^ 2 = ‖x‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hpos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  rw [cauchyNDPDF_def, cauchyNDConstant_def, gnomonicJacobian_def, hsum,
    show -((d : ℝ) + 1) / 2 = -α by dsimp [α]; ring, Real.rpow_neg hpos.le, one_div]

/-- Positivity of `cauchyNDPDF d x`. -/
theorem cauchyNDPDF_pos (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 < cauchyNDPDF d x :=
  mul_pos (cauchyNDConstant_pos d) (gnomonicJacobian_pos x)

/-- Nonnegativity of `cauchyNDPDF d x`. -/
theorem cauchyNDPDF_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ cauchyNDPDF d x :=
  (cauchyNDPDF_pos d x).le

/-- Continuity of `cauchyNDPDF d`. -/
@[fun_prop]
theorem continuous_cauchyNDPDF (d : ℕ) : Continuous (cauchyNDPDF d) :=
  continuous_const.mul
    (((continuous_norm.pow 2).add continuous_const).rpow_const
      (fun x ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) zero_lt_one).ne'))

/-- Measurability of `cauchyNDPDF d`. -/
@[fun_prop]
theorem measurable_cauchyNDPDF (d : ℕ) : Measurable (cauchyNDPDF d) :=
  (continuous_cauchyNDPDF d).measurable

/-- Arbitrary-dimension Jacobian identity: `p_std(x)` equals the inverse hemisphere area times
`‖dg_⊥⁻¹/dx‖`. -/
theorem cauchyNDPDF_eq_normDet (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    cauchyNDPDF d x =
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
          (openUpperHemisphere d)).toReal⁻¹ *
        (fderiv ℝ (gnomonicInvVec (d := d)) x).normDet := by
  rw [toSphere_volume_openUpperHemisphere, ENNReal.toReal_ofReal (inv_nonneg.mpr
      (cauchyNDConstant_pos d).le), inv_inv, cauchyNDPDF_def, normDet_fderiv_gnomonicInvVec,
    gnomonicJacobian_def]

/-- The standard bivariate projective-Cauchy density `f_std(x₁, x₂)` (`eq_pdf_std`). -/
def cauchyStdPDF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  cauchyNDPDF 2 x

/-- Definitional unfolding of `cauchyStdPDF`. -/
theorem cauchyStdPDF_def (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyStdPDF x = cauchyNDPDF 2 x := rfl

/-- Explicit formula (`eq_pdf_std`): `f_std(x) = (2π)⁻¹ (x₁² + x₂² + 1)^(-3/2)`. -/
theorem eq_pdf_std (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyStdPDF x = (2 * Real.pi)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(3 : ℝ) / 2) := by
  rw [cauchyStdPDF_def, cauchyNDPDF_def, cauchyNDConstant_two, gnomonicJacobian_def,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, Nat.cast_ofNat]
  norm_num

/-- **Section 2 Main Result (`eq_main_result`)**: the standard bivariate projective-Cauchy
density equals `(2π)⁻¹` times the geometric surface Jacobian `‖dg_⊥⁻¹/dx‖`. -/
theorem eq_main_result (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyStdPDF x = (2 * Real.pi)⁻¹ * (fderiv ℝ (gnomonicInvVec (d := 2)) x).normDet := by
  rw [eq_pdf_std, eq_jacobian_2d]

/-- Positivity of `cauchyStdPDF x`. -/
theorem cauchyStdPDF_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < cauchyStdPDF x :=
  cauchyNDPDF_pos 2 x

/-- Nonnegativity of `cauchyStdPDF x`. -/
theorem cauchyStdPDF_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ cauchyStdPDF x :=
  (cauchyStdPDF_pos x).le

/-- Continuity of `cauchyStdPDF`. -/
@[fun_prop]
theorem continuous_cauchyStdPDF : Continuous cauchyStdPDF :=
  continuous_cauchyNDPDF 2

/-- Measurability of `cauchyStdPDF`. -/
@[fun_prop]
theorem measurable_cauchyStdPDF : Measurable cauchyStdPDF :=
  (continuous_cauchyStdPDF).measurable

end DensityAndArea

section ProbabilityMeasureAndProjection

/-- The `d`-dimensional standard projective-Cauchy probability measure on `ℝ^d`. -/
def cauchyNDMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (cauchyNDPDF d x)

/-- The standard bivariate projective-Cauchy probability measure on `ℝ²`. -/
def cauchyStdMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  cauchyNDMeasure 2

/-- Definitional unfolding of `cauchyNDMeasure`. -/
theorem cauchyNDMeasure_def (d : ℕ) :
    cauchyNDMeasure d = volume.withDensity fun x ↦ ENNReal.ofReal (cauchyNDPDF d x) := rfl

/-- Definitional unfolding of `cauchyStdMeasure`. -/
theorem cauchyStdMeasure_def : cauchyStdMeasure = cauchyNDMeasure 2 := rfl

/-- Scaling factorization of `cauchyNDMeasure d` in terms of `gnomonicJacobian d`. -/
theorem cauchyNDMeasure_eq_smul_withDensity (d : ℕ) :
    cauchyNDMeasure d =
      ENNReal.ofReal (cauchyNDConstant d) •
        volume.withDensity fun x ↦ ENNReal.ofReal (gnomonicJacobian d x) := by
  ext s hs
  rw [cauchyNDMeasure_def, withDensity_apply _ hs, _root_.smul_apply, smul_eq_mul,
    withDensity_apply _ hs, ← lintegral_const_mul _ (measurable_gnomonicJacobian d).ennreal_ofReal]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [cauchyNDPDF_def, ENNReal.ofReal_mul (cauchyNDConstant_pos d).le]

/-- **Inverse gnomonic pushforward of `cauchyNDMeasure d`**: pushing forward `cauchyNDMeasure d`
along `gnomonicInv` yields `uniformSphereMeasure` on `ℝ^{d+1}` conditioned on
`openUpperHemisphere d`. -/
theorem map_gnomonicInv_cauchyNDMeasure (d : ℕ) :
    Measure.map (gnomonicInv (d := d)) (cauchyNDMeasure d) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))[|openUpperHemisphere d] := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let μ0 : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  have hc_pos : 0 < cauchyNDConstant d := cauchyNDConstant_pos d
  have hmap : Measure.map (gnomonicInv (d := d)) (cauchyNDMeasure d) =
      ENNReal.ofReal (cauchyNDConstant d) • μ0.restrict (openUpperHemisphere d) := by
    rw [cauchyNDMeasure_eq_smul_withDensity, Measure.map_smul,
      map_withDensity_normDet_gnomonicInv]
    exact (measurableEmbedding_gnomonicInv d).measurable.aemeasurable
  have hcond : (uniformSphereMeasure E)[|openUpperHemisphere d] =
      ENNReal.ofReal (cauchyNDConstant d) • μ0.restrict (openUpperHemisphere d) := by
    have huniv0 : μ0 Set.univ ≠ 0 := Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
    have hunivTop : μ0 Set.univ ≠ ∞ := measure_ne_top μ0 Set.univ
    have hH : μ0 (openUpperHemisphere d) = ENNReal.ofReal (cauchyNDConstant d)⁻¹ :=
      toSphere_volume_openUpperHemisphere d
    have hH_inv : (μ0 (openUpperHemisphere d))⁻¹ = ENNReal.ofReal (cauchyNDConstant d) := by
      rw [hH, ENNReal.ofReal_inv_of_pos hc_pos, inv_inv]
    have hinv_eq : ((μ0 Set.univ)⁻¹ * μ0 (openUpperHemisphere d))⁻¹ * (μ0 Set.univ)⁻¹ =
        ENNReal.ofReal (cauchyNDConstant d) := by
      have hunivInvTop : (μ0 Set.univ)⁻¹ ≠ ∞ :=
        (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr huniv0)).ne
      rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hunivTop)) (Or.inl hunivInvTop),
        inv_inv, mul_comm (μ0 Set.univ) _, mul_assoc,
        ENNReal.mul_inv_cancel huniv0 hunivTop, mul_one, hH_inv]
    rw [ProbabilityTheory.cond]
    dsimp only [μ0] at hinv_eq ⊢
    rw [uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul, Measure.restrict_smul,
      smul_smul, hinv_eq]
  exact hmap.trans hcond.symm

/-- `cauchyNDMeasure d` is a probability measure for every `d : ℕ`. -/
instance isProbabilityMeasure_cauchyNDMeasure (d : ℕ) :
    IsProbabilityMeasure (cauchyNDMeasure d) := by
  constructor
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hc : uniformSphereMeasure E (openUpperHemisphere d) ≠ 0 := by
    rw [uniformSphereMeasure_openUpperHemisphere_self]
    norm_num
  have hprob : IsProbabilityMeasure
      ((uniformSphereMeasure E)[|openUpperHemisphere d]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hc
  have h1 := congrArg (fun ν ↦ ν Set.univ) (map_gnomonicInv_cauchyNDMeasure d)
  rw [Measure.map_apply (measurableEmbedding_gnomonicInv d).measurable MeasurableSet.univ,
    Set.preimage_univ, @measure_univ _ _ _ hprob] at h1
  exact h1

/-- `cauchyStdMeasure` is a probability measure on `ℝ²`. -/
instance isProbabilityMeasure_cauchyStdMeasure : IsProbabilityMeasure cauchyStdMeasure :=
  isProbabilityMeasure_cauchyNDMeasure 2

/-- `cauchyNDPDF d` is Lebesgue integrable on `ℝ^d`. -/
theorem integrable_cauchyNDPDF (d : ℕ) : Integrable (cauchyNDPDF d) volume := by
  refine ⟨(measurable_cauchyNDPDF d).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (cauchyNDPDF_nonneg d))]
  have h1 : (cauchyNDMeasure d) Set.univ = 1 := measure_univ
  rw [cauchyNDMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [h1]
  exact ENNReal.one_lt_top

/-- `cauchyStdPDF` is Lebesgue integrable on `ℝ²`. -/
theorem integrable_cauchyStdPDF : Integrable cauchyStdPDF volume :=
  integrable_cauchyNDPDF 2

/-- Exact probability measure of any measurable set `D ⊆ ℝ^d` under `cauchyNDMeasure d`. -/
theorem cauchyNDMeasure_apply {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) :
    cauchyNDMeasure d D =
      ENNReal.ofReal (cauchyNDConstant d) *
        (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere (gnomonicInv '' D) := by
  rw [cauchyNDMeasure_eq_smul_withDensity, _root_.smul_apply, smul_eq_mul,
    withDensity_apply _ hD, toSphere_volume_image_gnomonicInv hD]

/-- Exact probability measure of any measurable set `D ⊆ ℝ²` under `cauchyStdMeasure`:
`cauchyStdMeasure D = (ENNReal.ofReal (2π))⁻¹ * toSphere (gnomonicInv '' D)`. -/
theorem cauchyStdMeasure_apply {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : MeasurableSet D) :
    cauchyStdMeasure D =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (gnomonicInv '' D) := by
  rw [cauchyStdMeasure_def, cauchyNDMeasure_apply hD, cauchyNDConstant_two,
    ENNReal.ofReal_inv_of_pos (by positivity)]

/-- **Hemisphere projection theorem**: applying `gnomonic` to `uniformSphereMeasure` conditioned on
`openUpperHemisphere d` yields `cauchyNDMeasure d`. -/
theorem map_gnomonic_cond_openUpperHemisphere (d : ℕ) :
    Measure.map (gnomonic (d := d))
        ((uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))[|openUpperHemisphere d]) =
      cauchyNDMeasure d := by
  rw [← map_gnomonicInv_cauchyNDMeasure d,
    Measure.map_map (measurable_gnomonic d) (measurableEmbedding_gnomonicInv d).measurable]
  have hcomp : gnomonic (d := d) ∘ gnomonicInv = id := funext gnomonic_gnomonicInv
  rw [hcomp, Measure.map_id]

/-- **Section 1 Footnote 1 (two-to-one sphere projection)**: applying `gnomonic` to the uniform
measure on the *full* unit sphere `S^d` distributes it identically according to `cauchyNDMeasure d`,
since `g_⊥(-ω) = g_⊥(ω)` and the equator has measure `0`. -/
theorem map_gnomonic_uniformSphereMeasure (d : ℕ) :
    Measure.map (gnomonic (d := d))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) =
      cauchyNDMeasure d := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let σ : Measure (sphere (0 : E) 1) := uniformSphereMeasure E
  let Hpos : Set (sphere (0 : E) 1) := openUpperHemisphere d
  let Hneg : Set (sphere (0 : E) 1) := openHemisphere (-northPole d)
  let Eqt : Set (sphere (0 : E) 1) := {ω : sphere (0 : E) 1 | ⟪(ω : E), northPole d⟫ = 0}
  have hHpos_meas : MeasurableSet Hpos := measurableSet_openUpperHemisphere d
  have hHneg_meas : MeasurableSet Hneg := (isOpen_openHemisphere (-northPole d)).measurableSet
  have hEqt_meas : MeasurableSet Eqt :=
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  have hEqt_zero : σ Eqt = 0 := by
    dsimp only [σ, Eqt]
    rw [uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul,
      InnerProductGeometry.toSphere_volume_greatCircle_eq_zero (northPole_ne_zero d), mul_zero]
  have hdisj_pn : Disjoint Hpos Hneg := by
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    dsimp only [Hpos, Hneg] at h1 h2
    rw [openUpperHemisphere_def, mem_openHemisphere] at h1
    rw [mem_openHemisphere, inner_neg_right] at h2
    linarith
  have hdisj_pne : Disjoint (Hpos ∪ Hneg) Eqt := by
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    dsimp only [Eqt] at h2
    rw [Set.mem_ofPred_eq] at h2
    rcases h1 with h1 | h1
    · dsimp only [Hpos] at h1
      rw [openUpperHemisphere_def, mem_openHemisphere] at h1
      linarith
    · dsimp only [Hneg] at h1
      rw [mem_openHemisphere, inner_neg_right] at h1
      linarith
  have huniv_eq : Hpos ∪ Hneg ∪ Eqt = Set.univ := by
    ext ω
    dsimp only [Hpos, Hneg, Eqt]
    simp only [Set.mem_union, Set.mem_univ, iff_true, openUpperHemisphere_def,
      mem_openHemisphere, inner_neg_right, Set.mem_ofPred_eq, neg_pos]
    rcases lt_trichotomy 0 ⟪(ω : E), northPole d⟫ with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  let negMap : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) fun x hx ↦ by simpa using hx
  have hneg_pres : Measure.map negMap σ = σ :=
    (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).map_uniformSphereMeasure
  have hneg_meas : Measurable negMap :=
    (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).continuous.measurable.subtype_map _
  ext T hT
  have hg_pre_meas : MeasurableSet (gnomonic (d := d) ⁻¹' T) := measurable_gnomonic d hT
  rw [Measure.map_apply (measurable_gnomonic d) hT]
  have hsplit : σ (gnomonic (d := d) ⁻¹' T) =
      σ (gnomonic (d := d) ⁻¹' T ∩ Hpos) + σ (gnomonic (d := d) ⁻¹' T ∩ Hneg) := by
    have hsplit' : σ (gnomonic (d := d) ⁻¹' T) =
        σ (gnomonic (d := d) ⁻¹' T ∩ (Hpos ∪ Hneg ∪ Eqt)) := by
      rw [huniv_eq, Set.inter_univ]
    rw [hsplit', Set.inter_union_distrib_left, Set.inter_union_distrib_left,
      measure_union (hdisj_pne.mono (Set.union_subset
        (Set.inter_subset_right.trans Set.subset_union_left)
        (Set.inter_subset_right.trans Set.subset_union_right)) Set.inter_subset_right)
        (hg_pre_meas.inter hEqt_meas),
      measure_mono_null Set.inter_subset_right hEqt_zero, add_zero,
      measure_union (hdisj_pn.mono Set.inter_subset_right Set.inter_subset_right)
        (hg_pre_meas.inter hHneg_meas)]
  have hsymm : σ (gnomonic (d := d) ⁻¹' T ∩ Hneg) = σ (gnomonic (d := d) ⁻¹' T ∩ Hpos) := by
    have hpre_neg : negMap ⁻¹' (gnomonic (d := d) ⁻¹' T ∩ Hpos) =
        gnomonic (d := d) ⁻¹' T ∩ Hneg := by
      ext ω
      have hnegω : negMap ω = -ω := rfl
      dsimp only [Hpos, Hneg, openUpperHemisphere_def]
      simp only [Set.mem_preimage, Set.mem_inter_iff, hnegω, mem_openHemisphere, coe_neg_sphere,
        inner_neg_left, inner_neg_right]
      rw [gnomonic_neg]
    rw [← hpre_neg, ← Measure.map_apply hneg_meas (hg_pre_meas.inter hHpos_meas), hneg_pres]
  have hcond_rel : σ (gnomonic (d := d) ⁻¹' T ∩ Hpos) =
      (2⁻¹ : ℝ≥0∞) * cauchyNDMeasure d T := by
    have hmul := ProbabilityTheory.cond_mul_eq_inter hHpos_meas (gnomonic (d := d) ⁻¹' T) σ
    rw [Set.inter_comm Hpos _, uniformSphereMeasure_openUpperHemisphere_self, mul_comm] at hmul
    rw [← hmul, ← Measure.map_apply (measurable_gnomonic d) hT,
      map_gnomonic_cond_openUpperHemisphere]
  rw [hsplit, hsymm, hcond_rel, ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero
    ENNReal.ofNat_ne_top, one_mul]

end ProbabilityMeasureAndProjection

section SimulationAndIntegration

/-- Conditioning `uniformSphereMeasure` on `gnomonicInv '' D` pushes forward under `gnomonic` to
`cauchyNDMeasure d` conditioned on `D`, for every measurable set `D ⊆ ℝ^d`. -/
theorem map_gnomonic_cond_image_gnomonicInv {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D) :
    Measure.map (gnomonic (d := d))
        ((uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))[|gnomonicInv '' D]) =
      (cauchyNDMeasure d)[|D] := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let σ : Measure (sphere (0 : E) 1) := uniformSphereMeasure E
  have hg := measurableEmbedding_gnomonicInv d
  have himg_meas : MeasurableSet (gnomonicInv (d := d) '' D) := hg.measurableSet_image.mpr hD
  have hsub : gnomonicInv (d := d) '' D ⊆ openUpperHemisphere d := by
    rintro _ ⟨x, _, rfl⟩
    exact gnomonicInv_mem_openUpperHemisphere x
  have hcond1 : σ[|gnomonicInv (d := d) '' D] =
      (σ[|openUpperHemisphere d])[|gnomonicInv (d := d) '' D] := by
    rw [ProbabilityTheory.cond_cond_eq_cond_inter (measurableSet_openUpperHemisphere d) himg_meas,
      Set.inter_eq_right.mpr hsub]
  have hcond2 : ((cauchyNDMeasure d).map (gnomonicInv (d := d)))[|gnomonicInv (d := d) '' D] =
      Measure.map (gnomonicInv (d := d)) ((cauchyNDMeasure d)[|D]) := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul,
      hg.restrict_map, preimage_gnomonicInv_image, hg.map_apply, preimage_gnomonicInv_image]
    exact hg.measurable.aemeasurable
  calc Measure.map (gnomonic (d := d)) (σ[|gnomonicInv '' D])
      = Measure.map (gnomonic (d := d))
          ((σ[|openUpperHemisphere d])[|gnomonicInv '' D]) := by rw [hcond1]
    _ = Measure.map (gnomonic (d := d))
          ((Measure.map (gnomonicInv (d := d)) (cauchyNDMeasure d))[|gnomonicInv '' D]) := by
        rw [map_gnomonicInv_cauchyNDMeasure]
    _ = Measure.map (gnomonic (d := d))
          (Measure.map (gnomonicInv (d := d)) ((cauchyNDMeasure d)[|D])) := by rw [hcond2]
    _ = (cauchyNDMeasure d)[|D] := by
        rw [Measure.map_map (measurable_gnomonic d) hg.measurable]
        exact (congrArg (fun f ↦ Measure.map f ((cauchyNDMeasure d)[|D]))
          (funext gnomonic_gnomonicInv)).trans Measure.map_id

/-- **Section 1 / Footnote 1 simulation law**: projecting a uniform random variate on `S^d` via
`gnomonic` yields a `cauchyNDMeasure d`-distributed random vector. -/
theorem cauchyND_simulation_hasLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hW : HasLaw W (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) P) :
    HasLaw (fun ω ↦ gnomonic (W ω)) (cauchyNDMeasure d) P :=
  (⟨(measurable_gnomonic d).aemeasurable, map_gnomonic_uniformSphereMeasure d⟩ :
    HasLaw (gnomonic (d := d)) (cauchyNDMeasure d) _).fun_comp hW

/-- **Bivariate simulation from the full 2-sphere or upper hemisphere**: projecting a uniform
random variate on `S²` via `gnomonic` distributes it as `cauchyStdMeasure`. -/
theorem cauchyStd_simulation_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hW : HasLaw W (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) P) :
    HasLaw (fun ω ↦ gnomonic (W ω)) cauchyStdMeasure P :=
  cauchyND_simulation_hasLaw hW

/-- **Section 3 Hemisphere Simulation**: projecting a uniform random variate on
`openUpperHemisphere 2` via `gnomonic` distributes it as `cauchyStdMeasure`. -/
theorem cauchyStd_hemisphere_simulation_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hW : HasLaw W ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))[|openUpperHemisphere 2]) P) :
    HasLaw (fun ω ↦ gnomonic (W ω)) cauchyStdMeasure P :=
  (⟨(measurable_gnomonic 2).aemeasurable, map_gnomonic_cond_openUpperHemisphere 2⟩ :
    HasLaw (gnomonic (d := 2)) cauchyStdMeasure _).fun_comp hW

/-- **Section 3 Variate Simulation (arbitrary dimension)**: uniformly sampling `Ω = g_⊥⁻¹(D)` and
projecting via `gnomonic` simulates `cauchyNDMeasure d` conditioned on `D`. -/
theorem cauchyND_truncated_simulation_hasLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D)
    {W : Ω → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hW : HasLaw W
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))[|gnomonicInv '' D]) P) :
    HasLaw (fun ω ↦ gnomonic (W ω)) ((cauchyNDMeasure d)[|D]) P :=
  (⟨(measurable_gnomonic d).aemeasurable, map_gnomonic_cond_image_gnomonicInv hD⟩ :
    HasLaw (gnomonic (d := d)) ((cauchyNDMeasure d)[|D]) _).fun_comp hW

/-- **Section 3 Variate Simulation (`d = 2`)**: uniformly sampling the subtended solid angle
`Ω = g_⊥⁻¹(D)` and projecting via `gnomonic` simulates `cauchyStdMeasure` conditioned on `D`. -/
theorem cauchyStd_truncated_simulation_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : MeasurableSet D)
    {W : Ω → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hW : HasLaw W ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))[|gnomonicInv '' D]) P) :
    HasLaw (fun ω ↦ gnomonic (W ω)) (cauchyStdMeasure[|D]) P :=
  cauchyND_truncated_simulation_hasLaw hD hW

/-- **Bounded Integration (`d`-dimensional)**: integrating `cauchyNDPDF d` over a measurable domain
`D ⊆ ℝ^d` equals the spherical integral of `cauchyNDConstant d` over `gnomonicInv '' D`, i.e.,
`cauchyNDConstant d * (toSphere (gnomonicInv '' D)).toReal`. -/
theorem integral_cauchyNDPDF_eq_toSphere_volume {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D) :
    ∫ x in D, cauchyNDPDF d x =
      ∫ _ in gnomonicInv (d := d) '' D, cauchyNDConstant d
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere ∧
    ∫ x in D, cauchyNDPDF d x =
      cauchyNDConstant d *
        ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
          (gnomonicInv (d := d) '' D)).toReal := by
  have h1 : ∫ _ in gnomonicInv (d := d) '' D, cauchyNDConstant d
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      ∫ x in D, cauchyNDPDF d x := by
    rw [setIntegral_image_gnomonicInv hD]
    refine setIntegral_congr_fun hD fun x _ ↦ ?_
    rw [smul_eq_mul, mul_comm, cauchyNDPDF_def]
  have h2 : ∫ _ in gnomonicInv (d := d) '' D, cauchyNDConstant d
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      cauchyNDConstant d *
        ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
          (gnomonicInv (d := d) '' D)).toReal := by
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
  exact ⟨h1.symm, h1.symm.trans h2⟩

/-- **Section 3 Bounded Integration (`eq_integral_std` and `eq_integral_std_result`)**: for every
measurable domain `D ⊆ ℝ²`,
`∫ x in D, f_std(x) dx = ∫ ω in g_⊥⁻¹(D), (2π)⁻¹ dω = (2π)⁻¹ * solid_angle(g_⊥⁻¹(D))`. -/
theorem eq_integral_std_result {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : MeasurableSet D) :
    ∫ x in D, cauchyStdPDF x =
      ∫ _ in gnomonicInv (d := 2) '' D, (2 * Real.pi)⁻¹
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ∧
    ∫ x in D, cauchyStdPDF x =
      (2 * Real.pi)⁻¹ *
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          (gnomonicInv (d := 2) '' D)).toReal := by
  simpa only [cauchyStdPDF_def, cauchyNDConstant_two] using
    integral_cauchyNDPDF_eq_toSphere_volume hD

end SimulationAndIntegration

end

end Papers.arxiv_1909_07605

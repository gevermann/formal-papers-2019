module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "Some Results on the
   Additivity and Multiplication Order Preserving Properties of Stochastic Orders",
   arXiv:1904.02264 (v5), https://arxiv.org/abs/1904.02264, DOI:
   https://doi.org/10.3390/math10224362. Original paper copyright (c) 2019–2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1904_02264.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Heyde's Log-Normal Counterexample to Moment-Order Antisymmetry

Constructs the classical counterexample of C. C. Heyde (1963), *On a property of the lognormal
distribution* (J. R. Stat. Soc. B 25(2), 392–393), showing that the moment order `≤_m`
(Definition 2.4(i)) is **not** antisymmetric up to equality in distribution on strictly positive
continuous random variables with finite moments of all orders.

Specifically, pushing forward `N(0, 1)` and the tilted law `(1 + sin(2π u)) · N(0, 1)` under
`Real.exp` yields two distinct probability measures `heydeLogNormalMeasure` and
`heydePerturbedMeasure` supported on `(0, ∞)` that have identical finite moments of every order
`m : ℕ` (`∫ x, x ^ m = exp (m^2 / 2)`), hence satisfy both `MomentOrder μ ν` and
`MomentOrder ν μ` while `μ ≠ ν`.

This clarifies the partial-order remark in Section 4 (`ManuscriptFile.tex:166`) of
`arXiv:1904.02264v5` (see `Papers/arxiv-1904.02264/README.md`); the sharp repaired antisymmetry
theorem under moment determinacy (finite exponential moments near `0`) is proved in
`Papers/arxiv-1904.02264/OrderAxioms.lean`.

## Main declarations

* `Papers.arxiv_1904_02264.heydeLogNormalMeasure`,
  `Papers.arxiv_1904_02264.heydePerturbedMeasure`
* `Papers.arxiv_1904_02264.isProbabilityMeasure_heydeLogNormalMeasure`,
  `Papers.arxiv_1904_02264.isProbabilityMeasure_heydePerturbedMeasure`
* `Papers.arxiv_1904_02264.heydeLogNormalMeasure_Iic_zero`,
  `Papers.arxiv_1904_02264.heydePerturbedMeasure_Iic_zero`
* `Papers.arxiv_1904_02264.integrable_pow_heydeLogNormalMeasure`,
  `Papers.arxiv_1904_02264.integrable_pow_heydePerturbedMeasure`,
  `Papers.arxiv_1904_02264.integral_pow_heyde_eq`
* `Papers.arxiv_1904_02264.momentOrder_heydeLogNormal_heydePerturbed`,
  `Papers.arxiv_1904_02264.momentOrder_heydePerturbed_heydeLogNormal`,
  `Papers.arxiv_1904_02264.heydeLogNormalMeasure_ne_heydePerturbedMeasure`,
  `Papers.arxiv_1904_02264.not_antisymm_momentOrder`

## Source correspondence

Compiled source: `ManuscriptFile.tex` (`arXiv:1904.02264v5`):
* Section 4 (line 166) and Definition 2.4(i) (line 97): counterexample to unrestricted
  antisymmetry of `≤_m` (`not_antisymm_momentOrder`).

## Formalization notes

Documents the moment-order antisymmetry nuance in Section 4 (`ManuscriptFile.tex:166`); see
`Papers/arxiv-1904.02264/README.md`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1904_02264

section HeydeCounterexample

/-- Standard log-normal distribution on `(0, ∞)`, obtained by pushing `N(0, 1)` forward under
`Real.exp`. -/
noncomputable def heydeLogNormalMeasure : Measure ℝ :=
  (gaussianReal 0 1).map Real.exp

/-- Definitional unfolding of `heydeLogNormalMeasure`. -/
theorem heydeLogNormalMeasure_def :
    heydeLogNormalMeasure = (gaussianReal 0 1).map Real.exp := by
  rfl

/-- Heyde's (1963) perturbed log-normal distribution on `(0, ∞)`, obtained by tilting `N(0, 1)`
by the nonnegative density `u ↦ 1 + sin(2π u)` and pushing forward under `Real.exp`. -/
noncomputable def heydePerturbedMeasure : Measure ℝ :=
  ((gaussianReal 0 1).withDensity
    (fun u : ℝ ↦ ENNReal.ofReal (1 + Real.sin (2 * Real.pi * u)))).map Real.exp

/-- Definitional unfolding of `heydePerturbedMeasure`. -/
theorem heydePerturbedMeasure_def :
    heydePerturbedMeasure =
      ((gaussianReal 0 1).withDensity
        (fun u : ℝ ↦ ENNReal.ofReal (1 + Real.sin (2 * Real.pi * u)))).map Real.exp := by
  rfl

private lemma one_add_sin_nonneg (u : ℝ) : 0 ≤ 1 + Real.sin (2 * Real.pi * u) := by
  linarith [Real.neg_one_le_sin (2 * Real.pi * u)]

private lemma integral_exp_mul_sin_gaussianReal (m : ℕ) :
    ∫ u : ℝ, Real.exp ((m : ℝ) * u) * Real.sin (2 * Real.pi * u) ∂(gaussianReal 0 1) = 0 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hpdf_eq : ∀ u : ℝ,
      gaussianPDFReal 0 1 u * (Real.exp ((m : ℝ) * u) * Real.sin (2 * Real.pi * u)) =
        Real.exp ((m : ℝ) ^ 2 / 2) *
          (gaussianPDFReal 0 1 (u - (m : ℝ)) * Real.sin (2 * Real.pi * (u - (m : ℝ)))) := by
    intro u
    have hsin : Real.sin (2 * Real.pi * (u - (m : ℝ))) = Real.sin (2 * Real.pi * u) := by
      have harg : 2 * Real.pi * u = 2 * Real.pi * (u - (m : ℝ)) + (m : ℝ) * (2 * Real.pi) := by
        ring
      rw [harg, Real.sin_add_nat_mul_two_pi]
    rw [hsin, gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hexp :
        Real.exp (-u ^ 2 / 2) * Real.exp ((m : ℝ) * u) =
          Real.exp ((m : ℝ) ^ 2 / 2) * Real.exp (-(u - (m : ℝ)) ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) *
          (Real.exp ((m : ℝ) * u) * Real.sin (2 * Real.pi * u))
        = (√(2 * Real.pi))⁻¹ * (Real.exp (-u ^ 2 / 2) * Real.exp ((m : ℝ) * u)) *
            Real.sin (2 * Real.pi * u) := by ring
      _ = (√(2 * Real.pi))⁻¹ *
            (Real.exp ((m : ℝ) ^ 2 / 2) * Real.exp (-(u - (m : ℝ)) ^ 2 / 2)) *
            Real.sin (2 * Real.pi * u) := by rw [hexp]
      _ = Real.exp ((m : ℝ) ^ 2 / 2) *
            ((√(2 * Real.pi))⁻¹ * Real.exp (-(u - (m : ℝ)) ^ 2 / 2) *
              Real.sin (2 * Real.pi * u)) := by ring
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
    (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  have hrew :
      (fun u : ℝ ↦ (gaussianPDF 0 1 u).toReal •
          (Real.exp ((m : ℝ) * u) * Real.sin (2 * Real.pi * u))) =
        fun u : ℝ ↦ Real.exp ((m : ℝ) ^ 2 / 2) *
          (gaussianPDFReal 0 1 (u - (m : ℝ)) * Real.sin (2 * Real.pi * (u - (m : ℝ)))) := by
    ext u
    rw [smul_eq_mul, toReal_gaussianPDF, hpdf_eq u]
  rw [hrew, integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self
      (fun v : ℝ ↦ gaussianPDFReal 0 1 v * Real.sin (2 * Real.pi * v)) (m : ℝ)]
  suffices hodd :
      ∫ v : ℝ, gaussianPDFReal 0 1 v * Real.sin (2 * Real.pi * v) = 0 by
    rw [hodd, mul_zero]
  have hneg :
      ∫ v : ℝ, gaussianPDFReal 0 1 v * Real.sin (2 * Real.pi * v) =
        -(∫ v : ℝ, gaussianPDFReal 0 1 v * Real.sin (2 * Real.pi * v)) := by
    calc ∫ v : ℝ, gaussianPDFReal 0 1 v * Real.sin (2 * Real.pi * v)
        = ∫ v : ℝ, gaussianPDFReal 0 1 (-v) * Real.sin (2 * Real.pi * (-v)) :=
            (integral_neg_eq_self
              (fun v : ℝ ↦ gaussianPDFReal 0 1 v * Real.sin (2 * Real.pi * v)) volume).symm
      _ = ∫ v : ℝ, -(gaussianPDFReal 0 1 v * Real.sin (2 * Real.pi * v)) := by
            refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
            simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, neg_sq, mul_neg,
              Real.sin_neg]
      _ = -(∫ v : ℝ, gaussianPDFReal 0 1 v * Real.sin (2 * Real.pi * v)) := integral_neg _
  linarith

private lemma integrable_exp_mul_gaussianReal_std (t : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (t * u)) (gaussianReal 0 1) :=
  integrable_exp_mul_gaussianReal t

/-- `heydeLogNormalMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_heydeLogNormalMeasure :
    IsProbabilityMeasure heydeLogNormalMeasure := by
  rw [heydeLogNormalMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff Real.continuous_exp.measurable.aemeasurable).mpr
    inferInstance

private lemma isProbabilityMeasure_heydeTilt :
    IsProbabilityMeasure ((gaussianReal 0 1).withDensity
      (fun u : ℝ ↦ ENNReal.ofReal (1 + Real.sin (2 * Real.pi * u)))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint_sin : Integrable (fun u : ℝ ↦ Real.sin (2 * Real.pi * u)) (gaussianReal 0 1) :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hint : Integrable (fun u : ℝ ↦ 1 + Real.sin (2 * Real.pi * u)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).add hint_sin
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ one_add_sin_nonneg),
    integral_add (integrable_const (1 : ℝ)) hint_sin, integral_const, probReal_univ,
    smul_eq_mul, mul_one]
  have h0 := integral_exp_mul_sin_gaussianReal 0
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul] at h0
  rw [h0, add_zero, ENNReal.ofReal_one]

/-- `heydePerturbedMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_heydePerturbedMeasure :
    IsProbabilityMeasure heydePerturbedMeasure := by
  have := isProbabilityMeasure_heydeTilt
  rw [heydePerturbedMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff Real.continuous_exp.measurable.aemeasurable).mpr
    inferInstance

/-- `heydeLogNormalMeasure` is supported strictly on `(0, ∞)`. -/
theorem heydeLogNormalMeasure_Iic_zero : heydeLogNormalMeasure (Iic 0) = 0 := by
  rw [heydeLogNormalMeasure_def, Measure.map_apply Real.continuous_exp.measurable measurableSet_Iic]
  have hempty : Real.exp ⁻¹' Iic (0 : ℝ) = ∅ := by
    ext u; simp [not_le.mpr (Real.exp_pos u)]
  rw [hempty, measure_empty]

/-- `heydePerturbedMeasure` is supported strictly on `(0, ∞)`. -/
theorem heydePerturbedMeasure_Iic_zero : heydePerturbedMeasure (Iic 0) = 0 := by
  rw [heydePerturbedMeasure_def, Measure.map_apply Real.continuous_exp.measurable measurableSet_Iic]
  have hempty : Real.exp ⁻¹' Iic (0 : ℝ) = ∅ := by
    ext u; simp [not_le.mpr (Real.exp_pos u)]
  rw [hempty, measure_empty]

/-- Every polynomial moment of `heydeLogNormalMeasure` is finite. -/
theorem integrable_pow_heydeLogNormalMeasure (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m) heydeLogNormalMeasure := by
  rw [heydeLogNormalMeasure_def,
    integrable_map_measure (continuous_pow m).aestronglyMeasurable
      Real.continuous_exp.measurable.aemeasurable]
  have heq : (fun u : ℝ ↦ (Real.exp u) ^ m) = fun u : ℝ ↦ Real.exp ((m : ℝ) * u) := by
    ext u; rw [← Real.exp_nat_mul]
  change Integrable (fun u : ℝ ↦ (Real.exp u) ^ m) (gaussianReal 0 1)
  rw [heq]
  exact integrable_exp_mul_gaussianReal_std (m : ℝ)

/-- Every polynomial moment of `heydePerturbedMeasure` is finite. -/
theorem integrable_pow_heydePerturbedMeasure (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m) heydePerturbedMeasure := by
  rw [heydePerturbedMeasure_def,
    integrable_map_measure (continuous_pow m).aestronglyMeasurable
      Real.continuous_exp.measurable.aemeasurable]
  have hmeas_w : Measurable (fun u : ℝ ↦ (1 + Real.sin (2 * Real.pi * u)).toNNReal) := by
    fun_prop
  have hEq_dens : (fun u : ℝ ↦ ENNReal.ofReal (1 + Real.sin (2 * Real.pi * u))) =
      fun u : ℝ ↦ ((1 + Real.sin (2 * Real.pi * u)).toNNReal : ℝ≥0∞) := by
    ext u; rfl
  change Integrable (fun u : ℝ ↦ (Real.exp u) ^ m)
    ((gaussianReal 0 1).withDensity (fun u : ℝ ↦ ENNReal.ofReal (1 + Real.sin (2 * Real.pi * u))))
  rw [hEq_dens, integrable_withDensity_iff_integrable_smul hmeas_w]
  refine Integrable.mono' ((integrable_exp_mul_gaussianReal_std (m : ℝ)).const_mul 2)
    (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (one_add_sin_nonneg u), ← Real.exp_nat_mul,
    Real.norm_of_nonneg (mul_nonneg (one_add_sin_nonneg u) (Real.exp_pos _).le)]
  have hle : 1 + Real.sin (2 * Real.pi * u) ≤ 2 := by
    linarith [Real.sin_le_one (2 * Real.pi * u)]
  exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- `heydePerturbedMeasure` and `heydeLogNormalMeasure` have identical moments of every order
`m : ℕ`. -/
theorem integral_pow_heyde_eq (m : ℕ) :
    ∫ x, x ^ m ∂heydePerturbedMeasure = ∫ x, x ^ m ∂heydeLogNormalMeasure := by
  have hexp_m : AEMeasurable Real.exp ((gaussianReal 0 1).withDensity
      (fun u : ℝ ↦ ENNReal.ofReal (1 + Real.sin (2 * Real.pi * u)))) :=
    Real.continuous_exp.measurable.aemeasurable
  rw [heydePerturbedMeasure_def, heydeLogNormalMeasure_def,
    integral_map hexp_m (continuous_pow m).aestronglyMeasurable,
    integral_map Real.continuous_exp.measurable.aemeasurable
      (continuous_pow m).aestronglyMeasurable]
  have hmeas_w : Measurable (fun u : ℝ ↦ (1 + Real.sin (2 * Real.pi * u)).toNNReal) := by
    fun_prop
  have hEq_dens : (fun u : ℝ ↦ ENNReal.ofReal (1 + Real.sin (2 * Real.pi * u))) =
      fun u : ℝ ↦ ((1 + Real.sin (2 * Real.pi * u)).toNNReal : ℝ≥0∞) := by
    ext u; rfl
  rw [hEq_dens, integral_withDensity_eq_integral_smul hmeas_w]
  have hrew : (fun u : ℝ ↦ (1 + Real.sin (2 * Real.pi * u)).toNNReal • (Real.exp u) ^ m) =
      fun u : ℝ ↦ Real.exp ((m : ℝ) * u) +
        Real.exp ((m : ℝ) * u) * Real.sin (2 * Real.pi * u) := by
    ext u
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (one_add_sin_nonneg u),
      ← Real.exp_nat_mul]
    ring
  have hint_prod : Integrable
      (fun u : ℝ ↦ Real.exp ((m : ℝ) * u) * Real.sin (2 * Real.pi * u)) (gaussianReal 0 1) := by
    refine Integrable.mono' (integrable_exp_mul_gaussianReal_std (m : ℝ))
      (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  rw [hrew, integral_add (integrable_exp_mul_gaussianReal_std (m : ℝ)) hint_prod,
    integral_exp_mul_sin_gaussianReal m, add_zero]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [Real.exp_nat_mul]

/-- `heydeLogNormalMeasure ≤_m heydePerturbedMeasure`. -/
theorem momentOrder_heydeLogNormal_heydePerturbed :
    MomentOrder heydeLogNormalMeasure heydePerturbedMeasure := by
  have h1 : heydeLogNormalMeasure (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self heydeLogNormalMeasure_Iic_zero
  have h2 : heydePerturbedMeasure (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self heydePerturbedMeasure_Iic_zero
  rw [momentOrder_iff_integral_pow_le h1 h2
    integrable_pow_heydeLogNormalMeasure integrable_pow_heydePerturbedMeasure]
  intro m
  rw [integral_pow_heyde_eq m]

/-- `heydePerturbedMeasure ≤_m heydeLogNormalMeasure`. -/
theorem momentOrder_heydePerturbed_heydeLogNormal :
    MomentOrder heydePerturbedMeasure heydeLogNormalMeasure := by
  have h1 : heydeLogNormalMeasure (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self heydeLogNormalMeasure_Iic_zero
  have h2 : heydePerturbedMeasure (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self heydePerturbedMeasure_Iic_zero
  rw [momentOrder_iff_integral_pow_le h2 h1
    integrable_pow_heydePerturbedMeasure integrable_pow_heydeLogNormalMeasure]
  intro m
  rw [integral_pow_heyde_eq m]

/-- `heydeLogNormalMeasure` and `heydePerturbedMeasure` are distinct probability distributions
(they assign strictly different probabilities to `(1, e^(1/2))`). -/
theorem heydeLogNormalMeasure_ne_heydePerturbedMeasure :
    heydeLogNormalMeasure ≠ heydePerturbedMeasure := by
  intro heq
  let S : Set ℝ := Ioo 1 (Real.exp (1 / 2))
  have hS_meas : MeasurableSet S := measurableSet_Ioo
  have hpre : Real.exp ⁻¹' S = Ioo (0 : ℝ) (1 / 2) := by
    ext u
    simp only [S, mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Real.exp_lt_exp.mp (by simpa using h1), Real.exp_lt_exp.mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using Real.exp_lt_exp.mpr h1, Real.exp_lt_exp.mpr h2⟩
  have hval := congrArg (fun m : Measure ℝ ↦ m S) heq
  rw [heydeLogNormalMeasure_def, heydePerturbedMeasure_def,
    Measure.map_apply Real.continuous_exp.measurable hS_meas,
    Measure.map_apply Real.continuous_exp.measurable hS_meas, hpre,
    withDensity_apply _ measurableSet_Ioo] at hval
  have hsin_int : IntegrableOn (fun u : ℝ ↦ Real.sin (2 * Real.pi * u))
      (Ioo (0 : ℝ) (1 / 2)) (gaussianReal 0 1) :=
    (Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).integrableOn
  have hsum_int : IntegrableOn (fun u : ℝ ↦ 1 + Real.sin (2 * Real.pi * u))
      (Ioo (0 : ℝ) (1 / 2)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).integrableOn.add hsin_int
  have hlint_eq :
      ∫⁻ u in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (1 + Real.sin (2 * Real.pi * u))
          ∂(gaussianReal 0 1) =
        ENNReal.ofReal ((gaussianReal 0 1).real (Ioo 0 (1 / 2)) +
          ∫ u in Ioo (0 : ℝ) (1 / 2), Real.sin (2 * Real.pi * u) ∂(gaussianReal 0 1)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsum_int (ae_of_all _ one_add_sin_nonneg),
      integral_add (integrable_const (1 : ℝ)).integrableOn hsin_int, setIntegral_const,
      smul_eq_mul, mul_one]
  have hleft_eq : (gaussianReal 0 1) (Ioo (0 : ℝ) (1 / 2)) =
      ENNReal.ofReal ((gaussianReal 0 1).real (Ioo 0 (1 / 2))) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hleft_eq, hlint_eq] at hval
  have hpos_int :
      0 < ∫ u in Ioo (0 : ℝ) (1 / 2), Real.sin (2 * Real.pi * u) ∂(gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, restrict_withDensity measurableSet_Ioo,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    simp only [smul_eq_mul, toReal_gaussianPDF]
    have hcont :
        Continuous (fun u : ℝ ↦ gaussianPDFReal 0 1 u * Real.sin (2 * Real.pi * u)) := by
      rw [gaussianPDFReal_def]
      fun_prop
    have hsub_int : IntegrableOn
        (fun u : ℝ ↦ gaussianPDFReal 0 1 u * Real.sin (2 * Real.pi * u))
        (Ioo (0 : ℝ) (1 / 2)) volume :=
      (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    refine setIntegral_pos_iff_support_of_nonneg_ae ?_ hsub_int |>.mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      refine mul_nonneg (gaussianPDFReal_nonneg 0 1 u) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
      · nlinarith [Real.pi_pos, hu.1]
      · nlinarith [Real.pi_pos, hu.2]
    · have hsub : Ioo (0 : ℝ) (1 / 2) ⊆
          Function.support (fun u : ℝ ↦ gaussianPDFReal 0 1 u * Real.sin (2 * Real.pi * u)) ∩
            Ioo (0 : ℝ) (1 / 2) := fun u hu ↦ by
        refine ⟨?_, hu⟩
        rw [Function.mem_support]
        have hpdf_pos : 0 < gaussianPDFReal 0 1 u := by
          rw [gaussianPDFReal_def]
          positivity
        refine mul_ne_zero hpdf_pos.ne' ?_
        exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hu.1])
          (by nlinarith [Real.pi_pos, hu.2])).ne'
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo]
      norm_num
  have hreal := (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg
    (by linarith [measureReal_nonneg (μ := gaussianReal 0 1) (s := Ioo (0 : ℝ) (1 / 2))])).mp hval
  linarith

/-- Disproof of unrestricted antisymmetry of `MomentOrder`: there exist distinct strictly positive
probability measures on `ℝ` with finite moments of every order satisfying both `MomentOrder μ ν`
and `MomentOrder ν μ`. -/
theorem not_antisymm_momentOrder :
    ∃ μ ν : Measure ℝ,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        μ (Iic 0) = 0 ∧ ν (Iic 0) = 0 ∧
        (∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) μ) ∧
        (∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) ν) ∧
        MomentOrder μ ν ∧ MomentOrder ν μ ∧ μ ≠ ν :=
  ⟨heydeLogNormalMeasure, heydePerturbedMeasure,
    isProbabilityMeasure_heydeLogNormalMeasure, isProbabilityMeasure_heydePerturbedMeasure,
    heydeLogNormalMeasure_Iic_zero, heydePerturbedMeasure_Iic_zero,
    integrable_pow_heydeLogNormalMeasure, integrable_pow_heydePerturbedMeasure,
    momentOrder_heydeLogNormal_heydePerturbed, momentOrder_heydePerturbed_heydeLogNormal,
    heydeLogNormalMeasure_ne_heydePerturbedMeasure⟩

end HeydeCounterexample

end Papers.arxiv_1904_02264

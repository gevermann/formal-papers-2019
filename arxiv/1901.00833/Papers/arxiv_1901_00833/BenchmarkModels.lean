module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Matabuena, "Energy distance and
   kernel mean embedding for two sample survival test", arXiv:1901.00833 (v1),
   https://arxiv.org/abs/1901.00833v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.CoxPartialLikelihood
public import PaperLib.Statistics.Survival.HazardAging
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Simulation Benchmark Survival Models and Null Uniform Calibration

Formalization of Section 6.1 (null-hypothesis uniform `p`-value benchmark properties) and
Section 6.2 (the four simulation benchmark alternative-hypothesis survival models: proportional
hazards, cure, multimodality, and delayed effect, together with uniform right-censoring observation
regions and conditional-law distinctness) of Marcos Matabuena, *"Energy distance and kernel mean
embedding for two sample survival test"*, `arXiv:1901.00833v1`, proved in Lean under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_1901_00833.uniformMeasure_zero_one_eq_restrict_Ioc`,
  `Papers.arxiv_1901_00833.uniformMeasure_zero_one_eq_restrict_Ioo`,
  `Papers.arxiv_1901_00833.nullPValue_uniform_benchmark`: atomless probability, mean $1/2$,
  variance $1/12$, standard deviation $\sqrt{1/12} \in (0.2886751, 0.2886752)$, and exact nominal
  cutoff probability $\alpha$ for $\alpha \in [0, 1]$ (including $\alpha = 0.05$) of the standard
  uniform law on $(0, 1)$.
- `Papers.arxiv_1901_00833.hasProportionalHazards_expMeasure_one`,
  `Papers.arxiv_1901_00833.expMeasure_one_ne_of_ne`,
  `Papers.arxiv_1901_00833.cond_expMeasure_one_Iio_ne`: proportional-hazards exponential
  benchmark $\mathrm{Exp}(1)$ vs $\mathrm{Exp}(\theta)$.
- `Papers.arxiv_1901_00833.cureHazard1`, `Papers.arxiv_1901_00833.cureCumHazard1`,
  `Papers.arxiv_1901_00833.cureLaw0`, `Papers.arxiv_1901_00833.cureLaw1`: cure benchmark laws,
  closed-form survival plateau, non-proportionality, positive observation mass on $(-\infty, 10)$,
  and conditional-law distinctness.
- `Papers.arxiv_1901_00833.multimodalHazard1`, `Papers.arxiv_1901_00833.multimodalCumHazard1`,
  `Papers.arxiv_1901_00833.multimodalLaw0`, `Papers.arxiv_1901_00833.multimodalLaw1`:
  multimodality benchmark laws, non-proportionality, positive observation mass on $(-\infty, 10)$,
  and conditional-law distinctness.
- `Papers.arxiv_1901_00833.delayedHazard1`, `Papers.arxiv_1901_00833.delayedCumHazard1`,
  `Papers.arxiv_1901_00833.delayedLaw0`, `Papers.arxiv_1901_00833.delayedLaw1`: delayed-effect
  benchmark laws, hazard crossing at $t = 2$, non-proportionality, positive observation mass on
  $(-\infty, 15)$, and conditional-law distinctness.

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`, Section 6,
lines 1493–1775):

- Section 6.1 null-hypothesis uniform `p`-value benchmark (lines 1502–1510):
  `uniformMeasure_zero_one_eq_restrict_Ioc`, `uniformMeasure_zero_one_eq_restrict_Ioo`,
  `nullSingletonClass_uniformMeasure`, `integral_id_uniformMeasure_zero_one`,
  `variance_id_uniformMeasure_zero_one`, `sqrt_variance_id_uniformMeasure_zero_one`,
  `sqrt_one_div_twelve_bounds`, `measureReal_Iic_uniformMeasure_zero_one`,
  `measureReal_Iio_uniformMeasure_zero_one`,
  `measureReal_Iic_uniformMeasure_zero_one_pointZeroFive`, `nullPValue_uniform_benchmark`.
- Section 6.2.1 proportional-hazards benchmark (lines 1643–1650):
  `hasProportionalHazards_expMeasure_one`, `expMeasure_one_ne_of_ne`, `cond_expMeasure_one_Iio_ne`.
- Section 6.2.2 cure benchmark under $\mathrm{Uniform}(0, 10)$ censoring (lines 1658–1680):
  `cureHazard1`, `cureCumHazard1`, `cureLaw0`, `cureLaw1`, `survivalFun_cureLaw1_of_lt_hundred`,
  `survivalFun_cureLaw1_eq_exp_neg_integral`, `cureLaw0_ne_cureLaw1`,
  `not_hasProportionalHazards_cureLaw`, `cureLaw0_Iio_ten_pos`, `cureLaw1_Iio_ten_pos`,
  `cond_cureLaw0_Iio_ten_ne_cond_cureLaw1`.
- Section 6.2.3 multimodality benchmark under $\mathrm{Uniform}(0, 10)$ censoring
  (lines 1687–1731): `multimodalHazard1`, `multimodalCumHazard1`, `multimodalLaw0`,
  `multimodalLaw1`, `survivalFun_multimodalLaw1`, `multimodalLaw0_ne_multimodalLaw1`,
  `not_hasProportionalHazards_multimodalLaw`, `multimodalLaw0_Iio_ten_pos`,
  `multimodalLaw1_Iio_ten_pos`, `cond_multimodalLaw0_Iio_ten_ne_cond_multimodalLaw1`.
- Section 6.2.4 delayed-effect benchmark under $\mathrm{Uniform}(0, 15)$ censoring
  (lines 1738–1771): `delayedHazard1`, `delayedCumHazard1`, `delayedLaw0`, `delayedLaw1`,
  `survivalFun_delayedLaw1`, `hazardRate_delayedLaw1`, `delayedLaw_hazardRate_crossing`,
  `delayedLaw0_ne_delayedLaw1`, `not_hasProportionalHazards_delayedLaw`,
  `delayedLaw0_Iio_fifteen_pos`, `delayedLaw1_Iio_fifteen_pos`,
  `cond_delayedLaw0_Iio_fifteen_ne_cond_delayedLaw1`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_1901_00833

/-! ### 1. Null-hypothesis uniform `p`-value benchmark and uniform censoring helpers -/

section NullPValueBenchmark

/-- The standard uniform law `TauCeti.Probability.uniformMeasure 0 1` coincides with Lebesgue
measure restricted to `(0, 1]`. -/
theorem uniformMeasure_zero_one_eq_restrict_Ioc :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]; norm_num
/-- The standard uniform law `TauCeti.Probability.uniformMeasure 0 1` coincides with Lebesgue
measure restricted to the open unit interval `(0, 1)`. -/
theorem uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioc]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
/-- Every interval-uniform measure `TauCeti.Probability.uniformMeasure a b` is atomless. -/
theorem nullSingletonClass_uniformMeasure (a b : ℝ) :
    NullSingletonClass (TauCeti.Probability.uniformMeasure a b) := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]; infer_instance
private lemma isProbabilityMeasure_restrict_Ioo_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [← uniformMeasure_zero_one_eq_restrict_Ioo]; infer_instance

/-- Mean $1 / 2$ of the standard uniform null `p`-value distribution on `(0, 1)`. -/
theorem integral_id_uniformMeasure_zero_one :
    ∫ x, x ∂(TauCeti.Probability.uniformMeasure 0 1) = 1 / 2 := by
  simpa using TauCeti.Probability.integral_id_uniformMeasure zero_lt_one
/-- Variance $1 / 12$ of the standard uniform null `p`-value distribution on `(0, 1)`. -/
theorem variance_id_uniformMeasure_zero_one :
    variance id (TauCeti.Probability.uniformMeasure 0 1) = 1 / 12 := by
  simpa using TauCeti.Probability.variance_id_uniformMeasure zero_lt_one
/-- Standard deviation $\sqrt{1 / 12}$ of the standard uniform null `p`-value distribution. -/
theorem sqrt_variance_id_uniformMeasure_zero_one :
    Real.sqrt (variance id (TauCeti.Probability.uniformMeasure 0 1)) = Real.sqrt (1 / 12) := by
  rw [variance_id_uniformMeasure_zero_one]
/-- Tight rational enclosure $0.2886751 < \sqrt{1 / 12} < 0.2886752$ for the null `p`-value
standard deviation. -/
theorem sqrt_one_div_twelve_bounds :
    (0.2886751 : ℝ) < Real.sqrt (1 / 12) ∧ Real.sqrt (1 / 12) < 0.2886752 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Exact nominal Type-I rejection probability $\mu((-\infty, \alpha]) = \alpha$ under the standard
uniform law for every significance threshold $\alpha \in [0, 1]$. -/
theorem measureReal_Iic_uniformMeasure_zero_one {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic α) = α := by
  rw [← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one α]
  rcases hα with ⟨h0, h1⟩; split_ifs with c1 c2 <;> [linarith; linarith; ring]
/-- Strict-cutoff nominal Type-I rejection probability $\mu((-\infty, \alpha)) = \alpha$ under the
standard uniform law for every significance threshold $\alpha \in [0, 1]$. -/
theorem measureReal_Iio_uniformMeasure_zero_one {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iio α) = α := by
  rw [measureReal_def, TauCeti.Probability.uniformMeasure_Iio zero_lt_one hα.2,
    ENNReal.toReal_ofReal (by linarith [hα.1])]; ring
/-- At the nominal $\alpha = 0.05$ cutoff, the standard uniform law assigns mass $0.05$ to both
$(-\infty, 0.05]$ and $(-\infty, 0.05)$. -/
theorem measureReal_Iic_uniformMeasure_zero_one_pointZeroFive :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic 0.05) = 0.05 ∧
      (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iio 0.05) = 0.05 :=
  ⟨measureReal_Iic_uniformMeasure_zero_one ⟨by norm_num, by norm_num⟩,
    measureReal_Iio_uniformMeasure_zero_one ⟨by norm_num, by norm_num⟩⟩

/-- Bundled null-hypothesis uniform `p`-value benchmark properties on
`volume.restrict (Set.Ioo (0 : ℝ) 1)`. -/
theorem nullPValue_uniform_benchmark :
    let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      (∫ x, x ∂μ) = 1 / 2 ∧ variance id μ = 1 / 12 ∧
      Real.sqrt (variance id μ) = Real.sqrt (1 / 12) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, μ.real (Set.Iic α) = α) ∧ μ.real (Set.Iic 0.05) = 0.05 := by
  intro μ; have hμ : μ = TauCeti.Probability.uniformMeasure 0 1 :=
    uniformMeasure_zero_one_eq_restrict_Ioo.symm
  refine ⟨isProbabilityMeasure_restrict_Ioo_zero_one, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hμ]; exact integral_id_uniformMeasure_zero_one
  · rw [hμ]; exact variance_id_uniformMeasure_zero_one
  · rw [hμ]; exact sqrt_variance_id_uniformMeasure_zero_one
  · intro α hα; rw [hμ]; exact measureReal_Iic_uniformMeasure_zero_one hα
  · rw [hμ]; exact measureReal_Iic_uniformMeasure_zero_one ⟨by norm_num, by norm_num⟩

/-- Every uniform censoring law `TauCeti.Probability.uniformMeasure 0 b` assigns zero mass to
`(-∞, 0]`. -/
theorem uniformMeasure_zero_Iic_zero (b : ℝ) :
    TauCeti.Probability.uniformMeasure 0 b (Set.Iic 0) = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hempty : Set.Iic (0 : ℝ) ∩ Set.Ioc 0 b = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false,
      iff_false]; rintro ⟨hx0, hxpos, _⟩; exact hxpos.not_ge hx0
  rw [hempty, measure_empty, mul_zero]
/-- Finite second moment of `TauCeti.Probability.uniformMeasure a b`. -/
theorem integrable_sq_uniformMeasure (a b : ℝ) :
    Integrable (fun t : ℝ ↦ t ^ 2) (TauCeti.Probability.uniformMeasure a b) := by
  refine TauCeti.Probability.integrable_uniformMeasure ?_
  have hM : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (max |a| |b|) ^ 2)).mono'
    (measurable_id.pow_const 2).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg t), sq_le_sq, abs_of_nonneg hM]
  exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
    by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩

/-- For `a < b`, the survival function of `TauCeti.Probability.uniformMeasure a b` is strictly
positive at `x` if and only if `x < b`. -/
theorem survivalFun_uniformMeasure_pos_iff {a b x : ℝ} (hab : a < b) :
    0 < survivalFun (TauCeti.Probability.uniformMeasure a b) x ↔ x < b := by
  rw [survivalFun_def, sub_pos, TauCeti.Probability.cdf_uniformMeasure hab x]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1.trans_lt hab, fun _ ↦ zero_lt_one⟩
  · exact ⟨fun h ↦ False.elim (lt_irrefl 1 h), fun hlt ↦ False.elim (hlt.not_ge h2)⟩
  · have hlt : x < b := not_le.mp h2
    exact ⟨fun _ ↦ hlt, fun _ ↦ (div_lt_one (sub_pos.mpr hab)).mpr (by linarith)⟩
/-- Whenever a lifetime law `P` has strictly positive survival across `(-∞, b)`, its joint
positive-survival region with `TauCeti.Probability.uniformMeasure a b` (`a < b`) equals `(-∞, b)`.
-/
theorem posJointSurvival_uniformMeasure_eq_Iio {P : Measure ℝ} {a b : ℝ} (hab : a < b)
    (hP : ∀ x < b, 0 < survivalFun P x) :
    {x : ℝ | 0 < survivalFun P x * survivalFun (TauCeti.Probability.uniformMeasure a b) x} =
      Set.Iio b := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iio]
  refine ⟨fun h ↦ ?_,
    fun hxb ↦ mul_pos (hP x hxb) ((survivalFun_uniformMeasure_pos_iff hab).mpr hxb)⟩
  by_contra hnb
  have h0 : survivalFun (TauCeti.Probability.uniformMeasure a b) x = 0 :=
    le_antisymm (not_lt.mp (mt (survivalFun_uniformMeasure_pos_iff hab).mp hnb))
      (survivalFun_nonneg _ x)
  rw [h0, mul_zero] at h; exact lt_irrefl 0 h
/-- Conditioning a measure with finite second moment on any positive-mass event preserves
second-moment integrability. -/
theorem integrable_sq_cond_of_ne_zero {P : Measure ℝ} {S : Set ℝ}
    (hP : Integrable (fun t : ℝ ↦ t ^ 2) P) (hS : P S ≠ 0) :
    Integrable (fun t : ℝ ↦ t ^ 2) (ProbabilityTheory.cond P S) :=
  hP.restrict.smul_measure (ENNReal.inv_ne_top.mpr hS)

end NullPValueBenchmark

/-! ### 2. Section 6.2 benchmark alternative-hypothesis survival models -/

section BenchmarkModels

private lemma measure_Iio_pos_of_survivalFun_lt_one {P : Measure ℝ} [IsProbabilityMeasure P]
    {a b : ℝ} (hab : a < b) (hs : survivalFun P a < 1) : 0 < P (Set.Iio b) := by
  have hreal : 0 < P.real (Set.Iic a) := by
    rw [← cdf_eq_real]; linarith [survivalFun_def P a]
  exact (pos_iff_ne_zero.mpr fun h0 ↦ hreal.ne'
    (by rw [measureReal_def, h0, ENNReal.toReal_zero])).trans_le
    (measure_mono (Set.Iic_subset_Iio.mpr hab))

/-- Every exponential measure `expMeasure r` assigns zero mass to `(-∞, 0]`. -/
theorem expMeasure_Iic_zero (r : ℝ) : expMeasure r (Set.Iic 0) = 0 := by
  rw [show Set.Iic (0 : ℝ) = {x : ℝ | ¬ 0 < x} by ext x; simp]
  exact ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure r)
/-- Every positive-rate exponential measure has strictly positive survival on all of `ℝ`. -/
theorem survivalFun_expMeasure_pos {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 < survivalFun (expMeasure r) t := by
  let _ := isProbabilityMeasure_expMeasure hr
  rw [survivalFun_def, sub_pos]; exact TauCeti.Probability.cdf_expMeasure_lt_one hr t
/-- Every positive-rate exponential measure assigns positive mass to `(-∞, b)` (`0 < b`). -/
theorem expMeasure_Iio_pos {r b : ℝ} (hr : 0 < r) (hb : 0 < b) : 0 < expMeasure r (Set.Iio b) := by
  let _ := isProbabilityMeasure_expMeasure hr
  exact measure_Iio_pos_of_survivalFun_lt_one (half_lt_self hb) (by
    rw [survivalFun_expMeasure_of_nonneg hr (half_pos hb).le]
    exact Real.exp_lt_one_iff.mpr (by nlinarith))

private lemma measureReal_Ioc_eq_survivalFun_sub (P : Measure ℝ) [IsProbabilityMeasure P]
    {u v : ℝ} (huv : u ≤ v) : P.real (Set.Ioc u v) = survivalFun P u - survivalFun P v := by
  have hdisj : Disjoint (Set.Iic u) (Set.Ioc u v) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
  have hunion : P.real (Set.Iic u) + P.real (Set.Ioc u v) = P.real (Set.Iic v) := by
    rw [← measureReal_union hdisj measurableSet_Ioc, Set.Iic_union_Ioc_eq_Iic huv]
  rw [← cdf_eq_real, ← cdf_eq_real] at hunion; rw [survivalFun_def, survivalFun_def]; linarith
private lemma cond_measureReal_of_subset (P : Measure ℝ)
    {S A : Set ℝ} (hS : MeasurableSet S) (hAS : A ⊆ S) :
    (ProbabilityTheory.cond P S).real A = (P.real S)⁻¹ * P.real A := by
  rw [measureReal_def, ProbabilityTheory.cond_apply hS, Set.inter_eq_right.mpr hAS,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
private lemma exp_sub_factor (a d : ℝ) :
    Real.exp (-(a + d)) - Real.exp (-(a + 2 * d)) =
      Real.exp (-d) * (Real.exp (-a) - Real.exp (-(a + d))) := by
  have e1 : Real.exp (-(a + d)) = Real.exp (-d) * Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(a + 2 * d)) = Real.exp (-d) * Real.exp (-(a + d)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e2, e1]; ring

private lemma cond_ne_of_exp_survival_Ioc {P₀ P₁ : Measure ℝ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {S : Set ℝ} (hS : MeasurableSet S) (hP₁S : 0 < P₁ S)
    {u v w a₀ a₁ d₀ d₁ : ℝ} (huv : u ≤ v) (hvw : v ≤ w) (hsub : Set.Ioc u w ⊆ S)
    (hd₁ : 0 < d₁) (hne : d₀ ≠ d₁)
    (hs₀u : survivalFun P₀ u = Real.exp (-a₀)) (hs₀v : survivalFun P₀ v = Real.exp (-(a₀ + d₀)))
    (hs₀w : survivalFun P₀ w = Real.exp (-(a₀ + 2 * d₀)))
    (hs₁u : survivalFun P₁ u = Real.exp (-a₁)) (hs₁v : survivalFun P₁ v = Real.exp (-(a₁ + d₁)))
    (hs₁w : survivalFun P₁ w = Real.exp (-(a₁ + 2 * d₁))) :
    ProbabilityTheory.cond P₀ S ≠ ProbabilityTheory.cond P₁ S := fun heq ↦ by
  let A := Set.Ioc u v; let B := Set.Ioc v w
  have hAS : A ⊆ S := (Set.Ioc_subset_Ioc_right hvw).trans hsub
  have hBS : B ⊆ S := (Set.Ioc_subset_Ioc_left huv).trans hsub
  have hA_eq := congrArg (fun μ : Measure ℝ ↦ μ.real A) heq
  have hB_eq := congrArg (fun μ : Measure ℝ ↦ μ.real B) heq
  rw [cond_measureReal_of_subset P₀ hS hAS, cond_measureReal_of_subset P₁ hS hAS] at hA_eq
  rw [cond_measureReal_of_subset P₀ hS hBS, cond_measureReal_of_subset P₁ hS hBS] at hB_eq
  have hB₀ : P₀.real B = Real.exp (-d₀) * P₀.real A := by
    rw [measureReal_Ioc_eq_survivalFun_sub P₀ hvw, measureReal_Ioc_eq_survivalFun_sub P₀ huv,
      hs₀u, hs₀v, hs₀w, exp_sub_factor]
  have hB₁ : P₁.real B = Real.exp (-d₁) * P₁.real A := by
    rw [measureReal_Ioc_eq_survivalFun_sub P₁ hvw, measureReal_Ioc_eq_survivalFun_sub P₁ huv,
      hs₁u, hs₁v, hs₁w, exp_sub_factor]
  have hP₁S_pos : 0 < P₁.real S := ENNReal.toReal_pos hP₁S.ne' (measure_ne_top P₁ S)
  have hP₁A_pos : 0 < P₁.real A := by
    rw [measureReal_Ioc_eq_survivalFun_sub P₁ huv, hs₁u, hs₁v, sub_pos]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hfac_ne : ((P₁.real S)⁻¹ * P₁.real A) ≠ 0 := (mul_pos (inv_pos.mpr hP₁S_pos) hP₁A_pos).ne'
  rw [hB₀, hB₁] at hB_eq
  have hexp_eq : Real.exp (-d₀) * ((P₁.real S)⁻¹ * P₁.real A) =
      Real.exp (-d₁) * ((P₁.real S)⁻¹ * P₁.real A) := by
    calc Real.exp (-d₀) * ((P₁.real S)⁻¹ * P₁.real A)
        = Real.exp (-d₀) * ((P₀.real S)⁻¹ * P₀.real A) := by rw [hA_eq]
      _ = (P₀.real S)⁻¹ * (Real.exp (-d₀) * P₀.real A) := by ring
      _ = (P₁.real S)⁻¹ * (Real.exp (-d₁) * P₁.real A) := hB_eq
      _ = Real.exp (-d₁) * ((P₁.real S)⁻¹ * P₁.real A) := by ring
  exact hne (by linarith [Real.exp_injective (mul_right_cancel₀ hfac_ne hexp_eq)])

/-- Proportional-hazards benchmark: $\mathrm{Exp}(\theta)$ has proportional-hazards multiplier
$\theta > 0$ relative to $\mathrm{Exp}(1)$. -/
theorem hasProportionalHazards_expMeasure_one {θ : ℝ} (hθ : 0 < θ) :
    HasProportionalHazards (expMeasure θ) (expMeasure 1) θ := by
  simpa using hasProportionalHazards_expMeasure one_pos hθ
/-- For every $\theta \ne 1$, $\mathrm{Exp}(1) \ne \mathrm{Exp}(\theta)$. -/
theorem expMeasure_one_ne_of_ne {θ : ℝ} (hθ : θ ≠ 1) : expMeasure 1 ≠ expMeasure θ := fun heq ↦ by
  rcases le_or_gt θ 0 with hle | hgt
  · rw [expMeasure_of_nonpos hle] at heq; let _ := isProbabilityMeasure_expMeasure one_pos
    have huniv := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) heq; simp at huniv
  · have hcum := congrArg (fun μ : Measure ℝ ↦ cumHazardFun μ 1) heq
    rw [cumHazardFun_expMeasure_of_nonneg one_pos zero_le_one,
      cumHazardFun_expMeasure_of_nonneg hgt zero_le_one] at hcum
    exact hθ (by linarith)
/-- Under any truncation horizon $b > 0$, the conditional laws of $\mathrm{Exp}(1)$ and
$\mathrm{Exp}(\theta)$ ($\theta > 0$, $\theta \ne 1$) on $(-\infty, b)$ remain distinct. -/
theorem cond_expMeasure_one_Iio_ne {θ b : ℝ} (hθ : 0 < θ) (hne : θ ≠ 1) (hb : 0 < b) :
    ProbabilityTheory.cond (expMeasure 1) (Set.Iio b) ≠
      ProbabilityTheory.cond (expMeasure θ) (Set.Iio b) := by
  let _ := isProbabilityMeasure_expMeasure one_pos; let _ := isProbabilityMeasure_expMeasure hθ
  refine cond_ne_of_exp_survival_Ioc measurableSet_Iio (expMeasure_Iio_pos hθ hb)
    (u := 0) (v := b / 3) (w := 2 * b / 3) (a₀ := 0) (a₁ := 0) (d₀ := b / 3) (d₁ := θ * (b / 3))
    (by linarith) (by linarith) (fun _ hx ↦ Set.mem_Iio.mpr (by linarith [hx.2]))
    (by positivity) (fun hd ↦ hne (by nlinarith)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [survivalFun_expMeasure_of_nonneg one_pos le_rfl]; simp
  · rw [survivalFun_expMeasure_of_nonneg one_pos (by positivity)]; congr 1; ring
  · rw [survivalFun_expMeasure_of_nonneg one_pos (by positivity)]; congr 1; ring
  · rw [survivalFun_expMeasure_of_nonneg hθ le_rfl]; simp
  · rw [survivalFun_expMeasure_of_nonneg hθ (by positivity)]; congr 1; ring
  · rw [survivalFun_expMeasure_of_nonneg hθ (by positivity)]; congr 1; ring

private lemma not_hasProportionalHazards_of_cumHazard {μ : Measure ℝ} {r t₁ t₂ c₁ c₂ : ℝ}
    (hr : 0 < r) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hc₁ : cumHazardFun μ t₁ = c₁) (hc₂ : cumHazardFun μ t₂ = c₂)
    (hne : c₁ * t₂ ≠ c₂ * t₁) (θ : ℝ) : ¬ HasProportionalHazards μ (expMeasure r) θ := fun h ↦ by
  have e₁ := h.cumHazardFun_eq t₁; have e₂ := h.cumHazardFun_eq t₂
  rw [hc₁, cumHazardFun_expMeasure_of_nonneg hr ht₁] at e₁
  rw [hc₂, cumHazardFun_expMeasure_of_nonneg hr ht₂] at e₂
  exact hne (by rw [e₁, e₂]; ring)

/-- Real-valued density $f(t) = \mathbf{1}_{(0, \infty)}(t)\, h(t) \exp(-\Lambda(t))$ associated
with hazard function $h$ and cumulative hazard $\Lambda$. -/
noncomputable def survivalDensity (h Λ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then h t * Real.exp (-Λ t) else 0
theorem survivalDensity_def (h Λ : ℝ → ℝ) (t : ℝ) :
    survivalDensity h Λ t = if 0 < t then h t * Real.exp (-Λ t) else 0 := by rfl
private lemma measurable_survivalDensity {h Λ : ℝ → ℝ} (hh : Measurable h) (hΛ : Continuous Λ) :
    Measurable (survivalDensity h Λ) :=
  (hh.mul hΛ.measurable.neg.exp).ite measurableSet_Ioi measurable_const
private lemma survivalDensity_nonneg {h Λ : ℝ → ℝ} (hh : ∀ t > 0, 0 ≤ h t) (t : ℝ) :
    0 ≤ survivalDensity h Λ t := by
  rw [survivalDensity_def]; split_ifs with ht <;> [exact mul_nonneg (hh t ht) (Real.exp_pos _).le;
    exact le_rfl]

private def ValidSurvivalHazard (h Λ h_r : ℝ → ℝ) (r C : ℝ) : Prop :=
  0 < r ∧ 0 ≤ C ∧ Measurable h ∧ Continuous Λ ∧ (∀ t ≤ 0, Λ t = 0) ∧
    (∀ t > 0, 0 ≤ h t) ∧ (∀ t > 0, h t ≤ C * r) ∧ (∀ t ≥ 0, r * t ≤ Λ t) ∧
    (∀ᵐ t ∂volume, 0 < t → h t = h_r t) ∧ ∀ x > 0, HasDerivWithinAt Λ (h_r x) (Set.Ioi x) x

private lemma integrable_survivalDensity_mul_pow {h Λ h_r : ℝ → ℝ} {r C : ℝ}
    (hv : ValidSurvivalHazard h Λ h_r r C) (n : ℕ) :
    Integrable (fun t : ℝ ↦ survivalDensity h Λ t * t ^ n) volume := by
  rcases hv with ⟨hr, hC, hh, hΛ, _, hh_nn, hh_le, hΛ_ge, _, _⟩
  have hexp : IntegrableOn (fun x : ℝ ↦ (r * Real.exp (-(r * x))) * x ^ n) (Set.Ioi 0) volume := by
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr (fun x : ℝ ↦ x ^ n)).mp
        (TauCeti.Probability.integrable_pow_expMeasure hr n)
  have hdom : Integrable
      ((Set.Ioi (0 : ℝ)).indicator fun x ↦ C * ((r * Real.exp (-(r * x))) * x ^ n)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (hexp.const_mul C)
  refine hdom.mono'
    (((measurable_survivalDensity hh hΛ).mul (measurable_id.pow_const n)).aestronglyMeasurable)
    (ae_of_all _ fun t ↦ ?_)
  by_cases ht : 0 < t
  · have hnn := mul_nonneg (survivalDensity_nonneg (Λ := Λ) hh_nn t) (pow_nonneg ht.le n)
    rw [Real.norm_of_nonneg hnn, Set.indicator_of_mem ht, survivalDensity_def, ite_eq_left ht]
    have hmul : h t * Real.exp (-Λ t) ≤ (C * r) * Real.exp (-(r * t)) :=
      mul_le_mul (hh_le t ht) (Real.exp_le_exp.mpr (neg_le_neg (hΛ_ge t ht.le)))
        (Real.exp_pos _).le (mul_nonneg hC hr.le)
    calc h t * Real.exp (-Λ t) * t ^ n
        ≤ (C * r) * Real.exp (-(r * t)) * t ^ n :=
          mul_le_mul_of_nonneg_right hmul (pow_nonneg ht.le n)
      _ = C * ((r * Real.exp (-(r * t))) * t ^ n) := by ring
  · rw [survivalDensity_def, ite_eq_right ht, zero_mul, norm_zero, Set.indicator_of_notMem ht]

private lemma intervalIntegral_survivalDensity_eq {h Λ h_r : ℝ → ℝ} {b : ℝ}
    (hint0 : Integrable (survivalDensity h Λ) volume) (hΛ : Continuous Λ) (hΛ0 : Λ 0 = 0)
    (hae : ∀ᵐ t ∂volume, 0 < t → h t = h_r t)
    (hd : ∀ x > 0, HasDerivWithinAt Λ (h_r x) (Set.Ioi x) x) (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..b, survivalDensity h Λ t = 1 - Real.exp (-Λ b) := by
  let f' : ℝ → ℝ := fun t ↦ h_r t * Real.exp (-Λ t)
  have hae_uIoc : ∀ᵐ t ∂(volume.restrict (Set.uIoc 0 b)), survivalDensity h Λ t = f' t := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_uIoc] with t ht hmem
    rw [Set.uIoc_of_le hb] at hmem; rw [survivalDensity_def, ite_eq_left hmem.1, ht hmem.1]
  have hcongr : ∫ t in (0 : ℝ)..b, survivalDensity h Λ t = ∫ t in (0 : ℝ)..b, f' t :=
    intervalIntegral.integral_congr_ae (hae.mono fun t ht hmem ↦ by
      rw [Set.uIoc_of_le hb] at hmem; rw [survivalDensity_def, ite_eq_left hmem.1, ht hmem.1])
  let G : ℝ → ℝ := fun t ↦ 1 - Real.exp (-Λ t)
  have hG_deriv : ∀ x ∈ Set.Ioo 0 b, HasDerivWithinAt G (f' x) (Set.Ioi x) x := fun x hx ↦
    (((hd x hx.1).fun_neg.exp).const_sub 1).congr_deriv (by simp [f']; ring)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb
    (continuous_const.sub (Real.continuous_exp.comp hΛ.neg)).continuousOn hG_deriv
    (hint0.intervalIntegrable.congr_ae hae_uIoc)]; simp [hΛ0]

private lemma ValidSurvivalHazard.isProbabilityMeasure {h Λ h_r : ℝ → ℝ} {r C : ℝ}
    (hv : ValidSurvivalHazard h Λ h_r r C) :
    IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal (survivalDensity h Λ t)) := by
  have hint : Integrable (survivalDensity h Λ) volume := by
    simpa using integrable_survivalDensity_mul_pow hv 0
  rcases hv with ⟨hr, _, _, hΛ, hΛ_np, hh_nn, _, hΛ_ge, hae, hd⟩
  have hIoi_eq : ∫ t in Set.Ioi (0 : ℝ), survivalDensity h Λ t = ∫ t, survivalDensity h Λ t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      rw [survivalDensity_def, ite_eq_right (show ¬ 0 < t from ht)]
  have htend1 := intervalIntegral_tendsto_integral_Ioi 0 hint.integrableOn tendsto_id
  have hΛ_top : Tendsto Λ atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_of_mem (Ici_mem_atTop (0 : ℝ)) fun t ht ↦ hΛ_ge t ht)
      (tendsto_id.const_mul_atTop hr)
  have htend2 : Tendsto (fun b : ℝ ↦ 1 - Real.exp (-Λ b)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hΛ_top))
  have hint_eq_one : ∫ t, survivalDensity h Λ t = 1 := by
    rw [← hIoi_eq]; exact tendsto_nhds_unique htend1 (htend2.congr'
      (eventually_of_mem (Ici_mem_atTop (0 : ℝ)) fun b hb ↦
        (intervalIntegral_survivalDensity_eq hint hΛ (hΛ_np 0 le_rfl) hae hd hb).symm))
  refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (survivalDensity_nonneg hh_nn)),
    hint_eq_one, ENNReal.ofReal_one]

private lemma ValidSurvivalHazard.integrable_sq {h Λ h_r : ℝ → ℝ} {r C : ℝ}
    (hv : ValidSurvivalHazard h Λ h_r r C) :
    Integrable (fun t : ℝ ↦ t ^ 2)
      (volume.withDensity fun t ↦ ENNReal.ofReal (survivalDensity h Λ t)) := by
  have hint2 := integrable_survivalDensity_mul_pow hv 2
  rcases hv with ⟨_, _, hh, hΛ, _, hh_nn, _, _, _, _⟩
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_survivalDensity hh hΛ).aemeasurable (ae_of_all _ (survivalDensity_nonneg hh_nn))]
  simpa only [smul_eq_mul] using hint2
private lemma withDensity_survivalDensity_Iic_nonpos {h Λ : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) :
    (volume.withDensity fun t ↦ ENNReal.ofReal (survivalDensity h Λ t)) (Set.Iic x) = 0 := by
  rw [withDensity_apply _ measurableSet_Iic]
  refine (setLIntegral_congr_fun measurableSet_Iic fun t (ht : t ≤ x) ↦ ?_).trans lintegral_zero
  rw [survivalDensity_def, ite_eq_right (not_lt.mpr (ht.trans hx)), ENNReal.ofReal_zero]

private lemma ValidSurvivalHazard.survivalFun_eq {h Λ h_r : ℝ → ℝ} {r C : ℝ}
    (hv : ValidSurvivalHazard h Λ h_r r C) (x : ℝ) :
    survivalFun (volume.withDensity fun t ↦ ENNReal.ofReal (survivalDensity h Λ t)) x =
      Real.exp (-Λ x) := by
  let μ := volume.withDensity fun t ↦ ENNReal.ofReal (survivalDensity h Λ t)
  let _ : IsProbabilityMeasure μ := hv.isProbabilityMeasure
  have hint : Integrable (survivalDensity h Λ) volume := by
    simpa using integrable_survivalDensity_mul_pow hv 0
  rcases hv with ⟨_, _, hh, hΛ, hΛ_np, hh_nn, _, _, hae, hd⟩
  rcases le_or_gt x 0 with hx | hx
  · rw [survivalFun_eq_one_of_measure_Iic_eq_zero (withDensity_survivalDensity_Iic_nonpos hx),
      hΛ_np x hx, neg_zero, Real.exp_zero]
  · have hcdf0 : cdf μ 0 = 0 := by
      rw [cdf_eq_real, measureReal_def, withDensity_survivalDensity_Iic_nonpos le_rfl,
        ENNReal.toReal_zero]
    have hdiff := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity (μ := μ) rfl
      (measurable_survivalDensity hh hΛ).aemeasurable
      (ae_of_all _ (survivalDensity_nonneg hh_nn)) 0 x
    rw [hcdf0, sub_zero, intervalIntegral_survivalDensity_eq hint hΛ (hΛ_np 0 le_rfl)
      hae hd hx.le] at hdiff
    rw [survivalFun_def, hdiff, sub_sub_cancel]

private lemma hasDerivWithinAt_Ici_of_Ico {f g : ℝ → ℝ} {g' x b : ℝ} (hxb : x < b)
    (hd : HasDerivAt g g' x) (heq : ∀ u ∈ Set.Ico x b, f u = g u) :
    HasDerivWithinAt f g' (Set.Ici x) x :=
  hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem (eventually_of_mem (Ico_mem_nhdsGE hxb) heq)
    le_rfl

/-- Cure benchmark Group-1 hazard $\lambda_1(t) = 0.5 - 0.1 t$ on $[0, 5]$ and $0$ otherwise. -/
noncomputable def cureHazard1 (t : ℝ) : ℝ := if 0 ≤ t ∧ t ≤ 5 then 0.5 - 0.1 * t else 0
theorem cureHazard1_def (t : ℝ) : cureHazard1 t = if 0 ≤ t ∧ t ≤ 5 then 0.5 - 0.1 * t else 0 := by
  rfl
/-- Cure benchmark Group-1 cumulative hazard $\Lambda_1(t) = \int_0^t \lambda_1(s)\,\mathrm{d}s$. -/
noncomputable def cureCumHazard1 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 5 then 0.5 * t - 0.05 * t ^ 2 else 1.25
theorem cureCumHazard1_def (t : ℝ) :
    cureCumHazard1 t = if t ≤ 0 then 0 else if t ≤ 5 then 0.5 * t - 0.05 * t ^ 2 else 1.25 := by
  rfl
/-- Cure benchmark Group-0 exponential law $\mathrm{Exp}(0.5)$. -/
noncomputable def cureLaw0 : Measure ℝ := expMeasure 0.5
theorem cureLaw0_def : cureLaw0 = expMeasure 0.5 := by rfl
/-- Cure benchmark Group-1 Borel probability law placing uncured failure density on $(0, 5]$ and
the cured mass $e^{-1.25}$ at the study horizon $100$. -/
noncomputable def cureLaw1 : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (survivalDensity cureHazard1 cureCumHazard1 t)) +
    ENNReal.ofReal (Real.exp (-1.25)) • Measure.dirac 100
theorem cureLaw1_def :
    cureLaw1 =
      volume.withDensity (fun t ↦ ENNReal.ofReal (survivalDensity cureHazard1 cureCumHazard1 t)) +
        ENNReal.ofReal (Real.exp (-1.25)) • Measure.dirac 100 := by rfl

/-- `cureLaw0` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureCureLaw0 : IsProbabilityMeasure cureLaw0 :=
  isProbabilityMeasure_expMeasure (by norm_num)
/-- `cureLaw0` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassCureLaw0 : NullSingletonClass cureLaw0 := by
  rw [cureLaw0_def]; infer_instance
/-- `cureLaw0` assigns zero mass to `(-∞, 0]`. -/
theorem cureLaw0_Iic_zero : cureLaw0 (Set.Iic 0) = 0 := by
  rw [cureLaw0_def]; exact expMeasure_Iic_zero 0.5
/-- Finite second moment of `cureLaw0`. -/
theorem integrable_sq_cureLaw0 : Integrable (fun t : ℝ ↦ t ^ 2) cureLaw0 := by
  rw [cureLaw0_def]; exact TauCeti.Probability.integrable_pow_expMeasure (by norm_num) 2
/-- Strict positivity of `survivalFun cureLaw0` across `ℝ`. -/
theorem survivalFun_cureLaw0_pos (t : ℝ) : 0 < survivalFun cureLaw0 t := by
  rw [cureLaw0_def]; exact survivalFun_expMeasure_pos (by norm_num) t

private lemma measurable_cureHazard1 : Measurable cureHazard1 := by
  unfold cureHazard1
  exact Measurable.ite (measurableSet_Ici.inter measurableSet_Iic) (by fun_prop) measurable_const
private lemma continuous_cureCumHazard1 : Continuous cureCumHazard1 := by
  unfold cureCumHazard1
  refine Continuous.if_le continuous_const (Continuous.if_le (by fun_prop) continuous_const
    continuous_id continuous_const fun x hx ↦ by rw [hx]; norm_num)
    continuous_id continuous_const fun x hx ↦ by rw [hx]; simp
private lemma cureHazard1_nonneg {t : ℝ} : 0 ≤ cureHazard1 t := by
  rw [cureHazard1_def]; split_ifs with ht <;> [linarith [ht.2]; exact le_rfl]

private lemma hasDerivWithinAt_Ici_cureCumHazard1 {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt cureCumHazard1 (cureHazard1 x) (Set.Ici x) x := by
  by_cases h5 : x < 5
  · have hd : HasDerivAt (fun s : ℝ ↦ 0.5 * s - 0.05 * s ^ 2) (cureHazard1 x) x :=
      (((hasDerivAt_id x).const_mul (0.5 : ℝ)).sub
        ((hasDerivAt_pow 2 x).const_mul (0.05 : ℝ))).congr_deriv (by
          rw [cureHazard1_def, ite_eq_left ⟨hx, h5.le⟩]; ring)
    refine hasDerivWithinAt_Ici_of_Ico h5 hd fun u hu ↦ ?_
    rcases (hx.trans hu.1).eq_or_lt with hu0 | hu0
    · rw [← hu0, cureCumHazard1_def]; simp
    · rw [cureCumHazard1_def, ite_eq_right (not_le.mpr hu0), ite_eq_left hu.2.le]
  · have h5le : 5 ≤ x := not_lt.mp h5
    have hd : HasDerivAt (fun _ : ℝ ↦ (1.25 : ℝ)) (cureHazard1 x) x := by
      have hz : cureHazard1 x = 0 := by
        rw [cureHazard1_def]; rcases h5le.eq_or_lt with rfl | hgt
        · norm_num
        · exact ite_eq_right fun h ↦ hgt.not_ge h.2
      rw [hz]; exact hasDerivAt_const x (1.25 : ℝ)
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (eventually_of_mem self_mem_nhdsWithin fun u (hu : x ≤ u) ↦ ?_) le_rfl
    rcases (h5le.trans hu).eq_or_lt with h_eq | hgt
    · rw [← h_eq, cureCumHazard1_def]; norm_num
    · rw [cureCumHazard1_def, ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt)]

private lemma integrable_cureDensity_mul_pow (n : ℕ) :
    Integrable (fun t : ℝ ↦ survivalDensity cureHazard1 cureCumHazard1 t * t ^ n) volume := by
  have hdom : Integrable ((Set.Ioc (0 : ℝ) 5).indicator fun _ ↦ (0.5 : ℝ) * 5 ^ n) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  refine hdom.mono'
    (((measurable_survivalDensity measurable_cureHazard1 continuous_cureCumHazard1).mul
      (measurable_id.pow_const n)).aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 5
  · have hnn := mul_nonneg (survivalDensity_nonneg (h := cureHazard1) (Λ := cureCumHazard1)
      (fun _ _ ↦ cureHazard1_nonneg) t) (pow_nonneg ht.1.le n)
    rw [Real.norm_of_nonneg hnn, Set.indicator_of_mem ht, survivalDensity_def, ite_eq_left ht.1,
      cureHazard1_def, ite_eq_left ⟨ht.1.le, ht.2⟩, cureCumHazard1_def,
      ite_eq_right (not_le.mpr ht.1), ite_eq_left ht.2]
    have hq : 0 ≤ 0.5 * t - 0.05 * t ^ 2 := by nlinarith [ht.1, ht.2]
    have hexp : Real.exp (-(0.5 * t - 0.05 * t ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsub : (0.5 - 0.1 * t) * Real.exp (-(0.5 * t - 0.05 * t ^ 2)) ≤ 0.5 :=
      (mul_le_of_le_one_right (by linarith [ht.2]) hexp).trans (by linarith [ht.1])
    exact mul_le_mul hsub (pow_le_pow_left₀ ht.1.le ht.2 n) (pow_nonneg ht.1.le n) (by norm_num)
  · have h0 : survivalDensity cureHazard1 cureCumHazard1 t * t ^ n = 0 := by
      rw [survivalDensity_def]; split_ifs with hpos
      · rw [cureHazard1_def, ite_eq_right (fun h ↦ ht ⟨hpos, h.2⟩), zero_mul, zero_mul]
      · rw [zero_mul]
    rw [h0, norm_zero, Set.indicator_of_notMem ht]

private lemma setIntegral_cureDensity_Iic {x : ℝ} (hx0 : 0 ≤ x) :
    ∫ t in Set.Iic x, survivalDensity cureHazard1 cureCumHazard1 t =
      1 - Real.exp (-cureCumHazard1 x) := by
  have hint0 : Integrable (survivalDensity cureHazard1 cureCumHazard1) volume := by
    simpa using integrable_cureDensity_mul_pow 0
  have heq : ∫ t in Set.Iic x, survivalDensity cureHazard1 cureCumHazard1 t =
      ∫ t in (0 : ℝ)..x, survivalDensity cureHazard1 cureCumHazard1 t := by
    rw [intervalIntegral.integral_of_le hx0, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ≤ x
    · by_cases hp : 0 < t <;> simp [ht, hp, survivalDensity_def]
    · simp [ht]
  rw [heq, intervalIntegral_survivalDensity_eq hint0 continuous_cureCumHazard1
    (by simp [cureCumHazard1_def]) (ae_of_all _ fun _ _ ↦ rfl)
    (fun _ hy ↦ (hasDerivWithinAt_Ici_cureCumHazard1 hy.le).mono Set.Ioi_subset_Ici_self) hx0]
private lemma integral_cureDensity_univ :
    ∫ t, survivalDensity cureHazard1 cureCumHazard1 t = 1 - Real.exp (-1.25) := by
  have heq : ∫ t, survivalDensity cureHazard1 cureCumHazard1 t =
      ∫ t in Set.Iic (5 : ℝ), survivalDensity cureHazard1 cureCumHazard1 t :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      rw [survivalDensity_def]; split_ifs with hpos
      · rw [cureHazard1_def, ite_eq_right (fun h ↦ ht h.2), zero_mul]
      · rfl).symm
  rw [heq, setIntegral_cureDensity_Iic (by norm_num), cureCumHazard1_def]; norm_num

/-- `cureLaw1` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureCureLaw1 : IsProbabilityMeasure cureLaw1 := by
  refine ⟨?_⟩; have hint : Integrable (survivalDensity cureHazard1 cureCumHazard1) volume := by
    simpa using integrable_cureDensity_mul_pow 0
  rw [cureLaw1_def, FunLike.coe_add, Pi.add_apply, smul_apply,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (survivalDensity_nonneg fun _ _ ↦ cureHazard1_nonneg)),
    integral_cureDensity_univ, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
      (Real.exp_pos _).le]; norm_num
/-- `cureLaw1` assigns zero mass to `(-∞, 0]`. -/
theorem cureLaw1_Iic_zero : cureLaw1 (Set.Iic 0) = 0 := by
  rw [cureLaw1_def, FunLike.coe_add, Pi.add_apply, smul_apply,
    withDensity_survivalDensity_Iic_nonpos le_rfl, Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator_of_notMem (by norm_num), smul_zero, zero_add]
/-- Restricted to `(-∞, 100)`, `cureLaw1` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_restrict_cureLaw1_Iio_hundred :
    NullSingletonClass (cureLaw1.restrict (Set.Iio 100)) := by
  have heq : cureLaw1.restrict (Set.Iio 100) =
      (volume.withDensity fun t ↦
        ENNReal.ofReal (survivalDensity cureHazard1 cureCumHazard1 t)).restrict (Set.Iio 100) := by
    rw [cureLaw1_def, Measure.restrict_add, Measure.restrict_smul]
    have hdir : (Measure.dirac (100 : ℝ)).restrict (Set.Iio 100) = 0 :=
      Measure.restrict_eq_zero.mpr (by
        rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem (by simp)])
    rw [hdir, smul_zero, add_zero]
  rw [heq]; infer_instance
/-- Finite second moment of `cureLaw1`. -/
theorem integrable_sq_cureLaw1 : Integrable (fun t : ℝ ↦ t ^ 2) cureLaw1 := by
  rw [cureLaw1_def]; refine Integrable.add_measure ?_ ?_
  · rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_survivalDensity measurable_cureHazard1 continuous_cureCumHazard1).aemeasurable
      (ae_of_all _ (survivalDensity_nonneg fun _ _ ↦ cureHazard1_nonneg))]
    simpa only [smul_eq_mul] using integrable_cureDensity_mul_pow 2
  · exact (integrable_dirac (a := (100 : ℝ)) (f := fun t : ℝ ↦ t ^ 2) (by simp)).smul_measure
      ENNReal.ofReal_ne_top

/-- Closed-form survival function $S_1(t) = \exp(-\Lambda_1(t))$ of `cureLaw1` on $(-\infty, 100)$,
exhibiting the cure plateau $S_1(t) = e^{-1.25}$ across $[5, 100)$. -/
theorem survivalFun_cureLaw1_of_lt_hundred {t : ℝ} (ht : t < 100) :
    survivalFun cureLaw1 t = Real.exp (-cureCumHazard1 t) := by
  have hint : Integrable (survivalDensity cureHazard1 cureCumHazard1) volume := by
    simpa using integrable_cureDensity_mul_pow 0
  have hdirac : Measure.dirac (100 : ℝ) (Set.Iic t) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_notMem (by simp [not_le.mpr ht])]
  have hcdf : cdf cureLaw1 t = ∫ s in Set.Iic t, survivalDensity cureHazard1 cureCumHazard1 s := by
    rw [cdf_eq_real, measureReal_def, cureLaw1_def, FunLike.coe_add, Pi.add_apply, smul_apply,
      hdirac, smul_zero, add_zero, ← measureReal_def,
      TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ (survivalDensity_nonneg fun _ _ ↦ cureHazard1_nonneg)) measurableSet_Iic
        hint.aemeasurable.restrict]
  rw [survivalFun_def, hcdf]
  rcases le_or_gt t 0 with ht0 | ht0
  · have hzero : ∫ s in Set.Iic t, survivalDensity cureHazard1 cureCumHazard1 s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s (hs : s ≤ t) ↦ by
        rw [survivalDensity_def, ite_eq_right (not_lt.mpr (hs.trans ht0))]
    rw [hzero, cureCumHazard1_def, ite_eq_left ht0, neg_zero, Real.exp_zero, sub_zero]
  · rw [setIntegral_cureDensity_Iic ht0.le, sub_sub_cancel]
/-- Strict positivity of `survivalFun cureLaw1` at every $t < 100$. -/
theorem survivalFun_cureLaw1_pos_of_lt_hundred {t : ℝ} (ht : t < 100) :
    0 < survivalFun cureLaw1 t := by
  rw [survivalFun_cureLaw1_of_lt_hundred ht]; exact Real.exp_pos _

/-- Hazard-integral representation $S_1(t) = \exp(-\int_0^t \lambda_1(s)\,\mathrm{d}s)$ of
`cureLaw1` across $[0, 100)$. -/
theorem survivalFun_cureLaw1_eq_exp_neg_integral {t : ℝ} (ht0 : 0 ≤ t) (ht100 : t < 100) :
    survivalFun cureLaw1 t = Real.exp (-∫ s in (0 : ℝ)..t, cureHazard1 s) := by
  rw [survivalFun_cureLaw1_of_lt_hundred ht100]; congr 2
  have hint : IntervalIntegrable cureHazard1 volume 0 t := by
    rw [intervalIntegrable_iff]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (0.5 : ℝ))).mono'
      measurable_cureHazard1.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg cureHazard1_nonneg, cureHazard1_def]
    split_ifs with hs <;> [linarith [hs.1]; norm_num]
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht0
    continuous_cureCumHazard1.continuousOn
    (fun x hx ↦ (hasDerivWithinAt_Ici_cureCumHazard1 hx.1.le).mono Set.Ioi_subset_Ici_self) hint,
    show cureCumHazard1 0 = 0 by simp [cureCumHazard1_def], sub_zero]

/-- The two cure-benchmark populations satisfy `cureLaw0 ≠ cureLaw1`. -/
theorem cureLaw0_ne_cureLaw1 : cureLaw0 ≠ cureLaw1 := fun h ↦ by
  have h5 := congrArg (fun μ : Measure ℝ ↦ survivalFun μ 5) h
  rw [cureLaw0_def, survivalFun_expMeasure_of_nonneg (by norm_num) (by norm_num),
    survivalFun_cureLaw1_of_lt_hundred (by norm_num), cureCumHazard1_def] at h5
  norm_num [Real.exp_injective.eq_iff] at h5
/-- Non-proportionality of the cure-benchmark survival laws (`cureLaw1` vs `cureLaw0`). -/
theorem not_hasProportionalHazards_cureLaw (θ : ℝ) :
    ¬ HasProportionalHazards cureLaw1 cureLaw0 θ := by
  rw [cureLaw0_def]
  refine not_hasProportionalHazards_of_cumHazard (t₁ := 5) (t₂ := 10) (c₁ := 1.25) (c₂ := 1.25)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) θ <;>
  · rw [cumHazardFun_def, survivalFun_cureLaw1_of_lt_hundred (by norm_num), Real.log_exp, neg_neg,
      cureCumHazard1_def]; norm_num
/-- Positive observation-region mass `0 < cureLaw0 (Set.Iio 10)`. -/
theorem cureLaw0_Iio_ten_pos : 0 < cureLaw0 (Set.Iio 10) := by
  rw [cureLaw0_def]; exact expMeasure_Iio_pos (by norm_num) (by norm_num)
/-- Positive observation-region mass `0 < cureLaw1 (Set.Iio 10)`. -/
theorem cureLaw1_Iio_ten_pos : 0 < cureLaw1 (Set.Iio 10) :=
  measure_Iio_pos_of_survivalFun_lt_one (a := 5) (by norm_num) (by
    rw [survivalFun_cureLaw1_of_lt_hundred (by norm_num), cureCumHazard1_def]
    exact Real.exp_lt_one_iff.mpr (by norm_num))
/-- Under $\mathrm{Uniform}(0, 10)$ right censoring, the conditional laws of `cureLaw0` and
`cureLaw1` on `Set.Iio 10` are distinct. -/
theorem cond_cureLaw0_Iio_ten_ne_cond_cureLaw1 :
    ProbabilityTheory.cond cureLaw0 (Set.Iio 10) ≠
      ProbabilityTheory.cond cureLaw1 (Set.Iio 10) := fun heq ↦ by
  have hsub : Set.Ioc (5 : ℝ) 6 ⊆ Set.Iio 10 := fun _ hx ↦ hx.2.trans_lt (by norm_num)
  have hval := congrArg (fun μ : Measure ℝ ↦ μ.real (Set.Ioc 5 6)) heq
  rw [cond_measureReal_of_subset cureLaw0 measurableSet_Iio hsub,
    cond_measureReal_of_subset cureLaw1 measurableSet_Iio hsub,
    measureReal_Ioc_eq_survivalFun_sub cureLaw0 (by norm_num),
    measureReal_Ioc_eq_survivalFun_sub cureLaw1 (by norm_num),
    survivalFun_cureLaw1_of_lt_hundred (by norm_num),
    survivalFun_cureLaw1_of_lt_hundred (by norm_num)] at hval
  have hc1 : cureCumHazard1 5 = 1.25 ∧ cureCumHazard1 6 = 1.25 := by
    rw [cureCumHazard1_def, cureCumHazard1_def]; constructor <;> norm_num
  rw [hc1.1, hc1.2, sub_self, mul_zero] at hval
  have hS0 : 0 < cureLaw0.real (Set.Iio 10) :=
    ENNReal.toReal_pos cureLaw0_Iio_ten_pos.ne' (measure_ne_top _ _)
  have hdiff0 : 0 < survivalFun cureLaw0 5 - survivalFun cureLaw0 6 := by
    rw [cureLaw0_def, survivalFun_expMeasure_of_nonneg (by norm_num) (by norm_num),
      survivalFun_expMeasure_of_nonneg (by norm_num) (by norm_num), sub_pos]
    exact Real.exp_lt_exp.mpr (by norm_num)
  linarith [mul_pos (inv_pos.mpr hS0) hdiff0]

/-- Multimodality Group-1 hazard $\lambda_1(t)$ (extended by $0.5$ on $(5, \infty)$). -/
noncomputable def multimodalHazard1 (t : ℝ) : ℝ :=
  if t < 0 then 0 else if t ≤ 1 then 0.2 + 0.1 * t else if t ≤ 2 then 0.5
  else if t ≤ 3 then 0.2 + 0.1 * (t - 2) else if t ≤ 4 then 0.5
  else if t ≤ 5 then 0.2 + 0.1 * (t - 4) else 0.5
theorem multimodalHazard1_def (t : ℝ) :
    multimodalHazard1 t = if t < 0 then 0 else if t ≤ 1 then 0.2 + 0.1 * t else if t ≤ 2 then 0.5
      else if t ≤ 3 then 0.2 + 0.1 * (t - 2) else if t ≤ 4 then 0.5
      else if t ≤ 5 then 0.2 + 0.1 * (t - 4) else 0.5 := by rfl
/-- Multimodality Group-1 cumulative hazard $\Lambda_1(t) = \int_0^t \lambda_1(s)\,\mathrm{d}s$. -/
noncomputable def multimodalCumHazard1 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then 0.2 * t + 0.05 * t ^ 2
  else if t ≤ 2 then 0.25 + 0.5 * (t - 1)
  else if t ≤ 3 then 0.75 + 0.2 * (t - 2) + 0.05 * (t - 2) ^ 2
  else if t ≤ 4 then 1 + 0.5 * (t - 3)
  else if t ≤ 5 then 1.5 + 0.2 * (t - 4) + 0.05 * (t - 4) ^ 2
  else 1.75 + 0.5 * (t - 5)
theorem multimodalCumHazard1_def (t : ℝ) :
    multimodalCumHazard1 t = if t ≤ 0 then 0 else if t ≤ 1 then 0.2 * t + 0.05 * t ^ 2
      else if t ≤ 2 then 0.25 + 0.5 * (t - 1)
      else if t ≤ 3 then 0.75 + 0.2 * (t - 2) + 0.05 * (t - 2) ^ 2
      else if t ≤ 4 then 1 + 0.5 * (t - 3)
      else if t ≤ 5 then 1.5 + 0.2 * (t - 4) + 0.05 * (t - 4) ^ 2
      else 1.75 + 0.5 * (t - 5) := by rfl
/-- Multimodality Group-0 exponential law $\mathrm{Exp}(0.45)$. -/
noncomputable def multimodalLaw0 : Measure ℝ := expMeasure 0.45
theorem multimodalLaw0_def : multimodalLaw0 = expMeasure 0.45 := by rfl
/-- Multimodality Group-1 atomless Borel probability law on $[0, \infty)$. -/
noncomputable def multimodalLaw1 : Measure ℝ :=
  volume.withDensity fun t ↦
    ENNReal.ofReal (survivalDensity multimodalHazard1 multimodalCumHazard1 t)
theorem multimodalLaw1_def :
    multimodalLaw1 = volume.withDensity fun t ↦
      ENNReal.ofReal (survivalDensity multimodalHazard1 multimodalCumHazard1 t) := by rfl

private noncomputable def multimodalHazard1Right (t : ℝ) : ℝ :=
  if t < 1 then 0.2 + 0.1 * t else if t < 2 then 0.5
  else if t < 3 then 0.2 + 0.1 * (t - 2) else if t < 4 then 0.5
  else if t < 5 then 0.2 + 0.1 * (t - 4) else 0.5
private lemma measurable_multimodalHazard1 : Measurable multimodalHazard1 := by
  unfold multimodalHazard1
  exact Measurable.ite measurableSet_Iio measurable_const <|
    Measurable.ite measurableSet_Iic (by fun_prop) <|
    Measurable.ite measurableSet_Iic measurable_const <|
    Measurable.ite measurableSet_Iic (by fun_prop) <|
    Measurable.ite measurableSet_Iic measurable_const <|
    Measurable.ite measurableSet_Iic (by fun_prop) measurable_const
private lemma continuous_multimodalCumHazard1 : Continuous multimodalCumHazard1 := by
  unfold multimodalCumHazard1
  refine Continuous.if_le continuous_const (Continuous.if_le (by fun_prop)
    (Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop)
      (Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop)
        continuous_id continuous_const fun x hx ↦ by rw [hx]; norm_num)
        continuous_id continuous_const fun x hx ↦ by rw [hx]; norm_num)
      continuous_id continuous_const fun x hx ↦ by rw [hx]; norm_num)
    continuous_id continuous_const fun x hx ↦ by rw [hx]; norm_num)
    continuous_id continuous_const fun x hx ↦ by rw [hx]; norm_num)
    continuous_id continuous_const fun x hx ↦ by rw [hx]; simp
private lemma multimodalHazard1_bounds {t : ℝ} (ht : 0 < t) :
    0 ≤ multimodalHazard1 t ∧ multimodalHazard1 t ≤ (2.5 : ℝ) * (0.2 : ℝ) := by
  rw [multimodalHazard1_def, ite_eq_right (not_lt.mpr ht.le)]
  split_ifs <;> constructor <;> linarith
private lemma multimodalCumHazard1_ge {t : ℝ} (ht : 0 ≤ t) :
    (0.2 : ℝ) * t ≤ multimodalCumHazard1 t := by
  rw [multimodalCumHazard1_def]; rcases ht.eq_or_lt with rfl | hpos
  · simp
  · rw [ite_eq_right (not_le.mpr hpos)]; split_ifs <;> nlinarith

private lemma ae_multimodalHazard1_eq_right :
    ∀ᵐ t ∂volume, 0 < t → multimodalHazard1 t = multimodalHazard1Right t := by
  filter_upwards [compl_mem_ae_iff.mpr (Finset.measure_zero ({1, 2, 3, 4, 5} : Finset ℝ) volume)]
    with t ht hpos
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at ht
  rcases ht with ⟨h1, h2, h3, h4, h5⟩
  rw [multimodalHazard1_def, multimodalHazard1Right, ite_eq_right (not_lt.mpr hpos.le)]
  by_cases c1 : t < 1 <;> [simp [c1, c1.le]; skip]
  have g1 : ¬ t ≤ 1 := fun hle ↦ c1 (hle.lt_of_ne h1)
  by_cases c2 : t < 2 <;> [simp [g1, c1, c2, c2.le]; skip]
  have g2 : ¬ t ≤ 2 := fun hle ↦ c2 (hle.lt_of_ne h2)
  by_cases c3 : t < 3 <;> [simp [g1, c1, g2, c2, c3, c3.le]; skip]
  have g3 : ¬ t ≤ 3 := fun hle ↦ c3 (hle.lt_of_ne h3)
  by_cases c4 : t < 4 <;> [simp [g1, c1, g2, c2, g3, c3, c4, c4.le]; skip]
  have g4 : ¬ t ≤ 4 := fun hle ↦ c4 (hle.lt_of_ne h4)
  by_cases c5 : t < 5 <;> [simp [g1, c1, g2, c2, g3, c3, g4, c4, c5, c5.le];
    simp [g1, c1, g2, c2, g3, c3, g4, c4, show ¬ t ≤ 5 from fun hle ↦ c5 (hle.lt_of_ne h5), c5]]

private lemma hasDerivAt_quad_ramp (a b x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a + 0.2 * (u - b) + 0.05 * (u - b) ^ 2) (0.2 + 0.1 * (x - b)) x := by
  have hlin : HasDerivAt (fun u : ℝ ↦ u - b) 1 x := (hasDerivAt_id x).sub_const b
  exact (((hlin.const_mul (0.2 : ℝ)).const_add a).add
    ((hlin.pow 2).const_mul (0.05 : ℝ))).congr_deriv (by ring)
private lemma hasDerivAt_lin_plateau (a b x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a + 0.5 * (u - b)) 0.5 x :=
  (((hasDerivAt_id x).sub_const b).const_mul (0.5 : ℝ)).const_add a |>.congr_deriv (by ring)

private lemma hasDerivWithinAt_multimodalCumHazard1 {x : ℝ} (hx : 0 < x) :
    HasDerivWithinAt multimodalCumHazard1 (multimodalHazard1Right x) (Set.Ioi x) x := by
  refine (?_ : HasDerivWithinAt multimodalCumHazard1 (multimodalHazard1Right x) (Set.Ici x) x).mono
    Set.Ioi_subset_Ici_self
  unfold multimodalHazard1Right
  by_cases h1 : x < 1
  · rw [ite_eq_left h1]
    exact hasDerivWithinAt_Ici_of_Ico h1 ((hasDerivAt_quad_ramp 0 0 x).congr_deriv (by ring))
      fun u hu ↦ by
        rw [multimodalCumHazard1_def, ite_eq_right (not_le.mpr (hx.trans_le hu.1)),
          ite_eq_left hu.2.le]; ring
  · rw [ite_eq_right h1]; by_cases h2 : x < 2
    · rw [ite_eq_left h2]
      refine hasDerivWithinAt_Ici_of_Ico h2 (hasDerivAt_lin_plateau 0.25 1 x) fun u hu ↦ ?_
      rcases ((not_lt.mp h1).trans hu.1).eq_or_lt with h_eq | h_lt
      · rw [← h_eq, multimodalCumHazard1_def]; norm_num
      · rw [multimodalCumHazard1_def, ite_eq_right (by linarith), ite_eq_right (not_le.mpr h_lt),
          ite_eq_left hu.2.le]
    · rw [ite_eq_right h2]; by_cases h3 : x < 3
      · rw [ite_eq_left h3]
        refine hasDerivWithinAt_Ici_of_Ico h3 (hasDerivAt_quad_ramp 0.75 2 x) fun u hu ↦ ?_
        rcases ((not_lt.mp h2).trans hu.1).eq_or_lt with h_eq | h_lt
        · rw [← h_eq, multimodalCumHazard1_def]; norm_num
        · rw [multimodalCumHazard1_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
            ite_eq_right (not_le.mpr h_lt), ite_eq_left hu.2.le]
      · rw [ite_eq_right h3]; by_cases h4 : x < 4
        · rw [ite_eq_left h4]
          refine hasDerivWithinAt_Ici_of_Ico h4 (hasDerivAt_lin_plateau 1 3 x) fun u hu ↦ ?_
          rcases ((not_lt.mp h3).trans hu.1).eq_or_lt with h_eq | h_lt
          · rw [← h_eq, multimodalCumHazard1_def]; norm_num
          · rw [multimodalCumHazard1_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
              ite_eq_right (by linarith), ite_eq_right (not_le.mpr h_lt), ite_eq_left hu.2.le]
        · rw [ite_eq_right h4]; by_cases h5 : x < 5
          · rw [ite_eq_left h5]
            refine hasDerivWithinAt_Ici_of_Ico h5 (hasDerivAt_quad_ramp 1.5 4 x) fun u hu ↦ ?_
            rcases ((not_lt.mp h4).trans hu.1).eq_or_lt with h_eq | h_lt
            · rw [← h_eq, multimodalCumHazard1_def]; norm_num
            · rw [multimodalCumHazard1_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
                ite_eq_right (by linarith), ite_eq_right (by linarith),
                ite_eq_right (not_le.mpr h_lt), ite_eq_left hu.2.le]
          · rw [ite_eq_right h5]
            refine (hasDerivAt_lin_plateau 1.75 5 x).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
              (eventually_of_mem self_mem_nhdsWithin fun u (hu : x ≤ u) ↦ ?_) le_rfl
            rcases ((not_lt.mp h5).trans hu).eq_or_lt with h_eq | h_lt
            · rw [← h_eq, multimodalCumHazard1_def]; norm_num
            · rw [multimodalCumHazard1_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
                ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
                ite_eq_right (not_le.mpr h_lt)]

private lemma validSurvivalHazard_multimodal :
    ValidSurvivalHazard multimodalHazard1 multimodalCumHazard1 multimodalHazard1Right 0.2 2.5 :=
  ⟨by norm_num, by norm_num, measurable_multimodalHazard1, continuous_multimodalCumHazard1,
    fun s hs ↦ by rw [multimodalCumHazard1_def, ite_eq_left hs],
    fun _ hs ↦ (multimodalHazard1_bounds hs).1, fun _ hs ↦ (multimodalHazard1_bounds hs).2,
    fun _ hs ↦ multimodalCumHazard1_ge hs, ae_multimodalHazard1_eq_right,
    fun _ hx ↦ hasDerivWithinAt_multimodalCumHazard1 hx⟩

/-- `multimodalLaw0` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureMultimodalLaw0 : IsProbabilityMeasure multimodalLaw0 :=
  isProbabilityMeasure_expMeasure (by norm_num)
/-- `multimodalLaw0` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassMultimodalLaw0 : NullSingletonClass multimodalLaw0 := by
  rw [multimodalLaw0_def]; infer_instance
/-- `multimodalLaw1` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureMultimodalLaw1 : IsProbabilityMeasure multimodalLaw1 :=
  validSurvivalHazard_multimodal.isProbabilityMeasure
/-- `multimodalLaw1` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassMultimodalLaw1 : NullSingletonClass multimodalLaw1 := by
  rw [multimodalLaw1_def]; infer_instance
/-- `multimodalLaw0` assigns zero mass to `(-∞, 0]`. -/
theorem multimodalLaw0_Iic_zero : multimodalLaw0 (Set.Iic 0) = 0 := by
  rw [multimodalLaw0_def]; exact expMeasure_Iic_zero 0.45
/-- `multimodalLaw1` assigns zero mass to `(-∞, 0]`. -/
theorem multimodalLaw1_Iic_zero : multimodalLaw1 (Set.Iic 0) = 0 := by
  rw [multimodalLaw1_def]; exact withDensity_survivalDensity_Iic_nonpos le_rfl
/-- Finite second moment of `multimodalLaw0`. -/
theorem integrable_sq_multimodalLaw0 : Integrable (fun t : ℝ ↦ t ^ 2) multimodalLaw0 := by
  rw [multimodalLaw0_def]; exact TauCeti.Probability.integrable_pow_expMeasure (by norm_num) 2
/-- Finite second moment of `multimodalLaw1`. -/
theorem integrable_sq_multimodalLaw1 : Integrable (fun t : ℝ ↦ t ^ 2) multimodalLaw1 :=
  validSurvivalHazard_multimodal.integrable_sq
/-- Closed-form survival function $S_1(t) = \exp(-\Lambda_1(t))$ of `multimodalLaw1` on `ℝ`. -/
theorem survivalFun_multimodalLaw1 (t : ℝ) :
    survivalFun multimodalLaw1 t = Real.exp (-multimodalCumHazard1 t) :=
  validSurvivalHazard_multimodal.survivalFun_eq t
/-- Strict positivity of `survivalFun multimodalLaw0` across `ℝ`. -/
theorem survivalFun_multimodalLaw0_pos (t : ℝ) : 0 < survivalFun multimodalLaw0 t := by
  rw [multimodalLaw0_def]; exact survivalFun_expMeasure_pos (by norm_num) t
/-- Strict positivity of `survivalFun multimodalLaw1` across `ℝ`. -/
theorem survivalFun_multimodalLaw1_pos (t : ℝ) : 0 < survivalFun multimodalLaw1 t := by
  rw [survivalFun_multimodalLaw1]; exact Real.exp_pos _

/-- The two multimodality-benchmark populations satisfy `multimodalLaw0 ≠ multimodalLaw1`. -/
theorem multimodalLaw0_ne_multimodalLaw1 : multimodalLaw0 ≠ multimodalLaw1 := fun h ↦ by
  have h1 := congrArg (fun μ : Measure ℝ ↦ survivalFun μ 1) h
  rw [multimodalLaw0_def, survivalFun_expMeasure_of_nonneg (by norm_num) (by norm_num),
    survivalFun_multimodalLaw1, multimodalCumHazard1_def] at h1
  norm_num [Real.exp_injective.eq_iff] at h1
/-- Non-proportionality of the multimodality-benchmark survival laws. -/
theorem not_hasProportionalHazards_multimodalLaw (θ : ℝ) :
    ¬ HasProportionalHazards multimodalLaw1 multimodalLaw0 θ := by
  rw [multimodalLaw0_def]
  refine not_hasProportionalHazards_of_cumHazard (t₁ := 1) (t₂ := 2) (c₁ := 0.25) (c₂ := 0.75)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) θ <;>
  · rw [cumHazardFun_def, survivalFun_multimodalLaw1, Real.log_exp, neg_neg,
      multimodalCumHazard1_def]; norm_num
/-- Positive observation-region mass `0 < multimodalLaw0 (Set.Iio 10)`. -/
theorem multimodalLaw0_Iio_ten_pos : 0 < multimodalLaw0 (Set.Iio 10) := by
  rw [multimodalLaw0_def]; exact expMeasure_Iio_pos (by norm_num) (by norm_num)
/-- Positive observation-region mass `0 < multimodalLaw1 (Set.Iio 10)`. -/
theorem multimodalLaw1_Iio_ten_pos : 0 < multimodalLaw1 (Set.Iio 10) :=
  measure_Iio_pos_of_survivalFun_lt_one (a := 1) (by norm_num) (by
    rw [survivalFun_multimodalLaw1, multimodalCumHazard1_def]
    exact Real.exp_lt_one_iff.mpr (by norm_num))
/-- Under $\mathrm{Uniform}(0, 10)$ right censoring, the conditional laws of `multimodalLaw0` and
`multimodalLaw1` on `Set.Iio 10` are distinct. -/
theorem cond_multimodalLaw0_Iio_ten_ne_cond_multimodalLaw1 :
    ProbabilityTheory.cond multimodalLaw0 (Set.Iio 10) ≠
      ProbabilityTheory.cond multimodalLaw1 (Set.Iio 10) := by
  refine cond_ne_of_exp_survival_Ioc measurableSet_Iio multimodalLaw1_Iio_ten_pos
    (u := 5) (v := 6) (w := 7) (a₀ := 2.25) (a₁ := 1.75) (d₀ := 0.45) (d₁ := 0.5)
    (by norm_num) (by norm_num) (fun _ hx ↦ hx.2.trans_lt (by norm_num))
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [multimodalLaw0_def, survivalFun_expMeasure_of_nonneg (by norm_num) (by norm_num)]; norm_num
  · rw [multimodalLaw0_def, survivalFun_expMeasure_of_nonneg (by norm_num) (by norm_num)]; norm_num
  · rw [multimodalLaw0_def, survivalFun_expMeasure_of_nonneg (by norm_num) (by norm_num)]; norm_num
  · rw [survivalFun_multimodalLaw1, multimodalCumHazard1_def]; norm_num
  · rw [survivalFun_multimodalLaw1, multimodalCumHazard1_def]; norm_num
  · rw [survivalFun_multimodalLaw1, multimodalCumHazard1_def]; norm_num

/-- Delayed-effect Group-1 hazard $\lambda_1(t) = 0.6 - 0.1 t$ on $[0, 5]$ and $0.1$ on
$(5, \infty)$. -/
noncomputable def delayedHazard1 (t : ℝ) : ℝ :=
  if t < 0 then 0 else if t ≤ 5 then 0.6 - 0.1 * t else 0.1
theorem delayedHazard1_def (t : ℝ) :
    delayedHazard1 t = if t < 0 then 0 else if t ≤ 5 then 0.6 - 0.1 * t else 0.1 := by rfl
/-- Delayed-effect Group-1 cumulative hazard $\Lambda_1(t) = \int_0^t \lambda_1(s)\,\mathrm{d}s$. -/
noncomputable def delayedCumHazard1 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 5 then 0.6 * t - 0.05 * t ^ 2 else 1.75 + 0.1 * (t - 5)
theorem delayedCumHazard1_def (t : ℝ) :
    delayedCumHazard1 t =
      if t ≤ 0 then 0 else if t ≤ 5 then 0.6 * t - 0.05 * t ^ 2 else 1.75 + 0.1 * (t - 5) := by rfl
/-- Delayed-effect Group-0 exponential law $\mathrm{Exp}(0.4)$. -/
noncomputable def delayedLaw0 : Measure ℝ := expMeasure 0.4
theorem delayedLaw0_def : delayedLaw0 = expMeasure 0.4 := by rfl
/-- Delayed-effect Group-1 atomless Borel probability law on $[0, \infty)$. -/
noncomputable def delayedLaw1 : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (survivalDensity delayedHazard1 delayedCumHazard1 t)
theorem delayedLaw1_def :
    delayedLaw1 = volume.withDensity fun t ↦
      ENNReal.ofReal (survivalDensity delayedHazard1 delayedCumHazard1 t) := by rfl

private lemma measurable_delayedHazard1 : Measurable delayedHazard1 := by
  unfold delayedHazard1
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iic (by fun_prop) measurable_const)
private lemma continuous_delayedCumHazard1 : Continuous delayedCumHazard1 := by
  unfold delayedCumHazard1
  refine Continuous.if_le continuous_const (Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_id continuous_const fun x hx ↦ by rw [hx]; norm_num)
    continuous_id continuous_const fun x hx ↦ by rw [hx]; simp
private lemma delayedHazard1_bounds {t : ℝ} (ht : 0 < t) :
    0 ≤ delayedHazard1 t ∧ delayedHazard1 t ≤ (6 : ℝ) * (0.1 : ℝ) := by
  rw [delayedHazard1_def, ite_eq_right (not_lt.mpr ht.le)]; split_ifs <;> constructor <;> linarith
private lemma delayedCumHazard1_ge {t : ℝ} (ht : 0 ≤ t) :
    (0.1 : ℝ) * t ≤ delayedCumHazard1 t := by
  rw [delayedCumHazard1_def]; rcases ht.eq_or_lt with rfl | hpos
  · simp
  · rw [ite_eq_right (not_le.mpr hpos)]; split_ifs <;> nlinarith

private lemma hasDerivWithinAt_Ici_delayedCumHazard1 {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt delayedCumHazard1 (delayedHazard1 x) (Set.Ici x) x := by
  by_cases h5 : x < 5
  · have hd : HasDerivAt (fun u : ℝ ↦ 0.6 * u - 0.05 * u ^ 2) (delayedHazard1 x) x := by
      rw [delayedHazard1_def, ite_eq_right (not_lt.mpr hx), ite_eq_left h5.le]
      exact (((hasDerivAt_id x).const_mul (0.6 : ℝ)).sub
        ((hasDerivAt_pow 2 x).const_mul (0.05 : ℝ))).congr_deriv (by ring)
    refine hasDerivWithinAt_Ici_of_Ico h5 hd fun u hu ↦ ?_
    rcases (hx.trans hu.1).eq_or_lt with hu0 | hu0
    · rw [← hu0, delayedCumHazard1_def]; simp
    · rw [delayedCumHazard1_def, ite_eq_right (not_le.mpr hu0), ite_eq_left hu.2.le]
  · have hx5 : 5 ≤ x := not_lt.mp h5
    have hval : delayedHazard1 x = 0.1 := by
      rw [delayedHazard1_def, ite_eq_right (not_lt.mpr hx)]
      rcases hx5.eq_or_lt with rfl | hgt <;> [norm_num; simp [not_le.mpr hgt]]
    have hd : HasDerivAt (fun u : ℝ ↦ 1.75 + 0.1 * (u - 5)) (delayedHazard1 x) x := by
      rw [hval]
      exact (((hasDerivAt_id x).sub_const 5).const_mul (0.1 : ℝ)).const_add 1.75
        |>.congr_deriv (by ring)
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (eventually_of_mem self_mem_nhdsWithin fun u (hu : x ≤ u) ↦ ?_) le_rfl
    rcases (hx5.trans hu).eq_or_lt with h_eq | hu5
    · rw [← h_eq, delayedCumHazard1_def]; norm_num
    · rw [delayedCumHazard1_def, ite_eq_right (by linarith), ite_eq_right (not_le.mpr hu5)]

private lemma validSurvivalHazard_delayed :
    ValidSurvivalHazard delayedHazard1 delayedCumHazard1 delayedHazard1 0.1 6 :=
  ⟨by norm_num, by norm_num, measurable_delayedHazard1, continuous_delayedCumHazard1,
    fun s hs ↦ by rw [delayedCumHazard1_def, ite_eq_left hs],
    fun _ hs ↦ (delayedHazard1_bounds hs).1, fun _ hs ↦ (delayedHazard1_bounds hs).2,
    fun _ hs ↦ delayedCumHazard1_ge hs, ae_of_all _ fun _ _ ↦ rfl,
    fun _ hx ↦ (hasDerivWithinAt_Ici_delayedCumHazard1 hx.le).mono Set.Ioi_subset_Ici_self⟩

/-- `delayedLaw0` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureDelayedLaw0 : IsProbabilityMeasure delayedLaw0 :=
  isProbabilityMeasure_expMeasure (by norm_num)
/-- `delayedLaw0` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassDelayedLaw0 : NullSingletonClass delayedLaw0 := by
  rw [delayedLaw0_def]; infer_instance
/-- `delayedLaw1` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureDelayedLaw1 : IsProbabilityMeasure delayedLaw1 :=
  validSurvivalHazard_delayed.isProbabilityMeasure
/-- `delayedLaw1` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassDelayedLaw1 : NullSingletonClass delayedLaw1 := by
  rw [delayedLaw1_def]; infer_instance
/-- `delayedLaw0` assigns zero mass to `(-∞, 0]`. -/
theorem delayedLaw0_Iic_zero : delayedLaw0 (Set.Iic 0) = 0 := by
  rw [delayedLaw0_def]; exact expMeasure_Iic_zero 0.4
/-- `delayedLaw1` assigns zero mass to `(-∞, 0]`. -/
theorem delayedLaw1_Iic_zero : delayedLaw1 (Set.Iic 0) = 0 := by
  rw [delayedLaw1_def]; exact withDensity_survivalDensity_Iic_nonpos le_rfl
/-- Finite second moment of `delayedLaw0`. -/
theorem integrable_sq_delayedLaw0 : Integrable (fun t : ℝ ↦ t ^ 2) delayedLaw0 := by
  rw [delayedLaw0_def]; exact TauCeti.Probability.integrable_pow_expMeasure (by norm_num) 2
/-- Finite second moment of `delayedLaw1`. -/
theorem integrable_sq_delayedLaw1 : Integrable (fun t : ℝ ↦ t ^ 2) delayedLaw1 :=
  validSurvivalHazard_delayed.integrable_sq
/-- Closed-form survival function $S_1(t) = \exp(-\Lambda_1(t))$ of `delayedLaw1` on `ℝ`. -/
theorem survivalFun_delayedLaw1 (t : ℝ) :
    survivalFun delayedLaw1 t = Real.exp (-delayedCumHazard1 t) :=
  validSurvivalHazard_delayed.survivalFun_eq t
/-- Strict positivity of `survivalFun delayedLaw0` across `ℝ`. -/
theorem survivalFun_delayedLaw0_pos (t : ℝ) : 0 < survivalFun delayedLaw0 t := by
  rw [delayedLaw0_def]; exact survivalFun_expMeasure_pos (by norm_num) t
/-- Strict positivity of `survivalFun delayedLaw1` across `ℝ`. -/
theorem survivalFun_delayedLaw1_pos (t : ℝ) : 0 < survivalFun delayedLaw1 t := by
  rw [survivalFun_delayedLaw1]; exact Real.exp_pos _

/-- Exact right-hand hazard rate `hazardRate delayedLaw1 t = delayedHazard1 t` on $[0, \infty)$. -/
theorem hazardRate_delayedLaw1 {t : ℝ} (ht : 0 ≤ t) :
    hazardRate delayedLaw1 t = delayedHazard1 t := by
  have hcum : cumHazardFun delayedLaw1 = delayedCumHazard1 := by
    ext u; rw [cumHazardFun_def, survivalFun_delayedLaw1, Real.log_exp, neg_neg]
  rw [hazardRate_def, hcum]
  exact (hasDerivWithinAt_Ici_delayedCumHazard1 ht).derivWithin (uniqueDiffWithinAt_Ici t)
/-- Hazard-crossing property of the delayed-effect benchmark:
$\lambda_1(0) = 0.6 > 0.4 = \lambda_0(0)$, $\lambda_1(2) = 0.4 = \lambda_0(2)$, and
$\lambda_1(5) = 0.1 < 0.4 = \lambda_0(5)$. -/
theorem delayedLaw_hazardRate_crossing :
    hazardRate delayedLaw0 0 < hazardRate delayedLaw1 0 ∧
      hazardRate delayedLaw1 2 = hazardRate delayedLaw0 2 ∧
      hazardRate delayedLaw1 5 < hazardRate delayedLaw0 5 := by
  rw [delayedLaw0_def, hazardRate_expMeasure (by norm_num) le_rfl,
    hazardRate_expMeasure (by norm_num) (by norm_num : (0 : ℝ) ≤ 2),
    hazardRate_expMeasure (by norm_num) (by norm_num : (0 : ℝ) ≤ 5),
    hazardRate_delayedLaw1 le_rfl, hazardRate_delayedLaw1 (by norm_num),
    hazardRate_delayedLaw1 (by norm_num), delayedHazard1_def, delayedHazard1_def,
    delayedHazard1_def]; norm_num
/-- The two delayed-effect populations satisfy `delayedLaw0 ≠ delayedLaw1`. -/
theorem delayedLaw0_ne_delayedLaw1 : delayedLaw0 ≠ delayedLaw1 := fun h ↦ by
  have h0 := congrArg (fun μ : Measure ℝ ↦ hazardRate μ 0) h
  linarith [delayedLaw_hazardRate_crossing.1]
/-- Non-proportionality of the delayed-effect benchmark survival laws. -/
theorem not_hasProportionalHazards_delayedLaw (θ : ℝ) :
    ¬ HasProportionalHazards delayedLaw1 delayedLaw0 θ := by
  rw [delayedLaw0_def]
  refine not_hasProportionalHazards_of_cumHazard (t₁ := 1) (t₂ := 5) (c₁ := 0.55) (c₂ := 1.75)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) θ <;>
  · rw [cumHazardFun_def, survivalFun_delayedLaw1, Real.log_exp, neg_neg,
      delayedCumHazard1_def]; norm_num
/-- Positive observation-region mass `0 < delayedLaw0 (Set.Iio 15)`. -/
theorem delayedLaw0_Iio_fifteen_pos : 0 < delayedLaw0 (Set.Iio 15) := by
  rw [delayedLaw0_def]; exact expMeasure_Iio_pos (by norm_num) (by norm_num)
/-- Positive observation-region mass `0 < delayedLaw1 (Set.Iio 15)`. -/
theorem delayedLaw1_Iio_fifteen_pos : 0 < delayedLaw1 (Set.Iio 15) :=
  measure_Iio_pos_of_survivalFun_lt_one (a := 1) (by norm_num) (by
    rw [survivalFun_delayedLaw1, delayedCumHazard1_def]
    exact Real.exp_lt_one_iff.mpr (by norm_num))
/-- Under $\mathrm{Uniform}(0, 15)$ right censoring, the conditional laws of `delayedLaw0` and
`delayedLaw1` on `Set.Iio 15` are distinct. -/
theorem cond_delayedLaw0_Iio_fifteen_ne_cond_delayedLaw1 :
    ProbabilityTheory.cond delayedLaw0 (Set.Iio 15) ≠
      ProbabilityTheory.cond delayedLaw1 (Set.Iio 15) := by
  refine cond_ne_of_exp_survival_Ioc measurableSet_Iio delayedLaw1_Iio_fifteen_pos
    (u := 5) (v := 6) (w := 7) (a₀ := 2) (a₁ := 1.75) (d₀ := 0.4) (d₁ := 0.1)
    (by norm_num) (by norm_num) (fun _ hx ↦ hx.2.trans_lt (by norm_num))
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [delayedLaw0_def, survivalFun_expMeasure_of_nonneg (by norm_num) (by norm_num)]; norm_num
  · rw [delayedLaw0_def, survivalFun_expMeasure_of_nonneg (by norm_num) (by norm_num)]; norm_num
  · rw [delayedLaw0_def, survivalFun_expMeasure_of_nonneg (by norm_num) (by norm_num)]; norm_num
  · rw [survivalFun_delayedLaw1, delayedCumHazard1_def]; norm_num
  · rw [survivalFun_delayedLaw1, delayedCumHazard1_def]; norm_num
  · rw [survivalFun_delayedLaw1, delayedCumHazard1_def]; norm_num

end BenchmarkModels

end Papers.arxiv_1901_00833

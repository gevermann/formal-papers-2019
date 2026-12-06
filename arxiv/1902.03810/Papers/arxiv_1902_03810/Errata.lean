module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlina Jordanova, "Tails and
   probabilities for p-outside values", arXiv:1902.03810, https://arxiv.org/abs/1902.03810.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_1902_03810.ParticularLaws3
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_1902_03810.InvariancePower
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Independence.InfinitePi

/-!
# Counterexamples for Statement Discrepancies in `arXiv:1902.03810`

Explicit counterexamples on absolutely continuous probability laws satisfying every standing and
local hypothesis of Pavlina Jordanova, *Tails and probabilities for $p$-outside values*
(`arXiv:1902.03810`, `May_2019_Tails_and_probabilities_for_p_outliers.tex`) for all fifteen
statement discrepancies documented in `README.md` (`## Formalization Notes`).

## Source correspondence

* Section 2, Theorem 2(k) (lines 268–273):
  `Papers.arxiv_1902_03810.errata_rightTruncated_rightOutsideProb_ne_unclamped`
* Section 2, Theorem 2(m, n) (lines 298, 306, 314, 321):
  `Papers.arxiv_1902_03810.errata_power_and_exp_leftFence_neg`
* Section 2, Theorem 3(c) (line 369, Eq. (18)):
  `Papers.arxiv_1902_03810.errata_power_rightOutsideProb_ne_zero`
* Section 3, Exponential (lines 391–396):
  `Papers.arxiv_1902_03810.errata_expMeasure_leftOutsideProb_ne_uncomplemented`
* Section 3, Generalized Pareto (Eq. (19), lines 425, 426–435):
  `Papers.arxiv_1902_03810.errata_generalizedParetoMeasure_leftOutsideProb`
* Section 3, Fréchet (line 521):
  `Papers.arxiv_1902_03810.errata_frechetScaleMeasure_rightOutsideProb_ne_uncomplemented`
* Section 3, Gumbel (line 567):
  `Papers.arxiv_1902_03810.errata_gumbelMeasure_leftOutsideProb_ne_base_self`
* Section 3, Logistic (line 582):
  `Papers.arxiv_1902_03810.errata_logisticMeasure_quarter_rightOutsideProb`
* Section 3, Log-logistic (lines 600–602):
  `Papers.arxiv_1902_03810.errata_logLogisticMeasure_leftOutsideProb_threshold`
* Section 3, Reverse Burr (Eq. (25), lines 661–665):
  `Papers.arxiv_1902_03810.errata_reverseBurrMeasure_rightOutsideProb`
* Section 3, Gompertz (Eq. (26), line 705):
  `Papers.arxiv_1902_03810.errata_gompertzMeasure_quarter_leftOutsideProb_pos`
* Section 3, $H_4$ law (lines 768–775):
  `Papers.arxiv_1902_03810.errata_h4Measure_rightOutsideProb`
* Section 4, Lemma 1(iii) (line 894):
  `Papers.arxiv_1902_03810.errata_frechet_orderStatistic_index`
* Section 4, Lemma 1(vii) (lines 928–946):
  `Papers.arxiv_1902_03810.errata_outsideCount_pmf_double_integral`
* Section 4, Theorem 5 (Eqs. (34)–(35), lines 976–986):
  `Papers.arxiv_1902_03810.errata_asymptotic_fences_abs_and_expectation`
-/

public section

noncomputable section

namespace Papers.arxiv_1902_03810

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

private lemma log_four_thirds_bounds :
    (1 / 4 : ℝ) ≤ Real.log (4 / 3) ∧ Real.log (4 / 3) ≤ 1 / 3 := by
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]⟩
  have hinv : Real.log (4 / 3 : ℝ) = -Real.log (3 / 4 : ℝ) := by
    rw [show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]

private lemma log_four_bounds : (1 : ℝ) < Real.log 4 ∧ Real.log 4 < 3 / 2 := by
  refine ⟨(Real.lt_log_iff_exp_lt (by norm_num)).mpr
    (lt_trans Real.exp_one_lt_d9 (by norm_num)), ?_⟩
  have hlt := Real.log_lt_log (by norm_num) (by norm_num : (4 : ℝ) < (9 / 8 : ℝ) ^ (12 : ℕ))
  rw [Real.log_pow] at hlt
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]

/-! ### Counterexamples for Monotone Transforms and Truncation -/

/-- For the unit exponential law right-truncated at `u = log 2` (with lower reference `l = 0 < u`)
at `p = 1 / 4`, the cumulative distribution function is continuous with `0 < F(u)`, `F(l) < 1`, and
`F(l) ≠ F(u)`, and `rightOutsideProb (cond μ (Iio u)) (1 / 4) = 0`, whereas the unclamped
expression `1 - F(R_{RT}) / F(u)` evaluates to `-747 / 1372 < 0`. -/
theorem errata_rightTruncated_rightOutsideProb_ne_unclamped :
    let μ := expMeasure 1
    let u := Real.log 2
    let p : ℝ := 1 / 4
    let rRT := (1 / p) * μ.quantile ((1 - p) * cdf μ u) -
      ((1 - p) / p) * μ.quantile (p * cdf μ u)
    Continuous (cdf μ) ∧ (0 : ℝ) < u ∧ 0 < cdf μ u ∧ cdf μ 0 < 1 ∧ cdf μ 0 ≠ cdf μ u ∧
      rightOutsideProb (cond μ (Iio u)) p = 0 ∧
      1 - cdf μ rRT / cdf μ u = -747 / 1372 ∧
      rightOutsideProb (cond μ (Iio u)) p ≠ 1 - cdf μ rRT / cdf μ u := by
  intro μ u p rRT
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  have hcont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  have hu_pos : (0 : ℝ) < u := Real.log_pos (by norm_num)
  have hcdf_u : cdf μ u = 1 / 2 := by
    rw [cdf_expMeasure_eq one_pos, ite_eq_left hu_pos.le, one_mul, Real.exp_neg,
      Real.exp_log (by norm_num)]; norm_num
  have hcdf_0 : cdf μ 0 = 0 := by
    rw [cdf_expMeasure_eq one_pos, ite_eq_left le_rfl, mul_zero, neg_zero, Real.exp_zero, sub_self]
  have hrRT : rRT = Real.log (2744 / 625) := by
    dsimp [rRT, p]
    rw [hcdf_u, quantile_expMeasure one_pos ⟨by norm_num, by norm_num⟩,
      quantile_expMeasure one_pos ⟨by norm_num, by norm_num⟩, div_one, div_one,
      show (1 - (1 - (1 / 4 : ℝ)) * (1 / 2)) = (8 / 5 : ℝ)⁻¹ by norm_num,
      show (1 - (1 / 4 : ℝ) * (1 / 2)) = (8 / 7 : ℝ)⁻¹ by norm_num,
      Real.log_inv, Real.log_inv, neg_neg, neg_neg,
      show (1 / (1 / 4 : ℝ)) * Real.log (8 / 5) = Real.log ((8 / 5 : ℝ) ^ (4 : ℕ)) by
        rw [Real.log_pow]; norm_num,
      show ((1 - (1 / 4 : ℝ)) / (1 / 4)) * Real.log (8 / 7) = Real.log ((8 / 7 : ℝ) ^ (3 : ℕ)) by
        rw [Real.log_pow]; norm_num,
      ← Real.log_div (by positivity) (by positivity)]
    congr 1; norm_num
  have hcdf_rRT : cdf μ rRT = 2119 / 2744 := by
    rw [cdf_expMeasure_eq one_pos, ite_eq_left (hrRT ▸ (Real.log_pos (by norm_num)).le), hrRT,
      one_mul, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hprob : rightOutsideProb (cond μ (Iio u)) p = 0 := by
    rw [rightOutsideProb_cond_Iio hcont (by linarith [hcdf_u]) (by norm_num) (by norm_num)]
    change 1 - min (cdf μ u) (cdf μ rRT) / cdf μ u = 0
    rw [hcdf_u, hcdf_rRT, min_eq_left (by norm_num)]; norm_num
  have hunclamped : 1 - cdf μ rRT / cdf μ u = -747 / 1372 := by rw [hcdf_rRT, hcdf_u]; norm_num
  exact ⟨hcont, hu_pos, by linarith [hcdf_u], by linarith [hcdf_0],
    by rw [hcdf_0, hcdf_u]; norm_num, hprob, hunclamped, by rw [hprob, hunclamped]; norm_num⟩

/-- For the positive law `μ = expMeasure 1` at `p = 1 / 4`, the transformed left fences of `X ^ 2`
(`α = 2 > 0`), `2 ^ X` (`a = 2 > 1`), and `4 ^ X` (`a = 4 > 1`) are strictly negative while their
left `1/4`-outside probabilities equal `0`; at `a = 4`, the unguarded expression
`F(log_4((1/p) 4^{F^←(p)} - ((1-p)/p) 4^{F^←(1-p)}))` is strictly positive (`≠ 0`). -/
theorem errata_power_and_exp_leftFence_neg :
    let μ := expMeasure 1
    let p : ℝ := 1 / 4
    (∀ᵐ x ∂μ, 0 < x) ∧ Continuous (cdf μ) ∧
      (1 / p) * (μ.quantile p) ^ (2 : ℝ) - ((1 - p) / p) * (μ.quantile (1 - p)) ^ (2 : ℝ) < 0 ∧
      leftOutsideProb (μ.map (· ^ (2 : ℝ))) p = 0 ∧
      (1 / p) * (2 : ℝ) ^ (μ.quantile p) - ((1 - p) / p) * (2 : ℝ) ^ (μ.quantile (1 - p)) < 0 ∧
      leftOutsideProb (μ.map ((2 : ℝ) ^ ·)) p = 0 ∧
      leftOutsideProb (μ.map ((4 : ℝ) ^ ·)) p ≠
        cdf μ (Real.logb 4 ((1 / p) * (4 : ℝ) ^ (μ.quantile p) -
          ((1 - p) / p) * (4 : ℝ) ^ (μ.quantile (1 - p)))) := by
  intro μ p
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  have hpos : ∀ᵐ x ∂μ, 0 < x := ae_pos_expMeasure 1
  have hcont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  have hqp : μ.quantile p = Real.log (4 / 3) := by
    rw [quantile_expMeasure one_pos ⟨by norm_num, by norm_num⟩, div_one,
      show (1 - p) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hq1p : μ.quantile (1 - p) = Real.log 4 := by
    rw [quantile_expMeasure one_pos ⟨by norm_num, by norm_num⟩, div_one,
      show (1 - (1 - p)) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hl43 := log_four_thirds_bounds
  have hl4 := log_four_bounds
  have hpow_neg :
      (1 / p) * (μ.quantile p) ^ (2 : ℝ) - ((1 - p) / p) * (μ.quantile (1 - p)) ^ (2 : ℝ) < 0 := by
    rw [hqp, hq1p, Real.rpow_two, Real.rpow_two]; dsimp [p]
    linarith [pow_le_pow_left₀ (by linarith) hl43.2 2,
      pow_lt_pow_left₀ hl4.1 zero_le_one (by norm_num : 2 ≠ 0)]
  have hpow_prob : leftOutsideProb (μ.map (· ^ (2 : ℝ))) p = 0 := by
    rw [leftOutsideProb_map_rpow_of_pos hcont hpos (by norm_num) (by norm_num) (by norm_num),
      ite_eq_right (not_lt.mpr hpow_neg.le)]
  have hexp_bound : ∀ (a b : ℝ), 1 < a → 0 < b → (a ^ (1 / 3 : ℝ)) ^ (3 : ℕ) < b ^ 3 →
      4 * a ^ Real.log (4 / 3) - 3 * a ^ Real.log 4 < 4 * b - 3 * a := by
    intro a b ha hb_pos hb3
    have h1 := Real.rpow_le_rpow_of_exponent_le ha.le hl43.2
    have h2 := (pow_lt_pow_iff_left₀ (by positivity) hb_pos.le (by norm_num : 3 ≠ 0)).mp hb3
    have h3 : a < a ^ Real.log 4 := by simpa using Real.rpow_lt_rpow_of_exponent_lt ha hl4.1
    linarith
  have hexp2_neg :
      (1 / p) * (2 : ℝ) ^ (μ.quantile p) - ((1 - p) / p) * (2 : ℝ) ^ (μ.quantile (1 - p)) < 0 := by
    rw [hqp, hq1p]; dsimp [p]
    linarith [hexp_bound 2 (4 / 3) (by norm_num) (by norm_num) (by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]; norm_num)]
  have hexp2_prob : leftOutsideProb (μ.map ((2 : ℝ) ^ ·)) p = 0 := by
    rw [leftOutsideProb_map_rpow_base_of_one_lt hcont (by norm_num) (by norm_num) (by norm_num),
      ite_eq_right (not_lt.mpr hexp2_neg.le)]
  have hexp4_lt : (1 / p) * (4 : ℝ) ^ (μ.quantile p) -
      ((1 - p) / p) * (4 : ℝ) ^ (μ.quantile (1 - p)) < -4 := by
    rw [hqp, hq1p]; dsimp [p]
    linarith [hexp_bound 4 2 (by norm_num) (by norm_num) (by
      rw [← Real.rpow_natCast ((4 : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]; norm_num)]
  refine ⟨hpos, hcont, hpow_neg, hpow_prob, hexp2_neg, hexp2_prob, ?_⟩
  rw [leftOutsideProb_map_rpow_base_of_one_lt hcont (by norm_num) (by norm_num) (by norm_num),
    ite_eq_right (not_lt.mpr (by linarith))]
  set A := (1 / p) * (4 : ℝ) ^ (μ.quantile p) - ((1 - p) / p) * (4 : ℝ) ^ (μ.quantile (1 - p))
  have hlogb_pos : 0 < Real.logb 4 A := by
    rw [Real.logb, show A = -(-A) by ring, Real.log_neg_eq_log]
    exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  have hcdf_pos : 0 < cdf μ (Real.logb 4 A) := by
    rw [cdf_expMeasure_eq one_pos, ite_eq_left hlogb_pos.le, one_mul, sub_pos, Real.exp_lt_one_iff]
    linarith
  exact hcdf_pos.ne

/-- On `μ = uniformMeasure 1 2` (`P(X > 0) = 1`) at `α = 2 > 1` and `p = 2 / 5 ∈ (0, 1/2]`, the
quantile-ratio bound `(F^←(1 - p) / F^←(p)) ^ α ≤ 1 / (1 - p)` holds, yet
`rightOutsideProb (μ.map (· ^ 2)) (2 / 5)` is strictly positive rather than `0`. -/
theorem errata_power_rightOutsideProb_ne_zero :
    let μ := uniformMeasure 1 2
    let α : ℝ := 2
    let p : ℝ := 2 / 5
    IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 < x) ∧ p ∈ Ioc 0 (1 / 2) ∧ 1 < α ∧
      (μ.quantile (1 - p) / μ.quantile p) ^ α ≤ 1 / (1 - p) ∧
      0 < rightOutsideProb (μ.map (· ^ α)) p ∧
      rightOutsideProb (μ.map (· ^ α)) p ≠ 0 := by
  intro μ α p
  have hprobM : IsProbabilityMeasure μ := isProbabilityMeasure_uniformMeasure (by norm_num)
  have hpos : ∀ᵐ x ∂μ, 0 < x := by
    filter_upwards [ae_mem_Ioc_uniformMeasure (a := 1) (b := 2)] with x hx; linarith [hx.1]
  have hqp : μ.quantile p = 7 / 5 := by
    rw [quantile_uniformMeasure (by norm_num) ⟨by norm_num, by norm_num⟩]; norm_num [p]
  have hq1p : μ.quantile (1 - p) = 8 / 5 := by
    rw [quantile_uniformMeasure (by norm_num) ⟨by norm_num, by norm_num⟩]; norm_num [p]
  have hrprob : 0 < rightOutsideProb (μ.map (· ^ α)) p := by
    rw [rightOutsideProb_map_rpow_of_pos hpos (by norm_num) (by norm_num) (by norm_num),
      hqp, hq1p, show (1 / p) * (8 / 5 : ℝ) ^ α - ((1 - p) / p) * (7 / 5 : ℝ) ^ α = 173 / 50 by
        norm_num [α, p], cdf_uniformMeasure (by norm_num)]
    set s := (173 / 50 : ℝ) ^ (1 / α)
    have hs_gt1 : 1 < s := Real.one_lt_rpow (by norm_num) (by norm_num [α])
    have hs_lt2 : s < 2 := (pow_lt_pow_iff_left₀ (by positivity) (by norm_num)
      (by norm_num : 2 ≠ 0)).mp (by
        dsimp [s, α]
        rw [← Real.rpow_natCast ((173 / 50 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num)
    rw [ite_eq_right (not_le.mpr hs_gt1), ite_eq_right (not_le.mpr hs_lt2)]; linarith
  exact ⟨hprobM, hpos, ⟨by norm_num, by norm_num⟩, by norm_num,
    by rw [hqp, hq1p]; norm_num [α, p], hrprob, hrprob.ne'⟩

/-! ### Counterexamples for Particular Parametric Laws -/

/-- For `expMeasure 1` at `p = 4 / 9 ∈ (0, 1/2)`, `log (1 - p) < (1 - p) * log p` holds and
`leftOutsideProb (expMeasure 1) (4 / 9) = 1 - p * (1 - p) ^ (1 / p) / p ^ (1 / p) < 4 / 9`,
whereas `p * (1 - p) ^ (1 / p) / p ^ (1 / p) > 1 / 2`. -/
theorem errata_expMeasure_leftOutsideProb_ne_uncomplemented :
    let p : ℝ := 4 / 9
    p ∈ Ioo 0 (1 / 2) ∧ Real.log (1 - p) < (1 - p) * Real.log p ∧
      leftOutsideProb (expMeasure 1) p = 1 - p * (1 - p) ^ (1 / p) / p ^ (1 / p) ∧
      1 / 2 < p * (1 - p) ^ (1 / p) / p ^ (1 / p) ∧
      leftOutsideProb (expMeasure 1) p ≠ p * (1 - p) ^ (1 / p) / p ^ (1 / p) := by
  intro p
  have hlog : Real.log (1 - p) < (1 - p) * Real.log p := by
    have h := Real.log_lt_log (by positivity) (by norm_num : (5 / 9 : ℝ) ^ (9 : ℕ) < (4 / 9) ^ 5)
    rw [Real.log_pow, Real.log_pow] at h; dsimp [p]; linarith
  have hrpow_lt : (1 - p) ^ (1 / p) < p ^ ((1 - p) / p) := by
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos (by norm_num [p]) _)
      (Real.rpow_pos_of_pos (by norm_num [p]) _),
      Real.log_rpow (by norm_num [p]), Real.log_rpow (by norm_num [p])]
    dsimp [p] at hlog ⊢; linarith
  have hratio_eq :
      (1 - p) ^ (1 / p) / p ^ ((1 - p) / p) = p * (1 - p) ^ (1 / p) / p ^ (1 / p) := by
    have hsplit : p ^ (1 / p) = p * p ^ ((1 - p) / p) := by
      rw [← Real.rpow_one_add' (by norm_num [p]) (by norm_num [p])]; congr 1; norm_num [p]
    rw [hsplit]
    field_simp [(by norm_num [p] : p ≠ 0),
      (Real.rpow_pos_of_pos (by norm_num [p] : 0 < p) ((1 - p) / p)).ne']
  have hval : leftOutsideProb (expMeasure 1) p = 1 - p * (1 - p) ^ (1 / p) / p ^ (1 / p) := by
    rw [leftOutsideProb_expMeasure one_pos (by norm_num) (by norm_num), ite_eq_left hrpow_lt,
      hratio_eq]
  have hgt_half : 1 / 2 < p * (1 - p) ^ (1 / p) / p ^ (1 / p) := by
    rw [← hratio_eq]
    set q := (1 - p) ^ (1 / p) / p ^ ((1 - p) / p)
    have hq_pos : 0 < q := div_pos (Real.rpow_pos_of_pos (by norm_num [p]) _)
      (Real.rpow_pos_of_pos (by norm_num [p]) _)
    exact (pow_lt_pow_iff_left₀ (by norm_num) hq_pos.le (by norm_num : 4 ≠ 0)).mp (by
      dsimp [q, p]
      rw [div_pow, div_pow, ← Real.rpow_natCast ((1 - 4 / 9 : ℝ) ^ (1 / (4 / 9 : ℝ))) 4,
        ← Real.rpow_natCast ((4 / 9 : ℝ) ^ ((1 - 4 / 9) / (4 / 9 : ℝ))) 4,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]; norm_num)
  exact ⟨⟨by norm_num, by norm_num⟩, hlog, hval, hgt_half, by linarith⟩

/-- For `generalizedParetoMeasure 1 ξ`, at `ξ = 1 > 0` and `p = 4 / 9`, `leftOutsideProb` equals
`19 / 99 ≠ 0`; at `ξ = -1 < 0` and `p = 1 / 4`, `leftFence = -5 / 4 < 0` and `leftOutsideProb = 0`,
whereas `1 - ((1 / p) (1 - p) ^ (-ξ) + p ^ (-ξ) - p ^ (-ξ - 1)) ^ (-1 / ξ) = -5 / 4`. -/
theorem errata_generalizedParetoMeasure_leftOutsideProb :
    let rhs := 1 - ((1 / (1 / 4 : ℝ)) * (1 - 1 / 4) ^ (-(-1 : ℝ)) + (1 / 4) ^ (-(-1 : ℝ)) -
      (1 / 4) ^ (-(-1 : ℝ) - 1)) ^ (-1 / (-1 : ℝ))
    ((4 / 9 : ℝ) ∈ Ioc 0 (1 / 2) ∧
      leftOutsideProb (generalizedParetoMeasure 1 1) (4 / 9) = 19 / 99 ∧
      leftOutsideProb (generalizedParetoMeasure 1 1) (4 / 9) ≠ 0) ∧
    (leftFence (generalizedParetoMeasure 1 (-1)) (1 / 4) = -5 / 4 ∧
      leftOutsideProb (generalizedParetoMeasure 1 (-1)) (1 / 4) = 0 ∧
      rhs = -5 / 4 ∧ leftOutsideProb (generalizedParetoMeasure 1 (-1)) (1 / 4) ≠ rhs) := by
  intro rhs
  have hpos_gpd : leftOutsideProb (generalizedParetoMeasure 1 1) (4 / 9) = 19 / 99 := by
    rw [leftOutsideProb_generalizedParetoMeasure_of_pos one_pos one_pos (by norm_num) (by norm_num),
      ite_eq_left (by norm_num)]; norm_num
  have hlf : leftFence (generalizedParetoMeasure 1 (-1)) (1 / 4) = -5 / 4 := by
    rw [leftFence_generalizedParetoMeasure one_pos (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hprob : leftOutsideProb (generalizedParetoMeasure 1 (-1)) (1 / 4) = 0 := by
    rw [leftOutsideProb_generalizedParetoMeasure_of_neg one_pos (by norm_num) (by norm_num)
      (by norm_num), ite_eq_right (by norm_num)]
  have hform : rhs = -5 / 4 := by norm_num [rhs]
  exact ⟨⟨⟨by norm_num, by norm_num⟩, hpos_gpd, by rw [hpos_gpd]; norm_num⟩,
    ⟨hlf, hprob, hform, by rw [hprob, hform]; norm_num⟩⟩

/-- For `frechetScaleMeasure 1 1` at `p = 1 / 4`, `rightOutsideProb ≤ 1 / 4`, whereas the
uncomplemented expression `exp (-R ^ (-1))` exceeds `1 / 2`. -/
theorem errata_frechetScaleMeasure_rightOutsideProb_ne_uncomplemented :
    let p : ℝ := 1 / 4
    let r := (1 / p) * (-Real.log (1 - p)) ^ (-1 / (1 : ℝ)) -
      ((1 - p) / p) * (-Real.log p) ^ (-1 / (1 : ℝ))
    rightOutsideProb (frechetScaleMeasure 1 1) p ≤ 1 / 4 ∧
      1 / 2 < Real.exp (-(r ^ (-(1 : ℝ)))) ∧
      rightOutsideProb (frechetScaleMeasure 1 1) p ≠ Real.exp (-(r ^ (-(1 : ℝ)))) := by
  intro p r
  let _ : IsProbabilityMeasure (frechetScaleMeasure 1 1) :=
    isProbabilityMeasure_frechetScaleMeasure one_pos one_pos
  have hle : rightOutsideProb (frechetScaleMeasure 1 1) p ≤ 1 / 4 :=
    (rightOutsideProb_mem_Icc (μ := frechetScaleMeasure 1 1) (by norm_num) (by norm_num)).2
  have hq3 : 3 ≤ (frechetScaleMeasure 1 1).quantile (1 - p) := by
    rw [quantile_frechetScaleMeasure one_pos one_pos ⟨by norm_num, by norm_num⟩, one_mul,
      show -Real.log (1 - p) = Real.log (4 / 3) by
        dsimp [p]; rw [show (1 - (1 / 4 : ℝ)) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg],
      div_one, Real.rpow_neg_one]
    exact (le_inv_comm₀ (by norm_num) (by linarith [log_four_thirds_bounds.1])).mpr
      (by linarith [log_four_thirds_bounds.2])
  have hr_ge3 : 3 ≤ r := by
    dsimp [r]
    rw [← rightFence_frechetScaleMeasure_one one_pos (p := p) (by norm_num) (by norm_num)]
    exact hq3.trans (quantile_le_rightFence _ (by norm_num) (by norm_num))
  have hinv_le : r ^ (-(1 : ℝ)) ≤ 1 / 3 := by
    rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hr_ge3
  have hexp_gt : 1 / 2 < Real.exp (-(r ^ (-(1 : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(r ^ (-(1 : ℝ))))]
  exact ⟨hle, hexp_gt, by linarith⟩

/-- For `gumbelMeasure 0 1` at `p = 1 / 4`, `leftOutsideProb` equals
`(3 / 4) ^ ((log (1 / 4) / log (3 / 4)) ^ 4)` and strictly exceeds the base-`p` expression
`(1 / 4) ^ ((log (1 / 4) / log (3 / 4)) ^ 4)`. -/
theorem errata_gumbelMeasure_leftOutsideProb_ne_base_self :
    let p : ℝ := 1 / 4
    leftOutsideProb (gumbelMeasure 0 1) p =
      (1 - p) ^ ((Real.log p / Real.log (1 - p)) ^ (1 / p)) ∧
    p ^ ((Real.log p / Real.log (1 - p)) ^ (1 / p)) < leftOutsideProb (gumbelMeasure 0 1) p ∧
    leftOutsideProb (gumbelMeasure 0 1) p ≠ p ^ ((Real.log p / Real.log (1 - p)) ^ (1 / p)) := by
  intro p
  have hval := leftOutsideProb_gumbelMeasure (μ := 0) one_pos (p := p) (by norm_num) (by norm_num)
  have hexp_pos : 0 < (Real.log p / Real.log (1 - p)) ^ (1 / p) :=
    Real.rpow_pos_of_pos (div_pos_of_neg_of_neg (Real.log_neg (by norm_num [p]) (by norm_num [p]))
      (Real.log_neg (by norm_num [p]) (by norm_num [p]))) _
  have hlt := Real.rpow_lt_rpow (by norm_num [p] : 0 ≤ p) (by norm_num [p] : p < 1 - p) hexp_pos
  exact ⟨hval, hval ▸ hlt, (hval ▸ hlt).ne'⟩

/-- For `logisticMeasure 0 1`, `rightOutsideProb` at `p = 1 / 4` equals `(1 + 3 ^ 7)⁻¹ = 1 / 2188`,
not `(1 + 3 ^ 5)⁻¹ = 1 / 244`. -/
theorem errata_logisticMeasure_quarter_rightOutsideProb :
    rightOutsideProb (logisticMeasure 0 1) (1 / 4) = (1 + (3 : ℝ) ^ (7 : ℕ))⁻¹ ∧
      rightOutsideProb (logisticMeasure 0 1) (1 / 4) ≠ (1 + (3 : ℝ) ^ (5 : ℕ))⁻¹ := by
  have h := (rightOutsideProb_logisticMeasure_quarter (μ := 0) one_pos).1
  exact ⟨h, by rw [h]; norm_num⟩

/-- For `logLogisticMeasure 1 α` at `p = 1 / 4`, `α = 1` satisfies `0 < α < 2 (logb (1 - p) p - 1)`
yet `leftOutsideProb (logLogisticMeasure 1 1) p = 0 ≠ 23 / 20`, whereas `α = 14` satisfies
`2 (logb (1 - p) p - 1) < α` and `leftOutsideProb (logLogisticMeasure 1 14) p > 0`. -/
theorem errata_logLogisticMeasure_leftOutsideProb_threshold :
    let p : ℝ := 1 / 4
    let rhs := 1 - 1 / (1 + ((1 / p) * (p / (1 - p)) ^ (1 / (1 : ℝ)) -
      ((1 - p) / p) * ((1 - p) / p) ^ (1 / (1 : ℝ))) ^ (1 : ℝ))
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 * (Real.logb (1 - p) p - 1) ∧
      leftOutsideProb (logLogisticMeasure 1 1) p = 0 ∧ rhs = 23 / 20 ∧
      leftOutsideProb (logLogisticMeasure 1 1) p ≠ rhs ∧
      2 * (Real.logb (1 - p) p - 1) < 14 ∧
      0 < leftOutsideProb (logLogisticMeasure 1 14) p := by
  intro p rhs
  have hlogb_eq : Real.logb (1 - p) p = Real.log 4 / Real.log (4 / 3) := by
    rw [Real.logb, show 1 - p = (4 / 3 : ℝ)⁻¹ by norm_num [p],
      show p = (4 : ℝ)⁻¹ by norm_num [p], Real.log_inv, Real.log_inv, neg_div_neg_eq]
  have hl43 := log_four_thirds_bounds
  have hl4 := log_four_bounds
  have hlogb_gt3 : 3 < Real.logb (1 - p) p := by rw [hlogb_eq, lt_div_iff₀ (by linarith)]; linarith
  have hlogb_lt6 : Real.logb (1 - p) p < 6 := by rw [hlogb_eq, div_lt_iff₀ (by linarith)]; linarith
  have hmap_id : ∀ α : ℝ, (logLogisticMeasure 1 α).map (· + (0 : ℝ)) = logLogisticMeasure 1 α :=
    fun α ↦ by rw [show (fun x : ℝ ↦ x + (0 : ℝ)) = id from funext add_zero, Measure.map_id]
  have hprob1 : leftOutsideProb (logLogisticMeasure 1 1) p = 0 := by
    rw [← hmap_id 1, leftOutsideProb_logLogisticMeasure one_pos one_pos (by norm_num) (by norm_num),
      ite_eq_right (by linarith)]
  have hform1 : rhs = 23 / 20 := by norm_num [rhs, p]
  have hprob14 : 0 < leftOutsideProb (logLogisticMeasure 1 14) p := by
    rw [← hmap_id 14,
      leftOutsideProb_logLogisticMeasure one_pos (by norm_num) (by norm_num) (by norm_num),
      ite_eq_left (by linarith)]
    have hL_pos : 0 < (1 / p) * (p / (1 - p)) ^ (1 / (14 : ℝ)) -
        ((1 - p) / p) * ((1 - p) / p) ^ (1 / (14 : ℝ)) := by
      dsimp [p]
      linarith [(pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 14 ≠ 0)).mp
        (show ((3 / 4 : ℝ) * (3 : ℝ) ^ (1 / (14 : ℝ))) ^ (14 : ℕ) <
            ((1 / 3 : ℝ) ^ (1 / (14 : ℝ))) ^ (14 : ℕ) by
          rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / (14 : ℝ))) 14,
            ← Real.rpow_natCast ((1 / 3 : ℝ) ^ (1 / (14 : ℝ))) 14,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]; norm_num)]
    have hpow_pos := Real.rpow_pos_of_pos hL_pos 14
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  exact ⟨zero_lt_one, by linarith, hprob1, hform1, by rw [hprob1, hform1]; norm_num,
    by linarith, hprob14⟩

/-- For `reverseBurrMeasure 1 1 1 1 0` at `p = 4 / 9 ∈ (0, 1/2)`, the positive-tail condition holds
and `rightOutsideProb = 19 / 99`, whereas reversing the subtraction inside `(…) ^ (-τ)` yields
`-19 / 61 < 0`. -/
theorem errata_reverseBurrMeasure_rightOutsideProb :
    let p : ℝ := 4 / 9
    let rhs := (1 / (1 + p ^ (1 : ℝ) * ((1 - p) * ((1 - p) ^ (-1 / (1 : ℝ)) - 1) ^ (-1 / (1 : ℝ)) -
      (p ^ (-1 / (1 : ℝ)) - 1) ^ (-1 / (1 : ℝ))) ^ (-(1 : ℝ)))) ^ (1 : ℝ)
    p ∈ Ioo 0 (1 / 2) ∧
      (1 - p) * ((1 - p) ^ (-1 / (1 : ℝ)) - 1) ^ (-1 / (1 : ℝ)) <
        (p ^ (-1 / (1 : ℝ)) - 1) ^ (-1 / (1 : ℝ)) ∧
      rightOutsideProb (reverseBurrMeasure 1 1 1 1 0) p = 19 / 99 ∧
      rhs = -19 / 61 ∧ rightOutsideProb (reverseBurrMeasure 1 1 1 1 0) p ≠ rhs := by
  intro p rhs
  have hcond : (1 - p) * ((1 - p) ^ (-1 / (1 : ℝ)) - 1) ^ (-1 / (1 : ℝ)) <
      (p ^ (-1 / (1 : ℝ)) - 1) ^ (-1 / (1 : ℝ)) := by norm_num [p]
  have hprob : rightOutsideProb (reverseBurrMeasure 1 1 1 1 0) p = 19 / 99 := by
    rw [rightOutsideProb_reverseBurrMeasure one_pos one_pos one_pos one_pos (by norm_num)
      (by norm_num), ite_eq_left hcond]; norm_num [p]
  have hbad : rhs = -19 / 61 := by norm_num [rhs, p]
  exact ⟨⟨by norm_num, by norm_num⟩, hcond, hprob, hbad, by rw [hprob, hbad]; norm_num⟩

/-- For `gompertzMeasure (1 / 1000) 1`, the left quartile outside probability is strictly positive
rather than `0`. -/
theorem errata_gompertzMeasure_quarter_leftOutsideProb_pos :
    0 < leftOutsideProb (gompertzMeasure (1 / 1000) 1) (1 / 4) ∧
      leftOutsideProb (gompertzMeasure (1 / 1000) 1) (1 / 4) ≠ 0 := by
  have hmap : (gompertzMeasure (1 / 1000) (1 : ℝ)⁻¹).map (· + (0 : ℝ)) =
      gompertzMeasure (1 / 1000) 1 := by
    rw [inv_one, show (fun x : ℝ ↦ x + (0 : ℝ)) = id from funext add_zero, Measure.map_id]
  have hl43 := log_four_thirds_bounds
  have hl4 := log_four_bounds
  have hcond : (1 - (1 / 1000 : ℝ)⁻¹ * Real.log (1 / 4)) ^ (1 - (1 / 4 : ℝ)) <
      1 - (1 / 1000 : ℝ)⁻¹ * Real.log (1 - 1 / 4) := by
    have h1 : 1 - (1 / 1000 : ℝ)⁻¹ * Real.log (1 / 4) = 1 + 1000 * Real.log 4 := by
      rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
    have h2 : 1 - (1 / 1000 : ℝ)⁻¹ * Real.log (1 - 1 / 4) = 1 + 1000 * Real.log (4 / 3) := by
      rw [show (1 - (1 / 4 : ℝ)) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
    rw [h1, h2, show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num]
    have hpos_l : 0 < 1 + 1000 * Real.log 4 := by linarith
    refine (pow_lt_pow_iff_left₀ (by positivity) (by linarith) (by norm_num : 4 ≠ 0)).mp ?_
    rw [← Real.rpow_natCast ((1 + 1000 * Real.log 4) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hpos_l.le,
      show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    linarith [pow_lt_pow_left₀ (by linarith : 1 + 1000 * Real.log 4 < 1501) hpos_l.le
      (by norm_num : 3 ≠ 0),
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 251)
        (by linarith : 251 ≤ 1 + 1000 * Real.log (4 / 3)) 4,
      show (1501 : ℝ) ^ (3 : ℕ) < (251 : ℝ) ^ (4 : ℕ) by norm_num]
  have hpos : 0 < leftOutsideProb (gompertzMeasure (1 / 1000) 1) (1 / 4) := by
    rw [← hmap, leftOutsideProb_gompertzMeasure (by norm_num) one_pos (by norm_num) (by norm_num),
      ite_eq_left hcond, sub_pos, Real.exp_lt_one_iff]
    have hd : 0 < (1 - (1 / 1000 : ℝ)⁻¹ * Real.log (1 / 4)) ^ (1 - (1 / 4 : ℝ)) := by
      rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv]
      exact Real.rpow_pos_of_pos (by linarith) _
    linarith [Real.one_lt_rpow ((one_lt_div hd).mpr hcond) (by norm_num : (0 : ℝ) < 1 / (1 / 4))]
  exact ⟨hpos, hpos.ne'⟩

/-- For `h4Measure 1` (`α = 1 > 0`) at `p = 1 / 4`, `rightFence = 20 / 3 > -1` and
`rightOutsideProb = 0`, whereas the unguarded logarithm argument is `-20 / 3 < 0` and the unguarded
expression evaluates to `17 / 20 ≠ 0`. -/
theorem errata_h4Measure_rightOutsideProb :
    let p : ℝ := 1 / 4
    let arg := (1 / p) * Real.exp ((-Real.log (1 - p)) ^ (1 / (1 : ℝ))) -
      ((1 - p) / p) * Real.exp ((-Real.log p) ^ (1 / (1 : ℝ)))
    rightFence (h4Measure 1) p = 20 / 3 ∧ -1 < rightFence (h4Measure 1) p ∧
      rightOutsideProb (h4Measure 1) p = 0 ∧ arg = -20 / 3 ∧
      1 - Real.exp (-(Real.log arg) ^ (1 : ℝ)) = 17 / 20 ∧
      rightOutsideProb (h4Measure 1) p ≠ 1 - Real.exp (-(Real.log arg) ^ (1 : ℝ)) := by
  intro p arg
  have he1 : Real.exp ((-Real.log (1 - p)) ^ (1 / (1 : ℝ))) = 4 / 3 := by
    dsimp [p]; rw [div_one, Real.rpow_one, show (1 - (1 / 4 : ℝ)) = (4 / 3 : ℝ)⁻¹ by norm_num,
      Real.log_inv, neg_neg, Real.exp_log (by norm_num)]
  have he2 : Real.exp ((-Real.log p) ^ (1 / (1 : ℝ))) = 4 := by
    dsimp [p]; rw [div_one, Real.rpow_one, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv,
      neg_neg, Real.exp_log (by norm_num)]
  have harg : arg = -20 / 3 := by dsimp [arg, p]; rw [he1, he2]; norm_num
  have hrf : rightFence (h4Measure 1) p = 20 / 3 := by
    rw [rightFence_def, quantile_h4Measure one_pos ⟨by norm_num, by norm_num⟩,
      quantile_h4Measure one_pos ⟨by norm_num, by norm_num⟩, he1, he2]; norm_num [p]
  have hprob : rightOutsideProb (h4Measure 1) p = 0 := by
    rw [rightOutsideProb_h4Measure one_pos (by norm_num) (by norm_num), he1, he2,
      ite_eq_right (by norm_num [p])]
  have hbad : 1 - Real.exp (-(Real.log arg) ^ (1 : ℝ)) = 17 / 20 := by
    rw [harg, Real.rpow_one, show (-20 / 3 : ℝ) = -(20 / 3 : ℝ) by norm_num, Real.log_neg_eq_log,
      Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  exact ⟨hrf, by linarith, hprob, harg, hbad, by rw [hprob, hbad]; norm_num⟩

/-! ### Counterexamples for Order Statistics and Asymptotic Fence Properties -/

/-- At `i = 1, j = 2` (`i + j - 1 = 2`) and `c = 1`, `(betaMeasure 1 2).map (fun u ↦ -1 / log u)`
has cumulative distribution value `2 * exp (-1) - exp (-2)` at `1`, differing from `exp (-2)` for
the `2`-nd order statistic of two independent `frechetScaleMeasure 1 1` observations. -/
theorem errata_frechet_orderStatistic_index :
    cdf ((betaMeasure 1 2).map (fun u ↦ -1 / Real.log u)) 1 =
      2 * Real.exp (-1) - Real.exp (-2) ∧
    cdf ((Measure.pi fun _ : Fin 2 ↦ frechetScaleMeasure 1 1).map
      (TauCeti.orderStatistic ⟨1, by omega⟩)) 1 = Real.exp (-2) ∧
    (betaMeasure 1 2).map (fun u ↦ -1 / Real.log u) ≠
      (Measure.pi fun _ : Fin 2 ↦ frechetScaleMeasure 1 1).map
        (TauCeti.orderStatistic ⟨1, by omega⟩) := by
  let _ : IsProbabilityMeasure (betaMeasure 1 2) := isProbabilityMeasureBeta one_pos two_pos
  let _ : IsProbabilityMeasure (betaMeasure 2 1) := isProbabilityMeasureBeta two_pos one_pos
  let _ : IsProbabilityMeasure (frechetScaleMeasure 1 1) :=
    isProbabilityMeasure_frechetScaleMeasure one_pos one_pos
  let _ : IsProbabilityMeasure ((betaMeasure 1 2).map (fun u ↦ -1 / Real.log u)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin 2 ↦ frechetScaleMeasure 1 1).map
      (TauCeti.orderStatistic ⟨1, by omega⟩)) :=
    (Measure.isProbabilityMeasure_map_iff
      (TauCeti.measurable_orderStatistic _).aemeasurable).mpr inferInstance
  have hcdf1 : cdf ((betaMeasure 1 2).map (fun u ↦ -1 / Real.log u)) 1 =
      2 * Real.exp (-1) - Real.exp (-2) := by
    rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic]
    have hae : ((fun u : ℝ ↦ -1 / Real.log u) ⁻¹' Iic (1 : ℝ)) =ᵐ[betaMeasure 1 2]
        Iic (Real.exp (-1)) := by
      filter_upwards [ae_mem_Ioo_betaMeasure 1 2] with u hu
      simp only [mem_preimage, mem_Iic]
      rw [div_le_iff_of_neg (Real.log_neg hu.1 hu.2), one_mul]
      exact ⟨fun h ↦ by
          by_contra hgt
          have hlt := Real.log_lt_log (Real.exp_pos (-1)) (not_le.mp hgt)
          rw [Real.log_exp] at hlt; linarith,
        fun h ↦ by have hle := Real.log_le_log hu.1 h; rw [Real.log_exp] at hle; linarith⟩
    rw [measureReal_congr hae, ← betaMeasure_map_one_sub 2 1,
      map_measureReal_apply (by fun_prop) measurableSet_Iic,
      show (fun x : ℝ ↦ 1 - x) ⁻¹' Iic (Real.exp (-1)) = Ici (1 - Real.exp (-1)) by
        ext x; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith]
    have hsing : betaMeasure 2 1 {1 - Real.exp (-1)} = 0 :=
      (Measure.continuousAt_cdf_iff (betaMeasure 2 1) _).mp
        (continuous_cdf_betaMeasure two_pos one_pos).continuousAt
    have he_mem : 1 - Real.exp (-1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)],
        by linarith [Real.exp_pos (-1 : ℝ)]⟩
    have hsq : Real.exp (-1) ^ 2 = Real.exp (-2) := by rw [← Real.exp_nat_mul]; norm_num
    rw [← measureReal_congr (Ioi_ae_eq_Ici' hsing), Measure.measureReal_Ioi_eq_one_sub_cdf,
      cdf_betaMeasure_one_right two_pos he_mem, Real.rpow_two]; linarith
  have hcdf2 : cdf ((Measure.pi fun _ : Fin 2 ↦ frechetScaleMeasure 1 1).map
      (TauCeti.orderStatistic ⟨1, by omega⟩)) 1 = Real.exp (-2) := by
    rw [cdf_map_orderStatistic_pi, show Finset.Icc (1 + 1) 2 = {2} by rfl, Finset.sum_singleton,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
      cdf_frechetScaleMeasure_of_pos one_pos one_pos one_pos, div_one, Real.one_rpow,
      ← Real.exp_nat_mul]; norm_num
  refine ⟨hcdf1, hcdf2, fun heq ↦ ?_⟩
  have h12 := congr_arg (fun ν ↦ cdf ν 1) heq; rw [hcdf1, hcdf2] at h12
  have hexp2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

private lemma rightOutsideCount_two_one_third_eq_zero (x : ℕ → ℝ) :
    rightOutsideCount x (1 / 3) 2 = 0 := by
  rw [rightOutsideCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm; rw [Finset.mem_range] at hm
  rw [not_lt, empiricalRightFence_eq_add_spread x 2 (by norm_num), empiricalQuantile_def,
    empiricalQuantile_def, show ⌊(((2 : ℕ) : ℝ) + 1) * (1 - 1 / 3 : ℝ)⌋₊ = 2 by norm_num,
    show ⌊(((2 : ℕ) : ℝ) + 1) * (1 / 3 : ℝ)⌋₊ = 1 by norm_num,
    seqOrderStatistic_of_mem x ⟨by omega, by omega⟩,
    seqOrderStatistic_of_mem x ⟨by omega, by omega⟩]
  set v : Fin 2 → ℝ := fun r ↦ x r
  have hmono : TauCeti.orderStatistic ⟨0, by omega⟩ v ≤ TauCeti.orderStatistic ⟨1, by omega⟩ v := by
    rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort v (Fin.mk_le_mk.mpr zero_le_one)
  have hmax : x m ≤ TauCeti.orderStatistic ⟨1, by omega⟩ v := by
    rw [show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl, TauCeti.orderStatistic_last]
    exact Finset.le_sup' v (Finset.mem_univ (⟨m, hm⟩ : Fin 2))
  nlinarith

/-- At `i = 1, j = 2` (`n = 2`, `p = 1 / 3`) and `k = 0` on `μ = expMeasure 1`, for an i.i.d.
exponential sequence under `P = Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)`, the within-sample
outside-count event `{ω | rightOutsideCount ω (1 / 3) 2 = 0}` has probability `1`, whereas the
double-integral expression evaluates to `31 / 42 ≠ 1`. -/
theorem errata_outsideCount_pmf_double_integral :
    let μ := expMeasure 1
    let P := Measure.infinitePi fun _ : ℕ ↦ μ
    let g := fun x y : ℝ ↦ cdf μ ((1 + (2 : ℝ) / 1) * μ.quantile (1 - x * y) -
      ((2 : ℝ) / 1) * μ.quantile (1 - x))
    let rhs := ((Nat.factorial (1 + 2 - 1) : ℝ) /
        (Nat.factorial 0 * Nat.factorial (1 + 2 - 0 - 1))) *
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        ((1 - g x y) / g x y) ^ (0 : ℕ) *
        (x ^ (2 - 1 : ℕ) * (1 - x) ^ (1 - 1 : ℕ) / beta 1 2) *
        (y ^ (1 - 1 : ℕ) * (1 - y) ^ (2 - 1 - 1 : ℕ) / beta (2 - 1 : ℝ) 1) *
        (g x y) ^ (1 + 2 - 1 : ℕ)
    Continuous (cdf μ) ∧
      iIndepFun (fun (m : ℕ) (ω : ℕ → ℝ) ↦ ω m) P ∧
      (∀ m : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω m) μ P) ∧
      P.real {ω : ℕ → ℝ | rightOutsideCount ω ((1 : ℝ) / (1 + 2)) (1 + 2 - 1) = 0} = 1 ∧
      rhs = 31 / 42 ∧
      P.real {ω : ℕ → ℝ | rightOutsideCount ω ((1 : ℝ) / (1 + 2)) (1 + 2 - 1) = 0} ≠ rhs := by
  intro μ P g rhs
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  have hcont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  have hindep : iIndepFun (fun (m : ℕ) (ω : ℕ → ℝ) ↦ ω m) P :=
    iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hlaw : ∀ m : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω m) μ P := fun m ↦
    ⟨(measurable_pi_apply m).aemeasurable, (measurePreserving_eval_infinitePi _ m).map_eq⟩
  have hprob1 :
      P.real {ω : ℕ → ℝ | rightOutsideCount ω ((1 : ℝ) / (1 + 2)) (1 + 2 - 1) = 0} = 1 := by
    have hset : {ω : ℕ → ℝ | rightOutsideCount ω ((1 : ℝ) / (1 + 2)) (1 + 2 - 1) = 0} = univ := by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
      simpa [show ((1 : ℝ) / (1 + 2)) = 1 / 3 by norm_num] using
        rightOutsideCount_two_one_third_eq_zero ω
    rw [hset, probReal_univ]
  have hb12 : beta 1 2 = 1 / 2 := beta_one_left two_pos
  have hb11 : beta (2 - 1 : ℝ) 1 = 1 := by
    rw [show (2 - 1 : ℝ) = 1 by norm_num, beta_one_left one_pos, div_one]
  have hg_val : ∀ {x y : ℝ}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → g x y = 1 - x * y ^ 3 := by
    intro x y hx hy
    have hxy : x * y ∈ Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hx.1 hy.1, by nlinarith [hx.1, hx.2, hy.1, hy.2]⟩
    dsimp [g]
    rw [quantile_expMeasure one_pos ⟨sub_pos.mpr hxy.2, by linarith [hxy.1]⟩,
      quantile_expMeasure one_pos ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩]
    have harg : (1 + (2 : ℝ) / 1) * (-Real.log (1 - (1 - x * y)) / 1) -
        ((2 : ℝ) / 1) * (-Real.log (1 - (1 - x)) / 1) = -Real.log (x * y ^ 3) := by
      rw [sub_sub_cancel, sub_sub_cancel, Real.log_mul hx.1.ne' hy.1.ne',
        Real.log_mul hx.1.ne' (pow_pos hy.1 3).ne', Real.log_pow]; ring
    have hxy3_lt1 : x * y ^ 3 < 1 := by
      have hy3 : y ^ 3 < 1 := pow_lt_one₀ hy.1.le hy.2 (by norm_num)
      nlinarith [hx.1, hx.2, pow_pos hy.1 3]
    have hpos_arg := neg_pos.mpr (Real.log_neg (mul_pos hx.1 (pow_pos hy.1 3)) hxy3_lt1)
    rw [harg, cdf_expMeasure_eq one_pos, ite_eq_left hpos_arg.le, one_mul, neg_neg,
      Real.exp_log (mul_pos hx.1 (pow_pos hy.1 3))]
  set f : ℝ → ℝ → ℝ := fun x y ↦
    ((1 - g x y) / g x y) ^ (0 : ℕ) * (x ^ (2 - 1 : ℕ) * (1 - x) ^ (1 - 1 : ℕ) / beta 1 2) *
      (y ^ (1 - 1 : ℕ) * (1 - y) ^ (2 - 1 - 1 : ℕ) / beta (2 - 1 : ℝ) 1) * (g x y) ^ (1 + 2 - 1 : ℕ)
  have hae1 : ({1} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton 1)
  have hinner : ∀ x ∈ Ioo (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1, f x y) = 2 * x - x ^ 2 + (2 / 7) * x ^ 3 := by
    intro x hx
    have hae_y : ∀ᵐ y ∂volume, y ∈ uIoc (0 : ℝ) 1 →
        f x y = 2 * x - (4 * x ^ 2) * y ^ 3 + (2 * x ^ 3) * y ^ 6 := by
      filter_upwards [hae1] with y hy1 hy_mem
      rw [uIoc_of_le zero_le_one] at hy_mem; dsimp [f]
      rw [hg_val hx ⟨hy_mem.1, hy_mem.2.lt_of_ne (fun h ↦ hy1 (mem_singleton_iff.mpr h))⟩,
        hb12, hb11]; ring
    rw [intervalIntegral.integral_congr_ae hae_y,
      intervalIntegral.integral_add
        (intervalIntegrable_const.sub (Continuous.intervalIntegrable (by fun_prop) 0 1))
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]; ring
  have hrhs : rhs = 31 / 42 := by
    change ((Nat.factorial (1 + 2 - 1) : ℝ) /
      (Nat.factorial 0 * Nat.factorial (1 + 2 - 0 - 1))) * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        f x y) = 31 / 42
    rw [show ((Nat.factorial (1 + 2 - 1) : ℝ) /
      (Nat.factorial 0 * Nat.factorial (1 + 2 - 0 - 1))) = 1 by norm_num, one_mul]
    have hae_x : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
        (∫ y in (0 : ℝ)..1, f x y) = 2 * x - 1 * x ^ 2 + (2 / 7) * x ^ 3 := by
      filter_upwards [hae1] with x hx1 hx_mem
      rw [uIoc_of_le zero_le_one] at hx_mem
      rw [hinner x ⟨hx_mem.1, hx_mem.2.lt_of_ne (fun h ↦ hx1 (mem_singleton_iff.mpr h))⟩, one_mul]
    rw [intervalIntegral.integral_congr_ae hae_x,
      intervalIntegral.integral_add
        ((Continuous.intervalIntegrable (by fun_prop) 0 1).sub
          (Continuous.intervalIntegrable (by fun_prop) 0 1))
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      show (fun x : ℝ ↦ x) = (fun x : ℝ ↦ x ^ 1) from funext fun x ↦ (pow_one x).symm,
      integral_pow, integral_pow, integral_pow]; norm_num
  exact ⟨hcont, hindep, hlaw, hprob1, hrhs, by rw [hprob1, hrhs]; norm_num⟩

private lemma not_tendstoInDistribution_of_nonneg_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ k, Measurable (Y k)) (hY_nn : ∀ k ω, 0 ≤ Y k ω) {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ TendstoInDistribution Y atTop id (fun _ ↦ P) (gaussianReal 0 v) := by
  intro hconv
  have hsup := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub hv
    (fun k ↦ (hY_meas k).aemeasurable) ⟨measurable_id.aemeasurable, Measure.map_id⟩).mp hconv
  have hc_pos : 0 < cdf (gaussianReal 0 v) (-1) := cdf_gaussianReal_pos 0 hv (-1)
  have hle_sup : ∀ k : ℕ, cdf (gaussianReal 0 v) (-1) ≤
      sSup (Set.range fun x : ℝ ↦ |P.real {ω | Y k ω ≤ x} - cdf (gaussianReal 0 v) x|) := by
    intro k
    have hbdd : BddAbove
        (Set.range fun x : ℝ ↦ |P.real {ω | Y k ω ≤ x} - cdf (gaussianReal 0 v) x|) := by
      refine ⟨1, ?_⟩; rintro _ ⟨x, rfl⟩
      have hP_le1 : P.real {ω | Y k ω ≤ x} ≤ 1 :=
        (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      exact abs_sub_le_iff.mpr ⟨by linarith [cdf_nonneg (gaussianReal 0 v) x],
        by linarith [measureReal_nonneg (μ := P) (s := {ω | Y k ω ≤ x}),
          cdf_le_one (gaussianReal 0 v) x]⟩
    have hemp : {ω : Ω | Y k ω ≤ -1} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; linarith [hY_nn k ω]
    refine le_csSup hbdd ⟨-1, ?_⟩
    dsimp only; rw [hemp, measureReal_empty, zero_sub, abs_neg, abs_of_pos hc_pos]
  obtain ⟨k, hk⟩ := (hsup.eventually (Metric.ball_mem_nhds 0 hc_pos)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc_pos.le.trans (hle_sup k))] at hk
  linarith [hle_sup k]

private lemma hasDerivAt_cdf_expMeasure_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cdf (expMeasure 1)) (Real.exp (-x)) x := by
  refine (show HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y)) (Real.exp (-x)) x by
    simpa using ((hasDerivAt_id x).neg.exp).const_sub 1).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
  rw [cdf_expMeasure_eq one_pos, ite_eq_left hy.le, one_mul]

private lemma hasDerivAt_cdf_logParetoMeasure_one {x : ℝ} (hx : Real.exp 1 < x) :
    HasDerivAt (cdf (logParetoMeasure 1)) ((x * (Real.log x) ^ 2)⁻¹) x := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
  have hlog_pos : 0 < Real.log x := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hx)
  refine ((((Real.hasDerivAt_log hx_pos.ne').inv hlog_pos.ne').const_sub 1).congr_deriv
    (by field_simp [hx_pos.ne', hlog_pos.ne'])).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y (hy : Real.exp 1 < y)
  rw [cdf_logParetoMeasure_eq one_pos, ite_eq_right (not_lt.mpr hy.le), Real.rpow_neg_one]; rfl

private lemma not_integrable_empiricalRightFence_logParetoMeasure {k : ℕ} (hk : 1 ≤ k) :
    let P := Measure.infinitePi fun _ : ℕ ↦ logParetoMeasure 1
    ¬ Integrable (fun ω : ℕ → ℝ ↦ empiricalRightFence ω (3 * k - 1) (1 / 3)) P ∧
      ∫⁻ ω, ENNReal.ofReal (empiricalRightFence ω (3 * k - 1) (1 / 3)) ∂P = ⊤ := by
  intro P
  let μ := logParetoMeasure 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_logParetoMeasure one_pos
  set n := 3 * k - 1
  have hnR : (n : ℝ) + 1 = 3 * (k : ℝ) := by exact_mod_cast (by omega : n + 1 = 3 * k)
  have hfl1 : ⌊((n : ℝ) + 1) * (1 / 3 : ℝ)⌋₊ = k := by
    rw [show ((n : ℝ) + 1) * (1 / 3 : ℝ) = (k : ℝ) by linarith, Nat.floor_natCast]
  have hfl2 : ⌊((n : ℝ) + 1) * (1 - 1 / 3 : ℝ)⌋₊ = 2 * k := by
    rw [show ((n : ℝ) + 1) * (1 - 1 / 3 : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; linarith,
      Nat.floor_natCast]
  set Q2 : (ℕ → ℝ) → ℝ := fun ω ↦
    TauCeti.orderStatistic ⟨2 * k - 1, by omega⟩ (fun j : Fin n ↦ ω j)
  have hQ2_le_R : ∀ ω : ℕ → ℝ, Q2 ω ≤ empiricalRightFence ω n (1 / 3) := by
    intro ω
    have h1 : empiricalQuantile ω n (1 / 3) ≤ Q2 ω := by
      rw [empiricalQuantile_def, hfl1, seqOrderStatistic_of_mem ω ⟨by omega, by omega⟩]
      dsimp [Q2]; rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort (fun j : Fin n ↦ ω j) (Fin.mk_le_mk.mpr (by omega))
    rw [empiricalRightFence_eq_add_spread ω n (by norm_num), empiricalQuantile_def, hfl2,
      seqOrderStatistic_of_mem ω ⟨by omega, by omega⟩]
    change Q2 ω ≤ Q2 ω + _ * (Q2 ω - _); nlinarith
  have hae_pos_μ : ∀ᵐ x ∂μ, 0 < x := by
    dsimp [μ]; rw [logParetoMeasure_def]
    exact (ae_map_iff Real.measurable_exp.aemeasurable measurableSet_Ioi).mpr
      (ae_of_all _ Real.exp_pos)
  have hae_Q2_nn : ∀ᵐ ω ∂P, 0 ≤ Q2 ω := by
    have h0 : ∀ᵐ ω ∂P, ∀ j : Fin n, 0 < ω j := eventually_all.mpr fun j ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j).quasiMeasurePreserving.ae hae_pos_μ
    filter_upwards [h0] with ω hω; dsimp [Q2]; rw [TauCeti.orderStatistic_def]; exact (hω _).le
  have hQ2_law := hasLaw_orderStatistic_iid_map_betaMeasure_quantile
    ((iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)).precomp Fin.val_injective)
    (fun j : Fin n ↦ ⟨(measurable_pi_apply (j : ℕ)).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j).map_eq⟩) ⟨2 * k - 1, by omega⟩
  rw [show ((2 * k - 1 : ℕ) : ℝ) + 1 = (2 * k : ℝ) by
        exact_mod_cast (by omega : 2 * k - 1 + 1 = 2 * k),
      show (n : ℝ) - ((2 * k - 1 : ℕ) : ℝ) = (k : ℝ) by
        have : (n : ℝ) = ((2 * k - 1 : ℕ) : ℝ) + (k : ℝ) := by
          exact_mod_cast (by omega : n = (2 * k - 1) + k)
        linarith] at hQ2_law
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2k_pos : (0 : ℝ) < 2 * k := by positivity
  let _ : IsProbabilityMeasure (betaMeasure (2 * k : ℝ) (k : ℝ)) :=
    isProbabilityMeasureBeta h2k_pos hk_pos
  let _ : IsProbabilityMeasure (betaMeasure (k : ℝ) (2 * k : ℝ)) :=
    isProbabilityMeasureBeta hk_pos h2k_pos
  have hnot_int_Q2 : ¬ Integrable Q2 P := by
    intro hintQ2
    have hint_map : Integrable id ((betaMeasure (2 * k : ℝ) (k : ℝ)).map μ.quantile) := by
      rw [← hQ2_law.map_eq]
      exact (integrable_map_measure measurable_id.aestronglyMeasurable hQ2_law.aemeasurable).mpr
        hintQ2
    have hint_q := (integrable_map_measure measurable_id.aestronglyMeasurable
      μ.measurable_quantile.aemeasurable).mp hint_map
    have hint_comp : Integrable ((fun v : ℝ ↦ Real.exp (v⁻¹)) ∘ fun u : ℝ ↦ 1 - u)
        (betaMeasure (2 * k : ℝ) (k : ℝ)) := hint_q.congr (by
      filter_upwards [ae_mem_Ioo_betaMeasure (2 * k : ℝ) (k : ℝ)] with u hu
      simp only [Function.comp_apply, id_eq]
      rw [quantile_logParetoMeasure one_pos hu, neg_div, div_one, Real.rpow_neg_one])
    have hint_exp : Integrable (fun v : ℝ ↦ Real.exp (v⁻¹)) (betaMeasure (k : ℝ) (2 * k : ℝ)) := by
      rw [← betaMeasure_map_one_sub (2 * k : ℝ) (k : ℝ)]
      exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hint_comp
    have hdom : Integrable (fun v : ℝ ↦ (k.factorial : ℝ)⁻¹ * (v ^ (-(k : ℝ)) * (1 - v) ^ (0 : ℝ)))
        (betaMeasure (k : ℝ) (2 * k : ℝ)) := hint_exp.mono' (by fun_prop) (by
      filter_upwards [ae_mem_Ioo_betaMeasure (k : ℝ) (2 * k : ℝ)] with v hv
      have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hterm_nn : 0 ≤ (k.factorial : ℝ)⁻¹ * (v ^ (-(k : ℝ)) * (1 - v) ^ (0 : ℝ)) :=
        mul_nonneg (inv_nonneg.mpr hfac_pos.le) (mul_nonneg (Real.rpow_nonneg hv.1.le _) (by simp))
      rw [Real.norm_eq_abs, abs_of_nonneg hterm_nn, Real.rpow_zero, mul_one,
        Real.rpow_neg hv.1.le, Real.rpow_natCast, ← inv_pow, ← div_eq_inv_mul]
      exact Real.pow_div_factorial_le_exp v⁻¹ (inv_nonneg.mpr hv.1.le) k)
    have hint_pow : Integrable (fun v : ℝ ↦ v ^ (-(k : ℝ)) * (1 - v) ^ (0 : ℝ))
        (betaMeasure (k : ℝ) (2 * k : ℝ)) :=
      (hdom.const_mul (k.factorial : ℝ)).congr (ae_of_all _ fun v ↦ by
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)])
    linarith [((integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hk_pos h2k_pos
      (q := -(k : ℝ)) (s := 0)).mp hint_pow).1]
  have hQ2_meas : Measurable Q2 := (TauCeti.measurable_orderStatistic _).comp
    (Measurable.of_eval fun j : Fin n ↦ measurable_pi_apply (j : ℕ))
  have hnot_int_R : ¬ Integrable (fun ω : ℕ → ℝ ↦ empiricalRightFence ω n (1 / 3)) P := fun hintR ↦
    hnot_int_Q2 (hintR.mono' hQ2_meas.aestronglyMeasurable (by
      filter_upwards [hae_Q2_nn] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg hω]; exact hQ2_le_R ω))
  refine ⟨hnot_int_R, ?_⟩
  by_contra hne_top
  have hae_R_nn : ∀ᵐ ω ∂P, 0 ≤ empiricalRightFence ω n (1 / 3) := by
    filter_upwards [hae_Q2_nn] with ω hω; exact hω.trans (hQ2_le_R ω)
  exact hnot_int_R ⟨(measurable_empiricalRightFence n (1 / 3)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hae_R_nn).mpr (lt_top_iff_ne_top.mpr hne_top)⟩

/-- At `s = 2` (`p = 1 / 3`, `n_k = 3 * k - 1`):
1. On `μ₁ = expMeasure 1`, `cdf μ₁` has positive derivatives `2 / 3` and `1 / 3` at `F^←(1 / 3)`
   and `F^←(2 / 3)` (`V_L = 13 / 2`, `V_R = 14`), yet neither `√(3k - 1) |L_{3k-1} - L|` nor
   `√(3k - 1) |R_{3k-1} - R|` converges in distribution to a centered normal law.
2. On `μ₂ = logParetoMeasure 1`, `cdf μ₂` has positive derivatives at `F^←(1 / 3)` and `F^←(2 / 3)`,
   yet for every `k ≥ 1` the empirical right fence `R_{3k-1}` is non-integrable with infinite
   positive expectation (`= ⊤`), and its Bochner expectations do not converge to
   `rightFence μ₂ (1 / 3)`. -/
theorem errata_asymptotic_fences_abs_and_expectation :
    let μ₁ := expMeasure 1
    let P₁ := Measure.infinitePi fun _ : ℕ ↦ μ₁
    let μ₂ := logParetoMeasure 1
    let P₂ := Measure.infinitePi fun _ : ℕ ↦ μ₂
    (∃ (_ : IsProbabilityMeasure μ₁),
      HasDerivAt (cdf μ₁) (2 / 3) (μ₁.quantile (1 / 3)) ∧
      HasDerivAt (cdf μ₁) (1 / 3) (μ₁.quantile (2 / 3)) ∧
      (2 : ℝ) / (2 + 1) ^ 2 * ((2 + 1) ^ 2 / (2 / 3 : ℝ) ^ 2 -
        2 * (2 + 1) / ((2 / 3 : ℝ) * (1 / 3)) + 2 ^ 2 / (1 / 3 : ℝ) ^ 2) = 13 / 2 ∧
      (2 : ℝ) / (2 + 1) ^ 2 * (2 ^ 2 / (2 / 3 : ℝ) ^ 2 -
        2 * (2 + 1) / ((2 / 3 : ℝ) * (1 / 3)) + (2 + 1) ^ 2 / (1 / 3 : ℝ) ^ 2) = 14 ∧
      ¬ TendstoInDistribution
        (fun (k : ℕ) (ω : ℕ → ℝ) ↦ √((3 * k - 1 : ℕ) : ℝ) *
          |empiricalLeftFence ω (3 * k - 1) (1 / 3) - leftFence μ₁ (1 / 3)|)
        atTop id (fun _ ↦ P₁) (gaussianReal 0 (13 / 2 : ℝ≥0)) ∧
      ¬ TendstoInDistribution
        (fun (k : ℕ) (ω : ℕ → ℝ) ↦ √((3 * k - 1 : ℕ) : ℝ) *
          |empiricalRightFence ω (3 * k - 1) (1 / 3) - rightFence μ₁ (1 / 3)|)
        atTop id (fun _ ↦ P₁) (gaussianReal 0 (14 : ℝ≥0))) ∧
    (HasDerivAt (cdf μ₂) ((Real.exp (3 / 2) * (3 / 2) ^ 2)⁻¹) (μ₂.quantile (1 / 3)) ∧
      HasDerivAt (cdf μ₂) ((Real.exp 3 * 3 ^ 2)⁻¹) (μ₂.quantile (2 / 3)) ∧
      0 < (Real.exp (3 / 2) * (3 / 2 : ℝ) ^ 2)⁻¹ ∧
      0 < (Real.exp 3 * (3 : ℝ) ^ 2)⁻¹ ∧
      (∀ k : ℕ, 1 ≤ k → ¬ Integrable (fun ω : ℕ → ℝ ↦ empiricalRightFence ω (3 * k - 1) (1 / 3)) P₂
        ∧ ∫⁻ ω, ENNReal.ofReal (empiricalRightFence ω (3 * k - 1) (1 / 3)) ∂P₂ = ⊤) ∧
      ¬ Tendsto (fun k : ℕ ↦ ∫ ω, empiricalRightFence ω (3 * k - 1) (1 / 3) ∂P₂)
        atTop (𝓝 (rightFence μ₂ (1 / 3)))) := by
  intro μ₁ P₁ μ₂ P₂
  let _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_logParetoMeasure one_pos
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · have hq1 : μ₁.quantile (1 / 3) = Real.log (3 / 2) := by
      rw [quantile_expMeasure one_pos ⟨by norm_num, by norm_num⟩, div_one,
        show (1 - (1 / 3 : ℝ)) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    have hq2 : μ₁.quantile (2 / 3) = Real.log 3 := by
      rw [quantile_expMeasure one_pos ⟨by norm_num, by norm_num⟩, div_one,
        show (1 - (2 / 3 : ℝ)) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    have hd1 : HasDerivAt (cdf μ₁) (2 / 3) (μ₁.quantile (1 / 3)) := by
      rw [hq1]; have h := hasDerivAt_cdf_expMeasure_one
        (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2))
      rwa [Real.exp_neg, Real.exp_log (by norm_num), inv_div] at h
    have hd2 : HasDerivAt (cdf μ₁) (1 / 3) (μ₁.quantile (2 / 3)) := by
      rw [hq2]; have h := hasDerivAt_cdf_expMeasure_one (Real.log_pos (by norm_num : (1 : ℝ) < 3))
      rwa [Real.exp_neg, Real.exp_log (by norm_num), ← one_div] at h
    refine ⟨hd1, hd2, by norm_num, by norm_num,
      not_tendstoInDistribution_of_nonneg_gaussianReal (v := (13 / 2 : ℝ≥0)) (fun k ↦ by fun_prop)
        (fun k ω ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (by norm_num),
      not_tendstoInDistribution_of_nonneg_gaussianReal (v := (14 : ℝ≥0)) (fun k ↦ by fun_prop)
        (fun k ω ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (by norm_num)⟩
  · have hq1 : μ₂.quantile (1 / 3) = Real.exp (3 / 2) := by
      rw [quantile_logParetoMeasure one_pos ⟨by norm_num, by norm_num⟩]; congr 1; norm_num
    have hq2 : μ₂.quantile (2 / 3) = Real.exp 3 := by
      rw [quantile_logParetoMeasure one_pos ⟨by norm_num, by norm_num⟩]; congr 1; norm_num
    have hd1 : HasDerivAt (cdf μ₂) ((Real.exp (3 / 2) * (3 / 2) ^ 2)⁻¹) (μ₂.quantile (1 / 3)) := by
      rw [hq1]; have h := hasDerivAt_cdf_logParetoMeasure_one
        (Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 3 / 2))
      rwa [Real.log_exp] at h
    have hd2 : HasDerivAt (cdf μ₂) ((Real.exp 3 * 3 ^ 2)⁻¹) (μ₂.quantile (2 / 3)) := by
      rw [hq2]; have h := hasDerivAt_cdf_logParetoMeasure_one
        (Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 3))
      rwa [Real.log_exp] at h
    refine ⟨hd1, hd2, by positivity, by positivity,
      fun k hk ↦ not_integrable_empiricalRightFence_logParetoMeasure hk, fun htend ↦ ?_⟩
    have hzero : Tendsto (fun k : ℕ ↦ ∫ ω, empiricalRightFence ω (3 * k - 1) (1 / 3) ∂P₂)
        atTop (𝓝 0) := tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact (integral_undef (not_integrable_empiricalRightFence_logParetoMeasure hk).1).symm)
    have hq_pos : 0 < μ₂.quantile (1 - 1 / 3) := by
      rw [show (1 - (1 / 3 : ℝ)) = 2 / 3 by norm_num, hq2]; exact Real.exp_pos 3
    linarith [tendsto_nhds_unique htend hzero,
      hq_pos.trans_le (quantile_le_rightFence μ₂ (by norm_num) (by norm_num))]

end Papers.arxiv_1902_03810

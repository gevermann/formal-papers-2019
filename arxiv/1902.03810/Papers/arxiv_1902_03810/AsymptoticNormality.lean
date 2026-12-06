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

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_1902_03810.AsymptoticFences

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Data.Fin.Tuple.Spacing
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Basic
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.Quantile
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Asymptotic Normality and Confidence Intervals for Empirical $p$-Fences

This module establishes joint bivariate asymptotic normality of central empirical quantiles, the
multivariate delta-method limit laws for signed normalized empirical $p$-left and $p$-right fences,
and asymptotic $(1 - \alpha)$ coverage of two-sided normal confidence intervals along central
order-statistic sample sizes $n = (s + 1) k - 1$ at level $p = 1 / (s + 1)$ under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_1902_03810.leftFenceAsympVar`,
  `Papers.arxiv_1902_03810.rightFenceAsympVar`,
  `Papers.arxiv_1902_03810.centralOrderStatCovMatrix`: asymptotic variances $V_{L,F,s}$,
  $V_{R,F,s}$ and bivariate order-statistic asymptotic covariance matrix $D$.
* `Papers.arxiv_1902_03810.tendstoInDistribution_centralOrderStatistics`: joint bivariate
  asymptotic normality of the normalized central empirical quantiles
  $\sqrt{(s + 1) k - 1}\,(F_n^\leftarrow(1 / (s + 1)) - F^\leftarrow(1 / (s + 1)),\,
  F_n^\leftarrow(s / (s + 1)) - F^\leftarrow(s / (s + 1)))$.
* `Papers.arxiv_1902_03810.tendstoInDistribution_empiricalLeftFence`,
  `Papers.arxiv_1902_03810.tendstoInDistribution_empiricalRightFence`: asymptotic normality of
  the signed normalized empirical left and right fences.
* `Papers.arxiv_1902_03810.tendsto_leftFence_confidenceInterval_prob`,
  `Papers.arxiv_1902_03810.tendsto_rightFence_confidenceInterval_prob`: asymptotic $(1 - \alpha)$
  coverage of the two-sided normal confidence intervals for $L(F, 1 / (s + 1))$ and
  $R(F, 1 / (s + 1))$.
* `Papers.arxiv_1902_03810.pareto_rightFence_asymptoticNormality_joint`: joint verification on
  the heavy-tailed law `paretoMeasure 1 3` (`s = 3`, `α = 1 / 20`).

## Source correspondence

Corresponds to Section 4 and the Appendix of Pavlina Jordanova, *Tails and probabilities for
$p$-outside values* (`arXiv:1902.03810`, `May_2019_Tails_and_probabilities_for_p_outliers.tex`):
* Theorem 5 (Eqs. (34)–(35), lines 975–986) and Appendix proof (lines 1375–1450):
  `tendstoInDistribution_centralOrderStatistics`, `tendstoInDistribution_empiricalLeftFence`,
  `tendstoInDistribution_empiricalRightFence`.
* Asymptotic confidence intervals (Eqs. (36)–(37), lines 1001–1008):
  `tendsto_leftFence_confidenceInterval_prob`, `tendsto_rightFence_confidenceInterval_prob`.

## Formalization Notes

* In Theorem 5 (Eqs. (34)–(35), lines 980–984), the displayed formulas write absolute value bars
  $\sqrt{(s + 1) k - 1}\,|L_n - L|$ and $\sqrt{(s + 1) k - 1}\,|R_n - R|$ while claiming
  convergence in distribution to centered Gaussian laws $\mathcal{N}(0, V_{L,F,s})$ and
  $\mathcal{N}(0, V_{R,F,s})$ (disproved on `expMeasure 1` in `Papers.arxiv_1902_03810.Errata`);
  both the Appendix delta-method proof (lines 1391–1450) and the two-sided confidence intervals
  Eqs. (36)–(37) apply to the signed normalized errors $\sqrt{(s + 1) k - 1}\,(L_n - L)$ and
  $\sqrt{(s + 1) k - 1}\,(R_n - R)$ formalized here. See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1902_03810

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Local Quantile Differentiability and Sample Measurability Helpers -/

section LocalHelpers

private lemma continuousAt_quantile_of_upperQuantile_eq (μ : Measure ℝ) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hq : μ.upperQuantile u = μ.quantile u) :
    ContinuousAt μ.quantile u := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhds hu0 hu1,
        eventually_gt_nhds ((Measure.lt_quantile_iff μ hu0 hu1).mp ha)] with v hv hav
    exact (Measure.lt_quantile_iff μ hv.1 hv.2).mpr hav
  · let b' := (μ.quantile u + b) / 2
    have hlt : u < cdf μ b' :=
      Measure.lt_cdf_of_upperQuantile_lt μ hu1 (by rw [hq]; dsimp [b']; linarith)
    filter_upwards [Ioo_mem_nhds hu0 hu1, eventually_lt_nhds hlt] with v hv hvb
    exact ((Measure.quantile_le_iff μ hv.1 hv.2).mpr hvb.le).trans_lt (by dsimp [b']; linarith)

private lemma hasDerivAt_quantile_of_hasDerivAt_cdf_local (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u c : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hc : 0 < c)
    (hd : HasDerivAt (cdf μ) c (μ.quantile u)) :
    HasDerivAt μ.quantile c⁻¹ u := by
  set q := μ.quantile u
  have hcdf_q : cdf μ q = u :=
    Measure.cdf_quantile' μ hu0 hu1 ((Measure.continuousAt_cdf_iff μ q).mp hd.continuousAt)
  have hcont_q : ContinuousAt μ.quantile u :=
    continuousAt_quantile_of_upperQuantile_eq μ hu0 hu1
      (upperQuantile_eq_quantile_of_hasDerivAt_cdf μ hu0 hu1 hc hd)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hd0 := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp hd)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let η := min (c / 2) (c ^ 2 * ε / 8)
  have hη : 0 < η := lt_min (half_pos hc) (by positivity)
  have hev_cdf : ∀ᶠ y in 𝓝 q, |cdf μ y - u - c * (y - q)| ≤ η * |y - q| := by
    have hsub : Continuous (fun y : ℝ ↦ y - q) := continuous_id.sub continuous_const
    have h0 : Tendsto (fun y : ℝ ↦ y - q) (𝓝 q) (𝓝 0) := by simpa [sub_self] using hsub.tendsto q
    filter_upwards [h0.eventually (hd0 hη)] with y hy
    have hy' : |cdf μ y - u - (y - q) * c| ≤ η * |y - q| := by
      simpa [hcdf_q, add_sub_cancel, Real.norm_eq_abs] using hy
    rwa [mul_comm (y - q) c] at hy'
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hev_cdf
  have hu_cont : Continuous (fun h : ℝ ↦ u + h) := continuous_const.add continuous_id
  have hu_add : Tendsto (fun h : ℝ ↦ u + h) (𝓝 0) (𝓝 u) := by simpa using hu_cont.tendsto 0
  have hev_q : ∀ᶠ h in 𝓝 (0 : ℝ), |μ.quantile (u + h) - q| < r₀ / 2 :=
    (hcont_q.tendsto.comp hu_add).eventually (Metric.ball_mem_nhds q (half_pos hr₀))
  have hpow_c : Continuous (fun h : ℝ ↦ h ^ 2) := continuous_pow 2
  have hpow : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by simpa using hpow_c.tendsto 0
  have habs_c : Continuous (fun h : ℝ ↦ (c + η) * |h|) := continuous_const.mul continuous_abs
  have habs_t : Tendsto (fun h : ℝ ↦ (c + η) * |h|) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using habs_c.tendsto 0
  have hbnd_pos : 0 < min (1 : ℝ) (c * ε / 2) := lt_min zero_lt_one (by positivity)
  filter_upwards [hev_q, hu_add.eventually (Ioo_mem_nhds hu0 hu1),
      hpow.eventually (Iio_mem_nhds (half_pos hr₀)),
      habs_t.eventually (Iio_mem_nhds hbnd_pos)] with h hq_lt huh hh2 hh_lt
  have hh_lin : (c + η) * |h| ≤ min 1 (c * ε / 2) := hh_lt.le
  simp only [Real.norm_eq_abs, smul_eq_mul]
  by_cases hh0 : h = 0
  · subst hh0; simp
  · set x := μ.quantile (u + h)
    have hδ_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh0
    have habs_sub : |x - h ^ 2 - q| ≤ |x - q| + h ^ 2 := by
      calc |x - h ^ 2 - q| = |(x - q) + (-h ^ 2)| := by ring_nf
      _ ≤ |x - q| + |-h ^ 2| := abs_add_le _ _
      _ = |x - q| + h ^ 2 := by rw [abs_neg, abs_of_pos hδ_pos]
    have hb1 := hball (by rw [Real.dist_eq]; linarith : dist x q < r₀)
    have hb2 := hball (by rw [Real.dist_eq]; linarith : dist (x - h ^ 2) q < r₀)
    have hcdf_ge : u + h ≤ cdf μ x := Measure.le_cdf_quantile μ huh.2
    have hcdf_lt : cdf μ (x - h ^ 2) < u + h :=
      (Measure.lt_quantile_iff μ huh.1 huh.2).mp (by linarith)
    have hineq1 : h - c * (x - q) ≤ η * |x - q| := by linarith [(abs_le.mp hb1).2]
    have hineq2 : c * (x - q) - h ≤ η * |x - q| + (c + η) * h ^ 2 := by
      have hmul : η * |x - h ^ 2 - q| ≤ η * |x - q| + η * h ^ 2 := by nlinarith
      linarith [(abs_le.mp hb2).1]
    have habs_diff : |c * (x - q) - h| ≤ η * |x - q| + (c + η) * h ^ 2 :=
      abs_le.mpr ⟨by nlinarith [abs_nonneg (x - q)], hineq2⟩
    have hsq_eq : h ^ 2 = |h| * |h| := by rw [← sq_abs, sq]
    have hx_bound : c * |x - q| ≤ 4 * |h| := by
      have htri : c * |x - q| - |h| ≤ |c * (x - q) - h| := by
        simpa [abs_mul, abs_of_pos hc] using abs_sub_abs_le_abs_sub (c * (x - q)) h
      have hsq_le : (c + η) * h ^ 2 ≤ |h| := by
        rw [hsq_eq, ← mul_assoc]
        simpa using mul_le_mul_of_nonneg_right (hh_lin.trans (min_le_left _ _)) (abs_nonneg h)
      nlinarith [min_le_left (c / 2) (c ^ 2 * ε / 8), abs_nonneg (x - q)]
    have hscale : |x - q - h * c⁻¹| = c⁻¹ * |c * (x - q) - h| := by
      rw [show x - q - h * c⁻¹ = c⁻¹ * (c * (x - q) - h) by field_simp [hc.ne'],
        abs_mul, abs_of_pos (inv_pos.mpr hc)]
    rw [hscale]
    have h1 : η * |x - q| ≤ c * (ε / 2) * |h| := by
      have := mul_le_mul_of_nonneg_left hx_bound hη.le
      have := mul_le_mul_of_nonneg_right (min_le_right (c / 2) (c ^ 2 * ε / 8)) (abs_nonneg h)
      nlinarith [abs_nonneg (x - q)]
    have h2 : (c + η) * h ^ 2 ≤ c * (ε / 2) * |h| := by
      rw [hsq_eq, ← mul_assoc]
      linarith [mul_le_mul_of_nonneg_right (hh_lin.trans (min_le_right _ _)) (abs_nonneg h)]
    calc c⁻¹ * |c * (x - q) - h| ≤ c⁻¹ * (c * ε * |h|) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc.le)
      _ = ε * |h| := by field_simp [hc.ne']

private lemma aemeasurable_sampleSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hlaw : ∀ m, HasLaw (X m) μ P) :
    AEMeasurable (fun ω : Ω ↦ fun m : ℕ ↦ X m ω) P :=
  aemeasurable_pi_iff.mpr fun m ↦ (hlaw m).aemeasurable

end LocalHelpers

/-! ### Joint Central Order-Statistic Normality and Fence Delta Method -/

section AsymptoticNormality

/-- Asymptotic variance $V_{L,F,s}$ of $\sqrt{(s + 1) k - 1}\,(L_n - L)$ at level $1 / (s + 1)$
when `cdf μ` has positive derivatives `c` and `d` at the lower and upper central quantiles. -/
def leftFenceAsympVar (s : ℕ) (c d : ℝ) : ℝ :=
  (s : ℝ) / ((s : ℝ) + 1) ^ 2 *
    (((s : ℝ) + 1) ^ 2 / c ^ 2 - 2 * ((s : ℝ) + 1) / (c * d) + (s : ℝ) ^ 2 / d ^ 2)

/-- Unfolding identity for `Papers.arxiv_1902_03810.leftFenceAsympVar`. -/
theorem leftFenceAsympVar_def (s : ℕ) (c d : ℝ) :
    leftFenceAsympVar s c d =
      (s : ℝ) / ((s : ℝ) + 1) ^ 2 *
        (((s : ℝ) + 1) ^ 2 / c ^ 2 - 2 * ((s : ℝ) + 1) / (c * d) + (s : ℝ) ^ 2 / d ^ 2) := by rfl

/-- Asymptotic variance $V_{R,F,s}$ of $\sqrt{(s + 1) k - 1}\,(R_n - R)$ at level $1 / (s + 1)$
when `cdf μ` has positive derivatives `c` and `d` at the lower and upper central quantiles. -/
def rightFenceAsympVar (s : ℕ) (c d : ℝ) : ℝ :=
  (s : ℝ) / ((s : ℝ) + 1) ^ 2 *
    ((s : ℝ) ^ 2 / c ^ 2 - 2 * ((s : ℝ) + 1) / (c * d) + ((s : ℝ) + 1) ^ 2 / d ^ 2)

/-- Unfolding identity for `Papers.arxiv_1902_03810.rightFenceAsympVar`. -/
theorem rightFenceAsympVar_def (s : ℕ) (c d : ℝ) :
    rightFenceAsympVar s c d =
      (s : ℝ) / ((s : ℝ) + 1) ^ 2 *
        ((s : ℝ) ^ 2 / c ^ 2 - 2 * ((s : ℝ) + 1) / (c * d) + ((s : ℝ) + 1) ^ 2 / d ^ 2) := by rfl

private lemma leftFenceAsympVar_eq_sq_add (s : ℕ) (c d : ℝ) :
    leftFenceAsympVar s c d =
      (s : ℝ) / ((s : ℝ) + 1) ^ 2 *
        ((((s : ℝ) + 1) / c - 1 / d) ^ 2 + ((s : ℝ) ^ 2 - 1) * (1 / d) ^ 2) := by
  rw [leftFenceAsympVar_def]; congr 1
  by_cases hc : c = 0
  · subst hc; simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0), div_eq_mul_inv]; ring
  · by_cases hd : d = 0
    · subst hd; simp only [div_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, add_zero,
        div_pow]
    · field_simp [hc, hd]; ring

private lemma rightFenceAsympVar_eq_sq_add (s : ℕ) (c d : ℝ) :
    rightFenceAsympVar s c d =
      (s : ℝ) / ((s : ℝ) + 1) ^ 2 *
        ((1 / c - ((s : ℝ) + 1) / d) ^ 2 + ((s : ℝ) ^ 2 - 1) * (1 / c) ^ 2) := by
  rw [rightFenceAsympVar_def]; congr 1
  by_cases hc : c = 0
  · subst hc; simp only [div_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_sub, mul_zero,
      add_zero, neg_sq, div_pow]; ring
  · by_cases hd : d = 0
    · subst hd; simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), div_eq_mul_inv]; ring
    · field_simp [hc, hd]; ring

/-- Nonnegativity of `leftFenceAsympVar s c d` for all `s : ℕ` and `c, d : ℝ`. -/
theorem leftFenceAsympVar_nonneg (s : ℕ) (c d : ℝ) : 0 ≤ leftFenceAsympVar s c d := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [leftFenceAsympVar_def]
  · rw [leftFenceAsympVar_eq_sq_add]
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast (α := ℝ).mpr hs
    have hsq : 0 ≤ (s : ℝ) ^ 2 - 1 := by nlinarith
    positivity

/-- Nonnegativity of `rightFenceAsympVar s c d` for all `s : ℕ` and `c, d : ℝ`. -/
theorem rightFenceAsympVar_nonneg (s : ℕ) (c d : ℝ) : 0 ≤ rightFenceAsympVar s c d := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [rightFenceAsympVar_def]
  · rw [rightFenceAsympVar_eq_sq_add]
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast (α := ℝ).mpr hs
    have hsq : 0 ≤ (s : ℝ) ^ 2 - 1 := by nlinarith
    positivity

/-- Strict positivity of `leftFenceAsympVar s c d` for `2 ≤ s`, `0 < c`, and `0 < d`. -/
theorem leftFenceAsympVar_pos {s : ℕ} {c d : ℝ} (hs : 2 ≤ s) (hc : 0 < c) (hd : 0 < d) :
    0 < leftFenceAsympVar s c d := by
  rw [leftFenceAsympVar_def]
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hnum : 0 < (((s : ℝ) + 1) * d - c) ^ 2 + ((s : ℝ) ^ 2 - 1) * c ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by nlinarith) (sq_pos_of_pos hc))
  have hfrac : (((s : ℝ) + 1) ^ 2 / c ^ 2 - 2 * ((s : ℝ) + 1) / (c * d) + (s : ℝ) ^ 2 / d ^ 2) =
      ((((s : ℝ) + 1) * d - c) ^ 2 + ((s : ℝ) ^ 2 - 1) * c ^ 2) / (c ^ 2 * d ^ 2) := by
    field_simp [hc.ne', hd.ne']; ring
  rw [hfrac]
  exact mul_pos (by positivity) (div_pos hnum (mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos hd)))

/-- Strict positivity of `rightFenceAsympVar s c d` for `2 ≤ s`, `0 < c`, and `0 < d`. -/
theorem rightFenceAsympVar_pos {s : ℕ} {c d : ℝ} (hs : 2 ≤ s) (hc : 0 < c) (hd : 0 < d) :
    0 < rightFenceAsympVar s c d := by
  rw [rightFenceAsympVar_def]
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hnum : 0 < (d - ((s : ℝ) + 1) * c) ^ 2 + ((s : ℝ) ^ 2 - 1) * d ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by nlinarith) (sq_pos_of_pos hd))
  have hfrac : ((s : ℝ) ^ 2 / c ^ 2 - 2 * ((s : ℝ) + 1) / (c * d) + ((s : ℝ) + 1) ^ 2 / d ^ 2) =
      ((d - ((s : ℝ) + 1) * c) ^ 2 + ((s : ℝ) ^ 2 - 1) * d ^ 2) / (c ^ 2 * d ^ 2) := by
    field_simp [hc.ne', hd.ne']; ring
  rw [hfrac]
  exact mul_pos (by positivity) (div_pos hnum (mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos hd)))

private lemma leftFenceAsympVar_pos_of_hasDerivAt {μ : Measure ℝ} {s : ℕ} {c d : ℝ}
    (hs : 1 ≤ s) (hc_pos : 0 < c) (hd_pos : 0 < d)
    (hc : HasDerivAt (cdf μ) c (μ.quantile (1 / ((s : ℝ) + 1))))
    (hd : HasDerivAt (cdf μ) d (μ.quantile ((s : ℝ) / ((s : ℝ) + 1)))) :
    0 < leftFenceAsympVar s c d := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · have hcd : c = d := hc.unique (by simpa using hd)
    subst hcd; rw [leftFenceAsympVar_eq_sq_add]
    have hpos : 0 < ((((1 : ℕ) : ℝ) + 1) / c - 1 / c) ^ 2 := by
      rw [show (((1 : ℕ) : ℝ) + 1) / c - 1 / c = 1 / c by ring]; positivity
    exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg hpos (by norm_num))
  · exact leftFenceAsympVar_pos hs2 hc_pos hd_pos

private lemma rightFenceAsympVar_pos_of_hasDerivAt {μ : Measure ℝ} {s : ℕ} {c d : ℝ}
    (hs : 1 ≤ s) (hc_pos : 0 < c) (hd_pos : 0 < d)
    (hc : HasDerivAt (cdf μ) c (μ.quantile (1 / ((s : ℝ) + 1))))
    (hd : HasDerivAt (cdf μ) d (μ.quantile ((s : ℝ) / ((s : ℝ) + 1)))) :
    0 < rightFenceAsympVar s c d := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · have hcd : c = d := hc.unique (by simpa using hd)
    subst hcd; rw [rightFenceAsympVar_eq_sq_add]
    have hpos : 0 < (1 / c - (((1 : ℕ) : ℝ) + 1) / c) ^ 2 := by
      rw [show 1 / c - (((1 : ℕ) : ℝ) + 1) / c = -(1 / c) by ring, neg_sq]; positivity
    exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg hpos (by norm_num))
  · exact rightFenceAsympVar_pos hs2 hc_pos hd_pos

/-- Asymptotic covariance matrix $D$ of the normalized central order-statistic pair
$\sqrt{(s + 1) k - 1}\,(X_{(k, n)} - F^\leftarrow(1 / (s + 1)),\,
X_{(s k, n)} - F^\leftarrow(s / (s + 1)))$. -/
def centralOrderStatCovMatrix (s : ℕ) (c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / ((s : ℝ) + 1) ^ 2) •
    Matrix.of ![![(s : ℝ) / c ^ 2, 1 / (c * d)], ![1 / (c * d), (s : ℝ) / d ^ 2]]

/-- Unfolding identity for `Papers.arxiv_1902_03810.centralOrderStatCovMatrix`. -/
theorem centralOrderStatCovMatrix_def (s : ℕ) (c d : ℝ) :
    centralOrderStatCovMatrix s c d =
      (1 / ((s : ℝ) + 1) ^ 2) •
        Matrix.of ![![(s : ℝ) / c ^ 2, 1 / (c * d)], ![1 / (c * d), (s : ℝ) / d ^ 2]] := by
  rfl

/-- Positive semidefiniteness of `centralOrderStatCovMatrix s c d` for `1 ≤ s`. -/
theorem posSemidef_centralOrderStatCovMatrix {s : ℕ} (hs : 1 ≤ s) (c d : ℝ) :
    (centralOrderStatCovMatrix s c d).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [centralOrderStatCovMatrix_def]
  · simp only [star_trivial, centralOrderStatCovMatrix_def, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast (α := ℝ).mpr hs
    have hquad : x 0 * (1 / ((s : ℝ) + 1) ^ 2 * ((s : ℝ) / c ^ 2) * x 0 +
          1 / ((s : ℝ) + 1) ^ 2 * (1 / (c * d)) * x 1) +
        x 1 * (1 / ((s : ℝ) + 1) ^ 2 * (1 / (c * d)) * x 0 +
          1 / ((s : ℝ) + 1) ^ 2 * ((s : ℝ) / d ^ 2) * x 1) =
        1 / ((s : ℝ) + 1) ^ 2 *
          ((x 0 / c + x 1 / d) ^ 2 + ((s : ℝ) - 1) * ((x 0 / c) ^ 2 + (x 1 / d) ^ 2)) := by
      have h0 : x 0 * ((s : ℝ) / c ^ 2 * x 0) = (s : ℝ) * (x 0 / c) ^ 2 := by rw [div_pow]; ring
      have h1 : x 1 * ((s : ℝ) / d ^ 2 * x 1) = (s : ℝ) * (x 1 / d) ^ 2 := by rw [div_pow]; ring
      have h01 : 1 / (c * d) * x 1 * x 0 = (x 0 / c) * (x 1 / d) := by
        rw [div_mul_div_comm]; ring
      linear_combination (1 / ((s : ℝ) + 1) ^ 2) * (h0 + h1 + 2 * h01)
    rw [hquad]
    have hnn : 0 ≤ (x 0 / c + x 1 / d) ^ 2 + ((s : ℝ) - 1) * ((x 0 / c) ^ 2 + (x 1 / d) ^ 2) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    exact mul_nonneg (by positivity) hnn

private lemma card_filter_val_lt (s : ℕ) :
    (Finset.univ.filter fun j : Fin (s + 1) ↦ j.val < s).card = s := by
  have heq : (Finset.univ.filter fun j : Fin (s + 1) ↦ j.val < s) =
      Finset.univ.erase (Fin.last s) := by ext j; simp [Fin.ext_iff]; omega
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private lemma measurable_euclideanCoord {m : ℕ} (i : Fin m) :
    Measurable (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) :=
  (measurable_pi_apply i).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous.measurable

private def gammaBlockMap (μ : Measure ℝ) (s : ℕ) (y : EuclideanSpace ℝ (Fin (s + 1))) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![μ.quantile (y 0 / ∑ j, y j),
    μ.quantile ((∑ j with j.val < s, y j) / ∑ j, y j)]

private def gammaBlockJacobian (s : ℕ) (c d : ℝ) : Matrix (Fin 2) (Fin (s + 1)) ℝ :=
  Matrix.of fun i j ↦
    match i with
    | 0 => c⁻¹ * (if j.val = 0 then (s : ℝ) else -1) / ((s : ℝ) + 1) ^ 2
    | 1 => d⁻¹ * (if j.val < s then (1 : ℝ) else -(s : ℝ)) / ((s : ℝ) + 1) ^ 2

private lemma gammaBlockJacobian_cov (s : ℕ) (hs : 1 ≤ s) {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    ((s : ℝ) + 1) • (gammaBlockJacobian s c d * (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) *
      (gammaBlockJacobian s c d).transpose) = centralOrderStatCovMatrix s c d := by
  rw [Matrix.mul_one, centralOrderStatCovMatrix_def]
  have hs0 : ((s : ℝ) + 1) ≠ 0 := by positivity
  have hpart : ∀ f : Fin (s + 1) → ℝ, ∑ j : Fin (s + 1), f j =
      f 0 + (∑ j : Fin (s + 1) with 0 < j.val ∧ j.val < s, f j) + f (Fin.last s) := fun f ↦ by
    have h0_ne : (0 : Fin (s + 1)) ≠ Fin.last s := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (s + 1))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0_ne.symm, Finset.mem_univ _⟩)]
    have hmid : (Finset.univ.erase (0 : Fin (s + 1))).erase (Fin.last s) =
        Finset.univ.filter (fun j : Fin (s + 1) ↦ 0 < j.val ∧ j.val < s) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_filter, true_and, and_true]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦ h2 (Fin.ext h0),
          lt_of_le_of_ne (Nat.le_of_lt_succ j.2) fun hs' ↦ h1 (Fin.ext hs')⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2.ne (congrArg Fin.val h),
          fun h ↦ h1.ne' (congrArg Fin.val h)⟩⟩
    rw [hmid]; ring
  have hcard_mid : ((Finset.univ.filter fun j : Fin (s + 1) ↦ 0 < j.val ∧ j.val < s).card : ℝ) =
      (s : ℝ) - 1 := by
    have h1 := hpart (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one] at h1
    linarith
  have hJ0 : ∀ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ 0 < j.val ∧ j.val < s),
      gammaBlockJacobian s c d 0 j = c⁻¹ * (-1) / ((s : ℝ) + 1) ^ 2 := fun j hj ↦ by
    have := (Finset.mem_filter.mp hj).2.1
    dsimp [gammaBlockJacobian]; rw [ite_eq_right_iff.mpr (by omega)]
  have hJ1 : ∀ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ 0 < j.val ∧ j.val < s),
      gammaBlockJacobian s c d 1 j = d⁻¹ * 1 / ((s : ℝ) + 1) ^ 2 := fun j hj ↦ by
    have := (Finset.mem_filter.mp hj).2.2
    dsimp [gammaBlockJacobian]; rw [ite_eq_left_iff.mpr (by omega)]
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Matrix.of_apply]
  · dsimp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [hpart, Finset.sum_congr rfl fun j hj ↦ by rw [hJ0 j hj], Finset.sum_const, nsmul_eq_mul,
      hcard_mid]
    simp only [gammaBlockJacobian, Matrix.of_apply, Fin.val_zero, ↓reduceIte, Fin.val_last,
      show s ≠ 0 by omega]
    field_simp [hs0, hc]; ring
  · dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [hpart, Finset.sum_congr rfl fun j hj ↦ by rw [hJ0 j hj, hJ1 j hj], Finset.sum_const,
      nsmul_eq_mul, hcard_mid]
    simp only [gammaBlockJacobian, Matrix.of_apply, Fin.val_zero, ↓reduceIte, show 0 < s by omega,
      Fin.val_last, show s ≠ 0 by omega, lt_irrefl]
    field_simp [hs0, hc, hd]; ring
  · dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [hpart, Finset.sum_congr rfl fun j hj ↦ by rw [hJ1 j hj, hJ0 j hj], Finset.sum_const,
      nsmul_eq_mul, hcard_mid]
    simp only [gammaBlockJacobian, Matrix.of_apply, Fin.val_zero, ↓reduceIte, show 0 < s by omega,
      Fin.val_last, show s ≠ 0 by omega, lt_irrefl]
    field_simp [hs0, hc, hd]; ring
  · dsimp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hpart, Finset.sum_congr rfl fun j hj ↦ by rw [hJ1 j hj], Finset.sum_const, nsmul_eq_mul,
      hcard_mid]
    simp only [gammaBlockJacobian, Matrix.of_apply, Fin.val_zero, ↓reduceIte, show 0 < s by omega,
      Fin.val_last, lt_irrefl]
    field_simp [hs0, hd]; ring

private lemma hasFDerivAt_gammaBlockMap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s : ℕ} {c d : ℝ} (hs : 1 ≤ s) (hc_pos : 0 < c) (hd_pos : 0 < d)
    (hc : HasDerivAt (cdf μ) c (μ.quantile (1 / ((s : ℝ) + 1))))
    (hd : HasDerivAt (cdf μ) d (μ.quantile ((s : ℝ) / ((s : ℝ) + 1)))) :
    HasFDerivAt (gammaBlockMap μ s)
      (LinearMap.toContinuousLinearMap (gammaBlockJacobian s c d).toEuclideanLin)
      (WithLp.toLp 2 fun _ : Fin (s + 1) ↦ (1 : ℝ)) := by
  set θ : EuclideanSpace ℝ (Fin (s + 1)) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs1_ne : ((s : ℝ) + 1) ≠ 0 := by positivity
  have hu1_0 : (0 : ℝ) < 1 / ((s : ℝ) + 1) := by positivity
  have hu1_1 : 1 / ((s : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [Nat.one_le_cast (α := ℝ).mpr hs]
  have hu2_0 : (0 : ℝ) < (s : ℝ) / ((s : ℝ) + 1) := by positivity
  have hu2_1 : (s : ℝ) / ((s : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hqc := hasDerivAt_quantile_of_hasDerivAt_cdf_local μ hu1_0 hu1_1 hc_pos hc
  have hqd := hasDerivAt_quantile_of_hasDerivAt_cdf_local μ hu2_0 hu2_1 hd_pos hd
  let L_tot : EuclideanSpace ℝ (Fin (s + 1)) →L[ℝ] ℝ := ∑ j : Fin (s + 1), EuclideanSpace.proj j
  let L_top : EuclideanSpace ℝ (Fin (s + 1)) →L[ℝ] ℝ :=
    ∑ j : Fin (s + 1) with j.val < s, EuclideanSpace.proj j
  let L_zero : EuclideanSpace ℝ (Fin (s + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have htot_θ : ∑ j : Fin (s + 1), θ j = (s : ℝ) + 1 := by simp [θ]
  have htop_θ : ∑ j : Fin (s + 1) with j.val < s, θ j = (s : ℝ) := by simp [θ, card_filter_val_lt]
  have hLz : L_zero θ = 1 := rfl
  have hLp : L_top θ = (s : ℝ) := by simp [L_top, sum_apply, htop_θ]
  have hLt : L_tot θ = (s : ℝ) + 1 := by simp [L_tot, sum_apply, htot_θ]
  have hinv_tot : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (s + 1)) ↦ (L_tot y)⁻¹)
      ((-(((s : ℝ) + 1) ^ 2)⁻¹) • L_tot) θ :=
    HasDerivAt.comp_hasFDerivAt θ (hLt.symm ▸ hasDerivAt_inv hs1_ne) L_tot.hasFDerivAt
  have hr0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (s + 1)) ↦ y 0 / ∑ j, y j)
      ((((s : ℝ) + 1) ^ 2)⁻¹ • (((s : ℝ) + 1) • L_zero - (1 : ℝ) • L_tot)) θ := by
    convert (L_zero.hasFDerivAt (x := θ)).mul hinv_tot using 1
    · ext y; simp [L_tot, L_zero, sum_apply, div_eq_mul_inv]
    · ext v; simp only [hLz, hLt, add_apply, sub_apply, smul_apply, smul_eq_mul]
      field_simp [hs1_ne]; ring
  have hr1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (s + 1)) ↦ (∑ j with j.val < s, y j) / ∑ j, y j)
      ((((s : ℝ) + 1) ^ 2)⁻¹ • (((s : ℝ) + 1) • L_top - (s : ℝ) • L_tot)) θ := by
    convert (L_top.hasFDerivAt (x := θ)).mul hinv_tot using 1
    · ext y; simp [L_tot, L_top, sum_apply, div_eq_mul_inv]
    · ext v; simp only [hLp, hLt, add_apply, sub_apply, smul_apply, smul_eq_mul]
      field_simp [hs1_ne]; ring
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (s + 1)) ↦ μ.quantile (y 0 / ∑ j, y j))
      (c⁻¹ • ((((s : ℝ) + 1) ^ 2)⁻¹ • (((s : ℝ) + 1) • L_zero - (1 : ℝ) • L_tot))) θ :=
    HasDerivAt.comp_hasFDerivAt θ ((show θ 0 / ∑ j, θ j = 1 / ((s : ℝ) + 1) by rw [htot_θ]) ▸ hqc)
      hr0
  have hf1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (s + 1)) ↦
        μ.quantile ((∑ j with j.val < s, y j) / ∑ j, y j))
      (d⁻¹ • ((((s : ℝ) + 1) ^ 2)⁻¹ • (((s : ℝ) + 1) • L_top - (s : ℝ) • L_tot))) θ :=
    HasDerivAt.comp_hasFDerivAt θ
      ((show (∑ j with j.val < s, θ j) / ∑ j, θ j = (s : ℝ) / ((s : ℝ) + 1) by
          rw [htop_θ, htot_θ]) ▸ hqd) hr1
  let πMap : EuclideanSpace ℝ (Fin (s + 1)) →L[ℝ] Fin 2 → ℝ :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦
      match i with
      | 0 => c⁻¹ • ((((s : ℝ) + 1) ^ 2)⁻¹ • (((s : ℝ) + 1) • L_zero - (1 : ℝ) • L_tot))
      | 1 => d⁻¹ • ((((s : ℝ) + 1) ^ 2)⁻¹ • (((s : ℝ) + 1) • L_top - (s : ℝ) • L_tot))
  have hpi : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (s + 1)) ↦
        ![μ.quantile (y 0 / ∑ j, y j), μ.quantile ((∑ j with j.val < s, y j) / ∑ j, y j)])
      πMap θ := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact hf0
    · dsimp; exact hf1
  refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp θ hpi).congr_fderiv ?_
  ext v i
  rw [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
  change πMap v i = ((gammaBlockJacobian s c d).mulVec v.ofLp) i
  rw [ContinuousLinearMap.pi_apply]
  fin_cases i
  · dsimp only [Fin.zero_eta, L_zero, L_tot, gammaBlockJacobian]
    simp only [smul_apply, sub_apply, sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    have h0 : v 0 = ∑ j : Fin (s + 1), (if j.val = 0 then (1 : ℝ) else 0) * v j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (s + 1)))]
      simp only [Fin.val_zero, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_zero fun j hj ↦ by
        simp [show j.val ≠ 0 from Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)]]; ring
    change c⁻¹ * ((((s : ℝ) + 1) ^ 2)⁻¹ * (((s : ℝ) + 1) * v 0 - 1 * ∑ j, v j)) = _
    rw [h0, Finset.mul_sum, one_mul, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  · dsimp only [Fin.mk_one, L_top, L_tot, gammaBlockJacobian]
    simp only [smul_apply, sub_apply, sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    have htop : (∑ j with j.val < s, v j) =
        ∑ j : Fin (s + 1), (if j.val < s then (1 : ℝ) else 0) * v j := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
    change d⁻¹ * ((((s : ℝ) + 1) ^ 2)⁻¹ *
      (((s : ℝ) + 1) * (∑ j with j.val < s, v j) - (s : ℝ) * ∑ j, v j)) = _
    rw [htop, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring

private lemma map_centralPair_eq_gammaModel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P) :
    P.map (fun ω ↦ WithLp.toLp 2
        ![empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)),
          empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) ((s : ℝ) / ((s : ℝ) + 1))]) =
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin (s + 1) ↦ gammaMeasure 1 1).map
        (fun ω ↦ gammaBlockMap μ s
          ((k : ℝ)⁻¹ • ∑ m ∈ Finset.range k, WithLp.toLp 2 (ω m))) := by
  let n := (s + 1) * k - 1
  have hsk1 : 1 ≤ s * k := Nat.mul_pos hs hk
  have hn1 : n + 1 = (s + 1) * k := by
    have : 1 ≤ (s + 1) * k := le_trans hk (Nat.le_mul_of_pos_left k (by omega))
    dsimp [n]; omega
  have hk_lt_n : k - 1 < n := by
    have : 2 * k ≤ (s + 1) * k := Nat.mul_le_mul_right k (by omega)
    dsimp [n]; omega
  have hsk_lt_n : s * k - 1 < n := by
    have : s * k + k = (s + 1) * k := by ring
    dsimp [n]; omega
  let i₁ : Fin n := ⟨k - 1, hk_lt_n⟩
  let i₂ : Fin n := ⟨s * k - 1, hsk_lt_n⟩
  let U := uniformMeasure 0 1
  have hU_eq : U = volume.restrict (Ioo (0 : ℝ) 1) := by
    dsimp [U]; rw [TauCeti.Probability.uniformMeasure_eq_smul]; norm_num
    exact MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm
  have hq_map : U.map μ.quantile = μ := hU_eq ▸ μ.map_quantile_volume_Ioo
  have hmem : ∀ᵐ u ∂Measure.pi (fun _ : Fin n ↦ U), ∀ i, u i ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i ↦ Measure.tendsto_eval_ae_ae.eventually
      (hU_eq ▸ ae_restrict_mem measurableSet_Ioo)
  let qPair : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ WithLp.toLp 2 ![μ.quantile (v 0), μ.quantile (v 1)]
  have hqPair_meas : Measurable qPair :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp <|
      measurable_pi_iff.mpr fun i ↦ by
        fin_cases i <;> exact μ.measurable_quantile.comp (measurable_euclideanCoord _)
  let osPair : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![TauCeti.orderStatistic i₁ x, TauCeti.orderStatistic i₂ x]
  have hosPair_meas : Measurable osPair :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp <|
      measurable_pi_iff.mpr fun i ↦ by
        fin_cases i <;> exact TauCeti.measurable_orderStatistic _
  have hstep1 : P.map (fun ω ↦ WithLp.toLp 2
        ![empiricalQuantile (fun m ↦ X m ω) n (1 / ((s : ℝ) + 1)),
          empiricalQuantile (fun m ↦ X m ω) n ((s : ℝ) / ((s : ℝ) + 1))]) =
      ((Measure.pi fun _ : Fin n ↦ U).map osPair).map qPair := by
    have hfun : (fun ω ↦ WithLp.toLp 2
          ![empiricalQuantile (fun m ↦ X m ω) n (1 / ((s : ℝ) + 1)),
            empiricalQuantile (fun m ↦ X m ω) n ((s : ℝ) / ((s : ℝ) + 1))]) =
        osPair ∘ fun ω (i : Fin n) ↦ X i ω := by
      ext ω r; fin_cases r
      · dsimp only [Function.comp_apply, osPair, i₁, Fin.zero_eta, Matrix.cons_val_zero, n]
        rw [empiricalQuantile_lower_eq_seqOrderStatistic _ hk,
          seqOrderStatistic_of_mem _ ⟨hk, by dsimp [n] at hk_lt_n; omega⟩]
      · dsimp only [Function.comp_apply, osPair, i₂, Fin.mk_one, Matrix.cons_val_one, n]
        rw [empiricalQuantile_upper_eq_seqOrderStatistic _ hk,
          seqOrderStatistic_of_mem _ ⟨hsk1, by dsimp [n] at hsk_lt_n; omega⟩]
    have hpi_law := ((hindep.precomp Fin.val_injective).hasLaw_pi (fun i : Fin n ↦ hlaw i)).map_eq
    rw [hfun, ← AEMeasurable.map_map_of_aemeasurable hosPair_meas.aemeasurable
        (aemeasurable_pi_iff.mpr fun i : Fin n ↦ (hlaw i).aemeasurable),
      hpi_law, ← hq_map, ← Measure.pi_map_pi fun _ ↦ μ.measurable_quantile.aemeasurable,
      Measure.map_map hosPair_meas (by fun_prop), Measure.map_map hqPair_meas hosPair_meas]
    apply Measure.map_congr
    filter_upwards [hmem] with u hu
    ext r; fin_cases r
    · exact TauCeti.orderStatistic_comp_of_monotoneOn μ.quantile μ.monotoneOn_quantile hu i₁
    · exact TauCeti.orderStatistic_comp_of_monotoneOn μ.quantile μ.monotoneOn_quantile hu i₂
  let f : Fin (n + 1) → Fin (s + 1) := fun i ↦
    ⟨i.val / k, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
  have hf_surj : Function.Surjective f := fun j ↦
    ⟨⟨j.val * k, by have := Nat.mul_lt_mul_of_pos_right j.2 (by omega : 0 < k); omega⟩,
      Fin.ext (Nat.mul_div_cancel _ (by omega))⟩
  have hf_card : ∀ j : Fin (s + 1),
      (Finset.univ.filter fun i : Fin (n + 1) ↦ f i = j).card = k := fun j ↦ by
    trans (Finset.univ : Finset (Fin k)).card
    · symm
      refine Finset.card_bij
        (fun (m : Fin k) _ ↦ (⟨j.val * k + m.val, by
          have h1 : (j.val + 1) * k ≤ (s + 1) * k := Nat.mul_le_mul_right k j.2
          have h2 : j.val * k + k = (j.val + 1) * k := by ring
          have := m.2; omega⟩ : Fin (n + 1)))
        (fun m _ ↦ ?_) (fun m₁ _ m₂ _ h ↦ ?_) (fun i hi ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.ext_iff]
        rw [mul_comm j.val k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt m.2, add_zero]
      · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · have hij : i.val / k = j.val := congrArg Fin.val (Finset.mem_filter.mp hi).2
        refine ⟨⟨i.val % k, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp only; have hmod := Nat.div_add_mod i.val k; rw [hij, mul_comm] at hmod; exact hmod
    · simp
  let pairProj : EuclideanSpace ℝ (Fin (s + 1)) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![z 0, ∑ j with j.val < s, z j]
  have hpairProj_meas : Measurable pairProj :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp <|
      measurable_pi_iff.mpr fun r ↦ by
        fin_cases r
        · exact measurable_euclideanCoord 0
        · dsimp; exact Finset.measurable_fun_sum _ fun j _ ↦ measurable_euclideanCoord j
  let spMap : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) := fun u ↦
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
      (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i u))
  have hsp_comp : osPair = pairProj ∘ TauCeti.euclideanFiberSum f ∘ spMap := by
    ext u r
    let os := fun i : Fin n ↦ TauCeti.orderStatistic i u
    fin_cases r
    · dsimp only [Function.comp_apply, osPair, pairProj, Fin.zero_eta, Matrix.cons_val_zero, spMap]
      simp only [TauCeti.euclideanFiberSum_apply, EuclideanSpace.equiv,
        PiLp.coe_symm_continuousLinearEquiv]
      have hset : (Finset.univ.filter fun i : Fin (n + 1) ↦ f i = 0) = Finset.Iic i₁.castSucc := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.ext_iff,
          Fin.val_zero, Finset.mem_Iic, Fin.le_def, Fin.val_castSucc, i₁, Nat.div_eq_zero_iff]
        omega
      rw [hset, TauCeti.sum_Iic_tupleSpacings, sub_zero, Fin.snoc_castSucc]
    · dsimp only [Function.comp_apply, osPair, pairProj, Fin.mk_one, Matrix.cons_val_one, spMap]
      simp only [TauCeti.euclideanFiberSum_apply, EuclideanSpace.equiv,
        PiLp.coe_symm_continuousLinearEquiv]
      have hfib : (∑ j : Fin (s + 1) with j.val < s,
          ∑ i : Fin (n + 1) with f i = j, TauCeti.tupleSpacings 0 1 os i) =
          ∑ i : Fin (n + 1) with (f i).val < s, TauCeti.tupleSpacings 0 1 os i := by
        refine (Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl).trans
          (Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter fun i : Fin (n + 1) ↦ (f i).val < s)
            (t := Finset.univ.filter fun j : Fin (s + 1) ↦ j.val < s) (g := f)
            (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩) _)
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hj).2, h⟩, fun h ↦ h.2⟩
      have hset : (Finset.univ.filter fun i : Fin (n + 1) ↦ (f i).val < s) =
          Finset.Iic i₂.castSucc := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Finset.mem_Iic,
          Fin.le_def, Fin.val_castSucc, i₂, Nat.div_lt_iff_lt_mul (by omega : 0 < k)]
        omega
      rw [hfib, hset, TauCeti.sum_Iic_tupleSpacings, sub_zero, Fin.snoc_castSucc]
  have hsp_meas : Measurable spMap := by
    refine (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ?_)
    simp only [TauCeti.tupleSpacings_apply]
    have hsnoc : Measurable (fun u : Fin n → ℝ ↦
        (Fin.cons (0 : ℝ) (Fin.snoc (fun r ↦ TauCeti.orderStatistic r u) 1) :
          Fin (n + 2) → ℝ)) :=
      measurable_pi_iff.mpr fun m ↦ by
        refine Fin.cases measurable_const (fun m' ↦ ?_) m
        simp_rw [Fin.cons_succ]
        by_cases hm' : m'.val < n
        · let r₀ : Fin n := ⟨m'.val, hm'⟩
          have hm_eq : m' = r₀.castSucc := rfl
          rw [hm_eq]; simp_rw [Fin.snoc_castSucc]; exact TauCeti.measurable_orderStatistic r₀
        · have := m'.2
          have hm_last : m' = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
          subst hm_last; simp_rw [Fin.snoc_last]; exact measurable_const
    exact ((measurable_pi_apply i.succ).comp hsnoc).sub
      ((measurable_pi_apply i.castSucc).comp hsnoc)
  have hstep2 : (Measure.pi fun _ : Fin n ↦ U).map osPair =
      ((Measure.pi fun _ : Fin (s + 1) ↦ gammaMeasure (k : ℝ) 1).map
        TauCeti.Probability.dirichletNormalize).map pairProj := by
    rw [hsp_comp, ← Measure.map_map hpairProj_meas
        ((TauCeti.measurable_euclideanFiberSum f).comp hsp_meas),
      ← Measure.map_map (TauCeti.measurable_euclideanFiberSum f) hsp_meas,
      TauCeti.Probability.map_tupleSpacings_orderStatistics_pi_uniformMeasure n,
      TauCeti.Probability.map_euclideanFiberSum_dirichletMeasure hf_surj (fun _ ↦ zero_lt_one)]
    have hparam : (fun j : Fin (s + 1) ↦ ∑ i : Fin (n + 1) with f i = j, (1 : ℝ)) =
        fun _ ↦ (k : ℝ) := by ext j; simp [hf_card j]
    rw [hparam, TauCeti.Probability.dirichletMeasure_of_pos
      (fun _ ↦ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < k))]
  have _ : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  let P₁ := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin (s + 1) ↦ gammaMeasure 1 1
  have hsum_law : P₁.map (fun ω ↦ ∑ m ∈ Finset.range k, ω m) =
      Measure.pi fun _ : Fin (s + 1) ↦ gammaMeasure (k : ℝ) 1 := by
    let gSig : (_ : Fin k) × Fin (s + 1) → Fin (s + 1) := Sigma.snd
    have hg_surj : Function.Surjective gSig := fun j ↦ ⟨⟨⟨0, by omega⟩, j⟩, rfl⟩
    have hg_card : ∀ j : Fin (s + 1),
        (Finset.univ.filter fun p : (_ : Fin k) × Fin (s + 1) ↦ gSig p = j).card = k := fun j ↦ by
      trans (Finset.univ : Finset (Fin k)).card
      · symm
        exact Finset.card_bij (fun (m : Fin k) _ ↦ (⟨m, j⟩ : (_ : Fin k) × Fin (s + 1)))
          (fun _ _ ↦ by simp [gSig]) (fun _ _ _ _ h ↦ (Sigma.mk.inj_iff.mp h).1)
          (fun p hp ↦ ⟨p.1, Finset.mem_univ _, by
            rcases p with ⟨m, j'⟩; have hj' : j' = j := (Finset.mem_filter.mp hp).2
            subst hj'; rfl⟩)
      · simp
    have hfin_law : P₁.map (fun ω (m : Fin k) ↦ ω m) =
        Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin (s + 1) ↦ gammaMeasure 1 1 := by
      have hind := (TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℕ ↦ Measure.pi fun _ : Fin (s + 1) ↦ gammaMeasure 1 1)).precomp
        (Fin.val_injective (n := k))
      exact (hind.hasLaw_pi fun m : Fin k ↦
        ⟨(measurable_pi_apply (m : ℕ)).aemeasurable,
          (measurePreserving_eval_infinitePi _ (m : ℕ)).map_eq⟩).map_eq
    have hcurry := (TauCeti.measurePreserving_piCurry
      (X := fun (_ : Fin k) (_ : Fin (s + 1)) ↦ ℝ)
      (fun _ _ ↦ gammaMeasure 1 1)).symm.map_eq
    have hfib := TauCeti.Probability.map_funOnFinite_map_pi_gammaMeasure hg_surj
      (a := fun _ : (_ : Fin k) × Fin (s + 1) ↦ (1 : ℝ)) (r := 1) (fun _ ↦ zero_lt_one) zero_lt_one
    have hparam (j : Fin (s + 1)) : (∑ p with gSig p = j, (1 : ℝ)) = (k : ℝ) := by simp [hg_card j]
    simp_rw [hparam] at hfib
    have hcomp_sum : (fun ω : ℕ → Fin (s + 1) → ℝ ↦ ∑ m ∈ Finset.range k, ω m) =
        (FunOnFinite.map (M := ℝ) gSig ∘
          (MeasurableEquiv.piCurry fun (_ : Fin k) (_ : Fin (s + 1)) ↦ ℝ).symm) ∘
          (fun ω (m : Fin k) ↦ ω m) := by
      ext ω j
      simp only [Finset.sum_apply, Function.comp_apply, FunOnFinite.map_apply_apply]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_bij (fun (m : Fin k) _ ↦ (⟨m, j⟩ : (_ : Fin k) × Fin (s + 1)))
        (fun _ _ ↦ by simp [gSig]) (fun _ _ _ _ h ↦ (Sigma.mk.inj_iff.mp h).1)
        (fun p hp ↦ ⟨p.1, Finset.mem_univ _, by
          rcases p with ⟨m, j'⟩; have hj' : j' = j := (Finset.mem_filter.mp hp).2
          subst hj'; rfl⟩)
        (fun _ _ ↦ by dsimp [MeasurableEquiv.piCurry]; rfl)
    have hm1 : Measurable (FunOnFinite.map (M := ℝ) gSig) :=
      (FunOnFinite.continuous_map ℝ gSig).measurable
    have hm2 : Measurable (MeasurableEquiv.piCurry fun (_ : Fin k) (_ : Fin (s + 1)) ↦ ℝ).symm :=
      (MeasurableEquiv.piCurry _).symm.measurable
    have hm3 : Measurable (fun (ω : ℕ → Fin (s + 1) → ℝ) (m : Fin k) ↦ ω m) :=
      measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (m : ℕ)
    rw [hcomp_sum, ← Measure.map_map (hm1.comp hm2) hm3, hfin_law,
      ← Measure.map_map hm1 hm2, hcurry, hfib]
  rw [hstep1, hstep2, ← hsum_law, Measure.map_map hqPair_meas hpairProj_meas,
    Measure.map_map (hqPair_meas.comp hpairProj_meas)
      TauCeti.Probability.measurable_dirichletNormalize,
    Measure.map_map
      ((hqPair_meas.comp hpairProj_meas).comp TauCeti.Probability.measurable_dirichletNormalize)
      (Finset.measurable_fun_sum _ fun m _ ↦ measurable_pi_apply m)]
  refine Measure.map_congr (ae_of_all _ fun ω ↦ ?_)
  have hk_inv_ne : ((k : ℝ)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hnorm_scale : TauCeti.Probability.dirichletNormalize (∑ m ∈ Finset.range k, ω m) =
      TauCeti.Probability.dirichletNormalize
        (fun j ↦ (k : ℝ)⁻¹ * (∑ m ∈ Finset.range k, ω m) j) :=
    (TauCeti.Probability.dirichletNormalize_const_mul hk_inv_ne _).symm
  simp only [Function.comp_apply, hnorm_scale, pairProj, qPair, gammaBlockMap,
    TauCeti.Probability.dirichletNormalize_apply, ← Finset.sum_div]
  have hvec : ∀ j : Fin (s + 1),
      ((k : ℝ)⁻¹ • ∑ m ∈ Finset.range k, WithLp.toLp 2 (ω m)) j =
        (k : ℝ)⁻¹ * (∑ m ∈ Finset.range k, ω m) j := fun j ↦ by simp [PiLp.smul_apply, smul_eq_mul]
  simp_rw [hvec]; rfl

/-- Joint bivariate asymptotic normality of the central empirical quantiles
$\sqrt{(s + 1) k - 1}\,(F_n^\leftarrow(1 / (s + 1)) - F^\leftarrow(1 / (s + 1)),\,
F_n^\leftarrow(s / (s + 1)) - F^\leftarrow(s / (s + 1)))$ (`n = (s + 1) * k - 1`, `1 ≤ s`) with
asymptotic covariance matrix `centralOrderStatCovMatrix s c d`. -/
theorem tendstoInDistribution_centralOrderStatistics {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin 2)} {s : ℕ} {c d : ℝ}
    (hs : 1 ≤ s) (hc_pos : 0 < c) (hd_pos : 0 < d)
    (hc : HasDerivAt (cdf μ) c (μ.quantile (1 / ((s : ℝ) + 1))))
    (hd : HasDerivAt (cdf μ) d (μ.quantile ((s : ℝ) / ((s : ℝ) + 1))))
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P)
    (hZ : HasLaw Z (multivariateGaussian 0 (centralOrderStatCovMatrix s c d)) P') :
    TendstoInDistribution
      (fun (k : ℕ) ω ↦ √(((s + 1) * k - 1 : ℕ) : ℝ) •
        (WithLp.toLp 2
          ![empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)),
            empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) ((s : ℝ) / ((s : ℝ) + 1))] -
          WithLp.toLp 2
            ![μ.quantile (1 / ((s : ℝ) + 1)), μ.quantile ((s : ℝ) / ((s : ℝ) + 1))]))
      atTop Z (fun _ ↦ P) P' := by
  have _ : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  let ν : Measure (Fin (s + 1) → ℝ) := Measure.pi fun _ : Fin (s + 1) ↦ gammaMeasure 1 1
  let P₁ := Measure.infinitePi fun _ : ℕ ↦ ν
  let W : ℕ → (ℕ → Fin (s + 1) → ℝ) → EuclideanSpace ℝ (Fin (s + 1)) :=
    fun m ω ↦ WithLp.toLp 2 (ω m)
  let θ₁ : EuclideanSpace ℝ (Fin (s + 1)) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hE_meas : Measurable (EuclideanSpace.equiv (Fin (s + 1)) ℝ).symm :=
    (EuclideanSpace.equiv (Fin (s + 1)) ℝ).symm.continuous.measurable
  have hW_meas (m : ℕ) : Measurable (W m) := hE_meas.comp (measurable_pi_apply m)
  have hW_indep : iIndepFun W P₁ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).comp
      (fun _ x ↦ WithLp.toLp 2 x) (fun _ ↦ hE_meas)
  have hW_ident (m : ℕ) : IdentDistrib (W m) (W 0) P₁ P₁ :=
    (Measure.identDistrib_eval_infinitePi ν m 0).comp hE_meas
  have hcoord_law (j : Fin (s + 1)) : HasLaw (fun ω : ℕ → Fin (s + 1) → ℝ ↦ ω 0 j)
      (gammaMeasure 1 1) P₁ := by
    refine ⟨((measurable_pi_apply j).comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change (P₁.map ((fun x : Fin (s + 1) → ℝ ↦ x j) ∘ fun ω ↦ ω 0)) = _
    rw [← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply 0),
      (measurePreserving_eval_infinitePi _ 0).map_eq, (measurePreserving_eval _ j).map_eq]
  have hcoord_Lp (j : Fin (s + 1)) : MemLp (fun ω : ℕ → Fin (s + 1) → ℝ ↦ ω 0 j) 2 P₁ := by
    have hm := TauCeti.Probability.memLp_id_gammaMeasure zero_lt_one zero_lt_one
    rw [← (hcoord_law j).map_eq] at hm
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hcoord_law j).aemeasurable).mp hm
  have hW_Lp : MemLp (W 0) 2 P₁ := by
    have hdecomp : W 0 = ∑ j : Fin (s + 1),
        fun ω ↦ (ω 0 j) • EuclideanSpace.single j (1 : ℝ) := by
      ext ω i; simp [W, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    rw [hdecomp]
    exact Finset.induction_on Finset.univ (by simp) fun j t hjt ih ↦ by
      rw [Finset.sum_insert hjt]
      exact (((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single j (1 : ℝ))).comp_memLp' (hcoord_Lp j)).add ih
  have hW_mean : ∫ ω, W 0 ω ∂P₁ = θ₁ := by
    ext j
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hW_Lp.integrable one_le_two)
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ ω, W 0 ω ∂P₁) = 1
    rw [← hproj]
    calc ∫ ω, W 0 ω j ∂P₁ = ∫ x, x ∂(P₁.map fun ω ↦ ω 0 j) :=
          (integral_map (hcoord_law j).aemeasurable aestronglyMeasurable_id).symm
      _ = 1 := by
          rw [(hcoord_law j).map_eq,
            TauCeti.Probability.integral_id_gammaMeasure zero_lt_one zero_lt_one, div_one]
  have hW_cov : TauCeti.covMatrix (P₁.map (W 0)) = 1 := by
    ext a b
    rw [covMatrix_map_apply hW_Lp a b]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq, covariance_self (hcoord_law a).aemeasurable,
        ← variance_id_map (hcoord_law a).aemeasurable, (hcoord_law a).map_eq,
        TauCeti.Probability.variance_id_gammaMeasure zero_lt_one zero_lt_one]
      norm_num
    · rw [Matrix.one_apply_ne hab]
      have hind_pi := iIndepFun_pi (μ := fun _ : Fin (s + 1) ↦ gammaMeasure 1 1)
        (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
      have hind_ν : IndepFun (fun x : Fin (s + 1) → ℝ ↦ x a) (fun x ↦ x b) ν :=
        hind_pi.indepFun hab
      have hind_P₁ : IndepFun (fun ω : ℕ → Fin (s + 1) → ℝ ↦ ω 0 a) (fun ω ↦ ω 0 b) P₁ := by
        rw [indepFun_iff_map_prod_eq_prod_map_map (hcoord_law a).aemeasurable
          (hcoord_law b).aemeasurable]
        have hpair : (fun ω : ℕ → Fin (s + 1) → ℝ ↦ (ω 0 a, ω 0 b)) =
            (fun x : Fin (s + 1) → ℝ ↦ (x a, x b)) ∘ fun ω ↦ ω 0 := rfl
        rw [hpair, ← Measure.map_map ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
            (measurable_pi_apply 0),
          (measurePreserving_eval_infinitePi _ 0).map_eq,
          (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
            (measurable_pi_apply b).aemeasurable).mp hind_ν,
          (hcoord_law a).map_eq, (hcoord_law b).map_eq,
          (measurePreserving_eval _ a).map_eq, (measurePreserving_eval _ b).map_eq]
      exact hind_P₁.covariance_eq_zero (hcoord_Lp a) (hcoord_Lp b)
  let G1 := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s + 1))) 1
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (P' := G1) (Z := id) hW_indep hW_ident hW_Lp (hW_cov.symm ▸ HasLaw.id)
  rw [hW_mean] at hclt
  let Ybar : ℕ → (ℕ → Fin (s + 1) → ℝ) → EuclideanSpace ℝ (Fin (s + 1)) :=
    fun k ω ↦ if k = 0 then θ₁ else (k : ℝ)⁻¹ • ∑ m ∈ Finset.range k, W m ω
  have hYbar_meas (k : ℕ) : Measurable (Ybar k) := by
    dsimp [Ybar]; split_ifs
    · exact measurable_const
    · exact (Finset.measurable_fun_sum _ fun m _ ↦ hW_meas m).const_smul (k : ℝ)⁻¹
  have hclt_Y : TendstoInDistribution (fun (k : ℕ) ω ↦ √(k : ℝ) • (Ybar k ω - θ₁))
      atTop (id : EuclideanSpace ℝ (Fin (s + 1)) → EuclideanSpace ℝ (Fin (s + 1)))
      (fun _ ↦ P₁) G1 := by
    have hseq_meas (k : ℕ) : AEMeasurable (fun ω ↦ √(k : ℝ) • (Ybar k ω - θ₁)) P₁ :=
      (((hYbar_meas k).sub measurable_const).const_smul (√(k : ℝ))).aemeasurable
    refine ⟨hseq_meas, aemeasurable_id, hclt.tendsto.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    apply ProbabilityMeasure.toMeasure_injective
    refine Measure.map_congr (ae_of_all _ fun ω ↦ ?_)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsqrt_ne : √(k : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega))
    have h2 : (√(k : ℝ))⁻¹ * (k : ℝ) = √(k : ℝ) :=
      (inv_mul_eq_iff_eq_mul₀ hsqrt_ne).mpr (Real.mul_self_sqrt (Nat.cast_nonneg k)).symm
    have h1 : √(k : ℝ) * (k : ℝ)⁻¹ = (√(k : ℝ))⁻¹ := (mul_inv_eq_iff_eq_mul₀ hk_ne).mpr h2.symm
    dsimp only
    simp only [Ybar, show k ≠ 0 by omega, ↓reduceIte, smul_sub, smul_smul, h1, h2]
  have hΨ_meas : Measurable (gammaBlockMap μ s) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact μ.measurable_quantile.comp <| (measurable_euclideanCoord 0).div
        (Finset.measurable_fun_sum _ fun j _ ↦ measurable_euclideanCoord j)
    · exact μ.measurable_quantile.comp <|
        (Finset.measurable_fun_sum _ fun j _ ↦ measurable_euclideanCoord j).div
          (Finset.measurable_fun_sum _ fun j _ ↦ measurable_euclideanCoord j)
  let J := gammaBlockJacobian s c d
  let S₀ := J * (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) * J.transpose
  have hS₀ : S₀.PosSemidef := posSemidef_mul_mul_transpose Matrix.PosSemidef.one J
  have hr_sqrt : Tendsto (fun k : ℕ ↦ √(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdelta := tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    (P := fun _ ↦ P₁) (P' := G1) (P'' := multivariateGaussian 0 S₀) (W := id)
    Matrix.PosSemidef.one hr_sqrt hclt_Y HasLaw.id
    (fun k ↦ (hΨ_meas.comp (hYbar_meas k)).aemeasurable)
    (hasFDerivAt_gammaBlockMap μ hs hc_pos hd_pos hc hd) HasLaw.id
  let sc : ℕ → ℝ := fun k ↦ if k = 0 then 1 else √(k : ℝ) / √(((s + 1) * k - 1 : ℕ) : ℝ)
  let c₀ : ℝ := (√((s : ℝ) + 1))⁻¹
  have hc₀_ne : c₀ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  have hsc_lim : Tendsto sc atTop (𝓝 c₀) := by
    have hcongr : sc =ᶠ[atTop] fun k : ℕ ↦ (√((s : ℝ) + 1 - (k : ℝ)⁻¹))⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hsk : 1 ≤ (s + 1) * k := le_trans hk (Nat.le_mul_of_pos_left k (by omega))
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [sc]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ← Real.sqrt_div (Nat.cast_nonneg k), Nat.cast_sub hsk]
      push_cast
      have hdiv :
          (k : ℝ) / (((s : ℝ) + 1) * (k : ℝ) - 1) = (((s : ℝ) + 1) - (k : ℝ)⁻¹)⁻¹ := by
        field_simp [hk0, show ((s : ℝ) + 1) * (k : ℝ) - 1 ≠ 0 by
          have : (2 : ℝ) ≤ ((s : ℝ) + 1) * (k : ℝ) := by
            nlinarith [Nat.one_le_cast (α := ℝ).mpr hs, Nat.one_le_cast (α := ℝ).mpr hk]
          linarith]
      rw [hdiv, Real.sqrt_inv]
    refine Tendsto.congr' hcongr.symm ?_
    have h1 : Tendsto (fun k : ℕ ↦ (s : ℝ) + 1 - (k : ℝ)⁻¹) atTop (𝓝 ((s : ℝ) + 1)) := by
      simpa only [sub_zero, Function.comp_def] using (tendsto_const_nhds (x := (s : ℝ) + 1)).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp h1).inv₀
      (Real.sqrt_ne_zero'.mpr (by positivity))
  have hslutsky := hdelta.inv_smul_of_tendsto_measure_abs_sub_ge
    (s := fun k _ ↦ sc k) hc₀_ne (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Metric.tendsto_nhds.mp hsc_lim ε hε] with k hk
      rw [Real.dist_eq] at hk; simp [not_le.mpr hk]
  let qVec : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![μ.quantile (1 / ((s : ℝ) + 1)), μ.quantile ((s : ℝ) / ((s : ℝ) + 1))]
  have hΨ_θ₁ : gammaBlockMap μ s θ₁ = qVec := by
    ext i; fin_cases i <;> simp [gammaBlockMap, θ₁, qVec, card_filter_val_lt]
  let Z_lim : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ c₀⁻¹ • z
  have hZ_lim_map : (multivariateGaussian 0 S₀).map Z_lim =
      multivariateGaussian 0 (centralOrderStatCovMatrix s c d) := by
    have hfun : Z_lim = fun z ↦ (0 : EuclideanSpace ℝ (Fin 2)) + √((s : ℝ) + 1) • z := by
      ext z i; simp [Z_lim, c₀]
    rw [hfun, TauCeti.Probability.map_add_smul_multivariateGaussian 0 hS₀ 0 (√((s : ℝ) + 1)),
      smul_zero, add_zero, Real.sq_sqrt (by positivity),
      gammaBlockJacobian_cov s hs hc_pos.ne' hd_pos.ne']
  have hpair_meas (k : ℕ) : AEMeasurable (fun ω ↦ WithLp.toLp 2
      ![empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)),
        empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) ((s : ℝ) / ((s : ℝ) + 1))]) P := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i <;> exact (measurable_empiricalQuantile _ _).comp_aemeasurable
      (aemeasurable_sampleSeq hlaw)
  let seqP (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
    √(((s + 1) * k - 1 : ℕ) : ℝ) •
      (WithLp.toLp 2
        ![empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)),
          empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) ((s : ℝ) / ((s : ℝ) + 1))] - qVec)
  have hseqP_meas (k : ℕ) : AEMeasurable (seqP k) P :=
    (measurable_const_smul _).comp_aemeasurable ((hpair_meas k).sub_const qVec)
  refine ⟨hseqP_meas, hZ.aemeasurable, ?_⟩
  have hpm_lim : (⟨(multivariateGaussian 0 S₀).map Z_lim, inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) = ⟨P'.map Z, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hZ_lim_map.trans hZ.map_eq.symm)
  rw [← hpm_lim]
  refine hslutsky.tendsto.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  apply ProbabilityMeasure.toMeasure_injective
  change (P₁.map fun ω ↦ (sc k)⁻¹ • (√(k : ℝ) • (gammaBlockMap μ s (Ybar k ω) -
      gammaBlockMap μ s θ₁))) = P.map (seqP k)
  have hsc_inv : (sc k)⁻¹ * √(k : ℝ) = √(((s + 1) * k - 1 : ℕ) : ℝ) := by
    have hk_sqrt : √(k : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega))
    dsimp [sc]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), inv_div, div_mul_cancel₀ _ hk_sqrt]
  let aff : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ √(((s + 1) * k - 1 : ℕ) : ℝ) • (v - qVec)
  have haff_meas : Measurable aff :=
    (measurable_id.sub measurable_const).const_smul (√(((s + 1) * k - 1 : ℕ) : ℝ))
  have hlhs : (fun ω ↦ (sc k)⁻¹ • (√(k : ℝ) • (gammaBlockMap μ s (Ybar k ω) -
      gammaBlockMap μ s θ₁))) =
      aff ∘ fun ω ↦ gammaBlockMap μ s ((k : ℝ)⁻¹ • ∑ m ∈ Finset.range k, W m ω) := by
    ext ω i; simp [aff, Ybar, show k ≠ 0 by omega, smul_smul, hsc_inv, hΨ_θ₁]
  have hrhs : seqP k = aff ∘ fun ω ↦ WithLp.toLp 2
      ![empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)),
        empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) ((s : ℝ) / ((s : ℝ) + 1))] := rfl
  rw [hlhs, hrhs,
    ← Measure.map_map (g := aff)
      (f := fun ω ↦ gammaBlockMap μ s ((k : ℝ)⁻¹ • ∑ m ∈ Finset.range k, W m ω)) haff_meas
      (hΨ_meas.comp ((measurable_const_smul (k : ℝ)⁻¹).comp
        (Finset.measurable_fun_sum _ fun m _ ↦ hW_meas m))),
    ← AEMeasurable.map_map_of_aemeasurable haff_meas.aemeasurable (hpair_meas k),
    map_centralPair_eq_gammaModel hs hk hindep hlaw]

/-- Asymptotic normality of the signed normalized empirical left fence
$\sqrt{(s + 1) k - 1}\,(L_n - L)$ (`n = (s + 1) * k - 1`, `1 ≤ s`) with variance
`leftFenceAsympVar s c d`. -/
theorem tendstoInDistribution_empiricalLeftFence {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {s : ℕ} {c d : ℝ}
    (hs : 1 ≤ s) (hc_pos : 0 < c) (hd_pos : 0 < d)
    (hc : HasDerivAt (cdf μ) c (μ.quantile (1 / ((s : ℝ) + 1))))
    (hd : HasDerivAt (cdf μ) d (μ.quantile ((s : ℝ) / ((s : ℝ) + 1))))
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P)
    (hZ : HasLaw Z
      (gaussianReal 0 (NNReal.mk (leftFenceAsympVar s c d) (leftFenceAsympVar_nonneg s c d)))
      P') :
    TendstoInDistribution
      (fun (k : ℕ) ω ↦ √(((s + 1) * k - 1 : ℕ) : ℝ) *
        (empiricalLeftFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)) -
          leftFence μ (1 / ((s : ℝ) + 1))))
      atTop Z (fun _ ↦ P) P' := by
  let D := centralOrderStatCovMatrix s c d
  have hD : D.PosSemidef := posSemidef_centralOrderStatCovMatrix hs c d
  have hbiv := tendstoInDistribution_centralOrderStatistics
    (P' := multivariateGaussian 0 D) (Z := id) hs hc_pos hd_pos hc hd hindep hlaw HasLaw.id
  let uL : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(s : ℝ) + 1, -(s : ℝ)]
  have hproj := hbiv.continuous_comp (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, uL⟫)
    (continuous_id.inner continuous_const)
  have hlaw_proj := map_inner_right_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) uL hD
  have hquad : uL.ofLp ⬝ᵥ D.mulVec uL.ofLp = leftFenceAsympVar s c d := by
    simp only [uL, D, centralOrderStatCovMatrix_def, leftFenceAsympVar_def, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hpm : (⟨(multivariateGaussian 0 D).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, uL⟫),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Z, inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    change (multivariateGaussian 0 D).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, uL⟫) = P'.map Z
    rw [hlaw_proj, hZ.map_eq, inner_zero_left]
    congr 1; exact NNReal.coe_injective hquad
  have hseq_eq (k : ℕ) (ω : Ω) :
      √(((s + 1) * k - 1 : ℕ) : ℝ) *
          (empiricalLeftFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)) -
            leftFence μ (1 / ((s : ℝ) + 1))) =
        ⟪√(((s + 1) * k - 1 : ℕ) : ℝ) •
          (WithLp.toLp 2
            ![empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)),
              empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) ((s : ℝ) / ((s : ℝ) + 1))] -
            WithLp.toLp 2
              ![μ.quantile (1 / ((s : ℝ) + 1)), μ.quantile ((s : ℝ) / ((s : ℝ) + 1))]), uL⟫ := by
    rw [empiricalLeftFence_inv_succ, leftFence_inv_succ]
    simp only [uL, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp_rw [hseq_eq]
  exact ⟨hproj.forall_aemeasurable, hZ.aemeasurable, hpm ▸ hproj.tendsto⟩

/-- Asymptotic normality of the signed normalized empirical right fence
$\sqrt{(s + 1) k - 1}\,(R_n - R)$ (`n = (s + 1) * k - 1`, `1 ≤ s`) with variance
`rightFenceAsympVar s c d`. -/
theorem tendstoInDistribution_empiricalRightFence {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {s : ℕ} {c d : ℝ}
    (hs : 1 ≤ s) (hc_pos : 0 < c) (hd_pos : 0 < d)
    (hc : HasDerivAt (cdf μ) c (μ.quantile (1 / ((s : ℝ) + 1))))
    (hd : HasDerivAt (cdf μ) d (μ.quantile ((s : ℝ) / ((s : ℝ) + 1))))
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P)
    (hZ : HasLaw Z
      (gaussianReal 0 (NNReal.mk (rightFenceAsympVar s c d) (rightFenceAsympVar_nonneg s c d)))
      P') :
    TendstoInDistribution
      (fun (k : ℕ) ω ↦ √(((s + 1) * k - 1 : ℕ) : ℝ) *
        (empiricalRightFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)) -
          rightFence μ (1 / ((s : ℝ) + 1))))
      atTop Z (fun _ ↦ P) P' := by
  let D := centralOrderStatCovMatrix s c d
  have hD : D.PosSemidef := posSemidef_centralOrderStatCovMatrix hs c d
  have hbiv := tendstoInDistribution_centralOrderStatistics
    (P' := multivariateGaussian 0 D) (Z := id) hs hc_pos hd_pos hc hd hindep hlaw HasLaw.id
  let uR : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(s : ℝ), (s : ℝ) + 1]
  have hproj := hbiv.continuous_comp (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, uR⟫)
    (continuous_id.inner continuous_const)
  have hlaw_proj := map_inner_right_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) uR hD
  have hquad : uR.ofLp ⬝ᵥ D.mulVec uR.ofLp = rightFenceAsympVar s c d := by
    simp only [uR, D, centralOrderStatCovMatrix_def, rightFenceAsympVar_def, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hpm : (⟨(multivariateGaussian 0 D).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, uR⟫),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Z, inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    change (multivariateGaussian 0 D).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, uR⟫) = P'.map Z
    rw [hlaw_proj, hZ.map_eq, inner_zero_left]
    congr 1; exact NNReal.coe_injective hquad
  have hseq_eq (k : ℕ) (ω : Ω) :
      √(((s + 1) * k - 1 : ℕ) : ℝ) *
          (empiricalRightFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)) -
            rightFence μ (1 / ((s : ℝ) + 1))) =
        ⟪√(((s + 1) * k - 1 : ℕ) : ℝ) •
          (WithLp.toLp 2
            ![empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)),
              empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) ((s : ℝ) / ((s : ℝ) + 1))] -
            WithLp.toLp 2
              ![μ.quantile (1 / ((s : ℝ) + 1)), μ.quantile ((s : ℝ) / ((s : ℝ) + 1))]), uR⟫ := by
    rw [empiricalRightFence_inv_succ, rightFence_inv_succ]
    simp only [uR, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp_rw [hseq_eq]
  exact ⟨hproj.forall_aemeasurable, hZ.aemeasurable, hpm ▸ hproj.tendsto⟩

end AsymptoticNormality

/-! ### Asymptotic Confidence Intervals for Central $p$-Fences -/

section ConfidenceIntervals

private lemma tendsto_confidenceInterval_prob_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {θ V α : ℝ} {s : ℕ}
    (hs : 1 ≤ s) (hV : 0 < V) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hT_meas : ∀ k, Measurable (T k))
    (hclt : TendstoInDistribution
      (fun (k : ℕ) ω ↦ √(((s + 1) * k - 1 : ℕ) : ℝ) * (T k ω - θ))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (NNReal.mk V hV.le))) :
    Tendsto
      (fun k : ℕ ↦ P.real {ω | θ ∈
        Icc (T k ω - stdNormalQuantile (1 - α / 2) * √(V / (((s + 1) * k - 1 : ℕ) : ℝ)))
          (T k ω + stdNormalQuantile (1 - α / 2) * √(V / (((s + 1) * k - 1 : ℕ) : ℝ)))})
      atTop (𝓝 (1 - α)) := by
  let v : ℝ≥0 := NNReal.mk V hV.le
  have hv_ne : v ≠ 0 := fun h ↦ hV.ne' (congrArg NNReal.toReal h)
  let z := stdNormalQuantile (1 - α / 2)
  have hz_pos : 0 < z := by
    rw [← stdNormalQuantile_one_half]
    exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hα.2], by linarith [hα.1]⟩ (by linarith [hα.2])
  let b := z * √V
  have hb_pos : 0 < b := mul_pos hz_pos (Real.sqrt_pos.mpr hV)
  let Zseq (k : ℕ) (ω : Ω) : ℝ := √(((s + 1) * k - 1 : ℕ) : ℝ) * (T k ω - θ)
  have hZ_meas (k : ℕ) : Measurable (Zseq k) :=
    measurable_const.mul ((hT_meas k).sub measurable_const)
  have hpolya := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    hv_ne (fun k ↦ (hZ_meas k).aemeasurable) HasLaw.id).mp hclt
  have hbdd (k : ℕ) : BddAbove (Set.range fun x : ℝ ↦
      |P.real {ω | Zseq k ω ≤ x} - cdf (gaussianReal 0 v) x|) := by
    refine ⟨2, ?_⟩; rintro _ ⟨x, rfl⟩
    have h1 : P.real {ω | Zseq k ω ≤ x} ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have h2 : cdf (gaussianReal 0 v) x ∈ Icc (0 : ℝ) 1 := (isCdf_cdf _).mem_Icc x
    rw [abs_le]; exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hcdf_diff : cdf (gaussianReal 0 v) b - cdf (gaussianReal 0 v) (-b) = 1 - α := by
    have hv_sqrt : √(v : ℝ) = √V := rfl
    have hV_sqrt_ne : √V ≠ 0 := Real.sqrt_ne_zero'.mpr hV
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne b,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne (-b), hv_sqrt,
      sub_zero, sub_zero, show b / √V = z by dsimp [b]; field_simp [hV_sqrt_ne],
      show (-b) / √V = -z by dsimp [b]; field_simp [hV_sqrt_ne],
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      cdf_gaussianReal_stdNormalQuantile (by linarith [hα.2]) (by linarith [hα.1])]
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont_negb := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 hv_ne (-b)).continuousAt
  obtain ⟨δ₀, hδ₀, hδ_cdf⟩ := Metric.continuousAt_iff.mp hcont_negb (ε / 3) (by positivity)
  let δ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpolya (ε / 3) (by positivity)
  refine ⟨max 1 K, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hnk_pos : 0 < (((s + 1) * k - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by have := Nat.mul_le_mul (by omega : 2 ≤ s + 1) hk1; omega)
  have hks_lt : sSup (Set.range fun x : ℝ ↦
      |P.real {ω | Zseq k ω ≤ x} - cdf (gaussianReal 0 v) x|) < ε / 3 := by
    have h := hK k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, sub_zero] at h; exact (le_abs_self _).trans_lt h
  have hpt (x : ℝ) : |P.real {ω | Zseq k ω ≤ x} - cdf (gaussianReal 0 v) x| < ε / 3 :=
    (le_ciSup (hbdd k) x).trans_lt hks_lt
  have hevent : {ω | θ ∈
      Icc (T k ω - z * √(V / (((s + 1) * k - 1 : ℕ) : ℝ)))
        (T k ω + z * √(V / (((s + 1) * k - 1 : ℕ) : ℝ)))} =
      {ω | -b ≤ Zseq k ω ∧ Zseq k ω ≤ b} := by
    ext ω; change θ ∈ Icc _ _ ↔ -b ≤ Zseq k ω ∧ Zseq k ω ≤ b
    have hsqrt_div : z * √(V / (((s + 1) * k - 1 : ℕ) : ℝ)) =
        b / √(((s + 1) * k - 1 : ℕ) : ℝ) := by rw [Real.sqrt_div hV.le, mul_div_assoc]
    simp only [Set.mem_Icc, hsqrt_div]
    have hsq_pos : 0 < √(((s + 1) * k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnk_pos
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
    · have : -b ≤ (T k ω - θ) * √(((s + 1) * k - 1 : ℕ) : ℝ) :=
        (div_le_iff₀ hsq_pos).mp (by rw [neg_div]; linarith)
      dsimp [Zseq]; linarith
    · exact (le_div_iff₀' hsq_pos).mp (by linarith)
    · have : T k ω - θ ≤ b / √(((s + 1) * k - 1 : ℕ) : ℝ) := (le_div_iff₀' hsq_pos).mpr h2
      linarith
    · have : -b / √(((s + 1) * k - 1 : ℕ) : ℝ) ≤ T k ω - θ :=
        (div_le_iff₀ hsq_pos).mpr (by dsimp [Zseq] at h1; linarith)
      rw [neg_div] at this; linarith
  rw [hevent]
  have hdiff_sub (a : ℝ) (hab : a ≤ b) :
      P.real ({ω | Zseq k ω ≤ b} \ {ω | Zseq k ω ≤ a}) =
        P.real {ω | Zseq k ω ≤ b} - P.real {ω | Zseq k ω ≤ a} :=
    measureReal_sdiff (fun ω (hω : Zseq k ω ≤ a) ↦ hω.trans hab) ((hZ_meas k) measurableSet_Iic)
  have hlow_sub : {ω | Zseq k ω ≤ b} \ {ω | Zseq k ω ≤ -b} ⊆
      {ω | -b ≤ Zseq k ω ∧ Zseq k ω ≤ b} := fun ω ⟨h1, h2⟩ ↦ ⟨le_of_not_ge h2, h1⟩
  have hup_sub : {ω | -b ≤ Zseq k ω ∧ Zseq k ω ≤ b} ⊆
      {ω | Zseq k ω ≤ b} \ {ω | Zseq k ω ≤ -b - δ} :=
    fun ω ⟨h1, h2⟩ ↦ ⟨h2, fun hle : Zseq k ω ≤ -b - δ ↦ by linarith⟩
  have hlow_le := (hdiff_sub (-b) (by linarith)).symm.trans_le (measureReal_mono hlow_sub)
  have hup_le := (measureReal_mono hup_sub).trans_eq (hdiff_sub (-b - δ) (by linarith))
  have hcdf_δ : |cdf (gaussianReal 0 v) (-b - δ) - cdf (gaussianReal 0 v) (-b)| < ε / 3 := by
    simpa [Real.dist_eq] using hδ_cdf (by
      rw [Real.dist_eq, show -b - δ - -b = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      dsimp [δ]; linarith)
  rw [Real.dist_eq, ← hcdf_diff, abs_lt]
  exact ⟨by linarith [(abs_lt.mp (hpt b)).1, (abs_lt.mp (hpt (-b))).2],
    by linarith [(abs_lt.mp (hpt b)).2, (abs_lt.mp (hpt (-b - δ))).1, (abs_lt.mp hcdf_δ).1]⟩

/-- Asymptotic $(1 - \alpha)$ coverage of the two-sided normal confidence interval for
`leftFence μ (1 / (s + 1))` along `n = (s + 1) * k - 1` (`1 ≤ s`). -/
theorem tendsto_leftFence_confidenceInterval_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ} {c d α : ℝ}
    (hs : 1 ≤ s) (hc_pos : 0 < c) (hd_pos : 0 < d)
    (hc : HasDerivAt (cdf μ) c (μ.quantile (1 / ((s : ℝ) + 1))))
    (hd : HasDerivAt (cdf μ) d (μ.quantile ((s : ℝ) / ((s : ℝ) + 1))))
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto
      (fun k : ℕ ↦ P.real {ω |
        leftFence μ (1 / ((s : ℝ) + 1)) ∈
          Icc (empiricalLeftFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)) -
              stdNormalQuantile (1 - α / 2) *
                √(leftFenceAsympVar s c d / (((s + 1) * k - 1 : ℕ) : ℝ)))
            (empiricalLeftFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)) +
              stdNormalQuantile (1 - α / 2) *
                √(leftFenceAsympVar s c d / (((s + 1) * k - 1 : ℕ) : ℝ)))})
      atTop (𝓝 (1 - α)) := by
  let Y : ℕ → Ω → ℝ := fun m ↦ (hlaw m).aemeasurable.mk (X m)
  have hY_meas (m : ℕ) : Measurable (Y m) := (hlaw m).aemeasurable.measurable_mk
  have hY_eq (m : ℕ) : Y m =ᵐ[P] X m := (hlaw m).aemeasurable.ae_eq_mk.symm
  have hY_indep : iIndepFun Y P := hindep.congr fun m ↦ (hY_eq m).symm
  have hY_law (m : ℕ) : HasLaw (Y m) μ P :=
    ⟨(hY_meas m).aemeasurable, (Measure.map_congr (hY_eq m)).trans (hlaw m).map_eq⟩
  have hV := leftFenceAsympVar_pos_of_hasDerivAt hs hc_pos hd_pos hc hd
  have hclt := tendstoInDistribution_empiricalLeftFence
    (P' := gaussianReal 0 (NNReal.mk (leftFenceAsympVar s c d) hV.le)) (Z := id)
    hs hc_pos hd_pos hc hd hY_indep hY_law HasLaw.id
  have hT_meas (k : ℕ) : Measurable
      (fun ω ↦ empiricalLeftFence (fun m ↦ Y m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1))) :=
    (measurable_empiricalLeftFence _ _).comp (measurable_pi_iff.mpr hY_meas)
  refine (tendsto_confidenceInterval_prob_of_gaussian hs hV hα hT_meas hclt).congr fun k ↦
    measureReal_congr ?_
  filter_upwards [ae_all_iff.mpr hY_eq] with ω hω
  simp [funext hω]

/-- Asymptotic $(1 - \alpha)$ coverage of the two-sided normal confidence interval for
`rightFence μ (1 / (s + 1))` along `n = (s + 1) * k - 1` (`1 ≤ s`). -/
theorem tendsto_rightFence_confidenceInterval_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ} {c d α : ℝ}
    (hs : 1 ≤ s) (hc_pos : 0 < c) (hd_pos : 0 < d)
    (hc : HasDerivAt (cdf μ) c (μ.quantile (1 / ((s : ℝ) + 1))))
    (hd : HasDerivAt (cdf μ) d (μ.quantile ((s : ℝ) / ((s : ℝ) + 1))))
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto
      (fun k : ℕ ↦ P.real {ω |
        rightFence μ (1 / ((s : ℝ) + 1)) ∈
          Icc (empiricalRightFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)) -
              stdNormalQuantile (1 - α / 2) *
                √(rightFenceAsympVar s c d / (((s + 1) * k - 1 : ℕ) : ℝ)))
            (empiricalRightFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)) +
              stdNormalQuantile (1 - α / 2) *
                √(rightFenceAsympVar s c d / (((s + 1) * k - 1 : ℕ) : ℝ)))})
      atTop (𝓝 (1 - α)) := by
  let Y : ℕ → Ω → ℝ := fun m ↦ (hlaw m).aemeasurable.mk (X m)
  have hY_meas (m : ℕ) : Measurable (Y m) := (hlaw m).aemeasurable.measurable_mk
  have hY_eq (m : ℕ) : Y m =ᵐ[P] X m := (hlaw m).aemeasurable.ae_eq_mk.symm
  have hY_indep : iIndepFun Y P := hindep.congr fun m ↦ (hY_eq m).symm
  have hY_law (m : ℕ) : HasLaw (Y m) μ P :=
    ⟨(hY_meas m).aemeasurable, (Measure.map_congr (hY_eq m)).trans (hlaw m).map_eq⟩
  have hV := rightFenceAsympVar_pos_of_hasDerivAt hs hc_pos hd_pos hc hd
  have hclt := tendstoInDistribution_empiricalRightFence
    (P' := gaussianReal 0 (NNReal.mk (rightFenceAsympVar s c d) hV.le)) (Z := id)
    hs hc_pos hd_pos hc hd hY_indep hY_law HasLaw.id
  have hT_meas (k : ℕ) : Measurable
      (fun ω ↦ empiricalRightFence (fun m ↦ Y m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1))) :=
    (measurable_empiricalRightFence _ _).comp (measurable_pi_iff.mpr hY_meas)
  refine (tendsto_confidenceInterval_prob_of_gaussian hs hV hα hT_meas hclt).congr fun k ↦
    measureReal_congr ?_
  filter_upwards [ae_all_iff.mpr hY_eq] with ω hω
  simp [funext hω]

end ConfidenceIntervals

/-! ### Intended-Domain Heavy-Tailed Joint Instantiation -/

section ParetoNonVacuity

private lemma hasDerivAt_cdf_paretoMeasure_one_three {q : ℝ} (hq : 1 < q) :
    HasDerivAt (cdf (paretoMeasure 1 3)) (3 / q ^ 4) q := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * q ^ 2) q := by simpa using hasDerivAt_pow 3 q
  have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ 3)⁻¹) (-(3 * q ^ 2) / (q ^ 3) ^ 2) q :=
    hp.inv (pow_ne_zero 3 hq_pos.ne')
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - (x ^ 3)⁻¹) (3 / q ^ 4) q := by
    convert (hasDerivAt_const q (1 : ℝ)).sub hinv using 1; field_simp [hq_pos.ne']; ring
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hq] with x (hx : 1 < x)
  rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one (by norm_num : (0 : ℝ) < 3) x,
    ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt_of_gt hx)),
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div, inv_pow]

/-- Joint heavy-tailed instantiation on `μ = paretoMeasure 1 3` (which has infinite third moment)
for i.i.d. quartile samples (`s = 3`, `n = 4 * k - 1`) at significance level `α = 1 / 20`:
simultaneously establishes asymptotic unbiasedness (`tendsto_integral_empiricalRightFence`),
signed asymptotic normality (`tendstoInDistribution_empiricalRightFence`), and `95%` confidence
interval coverage (`tendsto_rightFence_confidenceInterval_prob`). -/
theorem pareto_rightFence_asymptoticNormality_joint :
    let μ := paretoMeasure 1 3
    ¬ Integrable (fun x : ℝ ↦ x ^ (3 : ℝ)) μ ∧
      ∃ (P : ProbabilityMeasure (ℕ → ℝ)),
        (P : Measure (ℕ → ℝ)) = Measure.infinitePi (fun _ : ℕ ↦ μ) ∧
        ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
          0 < rightFenceAsympVar 3 c d ∧
          Tendsto (fun k : ℕ ↦
            ∫ ω : ℕ → ℝ, empiricalRightFence ω (4 * k - 1) (1 / 4) ∂(P : Measure (ℕ → ℝ)))
            atTop (𝓝 (rightFence μ (1 / 4))) ∧
          TendstoInDistribution
            (fun (k : ℕ) (ω : ℕ → ℝ) ↦ √(((4 * k - 1 : ℕ) : ℝ)) *
              (empiricalRightFence ω (4 * k - 1) (1 / 4) - rightFence μ (1 / 4)))
            atTop (id : ℝ → ℝ) (fun _ ↦ (P : Measure (ℕ → ℝ)))
            (gaussianReal 0
              (NNReal.mk (rightFenceAsympVar 3 c d) (rightFenceAsympVar_nonneg 3 c d))) ∧
          Tendsto
            (fun k : ℕ ↦ (P : Measure (ℕ → ℝ)).real {ω : ℕ → ℝ |
              rightFence μ (1 / 4) ∈
                Icc (empiricalRightFence ω (4 * k - 1) (1 / 4) -
                    stdNormalQuantile (1 - (1 / 20 : ℝ) / 2) *
                      √(rightFenceAsympVar 3 c d / (((4 * k - 1 : ℕ) : ℝ))))
                  (empiricalRightFence ω (4 * k - 1) (1 / 4) +
                    stdNormalQuantile (1 - (1 / 20 : ℝ) / 2) *
                      √(rightFenceAsympVar 3 c d / (((4 * k - 1 : ℕ) : ℝ))))})
            atTop (𝓝 (19 / 20 : ℝ)) := by
  let μ := paretoMeasure 1 3
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let P : ProbabilityMeasure (ℕ → ℝ) := ⟨P₀, inferInstance⟩
  let X : ℕ → (ℕ → ℝ) → ℝ := fun m ω ↦ ω m
  have hindep : iIndepFun X P₀ := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hlaw : ∀ m, HasLaw (X m) μ P₀ := fun m ↦
    ⟨(measurable_pi_apply m).aemeasurable, (measurePreserving_eval_infinitePi _ m).map_eq⟩
  have hnot_int3 : ¬ Integrable (fun x : ℝ ↦ x ^ (3 : ℝ)) μ := by
    rw [TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one (by norm_num) 3]
    exact lt_irrefl 3
  have hq1_gt : 1 < μ.quantile (1 / ((3 : ℕ) + 1 : ℝ)) := by
    rw [show (1 / ((3 : ℕ) + 1 : ℝ)) = (1 / 4 : ℝ) by norm_num,
      quantile_paretoMeasure zero_lt_one (by norm_num) ⟨by norm_num, by norm_num⟩,
      one_mul, show (1 - (1 / 4 : ℝ)) = (3 / 4 : ℝ) by norm_num,
      show (-1 / (3 : ℝ)) = -(1 / 3 : ℝ) by ring, Real.rpow_neg (by norm_num),
      ← Real.inv_rpow (by norm_num), show ((3 / 4 : ℝ)⁻¹) = (4 / 3 : ℝ) by norm_num]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hq2_gt : 1 < μ.quantile (((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 1)) :=
    hq1_gt.trans_le (μ.monotoneOn_quantile ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num))
  let c := 3 / μ.quantile (1 / ((3 : ℕ) + 1 : ℝ)) ^ 4
  let d := 3 / μ.quantile (((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 1)) ^ 4
  have hc_pos : 0 < c := div_pos (by norm_num) (pow_pos (zero_lt_one.trans hq1_gt) 4)
  have hd_pos : 0 < d := div_pos (by norm_num) (pow_pos (zero_lt_one.trans hq2_gt) 4)
  have hc := hasDerivAt_cdf_paretoMeasure_one_three hq1_gt
  have hd := hasDerivAt_cdf_paretoMeasure_one_three hq2_gt
  have hmom : ∃ r : ℝ, 0 < r ∧ Integrable (fun x ↦ |x| ^ r) μ := by
    refine ⟨1, zero_lt_one, ?_⟩
    have hid : Integrable id μ :=
      (TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one (by norm_num)).mpr
        (by norm_num)
    simpa [Real.rpow_one] using hid.norm
  have hs3 : 1 ≤ (3 : ℕ) := by decide
  have hmean := tendsto_integral_empiricalRightFence hs3 hc_pos hd_pos hc hd hmom hindep hlaw
  have hclt := tendstoInDistribution_empiricalRightFence
    (P' := gaussianReal 0 (NNReal.mk (rightFenceAsympVar 3 c d) (rightFenceAsympVar_nonneg 3 c d)))
    (Z := id) hs3 hc_pos hd_pos hc hd hindep hlaw HasLaw.id
  have hci := tendsto_rightFence_confidenceInterval_prob hs3 hc_pos hd_pos hc hd hindep hlaw
    (α := 1 / 20) ⟨by norm_num, by norm_num⟩
  have hp4 : (1 / ((3 : ℕ) + 1 : ℝ)) = (1 / 4 : ℝ) := by norm_num
  have h19 : (1 - (1 / 20 : ℝ)) = (19 / 20 : ℝ) := by norm_num
  rw [hp4] at hmean hclt hci
  rw [h19] at hci
  exact ⟨hnot_int3, P, rfl, c, d, hc_pos, hd_pos, rightFenceAsympVar_pos (by decide) hc_pos hd_pos,
    hmean, hclt, hci⟩

end ParetoNonVacuity

end Papers.arxiv_1902_03810

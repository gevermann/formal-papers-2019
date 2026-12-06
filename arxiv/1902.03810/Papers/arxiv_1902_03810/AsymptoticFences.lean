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

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Papers.arxiv_1902_03810.Defs

import PaperLib.Statistics.Nonparametric.EmpiricalCdf
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Consistency and Asymptotic Unbiasedness of Empirical $p$-Fences and Outside Frequencies

This module establishes the almost sure, in-probability, and expectation limit theorems for
empirical central quantiles, empirical $p$-fences, and relative frequencies of sample $p$-outside
values along central order-statistic sample sizes $n = (s + 1) k - 1$ at level $p = 1 / (s + 1)$.
Joint asymptotic normality and asymptotic confidence intervals live in
`Papers.arxiv_1902_03810.AsymptoticNormality`.

## Main declarations

* `Papers.arxiv_1902_03810.upperQuantile_eq_quantile_of_hasDerivAt_cdf`: uniqueness of the
  theoretical quantile (`μ.upperQuantile u = μ.quantile u`) whenever `cdf μ` has a strictly
  positive derivative at `μ.quantile u`.
* `Papers.arxiv_1902_03810.tendsto_empiricalQuantile_lower_ae`,
  `Papers.arxiv_1902_03810.tendsto_empiricalQuantile_upper_ae`,
  `Papers.arxiv_1902_03810.tendsto_empiricalLeftFence_ae`,
  `Papers.arxiv_1902_03810.tendsto_empiricalRightFence_ae`,
  `Papers.arxiv_1902_03810.tendstoInMeasure_empiricalLeftFence`,
  `Papers.arxiv_1902_03810.tendstoInMeasure_empiricalRightFence`: almost sure and
  in-probability consistency of empirical central quantiles and empirical $p$-fences.
* `Papers.arxiv_1902_03810.tendsto_integral_empiricalLeftFence`,
  `Papers.arxiv_1902_03810.tendsto_integral_empiricalRightFence`: asymptotic unbiasedness of the
  empirical $p$-left and $p$-right fences under a positive polynomial moment bound.
* `Papers.arxiv_1902_03810.tendsto_leftOutsideCount_div_ae`,
  `Papers.arxiv_1902_03810.tendsto_rightOutsideCount_div_ae`: strong consistency of the sample
  relative frequencies of left and right $p$-outside values.

## Source correspondence

Corresponds to Section 4 of Pavlina Jordanova, *Tails and probabilities for $p$-outside values*
(`arXiv:1902.03810`, `May_2019_Tails_and_probabilities_for_p_outliers.tex`):
* Theorem 4 (Eqs. (32)–(33), lines 964–970): `tendsto_empiricalLeftFence_ae`,
  `tendsto_empiricalRightFence_ae`, `tendstoInMeasure_empiricalLeftFence`,
  `tendstoInMeasure_empiricalRightFence`.
* Theorem 5 expectation limits (lines 975–977): `tendsto_integral_empiricalLeftFence`,
  `tendsto_integral_empiricalRightFence`.
* Theorem 6 (lines 1014–1019): `tendsto_leftOutsideCount_div_ae`,
  `tendsto_rightOutsideCount_div_ae`.

## Formalization Notes

* In Theorem 5 (lines 976–977), the expectation limits $\lim_{k \to \infty} \mathbb{E}[L_n] = L$
  and $\lim_{k \to \infty} \mathbb{E}[R_n] = R$ require a tail-integrability hypothesis (such as
  $\mathbb{E}[|X|^r] < \infty$ for some $r > 0$), since positive density at two interior quantiles
  does not prevent super-heavy tails for which all central order-statistic expectations diverge
  (disproved on `logParetoMeasure 1` in `Papers.arxiv_1902_03810.Errata`).
  `tendsto_integral_empiricalLeftFence` and `tendsto_integral_empiricalRightFence` include the
  hypothesis `∃ r : ℝ, 0 < r ∧ Integrable (fun x ↦ |x| ^ r) μ`. See `README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1902_03810

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

/-! ### Central Order-Statistic Sample Identities and Local Quantile Regularity -/

section SampleIdentities

/-- Algebraic simplification `1 - 1 / (s + 1) = s / (s + 1)` for any `s : ℕ`. -/
private lemma one_sub_inv_succ_nat (s : ℕ) :
    1 - 1 / ((s : ℝ) + 1) = (s : ℝ) / ((s : ℝ) + 1) := by
  have hs : ((s : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hs]
  ring

/-- Along sample size `n = (s + 1) * k - 1` (`1 ≤ k`), the empirical quantile at
`1 / (s + 1)` equals the `k`-th sample order statistic `seqOrderStatistic x ((s + 1) * k - 1) k`. -/
theorem empiricalQuantile_lower_eq_seqOrderStatistic (x : ℕ → ℝ) {s k : ℕ}
    (hk : 1 ≤ k) :
    empiricalQuantile x ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)) =
      seqOrderStatistic x ((s + 1) * k - 1) k := by
  have hsk : 1 ≤ (s + 1) * k := le_trans hk (Nat.le_mul_of_pos_left k (by omega))
  have hn1 : (((s + 1) * k - 1 : ℕ) : ℝ) + 1 = ((s : ℝ) + 1) * (k : ℝ) := by
    rw [Nat.cast_sub hsk]
    push_cast
    ring
  have hmul : ((((s + 1) * k - 1 : ℕ) : ℝ) + 1) * (1 / ((s : ℝ) + 1)) = (k : ℝ) := by
    rw [hn1]
    have hs0 : ((s : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hs0]
  rw [empiricalQuantile_def, hmul, Nat.floor_natCast]

/-- Along sample size `n = (s + 1) * k - 1` (`1 ≤ k`), the empirical quantile at
`s / (s + 1)` equals the `(s * k)`-th sample order statistic
`seqOrderStatistic x ((s + 1) * k - 1) (s * k)`. -/
theorem empiricalQuantile_upper_eq_seqOrderStatistic (x : ℕ → ℝ) {s k : ℕ}
    (hk : 1 ≤ k) :
    empiricalQuantile x ((s + 1) * k - 1) ((s : ℝ) / ((s : ℝ) + 1)) =
      seqOrderStatistic x ((s + 1) * k - 1) (s * k) := by
  have hsk : 1 ≤ (s + 1) * k := le_trans hk (Nat.le_mul_of_pos_left k (by omega))
  have hn1 : (((s + 1) * k - 1 : ℕ) : ℝ) + 1 = ((s : ℝ) + 1) * (k : ℝ) := by
    rw [Nat.cast_sub hsk]
    push_cast
    ring
  have hmul : ((((s + 1) * k - 1 : ℕ) : ℝ) + 1) * ((s : ℝ) / ((s : ℝ) + 1)) =
      ((s * k : ℕ) : ℝ) := by
    rw [hn1, Nat.cast_mul]
    have hs0 : ((s : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hs0]
  rw [empiricalQuantile_def, hmul, Nat.floor_natCast]

/-- Linear-combination representation of `empiricalLeftFence` at level `1 / (s + 1)`. -/
theorem empiricalLeftFence_inv_succ (x : ℕ → ℝ) (n s : ℕ) :
    empiricalLeftFence x n (1 / ((s : ℝ) + 1)) =
      ((s : ℝ) + 1) * empiricalQuantile x n (1 / ((s : ℝ) + 1)) -
        (s : ℝ) * empiricalQuantile x n ((s : ℝ) / ((s : ℝ) + 1)) := by
  rw [empiricalLeftFence_def, one_sub_inv_succ_nat]
  have hs0 : ((s : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hs0]

/-- Linear-combination representation of `empiricalRightFence` at level `1 / (s + 1)`. -/
theorem empiricalRightFence_inv_succ (x : ℕ → ℝ) (n s : ℕ) :
    empiricalRightFence x n (1 / ((s : ℝ) + 1)) =
      ((s : ℝ) + 1) * empiricalQuantile x n ((s : ℝ) / ((s : ℝ) + 1)) -
        (s : ℝ) * empiricalQuantile x n (1 / ((s : ℝ) + 1)) := by
  rw [empiricalRightFence_def, one_sub_inv_succ_nat]
  have hs0 : ((s : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hs0]

/-- Linear-combination representation of `leftFence` at level `1 / (s + 1)`. -/
theorem leftFence_inv_succ (μ : Measure ℝ) (s : ℕ) :
    leftFence μ (1 / ((s : ℝ) + 1)) =
      ((s : ℝ) + 1) * μ.quantile (1 / ((s : ℝ) + 1)) -
        (s : ℝ) * μ.quantile ((s : ℝ) / ((s : ℝ) + 1)) := by
  rw [leftFence_def, one_sub_inv_succ_nat]
  have hs0 : ((s : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hs0]

/-- Linear-combination representation of `rightFence` at level `1 / (s + 1)`. -/
theorem rightFence_inv_succ (μ : Measure ℝ) (s : ℕ) :
    rightFence μ (1 / ((s : ℝ) + 1)) =
      ((s : ℝ) + 1) * μ.quantile ((s : ℝ) / ((s : ℝ) + 1)) -
        (s : ℝ) * μ.quantile (1 / ((s : ℝ) + 1)) := by
  rw [rightFence_def, one_sub_inv_succ_nat]
  have hs0 : ((s : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hs0]

private lemma lt_cdf_of_quantile_lt_of_hasDerivAt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u c b : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hc : 0 < c)
    (hd : HasDerivAt (cdf μ) c (μ.quantile u)) (hb : μ.quantile u < b) :
    u < cdf μ b := by
  have hcdf_q : cdf μ (μ.quantile u) = u :=
    Measure.cdf_quantile' μ hu0 hu1 ((Measure.continuousAt_cdf_iff μ _).mp hd.continuousAt)
  have hmem1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) (b - μ.quantile u) :=
    Ioo_mem_nhdsGT (sub_pos.mpr hb)
  have hmem2 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      c / 2 < r⁻¹ • (cdf μ (μ.quantile u + r) - cdf μ (μ.quantile u)) :=
    hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds (half_lt_self hc))
  obtain ⟨r, ⟨hr_pos, hr_lt⟩, hr_slope⟩ := (hmem1.and hmem2).exists
  have hpos : c / 2 < r⁻¹ * (cdf μ (μ.quantile u + r) - cdf μ (μ.quantile u)) := by
    simpa [smul_eq_mul] using hr_slope
  have hmul := mul_lt_mul_of_pos_left hpos hr_pos
  rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hmul
  have hdiff : 0 < cdf μ (μ.quantile u + r) - cdf μ (μ.quantile u) :=
    (mul_pos hr_pos (half_pos hc)).trans hmul
  exact (by linarith : u < cdf μ (μ.quantile u + r)).trans_le (monotone_cdf μ (by linarith))

/-- If `cdf μ` has a strictly positive derivative `c > 0` at `μ.quantile u` for `u ∈ (0, 1)`, then
the upper and lower `u`-quantiles coincide (`μ.upperQuantile u = μ.quantile u`). -/
theorem upperQuantile_eq_quantile_of_hasDerivAt_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u c : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hc : 0 < c)
    (hd : HasDerivAt (cdf μ) c (μ.quantile u)) :
    μ.upperQuantile u = μ.quantile u :=
  le_antisymm
    (le_of_forall_gt_imp_ge_of_dense fun _ hb ↦
      Measure.upperQuantile_le_of_lt_cdf μ hu0
        (lt_cdf_of_quantile_lt_of_hasDerivAt μ hu0 hu1 hc hd hb))
    (Measure.quantile_le_upperQuantile μ hu0 hu1)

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

/-- Local inverse-function derivative of `μ.quantile` at `u ∈ (0, 1)` assuming only that `μ` is a
probability measure and `cdf μ` has positive derivative `c > 0` at `μ.quantile u`. -/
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

end SampleIdentities

/-! ### Strong and Weak Consistency of Central Empirical Quantiles and $p$-Fences -/

section Consistency

private lemma bddAbove_range_abs_prefixEmpiricalCdf_sub_cdf (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (μ : Measure ℝ) :
    BddAbove (Set.range fun t : ℝ ↦ |prefixEmpiricalCdf x n t - cdf μ t|) :=
  bddAbove_range_abs_sub_of_Icc (isCdf_prefixEmpiricalCdf x hn).mem_Icc (isCdf_cdf μ).mem_Icc

private lemma mul_prefixEmpiricalCdf_eq_card_le (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (n : ℝ) * prefixEmpiricalCdf x n t =
      (((Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card : ℕ) : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [prefixEmpiricalCdf_apply, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ if x j ≤ t then (1 : ℝ) else 0) n, Finset.sum_boole]

private lemma tendsto_sSup_abs_prefixEmpiricalCdf_sub_cdf_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦ sSup (Set.range fun t : ℝ ↦
        |prefixEmpiricalCdf (fun m ↦ X m ω) (n k) t - cdf μ t|))
      atTop (𝓝 0) := by
  let Y : ℕ → Ω → ℝ := fun m ↦ (hlaw m).aemeasurable.mk (X m)
  have hY_meas : ∀ m, Measurable (Y m) := fun m ↦ (hlaw m).aemeasurable.measurable_mk
  have hY_eq : ∀ m, Y m =ᵐ[P] X m := fun m ↦ (hlaw m).aemeasurable.ae_eq_mk.symm
  have hgc := tendsto_sSup_abs_empiricalCdf_sub_cdf_ae hY_meas
    (fun m ↦ (Measure.map_congr (hY_eq m)).trans (hlaw m).map_eq)
    (fun i j hij ↦ (hindep.indepFun hij).congr (hY_eq i).symm (hY_eq j).symm)
  have hsub : Tendsto (fun k : ℕ ↦ n k - 1) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ (tendsto_atTop.mp hn (B + 1)).mono fun k hk ↦ by omega
  filter_upwards [hgc, ae_all_iff.mpr hY_eq] with ω hω hYX
  have hfun : (fun m ↦ X m ω) = fun m ↦ Y m ω := funext fun m ↦ (hYX m).symm
  rw [hfun]
  refine (hω.comp hsub).congr' ?_
  filter_upwards [tendsto_atTop.mp hn 1] with k hk
  dsimp only [Function.comp_def]
  simp_rw [← prefixEmpiricalCdf_succ, show n k - 1 + 1 = n k by omega]

private lemma tendsto_seqOrderStatistic_of_tendsto_sSup_prefixEmpiricalCdf
    {μ : Measure ℝ} {x : ℕ → ℝ} {n m : ℕ → ℕ} {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hq : μ.upperQuantile u = μ.quantile u)
    (hmn_mem : ∀ᶠ k in atTop, 1 ≤ m k ∧ m k ≤ n k)
    (hmn_lim : Tendsto (fun k : ℕ ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 u))
    (hks : Tendsto (fun k : ℕ ↦
      sSup (Set.range fun t : ℝ ↦ |prefixEmpiricalCdf x (n k) t - cdf μ t|)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ seqOrderStatistic x (n k) (m k)) atTop (𝓝 (μ.quantile u)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have ha_cdf : cdf μ a < u := (Measure.lt_quantile_iff μ hu0 hu1).mp ha
    let δ := (u - cdf μ a) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    filter_upwards [hmn_mem, hmn_lim.eventually (Ioi_mem_nhds (by linarith : u - δ < u)),
        hks.eventually (Iio_mem_nhds hδ)] with k ⟨hmk1, hmkn⟩ hratio hsup
    have hnk_pos : 0 < n k := by omega
    rw [seqOrderStatistic_of_mem x ⟨by omega, hmkn⟩]
    have habs : |prefixEmpiricalCdf x (n k) a - cdf μ a| < δ :=
      (le_ciSup (bddAbove_range_abs_prefixEmpiricalCdf_sub_cdf x hnk_pos μ) a).trans_lt hsup
    have hlt_emp : prefixEmpiricalCdf x (n k) a < (m k : ℝ) / (n k : ℝ) := by
      have h1 := (abs_lt.mp habs).2
      have h2 : u - δ < (m k : ℝ) / (n k : ℝ) := hratio
      dsimp only [δ] at h1 h2; linarith
    have hnk_real : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk_pos
    have hcard_lt : (Finset.univ.filter fun i : Fin (n k) ↦ x i ≤ a).card < m k := by
      refine Nat.cast_lt (α := ℝ).mp ?_
      rw [← mul_prefixEmpiricalCdf_eq_card_le x hnk_pos a]
      simpa [mul_div_cancel₀ _ hnk_real.ne'] using mul_lt_mul_of_pos_left hlt_emp hnk_real
    by_contra! hle
    have hlt_card := (TauCeti.orderStatistic_le_iff ⟨m k - 1, by omega⟩
      (fun i : Fin (n k) ↦ x i) a).mp hle
    change m k - 1 < (Finset.univ.filter fun i : Fin (n k) ↦ x i ≤ a).card at hlt_card
    omega
  · let b' := (μ.quantile u + b) / 2
    have hb_cdf : u < cdf μ b' :=
      Measure.lt_cdf_of_upperQuantile_lt μ hu1 (by rw [hq]; dsimp [b']; linarith)
    let δ := (cdf μ b' - u) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    filter_upwards [hmn_mem, hmn_lim.eventually (Iio_mem_nhds (by linarith : u < u + δ)),
        hks.eventually (Iio_mem_nhds hδ)] with k ⟨hmk1, hmkn⟩ hratio hsup
    have hnk_pos : 0 < n k := by omega
    rw [seqOrderStatistic_of_mem x ⟨by omega, hmkn⟩]
    have habs : |prefixEmpiricalCdf x (n k) b' - cdf μ b'| < δ :=
      (le_ciSup (bddAbove_range_abs_prefixEmpiricalCdf_sub_cdf x hnk_pos μ) b').trans_lt hsup
    have hgt_emp : (m k : ℝ) / (n k : ℝ) < prefixEmpiricalCdf x (n k) b' := by
      have h1 := (abs_lt.mp habs).1
      have h2 : (m k : ℝ) / (n k : ℝ) < u + δ := hratio
      dsimp only [δ] at h1 h2; linarith
    have hnk_real : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk_pos
    have hcard_gt : m k < (Finset.univ.filter fun i : Fin (n k) ↦ x i ≤ b').card := by
      refine Nat.cast_lt (α := ℝ).mp ?_
      rw [← mul_prefixEmpiricalCdf_eq_card_le x hnk_pos b']
      simpa [mul_div_cancel₀ _ hnk_real.ne'] using mul_lt_mul_of_pos_left hgt_emp hnk_real
    have hidx_lt : (⟨m k - 1, by omega⟩ : Fin (n k)).1 <
        (Finset.univ.filter fun i : Fin (n k) ↦ x i ≤ b').card := by dsimp only; omega
    exact ((TauCeti.orderStatistic_le_iff ⟨m k - 1, by omega⟩
      (fun i : Fin (n k) ↦ x i) b').mpr hidx_lt).trans_lt (by dsimp [b']; linarith)

private lemma tendsto_sampleSize_atTop {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun k : ℕ ↦ (s + 1) * k - 1) atTop atTop :=
  tendsto_atTop.mpr fun B ↦
    Filter.eventually_atTop.mpr ⟨B + 1, fun k hk ↦ by
      have : 2 * (B + 1) ≤ (s + 1) * k := Nat.mul_le_mul (by omega : 2 ≤ s + 1) hk
      omega⟩

private lemma tendsto_rank_div_sampleSize (a s : ℕ) :
    Tendsto (fun k : ℕ ↦ ((a * k : ℕ) : ℝ) / (((s + 1) * k - 1 : ℕ) : ℝ))
      atTop (𝓝 ((a : ℝ) / ((s : ℝ) + 1))) := by
  have hcongr : (fun k : ℕ ↦ ((a * k : ℕ) : ℝ) / (((s + 1) * k - 1 : ℕ) : ℝ)) =ᶠ[atTop]
      fun k : ℕ ↦ (a : ℝ) / (((s : ℝ) + 1) - (k : ℝ)⁻¹) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hsk : 1 ≤ (s + 1) * k := le_trans hk (Nat.le_mul_of_pos_left k (by omega))
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_mul, Nat.cast_sub hsk]; push_cast
    rw [show ((s : ℝ) + 1) * (k : ℝ) - 1 = ((s : ℝ) + 1 - (k : ℝ)⁻¹) * (k : ℝ) by field_simp [hk0],
      mul_div_mul_right _ _ hk0]
  refine Tendsto.congr' hcongr.symm ?_
  have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun k : ℕ ↦ ((s : ℝ) + 1) - (k : ℝ)⁻¹) atTop (𝓝 ((s : ℝ) + 1)) := by
    simpa using tendsto_const_nhds.sub hinv
  exact tendsto_const_nhds.div hden (by positivity)

/-- Almost sure consistency of the lower central empirical quantile
`empiricalQuantile (X · ω) ((s + 1) * k - 1) (1 / (s + 1))` for an i.i.d. sequence `X` with law
`μ` when `μ.upperQuantile (1 / (s + 1)) = μ.quantile (1 / (s + 1))`. -/
theorem tendsto_empiricalQuantile_lower_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ} (hs : 1 ≤ s) (hindep : iIndepFun X P)
    (hlaw : ∀ m, HasLaw (X m) μ P)
    (hq : μ.upperQuantile (1 / ((s : ℝ) + 1)) = μ.quantile (1 / ((s : ℝ) + 1))) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦ empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)))
      atTop (𝓝 (μ.quantile (1 / ((s : ℝ) + 1)))) := by
  have hu0 : (0 : ℝ) < 1 / ((s : ℝ) + 1) := by positivity
  have hu1 : 1 / ((s : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [Nat.one_le_cast (α := ℝ).mpr hs]
  have hmem : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ k ≤ (s + 1) * k - 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have : 2 * k ≤ (s + 1) * k := Nat.mul_le_mul_right k (by omega)
    omega
  filter_upwards [tendsto_sSup_abs_prefixEmpiricalCdf_sub_cdf_ae hindep hlaw
      (tendsto_sampleSize_atTop hs)] with ω hks
  refine (tendsto_seqOrderStatistic_of_tendsto_sSup_prefixEmpiricalCdf hu0 hu1 hq hmem
    (by simpa using tendsto_rank_div_sampleSize 1 s) hks).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact (empiricalQuantile_lower_eq_seqOrderStatistic _ hk).symm

/-- Almost sure consistency of the upper central empirical quantile
`empiricalQuantile (X · ω) ((s + 1) * k - 1) (s / (s + 1))` for an i.i.d. sequence `X` with law
`μ` when `μ.upperQuantile (s / (s + 1)) = μ.quantile (s / (s + 1))`. -/
theorem tendsto_empiricalQuantile_upper_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ} (hs : 1 ≤ s) (hindep : iIndepFun X P)
    (hlaw : ∀ m, HasLaw (X m) μ P)
    (hq : μ.upperQuantile ((s : ℝ) / ((s : ℝ) + 1)) = μ.quantile ((s : ℝ) / ((s : ℝ) + 1))) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦ empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) ((s : ℝ) / ((s : ℝ) + 1)))
      atTop (𝓝 (μ.quantile ((s : ℝ) / ((s : ℝ) + 1)))) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu0 : (0 : ℝ) < (s : ℝ) / ((s : ℝ) + 1) := by positivity
  have hu1 : (s : ℝ) / ((s : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hmem : ∀ᶠ k : ℕ in atTop, 1 ≤ s * k ∧ s * k ≤ (s + 1) * k - 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    refine ⟨Nat.mul_le_mul hs hk, ?_⟩
    have : s * k + k = (s + 1) * k := by ring
    omega
  filter_upwards [tendsto_sSup_abs_prefixEmpiricalCdf_sub_cdf_ae hindep hlaw
      (tendsto_sampleSize_atTop hs)] with ω hks
  refine (tendsto_seqOrderStatistic_of_tendsto_sSup_prefixEmpiricalCdf hu0 hu1 hq hmem
    (tendsto_rank_div_sampleSize s s) hks).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact (empiricalQuantile_upper_eq_seqOrderStatistic _ hk).symm

/-- Almost sure consistency of `empiricalLeftFence` along `n = (s + 1) * k - 1` at level
`1 / (s + 1)`. -/
theorem tendsto_empiricalLeftFence_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ} (hs : 1 ≤ s) (hindep : iIndepFun X P)
    (hlaw : ∀ m, HasLaw (X m) μ P)
    (hq₁ : μ.upperQuantile (1 / ((s : ℝ) + 1)) = μ.quantile (1 / ((s : ℝ) + 1)))
    (hq₂ : μ.upperQuantile ((s : ℝ) / ((s : ℝ) + 1)) = μ.quantile ((s : ℝ) / ((s : ℝ) + 1))) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦ empiricalLeftFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)))
      atTop (𝓝 (leftFence μ (1 / ((s : ℝ) + 1)))) := by
  filter_upwards [tendsto_empiricalQuantile_lower_ae hs hindep hlaw hq₁,
      tendsto_empiricalQuantile_upper_ae hs hindep hlaw hq₂] with ω h1 h2
  simp_rw [empiricalLeftFence_inv_succ, leftFence_inv_succ]
  exact (h1.const_mul ((s : ℝ) + 1)).sub (h2.const_mul (s : ℝ))

/-- Almost sure consistency of `empiricalRightFence` along `n = (s + 1) * k - 1` at level
`1 / (s + 1)`. -/
theorem tendsto_empiricalRightFence_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ} (hs : 1 ≤ s) (hindep : iIndepFun X P)
    (hlaw : ∀ m, HasLaw (X m) μ P)
    (hq₁ : μ.upperQuantile (1 / ((s : ℝ) + 1)) = μ.quantile (1 / ((s : ℝ) + 1)))
    (hq₂ : μ.upperQuantile ((s : ℝ) / ((s : ℝ) + 1)) = μ.quantile ((s : ℝ) / ((s : ℝ) + 1))) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦ empiricalRightFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)))
      atTop (𝓝 (rightFence μ (1 / ((s : ℝ) + 1)))) := by
  filter_upwards [tendsto_empiricalQuantile_lower_ae hs hindep hlaw hq₁,
      tendsto_empiricalQuantile_upper_ae hs hindep hlaw hq₂] with ω h1 h2
  simp_rw [empiricalRightFence_inv_succ, rightFence_inv_succ]
  exact (h2.const_mul ((s : ℝ) + 1)).sub (h1.const_mul (s : ℝ))

private lemma aemeasurable_sampleSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hlaw : ∀ m, HasLaw (X m) μ P) :
    AEMeasurable (fun ω : Ω ↦ fun m : ℕ ↦ X m ω) P :=
  aemeasurable_pi_iff.mpr fun m ↦ (hlaw m).aemeasurable

/-- Convergence in probability of the lower central empirical quantile along
`n = (s + 1) * k - 1`. -/
theorem tendstoInMeasure_empiricalQuantile_lower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ} (hs : 1 ≤ s) (hindep : iIndepFun X P)
    (hlaw : ∀ m, HasLaw (X m) μ P)
    (hq : μ.upperQuantile (1 / ((s : ℝ) + 1)) = μ.quantile (1 / ((s : ℝ) + 1))) :
    TendstoInMeasure P
      (fun k ω ↦ empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)))
      atTop (fun _ ↦ μ.quantile (1 / ((s : ℝ) + 1))) :=
  tendstoInMeasure_of_tendsto_ae
    (fun k ↦ ((measurable_empiricalQuantile ((s + 1) * k - 1)
      (1 / ((s : ℝ) + 1))).comp_aemeasurable (aemeasurable_sampleSeq hlaw)).aestronglyMeasurable)
    (tendsto_empiricalQuantile_lower_ae hs hindep hlaw hq)

/-- Convergence in probability of the upper central empirical quantile along
`n = (s + 1) * k - 1`. -/
theorem tendstoInMeasure_empiricalQuantile_upper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ} (hs : 1 ≤ s) (hindep : iIndepFun X P)
    (hlaw : ∀ m, HasLaw (X m) μ P)
    (hq : μ.upperQuantile ((s : ℝ) / ((s : ℝ) + 1)) = μ.quantile ((s : ℝ) / ((s : ℝ) + 1))) :
    TendstoInMeasure P
      (fun k ω ↦ empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) ((s : ℝ) / ((s : ℝ) + 1)))
      atTop (fun _ ↦ μ.quantile ((s : ℝ) / ((s : ℝ) + 1))) :=
  tendstoInMeasure_of_tendsto_ae
    (fun k ↦ ((measurable_empiricalQuantile ((s + 1) * k - 1)
      ((s : ℝ) / ((s : ℝ) + 1))).comp_aemeasurable
        (aemeasurable_sampleSeq hlaw)).aestronglyMeasurable)
    (tendsto_empiricalQuantile_upper_ae hs hindep hlaw hq)

/-- Convergence in probability of `empiricalLeftFence` along `n = (s + 1) * k - 1` at level
`1 / (s + 1)`. -/
theorem tendstoInMeasure_empiricalLeftFence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ} (hs : 1 ≤ s) (hindep : iIndepFun X P)
    (hlaw : ∀ m, HasLaw (X m) μ P)
    (hq₁ : μ.upperQuantile (1 / ((s : ℝ) + 1)) = μ.quantile (1 / ((s : ℝ) + 1)))
    (hq₂ : μ.upperQuantile ((s : ℝ) / ((s : ℝ) + 1)) = μ.quantile ((s : ℝ) / ((s : ℝ) + 1))) :
    TendstoInMeasure P
      (fun k ω ↦ empiricalLeftFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)))
      atTop (fun _ ↦ leftFence μ (1 / ((s : ℝ) + 1))) :=
  tendstoInMeasure_of_tendsto_ae
    (fun k ↦ ((measurable_empiricalLeftFence ((s + 1) * k - 1)
      (1 / ((s : ℝ) + 1))).comp_aemeasurable (aemeasurable_sampleSeq hlaw)).aestronglyMeasurable)
    (tendsto_empiricalLeftFence_ae hs hindep hlaw hq₁ hq₂)

/-- Convergence in probability of `empiricalRightFence` along `n = (s + 1) * k - 1` at level
`1 / (s + 1)`. -/
theorem tendstoInMeasure_empiricalRightFence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ} (hs : 1 ≤ s) (hindep : iIndepFun X P)
    (hlaw : ∀ m, HasLaw (X m) μ P)
    (hq₁ : μ.upperQuantile (1 / ((s : ℝ) + 1)) = μ.quantile (1 / ((s : ℝ) + 1)))
    (hq₂ : μ.upperQuantile ((s : ℝ) / ((s : ℝ) + 1)) = μ.quantile ((s : ℝ) / ((s : ℝ) + 1))) :
    TendstoInMeasure P
      (fun k ω ↦ empiricalRightFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)))
      atTop (fun _ ↦ rightFence μ (1 / ((s : ℝ) + 1))) :=
  tendstoInMeasure_of_tendsto_ae
    (fun k ↦ ((measurable_empiricalRightFence ((s + 1) * k - 1)
      (1 / ((s : ℝ) + 1))).comp_aemeasurable (aemeasurable_sampleSeq hlaw)).aestronglyMeasurable)
    (tendsto_empiricalRightFence_ae hs hindep hlaw hq₁ hq₂)

end Consistency

/-! ### Asymptotic Unbiasedness of Central Empirical Quantiles and $p$-Fences -/

section AsymptoticUnbiasedness

private lemma abs_quantile_le_inv_pow (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) (hmom : Integrable (fun x ↦ |x| ^ r) μ) :
    ∃ (m : ℕ) (C : ℝ), 1 ≤ m ∧ 0 ≤ C ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, |μ.quantile u| ≤ C * ((u ^ m)⁻¹ + ((1 - u) ^ m)⁻¹) := by
  let m : ℕ := ⌈1 / r⌉₊ + 1
  have hm_ge : 1 / r ≤ (m : ℝ) := by
    have : 1 / r ≤ (⌈1 / r⌉₊ : ℝ) := Nat.le_ceil _
    dsimp [m]; push_cast; linarith
  have hmap : Integrable (fun x ↦ |x| ^ r) ((volume.restrict (Ioo (0 : ℝ) 1)).map μ.quantile) := by
    rwa [Measure.map_quantile_volume_Ioo μ]
  have hint : IntegrableOn (fun u ↦ |μ.quantile u| ^ r) (Ioo (0 : ℝ) 1) volume :=
    (integrable_map_measure (by fun_prop) μ.measurable_quantile.aemeasurable).mp hmap
  let C₀ : ℝ := ∫ u in Ioo (0 : ℝ) 1, |μ.quantile u| ^ r
  have hC₀_nn : 0 ≤ C₀ :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ rpow_nonneg (abs_nonneg _) r
  let C : ℝ := (C₀ + 1) ^ (1 / r)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨m, C, Nat.le_add_left 1 _, hC_nn, fun u hu ↦ ?_⟩
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  by_cases hq_le : μ.quantile u ≤ 0
  · have hsub : Ioo (0 : ℝ) u ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hu.2.le
    have hmono_int : u * |μ.quantile u| ^ r ≤ C₀ := by
      calc u * |μ.quantile u| ^ r = ∫ _ in Ioo (0 : ℝ) u, |μ.quantile u| ^ r := by
            rw [setIntegral_const, Real.volume_real_Ioo_of_le hu.1.le, sub_zero, smul_eq_mul]
        _ ≤ ∫ t in Ioo (0 : ℝ) u, |μ.quantile t| ^ r := by
            refine setIntegral_mono_on (integrableOn_const (hs := by simp)) (hint.mono_set hsub)
              measurableSet_Ioo fun t ht ↦ ?_
            have hqt := μ.monotoneOn_quantile ⟨ht.1, ht.2.trans hu.2⟩ hu ht.2.le
            exact Real.rpow_le_rpow (abs_nonneg _)
              (by rw [abs_of_nonpos hq_le, abs_of_nonpos (hqt.trans hq_le)]; linarith) hr.le
        _ ≤ C₀ := setIntegral_mono_set hint (ae_of_all _ fun _ ↦ rpow_nonneg (abs_nonneg _) r)
            (Filter.Eventually.of_forall hsub)
    have hdiv : |μ.quantile u| ^ r ≤ (C₀ + 1) / u := (le_div_iff₀ hu.1).mpr (by linarith)
    have hrpow : |μ.quantile u| ≤ C * u ^ (-(m : ℝ)) := by
      calc |μ.quantile u| = (|μ.quantile u| ^ r) ^ (1 / r) := by
            rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
        _ ≤ ((C₀ + 1) / u) ^ (1 / r) := Real.rpow_le_rpow (by positivity) hdiv (by positivity)
        _ = C * u ^ (-(1 / r)) := by
            rw [Real.div_rpow (by linarith) hu.1.le, div_eq_mul_inv, ← Real.rpow_neg hu.1.le]
        _ ≤ C * u ^ (-(m : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2.le (by linarith)) hC_nn
    rw [Real.rpow_neg hu.1.le, Real.rpow_natCast] at hrpow
    have hnn : 0 ≤ ((1 - u) ^ m)⁻¹ := by positivity
    nlinarith
  · push Not at hq_le
    have hsub : Ioo u (1 : ℝ) ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left hu.1.le
    have hmono_int : (1 - u) * |μ.quantile u| ^ r ≤ C₀ := by
      calc (1 - u) * |μ.quantile u| ^ r = ∫ _ in Ioo u (1 : ℝ), |μ.quantile u| ^ r := by
            rw [setIntegral_const, Real.volume_real_Ioo_of_le hu.2.le, smul_eq_mul]
        _ ≤ ∫ t in Ioo u (1 : ℝ), |μ.quantile t| ^ r := by
            refine setIntegral_mono_on (integrableOn_const (hs := by simp)) (hint.mono_set hsub)
              measurableSet_Ioo fun t ht ↦ ?_
            have hqt := μ.monotoneOn_quantile hu ⟨hu.1.trans ht.1, ht.2⟩ ht.1.le
            exact Real.rpow_le_rpow (abs_nonneg _)
              (by rw [abs_of_pos hq_le, abs_of_pos (hq_le.trans_le hqt)]; exact hqt) hr.le
        _ ≤ C₀ := setIntegral_mono_set hint (ae_of_all _ fun _ ↦ rpow_nonneg (abs_nonneg _) r)
            (Filter.Eventually.of_forall hsub)
    have hdiv : |μ.quantile u| ^ r ≤ (C₀ + 1) / (1 - u) := (le_div_iff₀ h1u).mpr (by linarith)
    have hrpow : |μ.quantile u| ≤ C * (1 - u) ^ (-(m : ℝ)) := by
      calc |μ.quantile u| = (|μ.quantile u| ^ r) ^ (1 / r) := by
            rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
        _ ≤ ((C₀ + 1) / (1 - u)) ^ (1 / r) :=
            Real.rpow_le_rpow (by positivity) hdiv (by positivity)
        _ = C * (1 - u) ^ (-(1 / r)) := by
            rw [Real.div_rpow (by linarith) h1u.le, div_eq_mul_inv, ← Real.rpow_neg h1u.le]
        _ ≤ C * (1 - u) ^ (-(m : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge h1u (by linarith [hu.1]) (by linarith)) hC_nn
    rw [Real.rpow_neg h1u.le, Real.rpow_natCast] at hrpow
    have hnn : 0 ≤ (u ^ m)⁻¹ := inv_nonneg.mpr (pow_nonneg hu.1.le m)
    nlinarith

private lemma integral_inv_pow_betaMeasure_le (N : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : 2 * N ≤ k) :
    Integrable (fun u : ℝ ↦ (u ^ N)⁻¹) (betaMeasure (a * k) (b * k)) ∧
      ∫ u, (u ^ N)⁻¹ ∂betaMeasure (a * k) (b * k) ≤ (1 + 2 * b) ^ N := by
  set α := a * (k : ℝ)
  set β := b * (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast (α := ℝ).mpr hk1
  have hkN_r : 2 * (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
  have hα_ge_k : (k : ℝ) ≤ α := by dsimp [α]; nlinarith
  have hαN : 0 < α - (N : ℝ) := by
    by_cases hN0 : N = 0
    · subst hN0; simp; linarith
    · linarith [Nat.one_le_cast (α := ℝ).mpr (Nat.pos_of_ne_zero hN0)]
  have hα : 0 < α := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hβ : 0 < β := by dsimp [β]; positivity
  have hint_rpow : Integrable (fun u : ℝ ↦ u ^ (-(N : ℝ)) * (1 - u) ^ (0 : ℝ))
      (betaMeasure α β) :=
    (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hα hβ).mpr
      ⟨by linarith, by linarith⟩
  have hae_eq : (fun u : ℝ ↦ u ^ (-(N : ℝ)) * (1 - u) ^ (0 : ℝ)) =ᵐ[betaMeasure α β]
      fun u : ℝ ↦ (u ^ N)⁻¹ := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with u hu
    rw [Real.rpow_zero, mul_one, Real.rpow_neg hu.1.le, Real.rpow_natCast]
  refine ⟨hint_rpow.congr hae_eq, ?_⟩
  rw [← integral_congr_ae hae_eq,
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hα hβ
      (by linarith) (by linarith)]
  simp only [add_zero, ← sub_eq_add_neg]
  have hae_pos : (fun u : ℝ ↦ u ^ (N : ℝ) * (1 - u) ^ (0 : ℝ)) =ᵐ[betaMeasure (α - N) β]
      fun u : ℝ ↦ u ^ N := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (α - N) β] with u _
    rw [Real.rpow_zero, mul_one, Real.rpow_natCast]
  have hrecip : beta α β / beta (α - N) β =
      ∏ i ∈ Finset.range N, (α - (N : ℝ) + i) / (α - (N : ℝ) + β + i) := by
    have h1 := TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure
      hαN hβ (q := (N : ℝ)) (s := 0) (by linarith) (by linarith)
    simp only [sub_add_cancel, add_zero] at h1
    rw [← h1, integral_congr_ae hae_pos,
      TauCeti.Probability.integral_pow_betaMeasure_eq_prod hαN hβ N]
  have hinv_eq : beta (α - N) β / beta α β =
      ∏ i ∈ Finset.range N, (α - (N : ℝ) + β + i) / (α - (N : ℝ) + i) := by
    rw [← inv_div, hrecip, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ inv_div _ _
  rw [hinv_eq]
  calc ∏ i ∈ Finset.range N, (α - (N : ℝ) + β + i) / (α - (N : ℝ) + i)
      ≤ ∏ _ ∈ Finset.range N, (1 + 2 * b) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
        · have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
          exact div_nonneg (by linarith) (by linarith)
        · have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
          rw [div_le_iff₀ (by linarith)]
          have := mul_le_mul_of_nonneg_left (by linarith : (k : ℝ) / 2 ≤ α - (N : ℝ) + i)
            (by positivity : 0 ≤ 2 * b)
          dsimp [β]; linarith
    _ = (1 + 2 * b) ^ N := by simp

private lemma integral_inv_pow_one_sub_betaMeasure_le (N : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : 2 * N ≤ k) :
    Integrable (fun u : ℝ ↦ ((1 - u) ^ N)⁻¹) (betaMeasure (a * k) (b * k)) ∧
      ∫ u, ((1 - u) ^ N)⁻¹ ∂betaMeasure (a * k) (b * k) ≤ (1 + 2 * a) ^ N := by
  obtain ⟨hint, hle⟩ := integral_inv_pow_betaMeasure_le N hb ha hk1 hkN
  have hmap := TauCeti.Probability.betaMeasure_map_one_sub (a * (k : ℝ)) (b * (k : ℝ))
  have hint' : Integrable (fun v : ℝ ↦ (v ^ N)⁻¹)
      ((betaMeasure (a * (k : ℝ)) (b * (k : ℝ))).map (fun u ↦ 1 - u)) := by rwa [hmap]
  have hf_meas : AEStronglyMeasurable (fun v : ℝ ↦ (v ^ N)⁻¹)
      ((betaMeasure (a * (k : ℝ)) (b * (k : ℝ))).map (fun u ↦ 1 - u)) := by fun_prop
  have hg_meas : AEMeasurable (fun u : ℝ ↦ 1 - u) (betaMeasure (a * (k : ℝ)) (b * (k : ℝ))) := by
    fun_prop
  refine ⟨(integrable_map_measure hf_meas hg_meas).mp hint', ?_⟩
  have heq : ∫ u, ((1 - u) ^ N)⁻¹ ∂betaMeasure (a * k) (b * k) =
      ∫ v, (v ^ N)⁻¹ ∂betaMeasure (b * k) (a * k) := by
    rw [← hmap, integral_map hg_meas hf_meas]
  exact heq ▸ hle

private lemma tendsto_integral_quantile_betaMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hmom : ∃ r : ℝ, 0 < r ∧ Integrable (fun x ↦ |x| ^ r) μ)
    (hcont : ContinuousAt μ.quantile (a / (a + b))) :
    (∀ᶠ k : ℕ in atTop, Integrable μ.quantile (betaMeasure (a * k) (b * k))) ∧
      Tendsto (fun k : ℕ ↦ ∫ u, μ.quantile u ∂betaMeasure (a * k) (b * k))
        atTop (𝓝 (μ.quantile (a / (a + b)))) := by
  obtain ⟨r, hr, hmom_r⟩ := hmom
  obtain ⟨m, C, hm1, hC_nn, hq_bound⟩ := abs_quantile_le_inv_pow μ hr hmom_r
  set p₀ := a / (a + b)
  set q₀ := μ.quantile p₀
  let K₀ : ℕ := max 1 (4 * m)
  have hdom_L2 : ∀ k ≥ K₀,
      Integrable μ.quantile (betaMeasure (a * k) (b * k)) ∧
        Integrable (fun u ↦ (μ.quantile u - q₀) ^ 2) (betaMeasure (a * k) (b * k)) ∧
        ∫ u, (μ.quantile u - q₀) ^ 2 ∂betaMeasure (a * k) (b * k) ≤
          4 * C ^ 2 * ((1 + 2 * b) ^ (2 * m) + (1 + 2 * a) ^ (2 * m)) + 2 * q₀ ^ 2 := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
    set ν := betaMeasure (a * (k : ℝ)) (b * (k : ℝ))
    have _ : IsProbabilityMeasure ν := isProbabilityMeasureBeta (by positivity) (by positivity)
    obtain ⟨hi1, _⟩ := integral_inv_pow_betaMeasure_le m ha hb hk1 (by omega)
    obtain ⟨hi2, _⟩ := integral_inv_pow_one_sub_betaMeasure_le m ha hb hk1 (by omega)
    obtain ⟨hi1_sq, hle1_sq⟩ := integral_inv_pow_betaMeasure_le (2 * m) ha hb hk1 (by omega)
    obtain ⟨hi2_sq, hle2_sq⟩ := integral_inv_pow_one_sub_betaMeasure_le (2 * m) ha hb hk1 (by omega)
    have hq_int : Integrable μ.quantile ν := by
      have hsum_m : Integrable (fun u : ℝ ↦ (u ^ m)⁻¹ + ((1 - u) ^ m)⁻¹) ν := hi1.add hi2
      refine Integrable.mono' (hsum_m.const_mul C) μ.measurable_quantile.aestronglyMeasurable ?_
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (a * k) (b * k)] with u hu
      rw [Real.norm_eq_abs]; exact hq_bound u hu
    have hi_sum : Integrable (fun u : ℝ ↦ (u ^ (2 * m))⁻¹ + ((1 - u) ^ (2 * m))⁻¹) ν :=
      hi1_sq.add hi2_sq
    have hi_scaled : Integrable
        (fun u : ℝ ↦ 4 * C ^ 2 * ((u ^ (2 * m))⁻¹ + ((1 - u) ^ (2 * m))⁻¹)) ν :=
      hi_sum.const_mul (4 * C ^ 2)
    let dom_sq : ℝ → ℝ := fun u ↦
      4 * C ^ 2 * ((u ^ (2 * m))⁻¹ + ((1 - u) ^ (2 * m))⁻¹) + 2 * q₀ ^ 2
    have hdom_int : Integrable dom_sq ν := hi_scaled.add (integrable_const (2 * q₀ ^ 2))
    have hae_sq : ∀ᵐ u ∂ν, (μ.quantile u - q₀) ^ 2 ≤ dom_sq u := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (a * k) (b * k)] with u hu
      have h1 : (μ.quantile u) ^ 2 ≤ (C * ((u ^ m)⁻¹ + ((1 - u) ^ m)⁻¹)) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hq_bound u hu) 2
      have hp1 : ((u ^ m)⁻¹) ^ 2 = (u ^ (2 * m))⁻¹ := by rw [inv_pow, ← pow_mul, mul_comm]
      have hp2 : (((1 - u) ^ m)⁻¹) ^ 2 = ((1 - u) ^ (2 * m))⁻¹ := by
        rw [inv_pow, ← pow_mul, mul_comm]
      have h2ab : ((u ^ m)⁻¹ + ((1 - u) ^ m)⁻¹) ^ 2 ≤
          2 * (((u ^ m)⁻¹) ^ 2 + (((1 - u) ^ m)⁻¹) ^ 2) := by
        nlinarith [sq_nonneg ((u ^ m)⁻¹ - ((1 - u) ^ m)⁻¹)]
      have hsq_q : (μ.quantile u) ^ 2 ≤
          2 * C ^ 2 * ((u ^ (2 * m))⁻¹ + ((1 - u) ^ (2 * m))⁻¹) := by
        calc (μ.quantile u) ^ 2 ≤ C ^ 2 * ((u ^ m)⁻¹ + ((1 - u) ^ m)⁻¹) ^ 2 := by linarith
          _ ≤ C ^ 2 * (2 * (((u ^ m)⁻¹) ^ 2 + (((1 - u) ^ m)⁻¹) ^ 2)) :=
              mul_le_mul_of_nonneg_left h2ab (sq_nonneg C)
          _ = 2 * C ^ 2 * ((u ^ (2 * m))⁻¹ + ((1 - u) ^ (2 * m))⁻¹) := by rw [hp1, hp2]; ring
      dsimp [dom_sq]; nlinarith [sq_nonneg (μ.quantile u + q₀)]
    have hsq_int : Integrable (fun u ↦ (μ.quantile u - q₀) ^ 2) ν := by
      refine Integrable.mono' hdom_int
        ((μ.measurable_quantile.sub measurable_const).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hae_sq] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hu
    refine ⟨hq_int, hsq_int, ?_⟩
    have hint_le := integral_mono_ae hsq_int hdom_int hae_sq
    have hdom_eval : ∫ u, dom_sq u ∂ν =
        4 * C ^ 2 * (∫ u, (u ^ (2 * m))⁻¹ ∂ν + ∫ u, ((1 - u) ^ (2 * m))⁻¹ ∂ν) + 2 * q₀ ^ 2 := by
      change ∫ u, (4 * C ^ 2 * ((u ^ (2 * m))⁻¹ + ((1 - u) ^ (2 * m))⁻¹) + 2 * q₀ ^ 2) ∂ν = _
      rw [integral_add hi_scaled (integrable_const _), integral_const_mul,
        integral_add hi1_sq hi2_sq, integral_const, probReal_univ, one_smul]
    linarith [mul_le_mul_of_nonneg_left (add_le_add hle1_sq hle2_sq)
      (by positivity : 0 ≤ 4 * C ^ 2)]
  refine ⟨Filter.eventually_atTop.mpr ⟨K₀, fun k hk ↦ (hdom_L2 k hk).1⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont_δ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  let B : ℝ := 4 * C ^ 2 * ((1 + 2 * b) ^ (2 * m) + (1 + 2 * a) ^ (2 * m)) + 2 * q₀ ^ 2 + 1
  have hB_pos : 0 < B := by positivity
  let η : ℝ := ε / (4 * B)
  have hη_pos : 0 < η := by positivity
  let M : ℝ := (4 * η * δ ^ 2)⁻¹
  have hM_pos : 0 < M := by positivity
  have hvar_lim : Tendsto (fun k : ℕ ↦ ((a + b) * (k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hvar_lim (ε / (4 * M)) (by positivity)
  refine ⟨max K₀ K₁, fun k hk ↦ ?_⟩
  have hk0 : K₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk1_ge : K₁ ≤ k := le_trans (le_max_right _ _) hk
  have hk_pos_nat : 1 ≤ k := le_trans (le_max_left _ _) hk0
  obtain ⟨hq_int, hsq_int, hsq_le⟩ := hdom_L2 k hk0
  set ν := betaMeasure (a * (k : ℝ)) (b * (k : ℝ))
  have hα : 0 < a * (k : ℝ) := by positivity
  have hβ : 0 < b * (k : ℝ) := by positivity
  have _ : IsProbabilityMeasure ν := isProbabilityMeasureBeta hα hβ
  have hmean : ∫ u, u ∂ν = p₀ := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [TauCeti.Probability.integral_id_betaMeasure hα hβ]
    dsimp [p₀]; field_simp [hk_ne, (by positivity : a + b ≠ 0)]
  have hvar_int : Integrable (fun u : ℝ ↦ (u - p₀) ^ 2) ν := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (a * k) (b * k)] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hp0_0 : 0 < p₀ := by dsimp [p₀]; positivity
    have hp0_1 : p₀ < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith [hu.1, hu.2]
  have hvar_eq : ∫ u, (u - p₀) ^ 2 ∂ν =
      (a * k) * (b * k) / ((a * k + b * k) ^ 2 * (a * k + b * k + 1)) := by
    have hv := variance_eq_integral (X := id) (μ := ν) aemeasurable_id
    simp only [id_eq] at hv; rw [hmean] at hv
    rw [← hv, TauCeti.Probability.variance_id_betaMeasure hα hβ]
  have hvar_le : ∫ u, (u - p₀) ^ 2 ∂ν ≤ ((a + b) * (k : ℝ))⁻¹ := by
    rw [hvar_eq]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum : (a * (k : ℝ)) * (b * (k : ℝ)) ≤ (a * (k : ℝ) + b * (k : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (a * (k : ℝ)), sq_nonneg (b * (k : ℝ))]
    have hpos1 : 0 < (a * (k : ℝ) + b * (k : ℝ)) ^ 2 := by positivity
    calc (a * (k : ℝ)) * (b * (k : ℝ)) /
            ((a * (k : ℝ) + b * (k : ℝ)) ^ 2 * (a * (k : ℝ) + b * (k : ℝ) + 1))
        ≤ (a * (k : ℝ) + b * (k : ℝ)) ^ 2 /
            ((a * (k : ℝ) + b * (k : ℝ)) ^ 2 * (a * (k : ℝ) + b * (k : ℝ) + 1)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (a * (k : ℝ) + b * (k : ℝ) + 1)⁻¹ := by field_simp [hpos1.ne']
      _ ≤ ((a + b) * (k : ℝ))⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have hae_pt : ∀ᵐ u ∂ν,
      |μ.quantile u - q₀| ≤ ε / 2 + η * (μ.quantile u - q₀) ^ 2 + M * (u - p₀) ^ 2 := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (a * k) (b * k)] with u _
    by_cases hu_close : |u - p₀| < δ
    · have hlt : |μ.quantile u - q₀| < ε / 2 := by
        simpa [Real.dist_eq, q₀] using hcont_δ (by rwa [Real.dist_eq])
      linarith [(show 0 ≤ η * (μ.quantile u - q₀) ^ 2 + M * (u - p₀) ^ 2 by positivity)]
    · push Not at hu_close
      have hsq_ge : δ ^ 2 ≤ (u - p₀) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ hδ.le hu_close 2
      have hamgm : |μ.quantile u - q₀| ≤ η * (μ.quantile u - q₀) ^ 2 + (4 * η)⁻¹ := by
        have h1 : 4 * η * |μ.quantile u - q₀| ≤ 4 * η ^ 2 * (μ.quantile u - q₀) ^ 2 + 1 := by
          nlinarith [sq_nonneg (2 * η * |μ.quantile u - q₀| - 1), sq_abs (μ.quantile u - q₀)]
        have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * η)
        have hlhs : 4 * η * |μ.quantile u - q₀| / (4 * η) = |μ.quantile u - q₀| := by
          field_simp [hη_pos.ne']
        have hrhs : (4 * η ^ 2 * (μ.quantile u - q₀) ^ 2 + 1) / (4 * η) =
            η * (μ.quantile u - q₀) ^ 2 + (4 * η)⁻¹ := by field_simp [hη_pos.ne']
        linarith
      have hM_ge : (4 * η)⁻¹ ≤ M * (u - p₀) ^ 2 := by
        dsimp [M]
        have := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ (4 * η * δ ^ 2)⁻¹)
        have heq : (4 * η * δ ^ 2)⁻¹ * δ ^ 2 = (4 * η)⁻¹ := by field_simp [hη_pos.ne', hδ.ne']
        linarith
      linarith
  have hdiff_le : |∫ u, μ.quantile u ∂ν - q₀| ≤ ∫ u, |μ.quantile u - q₀| ∂ν := by
    have hq_sub : Integrable (fun u ↦ μ.quantile u - q₀) ν := hq_int.sub (integrable_const q₀)
    have hsub : ∫ u, μ.quantile u ∂ν - q₀ = ∫ u, (μ.quantile u - q₀) ∂ν := by
      rw [integral_sub hq_int (integrable_const q₀), integral_const, probReal_univ, one_smul]
    rw [hsub, ← Real.norm_eq_abs]
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u ↦ μ.quantile u - q₀)
  have hi_mid : Integrable (fun u ↦ ε / 2 + η * (μ.quantile u - q₀) ^ 2) ν :=
    (integrable_const (ε / 2)).add (hsq_int.const_mul η)
  have hi_varM : Integrable (fun u ↦ M * (u - p₀) ^ 2) ν := hvar_int.const_mul M
  have hrhs_int : Integrable
      (fun u ↦ ε / 2 + η * (μ.quantile u - q₀) ^ 2 + M * (u - p₀) ^ 2) ν :=
    hi_mid.add hi_varM
  have hint_bound := hdiff_le.trans
    (integral_mono_ae (hq_int.sub (integrable_const q₀)).norm hrhs_int hae_pt)
  have hrhs_eval : ∫ u, (ε / 2 + η * (μ.quantile u - q₀) ^ 2 + M * (u - p₀) ^ 2) ∂ν =
      ε / 2 + η * ∫ u, (μ.quantile u - q₀) ^ 2 ∂ν + M * ∫ u, (u - p₀) ^ 2 ∂ν := by
    rw [integral_add hi_mid hi_varM,
      integral_add (integrable_const _) (hsq_int.const_mul η),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  have hterm2 : η * ∫ u, (μ.quantile u - q₀) ^ 2 ∂ν < ε / 4 := by
    calc η * ∫ u, (μ.quantile u - q₀) ^ 2 ∂ν < η * B :=
          mul_lt_mul_of_pos_left (by dsimp [B]; linarith) hη_pos
      _ = ε / 4 := by dsimp [η]; field_simp [hB_pos.ne']
  have hterm3 : M * ∫ u, (u - p₀) ^ 2 ∂ν < ε / 4 := by
    have hk_lt : ((a + b) * (k : ℝ))⁻¹ < ε / (4 * M) := by
      have h := hK₁ k hk1_ge
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    calc M * ∫ u, (u - p₀) ^ 2 ∂ν ≤ M * ((a + b) * (k : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hvar_le hM_pos.le
      _ < M * (ε / (4 * M)) := mul_lt_mul_of_pos_left hk_lt hM_pos
      _ = ε / 4 := by field_simp [hM_pos.ne']
  rw [Real.dist_eq]; linarith

private lemma tendsto_integral_empiricalQuantile_central {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P)
    (hmom : ∃ r : ℝ, 0 < r ∧ Integrable (fun x ↦ |x| ^ r) μ)
    (hcont : ContinuousAt μ.quantile ((a : ℝ) / ((a : ℝ) + (b : ℝ)))) :
    (∀ᶠ k : ℕ in atTop, Integrable
      (fun ω ↦ seqOrderStatistic (fun m ↦ X m ω) ((a + b) * k - 1) (a * k)) P) ∧
      Tendsto (fun k : ℕ ↦ ∫ ω, seqOrderStatistic (fun m ↦ X m ω) ((a + b) * k - 1) (a * k) ∂P)
        atTop (𝓝 (μ.quantile ((a : ℝ) / ((a : ℝ) + (b : ℝ))))) := by
  have ha_r : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast (α := ℝ).mpr ha
  have hb_r : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast (α := ℝ).mpr hb
  obtain ⟨hev_int, hlim⟩ := tendsto_integral_quantile_betaMeasure μ ha_r hb_r hmom hcont
  have hlaw_os : ∀ k ≥ 1,
      HasLaw (fun ω ↦ seqOrderStatistic (fun m ↦ X m ω) ((a + b) * k - 1) (a * k))
        ((betaMeasure ((a : ℝ) * k) ((b : ℝ) * k)).map μ.quantile) P := by
    intro k hk
    let n := (a + b) * k - 1
    have hak_pos : 0 < a * k := Nat.mul_pos (by omega) (by omega)
    have hak_le : a * k ≤ n := by
      have : a * k + b * k = (a + b) * k := by ring
      have : 1 ≤ b * k := Nat.mul_le_mul hb hk
      dsimp [n]; omega
    have hfun : (fun ω ↦ seqOrderStatistic (fun m ↦ X m ω) n (a * k)) =
        fun ω ↦ TauCeti.orderStatistic ⟨a * k - 1, by omega⟩ (fun i : Fin n ↦ X i ω) := by
      ext ω; exact seqOrderStatistic_of_mem _ ⟨hak_pos, hak_le⟩
    change HasLaw (fun ω ↦ seqOrderStatistic (fun m ↦ X m ω) n (a * k)) _ P
    rw [hfun]
    have hos := TauCeti.Probability.hasLaw_orderStatistic_iid_map_betaMeasure_quantile
      (hindep.precomp Fin.val_injective) (fun i : Fin n ↦ hlaw i) ⟨a * k - 1, by omega⟩
    have hp1 : (((⟨a * k - 1, by omega⟩ : Fin n) : ℕ) : ℝ) + 1 = (a : ℝ) * (k : ℝ) := by
      dsimp only; rw [Nat.cast_sub (by omega : 1 ≤ a * k), Nat.cast_mul, Nat.cast_one]; ring
    have habk : 1 ≤ (a + b) * k := le_trans hak_pos (Nat.mul_le_mul_right k (Nat.le_add_right a b))
    have hp2 : (n : ℝ) - (((⟨a * k - 1, by omega⟩ : Fin n) : ℕ) : ℝ) = (b : ℝ) * (k : ℝ) := by
      dsimp only [n]
      rw [Nat.cast_sub habk, Nat.cast_sub (by omega : 1 ≤ a * k)]; push_cast; ring
    rwa [hp1, hp2] at hos
  refine ⟨?_, ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1, hev_int] with k hk hint
    have hmap_int : Integrable id ((betaMeasure ((a : ℝ) * k) ((b : ℝ) * k)).map μ.quantile) :=
      (integrable_map_measure aestronglyMeasurable_id μ.measurable_quantile.aemeasurable).mpr hint
    have hP_map : Integrable id (P.map (fun ω ↦
        seqOrderStatistic (fun m ↦ X m ω) ((a + b) * k - 1) (a * k))) := by
      rwa [(hlaw_os k hk).map_eq]
    simpa using (integrable_map_measure aestronglyMeasurable_id
      (hlaw_os k hk).aemeasurable).mp hP_map
  · refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hev_int] with k hk _
    calc ∫ u, μ.quantile u ∂betaMeasure ((a : ℝ) * k) ((b : ℝ) * k)
        = ∫ x, x ∂((betaMeasure ((a : ℝ) * k) ((b : ℝ) * k)).map μ.quantile) :=
          (integral_map μ.measurable_quantile.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ x, x ∂(P.map (fun ω ↦
            seqOrderStatistic (fun m ↦ X m ω) ((a + b) * k - 1) (a * k))) := by
          rw [(hlaw_os k hk).map_eq]
      _ = ∫ ω, seqOrderStatistic (fun m ↦ X m ω) ((a + b) * k - 1) (a * k) ∂P :=
          integral_map (hlaw_os k hk).aemeasurable aestronglyMeasurable_id

private lemma central_grid_mem_Ioo {s : ℕ} (hs : 1 ≤ s) :
    1 / ((s : ℝ) + 1) ∈ Ioo (0 : ℝ) 1 ∧ (s : ℝ) / ((s : ℝ) + 1) ∈ Ioo (0 : ℝ) 1 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
  · rw [div_lt_one (by positivity)]; linarith [Nat.one_le_cast (α := ℝ).mpr hs]
  · rw [div_lt_one (by positivity)]; linarith

private lemma tendsto_integral_central_pair {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ} {c d : ℝ} (hs : 1 ≤ s) (hc_pos : 0 < c) (hd_pos : 0 < d)
    (hc : HasDerivAt (cdf μ) c (μ.quantile (1 / ((s : ℝ) + 1))))
    (hd : HasDerivAt (cdf μ) d (μ.quantile ((s : ℝ) / ((s : ℝ) + 1))))
    (hmom : ∃ r : ℝ, 0 < r ∧ Integrable (fun x ↦ |x| ^ r) μ)
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P) :
    (∀ᶠ k : ℕ in atTop,
      Integrable (fun ω ↦ empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1)
        (1 / ((s : ℝ) + 1))) P ∧
      Integrable (fun ω ↦ empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1)
        ((s : ℝ) / ((s : ℝ) + 1))) P) ∧
    Tendsto (fun k : ℕ ↦
      ∫ ω, empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)) ∂P)
      atTop (𝓝 (μ.quantile (1 / ((s : ℝ) + 1)))) ∧
    Tendsto (fun k : ℕ ↦
      ∫ ω, empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1) ((s : ℝ) / ((s : ℝ) + 1)) ∂P)
      atTop (𝓝 (μ.quantile ((s : ℝ) / ((s : ℝ) + 1)))) := by
  obtain ⟨⟨hu1_0, hu1_1⟩, ⟨hu2_0, hu2_1⟩⟩ := central_grid_mem_Ioo hs
  have hcont1 : ContinuousAt μ.quantile (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + (s : ℝ))) := by
    simpa [add_comm] using
      (hasDerivAt_quantile_of_hasDerivAt_cdf_local μ hu1_0 hu1_1 hc_pos hc).continuousAt
  have hcont2 : ContinuousAt μ.quantile ((s : ℝ) / ((s : ℝ) + ((1 : ℕ) : ℝ))) := by
    simpa using
      (hasDerivAt_quantile_of_hasDerivAt_cdf_local μ hu2_0 hu2_1 hd_pos hd).continuousAt
  obtain ⟨hint1, hlim1⟩ := tendsto_integral_empiricalQuantile_central (le_refl 1) hs
    hindep hlaw hmom hcont1
  obtain ⟨hint2, hlim2⟩ := tendsto_integral_empiricalQuantile_central hs (le_refl 1)
    hindep hlaw hmom hcont2
  have hlim1' : Tendsto
      (fun k : ℕ ↦ ∫ ω, seqOrderStatistic (fun m ↦ X m ω) ((1 + s) * k - 1) (1 * k) ∂P)
      atTop (𝓝 (μ.quantile (1 / ((s : ℝ) + 1)))) := by
    simpa [add_comm] using hlim1
  have hlim2' : Tendsto
      (fun k : ℕ ↦ ∫ ω, seqOrderStatistic (fun m ↦ X m ω) ((s + 1) * k - 1) (s * k) ∂P)
      atTop (𝓝 (μ.quantile ((s : ℝ) / ((s : ℝ) + 1)))) := by
    simpa using hlim2
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1, hint1, hint2] with k hk hi1 hi2
    rw [Nat.add_comm 1 s, Nat.one_mul] at hi1
    have heq1 : (fun ω ↦ empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1)
        (1 / ((s : ℝ) + 1))) =
        fun ω ↦ seqOrderStatistic (fun m ↦ X m ω) ((s + 1) * k - 1) k :=
      funext fun _ ↦ empiricalQuantile_lower_eq_seqOrderStatistic _ hk
    have heq2 : (fun ω ↦ empiricalQuantile (fun m ↦ X m ω) ((s + 1) * k - 1)
        ((s : ℝ) / ((s : ℝ) + 1))) =
        fun ω ↦ seqOrderStatistic (fun m ↦ X m ω) ((s + 1) * k - 1) (s * k) :=
      funext fun _ ↦ empiricalQuantile_upper_eq_seqOrderStatistic _ hk
    exact ⟨heq1 ▸ hi1, heq2 ▸ hi2⟩
  · refine hlim1'.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [Nat.add_comm 1 s, Nat.one_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦
      (empiricalQuantile_lower_eq_seqOrderStatistic _ hk).symm)
  · refine hlim2'.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact integral_congr_ae (ae_of_all _ fun _ ↦
      (empiricalQuantile_upper_eq_seqOrderStatistic _ hk).symm)

/-- Asymptotic unbiasedness of `empiricalLeftFence` along central sample sizes
`n = (s + 1) * k - 1` (`1 ≤ s`) under positive CDF derivatives at the two central quantiles and a
finite `r`-th absolute moment (`0 < r`). -/
theorem tendsto_integral_empiricalLeftFence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ} {c d : ℝ} (hs : 1 ≤ s) (hc_pos : 0 < c) (hd_pos : 0 < d)
    (hc : HasDerivAt (cdf μ) c (μ.quantile (1 / ((s : ℝ) + 1))))
    (hd : HasDerivAt (cdf μ) d (μ.quantile ((s : ℝ) / ((s : ℝ) + 1))))
    (hmom : ∃ r : ℝ, 0 < r ∧ Integrable (fun x ↦ |x| ^ r) μ)
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P) :
    Tendsto (fun k : ℕ ↦
      ∫ ω, empiricalLeftFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)) ∂P)
      atTop (𝓝 (leftFence μ (1 / ((s : ℝ) + 1)))) := by
  obtain ⟨hint, hlim1, hlim2⟩ :=
    tendsto_integral_central_pair hs hc_pos hd_pos hc hd hmom hindep hlaw
  rw [leftFence_inv_succ]
  refine ((hlim1.const_mul ((s : ℝ) + 1)).sub (hlim2.const_mul (s : ℝ))).congr' ?_
  filter_upwards [hint] with k ⟨hi1, hi2⟩
  simp_rw [empiricalLeftFence_inv_succ]
  rw [integral_sub (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]

/-- Asymptotic unbiasedness of `empiricalRightFence` along central sample sizes
`n = (s + 1) * k - 1` (`1 ≤ s`) under positive CDF derivatives at the two central quantiles and a
finite `r`-th absolute moment (`0 < r`). -/
theorem tendsto_integral_empiricalRightFence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ} {c d : ℝ} (hs : 1 ≤ s) (hc_pos : 0 < c) (hd_pos : 0 < d)
    (hc : HasDerivAt (cdf μ) c (μ.quantile (1 / ((s : ℝ) + 1))))
    (hd : HasDerivAt (cdf μ) d (μ.quantile ((s : ℝ) / ((s : ℝ) + 1))))
    (hmom : ∃ r : ℝ, 0 < r ∧ Integrable (fun x ↦ |x| ^ r) μ)
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P) :
    Tendsto (fun k : ℕ ↦
      ∫ ω, empiricalRightFence (fun m ↦ X m ω) ((s + 1) * k - 1) (1 / ((s : ℝ) + 1)) ∂P)
      atTop (𝓝 (rightFence μ (1 / ((s : ℝ) + 1)))) := by
  obtain ⟨hint, hlim1, hlim2⟩ :=
    tendsto_integral_central_pair hs hc_pos hd_pos hc hd hmom hindep hlaw
  rw [rightFence_inv_succ]
  refine ((hlim2.const_mul ((s : ℝ) + 1)).sub (hlim1.const_mul (s : ℝ))).congr' ?_
  filter_upwards [hint] with k ⟨hi1, hi2⟩
  simp_rw [empiricalRightFence_inv_succ]
  rw [integral_sub (hi2.const_mul _) (hi1.const_mul _), integral_const_mul, integral_const_mul]

end AsymptoticUnbiasedness

/-! ### Strong Consistency of Sample $p$-Outside Value Relative Frequencies -/

section OutsideFrequencyConsistency

private lemma leftOutsideCount_div_bounds (x : ℕ → ℝ) (p : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    prefixEmpiricalCdf x n (empiricalLeftFence x n p - δ) ≤
        (leftOutsideCount x p n : ℝ) / (n : ℝ) ∧
      (leftOutsideCount x p n : ℝ) / (n : ℝ) ≤
        prefixEmpiricalCdf x n (empiricalLeftFence x n p) := by
  have hn_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  rw [leftOutsideCount_cast_eq_sum, div_eq_inv_mul, prefixEmpiricalCdf_apply,
    prefixEmpiricalCdf_apply]
  refine ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hn_nn,
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hn_nn⟩
  · split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by linarith : x j < empiricalLeftFence x n p) h2
    · positivity
    · exact le_rfl
  · split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1.le h2
    · positivity
    · exact le_rfl

/-- Strong consistency of the sample relative frequency of left $p$-outside values along
`n = (s + 1) * k - 1` at `p = 1 / (s + 1)` when `cdf μ` is continuous and has positive derivatives
at the two central quantiles. -/
theorem tendsto_leftOutsideCount_div_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ} {c d : ℝ} (hs : 1 ≤ s) (hcont : Continuous (cdf μ))
    (hc_pos : 0 < c) (hd_pos : 0 < d)
    (hc : HasDerivAt (cdf μ) c (μ.quantile (1 / ((s : ℝ) + 1))))
    (hd : HasDerivAt (cdf μ) d (μ.quantile ((s : ℝ) / ((s : ℝ) + 1))))
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦ (leftOutsideCount (fun m ↦ X m ω) (1 / ((s : ℝ) + 1)) ((s + 1) * k - 1) : ℝ) /
        (((s + 1) * k - 1 : ℕ) : ℝ))
      atTop (𝓝 (leftOutsideProb μ (1 / ((s : ℝ) + 1)))) := by
  obtain ⟨⟨hu1_0, hu1_1⟩, ⟨hu2_0, hu2_1⟩⟩ := central_grid_mem_Ioo hs
  have hq₁ := upperQuantile_eq_quantile_of_hasDerivAt_cdf μ hu1_0 hu1_1 hc_pos hc
  have hq₂ := upperQuantile_eq_quantile_of_hasDerivAt_cdf μ hu2_0 hu2_1 hd_pos hd
  set p := 1 / ((s : ℝ) + 1)
  set L := leftFence μ p
  rw [leftOutsideProb_eq_cdf_of_continuous_cdf μ hcont p]
  filter_upwards [tendsto_sSup_abs_prefixEmpiricalCdf_sub_cdf_ae hindep hlaw
      (tendsto_sampleSize_atTop hs),
      tendsto_empiricalLeftFence_ae hs hindep hlaw hq₁ hq₂] with ω hks hL
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hcont_L⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := L)) (ε / 2)
    (half_pos hε)
  let δ := δ₀ / 2
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hL δ (half_pos hδ₀)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hks (ε / 2) (half_pos hε)
  refine ⟨max 1 (max K₁ K₂), fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  set nk := (s + 1) * k - 1
  have hnk_pos : 0 < nk := by
    have : 2 ≤ (s + 1) * k := Nat.mul_le_mul (by omega : 2 ≤ s + 1) hk1
    omega
  set Lk := empiricalLeftFence (fun m ↦ X m ω) nk p
  have hLk_dist : |Lk - L| < δ := by
    have h := hK₁ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
    rwa [Real.dist_eq] at h
  have hks_lt : sSup (Set.range fun t : ℝ ↦
      |prefixEmpiricalCdf (fun m ↦ X m ω) nk t - cdf μ t|) < ε / 2 := by
    have h := hK₂ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  obtain ⟨hlow, hhigh⟩ := leftOutsideCount_div_bounds (fun m ↦ X m ω) p nk (half_pos hδ₀)
  have he1 := (le_ciSup (bddAbove_range_abs_prefixEmpiricalCdf_sub_cdf _ hnk_pos μ) Lk).trans_lt
    hks_lt
  have he2 := (le_ciSup (bddAbove_range_abs_prefixEmpiricalCdf_sub_cdf _ hnk_pos μ)
    (Lk - δ)).trans_lt hks_lt
  have hc1 : |cdf μ Lk - cdf μ L| < ε / 2 := by
    simpa [Real.dist_eq] using hcont_L (by rw [Real.dist_eq]; dsimp only [δ] at hLk_dist; linarith)
  have hc2 : |cdf μ (Lk - δ) - cdf μ L| < ε / 2 := by
    have hd2 : dist (Lk - δ) L < δ₀ := by
      rw [Real.dist_eq, abs_lt]
      have hbd := abs_lt.mp hLk_dist
      dsimp only [δ] at hbd ⊢; exact ⟨by linarith, by linarith⟩
    simpa [Real.dist_eq] using hcont_L hd2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp he2).1, (abs_lt.mp hc2).1],
    by linarith [(abs_lt.mp he1).2, (abs_lt.mp hc1).2]⟩

/-- Strong consistency of the sample relative frequency of right $p$-outside values along
`n = (s + 1) * k - 1` at `p = 1 / (s + 1)` when `cdf μ` is continuous and has positive derivatives
at the two central quantiles. -/
theorem tendsto_rightOutsideCount_div_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ} {c d : ℝ} (hs : 1 ≤ s) (hcont : Continuous (cdf μ))
    (hc_pos : 0 < c) (hd_pos : 0 < d)
    (hc : HasDerivAt (cdf μ) c (μ.quantile (1 / ((s : ℝ) + 1))))
    (hd : HasDerivAt (cdf μ) d (μ.quantile ((s : ℝ) / ((s : ℝ) + 1))))
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦ (rightOutsideCount (fun m ↦ X m ω) (1 / ((s : ℝ) + 1)) ((s + 1) * k - 1) : ℝ) /
        (((s + 1) * k - 1 : ℕ) : ℝ))
      atTop (𝓝 (rightOutsideProb μ (1 / ((s : ℝ) + 1)))) := by
  obtain ⟨⟨hu1_0, hu1_1⟩, ⟨hu2_0, hu2_1⟩⟩ := central_grid_mem_Ioo hs
  have hq₁ := upperQuantile_eq_quantile_of_hasDerivAt_cdf μ hu1_0 hu1_1 hc_pos hc
  have hq₂ := upperQuantile_eq_quantile_of_hasDerivAt_cdf μ hu2_0 hu2_1 hd_pos hd
  set p := 1 / ((s : ℝ) + 1)
  set R := rightFence μ p
  rw [rightOutsideProb_eq_one_sub_cdf μ p]
  filter_upwards [tendsto_sSup_abs_prefixEmpiricalCdf_sub_cdf_ae hindep hlaw
      (tendsto_sampleSize_atTop hs),
      tendsto_empiricalRightFence_ae hs hindep hlaw hq₁ hq₂] with ω hks hR
  have hcdf_R : Tendsto (fun k : ℕ ↦
      cdf μ (empiricalRightFence (fun m ↦ X m ω) ((s + 1) * k - 1) p)) atTop (𝓝 (cdf μ R)) :=
    hcont.continuousAt.tendsto.comp hR
  have hdiff : Tendsto (fun k : ℕ ↦
      prefixEmpiricalCdf (fun m ↦ X m ω) ((s + 1) * k - 1)
          (empiricalRightFence (fun m ↦ X m ω) ((s + 1) * k - 1) p) -
        cdf μ (empiricalRightFence (fun m ↦ X m ω) ((s + 1) * k - 1) p)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hks
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hnk_pos : 0 < (s + 1) * k - 1 := by
      have : 2 ≤ (s + 1) * k := Nat.mul_le_mul (by omega : 2 ≤ s + 1) hk
      omega
    rw [Real.norm_eq_abs]
    exact le_ciSup (bddAbove_range_abs_prefixEmpiricalCdf_sub_cdf _ hnk_pos μ) _
  have hemp : Tendsto (fun k : ℕ ↦
      prefixEmpiricalCdf (fun m ↦ X m ω) ((s + 1) * k - 1)
        (empiricalRightFence (fun m ↦ X m ω) ((s + 1) * k - 1) p)) atTop (𝓝 (cdf μ R)) := by
    simpa using hdiff.add hcdf_R
  refine (tendsto_const_nhds.sub hemp).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hnk_pos : 0 < (s + 1) * k - 1 := by
    have : 2 ≤ (s + 1) * k := Nat.mul_le_mul (by omega : 2 ≤ s + 1) hk
    omega
  exact (rightOutsideCount_div_eq_one_sub_prefixEmpiricalCdf _ p hnk_pos).symm

end OutsideFrequencyConsistency

end Papers.arxiv_1902_03810

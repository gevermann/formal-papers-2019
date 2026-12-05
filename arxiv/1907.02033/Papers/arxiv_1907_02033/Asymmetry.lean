module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hohmann, "Large Deviations of the
   Estimated Cumulative Hazard Rate", arXiv:1907.02033 (v1), https://arxiv.org/abs/1907.02033v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_02033.RateFunctions

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Asymmetry of the Centered Rate Function and the Exponential Example

Power-series expansion, strict directional asymmetry, symmetry defect series, second-order
truncation remainder bounds for the centered cumulative-hazard rate function $J_p(z)$, and the
two-parameter contour example $I(y, t)$ for the exponential distribution with mean
$1 / \lambda = 2$.

## Main declarations

- `Papers.arxiv_1907_02033.hasSum_one_sub_mul_log_one_sub`: power series expansion
  $(1 - x)\ln(1 - x) = -x + \sum_{k=0}^\infty \frac{x^{k+2}}{(k+2)^2 - (k+2)}$ for
  $\lvert x \rvert < 1$.
- `Papers.arxiv_1907_02033.hasSum_centeredCumHazardRateFun`,
  `Papers.arxiv_1907_02033.centeredCumHazardRateFun_eq_tsum`: series expansion of $J_p(z)$ for
  $p \in (0, 1)$ and $p e^{-z} < 1$.
- `Papers.arxiv_1907_02033.centeredCumHazardRateFun_lt_neg`,
  `Papers.arxiv_1907_02033.centeredCumHazardRateFun_ne_neg`: strict asymmetry
  $J_p(z) < J_p(-z)$ for $p \in (0, 1)$ and $z \in (0, -\ln p)$, showing slower convergence
  from above the true cumulative hazard than from below.
- `Papers.arxiv_1907_02033.hasSum_symmetryDefect`,
  `Papers.arxiv_1907_02033.sub_centeredCumHazardRateFun_eq_tsum`,
  `Papers.arxiv_1907_02033.abs_sub_centeredCumHazardRateFun_eq_tsum`: exact hyperbolic series
  representation of the symmetry defect $\lvert J_p(-z) - J_p(z) \rvert$.
- `Papers.arxiv_1907_02033.symmetryDefectSecondOrderApprox`,
  `Papers.arxiv_1907_02033.symmetryDefect_sub_secondOrderApprox_bounds`: second-order
  approximation to $\lvert J_p(-z) - J_p(z) \rvert$ and sharp geometric remainder bounds.
- `Papers.arxiv_1907_02033.cumHazardFun_expMeasure_half`,
  `Papers.arxiv_1907_02033.twoParamCumHazardRateFun_expMeasure_half`,
  `Papers.arxiv_1907_02033.twoParamCumHazardRateFun_eq_expMeasure_half`,
  `Papers.arxiv_1907_02033.twoParamCumHazardRateFun_expMeasure_half_asymmetry`: closed-form
  formulas, universal tail-probability time reparametrization, and directional asymmetry for the
  exponential distribution with mean $1 / \lambda = 2$.

## Source correspondence

Formalizes Section 4.2 and Section 5 (, including
the caption remarks of ) of Niklas Hohmann, "Large Deviations of the Estimated
Cumulative Hazard Rate", `arXiv:1907.02033v1`:
- Equation (14): `hasSum_one_sub_mul_log_one_sub`,
  `one_sub_mul_log_one_sub_eq_tsum`.
- Equation (15): `hasSum_centeredCumHazardRateFun`,
  `centeredCumHazardRateFun_eq_tsum`.
- Strict asymmetry $J_p(z) < J_p(-z)$: `centeredCumHazardRateFun_lt_neg`,
  `centeredCumHazardRateFun_ne_neg`.
- Equations (16)-(18): `hasSum_symmetryDefect`, `sub_centeredCumHazardRateFun_eq_tsum`,
  `abs_sub_centeredCumHazardRateFun_eq_tsum`.
- Equation (19): `symmetryDefectSecondOrderApprox`, `symmetryDefect_sub_secondOrderApprox_bounds`.
- Equations (20)-(21) and Fig. 2 caption: `cumHazardFun_expMeasure_half`,
  `twoParamCumHazardRateFun_expMeasure_half`, `twoParamCumHazardRateFun_eq_expMeasure_half`,
  `twoParamCumHazardRateFun_expMeasure_half_asymmetry`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology

namespace Papers.arxiv_1907_02033

/-! ### Power-series expansions for $(1 - x)\ln(1 - x)$ and $J_p(z)$ -/

/-- Power-series identity
$(1 - x)\ln(1 - x) + x = \sum_{k=0}^\infty \frac{x^{k+2}}{(k+2)^2 - (k+2)}$ for $|x| < 1$. -/
theorem hasSum_one_sub_mul_log_one_sub {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ x ^ (k + 2) / (((k + 2 : ℝ)) ^ 2 - (k + 2 : ℝ)))
      ((1 - x) * Real.log (1 - x) + x) := by
  have hshift1 : HasSum (fun k : ℕ ↦ x ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - x)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one hx
  have hshift1' : HasSum (fun k : ℕ ↦ x ^ (k + 1) / ((k : ℝ) + 1))
      ((-Real.log (1 - x) - x) + ∑ i ∈ Finset.range 1, x ^ (i + 1) / ((i : ℝ) + 1)) := by
    simpa [Finset.sum_range_one] using hshift1
  have hshift2 :
      HasSum (fun k : ℕ ↦ x ^ (k + 1 + 1) / (((k + 1 : ℕ) : ℝ) + 1))
        (-Real.log (1 - x) - x) :=
    (hasSum_nat_add_iff 1).mpr hshift1'
  have hdiff := (hshift1.mul_left x).sub hshift2
  have hlim : x * (-Real.log (1 - x)) - (-Real.log (1 - x) - x) =
      (1 - x) * Real.log (1 - x) + x := by ring
  rw [hlim] at hdiff
  refine hdiff.congr_fun fun k ↦ ?_
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk2_eq : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
  refine Eq.symm ?_
  calc
    x * (x ^ (k + 1) / ((k : ℝ) + 1)) - x ^ (k + 1 + 1) / (((k + 1 : ℕ) : ℝ) + 1) =
        x ^ (k + 2) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
      rw [hk2_eq, pow_succ' x (k + 1)]
      ring
    _ = x ^ (k + 2) / (((k + 2 : ℝ)) ^ 2 - (k + 2 : ℝ)) := by
      have hfrac : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
          1 / (((k + 2 : ℝ)) ^ 2 - (k + 2 : ℝ)) := by
        rw [div_sub_div _ _ hk1 hk2]
        congr 1 <;> ring
      rw [hfrac, mul_one_div]

/-- `tsum` form of `(1 - x) * Real.log (1 - x)` for `|x| < 1`. -/
theorem one_sub_mul_log_one_sub_eq_tsum {x : ℝ} (hx : |x| < 1) :
    (1 - x) * Real.log (1 - x) =
      -x + ∑' k : ℕ, x ^ (k + 2) / (((k + 2 : ℝ)) ^ 2 - (k + 2 : ℝ)) := by
  linarith [(hasSum_one_sub_mul_log_one_sub hx).tsum_eq]

private lemma centeredCumHazardRateFun_series_limit {p z : ℝ} (hp1 : p < 1)
    (hxz : p * Real.exp (-z) < 1) :
    (1 - p * Real.exp (-z)) * Real.log (1 - p * Real.exp (-z)) + p * Real.exp (-z) =
      centeredCumHazardRateFun p z + Real.log (1 - p) -
        p * Real.exp (-z) * (-z + Real.log ((1 - p) / Real.exp 1)) := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1x_pos : 0 < 1 - p * Real.exp (-z) := sub_pos.mpr hxz
  rw [centeredCumHazardRateFun_def, Real.log_div h1x_pos.ne' hp1_pos.ne',
    Real.log_div hp1_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- `HasSum` expansion of the centered rate function $J_p(z)$ for $p \in (0, 1)$ and
$p e^{-z} < 1$. -/
theorem hasSum_centeredCumHazardRateFun {p z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hxz : p * Real.exp (-z) < 1) :
    HasSum (fun k : ℕ ↦ (p * Real.exp (-z)) ^ (k + 1) / (((k + 2 : ℝ)) ^ 2 - (k + 2 : ℝ)))
      ((centeredCumHazardRateFun p z + Real.log (1 - p)) / (p * Real.exp (-z)) + z -
        Real.log ((1 - p) / Real.exp 1)) := by
  set x : ℝ := p * Real.exp (-z)
  have hx0 : 0 < x := mul_pos hp0 (Real.exp_pos (-z))
  have hsum := (hasSum_one_sub_mul_log_one_sub (abs_of_pos hx0 ▸ hxz)).mul_left x⁻¹
  have hlim :
      x⁻¹ * ((1 - x) * Real.log (1 - x) + x) =
        (centeredCumHazardRateFun p z + Real.log (1 - p)) / x + z -
          Real.log ((1 - p) / Real.exp 1) := by
    rw [centeredCumHazardRateFun_series_limit hp1 hxz]
    field_simp [hx0.ne']
    ring
  rw [hlim] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [pow_succ' x (k + 1)]
  field_simp [hx0.ne']

/-- Power-series representation of $J_p(z)$ for $p \in (0, 1)$ and $p e^{-z} < 1$. -/
theorem centeredCumHazardRateFun_eq_tsum {p z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hxz : p * Real.exp (-z) < 1) :
    centeredCumHazardRateFun p z =
      p * Real.exp (-z) *
          (-z + Real.log ((1 - p) / Real.exp 1) +
            ∑' k : ℕ, (p * Real.exp (-z)) ^ (k + 1) / (((k + 2 : ℝ)) ^ 2 - (k + 2 : ℝ))) -
        Real.log (1 - p) := by
  have hx0 : (p * Real.exp (-z)) ≠ 0 := (mul_pos hp0 (Real.exp_pos (-z))).ne'
  have htsum := (hasSum_centeredCumHazardRateFun hp0 hp1 hxz).tsum_eq
  have hmul :
      p * Real.exp (-z) *
          ∑' k : ℕ, (p * Real.exp (-z)) ^ (k + 1) / (((k + 2 : ℝ)) ^ 2 - (k + 2 : ℝ)) =
        centeredCumHazardRateFun p z + Real.log (1 - p) -
          p * Real.exp (-z) * (-z + Real.log ((1 - p) / Real.exp 1)) := by
    rw [htsum]
    field_simp [hx0]
    ring
  linarith

/-! ### Strict asymmetry $J_p(z) < J_p(-z)$ for $z \in (0, -\ln p)$ -/

private lemma p_mul_exp_lt_one_of_lt_neg_log {p z : ℝ} (hp0 : 0 < p) (hz : z < -Real.log p) :
    p * Real.exp z < 1 := by
  have hexp : Real.exp z < p⁻¹ := by
    calc
      Real.exp z < Real.exp (-Real.log p) := Real.exp_lt_exp.mpr hz
      _ = p⁻¹ := by rw [Real.exp_neg, Real.exp_log hp0]
  calc
    p * Real.exp z < p * p⁻¹ := mul_lt_mul_of_pos_left hexp hp0
    _ = 1 := mul_inv_cancel₀ hp0.ne'

private lemma p_mul_exp_neg_lt_one_of_pos {p z : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hz0 : 0 < z) :
    p * Real.exp (-z) < 1 := by
  calc
    p * Real.exp (-z) < p * 1 :=
      mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz0)) hp0
    _ < 1 := by linarith

private lemma hasDerivAt_centeredCumHazardRateFun {p w : ℝ} (hp1 : p < 1)
    (hxw : p * Real.exp (-w) < 1) :
    HasDerivAt (fun u ↦ centeredCumHazardRateFun p u)
      (p * Real.exp (-w) * (w + Real.log ((1 - p * Real.exp (-w)) / (1 - p)))) w := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1x_pos : 0 < 1 - p * Real.exp (-w) := sub_pos.mpr hxw
  have h_eq : (fun u ↦ centeredCumHazardRateFun p u) =
      fun u ↦ -u * p * Real.exp (-u) +
        (1 - p * Real.exp (-u)) * Real.log ((1 - p * Real.exp (-u)) / (1 - p)) := by
    ext u; exact centeredCumHazardRateFun_def p u
  rw [h_eq]
  have hd_exp : HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-w)) w :=
    ((Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun u ↦ -u * p * Real.exp (-u))
      ((-1 * p) * Real.exp (-w) + (-w * p) * (-Real.exp (-w))) w :=
    ((hasDerivAt_neg w).mul_const p).mul hd_exp
  have hd_inner : HasDerivAt (fun u ↦ (1 - p * Real.exp (-u)) / (1 - p))
      ((0 - p * (-Real.exp (-w))) / (1 - p)) w :=
    ((hasDerivAt_const w 1).sub (hd_exp.const_mul p)).div_const (1 - p)
  have hd_log : HasDerivAt (fun u ↦ Real.log ((1 - p * Real.exp (-u)) / (1 - p)))
      (((0 - p * (-Real.exp (-w))) / (1 - p)) / ((1 - p * Real.exp (-w)) / (1 - p))) w :=
    hd_inner.log (div_pos h1x_pos hp1_pos).ne'
  have hd2 : HasDerivAt
      (fun u ↦ (1 - p * Real.exp (-u)) * Real.log ((1 - p * Real.exp (-u)) / (1 - p)))
      ((0 - p * (-Real.exp (-w))) * Real.log ((1 - p * Real.exp (-w)) / (1 - p)) +
        (1 - p * Real.exp (-w)) *
          (((0 - p * (-Real.exp (-w))) / (1 - p)) / ((1 - p * Real.exp (-w)) / (1 - p)))) w :=
    ((hasDerivAt_const w 1).sub (hd_exp.const_mul p)).mul hd_log
  refine (hd1.add hd2).congr_deriv ?_
  field_simp [hp1_pos.ne', h1x_pos.ne']
  ring

private lemma deriv_symmetryDefect_pos {p z : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hz0 : 0 < z)
    (hz : z < -Real.log p) :
    0 < -p * Real.exp z * (-z + Real.log ((1 - p * Real.exp z) / (1 - p))) -
      p * Real.exp (-z) * (z + Real.log ((1 - p * Real.exp (-z)) / (1 - p))) := by
  have hp_lt_exp : p < Real.exp (-z) := by
    have h3 : p * Real.exp z < 1 := p_mul_exp_lt_one_of_lt_neg_log hp0 hz
    calc
      p = (p * Real.exp z) * Real.exp (-z) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ < 1 * Real.exp (-z) := mul_lt_mul_of_pos_right h3 (Real.exp_pos (-z))
      _ = Real.exp (-z) := one_mul _
  let φ : ℝ → ℝ := fun q ↦
    z * (Real.exp z - Real.exp (-z)) -
      Real.exp z * Real.log ((1 - q * Real.exp z) / (1 - q)) -
      Real.exp (-z) * Real.log ((1 - q * Real.exp (-z)) / (1 - q))
  have h_factor :
      -p * Real.exp z * (-z + Real.log ((1 - p * Real.exp z) / (1 - p))) -
        p * Real.exp (-z) * (z + Real.log ((1 - p * Real.exp (-z)) / (1 - p))) =
      p * φ p := by
    dsimp only [φ]
    ring
  rw [h_factor]
  refine mul_pos hp0 ?_
  have hφ0 : φ 0 = z * (Real.exp z - Real.exp (-z)) := by simp [φ]
  have hφ0_pos : 0 < φ 0 := by
    rw [hφ0]
    exact mul_pos hz0 (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  have h_deriv : ∀ q ∈ Ioo (0 : ℝ) p,
      HasDerivAt φ
        (Real.exp z * (Real.exp z - 1) / ((1 - q) * (1 - q * Real.exp z)) -
          Real.exp (-z) * (1 - Real.exp (-z)) / ((1 - q) * (1 - q * Real.exp (-z)))) q := by
    intro q hq
    have hq1 : 0 < 1 - q := by linarith [hq.2]
    have hqz1 : 0 < 1 - q * Real.exp z := by
      have : q * Real.exp z < Real.exp (-z) * Real.exp z :=
        mul_lt_mul_of_pos_right (hq.2.trans hp_lt_exp) (Real.exp_pos z)
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      linarith
    have hqz2 : 0 < 1 - q * Real.exp (-z) := by
      have : q * Real.exp (-z) < 1 * 1 :=
        mul_lt_mul'' (hq.2.trans hp1) (Real.exp_lt_one_iff.mpr (by linarith)) hq.1.le
          (Real.exp_pos (-z)).le
      linarith
    have hd_a : HasDerivAt (fun u ↦ (1 - u * Real.exp z) / (1 - u))
        (((0 - 1 * Real.exp z) * (1 - q) - (1 - q * Real.exp z) * (0 - 1)) / (1 - q) ^ 2) q :=
      ((hasDerivAt_const q 1).sub ((hasDerivAt_id q).mul_const (Real.exp z))).div
        ((hasDerivAt_const q 1).sub (hasDerivAt_id q)) hq1.ne'
    have hd_b : HasDerivAt (fun u ↦ (1 - u * Real.exp (-z)) / (1 - u))
        (((0 - 1 * Real.exp (-z)) * (1 - q) - (1 - q * Real.exp (-z)) * (0 - 1)) / (1 - q) ^ 2)
        q :=
      ((hasDerivAt_const q 1).sub ((hasDerivAt_id q).mul_const (Real.exp (-z)))).div
        ((hasDerivAt_const q 1).sub (hasDerivAt_id q)) hq1.ne'
    have hd_la := hd_a.log (div_pos hqz1 hq1).ne'
    have hd_lb := hd_b.log (div_pos hqz2 hq1).ne'
    refine (((hasDerivAt_const q (z * (Real.exp z - Real.exp (-z)))).sub
      (hd_la.const_mul (Real.exp z))).sub (hd_lb.const_mul (Real.exp (-z)))).congr_deriv ?_
    have hdiv1 : ((1 - q * Real.exp z) / (1 - q)) ≠ 0 := (div_pos hqz1 hq1).ne'
    have hdiv2 : ((1 - q * Real.exp (-z)) / (1 - q)) ≠ 0 := (div_pos hqz2 hq1).ne'
    field_simp [hq1.ne', hqz1.ne', hqz2.ne', hdiv1, hdiv2]
    ring
  have h_cont : ContinuousOn φ (Icc 0 p) := by
    intro q hq
    have hq1 : 0 < 1 - q := by linarith [hq.2]
    have hqz1 : 0 < 1 - q * Real.exp z := by
      have : q * Real.exp z < Real.exp (-z) * Real.exp z :=
        mul_lt_mul_of_pos_right (hq.2.trans_lt hp_lt_exp) (Real.exp_pos z)
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      linarith
    have hqz2 : 0 < 1 - q * Real.exp (-z) := by
      have hlt : q * Real.exp (-z) < 1 := by
        calc
          q * Real.exp (-z) ≤ p * Real.exp (-z) :=
            mul_le_mul_of_nonneg_right hq.2 (Real.exp_pos (-z)).le
          _ < 1 := p_mul_exp_neg_lt_one_of_pos hp0 hp1 hz0
      linarith
    refine (((continuousAt_const).sub ((continuousAt_const).mul
      (((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div
        (continuousAt_const.sub continuousAt_id) hq1.ne').log
        (div_pos hqz1 hq1).ne'))).sub ((continuousAt_const).mul
      (((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div
        (continuousAt_const.sub continuousAt_id) hq1.ne').log
        (div_pos hqz2 hq1).ne'))).continuousWithinAt
  have h_mono : StrictMonoOn φ (Icc 0 p) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 p) h_cont fun q hq ↦ ?_
    rw [interior_Icc] at hq
    rw [(h_deriv q hq).deriv]
    have hq1 : 0 < 1 - q := by linarith [hq.2]
    have hqz1 : 0 < 1 - q * Real.exp z := by
      have : q * Real.exp z < Real.exp (-z) * Real.exp z :=
        mul_lt_mul_of_pos_right (hq.2.trans hp_lt_exp) (Real.exp_pos z)
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      linarith
    have hqz2 : 0 < 1 - q * Real.exp (-z) := by
      have : q * Real.exp (-z) < 1 * 1 :=
        mul_lt_mul'' (hq.2.trans hp1) (Real.exp_lt_one_iff.mpr (by linarith)) hq.1.le
          (Real.exp_pos (-z)).le
      linarith
    have hez_gt1 : 1 < Real.exp z := Real.one_lt_exp_iff.mpr hz0
    have hez_neg_lt1 : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz0)
    have hsub_lt : 1 - Real.exp (-z) < Real.exp z - 1 := by
      have hpos_ez : 0 < Real.exp z := Real.exp_pos z
      have hsq : 0 < (Real.exp z - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hez_gt1)
      rw [Real.exp_neg]
      refine sub_pos.mp ?_
      have hdiff_eq :
          (Real.exp z - 1) - (1 - (Real.exp z)⁻¹) = (Real.exp z - 1) ^ 2 / Real.exp z := by
        field_simp [hpos_ez.ne']
      rw [hdiff_eq]
      exact div_pos hsq hpos_ez
    have hnum_lt : Real.exp (-z) * (1 - Real.exp (-z)) < Real.exp z * (Real.exp z - 1) :=
      mul_lt_mul'' (Real.exp_lt_exp.mpr (by linarith)) hsub_lt
        (Real.exp_pos (-z)).le (by linarith)
    have hden_lt : (1 - q) * (1 - q * Real.exp z) < (1 - q) * (1 - q * Real.exp (-z)) :=
      mul_lt_mul_of_pos_left
        (sub_lt_sub_left (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hq.1) 1) hq1
    exact sub_pos.mpr (div_lt_div₀ hnum_lt hden_lt.le
      (mul_nonneg (by linarith) (by linarith)) (mul_pos hq1 hqz1))
  exact hφ0_pos.trans (h_mono ⟨le_rfl, hp0.le⟩ ⟨hp0.le, le_rfl⟩ hp0)

/-- Strict asymmetry of the centered cumulative-hazard rate function: for $p \in (0, 1)$ and
$z \in (0, -\ln p)$, $J_p(z) < J_p(-z)$, so convergence is strictly slower from above the true
cumulative hazard than from below at equal distance $z$. -/
theorem centeredCumHazardRateFun_lt_neg {p z : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hz0 : 0 < z)
    (hz : z < -Real.log p) :
    centeredCumHazardRateFun p z < centeredCumHazardRateFun p (-z) := by
  let f : ℝ → ℝ := fun u ↦ centeredCumHazardRateFun p (-u) - centeredCumHazardRateFun p u
  have hf0 : f 0 = 0 := by simp [f]
  have hp_lt_exp : ∀ u ∈ Icc (0 : ℝ) z, p * Real.exp u < 1 :=
    fun u hu ↦ p_mul_exp_lt_one_of_lt_neg_log hp0 (hu.2.trans_lt hz)
  have hp_lt_exp_neg : ∀ u ∈ Icc (0 : ℝ) z, p * Real.exp (-u) < 1 := by
    intro u hu
    calc
      p * Real.exp (-u) ≤ p * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1)) hp0.le
      _ < 1 := by linarith
  have h_deriv : ∀ u ∈ Icc (0 : ℝ) z,
      HasDerivAt f
        (-p * Real.exp u * (-u + Real.log ((1 - p * Real.exp u) / (1 - p))) -
          p * Real.exp (-u) * (u + Real.log ((1 - p * Real.exp (-u)) / (1 - p)))) u := by
    intro u hu
    have h1 := (hasDerivAt_centeredCumHazardRateFun hp1 (by simpa using hp_lt_exp u hu)).comp
      u (hasDerivAt_neg u)
    have h2 := hasDerivAt_centeredCumHazardRateFun hp1 (hp_lt_exp_neg u hu)
    refine (h1.sub h2).congr_deriv ?_
    simp only [neg_neg]
    ring
  have h_mono : StrictMonoOn f (Icc 0 z) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 z)
      (fun u hu ↦ (h_deriv u hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(h_deriv u ⟨hu.1.le, hu.2.le⟩).deriv]
    exact deriv_symmetryDefect_pos hp0 hp1 hu.1 (hu.2.trans hz)
  have hpos : 0 < f z := hf0 ▸ h_mono ⟨le_rfl, hz0.le⟩ ⟨hz0.le, le_rfl⟩ hz0
  dsimp only [f] at hpos
  linarith

/-- Non-symmetry of the centered cumulative-hazard rate function: $J_p(-z) \neq J_p(z)$ for
$p \in (0, 1)$ and $z \in (0, -\ln p)$. -/
theorem centeredCumHazardRateFun_ne_neg {p z : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hz0 : 0 < z)
    (hz : z < -Real.log p) :
    centeredCumHazardRateFun p (-z) ≠ centeredCumHazardRateFun p z :=
  (centeredCumHazardRateFun_lt_neg hp0 hp1 hz0 hz).ne'

/-! ### Symmetry defect series and second-order approximation -/

/-- `HasSum` series expansion of the signed symmetry defect $J_p(-z) - J_p(z)$ for $p \in (0, 1)$
and $z \in (0, -\ln p)$. -/
theorem hasSum_symmetryDefect {p z : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hz0 : 0 < z)
    (hz : z < -Real.log p) :
    HasSum
      (fun k : ℕ ↦
        2 * p ^ (k + 2) * Real.sinh ((k + 2 : ℝ) * z) / (((k + 2 : ℝ)) ^ 2 - (k + 2 : ℝ)))
      (centeredCumHazardRateFun p (-z) - centeredCumHazardRateFun p z -
        (2 * z * p * Real.cosh z + 2 * p * Real.log ((1 - p) / Real.exp 1) * Real.sinh z)) := by
  have hxm : p * Real.exp z < 1 := p_mul_exp_lt_one_of_lt_neg_log hp0 hz
  have hxp : p * Real.exp (-z) < 1 := p_mul_exp_neg_lt_one_of_pos hp0 hp1 hz0
  have hsum_m := hasSum_one_sub_mul_log_one_sub
    (abs_of_pos (mul_pos hp0 (Real.exp_pos z)) ▸ hxm)
  have hsum_p := hasSum_one_sub_mul_log_one_sub
    (abs_of_pos (mul_pos hp0 (Real.exp_pos (-z))) ▸ hxp)
  have hdiff := hsum_m.sub hsum_p
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1xm_pos : 0 < 1 - p * Real.exp z := sub_pos.mpr hxm
  have h1xp_pos : 0 < 1 - p * Real.exp (-z) := sub_pos.mpr hxp
  have hlim :
      ((1 - p * Real.exp z) * Real.log (1 - p * Real.exp z) + p * Real.exp z) -
        ((1 - p * Real.exp (-z)) * Real.log (1 - p * Real.exp (-z)) + p * Real.exp (-z)) =
      centeredCumHazardRateFun p (-z) - centeredCumHazardRateFun p z -
        (2 * z * p * Real.cosh z + 2 * p * Real.log ((1 - p) / Real.exp 1) * Real.sinh z) := by
    rw [centeredCumHazardRateFun_def, centeredCumHazardRateFun_def, neg_neg,
      Real.log_div h1xm_pos.ne' hp1_pos.ne', Real.log_div h1xp_pos.ne' hp1_pos.ne',
      Real.log_div hp1_pos.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.sinh_eq, Real.cosh_eq]
    ring
  rw [hlim] at hdiff
  refine hdiff.congr_fun fun k ↦ ?_
  have hexp_pos : (Real.exp z) ^ (k + 2) = Real.exp ((k + 2 : ℝ) * z) := by
    rw [← Real.exp_nat_mul]
    push_cast
    rfl
  have hexp_neg : (Real.exp (-z)) ^ (k + 2) = Real.exp (-((k + 2 : ℝ) * z)) := by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [mul_pow, mul_pow, hexp_pos, hexp_neg, Real.sinh_eq]
  ring

/-- Series identity for the signed symmetry defect $J_p(-z) - J_p(z)$ for $p \in (0, 1)$ and
$z \in (0, -\ln p)$. -/
theorem sub_centeredCumHazardRateFun_eq_tsum {p z : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hz0 : 0 < z)
    (hz : z < -Real.log p) :
    centeredCumHazardRateFun p (-z) - centeredCumHazardRateFun p z =
      2 * z * p * Real.cosh z + 2 * p * Real.log ((1 - p) / Real.exp 1) * Real.sinh z +
        ∑' k : ℕ, 2 * p ^ (k + 2) * Real.sinh ((k + 2 : ℝ) * z) /
          (((k + 2 : ℝ)) ^ 2 - (k + 2 : ℝ)) := by
  linarith [(hasSum_symmetryDefect hp0 hp1 hz0 hz).tsum_eq]

/-- Series identity for the absolute symmetry defect $\lvert J_p(-z) - J_p(z) \rvert$ for
$p \in (0, 1)$ and $z \in (0, -\ln p)$. -/
theorem abs_sub_centeredCumHazardRateFun_eq_tsum {p z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hz0 : 0 < z) (hz : z < -Real.log p) :
    |centeredCumHazardRateFun p (-z) - centeredCumHazardRateFun p z| =
      |2 * z * p * Real.cosh z + 2 * p * Real.log ((1 - p) / Real.exp 1) * Real.sinh z +
        ∑' k : ℕ, 2 * p ^ (k + 2) * Real.sinh ((k + 2 : ℝ) * z) /
          (((k + 2 : ℝ)) ^ 2 - (k + 2 : ℝ))| :=
  congrArg abs (sub_centeredCumHazardRateFun_eq_tsum hp0 hp1 hz0 hz)

/-- Second-order approximation to the symmetry defect $\lvert J_p(-z) - J_p(z) \rvert$, keeping
only the leading series term. -/
noncomputable def symmetryDefectSecondOrderApprox (p z : ℝ) : ℝ :=
  2 * p * (z * Real.cosh z + Real.sinh z * Real.log ((1 - p) / Real.exp 1)) +
    p ^ 2 * Real.sinh (2 * z)

/-- Definitional unfolding of `symmetryDefectSecondOrderApprox`. -/
theorem symmetryDefectSecondOrderApprox_def (p z : ℝ) :
    symmetryDefectSecondOrderApprox p z =
      2 * p * (z * Real.cosh z + Real.sinh z * Real.log ((1 - p) / Real.exp 1)) +
        p ^ 2 * Real.sinh (2 * z) := by
  unfold symmetryDefectSecondOrderApprox; rfl

private lemma hasSum_symmetryDefect_sub_secondOrderApprox {p z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hz0 : 0 < z) (hz : z < -Real.log p) :
    HasSum
      (fun m : ℕ ↦
        2 * p ^ (m + 3) * Real.sinh ((m + 3 : ℝ) * z) / (((m + 3 : ℝ)) ^ 2 - (m + 3 : ℝ)))
      (|centeredCumHazardRateFun p (-z) - centeredCumHazardRateFun p z| -
        symmetryDefectSecondOrderApprox p z) := by
  have h0 := hasSum_symmetryDefect hp0 hp1 hz0 hz
  have habs : |centeredCumHazardRateFun p (-z) - centeredCumHazardRateFun p z| =
      centeredCumHazardRateFun p (-z) - centeredCumHazardRateFun p z :=
    abs_of_pos (sub_pos.mpr (centeredCumHazardRateFun_lt_neg hp0 hp1 hz0 hz))
  have h0' :
      HasSum
        (fun k : ℕ ↦
          2 * p ^ (k + 2) * Real.sinh ((k + 2 : ℝ) * z) / (((k + 2 : ℝ)) ^ 2 - (k + 2 : ℝ)))
        ((|centeredCumHazardRateFun p (-z) - centeredCumHazardRateFun p z| -
            symmetryDefectSecondOrderApprox p z) +
          ∑ i ∈ Finset.range 1,
            2 * p ^ (i + 2) * Real.sinh ((i + 2 : ℝ) * z) / (((i + 2 : ℝ)) ^ 2 - (i + 2 : ℝ))) := by
    convert h0 using 1
    rw [habs, symmetryDefectSecondOrderApprox_def, Finset.sum_range_one]
    norm_num
    ring
  have hshift := (hasSum_nat_add_iff 1).mpr h0'
  refine hshift.congr_fun fun m ↦ ?_
  have hm1 : m + 1 + 2 = m + 3 := by omega
  have hm2 : ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
  simp only [hm1, hm2]

/-- Sharp truncation remainder bounds for `symmetryDefectSecondOrderApprox`: for $p \in (0, 1)$
and $z \in (0, -\ln p)$, the exact remainder
$\lvert J_p(-z) - J_p(z) \rvert - \text{approx}(p, z)$ is strictly positive and bounded above by
$(p e^z)^3 / (6 (1 - p e^z))$. -/
theorem symmetryDefect_sub_secondOrderApprox_bounds {p z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hz0 : 0 < z) (hz : z < -Real.log p) :
    0 < |centeredCumHazardRateFun p (-z) - centeredCumHazardRateFun p z| -
        symmetryDefectSecondOrderApprox p z ∧
      |centeredCumHazardRateFun p (-z) - centeredCumHazardRateFun p z| -
        symmetryDefectSecondOrderApprox p z ≤
        (p * Real.exp z) ^ 3 / (6 * (1 - p * Real.exp z)) := by
  have hrem := hasSum_symmetryDefect_sub_secondOrderApprox hp0 hp1 hz0 hz
  have hterm_pos : ∀ m : ℕ,
      0 < 2 * p ^ (m + 3) * Real.sinh ((m + 3 : ℝ) * z) / (((m + 3 : ℝ)) ^ 2 - (m + 3 : ℝ)) := by
    intro m
    have hsinh : 0 < Real.sinh ((m + 3 : ℝ) * z) := by
      rw [Real.sinh_eq]
      have harg : 0 < (m + 3 : ℝ) * z := mul_pos (by positivity) hz0
      exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) zero_lt_two
    have hden : 0 < ((m + 3 : ℝ)) ^ 2 - (m + 3 : ℝ) := by
      have : ((m + 3 : ℝ)) ^ 2 - (m + 3 : ℝ) = ((m : ℝ) + 3) * ((m : ℝ) + 2) := by ring
      rw [this]
      positivity
    exact div_pos (mul_pos (mul_pos zero_lt_two (pow_pos hp0 _)) hsinh) hden
  refine ⟨?_, ?_⟩
  · exact (hterm_pos 0).trans_le (le_hasSum hrem 0 fun m _ ↦ (hterm_pos m).le)
  · set r : ℝ := p * Real.exp z
    have hr0 : 0 ≤ r := (mul_pos hp0 (Real.exp_pos z)).le
    have hr1 : r < 1 := p_mul_exp_lt_one_of_lt_neg_log hp0 hz
    have hgeom :
        HasSum (fun m : ℕ ↦ r ^ 3 / 6 * r ^ m) (r ^ 3 / (6 * (1 - r))) := by
      have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ 3 / 6)
      convert hg using 1
      field_simp [(sub_pos.mpr hr1).ne']
    refine hasSum_mono hrem hgeom fun m ↦ ?_
    have hsinh_le : 2 * Real.sinh ((m + 3 : ℝ) * z) ≤ (Real.exp z) ^ (m + 3) := by
      rw [Real.sinh_eq, mul_div_cancel₀ _ two_ne_zero, ← Real.exp_nat_mul]
      have hexp_eq : Real.exp ((m + 3 : ℝ) * z) = Real.exp (((m + 3 : ℕ) : ℝ) * z) := by
        push_cast; rfl
      linarith [Real.exp_pos (-((m + 3 : ℝ) * z))]
    have hden_ge : (6 : ℝ) ≤ ((m + 3 : ℝ)) ^ 2 - (m + 3 : ℝ) := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    calc
      2 * p ^ (m + 3) * Real.sinh ((m + 3 : ℝ) * z) / (((m + 3 : ℝ)) ^ 2 - (m + 3 : ℝ)) =
          p ^ (m + 3) * (2 * Real.sinh ((m + 3 : ℝ) * z)) / (((m + 3 : ℝ)) ^ 2 - (m + 3 : ℝ)) := by
        ring
      _ ≤ p ^ (m + 3) * (Real.exp z) ^ (m + 3) / 6 := by
        refine div_le_div₀ (mul_nonneg (pow_nonneg hp0.le _) (by positivity))
          (mul_le_mul_of_nonneg_left hsinh_le (pow_nonneg hp0.le _)) (by norm_num) hden_ge
      _ = r ^ 3 / 6 * r ^ m := by
        dsimp only [r]
        rw [← mul_pow, pow_add]
        ring

/-! ### Exponential distribution example (`expMeasure (1 / 2)`, mean `1 / λ = 2`) -/

/-- Cumulative hazard function of the exponential distribution with rate $\lambda = 1/2$ (mean $2$):
$H(t) = t / 2$ for $t \ge 0$. -/
theorem cumHazardFun_expMeasure_half {t : ℝ} (ht : 0 ≤ t) :
    cumHazardFun (expMeasure (1 / 2)) t = t / 2 := by
  rw [cumHazardFun_expMeasure_of_nonneg (by norm_num : (0 : ℝ) < 1 / 2) ht]
  ring

/-- Two-parameter cumulative-hazard rate function $I(y, t)$ for the exponential distribution with
rate $\lambda = 1/2$ (mean $2$) on $y \ge 0$, $t > 0$. -/
theorem twoParamCumHazardRateFun_expMeasure_half {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    twoParamCumHazardRateFun (expMeasure (1 / 2)) y t =
      Real.exp (-y) * (t / 2 - y) +
        (1 - Real.exp (-y)) * Real.log ((1 - Real.exp (-y)) / (1 - Real.exp (-t / 2))) := by
  rw [twoParamCumHazardRateFun_def, cumHazardRateFun_of_nonneg _ hy,
    survivalFun_expMeasure_of_nonneg (by norm_num : (0 : ℝ) < 1 / 2) ht.le]
  have hneg : -(1 / 2 : ℝ) * t = -t / 2 := by ring
  rw [hneg, ← Real.exp_sub, Real.log_exp]
  congr 2
  ring

/-- Universal time-reparametrization identity: for any measure $\mu$ on $\mathbb{R}$, $y \ge 0$,
and $t$ with $0 < S_\mu(t) < 1$, $I_\mu(y, t) = I_{\mathrm{Exp}(1/2)}(y, -2\ln S_\mu(t))$. -/
theorem twoParamCumHazardRateFun_eq_expMeasure_half (μ : Measure ℝ) {y t : ℝ} (_hy : 0 ≤ y)
    (hS0 : 0 < survivalFun μ t) (hS1 : survivalFun μ t < 1) :
    twoParamCumHazardRateFun μ y t =
      twoParamCumHazardRateFun (expMeasure (1 / 2)) y (-2 * Real.log (survivalFun μ t)) := by
  have ht' : 0 ≤ -2 * Real.log (survivalFun μ t) := by
    have hlog_neg : Real.log (survivalFun μ t) < 0 := Real.log_neg hS0 hS1
    linarith
  rw [twoParamCumHazardRateFun_def, twoParamCumHazardRateFun_def,
    survivalFun_expMeasure_of_nonneg (by norm_num : (0 : ℝ) < 1 / 2) ht']
  have hexp : Real.exp (-(1 / 2) * (-2 * Real.log (survivalFun μ t))) = survivalFun μ t := by
    have hmul : -(1 / 2 : ℝ) * (-2 * Real.log (survivalFun μ t)) = Real.log (survivalFun μ t) := by
      ring
    rw [hmul, Real.exp_log hS0]
  rw [hexp]

/-- Directional asymmetry of the two-parameter rate function $I(y, t)$ for the exponential
distribution with mean $2$ around the true cumulative hazard $y = t / 2$: for $t > 0$ and
$0 < z < t / 2$, $I(t / 2 + z, t) < I(t / 2 - z, t)$. -/
theorem twoParamCumHazardRateFun_expMeasure_half_asymmetry {t z : ℝ} (ht : 0 < t) (hz0 : 0 < z)
    (hz : z < t / 2) :
    twoParamCumHazardRateFun (expMeasure (1 / 2)) (t / 2 + z) t <
      twoParamCumHazardRateFun (expMeasure (1 / 2)) (t / 2 - z) t := by
  set p : ℝ := survivalFun (expMeasure (1 / 2)) t
  have hp_eq : p = Real.exp (-t / 2) := by
    dsimp only [p]
    rw [survivalFun_expMeasure_of_nonneg (by norm_num : (0 : ℝ) < 1 / 2) ht.le]
    ring_nf
  have hp0 : 0 < p := hp_eq ▸ Real.exp_pos (-t / 2)
  have hp1 : p < 1 := by
    rw [hp_eq, Real.exp_lt_one_iff]
    linarith
  have hlogp : Real.log p = -t / 2 := by rw [hp_eq, Real.log_exp]
  have hz_bound : z < -Real.log p := by linarith
  have hz_ge : Real.log p ≤ z := by linarith
  have hnegz_ge : Real.log p ≤ -z := by linarith
  have h1 := centeredCumHazardRateFun_eq_cumHazardRateFun hp0 hz_ge
  have h2 := centeredCumHazardRateFun_eq_cumHazardRateFun hp0 hnegz_ge
  have hshift1 : z - Real.log p = t / 2 + z := by linarith
  have hshift2 : -z - Real.log p = t / 2 - z := by linarith
  rw [hshift1] at h1
  rw [hshift2] at h2
  rw [twoParamCumHazardRateFun_def, twoParamCumHazardRateFun_def, ← h1, ← h2]
  exact centeredCumHazardRateFun_lt_neg hp0 hp1 hz0 hz_bound

end Papers.arxiv_1907_02033

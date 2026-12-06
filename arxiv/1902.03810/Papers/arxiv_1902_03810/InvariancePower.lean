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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_1902_03810.Invariance

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Quantile.Map

/-!
# Logarithm, Power, and Exponential $p$-Outside Probability Inequalities (Theorem 2(l)–(n),
# Corollaries, and Theorem 3)

This module completes Section 2 of Pavlina Jordanova, *Tails and probabilities for $p$-outside
values* (`arXiv:1902.03810`), proving:

1. **Theorem 2(l)** and **Remark 1**: base-$a$ logarithm transforms
   $\log_a X$ ($a > 1$ and $0 < a < 1$) and base independence within each regime.
2. **Theorem 2(m)–(n)**: power transforms $X^\alpha$ ($\alpha > 0, \alpha < 0$) and exponential
   transforms $a^X$ ($a \in (0, 1), a > 1$), including positivity guards when the transformed left
   fence is nonpositive (repaired from the unguarded source formulas; see `README.md`,
   `## Formalization Notes`).
3. **Corollary of f)**: reciprocal inequalities $p_{L,p}(X) \le p_{R,p}(1/X)$ for $X > 0$ and
   $p_{R,p}(X) \le p_{L,p}(1/X)$ for $X < 0$.
4. **Corollary of e)**: all ten logarithm and exponential comparison inequalities (Eqs. (12)–(15)).
5. **Theorem 3**: power monotonicity (Eq. (16)), left-vanishing and right-chain (Eq. (17)), and
   left-chain (Eq. (18), omitting the false $p_{R,p}(X^\alpha) = 0$ claim disproved in
   `Errata.lean`).
-/

public section

namespace Papers.arxiv_1902_03810

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

section LogPowerExp

variable {μ : Measure ℝ}

/-- Helper: `μ.quantile u > 0` for `u ∈ (0, 1)` when `μ` is supported on `(0, ∞)`. -/
private lemma quantile_pos_of_ae_pos [IsProbabilityMeasure μ] (hpos : ∀ᵐ x ∂μ, 0 < x)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < μ.quantile u :=
  ordConnected_Ioi.quantile_mem hpos hu0 hu1

private lemma aemeasurable_logb (a : ℝ) : Measurable (Real.logb a) :=
  Real.measurable_log.div_const _

private lemma map_logb_eq_map_const_mul_log (a : ℝ) :
    μ.map (Real.logb a) = (μ.map Real.log).map ((Real.log a)⁻¹ * ·) := by
  rw [Measure.map_map (measurable_const_mul _) Real.measurable_log]
  congr 1; ext x; simp [Real.logb, div_eq_inv_mul]

/-- Theorem 2(l) (case `a > 1`), left: for a positive law `μ` with continuous CDF and `a > 1`,
`p_{L,p}(log_a X) = F((F^←(p) / F^←(1-p)^{1-p})^{1/p})`. -/
theorem leftOutsideProb_map_logb_of_one_lt [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    (hpos : ∀ᵐ x ∂μ, 0 < x) {a p : ℝ} (ha : 1 < a) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (μ.map (Real.logb a)) p =
      cdf μ ((μ.quantile p / (μ.quantile (1 - p)) ^ (1 - p)) ^ (1 / p)) := by
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hq1 : 0 < μ.quantile p := quantile_pos_of_ae_pos hpos hp0 (by linarith)
  have hq2 : 0 < μ.quantile (1 - p) := quantile_pos_of_ae_pos hpos (by linarith) (by linarith)
  have : IsProbabilityMeasure (μ.map Real.log) :=
    (Measure.isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).2 inferInstance
  rw [map_logb_eq_map_const_mul_log,
    leftOutsideProb_map_const_mul_pos (inv_pos.mpr hloga) hp0 hp1]
  have hlog_val : Real.log ((μ.quantile p / (μ.quantile (1 - p)) ^ (1 - p)) ^ (1 / p)) =
      (1 / p) * Real.log (μ.quantile p) - ((1 - p) / p) * Real.log (μ.quantile (1 - p)) := by
    rw [Real.log_rpow (by positivity), Real.log_div hq1.ne' (by positivity), Real.log_rpow hq2]
    ring
  have heq := leftOutsideProb_map_strictMonoOn (g := Real.log) (ginv := Real.exp)
    hcont ordConnected_Ioi hpos Real.strictMonoOn_log
    (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx) hp0 hp1
    (Real.exp_pos _) (Real.log_exp _)
  rw [heq]
  congr 1
  rw [← hlog_val, Real.exp_log (by positivity)]

/-- Theorem 2(l) (case `a > 1`), right: for a positive law `μ` and `a > 1`,
`p_{R,p}(log_a X) = 1 - F((F^←(1-p) / F^←(p)^{1-p})^{1/p})`. -/
theorem rightOutsideProb_map_logb_of_one_lt [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) {a p : ℝ} (ha : 1 < a) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (μ.map (Real.logb a)) p =
      1 - cdf μ ((μ.quantile (1 - p) / (μ.quantile p) ^ (1 - p)) ^ (1 / p)) := by
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hq1 : 0 < μ.quantile p := quantile_pos_of_ae_pos hpos hp0 (by linarith)
  have hq2 : 0 < μ.quantile (1 - p) := quantile_pos_of_ae_pos hpos (by linarith) (by linarith)
  have : IsProbabilityMeasure (μ.map Real.log) :=
    (Measure.isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).2 inferInstance
  rw [map_logb_eq_map_const_mul_log,
    rightOutsideProb_map_const_mul_pos (inv_pos.mpr hloga) hp0 hp1]
  have hlog_val : Real.log ((μ.quantile (1 - p) / (μ.quantile p) ^ (1 - p)) ^ (1 / p)) =
      (1 / p) * Real.log (μ.quantile (1 - p)) - ((1 - p) / p) * Real.log (μ.quantile p) := by
    rw [Real.log_rpow (by positivity), Real.log_div hq2.ne' (by positivity), Real.log_rpow hq1]
    ring
  have heq := rightOutsideProb_map_strictMonoOn (g := Real.log) (ginv := Real.exp)
    ordConnected_Ioi hpos Real.strictMonoOn_log
    (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx) hp0 hp1
    (Real.exp_pos _) (Real.log_exp _)
  rw [heq]
  congr 2
  rw [← hlog_val, Real.exp_log (by positivity)]

private lemma upperQuantile_log_eq [IsProbabilityMeasure μ] (hpos : ∀ᵐ x ∂μ, 0 < x) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    (μ.map Real.log).upperQuantile p = (μ.map Real.log).quantile p ∧
      (μ.map Real.log).upperQuantile (1 - p) = (μ.map Real.log).quantile (1 - p) :=
  ⟨by rw [Measure.upperQuantile_map_log hpos hp0 (by linarith),
        Measure.quantile_map_log hpos hp0 (by linarith), huq1],
   by rw [Measure.upperQuantile_map_log hpos (by linarith) (by linarith),
        Measure.quantile_map_log hpos (by linarith) (by linarith), huq2]⟩

/-- Theorem 2(l) (case `0 < a < 1`), left: for a positive law `μ` with `upperQuantile = quantile`
at `p, 1 - p` and `0 < a < 1`,
`p_{L,p}(log_a X) = 1 - F((F^←(1-p) / F^←(p)^{1-p})^{1/p})`. -/
theorem leftOutsideProb_map_logb_of_lt_one [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    leftOutsideProb (μ.map (Real.logb a)) p =
      1 - cdf μ ((μ.quantile (1 - p) / (μ.quantile p) ^ (1 - p)) ^ (1 / p)) := by
  have hloga : Real.log a < 0 := Real.log_neg ha0 ha1
  have : IsProbabilityMeasure (μ.map Real.log) :=
    (Measure.isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).2 inferInstance
  obtain ⟨hl1, hl2⟩ := upperQuantile_log_eq hpos hp0 hp1 huq1 huq2
  rw [map_logb_eq_map_const_mul_log,
    leftOutsideProb_map_const_mul_neg (inv_lt_zero.mpr hloga) hp0 hp1 hl1 hl2]
  have hlog_eq : μ.map Real.log = μ.map (Real.logb (Real.exp 1)) := by
    congr 1; ext x; simp [Real.logb]
  rw [hlog_eq]
  exact rightOutsideProb_map_logb_of_one_lt hpos (Real.one_lt_exp_iff.mpr zero_lt_one) hp0 hp1

/-- Theorem 2(l) (case `0 < a < 1`), right:
`p_{R,p}(log_a X) = F((F^←(p) / F^←(1-p)^{1-p})^{1/p})`. -/
theorem rightOutsideProb_map_logb_of_lt_one [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    (hpos : ∀ᵐ x ∂μ, 0 < x) {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    rightOutsideProb (μ.map (Real.logb a)) p =
      cdf μ ((μ.quantile p / (μ.quantile (1 - p)) ^ (1 - p)) ^ (1 / p)) := by
  have hloga : Real.log a < 0 := Real.log_neg ha0 ha1
  have : IsProbabilityMeasure (μ.map Real.log) :=
    (Measure.isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).2 inferInstance
  obtain ⟨hl1, hl2⟩ := upperQuantile_log_eq hpos hp0 hp1 huq1 huq2
  rw [map_logb_eq_map_const_mul_log,
    rightOutsideProb_map_const_mul_neg (inv_lt_zero.mpr hloga) hp0 hp1 hl1 hl2]
  have hlog_eq : μ.map Real.log = μ.map (Real.logb (Real.exp 1)) := by
    congr 1; ext x; simp [Real.logb]
  rw [hlog_eq]
  exact leftOutsideProb_map_logb_of_one_lt hcont hpos (Real.one_lt_exp_iff.mpr zero_lt_one) hp0 hp1

/-- Remark 1: for `a₁, a₂ > 1`, `p_{L,p}(log_{a₁} X) = p_{L,p}(log_{a₂} X)` and
`p_{R,p}(log_{a₁} X) = p_{R,p}(log_{a₂} X)`. -/
theorem outsideProb_map_logb_base_indep_gt_one [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    (hpos : ∀ᵐ x ∂μ, 0 < x) {a₁ a₂ p : ℝ} (ha₁ : 1 < a₁) (ha₂ : 1 < a₂)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (μ.map (Real.logb a₁)) p = leftOutsideProb (μ.map (Real.logb a₂)) p ∧
      rightOutsideProb (μ.map (Real.logb a₁)) p = rightOutsideProb (μ.map (Real.logb a₂)) p :=
  ⟨by rw [leftOutsideProb_map_logb_of_one_lt hcont hpos ha₁ hp0 hp1,
      leftOutsideProb_map_logb_of_one_lt hcont hpos ha₂ hp0 hp1],
   by rw [rightOutsideProb_map_logb_of_one_lt hpos ha₁ hp0 hp1,
      rightOutsideProb_map_logb_of_one_lt hpos ha₂ hp0 hp1]⟩

/-- Remark 1 (case `0 < a₁, a₂ < 1`): base independence within `(0, 1)`. -/
theorem outsideProb_map_logb_base_indep_lt_one [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    (hpos : ∀ᵐ x ∂μ, 0 < x) {a₁ a₂ p : ℝ} (ha₁0 : 0 < a₁) (ha₁1 : a₁ < 1)
    (ha₂0 : 0 < a₂) (ha₂1 : a₂ < 1) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    leftOutsideProb (μ.map (Real.logb a₁)) p = leftOutsideProb (μ.map (Real.logb a₂)) p ∧
      rightOutsideProb (μ.map (Real.logb a₁)) p = rightOutsideProb (μ.map (Real.logb a₂)) p :=
  ⟨by rw [leftOutsideProb_map_logb_of_lt_one hpos ha₁0 ha₁1 hp0 hp1 huq1 huq2,
      leftOutsideProb_map_logb_of_lt_one hpos ha₂0 ha₂1 hp0 hp1 huq1 huq2],
   by rw [rightOutsideProb_map_logb_of_lt_one hcont hpos ha₁0 ha₁1 hp0 hp1 huq1 huq2,
      rightOutsideProb_map_logb_of_lt_one hcont hpos ha₂0 ha₂1 hp0 hp1 huq1 huq2]⟩

/-- Theorem 2(m) (case `α > 0`), right: for a positive law `μ` and `α > 0`,
`p_{R,p}(X^α) = 1 - F(((1/p) F^←(1-p)^α - ((1-p)/p) F^←(p)^α)^{1/α})`. -/
theorem rightOutsideProb_map_rpow_of_pos [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (μ.map (· ^ α)) p =
      1 - cdf μ (((1 / p) * (μ.quantile (1 - p)) ^ α -
        ((1 - p) / p) * (μ.quantile p) ^ α) ^ (1 / α)) := by
  have hq1 : 0 < μ.quantile p := quantile_pos_of_ae_pos hpos hp0 (by linarith)
  have hq2 : 0 < μ.quantile (1 - p) := quantile_pos_of_ae_pos hpos (by linarith) (by linarith)
  have hqle : μ.quantile p ≤ μ.quantile (1 - p) :=
    μ.monotoneOn_quantile ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hpow_le : (μ.quantile p) ^ α ≤ (μ.quantile (1 - p)) ^ α :=
    Real.rpow_le_rpow hq1.le hqle hα.le
  have hrad_pos :
      0 < (1 / p) * (μ.quantile (1 - p)) ^ α - ((1 - p) / p) * (μ.quantile p) ^ α := by
    have h1 : (1 / p) * (μ.quantile (1 - p)) ^ α - ((1 - p) / p) * (μ.quantile p) ^ α =
        (μ.quantile (1 - p)) ^ α +
          ((1 - p) / p) * ((μ.quantile (1 - p)) ^ α - (μ.quantile p) ^ α) := by
      field_simp [hp0.ne']; ring
    rw [h1]
    have h2 : 0 ≤ ((1 - p) / p) * ((μ.quantile (1 - p)) ^ α - (μ.quantile p) ^ α) :=
      mul_nonneg (div_nonneg (by linarith) hp0.le) (sub_nonneg.mpr hpow_le)
    linarith [Real.rpow_pos_of_pos hq2 α]
  exact rightOutsideProb_map_strictMonoOn (g := (· ^ α)) (ginv := (· ^ (1 / α)))
    ordConnected_Ioi hpos
    (fun x hx y _ hxy ↦ Real.rpow_lt_rpow (le_of_lt hx) hxy hα)
    (Real.continuous_rpow_const hα.le).continuousOn hp0 hp1
    (Real.rpow_pos_of_pos hrad_pos _)
    (by rw [← Real.rpow_mul hrad_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one])

/-- Helper: when the left fence of a positive-valued pushforward `μ.map g` is `≤ 0`,
`leftOutsideProb (μ.map g) p = 0`. -/
private lemma leftOutsideProb_eq_zero_of_fence_nonpos {g : ℝ → ℝ}
    (hgm : Measurable g) (hgpos : ∀ᵐ x ∂μ, 0 < g x) {p : ℝ}
    (hfence : leftFence (μ.map g) p ≤ 0) :
    leftOutsideProb (μ.map g) p = 0 := by
  rw [leftOutsideProb_def, map_measureReal_apply hgm measurableSet_Iio]
  have hzero : (g ⁻¹' Iio (leftFence (μ.map g) p)) =ᵐ[μ] (∅ : Set ℝ) := by
    filter_upwards [hgpos] with x hx
    simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
    exact hfence.trans hx.le
  rw [measureReal_congr hzero, measureReal_empty]

/-- Theorem 2(m) (case `α > 0`), left: for a positive law `μ` with continuous CDF and `α > 0`,
`p_{L,p}(X^\alpha) = F(((1/p) F^←(p)^α - ((1-p)/p) F^←(1-p)^α)^{1/α})` when the radicand is
positive, and `0` when the radicand is nonpositive (repaired guard; see `README.md`,
`## Formalization Notes`). -/
theorem leftOutsideProb_map_rpow_of_pos [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    (hpos : ∀ᵐ x ∂μ, 0 < x) {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (μ.map (· ^ α)) p =
      if 0 < (1 / p) * (μ.quantile p) ^ α - ((1 - p) / p) * (μ.quantile (1 - p)) ^ α then
        cdf μ (((1 / p) * (μ.quantile p) ^ α -
          ((1 - p) / p) * (μ.quantile (1 - p)) ^ α) ^ (1 / α))
      else 0 := by
  split_ifs with hrad
  · exact leftOutsideProb_map_strictMonoOn (g := (· ^ α)) (ginv := (· ^ (1 / α)))
      hcont ordConnected_Ioi hpos
      (fun x hx y _ hxy ↦ Real.rpow_lt_rpow (le_of_lt hx) hxy hα)
      (Real.continuous_rpow_const hα.le).continuousOn hp0 hp1
      (Real.rpow_pos_of_pos hrad _)
      (by rw [← Real.rpow_mul hrad.le, one_div_mul_cancel hα.ne', Real.rpow_one])
  · refine leftOutsideProb_eq_zero_of_fence_nonpos (measurable_id.pow_const α)
      (hpos.mono fun x hx ↦ Real.rpow_pos_of_pos hx α) ?_
    have hlf := leftFence_map_of_monotoneOn (g := (· ^ α)) ordConnected_Ioi hpos
      (fun x hx y _ hxy ↦ Real.rpow_le_rpow (le_of_lt hx) hxy hα.le)
      (Real.continuous_rpow_const hα.le).continuousOn hp0 hp1
    rw [show (fun x : ℝ ↦ x ^ α) = (fun x ↦ id x ^ α) from rfl] at hlf
    rw [hlf]
    exact not_lt.mp hrad

private lemma strictAntiOn_rpow_Ioi_of_neg {α : ℝ} (hα : α < 0) :
    StrictAntiOn (fun x : ℝ ↦ x ^ α) (Ioi 0) := by
  intro x hx y hy hxy
  have h1 : (x ^ α : ℝ) = (x ^ (-α))⁻¹ := by
    rw [← Real.rpow_neg (le_of_lt hx), neg_neg]
  have h2 : (y ^ α : ℝ) = (y ^ (-α))⁻¹ := by
    rw [← Real.rpow_neg (le_of_lt hy), neg_neg]
  dsimp only
  rw [h1, h2]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx (-α))
    (Real.rpow_lt_rpow (le_of_lt hx) hxy (neg_pos.mpr hα))

private lemma continuousOn_rpow_Ioi {α : ℝ} : ContinuousOn (fun x : ℝ ↦ x ^ α) (Ioi 0) :=
  fun _ hx ↦ (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hx))).continuousWithinAt

/-- Theorem 2(m) (case `α < 0`), right: for a positive law `μ` with continuous CDF and `α < 0`,
`p_{R,p}(X^\alpha) = F(((1/p) F^←(p)^α - ((1-p)/p) F^←(1-p)^α)^{1/α})`. -/
theorem rightOutsideProb_map_rpow_of_neg [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    (hpos : ∀ᵐ x ∂μ, 0 < x) {α p : ℝ} (hα : α < 0) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    rightOutsideProb (μ.map (· ^ α)) p =
      cdf μ (((1 / p) * (μ.quantile p) ^ α -
        ((1 - p) / p) * (μ.quantile (1 - p)) ^ α) ^ (1 / α)) := by
  have hq1 : 0 < μ.quantile p := quantile_pos_of_ae_pos hpos hp0 (by linarith)
  have hq2 : 0 < μ.quantile (1 - p) := quantile_pos_of_ae_pos hpos (by linarith) (by linarith)
  have hqle : μ.quantile p ≤ μ.quantile (1 - p) :=
    μ.monotoneOn_quantile ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hpow_le : (μ.quantile (1 - p)) ^ α ≤ (μ.quantile p) ^ α :=
    (strictAntiOn_rpow_Ioi_of_neg hα).antitoneOn hq1 hq2 hqle
  have hrad_pos :
      0 < (1 / p) * (μ.quantile p) ^ α - ((1 - p) / p) * (μ.quantile (1 - p)) ^ α := by
    have h1 : (1 / p) * (μ.quantile p) ^ α - ((1 - p) / p) * (μ.quantile (1 - p)) ^ α =
        (μ.quantile p) ^ α + ((1 - p) / p) * ((μ.quantile p) ^ α - (μ.quantile (1 - p)) ^ α) := by
      field_simp [hp0.ne']; ring
    rw [h1]
    have h2 : 0 ≤ ((1 - p) / p) * ((μ.quantile p) ^ α - (μ.quantile (1 - p)) ^ α) :=
      mul_nonneg (div_nonneg (by linarith) hp0.le) (sub_nonneg.mpr hpow_le)
    linarith [Real.rpow_pos_of_pos hq1 α]
  exact rightOutsideProb_map_strictAntiOn (g := (· ^ α)) (ginv := (· ^ (1 / α)))
    hcont ordConnected_Ioi hpos (strictAntiOn_rpow_Ioi_of_neg hα) continuousOn_rpow_Ioi
    hp0 hp1 huq1 huq2 (Real.rpow_pos_of_pos hrad_pos _)
    (by rw [← Real.rpow_mul hrad_pos.le, one_div_mul_cancel hα.ne, Real.rpow_one])

/-- Theorem 2(m) (case `α < 0`), left: for a positive law `μ` and `α < 0`,
`p_{L,p}(X^\alpha) = 1 - F(((1/p) F^←(1-p)^α - ((1-p)/p) F^←(p)^α)^{1/α})` when the radicand is
positive, and `0` otherwise (repaired guard; see `README.md`, `## Formalization Notes`). -/
theorem leftOutsideProb_map_rpow_of_neg [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) {α p : ℝ} (hα : α < 0) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    leftOutsideProb (μ.map (· ^ α)) p =
      if 0 < (1 / p) * (μ.quantile (1 - p)) ^ α - ((1 - p) / p) * (μ.quantile p) ^ α then
        1 - cdf μ (((1 / p) * (μ.quantile (1 - p)) ^ α -
          ((1 - p) / p) * (μ.quantile p) ^ α) ^ (1 / α))
      else 0 := by
  split_ifs with hrad
  · exact leftOutsideProb_map_strictAntiOn (g := (· ^ α)) (ginv := (· ^ (1 / α)))
      ordConnected_Ioi hpos (strictAntiOn_rpow_Ioi_of_neg hα) continuousOn_rpow_Ioi
      hp0 hp1 huq1 huq2 (Real.rpow_pos_of_pos hrad _)
      (by rw [← Real.rpow_mul hrad.le, one_div_mul_cancel hα.ne, Real.rpow_one])
  · refine leftOutsideProb_eq_zero_of_fence_nonpos (measurable_id.pow_const α)
      (hpos.mono fun x hx ↦ Real.rpow_pos_of_pos hx α) ?_
    have hlf := leftFence_map_of_antitoneOn (g := (· ^ α)) ordConnected_Ioi hpos
      (strictAntiOn_rpow_Ioi_of_neg hα).antitoneOn continuousOn_rpow_Ioi hp0 hp1 huq1 huq2
    rw [show (fun x : ℝ ↦ x ^ α) = (fun x ↦ id x ^ α) from rfl] at hlf
    rw [hlf]
    exact not_lt.mp hrad

/-- Theorem 2(n) (case `a > 1`), right:
`p_{R,p}(a^X) = 1 - F(log_a((1/p) a^{F^←(1-p)} - ((1-p)/p) a^{F^←(p)}))`. -/
theorem rightOutsideProb_map_rpow_base_of_one_lt [IsProbabilityMeasure μ]
    {a p : ℝ} (ha : 1 < a) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (μ.map (a ^ ·)) p =
      1 - cdf μ (Real.logb a ((1 / p) * a ^ (μ.quantile (1 - p)) -
        ((1 - p) / p) * a ^ (μ.quantile p))) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hqle : μ.quantile p ≤ μ.quantile (1 - p) :=
    μ.monotoneOn_quantile ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hpow_le : a ^ (μ.quantile p) ≤ a ^ (μ.quantile (1 - p)) :=
    Real.rpow_le_rpow_of_exponent_le ha.le hqle
  have harg_pos :
      0 < (1 / p) * a ^ (μ.quantile (1 - p)) - ((1 - p) / p) * a ^ (μ.quantile p) := by
    have h1 : (1 / p) * a ^ (μ.quantile (1 - p)) - ((1 - p) / p) * a ^ (μ.quantile p) =
        a ^ (μ.quantile (1 - p)) +
          ((1 - p) / p) * (a ^ (μ.quantile (1 - p)) - a ^ (μ.quantile p)) := by
      field_simp [hp0.ne']; ring
    rw [h1]
    have h2 : 0 ≤ ((1 - p) / p) * (a ^ (μ.quantile (1 - p)) - a ^ (μ.quantile p)) :=
      mul_nonneg (div_nonneg (by linarith) hp0.le) (sub_nonneg.mpr hpow_le)
    linarith [Real.rpow_pos_of_pos ha0 (μ.quantile (1 - p))]
  exact rightOutsideProb_map_strictMonoOn (g := (a ^ ·)) (ginv := Real.logb a)
    ordConnected_univ (ae_of_all _ mem_univ)
    (fun _ _ _ _ hxy ↦ Real.rpow_lt_rpow_of_exponent_lt ha hxy)
    (Real.continuous_const_rpow ha0.ne').continuousOn hp0 hp1
    (mem_univ _) (Real.rpow_logb ha0 ha.ne' harg_pos)

/-- Theorem 2(n) (case `a > 1`), left:
`p_{L,p}(a^X) = F(log_a((1/p) a^{F^←(p)} - ((1-p)/p) a^{F^←(1-p)}))` when the argument is positive,
and `0` otherwise (repaired guard; see `README.md`, `## Formalization Notes`). -/
theorem leftOutsideProb_map_rpow_base_of_one_lt [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {a p : ℝ} (ha : 1 < a) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (μ.map (a ^ ·)) p =
      if 0 < (1 / p) * a ^ (μ.quantile p) - ((1 - p) / p) * a ^ (μ.quantile (1 - p)) then
        cdf μ (Real.logb a ((1 / p) * a ^ (μ.quantile p) -
          ((1 - p) / p) * a ^ (μ.quantile (1 - p))))
      else 0 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  split_ifs with harg
  · exact leftOutsideProb_map_strictMonoOn (g := (a ^ ·)) (ginv := Real.logb a)
      hcont ordConnected_univ (ae_of_all _ mem_univ)
      (fun _ _ _ _ hxy ↦ Real.rpow_lt_rpow_of_exponent_lt ha hxy)
      (Real.continuous_const_rpow ha0.ne').continuousOn hp0 hp1
      (mem_univ _) (Real.rpow_logb ha0 ha.ne' harg)
  · have hlf := leftFence_map_of_monotoneOn (μ := μ) (g := (a ^ ·)) ordConnected_univ
      (ae_of_all _ mem_univ)
      (fun _ _ _ _ hxy ↦ Real.rpow_le_rpow_of_exponent_le ha.le hxy)
      (Real.continuous_const_rpow ha0.ne').continuousOn hp0 hp1
    have hm : Measurable (fun x : ℝ ↦ a ^ x) :=
      (Real.continuous_const_rpow ha0.ne').measurable
    rw [leftOutsideProb_def, hlf, map_measureReal_apply hm measurableSet_Iio]
    have hzero : ((fun x : ℝ ↦ a ^ x) ⁻¹' Iio ((1 / p) * a ^ (μ.quantile p) -
        ((1 - p) / p) * a ^ (μ.quantile (1 - p)))) = (∅ : Set ℝ) := by
      ext x
      simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact (not_lt.mp harg).trans (Real.rpow_pos_of_pos ha0 x).le
    rw [hzero, measureReal_empty]

/-- Theorem 2(n) (case `0 < a < 1`), right:
`p_{R,p}(a^X) = F(log_a((1/p) a^{F^←(p)} - ((1-p)/p) a^{F^←(1-p)}))`. -/
theorem rightOutsideProb_map_rpow_base_of_lt_one [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    rightOutsideProb (μ.map (a ^ ·)) p =
      cdf μ (Real.logb a ((1 / p) * a ^ (μ.quantile p) -
        ((1 - p) / p) * a ^ (μ.quantile (1 - p)))) := by
  have hqle : μ.quantile p ≤ μ.quantile (1 - p) :=
    μ.monotoneOn_quantile ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hanti : StrictAnti (a ^ · : ℝ → ℝ) :=
    fun _ _ hxy ↦ Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 hxy
  have hpow_le : a ^ (μ.quantile (1 - p)) ≤ a ^ (μ.quantile p) := hanti.antitone hqle
  have harg_pos :
      0 < (1 / p) * a ^ (μ.quantile p) - ((1 - p) / p) * a ^ (μ.quantile (1 - p)) := by
    have h1 : (1 / p) * a ^ (μ.quantile p) - ((1 - p) / p) * a ^ (μ.quantile (1 - p)) =
        a ^ (μ.quantile p) + ((1 - p) / p) * (a ^ (μ.quantile p) - a ^ (μ.quantile (1 - p))) := by
      field_simp [hp0.ne']; ring
    rw [h1]
    have h2 : 0 ≤ ((1 - p) / p) * (a ^ (μ.quantile p) - a ^ (μ.quantile (1 - p))) :=
      mul_nonneg (div_nonneg (by linarith) hp0.le) (sub_nonneg.mpr hpow_le)
    linarith [Real.rpow_pos_of_pos ha0 (μ.quantile p)]
  exact rightOutsideProb_map_strictAntiOn (g := (a ^ ·)) (ginv := Real.logb a)
    hcont ordConnected_univ (ae_of_all _ mem_univ) (hanti.strictAntiOn _)
    (Real.continuous_const_rpow ha0.ne').continuousOn hp0 hp1 huq1 huq2
    (mem_univ _) (Real.rpow_logb ha0 ha1.ne harg_pos)

/-- Theorem 2(n) (case `0 < a < 1`), left:
`p_{L,p}(a^X) = 1 - F(log_a((1/p) a^{F^←(1-p)} - ((1-p)/p) a^{F^←(p)}))` when the argument is
positive, and `0` otherwise (repaired guard; see `README.md`, `## Formalization Notes`). -/
theorem leftOutsideProb_map_rpow_base_of_lt_one [IsProbabilityMeasure μ]
    {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    leftOutsideProb (μ.map (a ^ ·)) p =
      if 0 < (1 / p) * a ^ (μ.quantile (1 - p)) - ((1 - p) / p) * a ^ (μ.quantile p) then
        1 - cdf μ (Real.logb a ((1 / p) * a ^ (μ.quantile (1 - p)) -
          ((1 - p) / p) * a ^ (μ.quantile p)))
      else 0 := by
  have hanti : StrictAnti (a ^ · : ℝ → ℝ) :=
    fun _ _ hxy ↦ Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 hxy
  split_ifs with harg
  · exact leftOutsideProb_map_strictAntiOn (g := (a ^ ·)) (ginv := Real.logb a)
      ordConnected_univ (ae_of_all _ mem_univ) (hanti.strictAntiOn _)
      (Real.continuous_const_rpow ha0.ne').continuousOn hp0 hp1 huq1 huq2
      (mem_univ _) (Real.rpow_logb ha0 ha1.ne harg)
  · refine leftOutsideProb_eq_zero_of_fence_nonpos (measurable_const.pow measurable_id)
      (ae_of_all _ fun x ↦ Real.rpow_pos_of_pos ha0 x) ?_
    have hlf := leftFence_map_of_antitoneOn (g := (a ^ ·)) ordConnected_univ
      (ae_of_all _ mem_univ)
      (hanti.strictAntiOn _).antitoneOn (Real.continuous_const_rpow ha0.ne').continuousOn
      hp0 hp1 huq1 huq2
    rw [show (fun x : ℝ ↦ a ^ x) = (fun x ↦ a ^ id x) from rfl] at hlf
    rw [hlf]
    exact not_lt.mp harg

end LogPowerExp

section CorollariesAndPowerTheorem

variable {μ : Measure ℝ}

/-- **Corollary of f), part 1**: for a positive law `μ` with continuous CDF (and
`upperQuantile = quantile` at `p, 1 - p`), `p_{L,p}(X) ≤ p_{R,p}(1/X)`. -/
theorem leftOutsideProb_le_rightOutsideProb_map_inv [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (hpos : ∀ᵐ x ∂μ, 0 < x)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    leftOutsideProb μ p ≤ rightOutsideProb (μ.map (·⁻¹)) p := by
  have hinv_eq : (fun x : ℝ ↦ x⁻¹) = fun x ↦ x ^ (-1 : ℝ) := by
    ext x; simp [Real.rpow_neg_one]
  rw [hinv_eq, rightOutsideProb_map_rpow_of_neg hcont hpos (by norm_num) hp0 hp1 huq1 huq2,
    leftOutsideProb_eq_cdf_of_continuous_cdf μ hcont]
  refine monotone_cdf μ ?_
  have hq1 : 0 < μ.quantile p := quantile_pos_of_ae_pos hpos hp0 (by linarith)
  have hq2 : 0 < μ.quantile (1 - p) := quantile_pos_of_ae_pos hpos (by linarith) (by linarith)
  have hqle : μ.quantile p ≤ μ.quantile (1 - p) :=
    μ.monotoneOn_quantile ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  simp only [Real.rpow_neg_one, one_div, inv_neg, inv_one]
  rw [leftFence_def]
  have hden : 0 < μ.quantile (1 - p) - (1 - p) * μ.quantile p := by nlinarith
  have hrad_eq : p⁻¹ * (μ.quantile p)⁻¹ - (1 - p) * p⁻¹ * (μ.quantile (1 - p))⁻¹ =
      (μ.quantile (1 - p) - (1 - p) * μ.quantile p) / (p * μ.quantile p * μ.quantile (1 - p)) := by
    field_simp [hp0.ne', hq1.ne', hq2.ne']
  rw [show ((1 - p) / p) * (μ.quantile (1 - p))⁻¹ = (1 - p) * p⁻¹ * (μ.quantile (1 - p))⁻¹ by ring,
    hrad_eq, inv_div, le_div_iff₀ hden, ← sub_nonpos]
  have h1 : (p⁻¹ * μ.quantile p - (1 - p) / p * μ.quantile (1 - p)) *
      (μ.quantile (1 - p) - (1 - p) * μ.quantile p) -
      p * μ.quantile p * μ.quantile (1 - p) =
      -((1 - p) / p * (μ.quantile (1 - p) - μ.quantile p) ^ 2) := by
    field_simp [hp0.ne']; ring
  rw [one_div, h1, neg_nonpos]
  exact mul_nonneg (div_nonneg (by linarith) hp0.le) (sq_nonneg _)

/-- **Corollary of f), part 2**: for a negative law `μ` (`P(X < 0) = 1`) with continuous CDF (and
`upperQuantile = quantile` at `p, 1 - p`), `p_{R,p}(X) ≤ p_{L,p}(1/X)`. -/
theorem rightOutsideProb_le_leftOutsideProb_map_inv [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (hneg : ∀ᵐ x ∂μ, x < 0)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    rightOutsideProb μ p ≤ leftOutsideProb (μ.map (·⁻¹)) p := by
  have : IsProbabilityMeasure (μ.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  have hpos_neg : ∀ᵐ x ∂(μ.map Neg.neg), 0 < x := by
    rw [ae_map_iff measurable_neg.aemeasurable measurableSet_Ioi]
    exact hneg.mono fun x hx ↦ neg_pos.mpr hx
  have hcont_neg : Continuous (cdf (μ.map Neg.neg)) := by
    have heq : (cdf (μ.map Neg.neg) : ℝ → ℝ) = fun x ↦ 1 - cdf μ (-x) := by
      funext x
      have haff : (Neg.neg : ℝ → ℝ) = fun y ↦ 0 + (-1 : ℝ) * y := by ext y; ring
      rw [haff, TauCeti.Probability.cdf_map_affine_of_neg (by norm_num)]
      have hsing : μ {-x} = 0 := (Measure.continuousAt_cdf_iff μ (-x)).mp hcont.continuousAt
      have hpre : (x - 0) / (-1 : ℝ) = -x := by ring
      rw [hpre, cdf_eq_real]
      congr 1
      have hI : (fun y : ℝ ↦ 0 + (-1 : ℝ) * y) x = -x := by ring
      rw [hI]
      exact measureReal_congr (Iio_ae_eq_Iic' hsing)
    rw [heq]; exact continuous_const.sub (hcont.comp continuous_neg)
  have huq_neg1 : (μ.map Neg.neg).upperQuantile p = (μ.map Neg.neg).quantile p := by
    rw [← Measure.neg_def, Measure.upperQuantile_neg hp0 (by linarith),
      Measure.quantile_neg hp0 (by linarith), huq2]
  have huq_neg2 : (μ.map Neg.neg).upperQuantile (1 - p) = (μ.map Neg.neg).quantile (1 - p) := by
    rw [← Measure.neg_def, Measure.upperQuantile_neg (by linarith) (by linarith),
      Measure.quantile_neg (by linarith) (by linarith), sub_sub_cancel, huq1]
  have hstep := leftOutsideProb_le_rightOutsideProb_map_inv hcont_neg hpos_neg hp0 hp1
    huq_neg1 huq_neg2
  have hleft : leftOutsideProb (μ.map Neg.neg) p = rightOutsideProb μ p :=
    leftOutsideProb_map_neg hp0 hp1 huq1 huq2
  have hmap_inv : (μ.map Neg.neg).map (·⁻¹) = (μ.map (·⁻¹)).map Neg.neg := by
    rw [Measure.map_map measurable_inv measurable_neg,
      Measure.map_map measurable_neg measurable_inv]
    congr 1; ext x; simp
  have : IsProbabilityMeasure (μ.map (·⁻¹)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).2 inferInstance
  have hanti_neg : StrictAntiOn (·⁻¹ : ℝ → ℝ) (Iio 0) := by
    intro x _ y hy hxy
    dsimp only
    rw [← neg_lt_neg_iff, neg_inv, neg_inv]
    exact inv_strictAnti₀ (neg_pos.mpr hy) (neg_lt_neg hxy)
  have huq_inv1 : (μ.map (·⁻¹)).upperQuantile p = (μ.map (·⁻¹)).quantile p := by
    rw [Measure.upperQuantile_map_of_antitoneOn ordConnected_Iio hneg
        hanti_neg.antitoneOn (continuousOn_inv₀.mono fun _ hx ↦ ne_of_lt hx) hp0 (by linarith),
      Measure.quantile_map_of_antitoneOn ordConnected_Iio hneg
        hanti_neg.antitoneOn (continuousOn_inv₀.mono fun _ hx ↦ ne_of_lt hx) hp0 (by linarith),
      huq2]
  have huq_inv2 : (μ.map (·⁻¹)).upperQuantile (1 - p) = (μ.map (·⁻¹)).quantile (1 - p) := by
    rw [Measure.upperQuantile_map_of_antitoneOn ordConnected_Iio hneg
        hanti_neg.antitoneOn (continuousOn_inv₀.mono fun _ hx ↦ ne_of_lt hx)
        (by linarith) (by linarith),
      Measure.quantile_map_of_antitoneOn ordConnected_Iio hneg
        hanti_neg.antitoneOn (continuousOn_inv₀.mono fun _ hx ↦ ne_of_lt hx)
        (by linarith) (by linarith),
      sub_sub_cancel, huq1]
  rw [hleft, hmap_inv, rightOutsideProb_map_neg hp0 hp1 huq_inv1 huq_inv2] at hstep
  exact hstep

/-- Key convexity inequality (Bernoulli / tangent line for `z ↦ z ^ (1/p)` at `z = 1`):
for `0 < p ≤ 1` and `0 < z`, `z ^ (1 / p) ≥ (1 / p) * z - 1 / p + 1`. -/
private lemma rpow_inv_ge_linear {p z : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hz : 0 < z) :
    (1 / p) * z - 1 / p + 1 ≤ z ^ (1 / p) := by
  have hr : 1 ≤ 1 / p := (one_le_div hp0).mpr hp1
  have h1 : ∀ x ∈ Ioi (0 : ℝ),
      (1 : ℝ) ^ (1 / p) + (1 / p) * (x - 1) ≤ x ^ (1 / p) := by
    intro x hx
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 / p)) (Icc x 1) :=
        (Real.continuous_rpow_const (by positivity)).continuousOn
      have hdiff : ∀ t ∈ Ioo x 1,
          HasDerivAt (fun t : ℝ ↦ t ^ (1 / p)) ((1 / p) * t ^ (1 / p - 1)) t := fun t ht ↦
        Real.hasDerivAt_rpow_const (Or.inl (hx.trans ht.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 / p))
        (fun t ↦ (1 / p) * t ^ (1 / p - 1)) hlt hcont hdiff
      have hcle : c ^ (1 / p - 1) ≤ 1 :=
        Real.rpow_le_one (hx.trans hc.1).le hc.2.le (sub_nonneg.mpr hr)
      have hslope_le : (1 ^ (1 / p) - x ^ (1 / p)) / (1 - x) ≤ 1 / p := by
        rw [← hslope]; nlinarith [div_pos one_pos hp0]
      rw [div_le_iff₀ (sub_pos.mpr hlt)] at hslope_le
      linarith
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 / p)) (Icc 1 x) :=
        (Real.continuous_rpow_const (by positivity)).continuousOn
      have hdiff : ∀ t ∈ Ioo 1 x,
          HasDerivAt (fun t : ℝ ↦ t ^ (1 / p)) ((1 / p) * t ^ (1 / p - 1)) t := fun t ht ↦
        Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans ht.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 / p))
        (fun t ↦ (1 / p) * t ^ (1 / p - 1)) hgt hcont hdiff
      have hcle : 1 ≤ c ^ (1 / p - 1) :=
        Real.one_le_rpow hc.1.le (sub_nonneg.mpr hr)
      have hslope_ge : 1 / p ≤ (x ^ (1 / p) - 1 ^ (1 / p)) / (x - 1) := by
        rw [← hslope]; nlinarith [div_pos one_pos hp0]
      rw [le_div_iff₀ (sub_pos.mpr hgt)] at hslope_ge
      linarith
  have hres := h1 z hz
  rw [Real.one_rpow] at hres
  linarith

private lemma log_ineq_pair [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    (hpos : ∀ᵐ x ∂μ, 0 < x) {a p : ℝ} (ha : 1 < a) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb μ p ≤ leftOutsideProb (μ.map (Real.logb a)) p ∧
      rightOutsideProb (μ.map (Real.logb a)) p ≤ rightOutsideProb μ p := by
  have h1 : 0 < μ.quantile p := quantile_pos_of_ae_pos hpos hp0 (by linarith)
  have h2 : 0 < μ.quantile (1 - p) := quantile_pos_of_ae_pos hpos (by linarith) (by linarith)
  refine ⟨?_, ?_⟩
  · rw [leftOutsideProb_map_logb_of_one_lt hcont hpos ha hp0 hp1,
      leftOutsideProb_eq_cdf_of_continuous_cdf μ hcont, leftFence_def]
    refine monotone_cdf μ ?_
    have hbern := rpow_inv_ge_linear hp0 (by linarith) (div_pos h1 h2)
    have hmul := mul_le_mul_of_nonneg_right hbern h2.le
    have hrhs : (μ.quantile p / μ.quantile (1 - p)) ^ (1 / p) * μ.quantile (1 - p) =
        (μ.quantile p / (μ.quantile (1 - p)) ^ (1 - p)) ^ (1 / p) := by
      rw [Real.div_rpow h1.le h2.le, Real.div_rpow h1.le (by positivity), ← Real.rpow_mul h2.le]
      have heq : (1 - p) * (1 / p) = 1 / p - 1 := by field_simp [hp0.ne']
      rw [heq, Real.rpow_sub h2, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos h2 (1 / p)).ne', h2.ne']
    rw [hrhs] at hmul
    refine le_trans ?_ hmul
    have : ((1 / p) * (μ.quantile p / μ.quantile (1 - p)) - 1 / p + 1) * μ.quantile (1 - p) =
        (1 / p) * μ.quantile p - ((1 - p) / p) * μ.quantile (1 - p) := by
      field_simp [hp0.ne', h2.ne']; ring
    linarith
  · rw [rightOutsideProb_map_logb_of_one_lt hpos ha hp0 hp1,
      rightOutsideProb_eq_one_sub_cdf, rightFence_def]
    have hbern := rpow_inv_ge_linear hp0 (by linarith) (div_pos h2 h1)
    have hmul := mul_le_mul_of_nonneg_right hbern h1.le
    have hrhs : (μ.quantile (1 - p) / μ.quantile p) ^ (1 / p) * μ.quantile p =
        (μ.quantile (1 - p) / (μ.quantile p) ^ (1 - p)) ^ (1 / p) := by
      rw [Real.div_rpow h2.le h1.le, Real.div_rpow h2.le (by positivity), ← Real.rpow_mul h1.le]
      have heq : (1 - p) * (1 / p) = 1 / p - 1 := by field_simp [hp0.ne']
      rw [heq, Real.rpow_sub h1, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos h1 (1 / p)).ne', h1.ne']
    rw [hrhs] at hmul
    have hcmp : (1 / p) * μ.quantile (1 - p) - ((1 - p) / p) * μ.quantile p ≤
        (μ.quantile (1 - p) / (μ.quantile p) ^ (1 - p)) ^ (1 / p) := by
      refine le_trans ?_ hmul
      have : ((1 / p) * (μ.quantile (1 - p) / μ.quantile p) - 1 / p + 1) * μ.quantile p =
          (1 / p) * μ.quantile (1 - p) - ((1 - p) / p) * μ.quantile p := by
        field_simp [hp0.ne', h1.ne']; ring
      linarith
    linarith [monotone_cdf μ hcmp]

private lemma continuous_cdf_map_const_rpow [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {a : ℝ} (ha : 1 < a) :
    Continuous (cdf (μ.map (a ^ ·))) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have heq : (cdf (μ.map (a ^ ·)) : ℝ → ℝ) =
      fun x ↦ if 0 < x then cdf μ (Real.logb a x) else 0 := by
    funext x
    rw [show Measure.map (a ^ · : ℝ → ℝ) μ = Measure.map (fun y ↦ a ^ id y) μ from rfl]
    rw [Measure.cdf_map _ _ (measurable_const.pow measurable_id).aemeasurable]
    split_ifs with hx
    · have hpre : ((fun y : ℝ ↦ a ^ id y) ⁻¹' Iic x) = Iic (Real.logb a x) := by
        ext y
        simp only [mem_preimage, mem_Iic, id_eq]
        constructor
        · intro hy
          rw [← Real.rpow_logb ha0 ha.ne' hx] at hy
          exact (Real.rpow_le_rpow_left_iff ha).mp hy
        · intro hy
          calc a ^ y ≤ a ^ Real.logb a x := Real.rpow_le_rpow_of_exponent_le ha.le hy
            _ = x := Real.rpow_logb ha0 ha.ne' hx
      rw [hpre, cdf_eq_real]
    · have hpre : ((fun y : ℝ ↦ a ^ id y) ⁻¹' Iic x) = ∅ := by
        ext y
        simp only [mem_preimage, mem_Iic, id_eq, mem_empty_iff_false, iff_false, not_le]
        exact (not_lt.mp hx).trans_lt (Real.rpow_pos_of_pos ha0 y)
      rw [hpre, measureReal_empty]
  rw [heq]
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hx] with y (hy : y < 0)
      rw [ite_eq_right (not_lt.mpr hy.le)])
  · rw [ContinuousAt, ite_eq_right (lt_irrefl (0 : ℝ))]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hbot : Tendsto (cdf μ) atBot (𝓝 0) := tendsto_cdf_atBot μ
    obtain ⟨M, hM⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds 0 hε))
    have haM : 0 < a ^ M := Real.rpow_pos_of_pos ha0 M
    filter_upwards [Iio_mem_nhds haM] with y hy
    by_cases hy0 : 0 < y
    · rw [ite_eq_left hy0]
      have hle : Real.logb a y ≤ M := by
        rw [← Real.rpow_le_rpow_left_iff ha, Real.rpow_logb ha0 ha.ne' hy0]
        exact hy.le
      exact hM _ hle
    · rw [ite_eq_right hy0]; simp [hε]
  · have hcl : ContinuousAt (fun y ↦ cdf μ (Real.logb a y)) x :=
      hcont.continuousAt.comp ((Real.continuousAt_log hx.ne').div_const (Real.log a))
    exact hcl.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      rw [ite_eq_left hy])

/-- **Corollary of e)** (Eqs. (12)–(13)): for a positive law `μ` with continuous CDF and `a > 1`,
`p_{L,p}(a^X) ≤ p_{L,p}(X) ≤ p_{L,p}(log_a X)` and
`p_{R,p}(log_a X) ≤ p_{R,p}(X) ≤ p_{R,p}(a^X)`. -/
theorem outsideProb_logb_rpow_base_gt_one [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    (hpos : ∀ᵐ x ∂μ, 0 < x) {a p : ℝ} (ha : 1 < a) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    (leftOutsideProb (μ.map (a ^ ·)) p ≤ leftOutsideProb μ p ∧
      leftOutsideProb μ p ≤ leftOutsideProb (μ.map (Real.logb a)) p) ∧
    (rightOutsideProb (μ.map (Real.logb a)) p ≤ rightOutsideProb μ p ∧
      rightOutsideProb μ p ≤ rightOutsideProb (μ.map (a ^ ·)) p) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have h1 := log_ineq_pair hcont hpos ha hp0 hp1
  have : IsProbabilityMeasure (μ.map (a ^ ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const.pow measurable_id).aemeasurable).2
      inferInstance
  have hpos_exp : ∀ᵐ x ∂(μ.map (a ^ ·)), 0 < x := by
    rw [show μ.map (a ^ · : ℝ → ℝ) = μ.map (fun x ↦ a ^ id x) from rfl]
    rw [ae_map_iff (measurable_const.pow measurable_id).aemeasurable measurableSet_Ioi]
    exact ae_of_all _ fun x ↦ Real.rpow_pos_of_pos ha0 x
  have h2 := log_ineq_pair (continuous_cdf_map_const_rpow hcont ha) hpos_exp ha hp0 hp1
  have hback : (μ.map (a ^ ·)).map (Real.logb a) = μ := by
    have hm : Measurable (fun x : ℝ ↦ a ^ x) :=
      (Real.continuous_const_rpow ha0.ne').measurable
    rw [Measure.map_map (aemeasurable_logb a) hm]
    have hid : Real.logb a ∘ (a ^ ·) = id := by ext x; exact Real.logb_rpow ha0 ha.ne'
    rw [hid, Measure.map_id]
  rw [hback] at h2
  exact ⟨⟨h2.1, h1.1⟩, ⟨h1.2, h2.2⟩⟩

/-- **Corollary of e)** (Eqs. (14)–(15)):
for a positive law `μ` with continuous CDF (and `upperQuantile = quantile` at `p, 1 - p`) and
`0 < a < 1`, all six inequalities hold. -/
theorem outsideProb_logb_rpow_base_lt_one [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    (hpos : ∀ᵐ x ∂μ, 0 < x) {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    (leftOutsideProb (μ.map (a ^ ·)) p ≤ rightOutsideProb μ p ∧
      leftOutsideProb (μ.map (fun x ↦ (a ^ x)⁻¹)) p ≤ leftOutsideProb μ p ∧
      leftOutsideProb μ p ≤ rightOutsideProb (μ.map (Real.logb a)) p) ∧
    (leftOutsideProb (μ.map (Real.logb a)) p ≤ rightOutsideProb μ p ∧
      rightOutsideProb μ p ≤ rightOutsideProb (μ.map (fun x ↦ (a ^ x)⁻¹)) p ∧
      leftOutsideProb μ p ≤ rightOutsideProb (μ.map (a ^ ·)) p) := by
  have hinv_a : 1 < a⁻¹ := one_lt_inv₀ ha0 |>.mpr ha1
  have hgt := outsideProb_logb_rpow_base_gt_one hcont hpos hinv_a hp0 hp1
  have hinv_pow : (fun x : ℝ ↦ (a ^ x)⁻¹) = (a⁻¹ ^ ·) := by
    ext x; rw [Real.inv_rpow ha0.le]
  have hlog_inv : (Real.logb a) = fun x ↦ -Real.logb a⁻¹ x := by
    ext x; simp [Real.logb, Real.log_inv, div_neg]
  have hmap_log : μ.map (Real.logb a) = (μ.map (Real.logb a⁻¹)).map Neg.neg := by
    rw [Measure.map_map measurable_neg (aemeasurable_logb a⁻¹)]
    congr 1
  have : IsProbabilityMeasure (μ.map (Real.logb a⁻¹)) :=
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_logb a⁻¹).aemeasurable).2 inferInstance
  have huq_la :
      (μ.map (Real.logb a⁻¹)).upperQuantile p = (μ.map (Real.logb a⁻¹)).quantile p ∧
      (μ.map (Real.logb a⁻¹)).upperQuantile (1 - p) = (μ.map (Real.logb a⁻¹)).quantile (1 - p) := by
    rw [map_logb_eq_map_const_mul_log]
    have : IsProbabilityMeasure (μ.map Real.log) :=
      (Measure.isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).2 inferInstance
    have hpos_l : 0 < (Real.log a⁻¹)⁻¹ := inv_pos.mpr (Real.log_pos hinv_a)
    obtain ⟨hl1, hl2⟩ := upperQuantile_log_eq hpos hp0 hp1 huq1 huq2
    exact ⟨by rw [Measure.upperQuantile_map_const_mul hpos_l.le hp0 (by linarith),
        Measure.quantile_map_const_mul hpos_l.le hp0 (by linarith), hl1],
      by rw [Measure.upperQuantile_map_const_mul hpos_l.le (by linarith) (by linarith),
        Measure.quantile_map_const_mul hpos_l.le (by linarith) (by linarith), hl2]⟩
  have hlogR : rightOutsideProb (μ.map (Real.logb a)) p =
      leftOutsideProb (μ.map (Real.logb a⁻¹)) p := by
    rw [hmap_log, rightOutsideProb_map_neg hp0 hp1 huq_la.1 huq_la.2]
  have hlogL : leftOutsideProb (μ.map (Real.logb a)) p =
      rightOutsideProb (μ.map (Real.logb a⁻¹)) p := by
    rw [hmap_log, leftOutsideProb_map_neg hp0 hp1 huq_la.1 huq_la.2]
  have h_aX_L : leftOutsideProb (μ.map (a ^ ·)) p ≤ rightOutsideProb μ p := by
    rw [leftOutsideProb_map_rpow_base_of_lt_one ha0 ha1 hp0 hp1 huq1 huq2,
      rightOutsideProb_eq_one_sub_cdf, rightFence_def]
    split_ifs with harg
    · have hcmp : (1 / p) * μ.quantile (1 - p) - ((1 - p) / p) * μ.quantile p ≤
          Real.logb a ((1 / p) * a ^ μ.quantile (1 - p) - ((1 - p) / p) * a ^ μ.quantile p) := by
        rw [Real.logb, le_div_iff_of_neg (Real.log_neg ha0 ha1)]
        have hexp : Real.exp (((1 / p) * μ.quantile (1 - p) -
            ((1 - p) / p) * μ.quantile p) * Real.log a) =
            a ^ ((1 / p) * μ.quantile (1 - p) - ((1 - p) / p) * μ.quantile p) := by
          rw [Real.rpow_def_of_pos ha0]; ring_nf
        rw [← Real.exp_le_exp, Real.exp_log harg, hexp]
        set z := a ^ (μ.quantile (1 - p) - μ.quantile p)
        have hz_pos : 0 < z := Real.rpow_pos_of_pos ha0 _
        have hbern := rpow_inv_ge_linear hp0 (by linarith) hz_pos
        have haq1 : 0 < a ^ μ.quantile p := Real.rpow_pos_of_pos ha0 _
        have hmul := mul_le_mul_of_nonneg_right hbern haq1.le
        have hlhs : ((1 / p) * z - 1 / p + 1) * a ^ μ.quantile p =
            (1 / p) * a ^ μ.quantile (1 - p) - ((1 - p) / p) * a ^ μ.quantile p := by
          dsimp [z]; rw [Real.rpow_sub ha0]; field_simp [hp0.ne', haq1.ne']; ring
        have hrhs : z ^ (1 / p) * a ^ μ.quantile p =
            a ^ ((1 / p) * μ.quantile (1 - p) - ((1 - p) / p) * μ.quantile p) := by
          dsimp [z]; rw [← Real.rpow_mul ha0.le, ← Real.rpow_add ha0]
          congr 1; field_simp [hp0.ne']; ring
        rwa [hlhs, hrhs] at hmul
      linarith [monotone_cdf μ hcmp]
    · exact sub_nonneg.mpr (cdf_le_one μ _)
  have h_aX_R : leftOutsideProb μ p ≤ rightOutsideProb (μ.map (a ^ ·)) p := by
    rw [rightOutsideProb_map_rpow_base_of_lt_one hcont ha0 ha1 hp0 hp1 huq1 huq2,
      leftOutsideProb_eq_cdf_of_continuous_cdf μ hcont, leftFence_def]
    refine monotone_cdf μ ?_
    have hqle : μ.quantile p ≤ μ.quantile (1 - p) :=
      μ.monotoneOn_quantile ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hpow : a ^ μ.quantile (1 - p) ≤ a ^ μ.quantile p :=
      Real.rpow_le_rpow_of_exponent_ge ha0 ha1.le hqle
    have harg :
        0 < (1 / p) * a ^ μ.quantile p - ((1 - p) / p) * a ^ μ.quantile (1 - p) := by
      have h1 : (1 / p) * a ^ μ.quantile p - ((1 - p) / p) * a ^ μ.quantile (1 - p) =
          a ^ μ.quantile p + ((1 - p) / p) * (a ^ μ.quantile p - a ^ μ.quantile (1 - p)) := by
        field_simp [hp0.ne']; ring
      rw [h1]
      have h2 : 0 ≤ ((1 - p) / p) * (a ^ μ.quantile p - a ^ μ.quantile (1 - p)) :=
        mul_nonneg (div_nonneg (by linarith) hp0.le) (sub_nonneg.mpr hpow)
      linarith [Real.rpow_pos_of_pos ha0 (μ.quantile p)]
    rw [Real.logb, le_div_iff_of_neg (Real.log_neg ha0 ha1)]
    have hexp : Real.exp (((1 / p) * μ.quantile p -
        ((1 - p) / p) * μ.quantile (1 - p)) * Real.log a) =
        a ^ ((1 / p) * μ.quantile p - ((1 - p) / p) * μ.quantile (1 - p)) := by
      rw [Real.rpow_def_of_pos ha0]; ring_nf
    rw [← Real.exp_le_exp, Real.exp_log harg, hexp]
    set z := a ^ (μ.quantile p - μ.quantile (1 - p))
    have hz_pos : 0 < z := Real.rpow_pos_of_pos ha0 _
    have hbern := rpow_inv_ge_linear hp0 (by linarith) hz_pos
    have haq2 : 0 < a ^ μ.quantile (1 - p) := Real.rpow_pos_of_pos ha0 _
    have hmul := mul_le_mul_of_nonneg_right hbern haq2.le
    have hlhs : ((1 / p) * z - 1 / p + 1) * a ^ μ.quantile (1 - p) =
        (1 / p) * a ^ μ.quantile p - ((1 - p) / p) * a ^ μ.quantile (1 - p) := by
      dsimp [z]; rw [Real.rpow_sub ha0]; field_simp [hp0.ne', haq2.ne']; ring
    have hrhs : z ^ (1 / p) * a ^ μ.quantile (1 - p) =
        a ^ ((1 / p) * μ.quantile p - ((1 - p) / p) * μ.quantile (1 - p)) := by
      dsimp [z]; rw [← Real.rpow_mul ha0.le, ← Real.rpow_add ha0]
      congr 1; field_simp [hp0.ne']; ring
    rwa [hlhs, hrhs] at hmul
  rw [hinv_pow, hlogR, hlogL]
  exact ⟨⟨h_aX_L, hgt.1.1, hgt.1.2⟩, ⟨hgt.2.1, hgt.2.2, h_aX_R⟩⟩

/-- Key power-mean monotonicity lemma (used in Theorem 3(a)): for `0 < p ≤ 1/2`, `z ≥ 1`, and
`0 < α₁ ≤ α₂`,
`((1/p) z^{α₂} - (1-p)/p)^{1/α₂} ≤ ((1/p) z^{α₁} - (1-p)/p)^{1/α₁}`. -/
private lemma rpow_rightFence_anti {p z α₁ α₂ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hz : 1 ≤ z) (hα1 : 0 < α₁) (hα12 : α₁ ≤ α₂) :
    ((1 / p) * z ^ α₂ - (1 - p) / p) ^ (1 / α₂) ≤
      ((1 / p) * z ^ α₁ - (1 - p) / p) ^ (1 / α₁) := by
  have hα2 : 0 < α₂ := hα1.trans_le hα12
  set r := α₂ / α₁
  have hr : 1 ≤ r := (one_le_div hα1).mpr hα12
  set w := z ^ α₁
  have hw : 1 ≤ w := Real.one_le_rpow hz hα1.le
  have hbase1 : 1 ≤ (1 / p) * w - (1 - p) / p := by
    have : (1 / p) * w - (1 - p) / p = w + ((1 - p) / p) * (w - 1) := by
      field_simp [hp0.ne']; ring
    rw [this]
    have : 0 ≤ ((1 - p) / p) * (w - 1) := mul_nonneg (div_nonneg (by linarith) hp0.le) (by linarith)
    linarith
  have hwr : w ^ r = z ^ α₂ := by
    dsimp [w, r]; rw [← Real.rpow_mul (zero_le_one.trans hz), mul_div_cancel₀ _ hα1.ne']
  have hconv : w ^ r ≤ p * ((1 / p) * w - (1 - p) / p) ^ r + (1 - p) * (1 : ℝ) ^ r := by
    have hc := convexOn_rpow hr
    have hcomb : p * ((1 / p) * w - (1 - p) / p) + (1 - p) * 1 = w := by
      field_simp [hp0.ne']; ring
    have h := hc.2 (show (1 / p) * w - (1 - p) / p ∈ Ici (0 : ℝ) from zero_le_one.trans hbase1)
      (show (1 : ℝ) ∈ Ici (0 : ℝ) from zero_le_one) hp0.le (by linarith : 0 ≤ 1 - p) (by ring)
    simpa only [smul_eq_mul, hcomb] using h
  rw [Real.one_rpow, mul_one, hwr] at hconv
  have hkey : (1 / p) * z ^ α₂ - (1 - p) / p ≤ ((1 / p) * w - (1 - p) / p) ^ r := by
    have h1 : z ^ α₂ - (1 - p) ≤ p * ((1 / p) * w - (1 - p) / p) ^ r := by linarith
    calc (1 / p) * z ^ α₂ - (1 - p) / p = (z ^ α₂ - (1 - p)) / p := by field_simp [hp0.ne']
      _ ≤ (p * ((1 / p) * w - (1 - p) / p) ^ r) / p := div_le_div_of_nonneg_right h1 hp0.le
      _ = ((1 / p) * w - (1 - p) / p) ^ r := by field_simp [hp0.ne']
  have hbase2 : 1 ≤ (1 / p) * z ^ α₂ - (1 - p) / p := by
    have hz2 : 1 ≤ z ^ α₂ := Real.one_le_rpow hz hα2.le
    have : (1 / p) * z ^ α₂ - (1 - p) / p = z ^ α₂ + ((1 - p) / p) * (z ^ α₂ - 1) := by
      field_simp [hp0.ne']; ring
    rw [this]; nlinarith [div_nonneg (by linarith : 0 ≤ 1 - p) hp0.le]
  calc ((1 / p) * z ^ α₂ - (1 - p) / p) ^ (1 / α₂)
      ≤ (((1 / p) * w - (1 - p) / p) ^ r) ^ (1 / α₂) :=
        Real.rpow_le_rpow (by linarith) hkey (by positivity)
    _ = ((1 / p) * w - (1 - p) / p) ^ (1 / α₁) := by
        rw [← Real.rpow_mul (by linarith)]; congr 1; dsimp [r]; field_simp [hα1.ne', hα2.ne']

/-- Dual concavity inequality for left fences (Theorem 3(a)): for `0 < p ≤ 1/2`, `z ≥ 1`, and
`0 < α₁ ≤ α₂`, if `(1/p) - ((1-p)/p) z^{α₂} > 0`, then
`((1/p) - ((1-p)/p) z^{α₂})^{1/α₂} ≤ ((1/p) - ((1-p)/p) z^{α₁})^{1/α₁}`. -/
private lemma rpow_leftFence_anti {p z α₁ α₂ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hz : 1 ≤ z) (hα1 : 0 < α₁) (hα12 : α₁ ≤ α₂)
    (hpos2 : 0 < (1 / p) - ((1 - p) / p) * z ^ α₂) :
    ((1 / p) - ((1 - p) / p) * z ^ α₂) ^ (1 / α₂) ≤
      ((1 / p) - ((1 - p) / p) * z ^ α₁) ^ (1 / α₁) := by
  have hα2 : 0 < α₂ := hα1.trans_le hα12
  set r := α₂ / α₁
  have hr : 1 ≤ r := (one_le_div hα1).mpr hα12
  set w := z ^ α₁
  have hw : 1 ≤ w := Real.one_le_rpow hz hα1.le
  have hwr : w ^ r = z ^ α₂ := by
    dsimp [w, r]; rw [← Real.rpow_mul (zero_le_one.trans hz), mul_div_cancel₀ _ hα1.ne']
  have hpos1 : 0 < (1 / p) - ((1 - p) / p) * w := by
    have hwle : w ≤ z ^ α₂ := by
      rw [← hwr]
      have h1 : w ^ (1 : ℝ) ≤ w ^ r := Real.rpow_le_rpow_of_exponent_le hw hr
      rwa [Real.rpow_one] at h1
    have : ((1 - p) / p) * w ≤ ((1 - p) / p) * z ^ α₂ :=
      mul_le_mul_of_nonneg_left hwle (div_nonneg (by linarith) hp0.le)
    linarith
  have hconv : (1 : ℝ) ^ r ≤ p * ((1 / p) - ((1 - p) / p) * w) ^ r + (1 - p) * w ^ r := by
    have hc := convexOn_rpow hr
    have hcomb : p * ((1 / p) - ((1 - p) / p) * w) + (1 - p) * w = 1 := by
      field_simp [hp0.ne']; ring
    have h := hc.2 (show (1 / p) - ((1 - p) / p) * w ∈ Ici (0 : ℝ) from hpos1.le)
      (show w ∈ Ici (0 : ℝ) from zero_le_one.trans hw) hp0.le (by linarith : 0 ≤ 1 - p) (by ring)
    simpa only [smul_eq_mul, hcomb] using h
  rw [Real.one_rpow, hwr] at hconv
  have hkey : (1 / p) - ((1 - p) / p) * z ^ α₂ ≤ ((1 / p) - ((1 - p) / p) * w) ^ r := by
    have h1 : 1 - (1 - p) * z ^ α₂ ≤ p * ((1 / p) - ((1 - p) / p) * w) ^ r := by linarith
    calc (1 / p) - ((1 - p) / p) * z ^ α₂ = (1 - (1 - p) * z ^ α₂) / p := by field_simp [hp0.ne']
      _ ≤ (p * ((1 / p) - ((1 - p) / p) * w) ^ r) / p := div_le_div_of_nonneg_right h1 hp0.le
      _ = ((1 / p) - ((1 - p) / p) * w) ^ r := by field_simp [hp0.ne']
  calc ((1 / p) - ((1 - p) / p) * z ^ α₂) ^ (1 / α₂)
      ≤ (((1 / p) - ((1 - p) / p) * w) ^ r) ^ (1 / α₂) :=
        Real.rpow_le_rpow hpos2.le hkey (by positivity)
    _ = ((1 / p) - ((1 - p) / p) * w) ^ (1 / α₁) := by
        rw [← Real.rpow_mul hpos1.le]; congr 1; dsimp [r]; field_simp [hα1.ne', hα2.ne']

/-- **Theorem 3(a)** (Eq. (16)): for a positive law `μ` with
continuous CDF and `0 < α₁ ≤ α₂`,
`p_{L,p}(X^{α₂}) ≤ p_{L,p}(X^{α₁})` and `p_{R,p}(X^{α₁}) ≤ p_{R,p}(X^{α₂})`. -/
theorem outsideProb_rpow_monotone [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    (hpos : ∀ᵐ x ∂μ, 0 < x) {α₁ α₂ p : ℝ} (hα1 : 0 < α₁) (hα12 : α₁ ≤ α₂)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (μ.map (· ^ α₂)) p ≤ leftOutsideProb (μ.map (· ^ α₁)) p ∧
      rightOutsideProb (μ.map (· ^ α₁)) p ≤ rightOutsideProb (μ.map (· ^ α₂)) p := by
  have hα2 : 0 < α₂ := hα1.trans_le hα12
  have hq1 : 0 < μ.quantile p := quantile_pos_of_ae_pos hpos hp0 (by linarith)
  have hq2 : 0 < μ.quantile (1 - p) := quantile_pos_of_ae_pos hpos (by linarith) (by linarith)
  have hqle : μ.quantile p ≤ μ.quantile (1 - p) :=
    μ.monotoneOn_quantile ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  set z := μ.quantile (1 - p) / μ.quantile p
  have hz : 1 ≤ z := (one_le_div hq1).mpr hqle
  refine ⟨?_, ?_⟩
  · rw [leftOutsideProb_map_rpow_of_pos hcont hpos hα2 hp0 hp1,
      leftOutsideProb_map_rpow_of_pos hcont hpos hα1 hp0 hp1]
    have hfac2 : (1 / p) * (μ.quantile p) ^ α₂ - ((1 - p) / p) * (μ.quantile (1 - p)) ^ α₂ =
        (μ.quantile p) ^ α₂ * ((1 / p) - ((1 - p) / p) * z ^ α₂) := by
      dsimp [z]; rw [Real.div_rpow hq2.le hq1.le]
      field_simp [(Real.rpow_pos_of_pos hq1 α₂).ne']
    have hfac1 : (1 / p) * (μ.quantile p) ^ α₁ - ((1 - p) / p) * (μ.quantile (1 - p)) ^ α₁ =
        (μ.quantile p) ^ α₁ * ((1 / p) - ((1 - p) / p) * z ^ α₁) := by
      dsimp [z]; rw [Real.div_rpow hq2.le hq1.le]
      field_simp [(Real.rpow_pos_of_pos hq1 α₁).ne']
    split_ifs with h2 h1
    · refine monotone_cdf μ ?_
      have hpos2 : 0 < (1 / p) - ((1 - p) / p) * z ^ α₂ := by
        rw [hfac2] at h2; exact pos_of_mul_pos_right h2 (Real.rpow_pos_of_pos hq1 α₂).le
      have hpos1 : 0 < (1 / p) - ((1 - p) / p) * z ^ α₁ := by
        rw [hfac1] at h1; exact pos_of_mul_pos_right h1 (Real.rpow_pos_of_pos hq1 α₁).le
      rw [hfac2, hfac1,
        Real.mul_rpow (Real.rpow_pos_of_pos hq1 α₂).le hpos2.le,
        Real.mul_rpow (Real.rpow_pos_of_pos hq1 α₁).le hpos1.le,
        ← Real.rpow_mul hq1.le, mul_one_div_cancel hα2.ne', Real.rpow_one,
        ← Real.rpow_mul hq1.le, mul_one_div_cancel hα1.ne', Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (rpow_leftFence_anti hp0 hp1 hz hα1 hα12 hpos2) hq1.le
    · exfalso
      have hpos2 : 0 < (1 / p) - ((1 - p) / p) * z ^ α₂ := by
        rw [hfac2] at h2; exact pos_of_mul_pos_right h2 (Real.rpow_pos_of_pos hq1 α₂).le
      have hzle : z ^ α₁ ≤ z ^ α₂ := Real.rpow_le_rpow_of_exponent_le hz hα12
      have hpos1 : 0 < (1 / p) - ((1 - p) / p) * z ^ α₁ := by
        have hmul : ((1 - p) / p) * z ^ α₁ ≤ ((1 - p) / p) * z ^ α₂ :=
          mul_le_mul_of_nonneg_left hzle (div_nonneg (by linarith) hp0.le)
        linarith
      exact h1 (hfac1 ▸ mul_pos (Real.rpow_pos_of_pos hq1 α₁) hpos1)
    · exact cdf_nonneg μ _
    · exact le_rfl
  · rw [rightOutsideProb_map_rpow_of_pos hpos hα1 hp0 hp1,
      rightOutsideProb_map_rpow_of_pos hpos hα2 hp0 hp1]
    have hfac2 : (1 / p) * (μ.quantile (1 - p)) ^ α₂ - ((1 - p) / p) * (μ.quantile p) ^ α₂ =
        (μ.quantile p) ^ α₂ * ((1 / p) * z ^ α₂ - (1 - p) / p) := by
      dsimp [z]; rw [Real.div_rpow hq2.le hq1.le]
      field_simp [(Real.rpow_pos_of_pos hq1 α₂).ne']
    have hfac1 : (1 / p) * (μ.quantile (1 - p)) ^ α₁ - ((1 - p) / p) * (μ.quantile p) ^ α₁ =
        (μ.quantile p) ^ α₁ * ((1 / p) * z ^ α₁ - (1 - p) / p) := by
      dsimp [z]; rw [Real.div_rpow hq2.le hq1.le]
      field_simp [(Real.rpow_pos_of_pos hq1 α₁).ne']
    have hz1 : 1 ≤ z ^ α₁ := Real.one_le_rpow hz hα1.le
    have hz2 : 1 ≤ z ^ α₂ := Real.one_le_rpow hz hα2.le
    have hnn1 : 0 ≤ (1 / p) * z ^ α₁ - (1 - p) / p := by
      have hrew : (1 / p) * z ^ α₁ - (1 - p) / p = z ^ α₁ + ((1 - p) / p) * (z ^ α₁ - 1) := by
        field_simp [hp0.ne']; ring
      rw [hrew]; nlinarith [div_nonneg (by linarith : 0 ≤ 1 - p) hp0.le]
    have hnn2 : 0 ≤ (1 / p) * z ^ α₂ - (1 - p) / p := by
      have hrew : (1 / p) * z ^ α₂ - (1 - p) / p = z ^ α₂ + ((1 - p) / p) * (z ^ α₂ - 1) := by
        field_simp [hp0.ne']; ring
      rw [hrew]; nlinarith [div_nonneg (by linarith : 0 ≤ 1 - p) hp0.le]
    have hcmp :
        ((1 / p) * (μ.quantile (1 - p)) ^ α₂ - ((1 - p) / p) * (μ.quantile p) ^ α₂) ^ (1 / α₂) ≤
        ((1 / p) * (μ.quantile (1 - p)) ^ α₁ - ((1 - p) / p) * (μ.quantile p) ^ α₁) ^ (1 / α₁) := by
      rw [hfac2, hfac1,
        Real.mul_rpow (Real.rpow_pos_of_pos hq1 α₂).le hnn2,
        Real.mul_rpow (Real.rpow_pos_of_pos hq1 α₁).le hnn1,
        ← Real.rpow_mul hq1.le, mul_one_div_cancel hα2.ne', Real.rpow_one,
        ← Real.rpow_mul hq1.le, mul_one_div_cancel hα1.ne', Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (rpow_rightFence_anti hp0 hp1 hz hα1 hα12) hq1.le
    linarith [monotone_cdf μ hcmp]

/-- **Theorem 3(b)** (Eq. (17)): for a positive law `μ` with
continuous CDF, `α > 1`, and `(1 - p)⁻¹ ≤ (F^←(1-p) / F^←(p))^α`, we have
`p_{L,p}(X^α) = 0` and `p_{R,p}(X^{1/α}) ≤ p_{R,p}(X) ≤ p_{R,p}(X^α)`. -/
theorem leftOutsideProb_rpow_eq_zero_and_right_chain [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (hpos : ∀ᵐ x ∂μ, 0 < x)
    {α p : ℝ} (hα : 1 < α) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hcond : 1 / (1 - p) ≤ (μ.quantile (1 - p) / μ.quantile p) ^ α) :
    leftOutsideProb (μ.map (· ^ α)) p = 0 ∧
      rightOutsideProb (μ.map (· ^ (1 / α))) p ≤ rightOutsideProb μ p ∧
      rightOutsideProb μ p ≤ rightOutsideProb (μ.map (· ^ α)) p := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hq1 : 0 < μ.quantile p := quantile_pos_of_ae_pos hpos hp0 (by linarith)
  have hq2 : 0 < μ.quantile (1 - p) := quantile_pos_of_ae_pos hpos (by linarith) (by linarith)
  have hleft : leftOutsideProb (μ.map (· ^ α)) p = 0 := by
    rw [leftOutsideProb_map_rpow_of_pos hcont hpos hα0 hp0 hp1, ite_eq_right]
    intro hlt
    exfalso
    rw [Real.div_rpow hq2.le hq1.le,
      div_le_div_iff₀ (by linarith) (Real.rpow_pos_of_pos hq1 α)] at hcond
    have hnum : (1 / p) * (μ.quantile p) ^ α - ((1 - p) / p) * (μ.quantile (1 - p)) ^ α =
        ((μ.quantile p) ^ α - (1 - p) * (μ.quantile (1 - p)) ^ α) / p := by
      field_simp [hp0.ne']
    rw [hnum] at hlt
    have hnonpos : ((μ.quantile p) ^ α - (1 - p) * (μ.quantile (1 - p)) ^ α) / p ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hp0.le
    exact hlt.not_ge hnonpos
  have h1 :
      rightOutsideProb (μ.map (· ^ (1 / α))) p ≤ rightOutsideProb (μ.map (· ^ (1 : ℝ))) p :=
    (outsideProb_rpow_monotone hcont hpos (by positivity)
      ((div_le_one hα0).mpr hα.le) hp0 hp1).2
  have h2 : rightOutsideProb (μ.map (· ^ (1 : ℝ))) p ≤ rightOutsideProb (μ.map (· ^ α)) p :=
    (outsideProb_rpow_monotone hcont hpos zero_lt_one hα.le hp0 hp1).2
  have hmap1 : μ.map (· ^ (1 : ℝ)) = μ := by
    have : (fun x : ℝ ↦ x ^ (1 : ℝ)) = id := by ext x; simp
    rw [this, Measure.map_id]
  rw [hmap1] at h1 h2
  exact ⟨hleft, h1, h2⟩

/-- **Theorem 3(c)** (Eq. (18)): for a positive law `μ` with
continuous CDF and `α > 1`, `p_{L,p}(X^α) ≤ p_{L,p}(X) ≤ p_{L,p}(X^{1/α})`.
(Note: the paper's extra claim `p_{R,p}(X^α) = 0` under `(F^←(1-p)/F^←(p))^α ≤ (1-p)⁻¹` is false;
see `Errata.lean` for a counterexample on `Uniform(1, 2)` and `README.md`.) -/
theorem leftOutsideProb_rpow_chain [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    (hpos : ∀ᵐ x ∂μ, 0 < x) {α p : ℝ} (hα : 1 < α) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (μ.map (· ^ α)) p ≤ leftOutsideProb μ p ∧
      leftOutsideProb μ p ≤ leftOutsideProb (μ.map (· ^ (1 / α))) p := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1 : leftOutsideProb (μ.map (· ^ α)) p ≤ leftOutsideProb (μ.map (· ^ (1 : ℝ))) p :=
    (outsideProb_rpow_monotone hcont hpos zero_lt_one hα.le hp0 hp1).1
  have h2 :
      leftOutsideProb (μ.map (· ^ (1 : ℝ))) p ≤ leftOutsideProb (μ.map (· ^ (1 / α))) p :=
    (outsideProb_rpow_monotone hcont hpos (by positivity)
      ((div_le_one hα0).mpr hα.le) hp0 hp1).1
  have hmap1 : μ.map (· ^ (1 : ℝ)) = μ := by
    have : (fun x : ℝ ↦ x ^ (1 : ℝ)) = id := by ext x; simp
    rw [this, Measure.map_id]
  rw [hmap1] at h1 h2
  exact ⟨h1, h2⟩

end CorollariesAndPowerTheorem

end Papers.arxiv_1902_03810

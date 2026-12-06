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

public import PaperLib.Probability.Distributions.Burr
public import PaperLib.Probability.Distributions.Frechet
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_1902_03810.Invariance
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.LogLogistic.Basic
public import TauCeti.Probability.Distributions.Logistic.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import TauCeti.Probability.Distributions.LogLogistic.Quantile
import TauCeti.Probability.Distributions.Logistic.Quantile
import TauCeti.Probability.Distributions.Weibull.Quantile
import TauCeti.Probability.Distributions.Weibull.Scaling
import TauCeti.Probability.Quantile.Map

/-!
# Explicit $p$-Outside Probabilities: Extreme-Value, Logistic, and Burr Laws
# (Section 3, Part 2)

This module computes the exact closed-form left and right $p$-outside probabilities for the second
group of distributions in Section 3 of Pavlina Jordanova,
*Tails and probabilities for $p$-outside values* (`arXiv:1902.03810`):

1. **Fréchet distribution (`frechetScaleMeasure α s`, $\alpha, s > 0$)**:
   quantile formula, left $p$-outside probability with shape threshold $\alpha_0(p)$, and right
   $p$-outside probability $1 - \exp(-R^{-\alpha})$ (repaired from the source formula omitting
   $1 - \dots$; see `README.md`, `## Formalization Notes`).
2. **Negative Weibull distribution (`(weibullMeasure α σ).map (μ - ·)`, $\alpha, \sigma > 0$)**:
   exact left formula (Eq. (21)) and right formula with threshold $\alpha_1(p)$.
3. **Gumbel distribution (`gumbelMeasure μ σ`, $\sigma > 0$)**:
   exact left $p$-outside probability $(1 - p)^{(\log p / \log (1 - p))^{1/p}}$ (repaired from the
   source base $p$; see `README.md`) and right $p$-outside probability
   $1 - p^{(\log (1 - p) / \log p)^{1/p}}$.
4. **Logistic distribution (`logisticMeasure μ σ`, $\sigma > 0$)**:
   symmetry $p_{L,p} = p_{R,p} = (1 + ((1 - p)/p)^{(2 - p)/p})^{-1}$ and exact quartile value
   $p_{R,0.25} = (1 + 3^7)^{-1} = 1 / 2188$ (repaired from $(1 + 3^5)^{-1}$; see `README.md`).
5. **Log-logistic distribution (`(logLogisticMeasure σ α).map (· + μ)`, $\sigma, \alpha > 0$)**:
   exact right formula (Eq. (23)) and left formula with repaired threshold
   $2(\log_{1-p}(p) - 1) < \alpha$ (see `README.md`).
6. **Burr Type XII distribution (`(burrMeasure α τ s).map (· + μ)`, $\alpha, \tau, s > 0$)**:
   exact left and right $p$-outside probabilities (Eq. (24)) for all $p \in (0, 1/2]$.
7. **Reverse Burr distribution (`(burrMeasure α τ (δ ^ (1 / τ) * σ⁻¹)).map (fun y ↦ μ - y⁻¹)`)**:
   exact CDF Eq. (25) ($1 - (\delta / (\delta + ((\mu - x)/\sigma)^{-\tau}))^\alpha$), exact
   left formula, and right formula with repaired positive subtraction order inside
   $(\dots)^{-\tau}$ (see `README.md`).
-/

public section

noncomputable section

namespace Papers.arxiv_1902_03810

open MeasureTheory ProbabilityTheory Real Set Filter Topology TauCeti.Probability
open scoped ENNReal

/-! ### 1. Fréchet Distribution -/

section FrechetCase

/-- Strict monotonicity of the CDF of `frechetScaleMeasure α s` on `(0, ∞)` (`α, s > 0`). -/
theorem strictMonoOn_cdf_frechetScaleMeasure {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    StrictMonoOn (cdf (frechetScaleMeasure α s)) (Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  rw [cdf_frechetScaleMeasure_of_pos hα hs ha0, cdf_frechetScaleMeasure_of_pos hα hs hb0]
  refine Real.exp_lt_exp.mpr (neg_lt_neg ?_)
  exact Real.rpow_lt_rpow_of_neg (div_pos ha0 hs) (div_lt_div_of_pos_right hab hs)
    (neg_lt_zero.mpr hα)

/-- Closed-form lower quantile of `frechetScaleMeasure α s` (`α, s > 0`) at `u ∈ (0, 1)`:
`(frechetScaleMeasure α s).quantile u = s * (-log u) ^ (-1 / α)`. -/
theorem quantile_frechetScaleMeasure {α s u : ℝ} (hα : 0 < α) (hs : 0 < s) (hu : u ∈ Ioo 0 1) :
    (frechetScaleMeasure α s).quantile u = s * (-Real.log u) ^ (-1 / α) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α s) :=
    isProbabilityMeasure_frechetScaleMeasure hα hs
  have hlog : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  set q : ℝ := s * (-Real.log u) ^ (-1 / α)
  have hq_pos : 0 < q := mul_pos hs (Real.rpow_pos_of_pos hlog _)
  have hcdf_q : cdf (frechetScaleMeasure α s) q = u := by
    rw [cdf_frechetScaleMeasure_of_pos hα hs hq_pos, mul_div_cancel_left₀ _ hs.ne',
      ← Real.rpow_mul hlog.le, show (-1 / α) * (-α) = 1 by field_simp [hα.ne'], Real.rpow_one,
      neg_neg, Real.exp_log hu.1]
  exact (Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn (frechetScaleMeasure α s)
    ordConnected_Ioi (ae_pos_frechetScaleMeasure α s) (continuous_cdf_frechetScaleMeasure hα hs)
    (strictMonoOn_cdf_frechetScaleMeasure hα hs) hu).mpr ⟨hq_pos, hcdf_q⟩

/-- Theoretical $p$-left fence of `frechetScaleMeasure α 1` (`α > 0`, `p ∈ (0, 1/2]`). -/
theorem leftFence_frechetScaleMeasure_one {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftFence (frechetScaleMeasure α 1) p =
      (1 / p) * (-Real.log p) ^ (-1 / α) +
        (1 - 1 / p) * (-Real.log (1 - p)) ^ (-1 / α) := by
  rw [leftFence_def, quantile_frechetScaleMeasure hα one_pos ⟨hp0, by linarith⟩,
    quantile_frechetScaleMeasure hα one_pos ⟨by linarith, by linarith⟩]
  field_simp [hp0.ne']
  ring

/-- Theoretical $p$-right fence of `frechetScaleMeasure α 1` (`α > 0`, `p ∈ (0, 1/2]`). -/
theorem rightFence_frechetScaleMeasure_one {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightFence (frechetScaleMeasure α 1) p =
      (1 / p) * (-Real.log (1 - p)) ^ (-1 / α) -
        ((1 - p) / p) * (-Real.log p) ^ (-1 / α) := by
  rw [rightFence_def, quantile_frechetScaleMeasure hα one_pos ⟨hp0, by linarith⟩,
    quantile_frechetScaleMeasure hα one_pos ⟨by linarith, by linarith⟩, one_mul, one_mul]

/-- Scale invariance of `frechetScaleMeasure α s`: `(frechetScaleMeasure α 1).map (s * ·) =
frechetScaleMeasure α s` for `α, s > 0`. -/
theorem map_const_mul_frechetScaleMeasure_one {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    (frechetScaleMeasure α 1).map (s * ·) = frechetScaleMeasure α s := by
  have hw : weibullMeasure α s⁻¹ = (weibullMeasure α 1).map (fun x ↦ s⁻¹ * x) := by
    simpa using (weibullMeasure_map_const_mul (inv_pos.mpr hs) α 1).symm
  rw [frechetScaleMeasure_eq_map_inv_weibullMeasure hα one_pos,
    frechetScaleMeasure_eq_map_inv_weibullMeasure hα hs, inv_one, hw,
    Measure.map_map (measurable_const_mul s) measurable_inv,
    Measure.map_map measurable_inv (measurable_const_mul s⁻¹)]
  congr 1; ext x
  simp only [Function.comp_apply, mul_inv_rev, inv_inv, mul_comm]

private lemma unit_sub_log_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    0 < 1 - p ∧ 1 - p < 1 ∧ p < 1 ∧ 0 < -Real.log p ∧ 0 < -Real.log (1 - p) ∧
      Real.log (1 - p) < 0 := by
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hp_lt1 : p < 1 := by linarith
  exact ⟨h1p0, h1p1, hp_lt1, neg_pos.mpr (Real.log_neg hp0 hp_lt1),
    neg_pos.mpr (Real.log_neg h1p0 h1p1), Real.log_neg h1p0 h1p1⟩

/-- Section 3 (Fréchet), left: for `α, s > 0` and `p ∈ (0, 1/2]`,
`leftOutsideProb (frechetScaleMeasure α s) p` equals
`exp (-((1/p) (-log p)^{-1/α} + (1 - 1/p) (-log (1 - p))^{-1/α})^{-α})` when
`α > -log (log p / log (1 - p)) / log (1 - p)`, and `0` otherwise. -/
theorem leftOutsideProb_frechetScaleMeasure {α s p : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (frechetScaleMeasure α s) p =
      if -Real.log (Real.log p / Real.log (1 - p)) / Real.log (1 - p) < α then
        Real.exp (-((1 / p) * (-Real.log p) ^ (-1 / α) +
          (1 - 1 / p) * (-Real.log (1 - p)) ^ (-1 / α)) ^ (-α))
      else 0 := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α 1) :=
    isProbabilityMeasure_frechetScaleMeasure hα one_pos
  rw [← map_const_mul_frechetScaleMeasure_one hα hs,
    leftOutsideProb_map_const_mul_pos hs hp0 hp1,
    leftOutsideProb_eq_cdf_of_continuous_cdf _ (continuous_cdf_frechetScaleMeasure hα one_pos),
    leftFence_frechetScaleMeasure_one hα hp0 hp1, cdf_frechetScaleMeasure_eq hα one_pos]
  obtain ⟨h1p0, _, _, hlp, hl1p, hlog1p_neg⟩ := unit_sub_log_bounds hp0 hp1
  have hiff : 0 < (1 / p) * (-Real.log p) ^ (-1 / α) +
      (1 - 1 / p) * (-Real.log (1 - p)) ^ (-1 / α) ↔
      -Real.log (Real.log p / Real.log (1 - p)) / Real.log (1 - p) < α := by
    have hmul : 0 < (1 / p) * (-Real.log p) ^ (-1 / α) +
        (1 - 1 / p) * (-Real.log (1 - p)) ^ (-1 / α) ↔
        (1 - p) * (-Real.log (1 - p)) ^ (-1 / α) < (-Real.log p) ^ (-1 / α) := by
      have hid : (1 / p) * (-Real.log p) ^ (-1 / α) +
          (1 - 1 / p) * (-Real.log (1 - p)) ^ (-1 / α) =
          ((-Real.log p) ^ (-1 / α) - (1 - p) * (-Real.log (1 - p)) ^ (-1 / α)) / p := by
        field_simp [hp0.ne']; ring
      rw [hid, div_pos_iff_of_pos_right hp0, sub_pos]
    have hpow : (1 - p) * (-Real.log (1 - p)) ^ (-1 / α) < (-Real.log p) ^ (-1 / α) ↔
        (-Real.log p) / (-Real.log (1 - p)) < (1 - p) ^ (-α) := by
      have h1 : (-Real.log (1 - p)) ^ (-1 / α) = ((-Real.log (1 - p)) ^ (1 / α))⁻¹ := by
        rw [neg_div, Real.rpow_neg hl1p.le]
      have h2 : (-Real.log p) ^ (-1 / α) = ((-Real.log p) ^ (1 / α))⁻¹ := by
        rw [neg_div, Real.rpow_neg hlp.le]
      rw [h1, h2, ← div_eq_mul_inv,
        div_lt_iff₀ (Real.rpow_pos_of_pos hl1p (1 / α)),
        inv_mul_eq_div, lt_div_iff₀ (Real.rpow_pos_of_pos hlp (1 / α))]
      constructor
      · intro hlt
        have hd : ((-Real.log p) / (-Real.log (1 - p))) ^ (1 / α) < (1 - p)⁻¹ := by
          rw [Real.div_rpow hlp.le hl1p.le, div_lt_iff₀ (Real.rpow_pos_of_pos hl1p (1 / α))]
          exact (lt_inv_mul_iff₀ h1p0).mpr (by linarith)
        have hp_pos := Real.rpow_lt_rpow (by positivity) hd hα
        rwa [← Real.rpow_mul (div_nonneg hlp.le hl1p.le),
          one_div_mul_cancel hα.ne', Real.rpow_one, Real.inv_rpow h1p0.le,
          ← Real.rpow_neg h1p0.le] at hp_pos
      · intro hlt
        have hp_pos := Real.rpow_lt_rpow (div_nonneg hlp.le hl1p.le) hlt (one_div_pos.mpr hα)
        rw [← Real.rpow_mul h1p0.le, show (-α) * (1 / α) = -1 by field_simp [hα.ne'],
          Real.rpow_neg_one, Real.div_rpow hlp.le hl1p.le,
          div_lt_iff₀ (Real.rpow_pos_of_pos hl1p (1 / α)), lt_inv_mul_iff₀ h1p0] at hp_pos
        linarith
    have hratio : (-Real.log p) / (-Real.log (1 - p)) = Real.log p / Real.log (1 - p) :=
      neg_div_neg_eq _ _
    have hlog : Real.log p / Real.log (1 - p) < (1 - p) ^ (-α) ↔
        -Real.log (Real.log p / Real.log (1 - p)) / Real.log (1 - p) < α := by
      have hr_pos : 0 < Real.log p / Real.log (1 - p) := by
        rw [← hratio]; exact div_pos hlp hl1p
      rw [← Real.log_lt_log_iff hr_pos (Real.rpow_pos_of_pos h1p0 _), Real.log_rpow h1p0,
        neg_mul]
      constructor
      · intro h
        rw [div_lt_iff_of_neg hlog1p_neg]
        linarith
      · intro h
        have h' := (div_lt_iff_of_neg hlog1p_neg).mp h
        linarith
    rw [hmul, hpow, hratio, hlog]
  by_cases hcond : -Real.log (Real.log p / Real.log (1 - p)) / Real.log (1 - p) < α
  · have hpos := hiff.mpr hcond
    rw [ite_eq_right (not_le.mpr hpos), ite_eq_left hcond, div_one]
  · have hle := not_lt.mp (mt hiff.mp hcond)
    rw [ite_eq_left hle, ite_eq_right hcond]

/-- Section 3 (Fréchet), right (repaired with `1 - exp (...)`, omitted in the compiled TeX at
line 521; see `README.md`): for `α, s > 0` and `p ∈ (0, 1/2]`,
`rightOutsideProb (frechetScaleMeasure α s) p =
  1 - exp (-((1/p) (-log (1 - p))^{-1/α} - ((1 - p)/p) (-log p)^{-1/α})^{-α})`. -/
theorem rightOutsideProb_frechetScaleMeasure {α s p : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (frechetScaleMeasure α s) p =
      1 - Real.exp (-((1 / p) * (-Real.log (1 - p)) ^ (-1 / α) -
        ((1 - p) / p) * (-Real.log p) ^ (-1 / α)) ^ (-α)) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α 1) :=
    isProbabilityMeasure_frechetScaleMeasure hα one_pos
  have h1p0 : 0 < 1 - p := by linarith
  have hq_pos : 0 < (frechetScaleMeasure α 1).quantile (1 - p) := by
    rw [quantile_frechetScaleMeasure hα one_pos ⟨h1p0, by linarith⟩]
    exact mul_pos one_pos (Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg h1p0 (by linarith))) _)
  have hr_pos : 0 < rightFence (frechetScaleMeasure α 1) p :=
    hq_pos.trans_le (quantile_le_rightFence _ hp0 hp1)
  rw [← map_const_mul_frechetScaleMeasure_one hα hs,
    rightOutsideProb_map_const_mul_pos hs hp0 hp1,
    rightOutsideProb_eq_one_sub_cdf, cdf_frechetScaleMeasure_of_pos hα one_pos hr_pos,
    rightFence_frechetScaleMeasure_one hα hp0 hp1, div_one]

end FrechetCase

/-! ### 2. Negative Weibull Distribution -/

section NegativeWeibullCase

/-- Strict monotonicity of `cdf (weibullMeasure α σ)` on `[0, ∞)` (`α, σ > 0`). -/
theorem strictMonoOn_cdf_weibullMeasure {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    StrictMonoOn (cdf (weibullMeasure α σ)) (Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 < b := lt_of_le_of_lt ha0 hab
  rw [cdf_weibullMeasure_eq hα hσ a, cdf_weibullMeasure_eq hα hσ b, ite_eq_right (not_le.mpr hb0)]
  rcases ha0.eq_or_lt with rfl | ha_pos
  · rw [ite_eq_left le_rfl]
    linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.rpow_pos_of_pos (div_pos hb0 hσ) α))]
  · rw [ite_eq_right (not_le.mpr ha_pos)]
    have hpow : (a / σ) ^ α < (b / σ) ^ α :=
      Real.rpow_lt_rpow (div_nonneg ha0 hσ.le) (div_lt_div_of_pos_right hab hσ) hα
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hpow)]

/-- Continuity of `cdf (weibullMeasure α σ)` (`α, σ > 0`). -/
theorem continuous_cdf_weibullMeasure {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    Continuous (cdf (weibullMeasure α σ)) := by
  let _ : IsProbabilityMeasure (weibullMeasure α σ) := isProbabilityMeasure_weibullMeasure hα hσ
  have : NullSingletonClass (weibullMeasure α σ) := by
    rw [weibullMeasure_def]; infer_instance
  exact Measure.continuous_cdf_of_noAtoms (weibullMeasure α σ)

private lemma upperQuantile_weibullMeasure_eq_quantile {α σ u : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hu : u ∈ Ioo 0 1) :
    (weibullMeasure α σ).upperQuantile u = (weibullMeasure α σ).quantile u := by
  refine upperQuantile_eq_quantile_of_strictMonoOn_cdf ?_ hu.1 hu.2
  refine (strictMonoOn_cdf_weibullMeasure hα hσ).mono fun x hx ↦ ?_
  by_contra hneg
  have hx_le : x ≤ 0 := (not_le.mp hneg).le
  have h0 : cdf (weibullMeasure α σ) x = 0 := by
    rw [cdf_weibullMeasure_eq hα hσ x, ite_eq_left hx_le]
  exact hx.1.ne' h0

/-- Section 3 (Negative Weibull, Eq. (3) & Eq. (21)):
for `X = μ - W` with `W ~ weibullMeasure α σ` (`α, σ > 0`) and `p ∈ (0, 1/2]`,
`leftOutsideProb ((weibullMeasure α σ).map (fun w ↦ μ - w)) p =
  exp (-((1/p) (-log p)^{1/α} - ((1 - p)/p) (-log (1 - p))^{1/α}) ^ α)`. -/
theorem leftOutsideProb_negWeibull {α σ μ p : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb ((weibullMeasure α σ).map (fun w ↦ μ - w)) p =
      Real.exp (-((1 / p) * (-Real.log p) ^ (1 / α) -
        ((1 - p) / p) * (-Real.log (1 - p)) ^ (1 / α)) ^ α) := by
  let _ : IsProbabilityMeasure (weibullMeasure α σ) := isProbabilityMeasure_weibullMeasure hα hσ
  let _ : IsProbabilityMeasure (weibullMeasure α 1) :=
    isProbabilityMeasure_weibullMeasure hα one_pos
  let _ : IsProbabilityMeasure ((weibullMeasure α 1).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ((weibullMeasure α σ).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hshift : (weibullMeasure α σ).map (fun w ↦ μ - w) =
      ((weibullMeasure α σ).map Neg.neg).map (· + μ) := by
    rw [Measure.map_map (measurable_add_const μ) measurable_neg]
    congr 1; ext w; simp [sub_eq_neg_add, add_comm]
  have hscale : weibullMeasure α σ = (weibullMeasure α 1).map (σ * ·) := by
    simpa using (weibullMeasure_map_const_mul hσ α 1).symm
  rw [hshift, leftOutsideProb_map_add_const μ hp0 hp1,
    leftOutsideProb_map_neg hp0 hp1
      (upperQuantile_weibullMeasure_eq_quantile hα hσ ⟨hp0, by linarith⟩)
      (upperQuantile_weibullMeasure_eq_quantile hα hσ ⟨by linarith, by linarith⟩),
    hscale, rightOutsideProb_map_const_mul_pos hσ hp0 hp1]
  have hq_pos : 0 < (weibullMeasure α 1).quantile (1 - p) := by
    rw [quantile_weibullMeasure hα one_pos ⟨by linarith, by linarith⟩]
    exact mul_pos one_pos
      (Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) _)
  have hr_pos : 0 < rightFence (weibullMeasure α 1) p :=
    hq_pos.trans_le (quantile_le_rightFence _ hp0 hp1)
  rw [rightOutsideProb_eq_one_sub_cdf, cdf_weibullMeasure_eq hα one_pos,
    ite_eq_right (not_le.mpr hr_pos), sub_sub_cancel, div_one, rightFence_def,
    quantile_weibullMeasure hα one_pos ⟨hp0, by linarith⟩,
    quantile_weibullMeasure hα one_pos ⟨by linarith, by linarith⟩]
  simp [sub_sub_cancel]

/-- Section 3 (Negative Weibull), right: for `X = μ - W` with `W ~ weibullMeasure α σ` (`α, σ > 0`)
and `p ∈ (0, 1/2]`, `rightOutsideProb ((weibullMeasure α σ).map (fun w ↦ μ - w)) p` equals
`1 - exp (-((1/p) (-log (1 - p))^{1/α} - ((1 - p)/p) (-log p)^{1/α}) ^ α)` when
`α > log ((-log (1 - p)) / (-log p)) / log (1 - p)`, and `0` otherwise. -/
theorem rightOutsideProb_negWeibull {α σ μ p : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb ((weibullMeasure α σ).map (fun w ↦ μ - w)) p =
      if Real.log ((-Real.log (1 - p)) / (-Real.log p)) / Real.log (1 - p) < α then
        1 - Real.exp (-((1 / p) * (-Real.log (1 - p)) ^ (1 / α) -
          ((1 - p) / p) * (-Real.log p) ^ (1 / α)) ^ α)
      else 0 := by
  let _ : IsProbabilityMeasure (weibullMeasure α σ) := isProbabilityMeasure_weibullMeasure hα hσ
  let _ : IsProbabilityMeasure (weibullMeasure α 1) :=
    isProbabilityMeasure_weibullMeasure hα one_pos
  let _ : IsProbabilityMeasure ((weibullMeasure α σ).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hshift : (weibullMeasure α σ).map (fun w ↦ μ - w) =
      ((weibullMeasure α σ).map Neg.neg).map (· + μ) := by
    rw [Measure.map_map (measurable_add_const μ) measurable_neg]
    congr 1; ext w; simp [sub_eq_neg_add, add_comm]
  have hscale : weibullMeasure α σ = (weibullMeasure α 1).map (σ * ·) := by
    simpa using (weibullMeasure_map_const_mul hσ α 1).symm
  rw [hshift, rightOutsideProb_map_add_const μ hp0 hp1,
    rightOutsideProb_map_neg hp0 hp1
      (upperQuantile_weibullMeasure_eq_quantile hα hσ ⟨hp0, by linarith⟩)
      (upperQuantile_weibullMeasure_eq_quantile hα hσ ⟨by linarith, by linarith⟩),
    hscale, leftOutsideProb_map_const_mul_pos hσ hp0 hp1,
    leftOutsideProb_eq_cdf_of_continuous_cdf _ (continuous_cdf_weibullMeasure hα one_pos),
    cdf_weibullMeasure_eq hα one_pos]
  have hlf : leftFence (weibullMeasure α 1) p =
      (1 / p) * (-Real.log (1 - p)) ^ (1 / α) - ((1 - p) / p) * (-Real.log p) ^ (1 / α) := by
    rw [leftFence_def, quantile_weibullMeasure hα one_pos ⟨hp0, by linarith⟩,
      quantile_weibullMeasure hα one_pos ⟨by linarith, by linarith⟩]
    simp [sub_sub_cancel]
  rw [hlf]
  obtain ⟨h1p0, _, _, hlp, hl1p, hlog1p_neg⟩ := unit_sub_log_bounds hp0 hp1
  have hiff : 0 < (1 / p) * (-Real.log (1 - p)) ^ (1 / α) -
      ((1 - p) / p) * (-Real.log p) ^ (1 / α) ↔
      Real.log ((-Real.log (1 - p)) / (-Real.log p)) / Real.log (1 - p) < α := by
    have hmul : 0 < (1 / p) * (-Real.log (1 - p)) ^ (1 / α) -
        ((1 - p) / p) * (-Real.log p) ^ (1 / α) ↔
        (1 - p) * (-Real.log p) ^ (1 / α) < (-Real.log (1 - p)) ^ (1 / α) := by
      have hid : (1 / p) * (-Real.log (1 - p)) ^ (1 / α) -
          ((1 - p) / p) * (-Real.log p) ^ (1 / α) =
          ((-Real.log (1 - p)) ^ (1 / α) - (1 - p) * (-Real.log p) ^ (1 / α)) / p := by
        field_simp [hp0.ne']
      rw [hid, div_pos_iff_of_pos_right hp0, sub_pos]
    have hpow : (1 - p) * (-Real.log p) ^ (1 / α) < (-Real.log (1 - p)) ^ (1 / α) ↔
        (1 - p) ^ α < (-Real.log (1 - p)) / (-Real.log p) := by
      rw [← lt_div_iff₀ (Real.rpow_pos_of_pos hlp (1 / α)), ← Real.div_rpow hl1p.le hlp.le]
      constructor
      · intro hlt
        have hp_pos := Real.rpow_lt_rpow h1p0.le hlt hα
        rwa [← Real.rpow_mul (div_nonneg hl1p.le hlp.le), one_div_mul_cancel hα.ne',
          Real.rpow_one] at hp_pos
      · intro hlt
        have hp_pos := Real.rpow_lt_rpow (Real.rpow_nonneg h1p0.le α) hlt (one_div_pos.mpr hα)
        rwa [← Real.rpow_mul h1p0.le, mul_one_div_cancel hα.ne', Real.rpow_one] at hp_pos
    have hlog : (1 - p) ^ α < (-Real.log (1 - p)) / (-Real.log p) ↔
        Real.log ((-Real.log (1 - p)) / (-Real.log p)) / Real.log (1 - p) < α := by
      rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos h1p0 α) (div_pos hl1p hlp),
        Real.log_rpow h1p0]
      exact ⟨fun h ↦ (div_lt_iff_of_neg hlog1p_neg).mpr h,
        fun h ↦ (div_lt_iff_of_neg hlog1p_neg).mp h⟩
    rw [hmul, hpow, hlog]
  by_cases hcond : Real.log ((-Real.log (1 - p)) / (-Real.log p)) / Real.log (1 - p) < α
  · have hpos := hiff.mpr hcond
    rw [ite_eq_right (not_le.mpr hpos), ite_eq_left hcond, div_one]
  · have hle := not_lt.mp (mt hiff.mp hcond)
    rw [ite_eq_left hle, ite_eq_right hcond]

end NegativeWeibullCase

/-! ### 3. Gumbel Distribution -/

section GumbelCase

/-- Continuity of `cdf (gumbelMeasure m s)` (`s > 0`). -/
theorem continuous_cdf_gumbelMeasure {s : ℝ} (hs : 0 < s) (m : ℝ) :
    Continuous (cdf (gumbelMeasure m s)) := by
  have hfun : cdf (gumbelMeasure m s) = fun x ↦ Real.exp (-Real.exp (-((x - m) / s))) :=
    funext (cdf_gumbelMeasure_eq hs m)
  rw [hfun]
  fun_prop

/-- Section 3 (Gumbel), left (repaired from base `p` at line 567 to `(1 - p)`, equivalently
exponent `(1 - p) / p` on base `p`; see `README.md`):
for `σ > 0`, `μ ∈ ℝ`, and `p ∈ (0, 1/2]`,
`leftOutsideProb (gumbelMeasure μ σ) p = (1 - p) ^ ((log p / log (1 - p)) ^ (1 / p))`
(which also equals `p ^ ((log p / log (1 - p)) ^ ((1 - p) / p))`). -/
theorem leftOutsideProb_gumbelMeasure {μ σ p : ℝ} (hσ : 0 < σ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (gumbelMeasure μ σ) p =
      (1 - p) ^ ((Real.log p / Real.log (1 - p)) ^ (1 / p)) := by
  let _ : IsProbabilityMeasure (gumbelMeasure 0 1) := isProbabilityMeasure_gumbelMeasure one_pos 0
  let _ : IsProbabilityMeasure ((gumbelMeasure 0 1).map (σ * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul σ).aemeasurable).mpr inferInstance
  have haff : gumbelMeasure μ σ = ((gumbelMeasure 0 1).map (σ * ·)).map (· + μ) := by
    have h := map_affine_gumbelMeasure hσ μ 0 1
    rw [mul_zero, add_zero, mul_one] at h
    rw [← h, Measure.map_map (measurable_add_const μ) (measurable_const_mul σ)]
    congr 1; ext x; simp [add_comm]
  rw [haff, leftOutsideProb_map_add_const μ hp0 hp1,
    leftOutsideProb_map_const_mul_pos hσ hp0 hp1,
    leftOutsideProb_eq_cdf_of_continuous_cdf _ (continuous_cdf_gumbelMeasure one_pos 0),
    cdf_gumbelMeasure_eq one_pos 0, leftFence_def,
    quantile_gumbelMeasure one_pos 0 ⟨hp0, by linarith⟩,
    quantile_gumbelMeasure one_pos 0 ⟨by linarith, by linarith⟩]
  obtain ⟨h1p0, h1p1, _, hlp, hl1p, _⟩ := unit_sub_log_bounds hp0 hp1
  have harg : -(((1 / p) * (0 - 1 * Real.log (-Real.log p)) -
      ((1 - p) / p) * (0 - 1 * Real.log (-Real.log (1 - p))) - 0) / 1) =
      Real.log ((-Real.log p) ^ (1 / p) / (-Real.log (1 - p)) ^ ((1 - p) / p)) := by
    rw [Real.log_div (Real.rpow_pos_of_pos hlp _).ne' (Real.rpow_pos_of_pos hl1p _).ne',
      Real.log_rpow hlp, Real.log_rpow hl1p]
    ring
  rw [harg, Real.exp_log (div_pos (Real.rpow_pos_of_pos hlp _)
    (Real.rpow_pos_of_pos hl1p _))]
  have hsimp : -((-Real.log p) ^ (1 / p) / (-Real.log (1 - p)) ^ ((1 - p) / p)) =
      Real.log (1 - p) * (Real.log p / Real.log (1 - p)) ^ (1 / p) := by
    have hsplit : (-Real.log (1 - p)) ^ (1 / p) =
        (-Real.log (1 - p)) * (-Real.log (1 - p)) ^ ((1 - p) / p) := by
      rw [← Real.rpow_one_add' hl1p.le (by positivity)]
      congr 1; field_simp [hp0.ne']; ring
    have hdiv_neg : Real.log p / Real.log (1 - p) = (-Real.log p) / (-Real.log (1 - p)) :=
      (neg_div_neg_eq _ _).symm
    rw [hdiv_neg, Real.div_rpow hlp.le hl1p.le, hsplit]
    field_simp [(Real.log_neg h1p0 h1p1).ne, (Real.rpow_pos_of_pos hl1p ((1 - p) / p)).ne']
  rw [hsimp, ← Real.rpow_def_of_pos h1p0]

/-- Equivalent base-`p` form of `leftOutsideProb_gumbelMeasure`:
`leftOutsideProb (gumbelMeasure μ σ) p = p ^ ((log p / log (1 - p)) ^ ((1 - p) / p))`. -/
theorem leftOutsideProb_gumbelMeasure_base_self {μ σ p : ℝ} (hσ : 0 < σ)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (gumbelMeasure μ σ) p =
      p ^ ((Real.log p / Real.log (1 - p)) ^ ((1 - p) / p)) := by
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hp_lt1 : p < 1 := by linarith
  have hl1p_ne : Real.log (1 - p) ≠ 0 := (Real.log_neg h1p0 h1p1).ne
  have hr_pos : 0 < Real.log p / Real.log (1 - p) :=
    div_pos_of_neg_of_neg (Real.log_neg hp0 hp_lt1) (Real.log_neg h1p0 h1p1)
  rw [leftOutsideProb_gumbelMeasure hσ hp0 hp1, Real.rpow_def_of_pos h1p0,
    Real.rpow_def_of_pos hp0]
  congr 1
  have hpow : (Real.log p / Real.log (1 - p)) ^ (1 / p) =
      (Real.log p / Real.log (1 - p)) * (Real.log p / Real.log (1 - p)) ^ ((1 - p) / p) := by
    rw [← Real.rpow_one_add' hr_pos.le (by positivity)]
    congr 1; field_simp [hp0.ne']; ring
  rw [hpow]
  field_simp [hl1p_ne]

/-- Section 3 (Gumbel), right: for `σ > 0`, `μ ∈ ℝ`, and `p ∈ (0, 1/2]`,
`rightOutsideProb (gumbelMeasure μ σ) p = 1 - p ^ ((log (1 - p) / log p) ^ (1 / p))`. -/
theorem rightOutsideProb_gumbelMeasure {μ σ p : ℝ} (hσ : 0 < σ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (gumbelMeasure μ σ) p =
      1 - p ^ ((Real.log (1 - p) / Real.log p) ^ (1 / p)) := by
  let _ : IsProbabilityMeasure (gumbelMeasure 0 1) := isProbabilityMeasure_gumbelMeasure one_pos 0
  let _ : IsProbabilityMeasure ((gumbelMeasure 0 1).map (σ * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul σ).aemeasurable).mpr inferInstance
  have haff : gumbelMeasure μ σ = ((gumbelMeasure 0 1).map (σ * ·)).map (· + μ) := by
    have h := map_affine_gumbelMeasure hσ μ 0 1
    rw [mul_zero, add_zero, mul_one] at h
    rw [← h, Measure.map_map (measurable_add_const μ) (measurable_const_mul σ)]
    congr 1; ext x; simp [add_comm]
  rw [haff, rightOutsideProb_map_add_const μ hp0 hp1,
    rightOutsideProb_map_const_mul_pos hσ hp0 hp1,
    rightOutsideProb_eq_one_sub_cdf, cdf_gumbelMeasure_eq one_pos 0, rightFence_def,
    quantile_gumbelMeasure one_pos 0 ⟨hp0, by linarith⟩,
    quantile_gumbelMeasure one_pos 0 ⟨by linarith, by linarith⟩]
  obtain ⟨h1p0, _, hp_lt1, hlp, hl1p, _⟩ := unit_sub_log_bounds hp0 hp1
  have harg : -(((1 / p) * (0 - 1 * Real.log (-Real.log (1 - p))) -
      ((1 - p) / p) * (0 - 1 * Real.log (-Real.log p)) - 0) / 1) =
      Real.log ((-Real.log (1 - p)) ^ (1 / p) / (-Real.log p) ^ ((1 - p) / p)) := by
    rw [Real.log_div (Real.rpow_pos_of_pos hl1p _).ne' (Real.rpow_pos_of_pos hlp _).ne',
      Real.log_rpow hl1p, Real.log_rpow hlp]
    ring
  rw [harg, Real.exp_log (div_pos (Real.rpow_pos_of_pos hl1p _)
    (Real.rpow_pos_of_pos hlp _))]
  have hsimp : -((-Real.log (1 - p)) ^ (1 / p) / (-Real.log p) ^ ((1 - p) / p)) =
      Real.log p * (Real.log (1 - p) / Real.log p) ^ (1 / p) := by
    have hsplit : (-Real.log p) ^ (1 / p) =
        (-Real.log p) * (-Real.log p) ^ ((1 - p) / p) := by
      rw [← Real.rpow_one_add' hlp.le (by positivity)]
      congr 1; field_simp [hp0.ne']; ring
    have hdiv_neg : Real.log (1 - p) / Real.log p = (-Real.log (1 - p)) / (-Real.log p) :=
      (neg_div_neg_eq _ _).symm
    rw [hdiv_neg, Real.div_rpow hl1p.le hlp.le, hsplit]
    field_simp [(Real.log_neg hp0 hp_lt1).ne, (Real.rpow_pos_of_pos hlp ((1 - p) / p)).ne']
  rw [hsimp, ← Real.rpow_def_of_pos hp0]

end GumbelCase

/-! ### 4. Logistic Distribution -/

section LogisticCase

/-- Section 3 (Logistic): for `σ > 0`, `μ ∈ ℝ`, and `p ∈ (0, 1/2]`, both `leftOutsideProb` and
`rightOutsideProb` of `logisticMeasure μ σ` equal `(1 + ((1 - p) / p) ^ ((2 - p) / p))⁻¹`. -/
theorem outsideProb_logisticMeasure {μ σ p : ℝ} (hσ : 0 < σ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (logisticMeasure μ σ) p = (1 + ((1 - p) / p) ^ ((2 - p) / p))⁻¹ ∧
      rightOutsideProb (logisticMeasure μ σ) p = (1 + ((1 - p) / p) ^ ((2 - p) / p))⁻¹ := by
  let _ : IsProbabilityMeasure (logisticMeasure 0 1) :=
    isProbabilityMeasure_logisticMeasure one_pos 0
  let _ : IsProbabilityMeasure ((logisticMeasure 0 1).map (σ * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul σ).aemeasurable).mpr inferInstance
  have haff : logisticMeasure μ σ = ((logisticMeasure 0 1).map (σ * ·)).map (· + μ) := by
    have h := map_affine_logisticMeasure 0 1 (a := μ) (b := σ) hσ.ne'
    rw [mul_zero, add_zero, abs_of_pos hσ, mul_one] at h
    rw [← h, Measure.map_map (measurable_add_const μ) (measurable_const_mul σ)]
    congr 1; ext x; simp [add_comm]
  have h1p0 : 0 < 1 - p := by linarith
  have hL : leftOutsideProb (logisticMeasure 0 1) p = (1 + ((1 - p) / p) ^ ((2 - p) / p))⁻¹ := by
    rw [leftOutsideProb_eq_cdf_of_continuous_cdf _ (continuous_cdf_logisticMeasure one_pos 0),
      cdf_logisticMeasure_eq one_pos 0, leftFence_def,
      quantile_logisticMeasure one_pos 0 ⟨hp0, by linarith⟩,
      quantile_logisticMeasure one_pos 0 ⟨h1p0, by linarith⟩, Real.sigmoid, sub_sub_cancel]
    have harg : -(((1 / p) * (0 + 1 * Real.log (p / (1 - p))) -
        ((1 - p) / p) * (0 + 1 * Real.log ((1 - p) / p)) - 0) / 1) =
        Real.log ((1 - p) / p) * ((2 - p) / p) := by
      rw [Real.log_div hp0.ne' h1p0.ne', Real.log_div h1p0.ne' hp0.ne']
      field_simp [hp0.ne']; ring
    rw [harg, ← Real.rpow_def_of_pos (div_pos h1p0 hp0)]
  have hsym : (logisticMeasure 0 1).map Neg.neg = logisticMeasure 0 1 := by
    have h := map_affine_logisticMeasure 0 1 (a := 0) (b := -1) (by norm_num)
    simpa using h
  have huq : ∀ u ∈ Ioo (0 : ℝ) 1,
      (logisticMeasure 0 1).upperQuantile u = (logisticMeasure 0 1).quantile u := fun u hu ↦
    upperQuantile_eq_quantile_of_strictMonoOn_cdf
      ((strictMono_cdf_logisticMeasure one_pos 0).strictMonoOn _) hu.1 hu.2
  have hR : rightOutsideProb (logisticMeasure 0 1) p = leftOutsideProb (logisticMeasure 0 1) p := by
    rw [← rightOutsideProb_map_neg hp0 hp1 (huq p ⟨hp0, by linarith⟩)
      (huq (1 - p) ⟨h1p0, by linarith⟩), hsym]
  refine ⟨?_, ?_⟩
  · rw [haff, leftOutsideProb_map_add_const μ hp0 hp1,
      leftOutsideProb_map_const_mul_pos hσ hp0 hp1, hL]
  · rw [haff, rightOutsideProb_map_add_const μ hp0 hp1,
      rightOutsideProb_map_const_mul_pos hσ hp0 hp1, hR, hL]

/-- Section 3 (Logistic quartile value, repaired from `(1 + 3^5)^{-1} = 1/244` at line 582 to
`(1 + 3^7)^{-1} = 1/2188 ≈ 0.000457`; see `README.md`):
for `σ > 0`, `μ ∈ ℝ`, and `p ∈ (0, 1/4]`,
`rightOutsideProb (logisticMeasure μ σ) p ≤ rightOutsideProb (logisticMeasure μ σ) (1 / 4) =
  (1 + 3 ^ 7)⁻¹ = 1 / 2188`. -/
theorem rightOutsideProb_logisticMeasure_quarter {μ σ : ℝ} (hσ : 0 < σ) :
    rightOutsideProb (logisticMeasure μ σ) (1 / 4) = (1 + (3 : ℝ) ^ (7 : ℕ))⁻¹ ∧
      (1 + (3 : ℝ) ^ (7 : ℕ))⁻¹ = (1 / 2188 : ℝ) ∧
      ∀ p ∈ Ioc (0 : ℝ) (1 / 4),
        rightOutsideProb (logisticMeasure μ σ) p ≤ (1 + (3 : ℝ) ^ (7 : ℕ))⁻¹ := by
  let _ : IsProbabilityMeasure (logisticMeasure μ σ) := isProbabilityMeasure_logisticMeasure hσ μ
  have hval : rightOutsideProb (logisticMeasure μ σ) (1 / 4) = (1 + (3 : ℝ) ^ (7 : ℕ))⁻¹ := by
    rw [(outsideProb_logisticMeasure (μ := μ) hσ (by norm_num) (by norm_num)).2]
    congr 2
    norm_num
  refine ⟨hval, by norm_num, fun p hp ↦ ?_⟩
  rw [← hval]
  exact monotoneOn_rightOutsideProb (logisticMeasure μ σ) ⟨hp.1, by linarith [hp.2]⟩
    ⟨by norm_num, by norm_num⟩ hp.2

end LogisticCase

/-! ### 5. Log-Logistic Distribution -/

section LogLogisticCase

/-- Continuity of `cdf (logLogisticMeasure σ α)` (`σ, α > 0`). -/
theorem continuous_cdf_logLogisticMeasure {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    Continuous (cdf (logLogisticMeasure σ α)) := by
  rw [← burrMeasure_one_eq_logLogisticMeasure α σ]
  exact continuous_cdf_burrMeasure one_pos hα hσ

/-- Section 3 (Log-logistic, Eq. (23)): for `σ, α > 0`, `μ ∈ ℝ`, and
`p ∈ (0, 1/2]`,
`rightOutsideProb ((logLogisticMeasure σ α).map (· + μ)) p =
  1 / (1 + ((1 / p) * ((1 - p) / p) ^ (1 / α) - ((1 - p) / p) * (p / (1 - p)) ^ (1 / α)) ^ α)`. -/
theorem rightOutsideProb_logLogisticMeasure {σ α μ p : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb ((logLogisticMeasure σ α).map (· + μ)) p =
      1 / (1 + ((1 / p) * ((1 - p) / p) ^ (1 / α) -
        ((1 - p) / p) * (p / (1 - p)) ^ (1 / α)) ^ α) := by
  let _ : IsProbabilityMeasure (logLogisticMeasure σ α) :=
    isProbabilityMeasure_logLogisticMeasure hσ hα
  let _ : IsProbabilityMeasure (logLogisticMeasure 1 α) :=
    isProbabilityMeasure_logLogisticMeasure one_pos hα
  have hscale : logLogisticMeasure σ α = (logLogisticMeasure 1 α).map (σ * ·) := by
    simpa using (map_mul_logLogisticMeasure (c := σ) hσ 1 α).symm
  have h1p0 : 0 < 1 - p := by linarith
  have hq_pos : 0 < (logLogisticMeasure 1 α).quantile (1 - p) := by
    rw [quantile_logLogisticMeasure one_pos hα ⟨h1p0, by linarith⟩]
    exact mul_pos one_pos (Real.rpow_pos_of_pos (div_pos h1p0 (by linarith)) _)
  have hr_pos : 0 < rightFence (logLogisticMeasure 1 α) p :=
    hq_pos.trans_le (quantile_le_rightFence _ hp0 hp1)
  rw [rightOutsideProb_map_add_const μ hp0 hp1, hscale,
    rightOutsideProb_map_const_mul_pos hσ hp0 hp1,
    rightOutsideProb_eq_one_sub_cdf, cdf_logLogisticMeasure_eq one_pos hα,
    ite_eq_right (not_le.mpr hr_pos), div_one]
  have hrf : rightFence (logLogisticMeasure 1 α) p =
      (1 / p) * ((1 - p) / p) ^ (1 / α) - ((1 - p) / p) * (p / (1 - p)) ^ (1 / α) := by
    rw [rightFence_def, quantile_logLogisticMeasure one_pos hα ⟨hp0, by linarith⟩,
      quantile_logLogisticMeasure one_pos hα ⟨h1p0, by linarith⟩,
      show 1 - (1 - p) = p by ring, one_mul, one_mul, ← one_div α]
  have hr_pow_pos : 0 < (rightFence (logLogisticMeasure 1 α) p) ^ α :=
    Real.rpow_pos_of_pos hr_pos α
  rw [Real.rpow_neg hr_pos.le, ← hrf]
  field_simp [hr_pow_pos.ne']
  ring

/-- Section 3 (Log-logistic), left (with repaired condition `2 * (logb (1 - p) p - 1) < α` for
`p ∈ (0, 1/2]`, inverted as `α < 2 * (logb (1 - p) p - 1)` in the compiled TeX at line 600;
see `README.md`):
for `σ, α > 0`, `μ ∈ ℝ`, and `p ∈ (0, 1/2]`,
`leftOutsideProb ((logLogisticMeasure σ α).map (· + μ)) p` equals
`1 - 1 / (1 + ((1 / p) * (p / (1 - p)) ^ (1 / α) - ((1 - p) / p) * ((1 - p) / p) ^ (1 / α)) ^ α)`
when `2 * (Real.logb (1 - p) p - 1) < α`, and `0` otherwise. -/
theorem leftOutsideProb_logLogisticMeasure {σ α μ p : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb ((logLogisticMeasure σ α).map (· + μ)) p =
      if 2 * (Real.logb (1 - p) p - 1) < α then
        1 - 1 / (1 + ((1 / p) * (p / (1 - p)) ^ (1 / α) -
          ((1 - p) / p) * ((1 - p) / p) ^ (1 / α)) ^ α)
      else 0 := by
  let _ : IsProbabilityMeasure (logLogisticMeasure σ α) :=
    isProbabilityMeasure_logLogisticMeasure hσ hα
  let _ : IsProbabilityMeasure (logLogisticMeasure 1 α) :=
    isProbabilityMeasure_logLogisticMeasure one_pos hα
  have hscale : logLogisticMeasure σ α = (logLogisticMeasure 1 α).map (σ * ·) := by
    simpa using (map_mul_logLogisticMeasure (c := σ) hσ 1 α).symm
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hp_lt1 : p < 1 := by linarith
  have hlog1p_neg : Real.log (1 - p) < 0 := Real.log_neg h1p0 h1p1
  have hlf : leftFence (logLogisticMeasure 1 α) p =
      (1 / p) * (p / (1 - p)) ^ (1 / α) - ((1 - p) / p) * ((1 - p) / p) ^ (1 / α) := by
    rw [leftFence_def, quantile_logLogisticMeasure one_pos hα ⟨hp0, hp_lt1⟩,
      quantile_logLogisticMeasure one_pos hα ⟨h1p0, h1p1⟩,
      show 1 - (1 - p) = p by ring, one_mul, one_mul, ← one_div α]
  rw [leftOutsideProb_map_add_const μ hp0 hp1, hscale,
    leftOutsideProb_map_const_mul_pos hσ hp0 hp1,
    leftOutsideProb_eq_cdf_of_continuous_cdf _ (continuous_cdf_logLogisticMeasure one_pos hα),
    cdf_logLogisticMeasure_eq one_pos hα, div_one, hlf]
  set L := (1 / p) * (p / (1 - p)) ^ (1 / α) - ((1 - p) / p) * ((1 - p) / p) ^ (1 / α)
  have hiff : 0 < L ↔ 2 * (Real.logb (1 - p) p - 1) < α := by
    have hmul : 0 < L ↔ (1 - p) * ((1 - p) / p) ^ (1 / α) < (p / (1 - p)) ^ (1 / α) := by
      have hid : L = ((p / (1 - p)) ^ (1 / α) - (1 - p) * ((1 - p) / p) ^ (1 / α)) / p := by
        dsimp [L]; field_simp [hp0.ne']
      rw [hid, div_pos_iff_of_pos_right hp0, sub_pos]
    have hpow : (1 - p) * ((1 - p) / p) ^ (1 / α) < (p / (1 - p)) ^ (1 / α) ↔
        (1 - p) ^ α < (p / (1 - p)) ^ (2 : ℝ) := by
      have hdiv_eq : ((p / (1 - p)) ^ (1 / α)) / (((1 - p) / p) ^ (1 / α)) =
          ((p / (1 - p)) ^ (2 : ℝ)) ^ (1 / α) := by
        rw [← Real.div_rpow (div_nonneg hp0.le h1p0.le) (div_nonneg h1p0.le hp0.le)]
        congr 1
        rw [Real.rpow_two]
        field_simp [hp0.ne', h1p0.ne']
      rw [← lt_div_iff₀ (Real.rpow_pos_of_pos (div_pos h1p0 hp0) _), hdiv_eq]
      constructor
      · intro h
        have hp_pos := Real.rpow_lt_rpow h1p0.le h hα
        rwa [← Real.rpow_mul (Real.rpow_nonneg (div_nonneg hp0.le h1p0.le) 2),
          one_div_mul_cancel hα.ne', Real.rpow_one] at hp_pos
      · intro h
        have hp_pos := Real.rpow_lt_rpow (Real.rpow_nonneg h1p0.le α) h (one_div_pos.mpr hα)
        rwa [← Real.rpow_mul h1p0.le, mul_one_div_cancel hα.ne', Real.rpow_one] at hp_pos
    have hlog : (1 - p) ^ α < (p / (1 - p)) ^ (2 : ℝ) ↔
        2 * (Real.logb (1 - p) p - 1) < α := by
      rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos h1p0 α)
        (Real.rpow_pos_of_pos (div_pos hp0 h1p0) 2),
        Real.log_rpow h1p0, Real.log_rpow (div_pos hp0 h1p0),
        Real.log_div hp0.ne' h1p0.ne', Real.logb]
      have hdiv_eq : 2 * (Real.log p - Real.log (1 - p)) / Real.log (1 - p) =
          2 * (Real.log p / Real.log (1 - p) - 1) := by
        field_simp [hlog1p_neg.ne]
      constructor
      · intro h
        have hd := (div_lt_iff_of_neg hlog1p_neg).mpr h
        rwa [hdiv_eq] at hd
      · intro h
        rw [← hdiv_eq] at h
        exact (div_lt_iff_of_neg hlog1p_neg).mp h
    rw [hmul, hpow, hlog]
  by_cases hcond : 2 * (Real.logb (1 - p) p - 1) < α
  · have hpos := hiff.mpr hcond
    rw [ite_eq_right (not_le.mpr hpos), ite_eq_left hcond, Real.rpow_neg hpos.le]
    have hpow_pos : 0 < L ^ α := Real.rpow_pos_of_pos hpos α
    field_simp [hpow_pos.ne']
    ring
  · have hle := not_lt.mp (mt hiff.mp hcond)
    rw [ite_eq_left hle, ite_eq_right hcond]

end LogLogisticCase

/-! ### 6. Burr Type XII Distribution -/

section BurrCase

/-- Section 3 (Burr, Eq. (24)), left: for `α, τ, s > 0`, `μ ∈ ℝ`, and `p ∈ (0, 1/2]`,
`leftOutsideProb ((burrMeasure α τ s).map (· + μ)) p` equals
`1 - (p ^ τ / (p ^ τ + (((1 - p) ^ (-1 / α) - 1) ^ (1 / τ) -
  (1 - p) * (p ^ (-1 / α) - 1) ^ (1 / τ)) ^ τ)) ^ α`
when `(1 - p) ^ τ < ((1 - p) ^ (-1 / α) - 1) / (p ^ (-1 / α) - 1)`, and `0` otherwise. -/
theorem leftOutsideProb_burrMeasure {α τ s μ p : ℝ} (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb ((burrMeasure α τ s).map (· + μ)) p =
      if (1 - p) ^ τ < ((1 - p) ^ (-1 / α) - 1) / (p ^ (-1 / α) - 1) then
        1 - (p ^ τ / (p ^ τ + (((1 - p) ^ (-1 / α) - 1) ^ (1 / τ) -
          (1 - p) * (p ^ (-1 / α) - 1) ^ (1 / τ)) ^ τ)) ^ α
      else 0 := by
  let _ : IsProbabilityMeasure (burrMeasure α τ s) := isProbabilityMeasure_burrMeasure hα hτ hs
  let _ : IsProbabilityMeasure (burrMeasure α τ 1) :=
    isProbabilityMeasure_burrMeasure hα hτ one_pos
  have hscale : burrMeasure α τ s = (burrMeasure α τ 1).map (s * ·) := by
    simpa using (map_mul_burrMeasure hs α τ 1).symm
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hp_lt1 : p < 1 := by linarith
  have ha_pos : 0 < (1 - p) ^ (-1 / α) - 1 := by
    have hgt : 1 < (1 - p) ^ (-1 / α) :=
      (Real.one_lt_rpow_iff_of_pos h1p0).mpr
        (Or.inr ⟨h1p1, div_neg_of_neg_of_pos (by norm_num) hα⟩)
    linarith
  have hb_pos : 0 < p ^ (-1 / α) - 1 := by
    have hgt : 1 < p ^ (-1 / α) :=
      (Real.one_lt_rpow_iff_of_pos hp0).mpr
        (Or.inr ⟨hp_lt1, div_neg_of_neg_of_pos (by norm_num) hα⟩)
    linarith
  have hlf : leftFence (burrMeasure α τ 1) p =
      (((1 - p) ^ (-1 / α) - 1) ^ (1 / τ) - (1 - p) * (p ^ (-1 / α) - 1) ^ (1 / τ)) / p := by
    rw [leftFence_def, quantile_burrMeasure hα hτ one_pos ⟨hp0, hp_lt1⟩,
      quantile_burrMeasure hα hτ one_pos ⟨h1p0, h1p1⟩, sub_sub_cancel, one_mul, one_mul]
    field_simp [hp0.ne']
  rw [leftOutsideProb_map_add_const μ hp0 hp1, hscale,
    leftOutsideProb_map_const_mul_pos hs hp0 hp1,
    leftOutsideProb_eq_cdf_of_continuous_cdf _ (continuous_cdf_burrMeasure hα hτ one_pos),
    cdf_burrMeasure_eq hα hτ one_pos, div_one, hlf]
  set A := ((1 - p) ^ (-1 / α) - 1) ^ (1 / τ)
  set B := (p ^ (-1 / α) - 1) ^ (1 / τ)
  have hiff : 0 < (A - (1 - p) * B) / p ↔
      (1 - p) ^ τ < ((1 - p) ^ (-1 / α) - 1) / (p ^ (-1 / α) - 1) := by
    rw [div_pos_iff_of_pos_right hp0, sub_pos, ← lt_div_iff₀ (Real.rpow_pos_of_pos hb_pos _),
      ← Real.div_rpow ha_pos.le hb_pos.le]
    constructor
    · intro h
      have hp_pos := Real.rpow_lt_rpow h1p0.le h hτ
      rwa [← Real.rpow_mul (div_nonneg ha_pos.le hb_pos.le), one_div_mul_cancel hτ.ne',
        Real.rpow_one] at hp_pos
    · intro h
      have hp_pos := Real.rpow_lt_rpow (Real.rpow_nonneg h1p0.le τ) h (one_div_pos.mpr hτ)
      rwa [← Real.rpow_mul h1p0.le, mul_one_div_cancel hτ.ne', Real.rpow_one] at hp_pos
  by_cases hcond : (1 - p) ^ τ < ((1 - p) ^ (-1 / α) - 1) / (p ^ (-1 / α) - 1)
  · have hpos := hiff.mpr hcond
    have hAB_pos : 0 < A - (1 - p) * B := (div_pos_iff_of_pos_right hp0).mp hpos
    have hpτ_pos : 0 < p ^ τ := Real.rpow_pos_of_pos hp0 τ
    rw [ite_eq_right (not_le.mpr hpos), ite_eq_left hcond]
    congr 1
    rw [Real.div_rpow hAB_pos.le hp0.le,
      show 1 + (A - (1 - p) * B) ^ τ / p ^ τ = (p ^ τ + (A - (1 - p) * B) ^ τ) / p ^ τ by
        field_simp [hpτ_pos.ne'],
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  · have hle := not_lt.mp (mt hiff.mp hcond)
    rw [ite_eq_left hle, ite_eq_right hcond]

/-- Section 3 (Burr, Eq. (24)), right (proved for all `p ∈ (0, 1/2]`, generalizing the source
remark `p ∈ (0, 0.25)`): for `α, τ, s > 0`, `μ ∈ ℝ`, and `p ∈ (0, 1/2]`,
`rightOutsideProb ((burrMeasure α τ s).map (· + μ)) p =
  (p ^ τ / (p ^ τ + ((p ^ (-1 / α) - 1) ^ (1 / τ) -
    (1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (1 / τ)) ^ τ)) ^ α`. -/
theorem rightOutsideProb_burrMeasure {α τ s μ p : ℝ} (hα : 0 < α) (hτ : 0 < τ) (hs : 0 < s)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb ((burrMeasure α τ s).map (· + μ)) p =
      (p ^ τ / (p ^ τ + ((p ^ (-1 / α) - 1) ^ (1 / τ) -
        (1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (1 / τ)) ^ τ)) ^ α := by
  let _ : IsProbabilityMeasure (burrMeasure α τ s) := isProbabilityMeasure_burrMeasure hα hτ hs
  let _ : IsProbabilityMeasure (burrMeasure α τ 1) :=
    isProbabilityMeasure_burrMeasure hα hτ one_pos
  have hscale : burrMeasure α τ s = (burrMeasure α τ 1).map (s * ·) := by
    simpa using (map_mul_burrMeasure hs α τ 1).symm
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hp_lt1 : p < 1 := by linarith
  have hq_pos : 0 < (burrMeasure α τ 1).quantile (1 - p) := by
    rw [quantile_burrMeasure hα hτ one_pos ⟨h1p0, h1p1⟩]
    have hgt : 1 < (1 - (1 - p)) ^ (-1 / α) := by
      rw [sub_sub_cancel]
      exact (Real.one_lt_rpow_iff_of_pos hp0).mpr
        (Or.inr ⟨hp_lt1, div_neg_of_neg_of_pos (by norm_num) hα⟩)
    exact mul_pos one_pos (Real.rpow_pos_of_pos (sub_pos.mpr hgt) _)
  have hr_pos : 0 < rightFence (burrMeasure α τ 1) p :=
    hq_pos.trans_le (quantile_le_rightFence _ hp0 hp1)
  have hrf : rightFence (burrMeasure α τ 1) p =
      (((p ^ (-1 / α) - 1) ^ (1 / τ) - (1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (1 / τ)) / p) := by
    rw [rightFence_def, quantile_burrMeasure hα hτ one_pos ⟨hp0, hp_lt1⟩,
      quantile_burrMeasure hα hτ one_pos ⟨h1p0, h1p1⟩, sub_sub_cancel, one_mul, one_mul]
    field_simp [hp0.ne']
  have hnum_pos : 0 < (p ^ (-1 / α) - 1) ^ (1 / τ) -
      (1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (1 / τ) :=
    (div_pos_iff_of_pos_right hp0).mp (hrf ▸ hr_pos)
  have hpτ_pos : 0 < p ^ τ := Real.rpow_pos_of_pos hp0 τ
  rw [rightOutsideProb_map_add_const μ hp0 hp1, hscale,
    rightOutsideProb_map_const_mul_pos hs hp0 hp1,
    rightOutsideProb_eq_one_sub_cdf, one_sub_cdf_burrMeasure hα hτ one_pos hr_pos.le,
    div_one, hrf, Real.div_rpow hnum_pos.le hp0.le,
    show 1 + ((p ^ (-1 / α) - 1) ^ (1 / τ) -
        (1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (1 / τ)) ^ τ / p ^ τ =
      (p ^ τ + ((p ^ (-1 / α) - 1) ^ (1 / τ) -
        (1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (1 / τ)) ^ τ) / p ^ τ by
      field_simp [hpτ_pos.ne'],
    Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]

end BurrCase

/-! ### 7. Reverse Burr Distribution -/

section ReverseBurrCase

/-- The four-parameter Reverse Burr law (Eq. (25)) with shapes `α, τ > 0`, scale `σ > 0`,
shape-scale weight `δ > 0`, and upper endpoint `μ ∈ ℝ`, constructed canonically from
`burrMeasure α τ (δ ^ (1 / τ) * σ⁻¹)` via `y ↦ μ - y⁻¹`. -/
def reverseBurrMeasure (α τ δ σ μ : ℝ) : Measure ℝ :=
  (burrMeasure α τ (δ ^ (1 / τ) * σ⁻¹)).map (fun y ↦ μ - y⁻¹)

/-- Unfolding identity for `reverseBurrMeasure`. -/
theorem reverseBurrMeasure_def (α τ δ σ μ : ℝ) :
    reverseBurrMeasure α τ δ σ μ =
      (burrMeasure α τ (δ ^ (1 / τ) * σ⁻¹)).map (fun y ↦ μ - y⁻¹) := by rfl

/-- `reverseBurrMeasure α τ δ σ μ` is a probability measure for `α, τ, δ, σ > 0`. -/
theorem isProbabilityMeasure_reverseBurrMeasure {α τ δ σ : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    (hδ : 0 < δ) (hσ : 0 < σ) (μ : ℝ) :
    IsProbabilityMeasure (reverseBurrMeasure α τ δ σ μ) := by
  have hs : 0 < δ ^ (1 / τ) * σ⁻¹ := mul_pos (Real.rpow_pos_of_pos hδ _) (inv_pos.mpr hσ)
  let _ : IsProbabilityMeasure (burrMeasure α τ (δ ^ (1 / τ) * σ⁻¹)) :=
    isProbabilityMeasure_burrMeasure hα hτ hs
  rw [reverseBurrMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable (fun y : ℝ ↦ μ - y⁻¹)).aemeasurable).mpr inferInstance

/-- Exact CDF verification matching Eq. (25):
for `α, τ, δ, σ > 0`, `cdf (reverseBurrMeasure α τ δ σ μ) x` equals
`1 - (δ / (δ + ((μ - x) / σ) ^ (-τ))) ^ α` for `x < μ`, and `1` for `x ≥ μ`. -/
theorem cdf_reverseBurrMeasure_eq {α τ δ σ : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    (hδ : 0 < δ) (hσ : 0 < σ) (μ x : ℝ) :
    cdf (reverseBurrMeasure α τ δ σ μ) x =
      if x < μ then 1 - (δ / (δ + ((μ - x) / σ) ^ (-τ))) ^ α else 1 := by
  have hs : 0 < δ ^ (1 / τ) * σ⁻¹ := mul_pos (Real.rpow_pos_of_pos hδ _) (inv_pos.mpr hσ)
  let B := burrMeasure α τ (δ ^ (1 / τ) * σ⁻¹)
  let _ : IsProbabilityMeasure B := isProbabilityMeasure_burrMeasure hα hτ hs
  let _ : IsProbabilityMeasure (reverseBurrMeasure α τ δ σ μ) :=
    isProbabilityMeasure_reverseBurrMeasure hα hτ hδ hσ μ
  rw [cdf_eq_real, reverseBurrMeasure_def,
    map_measureReal_apply (by fun_prop : Measurable (fun y : ℝ ↦ μ - y⁻¹)) measurableSet_Iic]
  by_cases hx : x < μ
  · have hmx : 0 < μ - x := sub_pos.mpr hx
    have hae : ((fun y : ℝ ↦ μ - y⁻¹) ⁻¹' Iic x) =ᵐ[B] Iic (μ - x)⁻¹ := by
      filter_upwards [ae_pos_burrMeasure α τ (δ ^ (1 / τ) * σ⁻¹)] with y hy
      simp only [mem_preimage, mem_Iic]
      exact ⟨fun h ↦ (le_inv_comm₀ hy hmx).mpr (by linarith),
        fun h ↦ by linarith [(le_inv_comm₀ hy hmx).mp h]⟩
    rw [ite_eq_left hx, measureReal_congr hae, ← cdf_eq_real,
      cdf_burrMeasure_of_pos hα hτ hs (inv_pos.mpr hmx)]
    congr 1
    have hpow : ((μ - x)⁻¹ / (δ ^ (1 / τ) * σ⁻¹)) ^ τ = δ⁻¹ * ((μ - x) / σ) ^ (-τ) := by
      have hdiv : (μ - x)⁻¹ / (δ ^ (1 / τ) * σ⁻¹) = (δ ^ (1 / τ))⁻¹ * ((μ - x) / σ)⁻¹ := by
        field_simp [hmx.ne', hσ.ne', (Real.rpow_pos_of_pos hδ (1 / τ)).ne']
      rw [hdiv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le,
        one_div_mul_cancel hτ.ne', Real.rpow_one,
        Real.inv_rpow (div_nonneg hmx.le hσ.le), Real.rpow_neg (div_nonneg hmx.le hσ.le)]
    rw [hpow, show 1 + δ⁻¹ * ((μ - x) / σ) ^ (-τ) = (δ + ((μ - x) / σ) ^ (-τ)) / δ by
      field_simp [hδ.ne'], Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
      inv_div]
  · have hmx : μ - x ≤ 0 := sub_nonpos.mpr (not_lt.mp hx)
    have hae : ((fun y : ℝ ↦ μ - y⁻¹) ⁻¹' Iic x) =ᵐ[B] univ := by
      filter_upwards [ae_pos_burrMeasure α τ (δ ^ (1 / τ) * σ⁻¹)] with y hy
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      have hy_inv : 0 < y⁻¹ := inv_pos.mpr hy
      linarith
    rw [ite_eq_right hx, measureReal_congr hae, probReal_univ]

/-- Affine reduction of `reverseBurrMeasure α τ δ σ μ` to the standard parameter choice
`reverseBurrMeasure α τ 1 1 0`. -/
theorem reverseBurrMeasure_eq_map_affine {α τ δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    reverseBurrMeasure α τ δ σ μ =
      ((reverseBurrMeasure α τ 1 1 0).map ((δ ^ (-1 / τ) * σ) * ·)).map (· + μ) := by
  have hc_inv : 0 < δ ^ (1 / τ) * σ⁻¹ := mul_pos (Real.rpow_pos_of_pos hδ _) (inv_pos.mpr hσ)
  have hbm : burrMeasure α τ (δ ^ (1 / τ) * σ⁻¹) =
      (burrMeasure α τ 1).map ((δ ^ (1 / τ) * σ⁻¹) * ·) := by
    simpa using (map_mul_burrMeasure hc_inv α τ 1).symm
  rw [reverseBurrMeasure_def, reverseBurrMeasure_def, Real.one_rpow, inv_one, mul_one, hbm,
    Measure.map_map (by fun_prop) (measurable_const_mul _),
    Measure.map_map (measurable_const_mul _) (by fun_prop),
    Measure.map_map (measurable_add_const μ) (by fun_prop)]
  congr 1; ext y
  simp only [Function.comp_apply, zero_sub]
  have hprod : (δ ^ (-1 / τ) * σ) * (δ ^ (1 / τ) * σ⁻¹) = 1 := by
    have hd : δ ^ (-1 / τ) * δ ^ (1 / τ) = 1 := by
      rw [← Real.rpow_add hδ, show -1 / τ + 1 / τ = 0 by ring, Real.rpow_zero]
    calc (δ ^ (-1 / τ) * σ) * (δ ^ (1 / τ) * σ⁻¹)
        = (δ ^ (-1 / τ) * δ ^ (1 / τ)) * (σ * σ⁻¹) := by ring
      _ = 1 * 1 := by rw [hd, mul_inv_cancel₀ hσ.ne']
      _ = 1 := mul_one 1
  rw [mul_inv_rev, mul_neg]
  have hsimp : (δ ^ (-1 / τ) * σ) * y⁻¹ = y⁻¹ * (δ ^ (1 / τ) * σ⁻¹)⁻¹ := by
    have : (δ ^ (1 / τ) * σ⁻¹)⁻¹ = δ ^ (-1 / τ) * σ :=
      inv_eq_of_mul_eq_one_left hprod
    rw [this, mul_comm]
  rw [hsimp, sub_eq_neg_add, add_comm]

/-- Continuity of `cdf (reverseBurrMeasure α τ 1 1 0)` (`α, τ > 0`). -/
theorem continuous_cdf_reverseBurrMeasure_std {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) :
    Continuous (cdf (reverseBurrMeasure α τ 1 1 0)) := by
  let _ : IsProbabilityMeasure (reverseBurrMeasure α τ 1 1 0) :=
    isProbabilityMeasure_reverseBurrMeasure hα hτ one_pos one_pos 0
  have hnull : NullSingletonClass (reverseBurrMeasure α τ 1 1 0) := by
    constructor; intro x
    rw [reverseBurrMeasure_def, Real.one_rpow, inv_one, mul_one,
      Measure.map_apply (by fun_prop : Measurable (fun y : ℝ ↦ 0 - y⁻¹))
        (measurableSet_singleton x)]
    by_cases hx : x < 0
    · have hsub : (fun y : ℝ ↦ 0 - y⁻¹) ⁻¹' {x} ⊆ {(-x)⁻¹} := fun y hy ↦ by
        simp only [mem_preimage, zero_sub, mem_singleton_iff] at hy ⊢
        exact inv_eq_iff_eq_inv.mp (by linarith)
      exact measure_mono_null hsub (measure_singleton _)
    · have hsub : (fun y : ℝ ↦ 0 - y⁻¹) ⁻¹' {x} ⊆ Iic 0 := fun y hy ↦ by
        simp only [mem_preimage, zero_sub, mem_singleton_iff, mem_Iic] at hy ⊢
        by_contra hy_pos
        have : -y⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr (not_le.mp hy_pos))
        linarith
      exact measure_mono_null hsub (burrMeasure_Iic_zero α τ 1)
  exact Measure.continuous_cdf_of_noAtoms (reverseBurrMeasure α τ 1 1 0)

/-- Closed-form quantile of `reverseBurrMeasure α τ 1 1 0` (`α, τ > 0`) at `u ∈ (0, 1)`:
`(reverseBurrMeasure α τ 1 1 0).quantile u = -((1 - u) ^ (-1 / α) - 1) ^ (-1 / τ)`. -/
theorem quantile_reverseBurrMeasure_std {α τ u : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    (hu : u ∈ Ioo 0 1) :
    (reverseBurrMeasure α τ 1 1 0).quantile u =
      -((1 - u) ^ (-1 / α) - 1) ^ (-1 / τ) := by
  let _ : IsProbabilityMeasure (burrMeasure α τ 1) :=
    isProbabilityMeasure_burrMeasure hα hτ one_pos
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hgt : 1 < (1 - u) ^ (-1 / α) :=
    (Real.one_lt_rpow_iff_of_pos h1u).mpr (Or.inr ⟨by linarith [hu.1],
      div_neg_of_neg_of_pos (by norm_num) hα⟩)
  have hsub_pos : 0 < (1 - u) ^ (-1 / α) - 1 := sub_pos.mpr hgt
  have hmono : MonotoneOn (fun y : ℝ ↦ 0 - y⁻¹) (Ioi 0) := fun a ha b hb hab ↦ by
    dsimp only
    linarith [inv_anti₀ ha hab]
  have hcont : ContinuousOn (fun y : ℝ ↦ 0 - y⁻¹) (Ioi 0) :=
    continuousOn_const.sub (continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt hx)
  have hstd : reverseBurrMeasure α τ 1 1 0 = (burrMeasure α τ 1).map (fun y ↦ 0 - y⁻¹) := by
    rw [reverseBurrMeasure_def, Real.one_rpow, inv_one, mul_one]
  have hpow : (((1 - u) ^ (-1 / α) - 1) ^ (1 / τ))⁻¹ = ((1 - u) ^ (-1 / α) - 1) ^ (-1 / τ) := by
    rw [← Real.rpow_neg hsub_pos.le]
    congr 1
    ring
  rw [hstd, Measure.quantile_map_of_monotoneOn ordConnected_Ioi (ae_pos_burrMeasure α τ 1)
    hmono hcont hu.1 hu.2, quantile_burrMeasure hα hτ one_pos hu, one_mul, zero_sub, hpow]

/-- Section 3 (Reverse Burr, Eq. (25)), left:
for `α, τ, δ, σ > 0`, `μ ∈ ℝ`, and `p ∈ (0, 1/2]`,
`leftOutsideProb (reverseBurrMeasure α τ δ σ μ) p =
  1 - (1 / (1 + p ^ τ * (((1 - p) ^ (-1 / α) - 1) ^ (-1 / τ) -
    (1 - p) * (p ^ (-1 / α) - 1) ^ (-1 / τ)) ^ (-τ))) ^ α`. -/
theorem leftOutsideProb_reverseBurrMeasure {α τ δ σ μ p : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    (hδ : 0 < δ) (hσ : 0 < σ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (reverseBurrMeasure α τ δ σ μ) p =
      1 - (1 / (1 + p ^ τ * (((1 - p) ^ (-1 / α) - 1) ^ (-1 / τ) -
        (1 - p) * (p ^ (-1 / α) - 1) ^ (-1 / τ)) ^ (-τ))) ^ α := by
  have hc : 0 < δ ^ (-1 / τ) * σ := mul_pos (Real.rpow_pos_of_pos hδ _) hσ
  let _ : IsProbabilityMeasure (reverseBurrMeasure α τ 1 1 0) :=
    isProbabilityMeasure_reverseBurrMeasure hα hτ one_pos one_pos 0
  let _ : IsProbabilityMeasure ((reverseBurrMeasure α τ 1 1 0).map ((δ ^ (-1 / τ) * σ) * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr inferInstance
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hp_lt1 : p < 1 := by linarith
  have hq_neg : (reverseBurrMeasure α τ 1 1 0).quantile p < 0 := by
    rw [quantile_reverseBurrMeasure_std hα hτ ⟨hp0, hp_lt1⟩]
    have hgt : 1 < (1 - p) ^ (-1 / α) :=
      (Real.one_lt_rpow_iff_of_pos h1p0).mpr
        (Or.inr ⟨h1p1, div_neg_of_neg_of_pos (by norm_num) hα⟩)
    exact neg_neg_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hgt) _)
  have hlf_neg : leftFence (reverseBurrMeasure α τ 1 1 0) p < 0 :=
    (leftFence_le_quantile _ hp0 hp1).trans_lt hq_neg
  have hlf : leftFence (reverseBurrMeasure α τ 1 1 0) p =
      -((((1 - p) ^ (-1 / α) - 1) ^ (-1 / τ) -
        (1 - p) * (p ^ (-1 / α) - 1) ^ (-1 / τ)) / p) := by
    rw [leftFence_def, quantile_reverseBurrMeasure_std hα hτ ⟨hp0, hp_lt1⟩,
      quantile_reverseBurrMeasure_std hα hτ ⟨h1p0, h1p1⟩, sub_sub_cancel]
    field_simp [hp0.ne']; ring
  have hnum_pos : 0 < ((1 - p) ^ (-1 / α) - 1) ^ (-1 / τ) -
      (1 - p) * (p ^ (-1 / α) - 1) ^ (-1 / τ) := by
    have hpos : 0 < -leftFence (reverseBurrMeasure α τ 1 1 0) p := neg_pos.mpr hlf_neg
    rw [hlf, neg_neg] at hpos
    exact (div_pos_iff_of_pos_right hp0).mp hpos
  rw [reverseBurrMeasure_eq_map_affine hδ hσ,
    leftOutsideProb_map_add_const μ hp0 hp1,
    leftOutsideProb_map_const_mul_pos hc hp0 hp1,
    leftOutsideProb_eq_cdf_of_continuous_cdf _ (continuous_cdf_reverseBurrMeasure_std hα hτ),
    cdf_reverseBurrMeasure_eq hα hτ one_pos one_pos 0,
    ite_eq_left hlf_neg, hlf, zero_sub, neg_neg, div_one,
    Real.div_rpow hnum_pos.le hp0.le, Real.rpow_neg hnum_pos.le, Real.rpow_neg hp0.le,
    div_inv_eq_mul, mul_comm _ (p ^ τ)]

/-- Section 3 (Reverse Burr, Eq. (25)), right (repaired from the negative base
`((1 - p) [...]^{-1/τ} - [...]^{-1/τ})^{-τ}` at line 664 to the positive base `-R * p > 0`, i.e.
`([p^{-1/α} - 1]^{-1/τ} - (1 - p) [(1 - p)^{-1/α} - 1]^{-1/τ})^{-τ}`; see `README.md`):
for `α, τ, δ, σ > 0`, `μ ∈ ℝ`, and `p ∈ (0, 1/2]`,
`rightOutsideProb (reverseBurrMeasure α τ δ σ μ) p` equals
`(1 / (1 + p ^ τ * ((p ^ (-1 / α) - 1) ^ (-1 / τ) -
  (1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (-1 / τ)) ^ (-τ))) ^ α`
when `(1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (-1 / τ) < (p ^ (-1 / α) - 1) ^ (-1 / τ)`, and `0`
otherwise. -/
theorem rightOutsideProb_reverseBurrMeasure {α τ δ σ μ p : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    (hδ : 0 < δ) (hσ : 0 < σ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (reverseBurrMeasure α τ δ σ μ) p =
      if (1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (-1 / τ) < (p ^ (-1 / α) - 1) ^ (-1 / τ) then
        (1 / (1 + p ^ τ * ((p ^ (-1 / α) - 1) ^ (-1 / τ) -
          (1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (-1 / τ)) ^ (-τ))) ^ α
      else 0 := by
  have hc : 0 < δ ^ (-1 / τ) * σ := mul_pos (Real.rpow_pos_of_pos hδ _) hσ
  let _ : IsProbabilityMeasure (reverseBurrMeasure α τ 1 1 0) :=
    isProbabilityMeasure_reverseBurrMeasure hα hτ one_pos one_pos 0
  let _ : IsProbabilityMeasure ((reverseBurrMeasure α τ 1 1 0).map ((δ ^ (-1 / τ) * σ) * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr inferInstance
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hp_lt1 : p < 1 := by linarith
  have hrf : rightFence (reverseBurrMeasure α τ 1 1 0) p =
      -(((p ^ (-1 / α) - 1) ^ (-1 / τ) -
        (1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (-1 / τ)) / p) := by
    rw [rightFence_def, quantile_reverseBurrMeasure_std hα hτ ⟨hp0, hp_lt1⟩,
      quantile_reverseBurrMeasure_std hα hτ ⟨h1p0, h1p1⟩, sub_sub_cancel]
    field_simp [hp0.ne']; ring
  rw [reverseBurrMeasure_eq_map_affine hδ hσ,
    rightOutsideProb_map_add_const μ hp0 hp1,
    rightOutsideProb_map_const_mul_pos hc hp0 hp1,
    rightOutsideProb_eq_one_sub_cdf, cdf_reverseBurrMeasure_eq hα hτ one_pos one_pos 0, hrf]
  by_cases hcond :
      (1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (-1 / τ) < (p ^ (-1 / α) - 1) ^ (-1 / τ)
  · have hnum_pos : 0 < (p ^ (-1 / α) - 1) ^ (-1 / τ) -
        (1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (-1 / τ) := sub_pos.mpr hcond
    have hneg : -(((p ^ (-1 / α) - 1) ^ (-1 / τ) -
        (1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (-1 / τ)) / p) < 0 :=
      neg_neg_of_pos (div_pos hnum_pos hp0)
    rw [ite_eq_left hneg, ite_eq_left hcond, sub_sub_cancel, zero_sub, neg_neg, div_one,
      Real.div_rpow hnum_pos.le hp0.le, Real.rpow_neg hnum_pos.le, Real.rpow_neg hp0.le,
      div_inv_eq_mul, mul_comm _ (p ^ τ)]
  · have hnum_nonpos : (p ^ (-1 / α) - 1) ^ (-1 / τ) -
        (1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (-1 / τ) ≤ 0 := sub_nonpos.mpr (not_lt.mp hcond)
    have hnn : ¬ (-(((p ^ (-1 / α) - 1) ^ (-1 / τ) -
        (1 - p) * ((1 - p) ^ (-1 / α) - 1) ^ (-1 / τ)) / p) < 0) :=
      not_lt.mpr (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hnum_nonpos hp0.le))
    rw [ite_eq_right hnn, ite_eq_right hcond, sub_self]

end ReverseBurrCase

end Papers.arxiv_1902_03810

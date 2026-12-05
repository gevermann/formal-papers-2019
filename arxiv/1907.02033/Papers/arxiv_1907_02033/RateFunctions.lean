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

public import PaperLib.Probability.LargeDeviations.CramerRate
public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Probability.LargeDeviations.Contraction

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Large Deviation Rate Functions for Empirical Cumulative Hazard Rates

Definitions and foundational analytic properties of the Bernoulli relative-entropy rate function
$\tilde I_p$, the cumulative-hazard rate function $I_p$, the centered rate function $J_p$, and the
two-parameter rate function $I(y, t)$, together with the extended-real negative-logarithm
contraction map `negLogENNReal : ℝ → ℝ≥0∞` and exact contraction-principle identification.

## Main declarations

- `Papers.arxiv_1907_02033.bernoulliRateFun`, `Papers.arxiv_1907_02033.bernoulliENNRate`:
  Bernoulli large-deviation rate function $\tilde I_p$ on `[0, 1]` and `ℝ≥0∞`-valued on `ℝ`.
- `Papers.arxiv_1907_02033.negLogENNReal`: continuous extended negative logarithm
  $x \mapsto (-\ln x)_+$ from `ℝ` to `ℝ≥0∞`, mapping `[0, 1]` onto `[0, ∞]`.
- `Papers.arxiv_1907_02033.cumHazardRateFun`, `Papers.arxiv_1907_02033.cumHazardENNRate`:
  cumulative-hazard rate function $I_p$ on `[0, ∞)` and `[0, ∞]`.
- `Papers.arxiv_1907_02033.centeredCumHazardRateFun`: centered rate function
  $J_p(z) = I_p(z - \ln p)$ shifted so the true cumulative hazard sits at the origin.
- `Papers.arxiv_1907_02033.twoParamCumHazardRateFun`: two-parameter rate function
  $I(y, t) = I_{S(t)}(y)$.
- `Papers.arxiv_1907_02033.contractedRate_negLogENNReal_bernoulli`: exact identification of the
  contracted rate function of `bernoulliMeasure 1 0 p` under `negLogENNReal` with
  `cumHazardENNRate`.

## Source correspondence

Formalizes Sections 3 and 5 of Niklas Hohmann,
"Large Deviations of the Estimated Cumulative Hazard Rate", `arXiv:1907.02033v1`:
- Equations (6), (8), (10), and (21): `bernoulliRateFun`, `cumHazardRateFun`,
  `centeredCumHazardRateFun`,
  `twoParamCumHazardRateFun`.
- Contraction identity $I_p(y) = \tilde I_p(e^{-y})$ on $[0, \infty]$:
  `contractedRate_negLogENNReal_bernoulli`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1907_02033

/-! ### Bernoulli rate function $\tilde I_p$ -/

/-- The Bernoulli relative-entropy rate function
$\tilde I_p(x) = x \ln(x / p) + (1 - x) \ln((1 - x) / (1 - p))$ for $x \in [0, 1]$ and
$p \in (0, 1)$, totalized to `0` outside `[0, 1]`. -/
noncomputable def bernoulliRateFun (p x : ℝ) : ℝ :=
  if x ∈ Icc (0 : ℝ) 1 then
    x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p))
  else 0

/-- Definitional unfolding of `bernoulliRateFun`. -/
theorem bernoulliRateFun_def (p x : ℝ) :
    bernoulliRateFun p x =
      if x ∈ Icc (0 : ℝ) 1 then
        x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p))
      else 0 := by
  unfold bernoulliRateFun; rfl

/-- Evaluation of `bernoulliRateFun` on `x ∈ [0, 1]`. -/
@[simp]
theorem bernoulliRateFun_of_mem_Icc (p : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    bernoulliRateFun p x = x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) := by
  rw [bernoulliRateFun_def, ite_eq_left hx]

/-- Evaluation of `bernoulliRateFun` outside `[0, 1]`. -/
@[simp]
theorem bernoulliRateFun_of_notMem_Icc (p : ℝ) {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    bernoulliRateFun p x = 0 := by
  rw [bernoulliRateFun_def, ite_eq_right hx]

/-- Evaluation of `bernoulliRateFun` at `x = 0`. -/
theorem bernoulliRateFun_zero (p : ℝ) : bernoulliRateFun p 0 = -Real.log (1 - p) := by
  simp [log_inv]

/-- Evaluation of `bernoulliRateFun` at `x = 1`. -/
theorem bernoulliRateFun_one (p : ℝ) : bernoulliRateFun p 1 = -Real.log p := by
  simp [log_inv]

/-- Evaluation of `bernoulliRateFun` at `x = p` for `p ∈ (0, 1)`. -/
@[simp]
theorem bernoulliRateFun_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    bernoulliRateFun p p = 0 := by
  rw [bernoulliRateFun_of_mem_Icc p ⟨hp0.le, hp1.le⟩, div_self hp0.ne',
    div_self (sub_pos.mpr hp1).ne']
  simp

/-- Nonnegativity of `bernoulliRateFun p x` for `p ∈ (0, 1)` and `x ∈ [0, 1]`. -/
theorem bernoulliRateFun_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ bernoulliRateFun p x := by
  rw [bernoulliRateFun_of_mem_Icc p hx]
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  rcases hx.1.eq_or_lt with rfl | hx0
  · simp [log_inv, neg_nonneg.mpr (Real.log_nonpos hp1'.le (by linarith))]
  rcases hx.2.eq_or_lt with rfl | hx1
  · simp [log_inv, neg_nonneg.mpr (Real.log_nonpos hp0.le hp1.le)]
  have hx1' : 0 < 1 - x := sub_pos.mpr hx1
  have h1 : x * (1 - p / x) ≤ x * Real.log (x / p) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hx0 hp0)
    rw [inv_div] at this
    exact mul_le_mul_of_nonneg_left this hx0.le
  have h2 : (1 - x) * (1 - (1 - p) / (1 - x)) ≤ (1 - x) * Real.log ((1 - x) / (1 - p)) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hx1' hp1')
    rw [inv_div] at this
    exact mul_le_mul_of_nonneg_left this hx1'.le
  have hsum : x * (1 - p / x) + (1 - x) * (1 - (1 - p) / (1 - x)) = 0 := by
    field_simp [hx0.ne', hx1'.ne']; ring
  linarith

/-- Unique zero characterization of `bernoulliRateFun p x` for `p ∈ (0, 1)` and `x ∈ [0, 1]`. -/
theorem bernoulliRateFun_eq_zero_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : bernoulliRateFun p x = 0 ↔ x = p := by
  refine ⟨fun h0 ↦ ?_, fun hxp ↦ by rw [hxp]; exact bernoulliRateFun_self hp0 hp1⟩
  rw [bernoulliRateFun_of_mem_Icc p hx] at h0
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  rcases hx.1.eq_or_lt with rfl | hx0
  · exfalso
    have hpos : 0 < -Real.log (1 - p) := neg_pos.mpr (Real.log_neg hp1' (by linarith))
    have heq : 0 * Real.log (0 / p) + (1 - 0) * Real.log ((1 - 0) / (1 - p)) =
        -Real.log (1 - p) := by
      simp [log_inv]
    linarith
  rcases hx.2.eq_or_lt with rfl | hx1
  · exfalso
    have hpos : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp0 hp1)
    have heq : 1 * Real.log (1 / p) + (1 - 1) * Real.log ((1 - 1) / (1 - p)) =
        -Real.log p := by
      simp [log_inv]
    linarith
  have hx1' : 0 < 1 - x := sub_pos.mpr hx1
  have h1 : x * (1 - p / x) ≤ x * Real.log (x / p) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hx0 hp0)
    rw [inv_div] at this
    exact mul_le_mul_of_nonneg_left this hx0.le
  have h2 : (1 - x) * (1 - (1 - p) / (1 - x)) ≤ (1 - x) * Real.log ((1 - x) / (1 - p)) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hx1' hp1')
    rw [inv_div] at this
    exact mul_le_mul_of_nonneg_left this hx1'.le
  have hsum : x * (1 - p / x) + (1 - x) * (1 - (1 - p) / (1 - x)) = 0 := by
    field_simp [hx0.ne', hx1'.ne']; ring
  have heq1 : x * Real.log (x / p) = x * (1 - p / x) := by linarith
  have hlog_eq : Real.log (x / p) = 1 - p / x := mul_left_cancel₀ hx0.ne' heq1
  by_contra hne
  have hstrict : Real.log (p / x) < p / x - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hp0 hx0)
      (fun hd ↦ hne ((div_eq_one_iff_eq hx0.ne').mp hd).symm)
  rw [← inv_div, Real.log_inv, inv_div] at hstrict
  linarith

/-- Extended nonnegative Bernoulli rate function
$\tilde I_p : \mathbb{R} \to \mathbb{R}_{\ge 0}^\infty$, equal to
`ENNReal.ofReal (bernoulliRateFun p x)` on `[0, 1]` and `∞` outside `[0, 1]`. -/
noncomputable def bernoulliENNRate (p x : ℝ) : ℝ≥0∞ :=
  if x ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (bernoulliRateFun p x) else ∞

/-- Definitional unfolding of `bernoulliENNRate`. -/
theorem bernoulliENNRate_def (p x : ℝ) :
    bernoulliENNRate p x =
      if x ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (bernoulliRateFun p x) else ∞ := by
  unfold bernoulliENNRate; rfl

/-- Evaluation of `bernoulliENNRate` on `[0, 1]`. -/
@[simp]
theorem bernoulliENNRate_of_mem_Icc (p : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    bernoulliENNRate p x = ENNReal.ofReal (bernoulliRateFun p x) := by
  rw [bernoulliENNRate_def, ite_eq_left hx]

/-- Evaluation of `bernoulliENNRate` outside `[0, 1]`. -/
@[simp]
theorem bernoulliENNRate_of_notMem_Icc (p : ℝ) {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    bernoulliENNRate p x = ∞ := by
  rw [bernoulliENNRate_def, ite_eq_right hx]

/-- Identification of `bernoulliENNRate` with the Cramér rate function of `bernoulliMeasure 1 0 p`
and with the Bernoulli Kullback–Leibler divergence on `[0, 1]`. -/
theorem cramerRate_id_bernoulliMeasure_eq_bernoulliENNRate {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (x : ℝ) :
    cramerRate id (bernoulliMeasure (1 : ℝ) 0 p) x = bernoulliENNRate (p : ℝ) x := by
  rw [cramerRate_id_bernoulliMeasure hp0 hp1 x, bernoulliENNRate_def]
  split_ifs with hx
  · have hν : ∀ b : Bool, bernoulliMeasure true false p {b} ≠ 0 := by
      rintro (_ | _)
      · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]
        exact ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp (sub_pos.mpr hp1).ne')
      · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]
        exact ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp hp0.ne')
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν, Fintype.sum_bool,
      bernoulliMeasure_real_apply_of_mem_of_notMem ⟨x, hx⟩
        (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_real_apply_of_notMem_of_mem ⟨x, hx⟩
        (measurableSet_singleton false) (by simp) rfl,
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl,
      probReal_univ, probReal_univ, bernoulliRateFun_of_mem_Icc (p : ℝ) hx]
    congr 1; ring
  · rfl

/-! ### Extended negative-logarithm contraction map `negLogENNReal` -/

/-- The extended negative-logarithm map $x \mapsto (-\ln x)_+$ from `ℝ` to `ℝ≥0∞`, mapping
$(-\infty, 0]$ to $\infty$, $(0, 1)$ to $-\ln x \in (0, \infty)$, and $[1, \infty)$ to $0$. -/
noncomputable def negLogENNReal (x : ℝ) : ℝ≥0∞ :=
  (-ENNReal.log (ENNReal.ofReal x)).toENNReal

/-- Definitional unfolding of `negLogENNReal`. -/
theorem negLogENNReal_def (x : ℝ) :
    negLogENNReal x = (-ENNReal.log (ENNReal.ofReal x)).toENNReal := by
  unfold negLogENNReal; rfl

/-- `negLogENNReal x` equals `∞` for all `x ≤ 0`. -/
@[simp]
theorem negLogENNReal_of_nonpos {x : ℝ} (hx : x ≤ 0) : negLogENNReal x = ∞ := by
  simp [negLogENNReal_def, ENNReal.ofReal_of_nonpos hx]

/-- `negLogENNReal x` equals `ENNReal.ofReal (-Real.log x)` for `0 < x ≤ 1`. -/
theorem negLogENNReal_of_pos_of_le_one {x : ℝ} (hx0 : 0 < x) (_hx1 : x ≤ 1) :
    negLogENNReal x = ENNReal.ofReal (-Real.log x) := by
  rw [negLogENNReal_def, ENNReal.log_ofReal_of_pos hx0, ← EReal.coe_neg,
    EReal.real_coe_toENNReal]

/-- `negLogENNReal x` equals `0` for all `1 ≤ x`. -/
@[simp]
theorem negLogENNReal_of_one_le {x : ℝ} (hx : 1 ≤ x) : negLogENNReal x = 0 := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [negLogENNReal_def, ENNReal.log_ofReal_of_pos hx0, ← EReal.coe_neg,
    EReal.toENNReal_eq_zero_iff]
  exact EReal.coe_nonpos.mpr (neg_nonpos.mpr hlog)

/-- `negLogENNReal (Real.exp (-r))` equals `ENNReal.ofReal r` for every `0 ≤ r`. -/
@[simp]
theorem negLogENNReal_exp_neg {r : ℝ} (hr : 0 ≤ r) :
    negLogENNReal (Real.exp (-r)) = ENNReal.ofReal r := by
  rw [negLogENNReal_of_pos_of_le_one (Real.exp_pos (-r))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)),
    Real.log_exp, neg_neg]

/-- Global continuity of `negLogENNReal : ℝ → ℝ≥0∞`. -/
theorem continuous_negLogENNReal : Continuous negLogENNReal := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases lt_trichotomy x₀ 0 with hx0 | rfl | hx0
  · rw [ContinuousAt, negLogENNReal_of_nonpos hx0.le]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_lt_nhds hx0] with x hx
    exact (negLogENNReal_of_nonpos hx.le).symm
  · rw [ContinuousAt, negLogENNReal_of_nonpos le_rfl, ENNReal.tendsto_nhds_top_iff_nnreal]
    intro B
    have hpos : 0 < Real.exp (-(B : ℝ)) := Real.exp_pos _
    filter_upwards [eventually_lt_nhds hpos] with x hx
    by_cases hxle : x ≤ 0
    · simp [negLogENNReal_of_nonpos hxle]
    · push Not at hxle
      have hx1 : x ≤ 1 := hx.le.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr B.coe_nonneg))
      rw [negLogENNReal_of_pos_of_le_one hxle hx1, ENNReal.coe_nnreal_eq,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg B.coe_nonneg]
      have hlog : Real.log x < -(B : ℝ) := (Real.log_lt_iff_lt_exp hxle).mpr hx
      linarith
  · rcases lt_trichotomy x₀ 1 with hx1 | rfl | hx1
    · have hcont : ContinuousAt (fun x : ℝ ↦ ENNReal.ofReal (-Real.log x)) x₀ :=
        ENNReal.continuous_ofReal.continuousAt.comp
          (continuousAt_neg.comp (Real.continuousAt_log hx0.ne'))
      refine hcont.congr ?_
      filter_upwards [Ioo_mem_nhds hx0 hx1] with x hx
      exact (negLogENNReal_of_pos_of_le_one hx.1 hx.2.le).symm
    · have hcont : ContinuousAt (fun x : ℝ ↦ ENNReal.ofReal (max (-Real.log x) 0)) 1 :=
        ENNReal.continuous_ofReal.continuousAt.comp
          ((continuous_id.max continuous_const).continuousAt.comp
            (continuousAt_neg.comp (Real.continuousAt_log one_ne_zero)))
      have hval : ENNReal.ofReal (max (-Real.log 1) 0) = negLogENNReal 1 := by simp
      rw [ContinuousAt] at hcont ⊢
      rw [← hval]
      refine hcont.congr' ?_
      filter_upwards [eventually_gt_nhds zero_lt_one] with x hx
      by_cases hxle : x ≤ 1
      · rw [negLogENNReal_of_pos_of_le_one hx hxle,
          max_eq_left (neg_nonneg.mpr (Real.log_nonpos hx.le hxle))]
      · push Not at hxle
        rw [negLogENNReal_of_one_le hxle.le,
          max_eq_right (neg_nonpos.mpr (Real.log_nonneg hxle.le)), ENNReal.ofReal_zero]
    · rw [ContinuousAt, negLogENNReal_of_one_le hx1.le]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_gt_nhds hx1] with x hx
      exact (negLogENNReal_of_one_le hx.le).symm

/-- Exact characterization of the preimage fibers of `negLogENNReal`. -/
theorem negLogENNReal_eq_iff (x : ℝ) (y : ℝ≥0∞) :
    negLogENNReal x = y ↔
      (y = ∞ ∧ x ≤ 0) ∨ (y = 0 ∧ 1 ≤ x) ∨ (y ≠ ∞ ∧ y ≠ 0 ∧ x = Real.exp (-y.toReal)) := by
  by_cases hy_top : y = ∞
  · subst hy_top
    simp only [true_and, ENNReal.top_ne_zero, false_and, ne_eq, not_true_eq_false, or_false]
    refine ⟨fun h ↦ ?_, fun hx ↦ negLogENNReal_of_nonpos hx⟩
    by_contra hx
    push Not at hx
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [negLogENNReal_of_pos_of_le_one hx hx1] at h
      exact ENNReal.ofReal_ne_top h
    · rw [negLogENNReal_of_one_le hx1.le] at h
      exact ENNReal.zero_ne_top h
  by_cases hy_zero : y = 0
  · subst hy_zero
    simp only [ENNReal.zero_ne_top, false_and, true_and, ne_eq, not_true_eq_false,
      not_false_eq_true, false_or, or_false]
    refine ⟨fun h ↦ ?_, fun hx ↦ negLogENNReal_of_one_le hx⟩
    by_contra hx
    push Not at hx
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [negLogENNReal_of_nonpos hx0] at h
      exact ENNReal.top_ne_zero h
    · rw [negLogENNReal_of_pos_of_le_one hx0 hx.le, ENNReal.ofReal_eq_zero] at h
      have hlog : Real.log x < 0 := Real.log_neg hx0 hx
      linarith
  simp only [hy_top, false_and, hy_zero, ne_eq, not_false_eq_true, true_and, false_or]
  have hy_pos : 0 < y.toReal := ENNReal.toReal_pos hy_zero hy_top
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx0 : x ≤ 0
    · rw [negLogENNReal_of_nonpos hx0] at h
      exact absurd h.symm hy_top
    push Not at hx0
    by_cases hx1 : 1 ≤ x
    · rw [negLogENNReal_of_one_le hx1] at h
      exact absurd h.symm hy_zero
    push Not at hx1
    rw [negLogENNReal_of_pos_of_le_one hx0 hx1.le, ← ENNReal.ofReal_toReal hy_top,
      ENNReal.ofReal_eq_ofReal_iff (neg_nonneg.mpr (Real.log_nonpos hx0.le hx1.le))
        hy_pos.le] at h
    have hlog : Real.log x = -y.toReal := by linarith
    rw [← Real.exp_log hx0, hlog]
  · rw [h, negLogENNReal_exp_neg hy_pos.le, ENNReal.ofReal_toReal hy_top]

/-! ### Cumulative hazard rate function $I_p$, centered rate $J_p$, and two-parameter rate
$I(y, t)$ -/

/-- The cumulative-hazard large-deviation rate function
$I_p(y) = e^{-y} \ln(e^{-y}/p) + (1 - e^{-y})\ln((1 - e^{-y})/(1 - p))$ for $y \ge 0$,
totalized to `0` for $y < 0$. -/
noncomputable def cumHazardRateFun (p y : ℝ) : ℝ :=
  if 0 ≤ y then
    Real.exp (-y) * Real.log (Real.exp (-y) / p) +
      (1 - Real.exp (-y)) * Real.log ((1 - Real.exp (-y)) / (1 - p))
  else 0

/-- Definitional unfolding of `cumHazardRateFun`. -/
theorem cumHazardRateFun_def (p y : ℝ) :
    cumHazardRateFun p y =
      if 0 ≤ y then
        Real.exp (-y) * Real.log (Real.exp (-y) / p) +
          (1 - Real.exp (-y)) * Real.log ((1 - Real.exp (-y)) / (1 - p))
      else 0 := by
  unfold cumHazardRateFun; rfl

/-- Evaluation of `cumHazardRateFun` for `0 ≤ y`. -/
@[simp]
theorem cumHazardRateFun_of_nonneg (p : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    cumHazardRateFun p y =
      Real.exp (-y) * Real.log (Real.exp (-y) / p) +
        (1 - Real.exp (-y)) * Real.log ((1 - Real.exp (-y)) / (1 - p)) := by
  rw [cumHazardRateFun_def, ite_eq_left hy]

/-- Evaluation of `cumHazardRateFun` for `y < 0`. -/
@[simp]
theorem cumHazardRateFun_of_neg (p : ℝ) {y : ℝ} (hy : y < 0) :
    cumHazardRateFun p y = 0 := by
  rw [cumHazardRateFun_def, ite_eq_right (not_le.mpr hy)]

/-- Relation $I_p(y) = \tilde I_p(e^{-y})$ for all `0 ≤ y`. -/
theorem cumHazardRateFun_eq_bernoulliRateFun_exp_neg (p : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    cumHazardRateFun p y = bernoulliRateFun p (Real.exp (-y)) := by
  have hmem : Real.exp (-y) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos (-y)).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)⟩
  rw [cumHazardRateFun_of_nonneg p hy, bernoulliRateFun_of_mem_Icc p hmem]

/-- Evaluation of `cumHazardRateFun` at `y = 0`. -/
theorem cumHazardRateFun_zero (p : ℝ) : cumHazardRateFun p 0 = -Real.log p := by
  rw [cumHazardRateFun_eq_bernoulliRateFun_exp_neg p le_rfl]
  simp

/-- Evaluation of `cumHazardRateFun` at the true cumulative hazard `y = -Real.log p`
(`0 < p < 1`). -/
@[simp]
theorem cumHazardRateFun_neg_log {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cumHazardRateFun p (-Real.log p) = 0 := by
  have hy : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos hp0.le hp1.le)
  rw [cumHazardRateFun_eq_bernoulliRateFun_exp_neg p hy, neg_neg, Real.exp_log hp0,
    bernoulliRateFun_self hp0 hp1]

/-- Nonnegativity of `cumHazardRateFun p y` for `p ∈ (0, 1)` and `0 ≤ y`. -/
theorem cumHazardRateFun_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ cumHazardRateFun p y := by
  rw [cumHazardRateFun_eq_bernoulliRateFun_exp_neg p hy]
  exact bernoulliRateFun_nonneg hp0 hp1
    ⟨(Real.exp_pos (-y)).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)⟩

/-- Unique zero characterization of `cumHazardRateFun p y` for `p ∈ (0, 1)` and `0 ≤ y`. -/
theorem cumHazardRateFun_eq_zero_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {y : ℝ} (hy : 0 ≤ y) :
    cumHazardRateFun p y = 0 ↔ y = -Real.log p := by
  rw [cumHazardRateFun_eq_bernoulliRateFun_exp_neg p hy,
    bernoulliRateFun_eq_zero_iff hp0 hp1
      ⟨(Real.exp_pos (-y)).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)⟩]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, neg_neg, Real.exp_log hp0]⟩
  have := congrArg Real.log h
  rw [Real.log_exp] at this
  linarith

/-- Extended-real cumulative-hazard rate function
$I_p : \mathbb{R}_{\ge 0}^\infty \to \mathbb{R}_{\ge 0}^\infty$, taking
`ENNReal.ofReal (cumHazardRateFun p y.toReal)` on finite `y` and
`ENNReal.ofReal (-Real.log (1 - p))` at `y = ∞`. -/
noncomputable def cumHazardENNRate (p : ℝ) (y : ℝ≥0∞) : ℝ≥0∞ :=
  if y = ∞ then ENNReal.ofReal (-Real.log (1 - p))
  else ENNReal.ofReal (cumHazardRateFun p y.toReal)

/-- Definitional unfolding of `cumHazardENNRate`. -/
theorem cumHazardENNRate_def (p : ℝ) (y : ℝ≥0∞) :
    cumHazardENNRate p y =
      if y = ∞ then ENNReal.ofReal (-Real.log (1 - p))
      else ENNReal.ofReal (cumHazardRateFun p y.toReal) := by
  unfold cumHazardENNRate; rfl

/-- Value of `cumHazardENNRate` at `y = ∞`. -/
@[simp]
theorem cumHazardENNRate_top (p : ℝ) :
    cumHazardENNRate p ∞ = ENNReal.ofReal (-Real.log (1 - p)) := by
  rw [cumHazardENNRate_def, ite_eq_left rfl]

/-- Value of `cumHazardENNRate` at finite `y ≠ ∞`. -/
@[simp]
theorem cumHazardENNRate_of_ne_top (p : ℝ) {y : ℝ≥0∞} (hy : y ≠ ∞) :
    cumHazardENNRate p y = ENNReal.ofReal (cumHazardRateFun p y.toReal) := by
  rw [cumHazardENNRate_def, ite_eq_right hy]

/-- Contraction-principle rate function identity on `[0, ∞]`: contracting the Bernoulli Cramér
rate `cramerRate id (bernoulliMeasure 1 0 p)` along `negLogENNReal` yields `cumHazardENNRate p`. -/
theorem contractedRate_negLogENNReal_bernoulli {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (y : ℝ≥0∞) :
    TauCeti.Probability.contractedRate negLogENNReal
      (cramerRate id (bernoulliMeasure (1 : ℝ) 0 p)) y = cumHazardENNRate (p : ℝ) y := by
  have hcr : ∀ x, cramerRate id (bernoulliMeasure (1 : ℝ) 0 p) x = bernoulliENNRate (p : ℝ) x :=
    cramerRate_id_bernoulliMeasure_eq_bernoulliENNRate hp0 hp1
  by_cases hy_top : y = ∞
  · subst hy_top
    rw [cumHazardENNRate_top, TauCeti.Probability.contractedRate_apply]
    refine le_antisymm ?_ ?_
    · refine iInf₂_le_of_le (0 : ℝ) (by simp) ?_
      rw [hcr, bernoulliENNRate_of_mem_Icc (p : ℝ) ⟨le_rfl, zero_le_one⟩, bernoulliRateFun_zero]
    · refine le_iInf₂ fun x hx ↦ ?_
      rw [mem_preimage, mem_singleton_iff, negLogENNReal_eq_iff] at hx
      rcases hx with ⟨-, hx0⟩ | ⟨h0, -⟩ | ⟨htop, -⟩
      · by_cases hx_eq : x = 0
        · subst hx_eq
          rw [hcr, bernoulliENNRate_of_mem_Icc (p : ℝ) ⟨le_rfl, zero_le_one⟩, bernoulliRateFun_zero]
        · have hx_lt : x < 0 := lt_of_le_of_ne hx0 hx_eq
          rw [hcr, bernoulliENNRate_of_notMem_Icc (p : ℝ) (by simp [hx_lt])]
          exact le_top
      · exact absurd h0 ENNReal.top_ne_zero
      · exact absurd rfl htop
  by_cases hy_zero : y = 0
  · subst hy_zero
    rw [cumHazardENNRate_of_ne_top (p : ℝ) ENNReal.zero_ne_top, ENNReal.toReal_zero,
      cumHazardRateFun_zero, TauCeti.Probability.contractedRate_apply]
    refine le_antisymm ?_ ?_
    · refine iInf₂_le_of_le (1 : ℝ) (by simp) ?_
      rw [hcr, bernoulliENNRate_of_mem_Icc (p : ℝ) ⟨zero_le_one, le_rfl⟩, bernoulliRateFun_one]
    · refine le_iInf₂ fun x hx ↦ ?_
      rw [mem_preimage, mem_singleton_iff, negLogENNReal_eq_iff] at hx
      rcases hx with ⟨htop, -⟩ | ⟨-, hx1⟩ | ⟨-, hzero, -⟩
      · exact absurd htop ENNReal.zero_ne_top
      · by_cases hx_eq : x = 1
        · subst hx_eq
          rw [hcr, bernoulliENNRate_of_mem_Icc (p : ℝ) ⟨zero_le_one, le_rfl⟩, bernoulliRateFun_one]
        · have hx_gt : 1 < x := lt_of_le_of_ne hx1 (Ne.symm hx_eq)
          rw [hcr, bernoulliENNRate_of_notMem_Icc (p : ℝ) (by simp [hx_gt])]
          exact le_top
      · exact absurd rfl hzero
  rw [cumHazardENNRate_of_ne_top (p : ℝ) hy_top, TauCeti.Probability.contractedRate_apply]
  have hy_pos : 0 < y.toReal := ENNReal.toReal_pos hy_zero hy_top
  refine le_antisymm ?_ ?_
  · refine iInf₂_le_of_le (Real.exp (-y.toReal))
      (by simp [negLogENNReal_exp_neg hy_pos.le, ENNReal.ofReal_toReal hy_top]) ?_
    rw [hcr, bernoulliENNRate_of_mem_Icc (p : ℝ)
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy_pos.le)⟩,
      ← cumHazardRateFun_eq_bernoulliRateFun_exp_neg (p : ℝ) hy_pos.le]
  · refine le_iInf₂ fun x hx ↦ ?_
    rw [mem_preimage, mem_singleton_iff, negLogENNReal_eq_iff] at hx
    rcases hx with ⟨htop, -⟩ | ⟨hzero, -⟩ | ⟨-, -, rfl⟩
    · exact absurd htop hy_top
    · exact absurd hzero hy_zero
    · rw [hcr, bernoulliENNRate_of_mem_Icc (p : ℝ)
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy_pos.le)⟩,
        ← cumHazardRateFun_eq_bernoulliRateFun_exp_neg (p : ℝ) hy_pos.le]

/-- The centered cumulative-hazard rate function
$J_p(z) = -z p e^{-z} + (1 - p e^{-z}) \ln((1 - p e^{-z}) / (1 - p))$ shifting the true cumulative
hazard $-\ln p$ to the origin $z = 0$. -/
noncomputable def centeredCumHazardRateFun (p z : ℝ) : ℝ :=
  -z * p * Real.exp (-z) +
    (1 - p * Real.exp (-z)) * Real.log ((1 - p * Real.exp (-z)) / (1 - p))

/-- Definitional unfolding of `centeredCumHazardRateFun`. -/
theorem centeredCumHazardRateFun_def (p z : ℝ) :
    centeredCumHazardRateFun p z =
      -z * p * Real.exp (-z) +
        (1 - p * Real.exp (-z)) * Real.log ((1 - p * Real.exp (-z)) / (1 - p)) := by
  unfold centeredCumHazardRateFun; rfl

/-- Evaluation of `centeredCumHazardRateFun` at `z = 0`. -/
@[simp]
theorem centeredCumHazardRateFun_zero (p : ℝ) : centeredCumHazardRateFun p 0 = 0 := by
  simp [centeredCumHazardRateFun_def]

/-- Shift identity $J_p(z) = I_p(z - \ln p)$ for $p \in (0, 1)$ and $z \ge \ln p$. -/
theorem centeredCumHazardRateFun_eq_cumHazardRateFun {p : ℝ} (hp0 : 0 < p) {z : ℝ}
    (hz : Real.log p ≤ z) :
    centeredCumHazardRateFun p z = cumHazardRateFun p (z - Real.log p) := by
  have hy : 0 ≤ z - Real.log p := sub_nonneg.mpr hz
  have hexp : Real.exp (-(z - Real.log p)) = p * Real.exp (-z) := by
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hp0]
  rw [centeredCumHazardRateFun_def, cumHazardRateFun_of_nonneg p hy, hexp]
  have hdiv : p * Real.exp (-z) / p = Real.exp (-z) := mul_div_cancel_left₀ _ hp0.ne'
  rw [hdiv, Real.log_exp]
  ring

/-- Nonnegativity of `centeredCumHazardRateFun p z` for $p \in (0, 1)$ and $z \ge \ln p$. -/
theorem centeredCumHazardRateFun_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {z : ℝ}
    (hz : Real.log p ≤ z) : 0 ≤ centeredCumHazardRateFun p z := by
  rw [centeredCumHazardRateFun_eq_cumHazardRateFun hp0 hz]
  exact cumHazardRateFun_nonneg hp0 hp1 (sub_nonneg.mpr hz)

/-- Unique zero characterization of `centeredCumHazardRateFun p z` for $p \in (0, 1)$ and
$z \ge \ln p$. -/
theorem centeredCumHazardRateFun_eq_zero_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {z : ℝ}
    (hz : Real.log p ≤ z) : centeredCumHazardRateFun p z = 0 ↔ z = 0 := by
  rw [centeredCumHazardRateFun_eq_cumHazardRateFun hp0 hz,
    cumHazardRateFun_eq_zero_iff hp0 hp1 (sub_nonneg.mpr hz)]
  constructor <;> intro h <;> linarith

/-- The two-parameter rate function $I(y, t) := I_{S_\mu(t)}(y)$ for a real probability measure
$\mu$ with survival function $S_\mu(t) = \text{survivalFun }\mu\ t$. -/
noncomputable def twoParamCumHazardRateFun (μ : Measure ℝ) (y t : ℝ) : ℝ :=
  cumHazardRateFun (survivalFun μ t) y

/-- Definitional unfolding of `twoParamCumHazardRateFun`. -/
theorem twoParamCumHazardRateFun_def (μ : Measure ℝ) (y t : ℝ) :
    twoParamCumHazardRateFun μ y t = cumHazardRateFun (survivalFun μ t) y := by
  unfold twoParamCumHazardRateFun; rfl

/-- Explicit expansion of `twoParamCumHazardRateFun μ y t` in terms of `survivalFun μ t` and
`cdf μ t` for `0 ≤ y`. -/
theorem twoParamCumHazardRateFun_of_nonneg (μ : Measure ℝ) {y : ℝ} (hy : 0 ≤ y) (t : ℝ) :
    twoParamCumHazardRateFun μ y t =
      Real.exp (-y) * Real.log (Real.exp (-y) / survivalFun μ t) +
        (1 - Real.exp (-y)) * Real.log ((1 - Real.exp (-y)) / cdf μ t) := by
  rw [twoParamCumHazardRateFun_def, cumHazardRateFun_of_nonneg _ hy, survivalFun_def,
    sub_sub_cancel]

end Papers.arxiv_1907_02033

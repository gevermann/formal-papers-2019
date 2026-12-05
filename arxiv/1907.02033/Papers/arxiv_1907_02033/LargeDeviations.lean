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

public import PaperLib.Probability.LargeDeviations.Cramer
public import Papers.arxiv_1907_02033.RateFunctions

import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Large Deviation Principles for Empirical Survival and Cumulative Hazard Estimators

Formalization of the empirical survival function $S_n(t)$, the empirical cumulative hazard rate
$H_n(t)$, the threshold Bernoulli reduction $Y_k = \mathbf{1}_{\{X_k > t\}}$, Cramér's large
deviation principle for $S_n(t)$ with good rate function $\tilde I_{S(t)}$, and the contraction
principle along $x \mapsto (-\ln x)_+$ (`negLogENNReal`) yielding the large deviation principle
for $H_n(t)$ with good rate function $I_{S(t)}$.

## Main declarations

- `Papers.arxiv_1907_02033.empiricalSurvivalFun`: empirical survival estimator
  $S_n(t) = (n + 1)^{-1} \sum_{k=0}^n \mathbf{1}_{(t, \infty)}(X_k)$.
- `Papers.arxiv_1907_02033.empiricalCumHazardFun`,
  `Papers.arxiv_1907_02033.empiricalCumHazardENN`: real-valued and `ℝ≥0∞`-valued empirical
  cumulative hazard estimators $H_n(t) = -\ln S_n(t)$.
- `Papers.arxiv_1907_02033.thresholdIndicator`: threshold Bernoulli indicator
  $Y_k = \mathbf{1}_{\{X_k > t\}}$, with `identDistrib_thresholdIndicator_bernoulli` and
  `iIndepFun_thresholdIndicator`.
- `Papers.arxiv_1907_02033.hasLDP_empiricalSurvivalFun`,
  `Papers.arxiv_1907_02033.isGoodRateFunction_bernoulliENNRate`: Cramér large deviation principle
  for the laws of $S_n(t)$ with good rate function `bernoulliENNRate (survivalFun μ t)`.
- `Papers.arxiv_1907_02033.hasLDP_empiricalCumHazardENN`,
  `Papers.arxiv_1907_02033.isGoodRateFunction_cumHazardENNRate`: contraction-principle large
  deviation principle for the laws of $H_n(t)$ in `ℝ≥0∞` with good rate function
  `cumHazardENNRate (survivalFun μ t)`.

## Source correspondence

Formalizes Sections 2 and 3 (, , Equations (1)–(8))
of Niklas Hohmann, "Large Deviations of the Estimated Cumulative Hazard Rate", `arXiv:1907.02033v1`:
- Equations (1)–(2): `ProbabilityTheory.cumHazardFun`, `empiricalSurvivalFun`,
  `empiricalCumHazardFun`, `empiricalCumHazardENN`.
- Equations (3)–(4): `thresholdIndicator`, `empiricalSurvivalFun_eq_mean_thresholdIndicator`,
  `empiricalCumHazardFun_eq_neg_log_mean_indicator`,
  `empiricalCumHazardENN_eq_negLogENNReal_mean_indicator`.
- Equations (5)–(6): `identDistrib_thresholdIndicator_bernoulli`, `iIndepFun_thresholdIndicator`,
  `isGoodRateFunction_bernoulliENNRate`, `hasLDP_empiricalSurvivalFun`.
- Equations (7)–(8): `isGoodRateFunction_cumHazardENNRate`, `hasLDP_empiricalCumHazardENN`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1907_02033

/-! ### Empirical survival and cumulative hazard estimators -/

/-- The empirical survival function
$S_n(t) = (n + 1)^{-1} \sum_{k=0}^n \mathbf{1}_{(t, \infty)}(X_k(\omega))$ of a sequence of real
random variables `X` at horizon `t`, indexed by `n : ℕ` so the sample size `n + 1` is always
positive. -/
noncomputable def empiricalSurvivalFun {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ((n + 1 : ℝ))⁻¹ *
    ∑ k ∈ Finset.range (n + 1), (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) (X k ω)

/-- Definitional unfolding of `empiricalSurvivalFun`. -/
theorem empiricalSurvivalFun_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    empiricalSurvivalFun X n t ω =
      ((n + 1 : ℝ))⁻¹ *
        ∑ k ∈ Finset.range (n + 1), (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) (X k ω) := by
  unfold empiricalSurvivalFun; rfl

/-- Nonnegativity of the empirical survival function `empiricalSurvivalFun X n t ω`. -/
theorem empiricalSurvivalFun_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    0 ≤ empiricalSurvivalFun X n t ω := by
  rw [empiricalSurvivalFun_def]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- Upper bound `empiricalSurvivalFun X n t ω ≤ 1`. -/
theorem empiricalSurvivalFun_le_one {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    empiricalSurvivalFun X n t ω ≤ 1 := by
  rw [empiricalSurvivalFun_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum : (∑ k ∈ Finset.range (n + 1), (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) (X k ω)) ≤
      (n : ℝ) + 1 := by
    calc (∑ k ∈ Finset.range (n + 1), (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) (X k ω))
      _ ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
      _ = (n : ℝ) + 1 := by simp
  calc ((n + 1 : ℝ))⁻¹ *
        ∑ k ∈ Finset.range (n + 1), (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) (X k ω)
    _ ≤ ((n + 1 : ℝ))⁻¹ * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    _ = 1 := inv_mul_cancel₀ hn_pos.ne'

/-- Strict positivity characterization `0 < empiricalSurvivalFun X n t ω` iff at least one sample
exceeds `t`. -/
theorem empiricalSurvivalFun_pos_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    0 < empiricalSurvivalFun X n t ω ↔ ∃ k ∈ Finset.range (n + 1), t < X k ω := by
  rw [empiricalSurvivalFun_def, mul_pos_iff_of_pos_left (inv_pos.mpr (by positivity)),
    Finset.sum_pos_iff_of_nonneg
      (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  refine ⟨fun ⟨k, hk, hpos⟩ ↦ ⟨k, hk, ?_⟩, fun ⟨k, hk, hlt⟩ ↦ ⟨k, hk, ?_⟩⟩
  · by_contra hle
    rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hle)] at hpos
    exact lt_irrefl 0 hpos
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hlt)]
    exact zero_lt_one

/-- Borel measurability of `empiricalSurvivalFun X n t` when each `X k` is measurable. -/
theorem measurable_empiricalSurvivalFun {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ k, Measurable (X k)) (n : ℕ) (t : ℝ) :
    Measurable (empiricalSurvivalFun X n t) := by
  have heq : empiricalSurvivalFun X n t = fun ω ↦ ((n + 1 : ℝ))⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) (X k ω) := by
    ext ω; exact empiricalSurvivalFun_def X n t ω
  rw [heq]
  refine (Finset.measurable_sum _ fun k _ ↦ ?_).const_mul _
  exact (measurable_const.indicator measurableSet_Ioi).comp (hmeas k)

/-- Unbiasedness of `empiricalSurvivalFun`: for identically distributed measurable `X k` with
common law `μ`, the expectation of `empiricalSurvivalFun X n t` equals `survivalFun μ t`. -/
theorem integral_empiricalSurvivalFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hmeas : ∀ k, Measurable (X k)) (hlaw : ∀ k, P.map (X k) = μ) (n : ℕ) (t : ℝ) :
    ∫ ω, empiricalSurvivalFun X n t ω ∂P = survivalFun μ t := by
  have : IsProbabilityMeasure μ :=
    hlaw 0 ▸ (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  have heq : empiricalSurvivalFun X n t = fun ω ↦ ((n + 1 : ℝ))⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) (X k ω) := by
    ext ω; exact empiricalSurvivalFun_def X n t ω
  have hterm (k : ℕ) :
      ∫ ω, (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) (X k ω) ∂P = survivalFun μ t := by
    have hind : (fun ω ↦ (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) (X k ω)) =
        (X k ⁻¹' Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : t < X k ω <;> simp [hω]
    rw [hind, integral_indicator_const (1 : ℝ) (measurableSet_Ioi.preimage (hmeas k)),
      smul_eq_mul, mul_one, Measure.real_def,
      ← Measure.map_apply (hmeas k) measurableSet_Ioi, ← Measure.real_def,
      hlaw k, survivalFun_eq_measureReal_Ioi]
  have hint (k : ℕ) : Integrable (fun ω ↦ (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) (X k ω)) P := by
    have hind : (fun ω ↦ (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) (X k ω)) =
        (X k ⁻¹' Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : t < X k ω <;> simp [hω]
    rw [hind]
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_Ioi.preimage (hmeas k))
  rw [heq, integral_const_mul, integral_finsetSum _ fun k _ ↦ hint k]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- The real-valued empirical cumulative hazard estimator
$H_n(t) = -\ln S_n(t)$ (totalized to `0` when $S_n(t) = 0$). -/
noncomputable def empiricalCumHazardFun {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  -Real.log (empiricalSurvivalFun X n t ω)

/-- Definitional unfolding of `empiricalCumHazardFun`. -/
theorem empiricalCumHazardFun_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    empiricalCumHazardFun X n t ω = -Real.log (empiricalSurvivalFun X n t ω) := by
  unfold empiricalCumHazardFun; rfl

/-- Nonnegativity of `empiricalCumHazardFun X n t ω`. -/
theorem empiricalCumHazardFun_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    0 ≤ empiricalCumHazardFun X n t ω := by
  rw [empiricalCumHazardFun_def]
  exact neg_nonneg.mpr
    (Real.log_nonpos (empiricalSurvivalFun_nonneg X n t ω) (empiricalSurvivalFun_le_one X n t ω))

/-- The extended-real empirical cumulative hazard estimator
$H_n(t) = (-\ln S_n(t))_+ \in [0, \infty]$, taking the value $\infty$ when $S_n(t) = 0$. -/
noncomputable def empiricalCumHazardENN {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    ℝ≥0∞ :=
  negLogENNReal (empiricalSurvivalFun X n t ω)

/-- Definitional unfolding of `empiricalCumHazardENN`. -/
theorem empiricalCumHazardENN_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    empiricalCumHazardENN X n t ω = negLogENNReal (empiricalSurvivalFun X n t ω) := by
  unfold empiricalCumHazardENN; rfl

/-- When $S_n(t) = 0$, the extended-real empirical cumulative hazard takes the value $\infty$. -/
theorem empiricalCumHazardENN_of_empiricalSurvivalFun_eq_zero {Ω : Type*} {X : ℕ → Ω → ℝ}
    {n : ℕ} {t : ℝ} {ω : Ω} (hz : empiricalSurvivalFun X n t ω = 0) :
    empiricalCumHazardENN X n t ω = ∞ := by
  rw [empiricalCumHazardENN_def, hz, negLogENNReal_of_nonpos le_rfl]

/-- Agreement of `empiricalCumHazardENN` with `ENNReal.ofReal ∘ empiricalCumHazardFun` whenever
`0 < empiricalSurvivalFun X n t ω`. -/
theorem empiricalCumHazardENN_eq_ofReal_empiricalCumHazardFun {Ω : Type*} {X : ℕ → Ω → ℝ}
    {n : ℕ} {t : ℝ} {ω : Ω} (hpos : 0 < empiricalSurvivalFun X n t ω) :
    empiricalCumHazardENN X n t ω = ENNReal.ofReal (empiricalCumHazardFun X n t ω) := by
  rw [empiricalCumHazardENN_def, empiricalCumHazardFun_def,
    negLogENNReal_of_pos_of_le_one hpos (empiricalSurvivalFun_le_one X n t ω)]

/-- Agreement of `(empiricalCumHazardENN X n t ω).toReal` with `empiricalCumHazardFun X n t ω`
whenever `0 < empiricalSurvivalFun X n t ω`. -/
theorem toReal_empiricalCumHazardENN_eq_empiricalCumHazardFun {Ω : Type*} {X : ℕ → Ω → ℝ}
    {n : ℕ} {t : ℝ} {ω : Ω} (hpos : 0 < empiricalSurvivalFun X n t ω) :
    (empiricalCumHazardENN X n t ω).toReal = empiricalCumHazardFun X n t ω := by
  rw [empiricalCumHazardENN_eq_ofReal_empiricalCumHazardFun hpos,
    ENNReal.toReal_ofReal (empiricalCumHazardFun_nonneg X n t ω)]

/-! ### Threshold Bernoulli indicators and reduction -/

/-- Threshold Bernoulli indicator $Y_k = \mathbf{1}_{\{X_k > t\}}$ (Equation (3)). -/
noncomputable def thresholdIndicator {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  if t < X k ω then 1 else 0

/-- Definitional unfolding of `thresholdIndicator`. -/
theorem thresholdIndicator_def {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ) (k : ℕ) (ω : Ω) :
    thresholdIndicator X t k ω = if t < X k ω then 1 else 0 := by
  unfold thresholdIndicator; rfl

/-- `thresholdIndicator X t k ω` coincides with `(Set.Ioi t).indicator 1 (X k ω)`. -/
theorem thresholdIndicator_eq_indicator {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ) (k : ℕ) (ω : Ω) :
    thresholdIndicator X t k ω = (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) (X k ω) := by
  rw [thresholdIndicator_def]
  by_cases h : t < X k ω
  · rw [ite_eq_left h, Set.indicator_of_mem (Set.mem_Ioi.mpr h)]
  · rw [ite_eq_right h, Set.indicator_of_notMem (Set.mem_Ioi.not.mpr h)]

/-- Borel measurability of `thresholdIndicator X t k` when `X k` is measurable. -/
theorem measurable_thresholdIndicator {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {k : ℕ} (hmeas : Measurable (X k)) (t : ℝ) :
    Measurable (thresholdIndicator X t k) := by
  have heq : thresholdIndicator X t k =
      (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) ∘ X k := by
    ext ω; exact thresholdIndicator_eq_indicator X t k ω
  rw [heq]
  exact (measurable_const.indicator measurableSet_Ioi).comp hmeas

/-- Expression of `empiricalSurvivalFun` as the empirical mean of `thresholdIndicator`. -/
theorem empiricalSurvivalFun_eq_mean_thresholdIndicator {Ω : Type*} (X : ℕ → Ω → ℝ)
    (n : ℕ) (t : ℝ) (ω : Ω) :
    empiricalSurvivalFun X n t ω =
      ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), thresholdIndicator X t k ω := by
  rw [empiricalSurvivalFun_def]
  simp_rw [thresholdIndicator_eq_indicator]

/-- Expression of `empiricalCumHazardFun` as `-Real.log` of the empirical mean of
`thresholdIndicator` (Equation (4)). -/
theorem empiricalCumHazardFun_eq_neg_log_mean_indicator {Ω : Type*} (X : ℕ → Ω → ℝ)
    (n : ℕ) (t : ℝ) (ω : Ω) :
    empiricalCumHazardFun X n t ω =
      -Real.log (((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), thresholdIndicator X t k ω) := by
  rw [empiricalCumHazardFun_def, empiricalSurvivalFun_eq_mean_thresholdIndicator]

/-- Expression of `empiricalCumHazardENN` as `negLogENNReal` of the empirical mean of
`thresholdIndicator` (Equation (4) in `ℝ≥0∞`). -/
theorem empiricalCumHazardENN_eq_negLogENNReal_mean_indicator {Ω : Type*} (X : ℕ → Ω → ℝ)
    (n : ℕ) (t : ℝ) (ω : Ω) :
    empiricalCumHazardENN X n t ω =
      negLogENNReal
        (((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), thresholdIndicator X t k ω) := by
  rw [empiricalCumHazardENN_def, empiricalSurvivalFun_eq_mean_thresholdIndicator]

/-- The pushforward law of `thresholdIndicator X t k` under `P` equals
`bernoulliMeasure (1 : ℝ) 0 ⟨survivalFun μ t, survivalFun_nonneg μ t, survivalFun_le_one μ t⟩`
whenever `X k` is measurable with `P.map (X k) = μ`. -/
theorem map_thresholdIndicator_eq_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    {k : ℕ} (hmeas : Measurable (X k)) (hlaw : P.map (X k) = μ) (t : ℝ) :
    P.map (thresholdIndicator X t k) =
      bernoulliMeasure (1 : ℝ) 0
        ⟨survivalFun μ t, survivalFun_nonneg μ t, survivalFun_le_one μ t⟩ := by
  have : IsProbabilityMeasure μ :=
    hlaw ▸ (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  let g : ℝ → ℝ := fun x ↦ (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) x
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Ioi
  have hcomp : thresholdIndicator X t k = g ∘ X k := by
    ext ω; exact thresholdIndicator_eq_indicator X t k ω
  rw [hcomp, ← Measure.map_map hg_meas hmeas, hlaw]
  let p : unitInterval := ⟨survivalFun μ t, survivalFun_nonneg μ t, survivalFun_le_one μ t⟩
  refine Measure.ext fun s hs ↦ ?_
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s
  · have hpre : g ⁻¹' s = Set.univ := by
      ext x; dsimp [g]; by_cases hx : t < x <;> simp [hx, h1, h0]
    rw [Measure.map_apply hg_meas hs, hpre, measure_univ,
      bernoulliMeasure_apply_of_mem_of_mem p hs h1 h0]
  · have hpre : g ⁻¹' s = Set.Ioi t := by
      ext x; dsimp [g]; by_cases hx : t < x <;> simp [hx, h1, h0]
    rw [Measure.map_apply hg_meas hs, hpre,
      bernoulliMeasure_apply_of_mem_of_notMem p hs h1 h0,
      ← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Ioi t)), ← Measure.real_def,
      ← survivalFun_eq_measureReal_Ioi μ t]
    exact ENNReal.ofReal_eq_coe_nnreal (survivalFun_nonneg μ t)
  · have hpre : g ⁻¹' s = (Set.Ioi t)ᶜ := by
      ext x; dsimp [g]; by_cases hx : t < x <;> simp [hx, h1, h0, not_lt.mp]
    rw [Measure.map_apply hg_meas hs, hpre,
      bernoulliMeasure_apply_of_notMem_of_mem p hs h1 h0,
      prob_compl_eq_one_sub measurableSet_Ioi,
      ← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Ioi t)), ← Measure.real_def,
      ← survivalFun_eq_measureReal_Ioi μ t, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (survivalFun_nonneg μ t)]
    exact ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (survivalFun_le_one μ t))
  · have hpre : g ⁻¹' s = ∅ := by
      ext x; dsimp [g]; by_cases hx : t < x <;> simp [hx, h1, h0]
    rw [Measure.map_apply hg_meas hs, hpre, measure_empty,
      bernoulliMeasure_apply_of_notMem_of_notMem p hs h1 h0]

/-- Each threshold indicator `thresholdIndicator X t k` is identically distributed to the identity
on `ℝ` under `bernoulliMeasure (1 : ℝ) 0 ⟨survivalFun μ t, ...⟩`. -/
theorem identDistrib_thresholdIndicator_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    {k : ℕ} (hmeas : Measurable (X k)) (hlaw : P.map (X k) = μ) (t : ℝ) :
    IdentDistrib (thresholdIndicator X t k) id P
      (bernoulliMeasure (1 : ℝ) 0
        ⟨survivalFun μ t, survivalFun_nonneg μ t, survivalFun_le_one μ t⟩) where
  aemeasurable_fst := (measurable_thresholdIndicator hmeas t).aemeasurable
  aemeasurable_snd := measurable_id.aemeasurable
  map_eq := by rw [Measure.map_id, map_thresholdIndicator_eq_bernoulliMeasure hmeas hlaw t]

/-- Independence of the threshold Bernoulli sequence `(thresholdIndicator X t k)_{k : ℕ}`
inherited from `iIndepFun X P`. -/
theorem iIndepFun_thresholdIndicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (t : ℝ) :
    iIndepFun (fun k ↦ thresholdIndicator X t k) P := by
  have heq : (fun k ↦ thresholdIndicator X t k) =
      fun k ↦ ((Set.Ioi t).indicator (fun _ ↦ (1 : ℝ))) ∘ X k := by
    ext k ω; exact thresholdIndicator_eq_indicator X t k ω
  rw [heq]
  exact hindep.comp (fun _ ↦ (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)))
    (fun _ ↦ measurable_const.indicator measurableSet_Ioi)

/-! ### Large deviation principles for $S_n(t)$ and $H_n(t)$ -/

/-- Goodness of the Bernoulli large-deviation rate function `bernoulliENNRate p` for `0 < p < 1`. -/
theorem isGoodRateFunction_bernoulliENNRate {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    TauCeti.Probability.IsGoodRateFunction (bernoulliENNRate p) := by
  let p' : unitInterval := ⟨p, hp0.le, hp1.le⟩
  have hrate : cramerRate id (bernoulliMeasure (1 : ℝ) 0 p') = bernoulliENNRate p :=
    funext (@cramerRate_id_bernoulliMeasure_eq_bernoulliENNRate p' hp0 hp1)
  rw [← hrate]
  refine isGoodRateFunction_cramerRate ?_
  simp [integrableExpSet_id_bernoulliMeasure p']

/-- Large deviation principle (Equations (5)–(6)) for the laws of the empirical survival function
$S_n(t)$ of i.i.d. random variables with common law `μ` and `0 < survivalFun μ t < 1`, governed by
the good rate function `bernoulliENNRate (survivalFun μ t)`. -/
theorem hasLDP_empiricalSurvivalFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ k, Measurable (X k))
    (hlaw : ∀ k, P.map (X k) = μ) {t : ℝ}
    (hp0 : 0 < survivalFun μ t) (hp1 : survivalFun μ t < 1) :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹)
      (fun n ↦ P.map (empiricalSurvivalFun X n t)) (bernoulliENNRate (survivalFun μ t)) := by
  let p : unitInterval := ⟨survivalFun μ t, hp0.le, hp1.le⟩
  let ν : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 p
  let Y : ℕ → Ω → ℝ := fun k ↦ thresholdIndicator X t k
  have hindep_Y : iIndepFun Y P := iIndepFun_thresholdIndicator hindep t
  have hident_ν : ∀ k, IdentDistrib (Y k) id P ν :=
    fun k ↦ identDistrib_thresholdIndicator_bernoulli (hmeas k) (hlaw k) t
  have hident_Y : ∀ k, IdentDistrib (Y k) (Y 0) P P :=
    fun k ↦ (hident_ν k).trans (hident_ν 0).symm
  have hexp : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * Y 0 ω)) P := by
    intro s
    have hint_ν : Integrable (fun x : ℝ ↦ Real.exp (s * id x)) ν := by
      have hmem : s ∈ integrableExpSet id ν := by
        simp [ν, integrableExpSet_id_bernoulliMeasure p]
      exact hmem
    exact ((hident_ν 0).symm.comp (measurable_const_mul s).exp).integrable_iff.mp hint_ν
  have hldp := hasLDP_empiricalMean_of_forall_integrable_exp hindep_Y hident_Y hexp
  have hmean_eq :
      (fun n : ℕ ↦ P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), Y k ω)) =
      (fun n ↦ P.map (empiricalSurvivalFun X n t)) := by
    ext n; congr 2
  have hrate_eq : cramerRate (Y 0) P = bernoulliENNRate (survivalFun μ t) :=
    (hident_ν 0).cramerRate_eq.trans
      (funext (@cramerRate_id_bernoulliMeasure_eq_bernoulliENNRate p hp0 hp1))
  rwa [hmean_eq, hrate_eq] at hldp

/-- Goodness of the cumulative-hazard large-deviation rate function `cumHazardENNRate p` on
`ℝ≥0∞` for `0 < p < 1`, obtained by contracting the Bernoulli Cramér rate along
`negLogENNReal`. -/
theorem isGoodRateFunction_cumHazardENNRate {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    TauCeti.Probability.IsGoodRateFunction (cumHazardENNRate p) := by
  let p' : unitInterval := ⟨p, hp0.le, hp1.le⟩
  have hgood : TauCeti.Probability.IsGoodRateFunction
      (cramerRate id (bernoulliMeasure (1 : ℝ) 0 p')) := by
    refine isGoodRateFunction_cramerRate ?_
    simp [integrableExpSet_id_bernoulliMeasure p']
  have hcont := hgood.contractedRate continuous_negLogENNReal
  have hrate : TauCeti.Probability.contractedRate negLogENNReal
      (cramerRate id (bernoulliMeasure (1 : ℝ) 0 p')) = cumHazardENNRate p :=
    funext (@contractedRate_negLogENNReal_bernoulli p' hp0 hp1)
  rwa [hrate] at hcont

/-- Large deviation principle (Equations (7)–(8)) for the laws of the extended-real empirical
cumulative hazard estimator $H_n(t) = (-\ln S_n(t))_+$ in `ℝ≥0∞`, proved by applying the
contraction principle (`TauCeti.Probability.HasLDP.map`) along `negLogENNReal` to
`hasLDP_empiricalSurvivalFun`. -/
theorem hasLDP_empiricalCumHazardENN {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ k, Measurable (X k))
    (hlaw : ∀ k, P.map (X k) = μ) {t : ℝ}
    (hp0 : 0 < survivalFun μ t) (hp1 : survivalFun μ t < 1) :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹)
      (fun n ↦ P.map (empiricalCumHazardENN X n t)) (cumHazardENNRate (survivalFun μ t)) := by
  have hldp := hasLDP_empiricalSurvivalFun hindep hmeas hlaw hp0 hp1
  have hgood := isGoodRateFunction_bernoulliENNRate hp0 hp1
  have hmap_ldp := hldp.map hgood continuous_negLogENNReal
  have hlaw_eq : (fun n ↦ (P.map (empiricalSurvivalFun X n t)).map negLogENNReal) =
      (fun n ↦ P.map (empiricalCumHazardENN X n t)) := by
    ext n
    rw [Measure.map_map continuous_negLogENNReal.measurable
      (measurable_empiricalSurvivalFun hmeas n t)]
    rfl
  let p' : unitInterval := ⟨survivalFun μ t, hp0.le, hp1.le⟩
  have hber : bernoulliENNRate (survivalFun μ t) =
      cramerRate id (bernoulliMeasure (1 : ℝ) 0 p') :=
    (funext (@cramerRate_id_bernoulliMeasure_eq_bernoulliENNRate p' hp0 hp1)).symm
  have hrate_eq : TauCeti.Probability.contractedRate negLogENNReal
      (bernoulliENNRate (survivalFun μ t)) = cumHazardENNRate (survivalFun μ t) := by
    rw [hber]
    exact funext (@contractedRate_negLogENNReal_bernoulli p' hp0 hp1)
  rwa [hlaw_eq, hrate_eq] at hmap_ldp

end Papers.arxiv_1907_02033

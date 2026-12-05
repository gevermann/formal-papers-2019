module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyi Gu, Leman Akoglu, Alessandro
   Rinaldo, "Statistical Analysis of Nearest Neighbor Methods for Anomaly Detection",
   arXiv:1907.03813 (v1), https://arxiv.org/abs/1907.03813. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_03813.UniformDtmBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# DTM Anomaly Separation Guarantees and Joint Non-Vacuity Witnesses (`arXiv:1907.03813v1`)

Formalization of Section 3.3 Proposition 3.6, the full-support remark
(`main.tex:347-351`), Corollary 3.6.1 (`main.tex:356-365`), Appendix B.4 (`main.tex:518-541`),
and concrete joint non-vacuity witnesses for Gu, Akoglu, and Rinaldo (*Statistical Analysis of
Nearest Neighbor Methods for Anomaly Detection*, `arXiv:1907.03813v1`):

1. Support nonemptiness (`support_nonempty_of_isProbabilityMeasure`), Huber-support lower bounds
   `le_nnRadius_of_huber_support` and `le_distanceToMeasure_of_mem_support`, and `(a, b)`-condition
   upper bounds `nnRadius_le_of_huber_a2` and `distanceToMeasure_le_of_huber_a2`.
2. Proposition 3.6: pointwise separation `prop_anomaly_separation_pointwise`,
   strict `sSup`/`sInf` separation on smaller safety zones `prop_anomaly_separation_sup_inf`,
   and boundary-distance formulation `prop_anomaly_separation_frontier`.
3. Full-support separation remark (`main.tex:347-351`): `full_support_separation_of_a_ge`.
4. Corollary 3.6.1 (`main.tex:356-365`): sample-point high-probability separation
   `cor_sample_anomaly_separation` and uniform high-probability separation
   `cor_uniform_anomaly_separation`.
5. Concrete $1$-dimensional uniform interval measure `unifIntervalMeasure` and joint non-vacuity
   witnesses `exists_nontrivial_anomaly_separation_witness` and
   `exists_nontrivial_end_to_end_pipeline_witness`.

## Main declarations

- `Papers.arxiv_1907_03813.support_nonempty_of_isProbabilityMeasure`,
  `Papers.arxiv_1907_03813.le_nnRadius_of_huber_support`,
  `Papers.arxiv_1907_03813.le_distanceToMeasure_of_mem_support`,
  `Papers.arxiv_1907_03813.nnRadius_le_of_huber_a2`,
  `Papers.arxiv_1907_03813.distanceToMeasure_le_of_huber_a2`.
- `Papers.arxiv_1907_03813.prop_anomaly_separation_pointwise`,
  `Papers.arxiv_1907_03813.prop_anomaly_separation_sup_inf`,
  `Papers.arxiv_1907_03813.prop_anomaly_separation_frontier`,
  `Papers.arxiv_1907_03813.full_support_separation_of_a_ge`,
  `Papers.arxiv_1907_03813.dirac_anomalous_dtm_eq_zero_of_le_eps`.
- `Papers.arxiv_1907_03813.cor_sample_anomaly_separation`,
  `Papers.arxiv_1907_03813.cor_uniform_anomaly_separation`.
- `Papers.arxiv_1907_03813.unifIntervalMeasure`,
  `Papers.arxiv_1907_03813.exists_nontrivial_anomaly_separation_witness`,
  `Papers.arxiv_1907_03813.exists_nontrivial_end_to_end_pipeline_witness`.

## Source correspondence

From `main.tex` (`arXiv:1907.03813v1`):
- Section 3.3, Proposition 3.6 (lines 319–340) and Appendix B.4 (lines 518-541):
  `prop_anomaly_separation_pointwise`, `prop_anomaly_separation_sup_inf`,
  `prop_anomaly_separation_frontier`.
- Section 3.3 Remarks (lines 344-351): `dirac_anomalous_dtm_eq_zero_of_le_eps`,
  `full_support_separation_of_a_ge`.
- Section 3.3 Corollary (lines 356-365): `cor_sample_anomaly_separation`,
  `cor_uniform_anomaly_separation`.

## Formalization Notes

Separation uses the repaired `(a, b)`-condition `AssumptionA2`, threshold `sharpThresholdG0`
with positive `1 / q` exponent, and constraint `m ≤ 1 - ε`; Corollary 3.6.1 uses
`AssumptionA1Uniform` / `AssumptionA1UniformAE` and strict `safetyZone` (or smaller
`safetyZoneLe` for `sSup < sInf`). See `Papers/arxiv-1907.03813/README.md`,
`ErrataSeparation.lean`, and `ErrataFiniteSample.lean`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1907_03813

/-! ### 1. Support Nonemptiness and Radius / DTM Bounds -/

section SupportAndBounds

/-- The support of any probability measure on a hereditarily Lindelöf space is nonempty. -/
theorem support_nonempty_of_isProbabilityMeasure {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [HereditarilyLindelofSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : μ.support.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h := Measure.measure_compl_support (μ := μ)
  rw [hemp, Set.compl_empty, measure_univ] at h
  exact one_ne_zero h

/-- Lower bound on the anomalous $p$-NN radius: for a Huber mixture `P = (1 - ε) P₀ + ε P₁`
and `y ∈ P₁.support` with `ε < t < 1`, `supportDist P₀.support P₁.support ≤ nnRadius P t y`. -/
theorem le_nnRadius_of_huber_support {d : ℕ}
    {P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {ε t : ℝ} (hmix : IsHuberMixture P P₀ P₁ ε) (hεt : ε < t)
    (ht1 : t < 1) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ P₁.support) :
    supportDist P₀.support P₁.support ≤ nnRadius P t y := by
  have : IsProbabilityMeasure P := hmix.isProbabilityMeasure
  have hmix' := hmix
  rw [isHuberMixture_def] at hmix'
  rcases hmix' with ⟨hε0, -, -⟩
  refine le_of_not_gt fun hlt ↦ ?_
  let r : ℝ := nnRadius P t y
  have hsub : Metric.closedBall y r ⊆ P₀.supportᶜ := fun z hz hzs ↦ by
    have hd : supportDist P₀.support P₁.support ≤ dist z y := supportDist_le_dist hzs hy
    have hzr : dist z y ≤ r := Metric.mem_closedBall.mp hz
    linarith
  have hP₀_zero : P₀.real (Metric.closedBall y r) = 0 := by
    have h0 : P₀ (Metric.closedBall y r) = 0 :=
      measure_mono_null hsub (Measure.measure_compl_support (μ := P₀))
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hP_le : P.real (Metric.closedBall y r) ≤ ε := by
    rw [hmix.real_apply, hP₀_zero, mul_zero, zero_add]
    exact mul_le_of_le_one_right hε0 measureReal_le_one
  have hmass : t ≤ P.real (Metric.closedBall y r) := le_measureReal_closedBall_nnRadius ht1 y
  linarith

/-- Lower bound on the anomalous DTM: for a Huber mixture `P = (1 - ε) P₀ + ε P₁`,
`y ∈ P₁.support`, `ε < m < 1`, and `1 ≤ q`:
- when `q = ⊤`, `η ≤ distanceToMeasure P m ⊤ y`;
- when `q ≠ ⊤`, `((m - ε) / m) ^ (1 / q.toReal) * η ≤ distanceToMeasure P m q y`. -/
theorem le_distanceToMeasure_of_mem_support {d : ℕ}
    {P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {ε m : ℝ} (hmix : IsHuberMixture P P₀ P₁ ε) (hεm : ε < m)
    (hm1 : m < 1) {q : ℝ≥0∞} (hq : 1 ≤ q) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ P₁.support) :
    if q = ⊤ then supportDist P₀.support P₁.support ≤ distanceToMeasure P m ⊤ y
    else ((m - ε) / m) ^ (1 / q.toReal) * supportDist P₀.support P₁.support ≤
      distanceToMeasure P m q y := by
  have : IsProbabilityMeasure P := hmix.isProbabilityMeasure
  have hmix' := hmix
  rw [isHuberMixture_def] at hmix'
  rcases hmix' with ⟨hε0, -, -⟩
  have hm0 : 0 < m := hε0.trans_lt hεm
  by_cases hqtop : q = ⊤
  · subst hqtop
    simp only [↓reduceIte, distanceToMeasure_top hm0 hm1 y]
    exact le_nnRadius_of_huber_support hmix hεm hm1 hy
  · simp only [hqtop, ↓reduceIte, distanceToMeasure_eq_integral hm0 hm1 hq hqtop y]
    let η : ℝ := supportDist P₀.support P₁.support
    have hη_nn : 0 ≤ η := supportDist_nonneg P₀.support P₁.support
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqtop
    have hint_Ioo : IntegrableOn (fun p ↦ nnRadius P p y ^ q.toReal) (Set.Ioo (0 : ℝ) m)
        volume := by
      have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) m)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound ((measurable_nnRadius y).pow_const q.toReal).aestronglyMeasurable
        (nnRadius P m y ^ q.toReal) ((ae_restrict_mem measurableSet_Ioo).mono fun p hp ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (nnRadius_nonneg P p y) _)]
      exact Real.rpow_le_rpow (nnRadius_nonneg P p y) (nnRadius_mono_left hm1 hp.2.le y)
        hq_pos.le
    have hsub : Set.Ioo ε m ⊆ Set.Ioo (0 : ℝ) m := Set.Ioo_subset_Ioo hε0 le_rfl
    have hint_sub : IntegrableOn (fun p ↦ nnRadius P p y ^ q.toReal) (Set.Ioo ε m) volume :=
      hint_Ioo.mono_set hsub
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ η ^ q.toReal) (Set.Ioo ε m) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hvol : volume.real (Set.Ioo ε m) = m - ε := by
      rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hεm).le]
    have h1 : (m - ε) * η ^ q.toReal ≤ ∫ p in Set.Ioo ε m, nnRadius P p y ^ q.toReal := by
      calc (m - ε) * η ^ q.toReal
          = ∫ _ in Set.Ioo ε m, η ^ q.toReal ∂volume := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, hvol]
        _ ≤ ∫ p in Set.Ioo ε m, nnRadius P p y ^ q.toReal :=
            MeasureTheory.setIntegral_mono_on hconst_int hint_sub measurableSet_Ioo
              fun p hp ↦ Real.rpow_le_rpow hη_nn
                (le_nnRadius_of_huber_support hmix hp.1 (hp.2.trans hm1) hy) hq_pos.le
    have h2 : ∫ p in Set.Ioo ε m, nnRadius P p y ^ q.toReal ≤
        ∫ p in Set.Ioo (0 : ℝ) m, nnRadius P p y ^ q.toReal :=
      MeasureTheory.setIntegral_mono_set hint_Ioo
        (Filter.Eventually.of_forall fun p ↦ Real.rpow_nonneg (nnRadius_nonneg P p y) _)
        hsub.eventuallySubset
    have h3 : ((m - ε) / m) * η ^ q.toReal ≤
        m⁻¹ * ∫ p in Set.Ioo (0 : ℝ) m, nnRadius P p y ^ q.toReal := by
      rw [div_eq_mul_inv, mul_comm (m - ε) m⁻¹, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hm0.le)
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (div_nonneg (sub_pos.mpr hεm).le hm0.le) (Real.rpow_nonneg hη_nn _)) h3
      (inv_nonneg.mpr hq_pos.le)
    rw [Real.mul_rpow (div_nonneg (sub_pos.mpr hεm).le hm0.le) (Real.rpow_nonneg hη_nn _),
      Real.rpow_rpow_inv hη_nn hq_pos.ne'] at hpow
    rwa [one_div]

/-- Upper bound on the normal $p$-NN radius: under `AssumptionA2 P₀ b a`, for `x ∈ P₀.support`
and `0 < t ≤ 1 - ε`, `nnRadius P t x ≤ (t / (a x * (1 - ε))) ^ (1 / b)`. -/
theorem nnRadius_le_of_huber_a2 {d : ℕ}
    {P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {ε b t : ℝ} {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmix : IsHuberMixture P P₀ P₁ ε) (ha2 : AssumptionA2 P₀ b a) (ht0 : 0 < t)
    (ht_le : t ≤ 1 - ε) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P₀.support) :
    nnRadius P t x ≤ (t / (a x * (1 - ε))) ^ (1 / b) := by
  have : IsProbabilityMeasure P := hmix.isProbabilityMeasure
  have hmix' := hmix
  rw [isHuberMixture_def] at hmix'
  rcases hmix' with ⟨-, hε1, -⟩
  rw [assumptionA2_def] at ha2
  rcases ha2 with ⟨hb, ha_all⟩
  rcases ha_all x hx with ⟨ha_pos, ha_ball⟩
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hbase_pos : 0 < t / (a x * (1 - ε)) := div_pos ht0 (mul_pos ha_pos h1ε_pos)
  let r : ℝ := (t / (a x * (1 - ε))) ^ (1 / b)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hbase_pos _
  have hrb : r ^ b = t / (a x * (1 - ε)) := by
    dsimp only [r]
    rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hb.ne', Real.rpow_one]
  have harb : a x * r ^ b = t / (1 - ε) := by
    rw [hrb]
    field_simp [ha_pos.ne', h1ε_pos.ne']
  have hle_one : t / (1 - ε) ≤ 1 := (div_le_one h1ε_pos).mpr ht_le
  have hP₀_ge : t / (1 - ε) ≤ P₀.real (Metric.closedBall x r) := by
    have hball := ha_ball r hr_pos
    rw [harb, min_eq_right hle_one] at hball
    exact hball
  have hP_ge : t ≤ P.real (Metric.closedBall x r) := by
    have hmul := (mul_le_mul_of_nonneg_left hP₀_ge h1ε_pos.le).trans (hmix.mul_le_real _)
    rwa [mul_div_cancel₀ _ h1ε_pos.ne'] at hmul
  exact nnRadius_le_of_le_measureReal hr_pos.le hP_ge

/-- Upper bound on the normal DTM: under `AssumptionA2 P₀ b a`, for `x ∈ P₀.support`,
`0 < m < 1`, `m ≤ 1 - ε`, and `1 ≤ q`:
- when `q = ⊤`, `distanceToMeasure P m ⊤ x ≤ (m / (a x * (1 - ε))) ^ (1 / b)`;
- when `q ≠ ⊤`, `distanceToMeasure P m q x ≤`
  `(b / (b + q.toReal)) ^ (1 / q.toReal) * (m / (a x * (1 - ε))) ^ (1 / b)`. -/
theorem distanceToMeasure_le_of_huber_a2 {d : ℕ}
    {P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {ε m b : ℝ} {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmix : IsHuberMixture P P₀ P₁ ε) (ha2 : AssumptionA2 P₀ b a) (hm0 : 0 < m) (hm1 : m < 1)
    (hm_le : m ≤ 1 - ε) {q : ℝ≥0∞} (hq : 1 ≤ q) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P₀.support) :
    if q = ⊤ then distanceToMeasure P m ⊤ x ≤ (m / (a x * (1 - ε))) ^ (1 / b)
    else distanceToMeasure P m q x ≤
      (b / (b + q.toReal)) ^ (1 / q.toReal) * (m / (a x * (1 - ε))) ^ (1 / b) := by
  have : IsProbabilityMeasure P := hmix.isProbabilityMeasure
  have hmix' := hmix
  rw [isHuberMixture_def] at hmix'
  rcases hmix' with ⟨-, hε1, -⟩
  have ha2' := ha2
  rw [assumptionA2_def] at ha2'
  rcases ha2' with ⟨hb, ha_all⟩
  have ha_pos : 0 < a x := (ha_all x hx).1
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  let c : ℝ := a x * (1 - ε)
  have hc_pos : 0 < c := mul_pos ha_pos h1ε_pos
  by_cases hqtop : q = ⊤
  · subst hqtop
    simp only [↓reduceIte, distanceToMeasure_top hm0 hm1 x]
    exact nnRadius_le_of_huber_a2 hmix ha2 hm0 hm_le hx
  · simp only [hqtop, ↓reduceIte, distanceToMeasure_eq_integral hm0 hm1 hq hqtop x]
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqtop
    have hint_lhs : IntegrableOn (fun p ↦ nnRadius P p x ^ q.toReal) (Set.Ioo (0 : ℝ) m)
        volume := by
      have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) m)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound ((measurable_nnRadius x).pow_const q.toReal).aestronglyMeasurable
        (nnRadius P m x ^ q.toReal) ((ae_restrict_mem measurableSet_Ioo).mono fun p hp ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (nnRadius_nonneg P p x) _)]
      exact Real.rpow_le_rpow (nnRadius_nonneg P p x) (nnRadius_mono_left hm1 hp.2.le x)
        hq_pos.le
    let e : ℝ := q.toReal / b
    have he_pos : 0 < e := div_pos hq_pos hb
    have hint_rhs : IntegrableOn (fun t : ℝ ↦ c ^ (-e) * t ^ e) (Set.Ioo (0 : ℝ) m) volume := by
      have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) m)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      have hmeas : Measurable fun t : ℝ ↦ c ^ (-e) * t ^ e :=
        (measurable_id.pow_const e).const_mul _
      refine Integrable.of_bound hmeas.aestronglyMeasurable (c ^ (-e) * m ^ e)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hc_pos.le _)
        (Real.rpow_nonneg ht.1.le _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2.le he_pos.le)
        (Real.rpow_nonneg hc_pos.le _)
    have hint_le : ∫ p in Set.Ioo (0 : ℝ) m, nnRadius P p x ^ q.toReal ≤
        ∫ t in Set.Ioo (0 : ℝ) m, c ^ (-e) * t ^ e := by
      refine MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun t ht ↦ ?_
      have hrad := nnRadius_le_of_huber_a2 hmix ha2 ht.1 (ht.2.le.trans hm_le) hx
      have hpow := Real.rpow_le_rpow (nnRadius_nonneg P t x) hrad hq_pos.le
      have hrhs_eq : ((t / c) ^ (1 / b)) ^ q.toReal = c ^ (-e) * t ^ e := by
        rw [← Real.rpow_mul (div_nonneg ht.1.le hc_pos.le),
          show (1 / b) * q.toReal = e by dsimp [e]; ring,
          Real.div_rpow ht.1.le hc_pos.le, div_eq_mul_inv, ← Real.rpow_neg hc_pos.le, mul_comm]
      exact hpow.trans_eq hrhs_eq
    have hint_eval : ∫ t in Set.Ioo (0 : ℝ) m, c ^ (-e) * t ^ e =
        c ^ (-e) * (m ^ (e + 1) / (e + 1)) := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
        ← intervalIntegral.integral_of_le hm0.le,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < e)),
        Real.zero_rpow (by linarith : e + 1 ≠ 0), sub_zero]
    have hmul_eval : m⁻¹ * ∫ p in Set.Ioo (0 : ℝ) m, nnRadius P p x ^ q.toReal ≤
        (b / (b + q.toReal)) * (m / c) ^ e := by
      refine (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hm0.le)).trans_eq ?_
      rw [hint_eval]
      have hm_pow : m⁻¹ * m ^ (e + 1) = m ^ e := by
        rw [Real.rpow_add hm0, Real.rpow_one, mul_comm (m ^ e) m, ← mul_assoc,
          inv_mul_cancel₀ hm0.ne', one_mul]
      have he1 : (e + 1)⁻¹ = b / (b + q.toReal) := by
        dsimp only [e]
        field_simp [hb.ne', show b + q.toReal ≠ 0 by positivity]
        ring
      have hmc : c ^ (-e) * m ^ e = (m / c) ^ e := by
        rw [Real.rpow_neg hc_pos.le, Real.div_rpow hm0.le hc_pos.le, div_eq_mul_inv, mul_comm]
      calc m⁻¹ * (c ^ (-e) * (m ^ (e + 1) / (e + 1)))
          = (e + 1)⁻¹ * (c ^ (-e) * (m⁻¹ * m ^ (e + 1))) := by ring
        _ = (b / (b + q.toReal)) * (m / c) ^ e := by rw [hm_pow, he1, hmc]
    have hfinal := Real.rpow_le_rpow
      (mul_nonneg (inv_nonneg.mpr hm0.le)
        (integral_nonneg fun p ↦ Real.rpow_nonneg (nnRadius_nonneg P p x) _))
      hmul_eval (inv_nonneg.mpr hq_pos.le)
    have hrhs_rpow : ((b / (b + q.toReal)) * (m / c) ^ e) ^ q.toReal⁻¹ =
        (b / (b + q.toReal)) ^ (1 / q.toReal) * (m / c) ^ (1 / b) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (div_nonneg hm0.le hc_pos.le) _),
        ← Real.rpow_mul (div_nonneg hm0.le hc_pos.le), one_div,
        show e * q.toReal⁻¹ = 1 / b by dsimp [e]; field_simp [hq_pos.ne', hb.ne']]
    exact hfinal.trans_eq hrhs_rpow

end SupportAndBounds

/-! ### 2. Proposition 3.6 and Full-Support Separation Remark -/

section AnomalySeparation

private def dtmUpperA2 (ε m b : ℝ) (q : ℝ≥0∞) (aVal : ℝ) : ℝ :=
  if q = ⊤ then (m / (aVal * (1 - ε))) ^ (1 / b)
  else (b / (b + q.toReal)) ^ (1 / q.toReal) * (m / (aVal * (1 - ε))) ^ (1 / b)

private lemma huber_a2_params {d : ℕ} {P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))}
    {ε b : ℝ} {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmix : IsHuberMixture P P₀ P₁ ε) (ha2 : AssumptionA2 P₀ b a) : 0 ≤ ε ∧ ε < 1 ∧ 0 < b := by
  rw [isHuberMixture_def] at hmix
  rw [assumptionA2_def] at ha2
  exact ⟨hmix.1, hmix.2.1, ha2.1⟩

private lemma dtm_ge_huber_support {d : ℕ}
    {P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {ε m : ℝ} (hmix : IsHuberMixture P P₀ P₁ ε) (hεm : ε < m)
    (hm1 : m < 1) {q : ℝ≥0∞} (hq : 1 ≤ q) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ P₁.support) :
    (if q = ⊤ then supportDist P₀.support P₁.support
      else ((m - ε) / m) ^ (1 / q.toReal) * supportDist P₀.support P₁.support) ≤
        distanceToMeasure P m q y := by
  have hlow := le_distanceToMeasure_of_mem_support hmix hεm hm1 hq hy
  by_cases hqtop : q = ⊤
  · subst hqtop; simpa only [↓reduceIte] using hlow
  · simpa only [hqtop, ↓reduceIte] using hlow

private lemma dtm_le_dtmUpperA2 {d : ℕ}
    {P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {ε m b : ℝ} {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmix : IsHuberMixture P P₀ P₁ ε) (ha2 : AssumptionA2 P₀ b a) (hm0 : 0 < m) (hm1 : m < 1)
    (hm_le : m ≤ 1 - ε) {q : ℝ≥0∞} (hq : 1 ≤ q) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P₀.support) :
    distanceToMeasure P m q x ≤ dtmUpperA2 ε m b q (a x) := by
  have hbd := distanceToMeasure_le_of_huber_a2 hmix ha2 hm0 hm1 hm_le hq hx
  dsimp only [dtmUpperA2]
  by_cases hqtop : q = ⊤
  · subst hqtop; simpa only [↓reduceIte] using hbd
  · simpa only [hqtop, ↓reduceIte] using hbd

private lemma dtmUpperA2_strictAnti {ε m b : ℝ} (hm0 : 0 < m) (hε1 : ε < 1) (hb : 0 < b)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    dtmUpperA2 ε m b q a₂ < dtmUpperA2 ε m b q a₁ := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hdiv : m / (a₂ * (1 - ε)) < m / (a₁ * (1 - ε)) :=
    div_lt_div_of_pos_left hm0 (mul_pos ha₁ h1ε_pos) (by gcongr)
  have hrpow : (m / (a₂ * (1 - ε))) ^ (1 / b) < (m / (a₁ * (1 - ε))) ^ (1 / b) :=
    Real.rpow_lt_rpow (div_pos hm0 (mul_pos (ha₁.trans ha) h1ε_pos)).le hdiv
      (one_div_pos.mpr hb)
  by_cases hqtop : q = ⊤
  · simpa only [dtmUpperA2, hqtop, ↓reduceIte] using hrpow
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqtop
    have hcoeff : 0 < (b / (b + q.toReal)) ^ (1 / q.toReal) :=
      Real.rpow_pos_of_pos (div_pos hb (by positivity)) _
    simpa only [dtmUpperA2, hqtop, ↓reduceIte] using mul_lt_mul_of_pos_left hrpow hcoeff

private lemma dtmUpperA2_antitone {ε m b : ℝ} (hm0 : 0 < m) (hε1 : ε < 1) (hb : 0 < b)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) :
    dtmUpperA2 ε m b q a₂ ≤ dtmUpperA2 ε m b q a₁ := by
  rcases ha.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (dtmUpperA2_strictAnti hm0 hε1 hb hq ha₁ hlt).le

private lemma sharpThresholdG0_pos {ε m b η h : ℝ} (hm0 : 0 < m) (hε1 : ε < 1)
    (hb : 0 < b) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hh_lt : if q = ⊤ then h < η else h < ((m - ε) / m) ^ (1 / q.toReal) * η) :
    0 < sharpThresholdG0 ε m b q η h := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  rw [sharpThresholdG0_def]
  by_cases hqtop : q = ⊤
  · subst hqtop
    simp only [↓reduceIte] at hh_lt ⊢
    exact mul_pos (div_pos hm0 h1ε_pos) (Real.rpow_pos_of_pos (sub_pos.mpr hh_lt) _)
  · simp only [hqtop, ↓reduceIte] at hh_lt ⊢
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqtop
    have hK_pos : 0 < ((b + q.toReal) / b) ^ (1 / q.toReal) :=
      Real.rpow_pos_of_pos (div_pos (by positivity) hb) _
    exact mul_pos (div_pos hm0 h1ε_pos)
      (Real.rpow_pos_of_pos (mul_pos hK_pos (sub_pos.mpr hh_lt)) _)

private lemma dtmUpperA2_sharpThresholdG0 {ε m b η h : ℝ} (hm0 : 0 < m) (hε1 : ε < 1)
    (hb : 0 < b) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hh_lt : if q = ⊤ then h < η else h < ((m - ε) / m) ^ (1 / q.toReal) * η) :
    dtmUpperA2 ε m b q (sharpThresholdG0 ε m b q η h) =
      (if q = ⊤ then η else ((m - ε) / m) ^ (1 / q.toReal) * η) - h := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  rw [dtmUpperA2, sharpThresholdG0_def]
  by_cases hqtop : q = ⊤
  · subst hqtop
    simp only [↓reduceIte] at hh_lt ⊢
    have hpos : 0 < η - h := sub_pos.mpr hh_lt
    have hfrac : m / (m / (1 - ε) * (η - h) ^ (-b) * (1 - ε)) = (η - h) ^ b := by
      rw [Real.rpow_neg hpos.le]
      field_simp [hm0.ne', h1ε_pos.ne', (Real.rpow_pos_of_pos hpos b).ne']
    rw [hfrac, ← Real.rpow_mul hpos.le, mul_one_div_cancel hb.ne', Real.rpow_one]
  · simp only [hqtop, ↓reduceIte] at hh_lt ⊢
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqtop
    let K : ℝ := ((b + q.toReal) / b) ^ (1 / q.toReal)
    let R : ℝ := ((m - ε) / m) ^ (1 / q.toReal) * η
    have hK_pos : 0 < K := Real.rpow_pos_of_pos (div_pos (by positivity) hb) _
    have hR_pos : 0 < R - h := sub_pos.mpr hh_lt
    have hKR_pos : 0 < K * (R - h) := mul_pos hK_pos hR_pos
    have hfrac : m / (m / (1 - ε) * (K * (R - h)) ^ (-b) * (1 - ε)) = (K * (R - h)) ^ b := by
      rw [Real.rpow_neg hKR_pos.le]
      field_simp [hm0.ne', h1ε_pos.ne', (Real.rpow_pos_of_pos hKR_pos b).ne']
    have hK_inv : (b / (b + q.toReal)) ^ (1 / q.toReal) = K⁻¹ := by
      dsimp only [K]
      rw [← Real.inv_rpow (div_pos (by positivity) hb).le, inv_div]
    rw [hfrac, ← Real.rpow_mul hKR_pos.le, mul_one_div_cancel hb.ne', Real.rpow_one,
      hK_inv, ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]

/-- **Pointwise DTM Anomaly Separation**: under `IsHuberMixture P P₀ P₁ ε` and
`AssumptionA2 P₀ b a` with `ε < m < 1`, `m ≤ 1 - ε`, `1 ≤ q`, and
`h < ((m - ε) / m) ^ (1 / q.toReal) * η` (or `h < η` when `q = ⊤`), where
`η = supportDist P₀.support P₁.support` and `g₀ = sharpThresholdG0 ε m b q η h`:
1. for all `x ∈ safetyZone P₀.support a g₀` and `y ∈ P₁.support`,
   `distanceToMeasure P m q x + h < distanceToMeasure P m q y`;
2. for all `x ∈ safetyZoneLe P₀.support a g₀` and `y ∈ P₁.support`,
   `distanceToMeasure P m q x + h ≤ distanceToMeasure P m q y`. -/
theorem prop_anomaly_separation_pointwise {d : ℕ}
    {P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {ε m b h : ℝ} {q : ℝ≥0∞} {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmix : IsHuberMixture P P₀ P₁ ε) (ha2 : AssumptionA2 P₀ b a) (hεm : ε < m) (hm1 : m < 1)
    (hm_le : m ≤ 1 - ε) (hq : 1 ≤ q)
    (hh_lt : let η := supportDist P₀.support P₁.support
      if q = ⊤ then h < η else h < ((m - ε) / m) ^ (1 / q.toReal) * η) :
    let g₀ := sharpThresholdG0 ε m b q (supportDist P₀.support P₁.support) h
    (∀ x ∈ safetyZone P₀.support a g₀, ∀ y ∈ P₁.support,
      distanceToMeasure P m q x + h < distanceToMeasure P m q y) ∧
    (∀ x ∈ safetyZoneLe P₀.support a g₀, ∀ y ∈ P₁.support,
      distanceToMeasure P m q x + h ≤ distanceToMeasure P m q y) := by
  intro g₀
  obtain ⟨hε0, hε1, hb⟩ := huber_a2_params hmix ha2
  have hm0 : 0 < m := hε0.trans_lt hεm
  have hg₀_pos : 0 < g₀ := sharpThresholdG0_pos hm0 hε1 hb hq hh_lt
  have hup_g₀ : dtmUpperA2 ε m b q g₀ =
      (if q = ⊤ then supportDist P₀.support P₁.support
        else ((m - ε) / m) ^ (1 / q.toReal) * supportDist P₀.support P₁.support) - h :=
    dtmUpperA2_sharpThresholdG0 hm0 hε1 hb hq hh_lt
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [mem_safetyZone_iff] at hx
    have h1 := dtm_le_dtmUpperA2 hmix ha2 hm0 hm1 hm_le hq hx.1
    have h2 := dtmUpperA2_strictAnti hm0 hε1 hb hq hg₀_pos hx.2
    have h3 := dtm_ge_huber_support hmix hεm hm1 hq hy
    linarith
  · rw [mem_safetyZoneLe_iff] at hx
    have h1 := dtm_le_dtmUpperA2 hmix ha2 hm0 hm1 hm_le hq hx.1
    have h2 := dtmUpperA2_antitone hm0 hε1 hb hq hg₀_pos hx.2
    have h3 := dtm_ge_huber_support hmix hεm hm1 hq hy
    linarith

/-- **`sSup`/`sInf` DTM Anomaly Separation**: on any nonempty subset `A` of a strictly smaller
safety zone `safetyZoneLe P₀.support a g₁` with `sharpThresholdG0 ε m b q η h < g₁`,
`sSup (distanceToMeasure P m q '' A) + h < sInf (distanceToMeasure P m q '' P₁.support)`. -/
theorem prop_anomaly_separation_sup_inf {d : ℕ}
    {P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {ε m b h g₁ : ℝ} {q : ℝ≥0∞} {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmix : IsHuberMixture P P₀ P₁ ε) (ha2 : AssumptionA2 P₀ b a) (hεm : ε < m) (hm1 : m < 1)
    (hm_le : m ≤ 1 - ε) (hq : 1 ≤ q)
    (hh_lt : let η := supportDist P₀.support P₁.support
      if q = ⊤ then h < η else h < ((m - ε) / m) ^ (1 / q.toReal) * η)
    {A : Set (EuclideanSpace ℝ (Fin d))}
    (hg₁ : sharpThresholdG0 ε m b q (supportDist P₀.support P₁.support) h < g₁)
    (hA : A ⊆ safetyZoneLe P₀.support a g₁) (hAne : A.Nonempty) :
    sSup (distanceToMeasure P m q '' A) + h < sInf (distanceToMeasure P m q '' P₁.support) := by
  obtain ⟨hε0, hε1, hb⟩ := huber_a2_params hmix ha2
  have hm0 : 0 < m := hε0.trans_lt hεm
  have hg₀_pos : 0 < sharpThresholdG0 ε m b q (supportDist P₀.support P₁.support) h :=
    sharpThresholdG0_pos hm0 hε1 hb hq hh_lt
  have hg₁_pos : 0 < g₁ := hg₀_pos.trans hg₁
  have hup_g₀ : dtmUpperA2 ε m b q
      (sharpThresholdG0 ε m b q (supportDist P₀.support P₁.support) h) =
      (if q = ⊤ then supportDist P₀.support P₁.support
        else ((m - ε) / m) ^ (1 / q.toReal) * supportDist P₀.support P₁.support) - h :=
    dtmUpperA2_sharpThresholdG0 hm0 hε1 hb hq hh_lt
  have hstrict : dtmUpperA2 ε m b q g₁ <
      dtmUpperA2 ε m b q (sharpThresholdG0 ε m b q (supportDist P₀.support P₁.support) h) :=
    dtmUpperA2_strictAnti hm0 hε1 hb hq hg₀_pos hg₁
  have hsup_le : sSup (distanceToMeasure P m q '' A) ≤ dtmUpperA2 ε m b q g₁ := by
    refine csSup_le (hAne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_zone := mem_safetyZoneLe_iff.mp (hA hx)
    exact (dtm_le_dtmUpperA2 hmix ha2 hm0 hm1 hm_le hq hx_zone.1).trans
      (dtmUpperA2_antitone hm0 hε1 hb hq hg₁_pos hx_zone.2)
  have hP₁_ne : (distanceToMeasure P m q '' P₁.support).Nonempty :=
    (support_nonempty_of_isProbabilityMeasure P₁).image _
  have hinf_ge :
      (if q = ⊤ then supportDist P₀.support P₁.support
        else ((m - ε) / m) ^ (1 / q.toReal) * supportDist P₀.support P₁.support) ≤
          sInf (distanceToMeasure P m q '' P₁.support) := by
    refine le_csInf hP₁_ne ?_
    rintro _ ⟨y, hy, rfl⟩
    exact dtm_ge_huber_support hmix hεm hm1 hq hy
  linarith

/-- **Boundary-Distance Safety Zone Separation**: when
`a x = g (Metric.infDist x (frontier P₀.support))` on `P₀.support`, `g` is monotone on `[0, z₀)`,
`∀ z ≥ z₀, g z₀ ≤ g z`, and `g₀ < g z₁` and `g₀ < g z₀` for `0 ≤ z₁`, the geometric safety
zone `A := {x ∈ P₀.support | z₁ ≤ Metric.infDist x (frontier P₀.support)}` is contained in
`safetyZone P₀.support a g₀` and satisfies `sSup (distanceToMeasure P m q '' A) + h < sInf ...`
whenever `A.Nonempty`. -/
theorem prop_anomaly_separation_frontier {d : ℕ}
    {P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {ε m b h z₀ z₁ : ℝ} {q : ℝ≥0∞}
    {a : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ}
    (hmix : IsHuberMixture P P₀ P₁ ε) (ha2 : AssumptionA2 P₀ b a) (hεm : ε < m) (hm1 : m < 1)
    (hm_le : m ≤ 1 - ε) (hq : 1 ≤ q)
    (hh_lt : let η := supportDist P₀.support P₁.support
      if q = ⊤ then h < η else h < ((m - ε) / m) ^ (1 / q.toReal) * η)
    (hg_mono : MonotoneOn g (Set.Ico 0 z₀)) (hg_ge : ∀ z ≥ z₀, g z₀ ≤ g z)
    (ha_eq : ∀ x ∈ P₀.support, a x = g (Metric.infDist x (frontier P₀.support)))
    (hz₁_nn : 0 ≤ z₁)
    (hg_z₁ : sharpThresholdG0 ε m b q (supportDist P₀.support P₁.support) h < g z₁)
    (hg_z₀ : sharpThresholdG0 ε m b q (supportDist P₀.support P₁.support) h < g z₀) :
    let g₀ := sharpThresholdG0 ε m b q (supportDist P₀.support P₁.support) h
    let A : Set (EuclideanSpace ℝ (Fin d)) :=
      {x ∈ P₀.support | z₁ ≤ Metric.infDist x (frontier P₀.support)}
    A ⊆ safetyZone P₀.support a g₀ ∧
      (A.Nonempty →
        sSup (distanceToMeasure P m q '' A) + h <
          sInf (distanceToMeasure P m q '' P₁.support)) := by
  intro g₀ A
  let g₁ : ℝ := min (g z₁) (g z₀)
  have hg₁ : g₀ < g₁ := lt_min hg_z₁ hg_z₀
  have hA_le : A ⊆ safetyZoneLe P₀.support a g₁ := by
    intro x hx
    rw [mem_safetyZoneLe_iff]
    refine ⟨hx.1, ?_⟩
    rw [ha_eq x hx.1]
    by_cases hlt : Metric.infDist x (frontier P₀.support) < z₀
    · have hz₁_lt : z₁ < z₀ := lt_of_le_of_lt hx.2 hlt
      exact (min_le_left _ _).trans (hg_mono ⟨hz₁_nn, hz₁_lt⟩ ⟨Metric.infDist_nonneg, hlt⟩ hx.2)
    · exact (min_le_right _ _).trans (hg_ge _ (not_lt.mp hlt))
  have hA_sub : A ⊆ safetyZone P₀.support a g₀ := fun x hx ↦ by
    have hx_le := mem_safetyZoneLe_iff.mp (hA_le hx)
    exact mem_safetyZone_iff.mpr ⟨hx_le.1, hg₁.trans_le hx_le.2⟩
  refine ⟨hA_sub, fun hAne ↦ ?_⟩
  exact prop_anomaly_separation_sup_inf hmix ha2 hεm hm1 hm_le hq hh_lt hg₁ hA_le hAne

/-- **Full-Support DTM Anomaly Separation**: if `0 < a₀`, `∀ x ∈ P₀.support, a₀ ≤ a x`, and `η`
exceeds the repaired full-support threshold, then `sharpThresholdG0 ε m b q η h < a₀`,
`safetyZone P₀.support a (sharpThresholdG0 ε m b q η h) = P₀.support`, and
`sSup (distanceToMeasure P m q '' P₀.support) + h < sInf ...`. -/
theorem full_support_separation_of_a_ge {d : ℕ}
    {P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {ε m b a₀ h : ℝ} {q : ℝ≥0∞} {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmix : IsHuberMixture P P₀ P₁ ε) (ha2 : AssumptionA2 P₀ b a) (hεm : ε < m) (hm1 : m < 1)
    (hm_le : m ≤ 1 - ε) (hq : 1 ≤ q) (ha₀_pos : 0 < a₀)
    (ha_ge : ∀ x ∈ P₀.support, a₀ ≤ a x)
    (hη_gt : let η := supportDist P₀.support P₁.support
      if q = ⊤ then (m / (a₀ * (1 - ε))) ^ (1 / b) + h < η
      else ((m / (m - ε)) ^ (1 / q.toReal)) *
        ((b / (b + q.toReal)) ^ (1 / q.toReal) * (m / (a₀ * (1 - ε))) ^ (1 / b) + h) < η) :
    let g₀ := sharpThresholdG0 ε m b q (supportDist P₀.support P₁.support) h
    g₀ < a₀ ∧
      safetyZone P₀.support a g₀ = P₀.support ∧
      sSup (distanceToMeasure P m q '' P₀.support) + h <
        sInf (distanceToMeasure P m q '' P₁.support) := by
  intro g₀
  obtain ⟨hε0, hε1, hb⟩ := huber_a2_params hmix ha2
  have hm0 : 0 < m := hε0.trans_lt hεm
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have h_upper_lt : dtmUpperA2 ε m b q a₀ + h <
      (if q = ⊤ then supportDist P₀.support P₁.support
        else ((m - ε) / m) ^ (1 / q.toReal) * supportDist P₀.support P₁.support) := by
    by_cases hqtop : q = ⊤
    · subst hqtop
      simpa only [dtmUpperA2, ↓reduceIte] using hη_gt
    · simp only [hqtop, ↓reduceIte] at hη_gt ⊢
      simp only [dtmUpperA2, hqtop, ↓reduceIte]
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqtop
      have hfac_pos : 0 < ((m - ε) / m) ^ (1 / q.toReal) :=
        Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hεm) hm0) _
      have hinv_eq : ((m - ε) / m) ^ (1 / q.toReal) * ((m / (m - ε)) ^ (1 / q.toReal)) = 1 := by
        rw [← Real.mul_rpow (div_pos (sub_pos.mpr hεm) hm0).le
            (div_pos hm0 (sub_pos.mpr hεm)).le,
          div_mul_div_cancel₀ hm0.ne', div_self (sub_pos.mpr hεm).ne', Real.one_rpow]
      have hmul := mul_lt_mul_of_pos_left hη_gt hfac_pos
      rwa [← mul_assoc, hinv_eq, one_mul] at hmul
  have hh_lt : if q = ⊤ then h < supportDist P₀.support P₁.support
      else h < ((m - ε) / m) ^ (1 / q.toReal) * supportDist P₀.support P₁.support := by
    by_cases hqtop : q = ⊤
    · subst hqtop
      simp only [↓reduceIte] at h_upper_lt ⊢
      have hpos : 0 < dtmUpperA2 ε m b ⊤ a₀ := by
        dsimp only [dtmUpperA2]; simp only [↓reduceIte]
        exact Real.rpow_pos_of_pos (div_pos hm0 (mul_pos ha₀_pos h1ε_pos)) _
      linarith
    · simp only [hqtop, ↓reduceIte] at h_upper_lt ⊢
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqtop
      have hpos : 0 < dtmUpperA2 ε m b q a₀ := by
        dsimp only [dtmUpperA2]; simp only [hqtop, ↓reduceIte]
        exact mul_pos (Real.rpow_pos_of_pos (div_pos hb (by positivity)) _)
          (Real.rpow_pos_of_pos (div_pos hm0 (mul_pos ha₀_pos h1ε_pos)) _)
      linarith
  have hup_g₀ : dtmUpperA2 ε m b q g₀ =
      (if q = ⊤ then supportDist P₀.support P₁.support
        else ((m - ε) / m) ^ (1 / q.toReal) * supportDist P₀.support P₁.support) - h :=
    dtmUpperA2_sharpThresholdG0 hm0 hε1 hb hq hh_lt
  have hg₀_pos : 0 < g₀ := sharpThresholdG0_pos hm0 hε1 hb hq hh_lt
  have hg₀_lt : g₀ < a₀ := by
    by_contra hle
    have hnot := dtmUpperA2_antitone hm0 hε1 hb hq ha₀_pos (not_lt.mp hle)
    linarith
  have hzone : safetyZone P₀.support a g₀ = P₀.support := by
    ext x
    simp only [mem_safetyZone_iff, and_iff_left_iff_imp]
    intro hx
    exact hg₀_lt.trans_le (ha_ge x hx)
  have hsub_le : P₀.support ⊆ safetyZoneLe P₀.support a a₀ := fun x hx ↦
    mem_safetyZoneLe_iff.mpr ⟨hx, ha_ge x hx⟩
  have hsep := prop_anomaly_separation_sup_inf hmix ha2 hεm hm1 hm_le hq hh_lt hg₀_lt hsub_le
    (support_nonempty_of_isProbabilityMeasure P₀)
  exact ⟨hg₀_lt, hzone, hsep⟩

/-- When the contaminating distribution is a point mass `Measure.dirac y` and `0 < m ≤ ε`, every
$p$-NN radius `nnRadius P t y` (`t ≤ m`) vanishes, `distanceToMeasure P m q y = 0` (so the
infimum over `(Measure.dirac y).support` is `0`), and separation with margin `h ≥ 0` fails for
every `x`. -/
theorem dirac_anomalous_dtm_eq_zero_of_le_eps {d : ℕ}
    {P P₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    {y : EuclideanSpace ℝ (Fin d)} {ε m : ℝ} (hmix : IsHuberMixture P P₀ (Measure.dirac y) ε)
    (hm0 : 0 < m) (hm_le : m ≤ ε) (q : ℝ≥0∞) :
    (∀ t ≤ m, nnRadius P t y = 0) ∧
      distanceToMeasure P m q y = 0 ∧
      sInf (distanceToMeasure P m q '' (Measure.dirac y).support) = 0 ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) {h : ℝ}, 0 ≤ h →
        ¬ (distanceToMeasure P m q x + h < distanceToMeasure P m q y) := by
  have : IsProbabilityMeasure P := hmix.isProbabilityMeasure
  have hmix_def := hmix
  rw [isHuberMixture_def] at hmix_def
  have hε1 : ε < 1 := hmix_def.2.1
  have hm1 : m < 1 := hm_le.trans_lt hε1
  have hP0 : ε ≤ P.real (Metric.closedBall y 0) := by
    have hy0 : y ∈ Metric.closedBall y 0 := Metric.mem_closedBall_self le_rfl
    have hdir : (Measure.dirac y).real (Metric.closedBall y 0) = 1 := by
      rw [measureReal_def, Measure.dirac_apply' y Metric.isClosed_closedBall.measurableSet,
        Set.indicator_of_mem hy0, Pi.one_apply, ENNReal.toReal_one]
    rw [hmix.real_apply, hdir, mul_one]
    linarith [mul_nonneg (sub_pos.mpr hε1).le
      (measureReal_nonneg (μ := P₀) (s := Metric.closedBall y 0))]
  have hrad : ∀ t ≤ m, nnRadius P t y = 0 := fun t ht ↦
    le_antisymm (nnRadius_le_of_le_measureReal le_rfl ((ht.trans hm_le).trans hP0))
      (nnRadius_nonneg P t y)
  have hdtm : distanceToMeasure P m q y = 0 :=
    le_antisymm ((distanceToMeasure_le_nnRadius hm0 hm1 q y).trans_eq (hrad m le_rfl))
      (distanceToMeasure_nonneg P m q y)
  have hsupp : (Measure.dirac y).support = {y} := by
    ext z
    rw [Measure.mem_support_iff_forall, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ by_contra fun hne ↦ ?_, fun hz U hU ↦ ?_⟩
    · have hpos := hz ({y}ᶜ) (isOpen_compl_singleton.mem_nhds hne)
      rw [Measure.dirac_apply' y isOpen_compl_singleton.measurableSet,
        Set.indicator_of_notMem (by simp)] at hpos
      exact lt_irrefl 0 hpos
    · obtain ⟨V, hVU, hVopen, hyV⟩ := mem_nhds_iff.mp hU
      refine lt_of_lt_of_le ?_ (measure_mono hVU)
      rw [Measure.dirac_apply' y hVopen.measurableSet, Set.indicator_of_mem (hz ▸ hyV)]
      exact zero_lt_one
  have hinf : sInf (distanceToMeasure P m q '' (Measure.dirac y).support) = 0 := by
    rw [hsupp, Set.image_singleton, hdtm, csInf_singleton]
  refine ⟨hrad, hdtm, hinf, fun x {h} hh hlt ↦ ?_⟩
  linarith [distanceToMeasure_nonneg P m q x]

end AnomalySeparation

/-! ### 3. Corollary 3.6.1: Finite-Sample High-Probability Separation -/

section CorollarySeparation

/-- **Sample-Point Empirical DTM Anomaly Separation**: taking
`h = 2 * C * alphaN n δ * (alphaN n δ + √m)`, with probability at least `1 - δ` every sample point
in `safetyZone P₀.support a (sharpThresholdG0 ε m b q η h)` has strictly smaller `empDtm` than
every sample point in `P₁.support` (and `max < min` holds whenever both filtered sample sets are
nonempty). -/
theorem cor_sample_anomaly_separation {d n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {ε m b C ε₀ δ : ℝ} {q : ℝ≥0∞}
    {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmix : IsHuberMixture P P₀ P₁ ε) (ha2 : AssumptionA2 P₀ b a)
    (ha1 : AssumptionA1UniformAE P m C ε₀)
    (hεm : ε < m) (hm1 : m < 1) (hm_le : m ≤ 1 - ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hq : 1 ≤ q)
    (hε_lt : alphaN n δ ^ 2 + alphaN n δ * √m < ε₀)
    (hh_lt : let h : ℝ := 2 * C * alphaN n δ * (alphaN n δ + √m)
      let η := supportDist P₀.support P₁.support
      if q = ⊤ then h < η else h < ((m - ε) / m) ^ (1 / q.toReal) * η) :
    let h : ℝ := 2 * C * alphaN n δ * (alphaN n δ + √m)
    let g₀ : ℝ := sharpThresholdG0 ε m b q (supportDist P₀.support P₁.support) h
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → EuclideanSpace ℝ (Fin d) |
        (∀ i j : Fin n, X i ∈ safetyZone P₀.support a g₀ → X j ∈ P₁.support →
          empDtm X m q (X i) < empDtm X m q (X j)) ∧
        (let _ := Classical.propDecidable
         let S₀Idx : Finset (Fin n) := Finset.univ.filter fun i ↦ X i ∈ safetyZone P₀.support a g₀
         let S₁Idx : Finset (Fin n) := Finset.univ.filter fun j ↦ X j ∈ P₁.support
         ∀ (h₀ : S₀Idx.Nonempty) (h₁ : S₁Idx.Nonempty),
           S₀Idx.sup' h₀ (fun i ↦ empDtm X m q (X i)) <
             S₁Idx.inf' h₁ (fun j ↦ empDtm X m q (X j)))} := by
  have : IsProbabilityMeasure P := hmix.isProbabilityMeasure
  have hm0 : 0 < m := (huber_a2_params hmix ha2).1.trans_lt hεm
  let h : ℝ := 2 * C * alphaN n δ * (alphaN n δ + √m)
  let g₀ : ℝ := sharpThresholdG0 ε m b q (supportDist P₀.support P₁.support) h
  have hpop := (prop_anomaly_separation_pointwise hmix ha2 hεm hm1 hm_le hq hh_lt).1
  have hbound := probReal_sample_dtm_bound hn P hm0 hm1 hδ0 hδ1 hq ha1 hε_lt
  have hsub :
      {X : Fin n → EuclideanSpace ℝ (Fin d) | ∀ i : Fin n,
        |empDtm X m q (X i) - distanceToMeasure P m q (X i)| ≤
          C * alphaN n δ * (alphaN n δ + √m)} ⊆
      {X : Fin n → EuclideanSpace ℝ (Fin d) |
        (∀ i j : Fin n, X i ∈ safetyZone P₀.support a g₀ → X j ∈ P₁.support →
          empDtm X m q (X i) < empDtm X m q (X j)) ∧
        (let _ := Classical.propDecidable
         let S₀Idx : Finset (Fin n) := Finset.univ.filter fun i ↦ X i ∈ safetyZone P₀.support a g₀
         let S₁Idx : Finset (Fin n) := Finset.univ.filter fun j ↦ X j ∈ P₁.support
         ∀ (h₀ : S₀Idx.Nonempty) (h₁ : S₁Idx.Nonempty),
           S₀Idx.sup' h₀ (fun i ↦ empDtm X m q (X i)) <
             S₁Idx.inf' h₁ (fun j ↦ empDtm X m q (X j)))} := by
    intro X hX
    have hpt : ∀ i j : Fin n, X i ∈ safetyZone P₀.support a g₀ → X j ∈ P₁.support →
        empDtm X m q (X i) < empDtm X m q (X j) := fun i j hi hj ↦ by
      have hi_dev := abs_le.mp (hX i)
      have hj_dev := abs_le.mp (hX j)
      have hsep := hpop (X i) hi (X j) hj
      linarith
    refine ⟨hpt, ?_⟩
    intro _ S₀Idx S₁Idx h₀ h₁
    obtain ⟨i₀, hi₀, hi₀_eq⟩ :=
      Finset.exists_mem_eq_sup' h₀ (fun i : Fin n ↦ empDtm X m q (X i))
    obtain ⟨j₁, hj₁, hj₁_eq⟩ :=
      Finset.exists_mem_eq_inf' h₁ (fun j : Fin n ↦ empDtm X m q (X j))
    rw [hi₀_eq, hj₁_eq]
    exact hpt i₀ j₁ (Finset.mem_filter.mp hi₀).2 (Finset.mem_filter.mp hj₁).2
  exact hbound.trans (measureReal_mono hsub)

/-- **Uniform Empirical DTM Anomaly Separation**: taking
`h = 2 * C * betaN d n δ * (betaN d n δ + √m)`, with probability at least `1 - δ` every query
point `x ∈ safetyZone P₀.support a (sharpThresholdG0 ε m b q η h)` has strictly smaller `empDtm`
than every point `y ∈ P₁.support`, and for any nonempty `A ⊆ safetyZoneLe P₀.support a g₁` with
`sharpThresholdG0 ε m b q η h < g₁`, `sSup (empDtm X m q '' A) < sInf (empDtm X m q '' P₁.support)`.
-/
theorem cor_uniform_anomaly_separation {d n : ℕ} (hd : 1 ≤ d) [NeZero n]
    (P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {ε m b C ε₀ δ : ℝ} {q : ℝ≥0∞}
    {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmix : IsHuberMixture P P₀ P₁ ε) (ha2 : AssumptionA2 P₀ b a)
    (ha1 : AssumptionA1Uniform P m C ε₀)
    (hεm : ε < m) (hm1 : m < 1) (hm_le : m ≤ 1 - ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hq : 1 ≤ q)
    (hε_lt : betaN d n δ ^ 2 + betaN d n δ * √m < ε₀)
    (hm_add : m + betaN d n δ ^ 2 + betaN d n δ * √m < 1)
    (hh_lt : let h : ℝ := 2 * C * betaN d n δ * (betaN d n δ + √m)
      let η := supportDist P₀.support P₁.support
      if q = ⊤ then h < η else h < ((m - ε) / m) ^ (1 / q.toReal) * η) :
    let h : ℝ := 2 * C * betaN d n δ * (betaN d n δ + √m)
    let g₀ : ℝ := sharpThresholdG0 ε m b q (supportDist P₀.support P₁.support) h
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → EuclideanSpace ℝ (Fin d) |
        (∀ x ∈ safetyZone P₀.support a g₀, ∀ y ∈ P₁.support,
          empDtm X m q x < empDtm X m q y) ∧
        (∀ {g₁ : ℝ} {A : Set (EuclideanSpace ℝ (Fin d))},
          g₀ < g₁ → A ⊆ safetyZoneLe P₀.support a g₁ → A.Nonempty →
            sSup (empDtm X m q '' A) < sInf (empDtm X m q '' P₁.support))} := by
  have : IsProbabilityMeasure P := hmix.isProbabilityMeasure
  obtain ⟨hε0, hε1, hb⟩ := huber_a2_params hmix ha2
  have hm0 : 0 < m := hε0.trans_lt hεm
  have hpop := (prop_anomaly_separation_pointwise hmix ha2 hεm hm1 hm_le hq hh_lt).1
  have hbound := probReal_uniform_dtm_bound hd P hm0 hm1 hδ0 hδ1 hq ha1 hε_lt hm_add
  have hsub :
      {X : Fin n → EuclideanSpace ℝ (Fin d) | ∀ x : EuclideanSpace ℝ (Fin d),
        |empDtm X m q x - distanceToMeasure P m q x| ≤
          C * betaN d n δ * (betaN d n δ + √m)} ⊆
      {X : Fin n → EuclideanSpace ℝ (Fin d) |
        (∀ x ∈ safetyZone P₀.support a
            (sharpThresholdG0 ε m b q (supportDist P₀.support P₁.support)
              (2 * C * betaN d n δ * (betaN d n δ + √m))),
          ∀ y ∈ P₁.support, empDtm X m q x < empDtm X m q y) ∧
        (∀ {g₁ : ℝ} {A : Set (EuclideanSpace ℝ (Fin d))},
          sharpThresholdG0 ε m b q (supportDist P₀.support P₁.support)
              (2 * C * betaN d n δ * (betaN d n δ + √m)) < g₁ →
            A ⊆ safetyZoneLe P₀.support a g₁ → A.Nonempty →
              sSup (empDtm X m q '' A) < sInf (empDtm X m q '' P₁.support))} := by
    intro X hX
    refine ⟨fun x hx y hy ↦ ?_, fun {g₁} {A} hg₁ hA hAne ↦ ?_⟩
    · have hx_dev := abs_le.mp (hX x)
      have hy_dev := abs_le.mp (hX y)
      have hsep := hpop x hx y hy
      linarith
    · have hpop_sup := prop_anomaly_separation_sup_inf hmix ha2 hεm hm1 hm_le hq hh_lt hg₁ hA hAne
      have hup_A : BddAbove (distanceToMeasure P m q '' A) := by
        have hg₀_pos : 0 < sharpThresholdG0 ε m b q (supportDist P₀.support P₁.support)
            (2 * C * betaN d n δ * (betaN d n δ + √m)) :=
          sharpThresholdG0_pos hm0 hε1 hb hq hh_lt
        refine ⟨dtmUpperA2 ε m b q g₁, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have hx_zone := mem_safetyZoneLe_iff.mp (hA hx)
        exact (dtm_le_dtmUpperA2 hmix ha2 hm0 hm1 hm_le hq hx_zone.1).trans
          (dtmUpperA2_antitone hm0 hε1 hb hq (hg₀_pos.trans hg₁) hx_zone.2)
      have hsup_emp : sSup (empDtm X m q '' A) ≤
          sSup (distanceToMeasure P m q '' A) + C * betaN d n δ * (betaN d n δ + √m) := by
        refine csSup_le (hAne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hx_dev := (abs_le.mp (hX x)).2
        have hle_sup := le_csSup hup_A ⟨x, hx, rfl⟩
        linarith
      have hlow_P₁ : BddBelow (distanceToMeasure P m q '' P₁.support) :=
        ⟨0, by rintro _ ⟨y, _, rfl⟩; exact distanceToMeasure_nonneg P m q y⟩
      have hinf_emp :
          sInf (distanceToMeasure P m q '' P₁.support) -
              C * betaN d n δ * (betaN d n δ + √m) ≤
            sInf (empDtm X m q '' P₁.support) := by
        refine le_csInf ((support_nonempty_of_isProbabilityMeasure P₁).image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        have hy_dev := (abs_le.mp (hX y)).1
        have hge_inf := csInf_le hlow_P₁ ⟨y, hy, rfl⟩
        linarith
      linarith
  exact hbound.trans (measureReal_mono hsub)

end CorollarySeparation

/-! ### 4. Concrete $1$-Dimensional Uniform Interval Measure and Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private def toE1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma toE1_apply (t : ℝ) : toE1 t 0 = t := rfl

private lemma toE1_coord (x : EuclideanSpace ℝ (Fin 1)) : toE1 (x 0) = x := by
  ext i
  fin_cases i
  rfl

private lemma continuous_toE1 : Continuous toE1 :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

private lemma continuous_coord1 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))

private lemma dist_e1 (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [PiLp.dist_eq_of_L2]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Real.dist_eq]
  exact Real.sqrt_sq (abs_nonneg _)

private lemma preimage_toE1_closedBall (x : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    toE1 ⁻¹' Metric.closedBall x r = Set.Icc (x 0 - r) (x 0 + r) := by
  ext t
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_e1, toE1_apply, Set.mem_Icc,
    abs_sub_le_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Uniform probability measure on the compact interval `[a, b]` inside `EuclideanSpace ℝ (Fin 1)`,
defined as the pushforward of normalized Lebesgue measure on `Set.Icc a b` along
`t ↦ WithLp.toLp 2 (fun _ ↦ t)`. -/
def unifIntervalMeasure (a b : ℝ) (_hab : a < b) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)).map
    (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t))

/-- Definitional unfolding of `unifIntervalMeasure`. -/
lemma unifIntervalMeasure_def (a b : ℝ) (hab : a < b) :
    unifIntervalMeasure a b hab =
      ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)).map
        (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) := by
  rw [unifIntervalMeasure]

private lemma unifIntervalMeasure_eq_map_toE1 (a b : ℝ) (hab : a < b) :
    unifIntervalMeasure a b hab =
      ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)).map toE1 := rfl

/-- `unifIntervalMeasure a b hab` is a probability measure whenever `a < b`. -/
theorem isProbabilityMeasure_unifIntervalMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (unifIntervalMeasure a b hab) := by
  refine ⟨?_⟩
  rw [unifIntervalMeasure_eq_map_toE1,
    Measure.map_apply continuous_toE1.measurable MeasurableSet.univ,
    Set.preimage_univ, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top

private lemma unifIntervalMeasure_real_apply {a b : ℝ} (hab : a < b)
    {s : Set (EuclideanSpace ℝ (Fin 1))} (hs : MeasurableSet s) :
    (unifIntervalMeasure a b hab).real s = volume.real (toE1 ⁻¹' s ∩ Set.Icc a b) / (b - a) := by
  rw [measureReal_def, unifIntervalMeasure_eq_map_toE1,
    Measure.map_apply continuous_toE1.measurable hs, smul_apply, smul_eq_mul,
    Measure.restrict_apply (continuous_toE1.measurable hs), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_pos.mpr hab).le, inv_mul_eq_div, measureReal_def]

/-- Exact support of `unifIntervalMeasure a b hab`: `{x | x 0 ∈ Set.Icc a b}`. -/
theorem support_unifIntervalMeasure {a b : ℝ} (hab : a < b) :
    (unifIntervalMeasure a b hab).support = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} := by
  have hsub_supp : (volume.restrict (Set.Icc a b)).support = Set.Icc a b := by
    refine Set.Subset.antisymm (Measure.support_restrict_subset.trans
      (Set.inter_subset_left.trans isClosed_Icc.closure_eq.subset)) ?_
    have hoo : Set.Ioo a b ⊆ (volume.restrict (Set.Icc a b)).support := fun t ht ↦
      Measure.interior_inter_support
        ⟨by rw [interior_Icc]; exact ht, by rw [Measure.support_eq_univ]; trivial⟩
    exact (closure_Ioo hab.ne).symm.subset.trans (closure_minimal hoo Measure.isClosed_support)
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} :=
    isClosed_Icc.preimage continuous_coord1
  ext x
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hx
    by_contra hxnot
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b}ᶜ :=
      hclosed.isOpen_compl
    have hzero : unifIntervalMeasure a b hab
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b}ᶜ = 0 := by
      rw [unifIntervalMeasure_eq_map_toE1,
        Measure.map_apply continuous_toE1.measurable hopen.measurableSet, smul_apply, smul_eq_mul,
        Measure.restrict_apply (continuous_toE1.measurable hopen.measurableSet)]
      have hemp : toE1 ⁻¹' {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b}ᶜ ∩ Set.Icc a b =
          ∅ := by
        ext t
        simp [toE1_apply]
      change (ENNReal.ofReal (b - a))⁻¹ * volume
        (toE1 ⁻¹' {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b}ᶜ ∩ Set.Icc a b) = 0
      rw [hemp, measure_empty, mul_zero]
    exact (hx _ (hopen.mem_nhds hxnot)).ne' hzero
  · intro hx U hU
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    rw [unifIntervalMeasure_eq_map_toE1,
      Measure.map_apply continuous_toE1.measurable hVopen.measurableSet, smul_apply, smul_eq_mul]
    have hx0V : x 0 ∈ toE1 ⁻¹' V := by simpa [Set.mem_preimage, toE1_coord x] using hxV
    have hx0_supp : x 0 ∈ (volume.restrict (Set.Icc a b)).support := by rw [hsub_supp]; exact hx
    have hV_pos := (Measure.mem_support_iff_forall (x 0)).mp hx0_supp _
      ((hVopen.preimage continuous_toE1).mem_nhds hx0V)
    exact ENNReal.mul_pos (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne' hV_pos.ne'

/-- Compactness of `(unifIntervalMeasure a b hab).support`. -/
theorem isCompact_support_unifIntervalMeasure {a b : ℝ} (hab : a < b) :
    IsCompact (unifIntervalMeasure a b hab).support := by
  rw [support_unifIntervalMeasure hab]
  have heq : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} = toE1 '' Set.Icc a b := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hx ↦ ⟨x 0, hx, toE1_coord x⟩,
      fun ⟨t, ht, htx⟩ ↦ by rw [← htx, toE1_apply]; exact ht⟩
  rw [heq]
  exact isCompact_Icc.image continuous_toE1

/-- Nonemptiness of `(unifIntervalMeasure a b hab).support`. -/
theorem nonempty_support_unifIntervalMeasure {a b : ℝ} (hab : a < b) :
    (unifIntervalMeasure a b hab).support.Nonempty :=
  ⟨toE1 a, by rw [support_unifIntervalMeasure hab]; simp [toE1_apply, hab.le]⟩

/-- Exact closed-ball measure formula for `unifIntervalMeasure a b hab`:
`(b - a)⁻¹ * max 0 (min b (x 0 + r) - max a (x 0 - r))` for all `x` and `r : ℝ`. -/
theorem unifIntervalMeasure_real_closedBall {a b : ℝ} (hab : a < b)
    (x : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    (unifIntervalMeasure a b hab).real (Metric.closedBall x r) =
      (b - a)⁻¹ * max 0 (min b (x 0 + r) - max a (x 0 - r)) := by
  rw [unifIntervalMeasure_real_apply hab Metric.isClosed_closedBall.measurableSet,
    preimage_toE1_closedBall, Set.Icc_inter_Icc, Real.volume_real_Icc, max_comm,
    min_comm (x 0 + r) b, max_comm (x 0 - r) a, inv_mul_eq_div]

/-- Every `unifIntervalMeasure a b hab` satisfies `AssumptionA2` with `b = 1` and constant
`a = fun _ ↦ (b - a)⁻¹`. -/
theorem unifIntervalMeasure_assumptionA2 {a b : ℝ} (hab : a < b) :
    AssumptionA2 (unifIntervalMeasure a b hab) 1 (fun _ ↦ (b - a)⁻¹) := by
  rw [assumptionA2_def]
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨one_pos, fun x hx ↦ ⟨inv_pos.mpr hba, fun r _ ↦ ?_⟩⟩
  rw [support_unifIntervalMeasure hab] at hx
  change x 0 ∈ Set.Icc a b at hx
  rw [unifIntervalMeasure_real_closedBall hab x r, Real.rpow_one, inv_mul_eq_div, inv_mul_eq_div]
  rcases le_or_gt (b - a) r with hle | hlt
  · rw [min_eq_left ((one_le_div hba).mpr hle),
      min_eq_left (by linarith [hx.1] : b ≤ x 0 + r),
      max_eq_left (by linarith [hx.2] : x 0 - r ≤ a), max_eq_right hba.le, div_self hba.ne']
  · have hlen : r ≤ min b (x 0 + r) - max a (x 0 - r) := by
      rcases le_or_gt (x 0 + r) b with h1 | h1
      · rw [min_eq_right h1]; linarith [max_le hx.1 (by linarith : x 0 - r ≤ x 0)]
      · rw [min_eq_left h1.le]
        rcases le_or_gt a (x 0 - r) with h2 | h2
        · rw [max_eq_right h2]; linarith [hx.2]
        · rw [max_eq_left h2.le]; linarith
    exact (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (hlen.trans (le_max_right _ _)) hba.le)

private lemma continuous_unifIntervalMeasure_real_closedBall {a b : ℝ} (hab : a < b)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Continuous (fun r ↦ (unifIntervalMeasure a b hab).real (Metric.closedBall x r)) := by
  simp_rw [unifIntervalMeasure_real_closedBall hab]
  exact continuous_const.mul (continuous_const.max
    ((continuous_const.min (continuous_const.add continuous_id)).sub
      (continuous_const.max (continuous_const.sub continuous_id))))

private lemma closedBall_nnRadius_eq_of_continuous {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] {p : ℝ}
    (hp1 : p < 1) (x : EuclideanSpace ℝ (Fin d))
    (h0 : P.real (Metric.closedBall x 0) < p)
    (hcont : Continuous (fun r ↦ P.real (Metric.closedBall x r))) :
    P.real (Metric.closedBall x (nnRadius P p x)) = p := by
  refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (le_measureReal_closedBall_nnRadius hp1 x)
  have hr_pos : 0 < nnRadius P p x := lt_of_measureReal_lt_nnRadius hp1 le_rfl h0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.tendsto.eventually (lt_mem_nhds hgt))
  let r := max (nnRadius P p x / 2) (nnRadius P p x - δ / 2)
  have hr0 : 0 ≤ r := le_max_of_le_left (by positivity)
  have hr_lt : r < nnRadius P p x := max_lt (by linarith) (by linarith)
  have hdist : dist r (nnRadius P p x) < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt), neg_sub]
    linarith [le_max_right (nnRadius P p x / 2) (nnRadius P p x - δ / 2)]
  exact hr_lt.not_ge (nnRadius_le_of_le_measureReal hr0 (hball hdist).le)

private lemma unifIntervalMeasure_real_eq_one_iff {a b : ℝ} (hab : a < b)
    (x : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    (unifIntervalMeasure a b hab).real (Metric.closedBall x r) = 1 ↔
      max (b - x 0) (x 0 - a) ≤ r := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [unifIntervalMeasure_real_closedBall hab, inv_mul_eq_div, div_eq_one_iff_eq hba.ne',
    max_le_iff]
  constructor
  · intro h
    have h1 : b - a ≤ min b (x 0 + r) - max a (x 0 - r) := by
      rcases le_or_gt 0 (min b (x 0 + r) - max a (x 0 - r)) with h0 | h0
      · rw [max_eq_right h0] at h; exact h.ge
      · rw [max_eq_left h0.le] at h; linarith
    exact ⟨by linarith [min_le_right b (x 0 + r), le_max_left a (x 0 - r)],
      by linarith [min_le_left b (x 0 + r), le_max_right a (x 0 - r)]⟩
  · rintro ⟨h1, h2⟩
    rw [min_eq_left (by linarith : b ≤ x 0 + r), max_eq_left (by linarith : x 0 - r ≤ a),
      max_eq_right hba.le]

private lemma unifIntervalMeasure_sub_ge {a b : ℝ} (hab : a < b) (x : EuclideanSpace ℝ (Fin 1))
    {r₁ r₂ : ℝ} (hr₁₂ : r₁ ≤ r₂)
    (hpos : 0 < (unifIntervalMeasure a b hab).real (Metric.closedBall x r₁))
    (hsat : r₂ ≤ max (b - x 0) (x 0 - a)) :
    (r₂ - r₁) / (b - a) ≤
      (unifIntervalMeasure a b hab).real (Metric.closedBall x r₂) -
        (unifIntervalMeasure a b hab).real (Metric.closedBall x r₁) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  simp only [unifIntervalMeasure_real_closedBall hab] at hpos ⊢
  have h1 : 0 < min b (x 0 + r₁) - max a (x 0 - r₁) := by
    by_contra hle
    rw [max_eq_left (not_lt.mp hle), mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have h2 : 0 ≤ min b (x 0 + r₂) - max a (x 0 - r₂) := by
    have : max a (x 0 - r₂) ≤ max a (x 0 - r₁) := max_le_max le_rfl (by linarith)
    have : min b (x 0 + r₁) ≤ min b (x 0 + r₂) := min_le_min le_rfl (by linarith)
    linarith
  rw [max_eq_right h1.le, max_eq_right h2, inv_mul_eq_div, inv_mul_eq_div, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ hba.le
  rcases le_total (x 0 - a) (b - x 0) with hmax | hmax
  · rw [max_eq_left hmax] at hsat
    rw [min_eq_right (by linarith : x 0 + r₂ ≤ b), min_eq_right (by linarith : x 0 + r₁ ≤ b)]
    linarith [max_le_max (le_refl a) (by linarith : x 0 - r₂ ≤ x 0 - r₁)]
  · rw [max_eq_right hmax] at hsat
    rw [max_eq_right (by linarith : a ≤ x 0 - r₂), max_eq_right (by linarith : a ≤ x 0 - r₁)]
    linarith [min_le_min (le_refl b) (by linarith : x 0 + r₁ ≤ x 0 + r₂)]

private lemma unifIntervalMeasure_sub_le_two {a b : ℝ} (hab : a < b) (x : EuclideanSpace ℝ (Fin 1))
    {r₁ r₂ : ℝ} (hr₁₂ : r₁ ≤ r₂) :
    (unifIntervalMeasure a b hab).real (Metric.closedBall x r₂) -
        (unifIntervalMeasure a b hab).real (Metric.closedBall x r₁) ≤ 2 * (r₂ - r₁) / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [unifIntervalMeasure_real_closedBall hab, unifIntervalMeasure_real_closedBall hab,
    inv_mul_eq_div, inv_mul_eq_div, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ hba.le
  have hmin : min b (x 0 + r₂) ≤ min b (x 0 + r₁) + (r₂ - r₁) := by
    rcases le_total (x 0 + r₁) b with h1 | h1
    · exact (min_le_right _ _).trans (by rw [min_eq_right h1]; linarith)
    · exact (min_le_left _ _).trans (by rw [min_eq_left h1]; linarith)
  have hmax : max a (x 0 - r₁) - (r₂ - r₁) ≤ max a (x 0 - r₂) := by
    rcases le_total a (x 0 - r₂) with h2 | h2
    · exact (by rw [max_eq_right (by linarith : a ≤ x 0 - r₁)]; linarith :
        max a (x 0 - r₁) - (r₂ - r₁) ≤ x 0 - r₂).trans (le_max_right _ _)
    · rw [max_eq_left h2]
      linarith [max_le (by linarith : a ≤ a + (r₂ - r₁)) (by linarith : x 0 - r₁ ≤ a + (r₂ - r₁))]
  have hdiff : min b (x 0 + r₂) - max a (x 0 - r₂) ≤
      max 0 (min b (x 0 + r₁) - max a (x 0 - r₁)) + 2 * (r₂ - r₁) := by
    linarith [le_max_right 0 (min b (x 0 + r₁) - max a (x 0 - r₁))]
  have h0 : (0 : ℝ) ≤ max 0 (min b (x 0 + r₁) - max a (x 0 - r₁)) + 2 * (r₂ - r₁) := by
    linarith [le_max_left 0 (min b (x 0 + r₁) - max a (x 0 - r₁))]
  linarith [max_le h0 hdiff]

private lemma unif_std_pair_properties :
    let P₀ := unifIntervalMeasure (-1) 1 (by norm_num)
    let P₁ := unifIntervalMeasure 11 12 (by norm_num)
    IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      AssumptionA0 P₀ P₁ ∧ AssumptionA2 P₀ 1 (fun _ ↦ 1 / 2) ∧
      supportDist P₀.support P₁.support = 10 := by
  intro P₀ P₁
  have hP₀ : IsProbabilityMeasure P₀ := isProbabilityMeasure_unifIntervalMeasure (by norm_num)
  have hP₁ : IsProbabilityMeasure P₁ := isProbabilityMeasure_unifIntervalMeasure (by norm_num)
  have hS₀ : P₀.support = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1) 1} :=
    support_unifIntervalMeasure (by norm_num)
  have hS₁ : P₁.support = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 11 12} :=
    support_unifIntervalMeasure (by norm_num)
  have hA0 : AssumptionA0 P₀ P₁ := by
    rw [assumptionA0_def]
    refine ⟨isCompact_support_unifIntervalMeasure (by norm_num), ?_⟩
    rw [hS₀, hS₁, Set.disjoint_left]
    intro x hx0 hx1
    change x 0 ∈ Set.Icc (-1) 1 at hx0
    change x 0 ∈ Set.Icc 11 12 at hx1
    linarith [hx0.2, hx1.1]
  have hA2 : AssumptionA2 P₀ 1 (fun _ ↦ 1 / 2) := by
    have h := unifIntervalMeasure_assumptionA2 (a := -1) (b := 1) (by norm_num)
    rwa [show ((1 : ℝ) - (-1))⁻¹ = 1 / 2 by norm_num] at h
  have heta : supportDist P₀.support P₁.support = 10 := by
    rw [hS₀, hS₁]
    refine le_antisymm ?_ ?_
    · have hm0 : toE1 1 ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1) 1} := by
        simp [toE1_apply]
      have hm1 : toE1 11 ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 11 12} := by
        simp [toE1_apply]; norm_num
      refine (supportDist_le_dist hm0 hm1).trans_eq ?_
      rw [dist_e1, toE1_apply, toE1_apply]; norm_num
    · rw [supportDist_def]
      refine le_csInf ⟨dist (toE1 1) (toE1 11), ⟨toE1 1, toE1 11⟩,
        ⟨by simp [toE1_apply], by simp [toE1_apply]; norm_num⟩, rfl⟩ ?_
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      dsimp only; rw [dist_e1]
      change x 0 ∈ Set.Icc (-1) 1 at hx
      change y 0 ∈ Set.Icc 11 12 at hy
      exact (show 10 ≤ y 0 - x 0 by linarith [hx.2, hy.1]).trans
        ((le_abs_self (y 0 - x 0)).trans (by rw [abs_sub_comm]))
  exact ⟨hP₀, hP₁, hA0, hA2, heta⟩

/-- **Joint Non-Vacuity Witness (Huber Mixture with Positive Contamination)**:
for `P₀ = unifIntervalMeasure (-1) 1`, `P₁ = unifIntervalMeasure 11 12`, `ε = 1 / 100 > 0`,
`P = (1 - ε) P₀ + ε P₁`, `m = 1 / 2`, `q = 2`, `b = 1`, `a = fun _ ↦ 1 / 2`, and `h = 1 / 2`:
`IsHuberMixture`, `AssumptionA0`, `AssumptionA1 P (1 / 2) 3 (1 / 4)`, `AssumptionA2`,
`sharpThresholdG0 (1 / 100) (1 / 2) 1 2 10 (1 / 2) < 1 / 2`, `(safetyZone ...).Nonempty`, and
`sSup (distanceToMeasure P (1 / 2) 2 '' safetyZone ...) + 1 / 2 < sInf (... '' P₁.support)`
all hold jointly. -/
theorem exists_nontrivial_anomaly_separation_witness :
    ∃ (P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin 1))) (a : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P ∧
      IsHuberMixture P P₀ P₁ (1 / 100) ∧
      AssumptionA0 P₀ P₁ ∧
      AssumptionA1 P (1 / 2) 3 (1 / 4) ∧
      AssumptionA2 P₀ 1 a ∧
      supportDist P₀.support P₁.support = 10 ∧
      sharpThresholdG0 (1 / 100) (1 / 2) 1 2 10 (1 / 2) < 1 / 2 ∧
      (safetyZone P₀.support a (sharpThresholdG0 (1 / 100) (1 / 2) 1 2 10 (1 / 2))).Nonempty ∧
      sSup (distanceToMeasure P (1 / 2) 2 ''
          safetyZone P₀.support a (sharpThresholdG0 (1 / 100) (1 / 2) 1 2 10 (1 / 2))) + 1 / 2 <
        sInf (distanceToMeasure P (1 / 2) 2 '' P₁.support) := by
  obtain ⟨hP₀, hP₁, hA0, hA2, heta⟩ := unif_std_pair_properties
  let P₀ := unifIntervalMeasure (-1) 1 (by norm_num)
  let P₁ := unifIntervalMeasure 11 12 (by norm_num)
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ENNReal.ofReal (1 - 1 / 100) • P₀ + ENNReal.ofReal (1 / 100) • P₁
  have hmix : IsHuberMixture P P₀ P₁ (1 / 100) := by
    rw [isHuberMixture_def]; exact ⟨by norm_num, by norm_num, rfl⟩
  have hP : IsProbabilityMeasure P := hmix.isProbabilityMeasure
  have hP_eval : ∀ x r, P.real (Metric.closedBall x r) =
      (99 / 100 : ℝ) * P₀.real (Metric.closedBall x r) +
        (1 / 100 : ℝ) * P₁.real (Metric.closedBall x r) := fun x r ↦ by
    rw [hmix.real_apply]; norm_num
  have hcont : ∀ x, Continuous (fun r ↦ P.real (Metric.closedBall x r)) := fun x ↦ by
    simp_rw [hP_eval x]
    have hc0 := continuous_unifIntervalMeasure_real_closedBall (a := -1) (b := 1) (by norm_num) x
    have hc1 := continuous_unifIntervalMeasure_real_closedBall (a := 11) (b := 12) (by norm_num) x
    exact (continuous_const.mul hc0).add (continuous_const.mul hc1)
  have h0 : ∀ x, P.real (Metric.closedBall x 0) = 0 := fun x ↦ by
    rw [hP_eval, unifIntervalMeasure_real_closedBall (by norm_num),
      unifIntervalMeasure_real_closedBall (by norm_num)]
    have hm0 : min 1 (x 0 + 0) - max (-1) (x 0 - 0) ≤ 0 := by
      linarith [min_le_right (1 : ℝ) (x 0 + 0), le_max_right (-1 : ℝ) (x 0 - 0)]
    have hm1 : min 12 (x 0 + 0) - max 11 (x 0 - 0) ≤ 0 := by
      linarith [min_le_right (12 : ℝ) (x 0 + 0), le_max_right (11 : ℝ) (x 0 - 0)]
    rw [max_eq_left hm0, max_eq_left hm1]; norm_num
  have hmass : ∀ x, P.real (Metric.closedBall x (nnRadius P (1 / 2) x)) = 1 / 2 := fun x ↦
    closedBall_nnRadius_eq_of_continuous (by norm_num) x (by rw [h0 x]; norm_num) (hcont x)
  have hpert : ∀ (x : EuclideanSpace ℝ (Fin 1)) ⦃ε : ℝ⦄, 0 < ε → ε < 1 / 4 → ∀ η : ℝ,
      |P.real (Metric.closedBall x (nnRadius P (1 / 2) x + η)) -
          P.real (Metric.closedBall x (nnRadius P (1 / 2) x))| ≤ ε →
        |η| < 3 * ε := by
    intro x ε hε0 hε_lt η hη
    let r₀ : ℝ := nnRadius P (1 / 2) x
    have hm_r₀ : P.real (Metric.closedBall x r₀) = 1 / 2 := hmass x
    have hP_lo : 1 / 4 < P.real (Metric.closedBall x (r₀ + η)) := by
      have := (abs_le.mp hη).1; linarith
    have hP_hi : P.real (Metric.closedBall x (r₀ + η)) < 3 / 4 := by
      have := (abs_le.mp hη).2; linarith
    have hP₀_pos_r₀ : 0 < P₀.real (Metric.closedBall x r₀) := by
      rw [hP_eval] at hm_r₀; linarith [measureReal_le_one (μ := P₁) (s := Metric.closedBall x r₀)]
    have hP₀_pos_η : 0 < P₀.real (Metric.closedBall x (r₀ + η)) := by
      rw [hP_eval] at hP_lo
      linarith [measureReal_le_one (μ := P₁) (s := Metric.closedBall x (r₀ + η))]
    have hP₀_lt_r₀ : P₀.real (Metric.closedBall x r₀) < 1 := by
      rw [hP_eval] at hm_r₀; linarith [measureReal_nonneg (μ := P₁) (s := Metric.closedBall x r₀)]
    have hP₀_lt_η : P₀.real (Metric.closedBall x (r₀ + η)) < 1 := by
      rw [hP_eval] at hP_hi
      linarith [measureReal_nonneg (μ := P₁) (s := Metric.closedBall x (r₀ + η))]
    rcases le_or_gt 0 η with hη_nn | hη_neg
    · have hsat : r₀ + η ≤ max (1 - x 0) (x 0 - (-1)) := by
        by_contra hlt
        linarith [(unifIntervalMeasure_real_eq_one_iff (a := -1) (b := 1) (by norm_num) x
          (r₀ + η)).mpr (not_le.mp hlt).le]
      have h0_ge := unifIntervalMeasure_sub_ge (a := -1) (b := 1) (by norm_num) x
        (by linarith : r₀ ≤ r₀ + η) hP₀_pos_r₀ hsat
      have h1_mono : P₁.real (Metric.closedBall x r₀) ≤ P₁.real (Metric.closedBall x (r₀ + η)) :=
        measureReal_mono (Metric.closedBall_subset_closedBall (by linarith))
      have hdiff_ge : (99 / 200 : ℝ) * η ≤
          P.real (Metric.closedBall x (r₀ + η)) - P.real (Metric.closedBall x r₀) := by
        rw [hP_eval, hP_eval]
        nlinarith
      rw [abs_of_nonneg hη_nn]; linarith [(abs_le.mp hη).2]
    · have hsat : r₀ ≤ max (1 - x 0) (x 0 - (-1)) := by
        by_contra hlt
        linarith [(unifIntervalMeasure_real_eq_one_iff (a := -1) (b := 1) (by norm_num) x
          r₀).mpr (not_le.mp hlt).le]
      have h0_ge := unifIntervalMeasure_sub_ge (a := -1) (b := 1) (by norm_num) x
        (by linarith : r₀ + η ≤ r₀) hP₀_pos_η hsat
      have h1_mono : P₁.real (Metric.closedBall x (r₀ + η)) ≤ P₁.real (Metric.closedBall x r₀) :=
        measureReal_mono (Metric.closedBall_subset_closedBall (by linarith))
      have hdiff_ge : (99 / 200 : ℝ) * (-η) ≤
          P.real (Metric.closedBall x r₀) - P.real (Metric.closedBall x (r₀ + η)) := by
        rw [hP_eval, hP_eval]
        nlinarith
      rw [abs_of_neg hη_neg]; linarith [(abs_le.mp hη).1]
  have hA1 : AssumptionA1 P (1 / 2) 3 (1 / 4) := by
    rw [assumptionA1_def]; exact ⟨by norm_num, by norm_num, hmass, hpert⟩
  have hg₀_lt : sharpThresholdG0 (1 / 100) (1 / 2) 1 2 10 (1 / 2) < 1 / 2 := by
    rw [sharpThresholdG0_def]
    simp only [ENNReal.ofNat_ne_top, ↓reduceIte, ENNReal.toReal_ofNat]
    have hsqrt2 : (7 / 5 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt3 : (1 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hmul49 : ((1 / 2 - 1 / 100) / (1 / 2) : ℝ) ^ (1 / 2 : ℝ) * 10 = 7 * √2 := by
      have hdiv : ((1 / 2 - 1 / 100) / (1 / 2) : ℝ) = (7 / 5 : ℝ) ^ 2 / 2 := by norm_num
      rw [hdiv, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
      have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hsq2]; linarith [hsq2]
    have hinner_gt : (9 : ℝ) <
        ((1 + 2 : ℝ) / 1) ^ (1 / 2 : ℝ) *
          (((1 / 2 - 1 / 100) / (1 / 2) : ℝ) ^ (1 / 2 : ℝ) * 10 - 1 / 2) := by
      rw [hmul49, show (1 + 2 : ℝ) / 1 = 3 by norm_num, ← Real.sqrt_eq_rpow]; nlinarith
    have hpow_lt : (((1 + 2 : ℝ) / 1) ^ (1 / 2 : ℝ) *
        (((1 / 2 - 1 / 100) / (1 / 2) : ℝ) ^ (1 / 2 : ℝ) * 10 - 1 / 2)) ^ (-1 : ℝ) < 1 / 9 := by
      rw [Real.rpow_neg_one]
      exact (inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    nlinarith
  have hhh_lt : (1 / 2 : ℝ) < ((1 / 2 - 1 / 100) / (1 / 2) : ℝ) ^ (1 / (2 : ℝ≥0∞).toReal) * 10 := by
    simp only [ENNReal.toReal_ofNat]
    have hrpow : (1 / 2 : ℝ) ≤ ((1 / 2 - 1 / 100) / (1 / 2) : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt' (by norm_num)]; norm_num
    nlinarith
  have hzone : safetyZone P₀.support (fun _ ↦ 1 / 2)
      (sharpThresholdG0 (1 / 100) (1 / 2) 1 2 10 (1 / 2)) = P₀.support := by
    ext x; simp only [mem_safetyZone_iff, and_iff_left_iff_imp]; intro _; exact hg₀_lt
  have hsub_le : P₀.support ⊆ safetyZoneLe P₀.support (fun _ ↦ 1 / 2) (1 / 2) := fun x hx ↦
    mem_safetyZoneLe_iff.mpr ⟨hx, le_rfl⟩
  have hzone_ne :
      (safetyZone P₀.support (fun _ ↦ 1 / 2)
        (sharpThresholdG0 (1 / 100) (1 / 2) 1 2 10 (1 / 2))).Nonempty := by
    rw [hzone]; exact nonempty_support_unifIntervalMeasure (a := -1) (b := 1) (by norm_num)
  have hsep : sSup (distanceToMeasure P (1 / 2) 2 ''
      safetyZone P₀.support (fun _ ↦ 1 / 2)
        (sharpThresholdG0 (1 / 100) (1 / 2) 1 2 10 (1 / 2))) + 1 / 2 <
      sInf (distanceToMeasure P (1 / 2) 2 '' P₁.support) := by
    rw [hzone]
    exact prop_anomaly_separation_sup_inf (ε := 1 / 100) (m := 1 / 2) (b := 1) (h := 1 / 2)
      (g₁ := 1 / 2) (q := 2) hmix hA2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by dsimp only; rw [heta]; simpa only [ENNReal.ofNat_ne_top, ↓reduceIte] using hhh_lt)
      (by rw [heta]; exact hg₀_lt) hsub_le
      (nonempty_support_unifIntervalMeasure (a := -1) (b := 1) (by norm_num))
  exact ⟨P, P₀, P₁, fun _ ↦ 1 / 2, hP₀, hP₁, hP, hmix, hA0, hA1, hA2, heta, hg₀_lt,
    hzone_ne, hsep⟩

/-- **Joint End-to-End Pipeline Witness (`n = 10000`, `δ = 1 / 2`)**:
for `P₀ = unifIntervalMeasure (-1) 1`, `P₁ = unifIntervalMeasure 11 12`, `ε = 0`, `P = P₀`,
`m = 1 / 2`, `q = 2`, `b = 1`, `a = fun _ ↦ 1 / 2`, `C = 3`, `ε₀ = 1 / 4`, `δ = 1 / 2`, and
`n = 10000`, `AssumptionA1Uniform P (1 / 2) 3 (1 / 4)` holds via
`assumptionA1Uniform_of_lower_slope`, the finite-sample deviation and separation threshold
conditions (`betaN`, `alphaN`, `sharpThresholdG0 < 1 / 2`) hold jointly, and population
separation alongside both uniform and sample-point empirical DTM separation hold simultaneously. -/
theorem exists_nontrivial_end_to_end_pipeline_witness :
    ∃ (P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin 1))) (a : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P ∧
      IsHuberMixture P P₀ P₁ 0 ∧
      AssumptionA0 P₀ P₁ ∧
      AssumptionA1Uniform P (1 / 2) 3 (1 / 4) ∧
      AssumptionA2 P₀ 1 a ∧
      supportDist P₀.support P₁.support = 10 ∧
      betaN 1 10000 (1 / 2) ^ 2 + betaN 1 10000 (1 / 2) * √(1 / 2) < 1 / 4 ∧
      (1 / 2 : ℝ) + betaN 1 10000 (1 / 2) ^ 2 + betaN 1 10000 (1 / 2) * √(1 / 2) < 1 ∧
      alphaN 10000 (1 / 2) ^ 2 + alphaN 10000 (1 / 2) * √(1 / 2) < 1 / 4 ∧
      let hBeta : ℝ := 2 * 3 * betaN 1 10000 (1 / 2) * (betaN 1 10000 (1 / 2) + √(1 / 2))
      let hAlpha : ℝ := 2 * 3 * alphaN 10000 (1 / 2) * (alphaN 10000 (1 / 2) + √(1 / 2))
      let gBeta : ℝ := sharpThresholdG0 0 (1 / 2) 1 2 10 hBeta
      let gAlpha : ℝ := sharpThresholdG0 0 (1 / 2) 1 2 10 hAlpha
      gBeta < 1 / 2 ∧
      gAlpha < 1 / 2 ∧
      safetyZone P₀.support a gBeta = P₀.support ∧
      safetyZone P₀.support a gAlpha = P₀.support ∧
      sSup (distanceToMeasure P (1 / 2) 2 '' P₀.support) + hBeta <
        sInf (distanceToMeasure P (1 / 2) 2 '' P₁.support) ∧
      (1 - (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin 10000 ↦ P).real
        {X : Fin 10000 → EuclideanSpace ℝ (Fin 1) |
          (∀ x ∈ safetyZone P₀.support a gBeta, ∀ y ∈ P₁.support,
            empDtm X (1 / 2) 2 x < empDtm X (1 / 2) 2 y) ∧
          (∀ {g₁ : ℝ} {A : Set (EuclideanSpace ℝ (Fin 1))},
            gBeta < g₁ → A ⊆ safetyZoneLe P₀.support a g₁ → A.Nonempty →
              sSup (empDtm X (1 / 2) 2 '' A) < sInf (empDtm X (1 / 2) 2 '' P₁.support))}) ∧
      (1 - (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin 10000 ↦ P).real
        {X : Fin 10000 → EuclideanSpace ℝ (Fin 1) |
          (∀ i j : Fin 10000, X i ∈ safetyZone P₀.support a gAlpha → X j ∈ P₁.support →
            empDtm X (1 / 2) 2 (X i) < empDtm X (1 / 2) 2 (X j)) ∧
          (let _ := Classical.propDecidable
           let S₀Idx : Finset (Fin 10000) :=
             Finset.univ.filter fun i ↦ X i ∈ safetyZone P₀.support a gAlpha
           let S₁Idx : Finset (Fin 10000) := Finset.univ.filter fun j ↦ X j ∈ P₁.support
           ∀ (h₀ : S₀Idx.Nonempty) (h₁ : S₁Idx.Nonempty),
             S₀Idx.sup' h₀ (fun i ↦ empDtm X (1 / 2) 2 (X i)) <
               S₁Idx.inf' h₁ (fun j ↦ empDtm X (1 / 2) 2 (X j)))}) := by
  obtain ⟨hP₀, hP₁, hA0, hA2, heta⟩ := unif_std_pair_properties
  let P₀ := unifIntervalMeasure (-1) 1 (by norm_num)
  let P₁ := unifIntervalMeasure 11 12 (by norm_num)
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ENNReal.ofReal (1 - 0) • P₀ + ENNReal.ofReal 0 • P₁
  let a : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1 / 2
  have hmix : IsHuberMixture P P₀ P₁ 0 := by
    rw [isHuberMixture_def]; exact ⟨le_rfl, zero_lt_one, rfl⟩
  have hP_eq : P = P₀ := by simp [P]
  have hP : IsProbabilityMeasure P := hmix.isProbabilityMeasure
  have hmass : ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ x : EuclideanSpace ℝ (Fin 1),
      P.real (Metric.closedBall x (nnRadius P p x)) = p := fun p hp x ↦ by
    rw [hP_eq]
    refine closedBall_nnRadius_eq_of_continuous (p := p) (lt_of_le_of_lt hp.2 (by norm_num)) x ?_
      (continuous_unifIntervalMeasure_real_closedBall (by norm_num) x)
    rw [unifIntervalMeasure_real_closedBall (by norm_num)]
    have hm0 : min 1 (x 0 + 0) - max (-1) (x 0 - 0) ≤ 0 := by
      linarith [min_le_right (1 : ℝ) (x 0 + 0), le_max_right (-1 : ℝ) (x 0 - 0)]
    rw [max_eq_left hm0, mul_zero]; exact hp.1
  have hslope : ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ (x : EuclideanSpace ℝ (Fin 1)) (η : ℝ),
      |η| ≤ 1 / 2 →
      0 < P.real (Metric.closedBall x (nnRadius P p x + η)) →
      (1 / 2 : ℝ) * |η| ≤
        |P.real (Metric.closedBall x (nnRadius P p x + η)) -
          P.real (Metric.closedBall x (nnRadius P p x))| := by
    intro p hp x η hη hpos
    rw [hP_eq] at hpos ⊢
    let r₀ : ℝ := nnRadius P₀ p x
    let M : ℝ := max (1 - x 0) (x 0 - (-1))
    have hm_r₀ : P₀.real (Metric.closedBall x r₀) = p := by simpa [hP_eq] using hmass p hp x
    have hM_eq : P₀.real (Metric.closedBall x M) = 1 :=
      (unifIntervalMeasure_real_eq_one_iff (a := -1) (b := 1) (by norm_num) x M).mpr le_rfl
    have hr₀_lt_M : r₀ < M := by
      by_contra hle
      have := (unifIntervalMeasure_real_eq_one_iff (a := -1) (b := 1) (by norm_num) x r₀).mpr
        (not_lt.mp hle)
      linarith [hp.2]
    have hlip := unifIntervalMeasure_sub_le_two (a := -1) (b := 1) (by norm_num) x hr₀_lt_M.le
    have hr₀_gap : 1 / 2 ≤ M - r₀ := by rw [hM_eq, hm_r₀] at hlip; linarith [hp.2]
    have hP₀_pos_r₀ : 0 < P₀.real (Metric.closedBall x r₀) := by linarith [hp.1]
    rcases le_or_gt 0 η with hη_nn | hη_neg
    · have hsat : r₀ + η ≤ M := by linarith [(abs_le.mp hη).2]
      have hge := unifIntervalMeasure_sub_ge (a := -1) (b := 1) (by norm_num) x
        (by linarith : r₀ ≤ r₀ + η) hP₀_pos_r₀ hsat
      rw [abs_of_nonneg hη_nn, abs_of_nonneg (sub_nonneg.mpr
        (measureReal_mono (Metric.closedBall_subset_closedBall (by linarith))))]
      linarith
    · have hge := unifIntervalMeasure_sub_ge (a := -1) (b := 1) (by norm_num) x
        (by linarith : r₀ + η ≤ r₀) hpos hr₀_lt_M.le
      rw [abs_of_neg hη_neg, abs_of_nonpos (sub_nonpos.mpr
        (measureReal_mono (Metric.closedBall_subset_closedBall (by linarith)))), neg_sub]
      linarith
  have hA1Unif : AssumptionA1Uniform P (1 / 2) 3 (1 / 4) := by
    have h := assumptionA1Uniform_of_lower_slope P (m := 1 / 2) (C := 3) (c := 1 / 2) (δ₀ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmass hslope
    rwa [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at h
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hlog_pow : ∀ (k : ℕ) {v : ℝ}, 0 < v → v < (2.7182818283 : ℝ) ^ k → Real.log v < k :=
    fun k v hv0 hvk ↦ (Real.log_lt_iff_lt_exp hv0).mpr <| hvk.trans_le <| by
      simpa only [← Real.exp_nat_mul, mul_one] using
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he_gt.le k
  have hlog20000 : Real.log 20000 < 10 := hlog_pow 10 (by norm_num) (by norm_num)
  have hlog16 : Real.log 16 < 3 := hlog_pow 3 (by norm_num) (by norm_num)
  have hlog160000 : Real.log 160000 < 12 := hlog_pow 12 (by norm_num) (by norm_num)
  have hbeta_lt : betaN 1 10000 (1 / 2) < 1 / 10 := by
    rw [betaN_def]
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have heq1 : (2 * ((10000 : ℕ) : ℝ)) = 20000 := by norm_num
    have heq2 : (8 / (1 / 2 : ℝ)) = 16 := by norm_num
    rw [heq1, heq2]; norm_num at *; linarith
  have halpha_lt : alphaN 10000 (1 / 2) < 1 / 10 := by
    rw [alphaN_def]
    have hlog19998 : Real.log (2 * (((10000 : ℕ) : ℝ) - 1)) < 10 :=
      (Real.log_le_log (by norm_num) (by norm_num : 2 * (((10000 : ℕ) : ℝ) - 1) ≤ 20000)).trans_lt
        hlog20000
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have heq : 8 * ((10000 : ℕ) : ℝ) / (1 / 2 : ℝ) = 160000 := by norm_num
    rw [heq]; norm_num at *; linarith
  have hbeta_nn : 0 ≤ betaN 1 10000 (1 / 2) := betaN_nonneg _ _ _
  have halpha_nn : 0 ≤ alphaN 10000 (1 / 2) := alphaN_nonneg _ _
  have hsqrt_half_le : √(1 / 2 : ℝ) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hbeta_eps0 : betaN 1 10000 (1 / 2) ^ 2 + betaN 1 10000 (1 / 2) * √(1 / 2) < 1 / 4 := by
    nlinarith
  have hbeta_add : (1 / 2 : ℝ) + betaN 1 10000 (1 / 2) ^ 2 +
      betaN 1 10000 (1 / 2) * √(1 / 2) < 1 := by nlinarith
  have halpha_eps0 : alphaN 10000 (1 / 2) ^ 2 + alphaN 10000 (1 / 2) * √(1 / 2) < 1 / 4 := by
    nlinarith
  let hBeta : ℝ := 2 * 3 * betaN 1 10000 (1 / 2) * (betaN 1 10000 (1 / 2) + √(1 / 2))
  let hAlpha : ℝ := 2 * 3 * alphaN 10000 (1 / 2) * (alphaN 10000 (1 / 2) + √(1 / 2))
  have hhBeta_lt1 : hBeta < 1 := by dsimp [hBeta]; nlinarith
  have hhAlpha_lt1 : hAlpha < 1 := by dsimp [hAlpha]; nlinarith
  have hh_sep : ∀ {h' : ℝ}, h' < 1 →
      h' < ((1 / 2 - 0) / (1 / 2) : ℝ) ^ (1 / (2 : ℝ≥0∞).toReal) *
        supportDist P₀.support P₁.support := fun {h'} hh' ↦ by
    rw [heta]; simp only [ENNReal.toReal_ofNat]; norm_num; linarith
  have hg_lt : ∀ {h' : ℝ}, h' < 1 → sharpThresholdG0 0 (1 / 2) 1 2 10 h' < 1 / 2 :=
    fun {h'} hh' ↦ by
      rw [sharpThresholdG0_def]
      simp only [ENNReal.ofNat_ne_top, ↓reduceIte, ENNReal.toReal_ofNat, sub_zero, div_self
        (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.one_rpow, one_mul, div_one]
      have hsqrt3 : (1 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hinner : (9 : ℝ) < ((1 + 2 : ℝ) / 1) ^ (1 / 2 : ℝ) * (10 - h') := by
        rw [show (1 + 2 : ℝ) / 1 = 3 by norm_num, ← Real.sqrt_eq_rpow]; nlinarith
      have hinv : (((1 + 2 : ℝ) / 1) ^ (1 / 2 : ℝ) * (10 - h')) ^ (-1 : ℝ) < 1 / 9 := by
        rw [Real.rpow_neg_one]; exact (inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
      nlinarith
  have hgBeta_lt : sharpThresholdG0 0 (1 / 2) 1 2 10 hBeta < 1 / 2 := hg_lt hhBeta_lt1
  have hgAlpha_lt : sharpThresholdG0 0 (1 / 2) 1 2 10 hAlpha < 1 / 2 := hg_lt hhAlpha_lt1
  have hzone_beta : safetyZone P₀.support a
      (sharpThresholdG0 0 (1 / 2) 1 2 10 hBeta) = P₀.support := by
    ext x; simp only [mem_safetyZone_iff, and_iff_left_iff_imp]; intro _; exact hgBeta_lt
  have hzone_alpha : safetyZone P₀.support a
      (sharpThresholdG0 0 (1 / 2) 1 2 10 hAlpha) = P₀.support := by
    ext x; simp only [mem_safetyZone_iff, and_iff_left_iff_imp]; intro _; exact hgAlpha_lt
  have hsub_le : P₀.support ⊆ safetyZoneLe P₀.support a (1 / 2) := fun x hx ↦
    mem_safetyZoneLe_iff.mpr ⟨hx, le_rfl⟩
  have hpop_sep := prop_anomaly_separation_sup_inf (ε := 0) (m := 1 / 2) (b := 1) (h := hBeta)
    (g₁ := 1 / 2) (q := 2) hmix hA2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; simpa only [ENNReal.ofNat_ne_top, ↓reduceIte] using hh_sep hhBeta_lt1)
    (by rw [heta]; exact hgBeta_lt) hsub_le
    (nonempty_support_unifIntervalMeasure (a := -1) (b := 1) (by norm_num))
  have hcor_unif := cor_uniform_anomaly_separation (d := 1) (n := 10000) (by decide) P P₀ P₁
    (ε := 0) (m := 1 / 2) (b := 1) (C := 3) (ε₀ := 1 / 4) (δ := 1 / 2) (q := 2)
    hmix hA2 hA1Unif (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hbeta_eps0 hbeta_add
    (by dsimp only; simpa only [ENNReal.ofNat_ne_top, ↓reduceIte] using hh_sep hhBeta_lt1)
  have hcor_samp := cor_sample_anomaly_separation (d := 1) (n := 10000) (by decide) P P₀ P₁
    (ε := 0) (m := 1 / 2) (b := 1) (C := 3) (ε₀ := 1 / 4) (δ := 1 / 2) (q := 2)
    hmix hA2 hA1Unif.to_ae (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) halpha_eps0
    (by dsimp only; simpa only [ENNReal.ofNat_ne_top, ↓reduceIte] using hh_sep hhAlpha_lt1)
  refine ⟨P, P₀, P₁, a, hP₀, hP₁, hP, hmix, hA0, hA1Unif, hA2, heta, hbeta_eps0, hbeta_add,
    halpha_eps0, hgBeta_lt, hgAlpha_lt, hzone_beta, hzone_alpha, hpop_sep, ?_, ?_⟩
  · rw [← heta]; exact hcor_unif
  · rw [← heta]; exact hcor_samp

end NonVacuityWitnesses

end Papers.arxiv_1907_03813

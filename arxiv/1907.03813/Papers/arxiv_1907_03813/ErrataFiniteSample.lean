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

public import Papers.arxiv_1907_03813.AnomalySeparation

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite-Sample Counterexamples for Theorem 3.3 and Corollary 3.6.1 (`arXiv:1907.03813v1`)

Formal disproofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for the
finite-sample statement discrepancies in Theorem 3.3 (`main.tex:270–275`) and
Corollary 3.6.1 (`main.tex:356–365`) of Gu, Akoglu, and Rinaldo (*Statistical Analysis of Nearest
Neighbor Methods for Anomaly Detection*, `arXiv:1907.03813v1`).

## Main declarations

- `Papers.arxiv_1907_03813.erratum_thm33_omits_small_beta_bound`
- `Papers.arxiv_1907_03813.erratum_cor361_sample_literal`

## Source correspondence

From `main.tex` (`arXiv:1907.03813v1`):
- Section 3.2, Theorem 3.3 (`main.tex:270–275`):
  `erratum_thm33_omits_small_beta_bound`.
- Section 3.3, Corollary 3.6.1 (`main.tex:356–365`):
  `erratum_cor361_sample_literal`.

## Formalization Notes

See `Papers/arxiv-1907.03813/README.md` for mathematical explanations of each counterexample.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1907_03813

section Helpers

private def toE1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
private lemma toE1_apply (t : ℝ) : toE1 t 0 = t := rfl

private lemma dist_e1 (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [PiLp.dist_eq_of_L2]; simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, Real.dist_eq]; exact Real.sqrt_sq (abs_nonneg _)

private lemma empirical_real_closedBall_eq_card {d n : ℕ} [NeZero n]
    (S : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    [DecidablePred fun i : Fin n ↦ S i ∈ Metric.closedBall x r] :
    (TauCeti.Probability.empiricalMeasureOfFintype S :
        Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall x r) =
      ((Finset.univ.filter fun i : Fin n ↦ S i ∈ Metric.closedBall x r).card : ℝ) / n := by
  rw [measureReal_def, TauCeti.Probability.empiricalMeasureOfFintype_apply
    Metric.isClosed_closedBall.measurableSet, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div,
    ENNReal.toReal_sum fun _ _ ↦ by rw [Set.indicator_apply]; split_ifs <;> simp]
  simp_rw [Set.indicator_apply, Pi.one_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
    ENNReal.toReal_zero, Finset.sum_boole]

private lemma unifIcc_real_closedBall {a b : ℝ} (hab : a < b) (x : EuclideanSpace ℝ (Fin 1))
    (r : ℝ) :
    (unifIntervalMeasure a b hab).real (Metric.closedBall x r) =
      max (min (x 0 + r) b - max (x 0 - r) a) 0 / (b - a) := by
  rw [unifIntervalMeasure_real_closedBall hab x r, max_comm, min_comm b (x 0 + r),
    max_comm a (x 0 - r), inv_mul_eq_div]

private lemma unifIcc_real_closedBall_zero {a b : ℝ} (hab : a < b)
    (x : EuclideanSpace ℝ (Fin 1)) :
    (unifIntervalMeasure a b hab).real (Metric.closedBall x 0) = 0 := by
  rw [unifIcc_real_closedBall hab, max_eq_right (by
    linarith [min_le_left (x 0 + 0) b, le_max_left (x 0 - 0) a] :
    min (x 0 + 0) b - max (x 0 - 0) a ≤ 0), zero_div]

private lemma continuous_unifIcc_real_closedBall {a b : ℝ} (hab : a < b)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Continuous (fun r ↦ (unifIntervalMeasure a b hab).real (Metric.closedBall x r)) := by
  simp_rw [unifIcc_real_closedBall hab]
  exact (((((continuous_const.add continuous_id).min continuous_const).sub
    ((continuous_const.sub continuous_id).max continuous_const)).max continuous_const).div_const
      (b - a))

private lemma closedBall_nnRadius_eq_of_continuous {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] {p : ℝ}
    (hp1 : p < 1) (x : EuclideanSpace ℝ (Fin d)) (h0 : P.real (Metric.closedBall x 0) < p)
    (hcont : Continuous (fun r ↦ P.real (Metric.closedBall x r))) :
    P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) = p := by
  refine le_antisymm (le_of_not_gt fun hgt ↦ ?_)
    (ProbabilityTheory.le_measureReal_closedBall_nnRadius hp1 x)
  have hr_pos := ProbabilityTheory.lt_of_measureReal_lt_nnRadius hp1 le_rfl h0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.tendsto.eventually (lt_mem_nhds hgt))
  let r := max (ProbabilityTheory.nnRadius P p x / 2) (ProbabilityTheory.nnRadius P p x - δ / 2)
  have hr_lt : r < ProbabilityTheory.nnRadius P p x := max_lt (by linarith) (by linarith)
  have hdist : dist r (ProbabilityTheory.nnRadius P p x) < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt), neg_sub]
    linarith [le_max_right (ProbabilityTheory.nnRadius P p x / 2)
      (ProbabilityTheory.nnRadius P p x - δ / 2)]
  exact hr_lt.not_ge (ProbabilityTheory.nnRadius_le_of_le_measureReal
    (le_max_of_le_left (by positivity)) (hball hdist).le)

private lemma unifIcc_real_eq_one_iff {a b : ℝ} (hab : a < b) (x : EuclideanSpace ℝ (Fin 1))
    (r : ℝ) :
    (unifIntervalMeasure a b hab).real (Metric.closedBall x r) = 1 ↔
      max (b - x 0) (x 0 - a) ≤ r := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [unifIcc_real_closedBall hab, div_eq_one_iff_eq hba.ne', max_le_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rcases max_cases (min (x 0 + r) b - max (x 0 - r) a) 0 with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at h; exact ⟨by linarith [min_le_left (x 0 + r) b, le_max_right (x 0 - r) a],
        by linarith [min_le_right (x 0 + r) b, le_max_left (x 0 - r) a]⟩
    · rw [hm] at h; linarith
  · rw [min_eq_right (by linarith : b ≤ x 0 + r),
      max_eq_right (by linarith : x 0 - r ≤ a), max_eq_left hba.le]

private lemma unifIcc_sub_ge {a b : ℝ} (hab : a < b) (x : EuclideanSpace ℝ (Fin 1))
    {r₁ r₂ : ℝ} (hr₁₂ : r₁ ≤ r₂)
    (hpos : 0 < (unifIntervalMeasure a b hab).real (Metric.closedBall x r₁))
    (hsat : r₂ ≤ max (b - x 0) (x 0 - a)) :
    (r₂ - r₁) / (b - a) ≤
      (unifIntervalMeasure a b hab).real (Metric.closedBall x r₂) -
        (unifIntervalMeasure a b hab).real (Metric.closedBall x r₁) := by
  have hba : 0 < b - a := sub_pos.mpr hab; rw [unifIcc_real_closedBall hab] at hpos
  rw [unifIcc_real_closedBall hab, unifIcc_real_closedBall hab]
  have h1 : 0 < min (x 0 + r₁) b - max (x 0 - r₁) a := by
    by_contra hle; rw [max_eq_right (not_lt.mp hle), zero_div] at hpos; exact lt_irrefl 0 hpos
  have h2 : 0 ≤ min (x 0 + r₂) b - max (x 0 - r₂) a := by
    linarith [max_le_max (by linarith : x 0 - r₂ ≤ x 0 - r₁) (le_refl a),
      min_le_min (by linarith : x 0 + r₁ ≤ x 0 + r₂) (le_refl b)]
  rw [max_eq_left h1.le, max_eq_left h2, ← sub_div]; refine div_le_div_of_nonneg_right ?_ hba.le
  rcases le_total (x 0 - a) (b - x 0) with hmax | hmax
  · rw [max_eq_left hmax] at hsat
    rw [min_eq_left (by linarith : x 0 + r₂ ≤ b), min_eq_left (by linarith : x 0 + r₁ ≤ b)]
    linarith [max_le_max (by linarith : x 0 - r₂ ≤ x 0 - r₁) (le_refl a)]
  · rw [max_eq_right hmax] at hsat
    rw [max_eq_left (by linarith : a ≤ x 0 - r₂), max_eq_left (by linarith : a ≤ x 0 - r₁)]
    linarith [min_le_min (by linarith : x 0 + r₁ ≤ x 0 + r₂) (le_refl b)]

private lemma unifIcc_sub_le_two {a b : ℝ} (hab : a < b) (x : EuclideanSpace ℝ (Fin 1))
    {r₁ r₂ : ℝ} (hr₁₂ : r₁ ≤ r₂) :
    (unifIntervalMeasure a b hab).real (Metric.closedBall x r₂) -
        (unifIntervalMeasure a b hab).real (Metric.closedBall x r₁) ≤ 2 * (r₂ - r₁) / (b - a) := by
  rw [unifIcc_real_closedBall hab, unifIcc_real_closedBall hab, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hab).le
  have hmin : min (x 0 + r₂) b ≤ min (x 0 + r₁) b + (r₂ - r₁) := by
    rcases min_cases (x 0 + r₁) b with ⟨h, _⟩ | ⟨h, _⟩ <;>
      linarith [min_le_left (x 0 + r₂) b, min_le_right (x 0 + r₂) b]
  have hmax : max (x 0 - r₁) a - (r₂ - r₁) ≤ max (x 0 - r₂) a := by
    rcases max_cases (x 0 - r₁) a with ⟨h, _⟩ | ⟨h, _⟩ <;>
      linarith [le_max_left (x 0 - r₂) a, le_max_right (x 0 - r₂) a]
  exact sub_le_iff_le_add'.mpr (max_le
    (by linarith [le_max_left (min (x 0 + r₁) b - max (x 0 - r₁) a) 0])
    (by linarith [le_max_right (min (x 0 + r₁) b - max (x 0 - r₁) a) 0]))

private lemma unifIcc_sub_le_one_of_out {a b : ℝ} (hab : a < b) (x : EuclideanSpace ℝ (Fin 1))
    (hout : x 0 ≤ a ∨ b ≤ x 0) {r₁ r₂ : ℝ} (hr₁₂ : r₁ ≤ r₂) :
    (unifIntervalMeasure a b hab).real (Metric.closedBall x r₂) -
        (unifIntervalMeasure a b hab).real (Metric.closedBall x r₁) ≤ (r₂ - r₁) / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [unifIcc_real_closedBall hab, unifIcc_real_closedBall hab, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ hba.le
  rcases le_or_gt 0 r₁ with hr₁ | hr₁
  · have hr₂ : 0 ≤ r₂ := hr₁.trans hr₁₂
    have hdiff : min (x 0 + r₂) b - max (x 0 - r₂) a ≤
        max (min (x 0 + r₁) b - max (x 0 - r₁) a) 0 + (r₂ - r₁) := by
      rcases hout with hle | hge
      · rw [max_eq_right (by linarith : x 0 - r₁ ≤ a), max_eq_right (by linarith : x 0 - r₂ ≤ a)]
        have hmin : min (x 0 + r₂) b ≤ min (x 0 + r₁) b + (r₂ - r₁) := by
          rcases min_cases (x 0 + r₁) b with ⟨h, _⟩ | ⟨h, _⟩ <;>
            linarith [min_le_left (x 0 + r₂) b, min_le_right (x 0 + r₂) b]
        linarith [le_max_left (min (x 0 + r₁) b - a) 0]
      · rw [min_eq_right (by linarith : b ≤ x 0 + r₁), min_eq_right (by linarith : b ≤ x 0 + r₂)]
        have hmax : max (x 0 - r₁) a - (r₂ - r₁) ≤ max (x 0 - r₂) a := by
          rcases max_cases (x 0 - r₁) a with ⟨h, _⟩ | ⟨h, _⟩ <;>
            linarith [le_max_left (x 0 - r₂) a, le_max_right (x 0 - r₂) a]
        linarith [le_max_left (b - max (x 0 - r₁) a) 0]
    exact sub_le_iff_le_add'.mpr
      (max_le hdiff (by linarith [le_max_right (min (x 0 + r₁) b - max (x 0 - r₁) a) 0]))
  · have hm₁ : min (x 0 + r₁) b - max (x 0 - r₁) a ≤ 0 := by
      linarith [min_le_left (x 0 + r₁) b, le_max_left (x 0 - r₁) a]
    rw [max_eq_right hm₁, sub_zero]
    rcases le_or_gt 0 r₂ with hr₂ | hr₂
    · have hle' : max (min (x 0 + r₂) b - max (x 0 - r₂) a) 0 ≤ r₂ := by
        refine max_le ?_ hr₂
        rcases hout with hle | hge
        · rw [max_eq_right (by linarith : x 0 - r₂ ≤ a)]
          linarith [min_le_left (x 0 + r₂) b]
        · rw [min_eq_right (by linarith : b ≤ x 0 + r₂)]
          linarith [le_max_left (x 0 - r₂) a]
      linarith
    · have hm₂ : min (x 0 + r₂) b - max (x 0 - r₂) a ≤ 0 := by
        linarith [min_le_left (x 0 + r₂) b, le_max_left (x 0 - r₂) a]
      rw [max_eq_right hm₂]; linarith

private lemma two_measure_mixture_prob {d : ℕ}
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw : w₀ + w₁ = 1) :
    IsProbabilityMeasure (ENNReal.ofReal w₀ • μ₀ + ENNReal.ofReal w₁ • μ₁) := ⟨by
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hw₀ hw₁, hw, ENNReal.ofReal_one]⟩

private lemma two_measure_mixture_real_apply {d : ℕ}
    (μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (s : Set (EuclideanSpace ℝ (Fin d))) :
    (ENNReal.ofReal w₀ • μ₀ + ENNReal.ofReal w₁ • μ₁).real s =
      w₀ * μ₀.real s + w₁ * μ₁.real s := by
  rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw₀, ENNReal.toReal_ofReal hw₁,
    measureReal_def, measureReal_def]

private lemma distanceToMeasure_le_of_le_measureReal {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] {m : ℝ} (hm0 : 0 < m)
    (hm1 : m < 1) {q : ℝ≥0∞} {y : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r)
    (hmass : m ≤ P.real (Metric.closedBall y r)) :
    ProbabilityTheory.distanceToMeasure P m q y ≤ r :=
  (ProbabilityTheory.distanceToMeasure_le_nnRadius hm0 hm1 q y).trans
    (ProbabilityTheory.nnRadius_le_of_le_measureReal hr hmass)

private def twoUnifMix (w₀ w₁ a₀ b₀ a₁ b₁ : ℝ) (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    Measure (EuclideanSpace ℝ (Fin 1)) :=
  ENNReal.ofReal w₀ • unifIntervalMeasure a₀ b₀ h₀ +
    ENNReal.ofReal w₁ • unifIntervalMeasure a₁ b₁ h₁

private lemma twoUnifMix_a1 {w₀ w₁ a₀ b₀ a₁ b₁ p C c δ₀ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw : w₀ + w₁ = 1) (h₀ : a₀ < b₀) (h₁ : a₁ < b₁)
    (hp1 : p < 1) (hC : 0 < C) (hc : 0 < c) (hcC : 1 / C < c) (hδ₀ : 0 < δ₀) (hcδ : c * δ₀ ≤ p)
    (hpair : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ r₁ r₂ : ℝ,
      (twoUnifMix w₀ w₁ a₀ b₀ a₁ b₁ h₀ h₁).real
        (Metric.closedBall x
          (ProbabilityTheory.nnRadius (twoUnifMix w₀ w₁ a₀ b₀ a₁ b₁ h₀ h₁) p x)) = p →
      ProbabilityTheory.nnRadius (twoUnifMix w₀ w₁ a₀ b₀ a₁ b₁ h₀ h₁) p x - δ₀ ≤ r₁ →
      r₁ ≤ r₂ →
      r₂ ≤ ProbabilityTheory.nnRadius (twoUnifMix w₀ w₁ a₀ b₀ a₁ b₁ h₀ h₁) p x + δ₀ →
      c * (r₂ - r₁) ≤
        (twoUnifMix w₀ w₁ a₀ b₀ a₁ b₁ h₀ h₁).real (Metric.closedBall x r₂) -
          (twoUnifMix w₀ w₁ a₀ b₀ a₁ b₁ h₀ h₁).real (Metric.closedBall x r₁)) :
    AssumptionA1 (twoUnifMix w₀ w₁ a₀ b₀ a₁ b₁ h₀ h₁) p C (c * δ₀) := by
  let U₀ := unifIntervalMeasure a₀ b₀ h₀; let U₁ := unifIntervalMeasure a₁ b₁ h₁
  let P := twoUnifMix w₀ w₁ a₀ b₀ a₁ b₁ h₀ h₁
  have hU₀ := isProbabilityMeasure_unifIntervalMeasure h₀
  have hU₁ := isProbabilityMeasure_unifIntervalMeasure h₁
  have hP : IsProbabilityMeasure P := two_measure_mixture_prob hw₀ hw₁ hw
  have hP_eval : ∀ x r, P.real (Metric.closedBall x r) =
      w₀ * U₀.real (Metric.closedBall x r) + w₁ * U₁.real (Metric.closedBall x r) :=
    fun x r ↦ two_measure_mixture_real_apply U₀ U₁ hw₀ hw₁ _
  have hcont : ∀ x, Continuous (fun r ↦ P.real (Metric.closedBall x r)) := fun x ↦ by
    simp_rw [hP_eval x]
    exact (continuous_const.mul (continuous_unifIcc_real_closedBall h₀ x)).add
      (continuous_const.mul (continuous_unifIcc_real_closedBall h₁ x))
  have hmass : ∀ x, P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) = p :=
    fun x ↦ closedBall_nnRadius_eq_of_continuous hp1 x (by
      rw [hP_eval, unifIcc_real_closedBall_zero h₀, unifIcc_real_closedBall_zero h₁]
      nlinarith [mul_pos hc hδ₀, hcδ]) (hcont x)
  refine assumptionA1_of_lower_slope P hC hc hcC hδ₀ hcδ hmass fun x η hη _ ↦ ?_
  let r₀ := ProbabilityTheory.nnRadius P p x
  rcases le_or_gt 0 η with hη_nn | hη_neg
  · have hle := hpair x r₀ (r₀ + η) (hmass x) (by linarith) (by linarith)
      (by linarith [(abs_le.mp hη).2]); dsimp only [r₀] at hle
    rw [abs_of_nonneg hη_nn, abs_of_nonneg (sub_nonneg.mpr
      (measureReal_mono (Metric.closedBall_subset_closedBall (by linarith))))]; linarith
  · have hle := hpair x (r₀ + η) r₀ (hmass x) (by linarith [(abs_le.mp hη).1]) (by linarith)
      (by linarith); dsimp only [r₀] at hle
    rw [abs_of_neg hη_neg, abs_of_nonpos (sub_nonpos.mpr
      (measureReal_mono (Metric.closedBall_subset_closedBall (by linarith)))), neg_sub]; linarith

end Helpers

section FiniteSampleErrata

/-- The uniform $p$-NN deviation inequality with bound `C * (βₙ² + βₙ √p)` fails when the
small-deviation domain guard `βₙ² + βₙ √p < ε₀` is omitted: on `ℝ¹`, the mixture
`P = (1 / 2) • Unif[0, 1] + (1 / 2) • Unif[10000, 10001]` satisfies global
`AssumptionA1 P (7 / 10) 3 (1 / 20)`, yet for `n = 2` and `δ = 1 / 10`, on an event of
probability `1 / 4 > 1 / 10` both samples lie in `[0, 1]`, forcing
`empNnRadius S (7 / 10) 0 ≤ 1` while `nnRadius P (7 / 10) 0 ≥ 10000`. -/
theorem erratum_thm33_omits_small_beta_bound :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure P ∧
      AssumptionA1 P (7 / 10) 3 (1 / 20) ∧
      (Measure.pi fun _ : Fin 2 ↦ P).real
        {S : Fin 2 → EuclideanSpace ℝ (Fin 1) |
          ∀ x : EuclideanSpace ℝ (Fin 1),
            |empNnRadius S (7 / 10) x - ProbabilityTheory.nnRadius P (7 / 10) x| ≤
              3 * (betaN 1 2 (1 / 10) ^ 2 + betaN 1 2 (1 / 10) * √(7 / 10))} <
        1 - (1 / 10 : ℝ) := by
  classical
  have h01 : (0 : ℝ) < 1 := by norm_num
  have h10k : (10000 : ℝ) < 10001 := by norm_num
  let U₀ := unifIntervalMeasure 0 1 h01
  let U₁ := unifIntervalMeasure 10000 10001 h10k
  let P := twoUnifMix (1 / 2) (1 / 2) 0 1 10000 10001 h01 h10k
  have hU₀ := isProbabilityMeasure_unifIntervalMeasure h01
  have hU₁ := isProbabilityMeasure_unifIntervalMeasure h10k
  have hP : IsProbabilityMeasure P :=
    two_measure_mixture_prob (μ₀ := U₀) (μ₁ := U₁) (w₀ := 1 / 2) (w₁ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  have hP_eval : ∀ x r, P.real (Metric.closedBall x r) =
      (1 / 2) * U₀.real (Metric.closedBall x r) + (1 / 2) * U₁.real (Metric.closedBall x r) :=
    fun x r ↦ two_measure_mixture_real_apply U₀ U₁ (by norm_num) (by norm_num) _
  have hP_A1 : AssumptionA1 P (7 / 10) 3 (1 / 20) := by
    have hA1 := twoUnifMix_a1 (w₀ := 1 / 2) (w₁ := 1 / 2) (a₀ := 0) (b₀ := 1)
      (a₁ := 10000) (b₁ := 10001) (p := 7 / 10) (C := 3) (c := 1 / 2) (δ₀ := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) h01 h10k (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · rwa [show (1 / 2 : ℝ) * (1 / 10) = 1 / 20 by norm_num] at hA1
    · intro x r₁ r₂ hm0 hr₁_lo hr₁₂ hr₂_hi; let r₀ := ProbabilityTheory.nnRadius P (7 / 10) x
      have hP_lip : ∀ {u v : ℝ}, u ≤ v →
          P.real (Metric.closedBall x v) - P.real (Metric.closedBall x u) ≤
            (3 / 2 : ℝ) * (v - u) := fun huv ↦ by
        rcases le_or_gt (x 0) 5000 with hle | hgt
        · have h0 := unifIcc_sub_le_two h01 x huv
          have h1 := unifIcc_sub_le_one_of_out h10k x (Or.inl (by linarith)) huv
          rw [hP_eval, hP_eval]; nlinarith
        · have h0 := unifIcc_sub_le_one_of_out h01 x (Or.inr (by linarith)) huv
          have h1 := unifIcc_sub_le_two h10k x huv
          rw [hP_eval, hP_eval]; nlinarith
      have hFr₁_gt : 1 / 2 < P.real (Metric.closedBall x r₁) := by
        rcases le_or_gt r₁ r₀ with hle | hgt
        · linarith [hP_lip hle]
        · linarith [measureReal_mono (μ := P) (Metric.closedBall_subset_closedBall hgt.le)]
      have hFr₂_lt : P.real (Metric.closedBall x r₂) < 1 := by
        rcases le_or_gt r₂ r₀ with hle | hgt
        · linarith [measureReal_mono (μ := P) (Metric.closedBall_subset_closedBall hle)]
        · linarith [hP_lip hgt.le]
      have hU₀_pos : 0 < U₀.real (Metric.closedBall x r₁) := by
        rw [hP_eval] at hFr₁_gt
        linarith [measureReal_le_one (μ := U₁) (s := Metric.closedBall x r₁)]
      have hU₁_pos : 0 < U₁.real (Metric.closedBall x r₁) := by
        rw [hP_eval] at hFr₁_gt
        linarith [measureReal_le_one (μ := U₀) (s := Metric.closedBall x r₁)]
      have hor : U₀.real (Metric.closedBall x r₂) < 1 ∨ U₁.real (Metric.closedBall x r₂) < 1 := by
        by_contra hnot; push Not at hnot
        rw [hP_eval, le_antisymm measureReal_le_one hnot.1,
          le_antisymm measureReal_le_one hnot.2] at hFr₂_lt; linarith
      rcases hor with hlt0 | hlt1
      · have hsat : r₂ < max (1 - x 0) (x 0 - 0) := by
          by_contra hge
          linarith [(unifIcc_real_eq_one_iff h01 x r₂).mpr (not_lt.mp hge)]
        have h0_ge := unifIcc_sub_ge h01 x hr₁₂ hU₀_pos hsat.le
        have h1_m := measureReal_mono (μ := U₁) (Metric.closedBall_subset_closedBall hr₁₂)
        rw [hP_eval, hP_eval]; nlinarith
      · have hsat : r₂ < max (10001 - x 0) (x 0 - 10000) := by
          by_contra hge
          linarith [(unifIcc_real_eq_one_iff h10k x r₂).mpr (not_lt.mp hge)]
        have h1_ge := unifIcc_sub_ge h10k x hr₁₂ hU₁_pos hsat.le
        have h0_m := measureReal_mono (μ := U₀) (Metric.closedBall_subset_closedBall hr₁₂)
        rw [hP_eval, hP_eval]; nlinarith
  let S₀ : Set (EuclideanSpace ℝ (Fin 1)) := U₀.support
  have hS₀_meas : MeasurableSet S₀ := Measure.isClosed_support.measurableSet
  have hU₀_S₀ : U₀ S₀ = 1 := by
    have h := measure_add_measure_compl (μ := U₀) hS₀_meas
    rw [Measure.measure_compl_support, add_zero, measure_univ] at h; exact h
  have hU₁_S₀ : U₁ S₀ = 0 := by
    refine measure_mono_null (fun x hx0 ↦ ?_) (Measure.measure_compl_support (μ := U₁))
    by_contra hx1
    rw [Set.mem_compl_iff, not_not] at hx1
    rw [show S₀ = U₀.support from rfl, support_unifIntervalMeasure h01] at hx0
    rw [support_unifIntervalMeasure h10k] at hx1
    change x 0 ∈ Set.Icc 0 1 at hx0; change x 0 ∈ Set.Icc 10000 10001 at hx1
    linarith [hx0.2, hx1.1]
  have hPS₀ : P.real S₀ = 1 / 2 := by
    rw [measureReal_def, show P = ENNReal.ofReal (1 / 2) • U₀ + ENNReal.ofReal (1 / 2) • U₁ by rfl,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hU₀_S₀, hU₁_S₀, mul_one,
      mul_zero, add_zero, ENNReal.toReal_ofReal (by norm_num)]
  let E : Set (Fin 2 → EuclideanSpace ℝ (Fin 1)) := Set.univ.pi (fun _ : Fin 2 ↦ S₀)
  let μ2 : Measure (Fin 2 → EuclideanSpace ℝ (Fin 1)) := Measure.pi (fun _ : Fin 2 ↦ P)
  have hμ2 : IsProbabilityMeasure μ2 := inferInstance
  have hE_prob : μ2.real E = 1 / 4 := by
    rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← measureReal_def, hPS₀]; norm_num
  have hnnP : 10000 < ProbabilityTheory.nnRadius P (7 / 10) 0 := by
    refine ProbabilityTheory.lt_of_measureReal_lt_nnRadius (by norm_num) (by norm_num) ?_
    rw [hP_eval, unifIcc_real_closedBall h01, unifIcc_real_closedBall h10k]; norm_num
  have hbeta_bd : betaN 1 2 (1 / 10) ≤ 14 := by
    rw [betaN_def]
    have hlog1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 * 2)
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / (1 / 10))
    have harg : (4 / ((2 : ℕ) : ℝ)) * ((((1 : ℕ) : ℝ) + 1) * Real.log (2 * ((2 : ℕ) : ℝ)) +
        Real.log (8 / (1 / 10 : ℝ))) ≤ 196 := by norm_num at *; linarith
    exact (Real.sqrt_le_sqrt harg).trans_eq
      (by rw [show (196 : ℝ) = 14 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hrhs_lt : 3 * (betaN 1 2 (1 / 10) ^ 2 + betaN 1 2 (1 / 10) * √(7 / 10)) < 9999 := by
    have hsq := pow_le_pow_left₀ (betaN_nonneg 1 2 (1 / 10)) hbeta_bd 2
    have hrt : √(7 / 10 : ℝ) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (by norm_num : (7 / 10 : ℝ) ≤ 1)
    nlinarith [betaN_nonneg 1 2 (1 / 10)]
  let G : Set (Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
    {S | ∀ x : EuclideanSpace ℝ (Fin 1),
      |empNnRadius S (7 / 10) x - ProbabilityTheory.nnRadius P (7 / 10) x| ≤
        3 * (betaN 1 2 (1 / 10) ^ 2 + betaN 1 2 (1 / 10) * √(7 / 10))}
  have hG_sub : G ⊆ Eᶜ := fun S hS hSE ↦ by
    have hemp_le : empNnRadius S (7 / 10) 0 ≤ 1 := by
      rw [empNnRadius_def]; refine ProbabilityTheory.nnRadius_le_of_le_measureReal zero_le_one ?_
      have hmem : ∀ i : Fin 2, S i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
        fun i ↦ by
          have hi := hSE i (Set.mem_univ i)
          rw [show S₀ = U₀.support from rfl, support_unifIntervalMeasure h01] at hi
          change (S i) 0 ∈ Set.Icc 0 1 at hi
          rw [Metric.mem_closedBall, dist_e1, PiLp.zero_apply, sub_zero, abs_le]
          exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      rw [empirical_real_closedBall_eq_card, Finset.filter_true_of_mem fun i _ ↦ hmem i,
        Finset.card_fin]; norm_num
    have hdiff : 9999 ≤
        |empNnRadius S (7 / 10) 0 - ProbabilityTheory.nnRadius P (7 / 10) 0| := by
      rw [abs_of_nonpos (by linarith [empNnRadius_nonneg S (7 / 10) 0]), neg_sub]; linarith
    linarith [hS 0]
  have hG_le : μ2.real G ≤ 3 / 4 := (measureReal_mono hG_sub).trans_eq (by
    rw [measureReal_compl (MeasurableSet.univ_pi fun _ ↦ hS₀_meas), probReal_univ, hE_prob]
    norm_num)
  exact ⟨P, hP, hP_A1, hG_le.trans_lt (by norm_num)⟩

/-- Empirical anomaly separation fails for finite `1 < q < ∞` (`q = 2`) under `paperThresholdG0`:
with `ε = 2 / 5`, `m = 1 / 2`, `n = 4`, `δ = 1 / 10`, `C = 6`, `P₀ = Unif[-1, 1]`,
`P₁ = Unif[41, 42]`, and `a ≡ 1 / 2`, both `paperThresholdG0` thresholds lie strictly below
`1 / 2` (so `A_η = P₀.support`), global `AssumptionA1 P (1 / 2) 6 (1 / 50)` holds, yet on an
event of probability `96 / 625 > 1 / 10` both `A_η` and `P₁.support` contain sample points and
`empDtm` violates both the sample and uniform separation inequalities. Moreover, whenever `ε = 0`
and `AssumptionA0 P₀ P₁` holds, `P₁.support` almost surely contains zero sample points for every
`n : ℕ`. -/
theorem erratum_cor361_sample_literal :
    (∃ (P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin 1))) (a : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      IsHuberMixture P P₀ P₁ (2 / 5) ∧ AssumptionA0 P₀ P₁ ∧ AssumptionA2 P₀ 1 a ∧
      AssumptionA1 P (1 / 2) 6 (1 / 50) ∧ supportDist P₀.support P₁.support = 40 ∧
      let hAlpha : ℝ := 2 * 6 * alphaN 4 (1 / 10) * (alphaN 4 (1 / 10) + √(1 / 2))
      let hBeta : ℝ := 2 * 6 * betaN 1 4 (1 / 10) * (betaN 1 4 (1 / 10) + √(1 / 2))
      let gAlpha : ℝ := paperThresholdG0 (2 / 5) (1 / 2) 1 2 40 hAlpha
      let gBeta : ℝ := paperThresholdG0 (2 / 5) (1 / 2) 1 2 40 hBeta
      safetyZoneLe P₀.support a gAlpha = P₀.support ∧
      safetyZoneLe P₀.support a gBeta = P₀.support ∧
      (Measure.pi fun _ : Fin 4 ↦ P).real
        {S : Fin 4 → EuclideanSpace ℝ (Fin 1) |
          (∀ i : Fin 4, S i ∈ P₀.support → ∀ j : Fin 4, S j ∈ P₁.support →
            empDtm S (1 / 2) 2 (S i) < empDtm S (1 / 2) 2 (S j)) ∧
          (∀ x ∈ P₀.support, ∀ y ∈ P₁.support,
            empDtm S (1 / 2) 2 x < empDtm S (1 / 2) 2 y)} <
        1 - (1 / 10 : ℝ)) ∧
    (∀ {d n : ℕ} (P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure P₀ → IsProbabilityMeasure P₁ →
      IsHuberMixture P P₀ P₁ 0 → AssumptionA0 P₀ P₁ →
      (Measure.pi fun _ : Fin n ↦ P).real
        {S : Fin n → EuclideanSpace ℝ (Fin d) | ∃ i : Fin n, S i ∈ P₁.support} = 0) := by
  classical
  constructor
  · have h₀ : (-1 : ℝ) < 1 := by norm_num
    have h₁ : (41 : ℝ) < 42 := by norm_num
    let P₀ := unifIntervalMeasure (-1) 1 h₀
    let P₁ := unifIntervalMeasure 41 42 h₁
    let P := twoUnifMix (3 / 5) (2 / 5) (-1) 1 41 42 h₀ h₁
    let a : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1 / 2
    have hP₀ := isProbabilityMeasure_unifIntervalMeasure h₀
    have hP₁ := isProbabilityMeasure_unifIntervalMeasure h₁
    have hS₀ : P₀.support = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1) 1} :=
      support_unifIntervalMeasure h₀
    have hS₁ : P₁.support = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 41 42} :=
      support_unifIntervalMeasure h₁
    have hA0 : AssumptionA0 P₀ P₁ := by
      rw [assumptionA0_def]
      refine ⟨isCompact_support_unifIntervalMeasure h₀, Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_⟩
      rw [hS₀] at hx0; rw [hS₁] at hx1
      change x 0 ∈ Set.Icc (-1) 1 at hx0; change x 0 ∈ Set.Icc 41 42 at hx1
      linarith [hx0.2, hx1.1]
    have hA2 : AssumptionA2 P₀ 1 a := by
      have h := unifIntervalMeasure_assumptionA2 (a := -1) (b := 1) h₀
      rwa [show ((1 : ℝ) - (-1))⁻¹ = 1 / 2 by norm_num] at h
    have heta : supportDist P₀.support P₁.support = 40 := by
      rw [hS₀, hS₁]; refine le_antisymm ?_ ?_
      · refine (supportDist_le_dist
          (by simp [toE1_apply] : toE1 1 ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1) 1})
          (by simp [toE1_apply]; norm_num :
            toE1 41 ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 41 42})).trans_eq ?_
        rw [dist_e1, toE1_apply, toE1_apply]; norm_num
      · rw [supportDist_def]
        refine le_csInf ⟨dist (toE1 1) (toE1 41), ⟨toE1 1, toE1 41⟩,
          ⟨by simp [toE1_apply], by simp [toE1_apply]; norm_num⟩, rfl⟩ ?_
        rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; dsimp only; rw [dist_e1]
        change x 0 ∈ Set.Icc (-1) 1 at hx; change y 0 ∈ Set.Icc 41 42 at hy
        exact (show 40 ≤ y 0 - x 0 by linarith [hx.2, hy.1]).trans
          ((le_abs_self (y 0 - x 0)).trans (by rw [abs_sub_comm]))
    have hmix : IsHuberMixture P P₀ P₁ (2 / 5) := by
      rw [isHuberMixture_def]; refine ⟨by norm_num, by norm_num, ?_⟩
      simp only [P, twoUnifMix, P₀, P₁]; norm_num
    have hP := hmix.isProbabilityMeasure
    have hP_eval : ∀ x r, P.real (Metric.closedBall x r) =
        (3 / 5) * P₀.real (Metric.closedBall x r) + (2 / 5) * P₁.real (Metric.closedBall x r) :=
      fun x r ↦ by rw [hmix.real_apply]; norm_num
    have hP_A1 : AssumptionA1 P (1 / 2) 6 (1 / 50) := by
      have hA1 := twoUnifMix_a1 (w₀ := 3 / 5) (w₁ := 2 / 5) (a₀ := -1) (b₀ := 1)
        (a₁ := 41) (b₁ := 42) (p := 1 / 2) (C := 6) (c := 3 / 10) (δ₀ := 1 / 15)
        (by norm_num) (by norm_num) (by norm_num) h₀ h₁ (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      · rwa [show (3 / 10 : ℝ) * (1 / 15) = 1 / 50 by norm_num] at hA1
      · intro x r₁ r₂ hm0 hr₁_lo hr₁₂ hr₂_hi; let r₀ := ProbabilityTheory.nnRadius P (1 / 2) x
        have hP_lip : ∀ {u v : ℝ}, u ≤ v → P.real (Metric.closedBall x v) -
            P.real (Metric.closedBall x u) ≤ (7 / 5 : ℝ) * (v - u) := fun huv ↦ by
          have h0 := unifIcc_sub_le_two h₀ x huv
          have h1 := unifIcc_sub_le_two h₁ x huv
          rw [hP_eval, hP_eval]; nlinarith
        have hFr₁_gt : 2 / 5 < P.real (Metric.closedBall x r₁) := by
          rcases le_or_gt r₁ r₀ with hle | hgt
          · linarith [hP_lip hle]
          · linarith [measureReal_mono (μ := P) (Metric.closedBall_subset_closedBall hgt.le)]
        have hFr₂_lt : P.real (Metric.closedBall x r₂) < 3 / 5 := by
          rcases le_or_gt r₂ r₀ with hle | hgt
          · linarith [measureReal_mono (μ := P) (Metric.closedBall_subset_closedBall hle)]
          · linarith [hP_lip hgt.le]
        have hU₀_pos : 0 < P₀.real (Metric.closedBall x r₁) := by
          rw [hP_eval] at hFr₁_gt
          linarith [measureReal_le_one (μ := P₁) (s := Metric.closedBall x r₁)]
        have hU₀_lt : P₀.real (Metric.closedBall x r₂) < 1 := by
          rw [hP_eval] at hFr₂_lt
          linarith [measureReal_nonneg (μ := P₁) (s := Metric.closedBall x r₂)]
        have hr₂_sat : r₂ < max (1 - x 0) (x 0 - (-1)) := by
          by_contra hge
          linarith [(unifIcc_real_eq_one_iff h₀ x r₂).mpr (not_lt.mp hge)]
        have h0_ge := unifIcc_sub_ge h₀ x hr₁₂ hU₀_pos hr₂_sat.le
        have h1_m := measureReal_mono (μ := P₁) (Metric.closedBall_subset_closedBall hr₁₂)
        rw [hP_eval, hP_eval]; nlinarith
    have hlog2 : Real.log 2 < 1 :=
      (Real.log_lt_iff_lt_exp two_pos).mpr (by linarith [Real.add_one_lt_exp one_ne_zero])
    have hlog_bd : ∀ k : ℕ, 1 ≤ k → ∀ {m : ℝ}, m ≤ (2 : ℝ) ^ k → 0 < m → Real.log m < k := by
      intro k hk m hmk hm0
      have h1 := Real.log_le_log hm0 hmk; rw [Real.log_pow] at h1
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      nlinarith
    have halpha_le : alphaN 4 (1 / 10) ≤ 4 := by
      rw [alphaN_def]
      have h1 := hlog_bd 3 (by decide) (m := 2 * ((4 : ℝ) - 1)) (by norm_num) (by norm_num)
      have h2 := hlog_bd 9 (by decide) (m := 8 * (4 : ℝ) / (1 / 10)) (by norm_num) (by norm_num)
      have harg : (4 / (((4 : ℕ) : ℝ) - 1)) * (Real.log (2 * (((4 : ℕ) : ℝ) - 1)) +
          Real.log (8 * ((4 : ℕ) : ℝ) / (1 / 10))) ≤ 16 := by norm_num at *; linarith
      exact (Real.sqrt_le_sqrt harg).trans_eq
        (by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hbeta_le : betaN 1 4 (1 / 10) ≤ 4 := by
      rw [betaN_def]
      have h1 := hlog_bd 3 (by decide) (m := 2 * (4 : ℝ)) (by norm_num) (by norm_num)
      have h2 := hlog_bd 7 (by decide) (m := 8 / (1 / 10 : ℝ)) (by norm_num) (by norm_num)
      have harg : (4 / ((4 : ℕ) : ℝ)) * ((((1 : ℕ) : ℝ) + 1) * Real.log (2 * ((4 : ℕ) : ℝ)) +
          Real.log (8 / (1 / 10 : ℝ))) ≤ 16 := by norm_num at *; linarith
      exact (Real.sqrt_le_sqrt harg).trans_eq
        (by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hsqrt_half : √(1 / 2 : ℝ) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hThresh : ∀ h : ℝ, h ≤ 240 → paperThresholdG0 (2 / 5) (1 / 2) 1 2 40 h < 1 / 2 := by
      intro h hh
      rw [paperThresholdG0_def]; simp only [ENNReal.ofNat_ne_top, ↓reduceIte, ENNReal.toReal_ofNat]
      have hpow := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 240)
        (by linarith : (240 : ℝ) ≤ ((1 + 2 : ℝ) / 1) *
          ((1 / 2 - 2 / 5) / (1 / 2) * (40 : ℝ) ^ (2 : ℝ) - h)) (by norm_num : (-(1 : ℝ) / 2 ≤ 0))
      have h240 : (240 : ℝ) ^ (-(1 : ℝ) / 2) < 3 / 5 := by
        rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
          ← Real.sqrt_eq_rpow, inv_eq_one_div, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        have hsqrt240 : (5 / 3 : ℝ) < √240 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      nlinarith
    let hAlpha : ℝ := 2 * 6 * alphaN 4 (1 / 10) * (alphaN 4 (1 / 10) + √(1 / 2))
    let hBeta : ℝ := 2 * 6 * betaN 1 4 (1 / 10) * (betaN 1 4 (1 / 10) + √(1 / 2))
    have hgAlpha_lt := hThresh hAlpha (by dsimp [hAlpha]; nlinarith [alphaN_nonneg 4 (1 / 10)])
    have hgBeta_lt := hThresh hBeta (by dsimp [hBeta]; nlinarith [betaN_nonneg 1 4 (1 / 10)])
    have hzone_alpha : safetyZoneLe P₀.support a
        (paperThresholdG0 (2 / 5) (1 / 2) 1 2 40 hAlpha) = P₀.support := by
      ext x; simp only [mem_safetyZoneLe_iff, and_iff_left_iff_imp]; exact fun _ ↦ hgAlpha_lt.le
    have hzone_beta : safetyZoneLe P₀.support a
        (paperThresholdG0 (2 / 5) (1 / 2) 1 2 40 hBeta) = P₀.support := by
      ext x; simp only [mem_safetyZoneLe_iff, and_iff_left_iff_imp]; exact fun _ ↦ hgBeta_lt.le
    let E : Fin 4 → Set (Fin 4 → EuclideanSpace ℝ (Fin 1)) :=
      fun j ↦ Set.univ.pi (fun i : Fin 4 ↦ if i = j then P₀.support else P₁.support)
    let E_union : Set (Fin 4 → EuclideanSpace ℝ (Fin 1)) := ⋃ j : Fin 4, E j
    let μ4 : Measure (Fin 4 → EuclideanSpace ℝ (Fin 1)) := Measure.pi (fun _ : Fin 4 ↦ P)
    have hμ4 : IsProbabilityMeasure μ4 := inferInstance
    have hE_meas : ∀ j : Fin 4, MeasurableSet (E j) := fun j ↦
      MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact Measure.isClosed_support.measurableSet
    have hA0' := hA0; rw [assumptionA0_def] at hA0; rcases hA0 with ⟨hcomp, hdisj⟩
    have hE_disj : Pairwise (Function.onFun Disjoint E) := fun j₁ j₂ hne ↦
      Set.disjoint_left.mpr fun S h1 h2 ↦ by
        have h1j : S j₁ ∈ P₀.support := by simpa using h1 j₁ (Set.mem_univ j₁)
        have h2j : S j₁ ∈ P₁.support := by
          have h := h2 j₁ (Set.mem_univ j₁); dsimp only [E] at h; rwa [ite_eq_right hne] at h
        exact Set.disjoint_left.mp hdisj h1j h2j
    have hPS₀ : P P₀.support = ENNReal.ofReal (3 / 5) := by
      have h1 := measure_add_measure_compl (μ := P₀) (s := P₀.support)
        Measure.isClosed_support.measurableSet
      rw [Measure.measure_compl_support, add_zero, measure_univ] at h1
      have h2 : P₁ P₀.support = 0 := measure_mono_null
        (Set.subset_compl_comm.mp hdisj.symm.subset_compl_right)
        (Measure.measure_compl_support (μ := P₁))
      rw [show P = ENNReal.ofReal (3 / 5) • P₀ + ENNReal.ofReal (2 / 5) • P₁ by rfl,
        add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, h1, h2, mul_one, mul_zero,
        add_zero]
    have hPS₁ : P P₁.support = ENNReal.ofReal (2 / 5) := by
      have h1 : P₀ P₁.support = 0 := measure_mono_null
        (Set.subset_compl_comm.mp hdisj.subset_compl_right)
        (Measure.measure_compl_support (μ := P₀))
      have h2 := measure_add_measure_compl (μ := P₁) (s := P₁.support)
        Measure.isClosed_support.measurableSet
      rw [Measure.measure_compl_support, add_zero, measure_univ] at h2
      rw [show P = ENNReal.ofReal (3 / 5) • P₀ + ENNReal.ofReal (2 / 5) • P₁ by rfl,
        add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, h1, h2, mul_zero, mul_one,
        zero_add]
    have hEj_prob : ∀ j : Fin 4, μ4 (E j) = ENNReal.ofReal (24 / 625) := fun j ↦ by
      rw [Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ite_eq_left rfl, hPS₀,
        Finset.prod_congr rfl fun i hi ↦ by rw [ite_eq_right (Finset.mem_erase.mp hi).1, hPS₁],
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2 / 5),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 5)]; norm_num
    have hE_union_prob : μ4.real E_union = 96 / 625 := by
      rw [measureReal_def, show E_union = ⋃ j ∈ (Finset.univ : Finset (Fin 4)), E j by
          ext S; simp [E_union],
        measure_biUnion_finset (hE_disj.set_pairwise _) (fun j _ ↦ hE_meas j)]
      simp only [hEj_prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 24 / 625)]; norm_num
    let G : Set (Fin 4 → EuclideanSpace ℝ (Fin 1)) :=
      {S | (∀ i : Fin 4, S i ∈ P₀.support → ∀ j : Fin 4, S j ∈ P₁.support →
          empDtm S (1 / 2) 2 (S i) < empDtm S (1 / 2) 2 (S j)) ∧
        (∀ x ∈ P₀.support, ∀ y ∈ P₁.support, empDtm S (1 / 2) 2 x < empDtm S (1 / 2) 2 y)}
    have hG_sub : G ⊆ E_unionᶜ := fun S hS hSE ↦ by
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hSE
      have hSi₀ : S i₀ ∈ P₀.support := by
        have h := hi₀ i₀ (Set.mem_univ i₀); dsimp only [E] at h; rwa [ite_eq_left rfl] at h
      let i₁ : Fin 4 := if i₀ = 0 then 1 else 0
      have hi₁_ne : i₁ ≠ i₀ := by dsimp [i₁]; fin_cases i₀ <;> decide
      have hother : ∀ j ≠ i₀, S j ∈ P₁.support := fun j hne ↦ by
        have h := hi₀ j (Set.mem_univ j); dsimp only [E] at h; rwa [ite_eq_right hne] at h
      have hSi₁ := hother i₁ hi₁_ne
      have hd_ge : ∀ j ≠ i₀, 40 ≤ dist (S i₀) (S j) := fun j hne ↦ by
        have hj := hother j hne; rw [hS₀] at hSi₀; rw [hS₁] at hj
        change (S i₀) 0 ∈ Set.Icc (-1) 1 at hSi₀; change (S j) 0 ∈ Set.Icc 41 42 at hj
        rw [dist_e1]
        exact (show 40 ≤ (S j) 0 - (S i₀) 0 by linarith [hSi₀.2, hj.1]).trans
          ((le_abs_self ((S j) 0 - (S i₀) 0)).trans (by rw [abs_sub_comm]))
      have hdtm_i₀ : 28 < empDtm S (1 / 2) 2 (S i₀) := by
        rw [empDtm_def, ProbabilityTheory.distanceToMeasure_empirical_eq_sum_of_mul S (S i₀)
          (k := 2) (by decide) (by decide)
          (by norm_num : ((2 : ℕ) : ℝ) = (1 / 2) * (Fintype.card (Fin 4) : ℝ))
          (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        have ho1 : 40 ≤ Fintype.orderStatistic ⟨1, by simp⟩
            (fun i : Fin 4 ↦ dist (S i₀) (S i)) := by
          refine le_of_not_gt fun hlt ↦ ?_; rw [Fintype.orderStatistic_lt_iff] at hlt
          have hsub : (Finset.univ.filter fun i : Fin 4 ↦ dist (S i₀) (S i) < 40) ⊆ {i₀} := by
            intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton]
            by_contra hne; linarith [hd_ge j hne]
          have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton i₀)
          simp only at hlt; omega
        have ho0_nn : 0 ≤ Fintype.orderStatistic ⟨0, by simp⟩
            (fun i : Fin 4 ↦ dist (S i₀) (S i)) := by
          obtain ⟨j, hj⟩ := Fintype.exists_eq_orderStatistic ⟨0, by simp⟩
            (fun i : Fin 4 ↦ dist (S i₀) (S i))
          rw [← hj]; exact dist_nonneg
        have hsum_ge : 1600 ≤ ∑ j : Fin 2,
            Fintype.orderStatistic (j.castLE (by decide : 2 ≤ 4))
              (fun i : Fin 4 ↦ dist (S i₀) (S i)) ^ (2 : ℝ) := by
          rw [Fin.sum_univ_two]
          have h1 : 1600 ≤ Fintype.orderStatistic ⟨1, by simp⟩
              (fun i : Fin 4 ↦ dist (S i₀) (S i)) ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
          exact le_add_of_nonneg_of_le (Real.rpow_nonneg ho0_nn 2) h1
        have hbase_gt : 28 ^ (2 : ℝ) < (2 : ℝ)⁻¹ * ∑ j : Fin 2,
            Fintype.orderStatistic (j.castLE (by decide : 2 ≤ 4))
              (fun i : Fin 4 ↦ dist (S i₀) (S i)) ^ (2 : ℝ) := by norm_num at *; linarith
        calc (28 : ℝ) = (28 ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by norm_num
          _ < _ := Real.rpow_lt_rpow (by norm_num) hbase_gt (by norm_num)
      have hdtm_i₁ : empDtm S (1 / 2) 2 (S i₁) ≤ 1 := by
        rw [empDtm_def]
        refine distanceToMeasure_le_of_le_measureReal (by norm_num) (by norm_num) zero_le_one ?_
        rw [empirical_real_closedBall_eq_card]
        have hsub : Finset.univ.erase i₀ ⊆ Finset.univ.filter
            (fun j : Fin 4 ↦ S j ∈ Metric.closedBall (S i₁) 1) := fun j hj ↦ by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ j, ?_⟩
          have hj1 := hother j (Finset.mem_erase.mp hj).1
          rw [hS₁] at hj1 hSi₁
          change (S j) 0 ∈ Set.Icc 41 42 at hj1; change (S i₁) 0 ∈ Set.Icc 41 42 at hSi₁
          rw [Metric.mem_closedBall, dist_e1, abs_le]
          exact ⟨by linarith [hj1.1, hSi₁.2], by linarith [hj1.2, hSi₁.1]⟩
        have hcard : (3 : ℝ) ≤ ((Finset.univ.filter
            (fun j : Fin 4 ↦ S j ∈ Metric.closedBall (S i₁) 1)).card : ℝ) := by
          exact_mod_cast (by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
            Fintype.card_fin] : 3 = (Finset.univ.erase i₀).card).trans_le
            (Finset.card_le_card hsub)
        linarith
      linarith [hS.1 i₀ hSi₀ i₁ hSi₁]
    have hG_le : μ4.real G ≤ 529 / 625 := (measureReal_mono hG_sub).trans_eq (by
      rw [measureReal_compl (MeasurableSet.iUnion hE_meas), probReal_univ, hE_union_prob]; norm_num)
    exact ⟨P, P₀, P₁, a, hP₀, hP₁, hmix, hA0', hA2, hP_A1, heta, hzone_alpha, hzone_beta,
      hG_le.trans_lt (by norm_num)⟩
  · intro d n P P₀ P₁ _ _ hmix hA0
    rw [assumptionA0_def] at hA0; rw [isHuberMixture_def] at hmix; rcases hmix with ⟨_, _, rfl⟩
    simp only [sub_zero, ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul, add_zero]
    have hP₀S₁ : P₀ P₁.support = 0 := measure_mono_null
      (Set.subset_compl_comm.mp hA0.2.subset_compl_right) (Measure.measure_compl_support (μ := P₀))
    have hsub : {S : Fin n → EuclideanSpace ℝ (Fin d) | ∃ i : Fin n, S i ∈ P₁.support} =
        ⋃ i : Fin n, (fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ S i) ⁻¹' P₁.support := by
      ext S; simp
    rw [measureReal_def, hsub]
    have hnull : (Measure.pi fun _ : Fin n ↦ P₀)
        (⋃ i : Fin n, (fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ S i) ⁻¹' P₁.support) = 0 := by
      refine measure_iUnion_null fun i ↦ ?_
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P₀) i
      rw [hmp.measure_preimage Measure.isClosed_support.measurableSet.nullMeasurableSet, hP₀S₁]
    rw [hnull, ENNReal.toReal_zero]

end FiniteSampleErrata

end Papers.arxiv_1907_03813

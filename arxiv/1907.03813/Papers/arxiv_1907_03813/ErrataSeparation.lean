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

/-!
# Counterexamples for DTM Anomaly Separation and Threshold Formulas (`arXiv:1907.03813v1`)

Formal disproofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for the
deterministic anomaly-separation statement discrepancies in Section 3.3 of Gu, Akoglu, and Rinaldo
(*Statistical Analysis of Nearest Neighbor Methods for Anomaly Detection*, `arXiv:1907.03813v1`).

## Main declarations

- `Papers.arxiv_1907_03813.erratum_prop36_literal_g0`
- `Papers.arxiv_1907_03813.erratum_prop36_a2_existential`
- `Papers.arxiv_1907_03813.erratum_prop36_requires_m_le_one_sub_eps`
- `Papers.arxiv_1907_03813.erratum_prop36_nonstrict_safetyZoneLe`
- `Papers.arxiv_1907_03813.erratum_remark_neg_exponent`

## Source correspondence

From `main.tex` (`arXiv:1907.03813v1`):
- Assumption `(A2)` (`main.tex:243`) and Proposition 3.6 (`main.tex:319–340`):
  `erratum_prop36_literal_g0`, `erratum_prop36_a2_existential`,
  `erratum_prop36_requires_m_le_one_sub_eps`, `erratum_prop36_nonstrict_safetyZoneLe`.
- Full-support remark (`main.tex:347–350`): `erratum_remark_neg_exponent`.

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

private def iccSet1 (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b}

private lemma unifIcc_real_closedBall {a b : ℝ} (hab : a < b) (x : EuclideanSpace ℝ (Fin 1))
    (r : ℝ) :
    (unifIntervalMeasure a b hab).real (Metric.closedBall x r) =
      max (min (x 0 + r) b - max (x 0 - r) a) 0 / (b - a) := by
  rw [unifIntervalMeasure_real_closedBall hab x r, max_comm, min_comm b (x 0 + r),
    max_comm a (x 0 - r), inv_mul_eq_div]

private lemma smul_support_eq {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (μ : Measure E) : (c • μ).support = μ.support := by
  ext x; simp only [Measure.mem_support_iff_forall, smul_apply, smul_eq_mul, pos_iff_ne_zero,
    ne_eq, mul_eq_zero, not_or]; simp [hc0]

private lemma dirac_support_eq {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (y : E) : (Measure.dirac y).support = {y} := by
  ext x; rw [Measure.mem_support_iff_forall, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ by_contra fun hne ↦ ?_, fun h U hU ↦ ?_⟩
  · have hpos := hx ({y}ᶜ) (isOpen_compl_singleton.mem_nhds hne)
    rw [Measure.dirac_apply' y isOpen_compl_singleton.measurableSet,
      Set.indicator_of_notMem (by simp)] at hpos; exact lt_irrefl 0 hpos
  · obtain ⟨V, hVU, hVopen, hyV⟩ := mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    rw [Measure.dirac_apply' y hVopen.measurableSet, Set.indicator_of_mem (h ▸ hyV)]
    exact zero_lt_one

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

private lemma supportDist_iccSet1 {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    (hsep : b₀ ≤ a₁) : supportDist (iccSet1 a₀ b₀) (iccSet1 a₁ b₁) = a₁ - b₀ := by
  refine le_antisymm ?_ ?_
  · refine (supportDist_le_dist (by simp [iccSet1, toE1_apply, h₀] : toE1 b₀ ∈ iccSet1 a₀ b₀)
      (by simp [iccSet1, toE1_apply, h₁] : toE1 a₁ ∈ iccSet1 a₁ b₁)).trans_eq ?_
    rw [dist_e1, toE1_apply, toE1_apply, abs_of_nonpos (sub_nonpos.mpr hsep), neg_sub]
  · rw [supportDist_def]
    refine le_csInf ⟨dist (toE1 b₀) (toE1 a₁), ⟨toE1 b₀, toE1 a₁⟩,
      ⟨by simp [iccSet1, toE1_apply, h₀], by simp [iccSet1, toE1_apply, h₁]⟩, rfl⟩ ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; dsimp only; rw [dist_e1]
    exact (show a₁ - b₀ ≤ y 0 - x 0 by linarith [hx.2, hy.1]).trans
      ((le_abs_self (y 0 - x 0)).trans (by rw [abs_sub_comm]))

private lemma prop36_std_pair {a₁ b₁ : ℝ} (ha₁ : 1 < a₁) (h₁ : a₁ < b₁) :
    let P₀ := unifIntervalMeasure (-1) 1 (by norm_num)
    let P₁ := unifIntervalMeasure a₁ b₁ h₁
    IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧ P₀.support = iccSet1 (-1) 1 ∧
      P₁.support = iccSet1 a₁ b₁ ∧ AssumptionA0 P₀ P₁ ∧ AssumptionA2 P₀ 1 (fun _ ↦ 1 / 2) ∧
      supportDist P₀.support P₁.support = a₁ - 1 := by
  intro P₀ P₁
  have hS₀ : P₀.support = iccSet1 (-1) 1 := support_unifIntervalMeasure (by norm_num)
  have hS₁ : P₁.support = iccSet1 a₁ b₁ := support_unifIntervalMeasure h₁
  have hA0 : AssumptionA0 P₀ P₁ := by
    rw [assumptionA0_def]
    refine ⟨isCompact_support_unifIntervalMeasure (by norm_num),
      Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_⟩
    rw [hS₀] at hx0; rw [hS₁] at hx1
    change x 0 ∈ Set.Icc (-1) 1 at hx0; change x 0 ∈ Set.Icc a₁ b₁ at hx1
    linarith [hx0.2, hx1.1, ha₁]
  have hA2 : AssumptionA2 P₀ 1 (fun _ ↦ 1 / 2) := by
    have h := unifIntervalMeasure_assumptionA2 (a := -1) (b := 1) (by norm_num)
    rwa [show ((1 : ℝ) - (-1))⁻¹ = 1 / 2 by norm_num] at h
  exact ⟨isProbabilityMeasure_unifIntervalMeasure (by norm_num),
    isProbabilityMeasure_unifIntervalMeasure h₁, hS₀, hS₁, hA0, hA2,
    by rw [hS₀, hS₁, supportDist_iccSet1 (by norm_num) h₁.le ha₁.le]⟩

private lemma prop36_q2_dtm_bound :
    let P₀ := unifIntervalMeasure (-1) 1 (by norm_num)
    let P₁ := unifIntervalMeasure 11 12 (by norm_num)
    let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
      ENNReal.ofReal (1 - 1 / 100) • P₀ + ENNReal.ofReal (1 / 100) • P₁
    let y : EuclideanSpace ℝ (Fin 1) := toE1 (23 / 2)
    IsHuberMixture P P₀ P₁ (1 / 100) ∧ y ∈ P₁.support ∧
      ProbabilityTheory.distanceToMeasure P (1 / 2) 2 y ≤ 12 := by
  intro P₀ P₁ P y
  have hP₀ := isProbabilityMeasure_unifIntervalMeasure (by norm_num : (-1 : ℝ) < 1)
  have hP₁ := isProbabilityMeasure_unifIntervalMeasure (by norm_num : (11 : ℝ) < 12)
  have hmix : IsHuberMixture P P₀ P₁ (1 / 100) := by
    rw [isHuberMixture_def]; exact ⟨by norm_num, by norm_num, rfl⟩
  have hP := hmix.isProbabilityMeasure
  have hy_supp : y ∈ P₁.support := by
    rw [support_unifIntervalMeasure (by norm_num)]; simp [y, toE1_apply]; norm_num
  refine ⟨hmix, hy_supp, distanceToMeasure_le_of_le_measureReal (by norm_num) (by norm_num)
    (by norm_num) ?_⟩
  rw [hmix.real_apply, show P₀.real (Metric.closedBall y 12) = 3 / 4 by
    rw [unifIcc_real_closedBall (by norm_num)]; simp [y, toE1_apply]; norm_num]
  linarith [measureReal_nonneg (μ := P₁) (s := Metric.closedBall y 12)]

end Helpers

section SeparationErrata

/-- `paperThresholdG0` omits the `1 / q` exponent on the DTM term, causing separation to fail for
finite `1 ≤ q < ∞` even under `AssumptionA0`, repaired `AssumptionA2` (`∀ r > 0`), and
`m ≤ 1 - ε`. -/
theorem erratum_prop36_literal_g0 :
    ∃ (P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin 1))) (a : EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : ℝ → ℝ) (z₀ : ℝ),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      IsHuberMixture P P₀ P₁ (1 / 100) ∧
      AssumptionA0 P₀ P₁ ∧ AssumptionA2 P₀ 1 a ∧
      0 < z₀ ∧ MonotoneOn g (Set.Ico 0 z₀) ∧ (∀ z ≥ z₀, g z₀ ≤ g z) ∧
      (∀ x ∈ P₀.support, a x = g (Metric.infDist x (frontier P₀.support))) ∧
      supportDist P₀.support P₁.support = 10 ∧
      paperThresholdG0 (1 / 100) (1 / 2) 1 2 10 97 ≤ g z₀ ∧
      P₀.support.Nonempty ∧ P₁.support.Nonempty ∧
      ∃ x ∈ safetyZoneLe P₀.support a (paperThresholdG0 (1 / 100) (1 / 2) 1 2 10 97),
        ∃ y ∈ P₁.support,
          ProbabilityTheory.distanceToMeasure P (1 / 2) 2 y <
            ProbabilityTheory.distanceToMeasure P (1 / 2) 2 x + 97 := by
  obtain ⟨hP₀, hP₁, hS₀, _, hA0, hA2, heta⟩ :=
    prop36_std_pair (a₁ := 11) (b₁ := 12) (by norm_num) (by norm_num)
  obtain ⟨hmix, hy_supp, hy_dtm⟩ := prop36_q2_dtm_bound
  have hg₀_lt : paperThresholdG0 (1 / 100) (1 / 2) 1 2 10 97 < 1 / 2 := by
    rw [paperThresholdG0_def]; simp only [ENNReal.ofNat_ne_top, ↓reduceIte, ENNReal.toReal_ofNat]
    rw [show ((1 + 2 : ℝ) / 1) * ((1 / 2 - 1 / 100) / (1 / 2) * 10 ^ (2 : ℝ) - 97) = 3 by
        norm_num,
      show (3 : ℝ) ^ (-(1 : ℝ) / 2) = (√3)⁻¹ by
        rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
          ← Real.sqrt_eq_rpow],
      show (1 / 2 : ℝ) / (1 - 1 / 100) * (√3)⁻¹ = (50 / 99 : ℝ) / √3 by ring,
      div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
    have hsqrt : (100 / 99 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hx_supp : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      (unifIntervalMeasure (-1) 1 (by norm_num)).support := by
    rw [hS₀]; simp [iccSet1]
  refine ⟨_, _, _, fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, 1, hP₀, hP₁, hmix, hA0, hA2,
    one_pos, monotoneOn_const, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, by norm_num at heta; exact heta,
    hg₀_lt.le, ⟨0, hx_supp⟩, ⟨_, hy_supp⟩, 0, mem_safetyZoneLe_iff.mpr ⟨hx_supp, hg₀_lt.le⟩,
    _, hy_supp, ?_⟩
  linarith [ProbabilityTheory.distanceToMeasure_nonneg
    (ENNReal.ofReal (1 - 1 / 100) • unifIntervalMeasure (-1) 1 (by norm_num) +
      ENNReal.ofReal (1 / 100) • unifIntervalMeasure 11 12 (by norm_num))
    (1 / 2) 2 0]

/-- Existential `(A2)` (`AssumptionA2Lit`, quantifying `∃ r > 0`) is too weak to imply DTM
anomaly separation even using `sharpThresholdG0`, `m ≤ 1 - ε`, and positive margin `0 < η - h`. -/
theorem erratum_prop36_a2_existential :
    ∃ (P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin 1))) (a : EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : ℝ → ℝ) (z₀ : ℝ),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      IsHuberMixture P P₀ P₁ (1 / 100) ∧ AssumptionA0 P₀ P₁ ∧ AssumptionA2Lit P₀ 1 a ∧
      0 < z₀ ∧ MonotoneOn g (Set.Ico 0 z₀) ∧ (∀ z ≥ z₀, g z₀ ≤ g z) ∧
      (∀ x ∈ P₀.support, a x = g (Metric.infDist x (frontier P₀.support))) ∧
      supportDist P₀.support P₁.support = 9 ∧
      sharpThresholdG0 (1 / 100) (1 / 2) 1 ⊤ 9 3 ≤ g z₀ ∧
      P₀.support.Nonempty ∧ P₁.support.Nonempty ∧
      ∃ x ∈ safetyZone P₀.support a (sharpThresholdG0 (1 / 100) (1 / 2) 1 ⊤ 9 3),
        ∃ y ∈ P₁.support,
          ProbabilityTheory.distanceToMeasure P (1 / 2) ⊤ y <
            ProbabilityTheory.distanceToMeasure P (1 / 2) ⊤ x + 3 := by
  let Uₐ := unifIntervalMeasure (-10) (-9) (by norm_num)
  let U_b := unifIntervalMeasure 0 1 (by norm_num)
  let P₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ENNReal.ofReal (1 / 10) • Uₐ + ENNReal.ofReal (9 / 10) • U_b
  let P₁ := unifIntervalMeasure 10 11 (by norm_num)
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ENNReal.ofReal (1 - 1 / 100) • P₀ + ENNReal.ofReal (1 / 100) • P₁
  have hUₐ := isProbabilityMeasure_unifIntervalMeasure (by norm_num : (-10 : ℝ) < -9)
  have hU_b := isProbabilityMeasure_unifIntervalMeasure (by norm_num : (0 : ℝ) < 1)
  have hP₀ := two_measure_mixture_prob (μ₀ := Uₐ) (μ₁ := U_b) (w₀ := 1 / 10) (w₁ := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  have hP₁ := isProbabilityMeasure_unifIntervalMeasure (by norm_num : (10 : ℝ) < 11)
  have hmix : IsHuberMixture P P₀ P₁ (1 / 100) := by
    rw [isHuberMixture_def]; exact ⟨by norm_num, by norm_num, rfl⟩
  have hP := hmix.isProbabilityMeasure
  have hS₀ : P₀.support = iccSet1 (-10) (-9) ∪ iccSet1 0 1 := by
    rw [Measure.support_add, smul_support_eq (ENNReal.ofReal_pos.mpr (by norm_num)).ne',
      smul_support_eq (ENNReal.ofReal_pos.mpr (by norm_num)).ne',
      support_unifIntervalMeasure (by norm_num), support_unifIntervalMeasure (by norm_num)]
    rfl
  have hS₁ : P₁.support = iccSet1 10 11 := support_unifIntervalMeasure (by norm_num)
  have hA0 : AssumptionA0 P₀ P₁ := by
    rw [assumptionA0_def]
    refine ⟨?_, Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_⟩
    · rw [Measure.support_add, smul_support_eq (ENNReal.ofReal_pos.mpr (by norm_num)).ne',
        smul_support_eq (ENNReal.ofReal_pos.mpr (by norm_num)).ne']
      exact (isCompact_support_unifIntervalMeasure (by norm_num)).union
        (isCompact_support_unifIntervalMeasure (by norm_num))
    · rw [hS₀] at hx0; rw [hS₁] at hx1
      rcases hx0 with hx0 | hx0 <;> linarith [hx0.2, hx1.1]
  have hA2_lit : AssumptionA2Lit P₀ 1 (fun _ ↦ 100) := by
    rw [assumptionA2Lit_def]; refine ⟨one_pos, fun x hx ↦ ⟨by norm_num, 12, by norm_num, ?_⟩⟩
    rw [hS₀] at hx; have hxb : x 0 ∈ Set.Icc (-10 : ℝ) 1 := by
      rcases hx with hx | hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [two_measure_mixture_real_apply Uₐ U_b (by norm_num) (by norm_num),
      show Uₐ.real (Metric.closedBall x 12) = 1 by
        rw [unifIcc_real_closedBall (by norm_num),
          min_eq_right (by linarith [hxb.1] : -9 ≤ x 0 + 12),
          max_eq_right (by linarith [hxb.2] : x 0 - 12 ≤ -10)]; norm_num,
      show U_b.real (Metric.closedBall x 12) = 1 by
        rw [unifIcc_real_closedBall (by norm_num),
          min_eq_right (by linarith [hxb.1] : 1 ≤ x 0 + 12),
          max_eq_right (by linarith [hxb.2] : x 0 - 12 ≤ 0)]; norm_num]
    norm_num
  have hm0 : toE1 1 ∈ iccSet1 (-10) (-9) ∪ iccSet1 0 1 := Or.inr (by simp [iccSet1, toE1_apply])
  have hm1 : toE1 10 ∈ iccSet1 10 11 := by simp [iccSet1, toE1_apply]; norm_num
  have heta : supportDist P₀.support P₁.support = 9 := by
    rw [hS₀, hS₁]
    refine le_antisymm ((supportDist_le_dist hm0 hm1).trans_eq
      (by rw [dist_e1, toE1_apply, toE1_apply]; norm_num)) ?_
    rw [supportDist_def]
    refine le_csInf ⟨dist (toE1 1) (toE1 10), ⟨toE1 1, toE1 10⟩, ⟨hm0, hm1⟩, rfl⟩ ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; dsimp only; rw [dist_e1]
    have hx2 : x 0 ≤ 1 := by rcases hx with hx | hx <;> linarith [hx.2]
    exact (show 9 ≤ y 0 - x 0 by linarith [hy.1]).trans
      ((le_abs_self (y 0 - x 0)).trans (by rw [abs_sub_comm]))
  have hg₀_lt : sharpThresholdG0 (1 / 100) (1 / 2) 1 ⊤ 9 3 < 100 := by
    rw [sharpThresholdG0_def]; simp only [↓reduceIte]; norm_num
  let x : EuclideanSpace ℝ (Fin 1) := toE1 (-10); let y : EuclideanSpace ℝ (Fin 1) := toE1 10
  have hx_supp : x ∈ P₀.support := by rw [hS₀]; left; simp [iccSet1, x, toE1_apply]; norm_num
  have hy_supp : y ∈ P₁.support := by rw [hS₁]; exact hm1
  have hx_dtm : 9.9 < ProbabilityTheory.distanceToMeasure P (1 / 2) ⊤ x := by
    rw [ProbabilityTheory.distanceToMeasure_top (by norm_num) (by norm_num)]
    refine ProbabilityTheory.lt_of_measureReal_lt_nnRadius (by norm_num) (by norm_num) ?_
    rw [hmix.real_apply, two_measure_mixture_real_apply Uₐ U_b (by norm_num) (by norm_num),
      show U_b.real (Metric.closedBall x 9.9) = 0 by
        rw [unifIcc_real_closedBall (by norm_num)]; simp [x, toE1_apply]; norm_num,
      show P₁.real (Metric.closedBall x 9.9) = 0 by
        rw [unifIcc_real_closedBall (by norm_num)]; simp [x, toE1_apply]; norm_num]
    linarith [measureReal_le_one (μ := Uₐ) (s := Metric.closedBall x 9.9)]
  have hy_dtm : ProbabilityTheory.distanceToMeasure P (1 / 2) ⊤ y ≤ 10 := by
    refine distanceToMeasure_le_of_le_measureReal (by norm_num) (by norm_num) (by norm_num) ?_
    rw [hmix.real_apply, two_measure_mixture_real_apply Uₐ U_b (by norm_num) (by norm_num),
      show U_b.real (Metric.closedBall y 10) = 1 by
        rw [unifIcc_real_closedBall (by norm_num)]; simp [y, toE1_apply]; norm_num]
    linarith [measureReal_nonneg (μ := Uₐ) (s := Metric.closedBall y 10),
      measureReal_nonneg (μ := P₁) (s := Metric.closedBall y 10)]
  refine ⟨P, P₀, P₁, fun _ ↦ 100, fun _ ↦ 100, 1, hP₀, hP₁, hmix, hA0, hA2_lit,
    one_pos, monotoneOn_const, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, heta, hg₀_lt.le, ⟨x, hx_supp⟩,
    ⟨y, hy_supp⟩, x, mem_safetyZone_iff.mpr ⟨hx_supp, hg₀_lt⟩, y, hy_supp, ?_⟩
  linarith

/-- Anomaly separation requires the additional constraint `m ≤ 1 - ε` (not merely `m > ε`):
for `ε = 1 / 2` and `m = 3 / 4` (`m > 1 - ε`), all remaining standing and local hypotheses
(including repaired `AssumptionA2`, `q = ⊤`, `sharpThresholdG0`, and `0 < η - h`) hold, yet
separation fails. -/
theorem erratum_prop36_requires_m_le_one_sub_eps :
    ∃ (P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin 1))) (a : EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : ℝ → ℝ) (z₀ : ℝ),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      IsHuberMixture P P₀ P₁ (1 / 2) ∧ AssumptionA0 P₀ P₁ ∧ AssumptionA2 P₀ 1 a ∧
      0 < z₀ ∧ MonotoneOn g (Set.Ico 0 z₀) ∧ (∀ z ≥ z₀, g z₀ ≤ g z) ∧
      (∀ x ∈ P₀.support, a x = g (Metric.infDist x (frontier P₀.support))) ∧
      supportDist P₀.support P₁.support = 10 ∧
      sharpThresholdG0 (1 / 2) (3 / 4) 1 ⊤ 10 1 ≤ g z₀ ∧
      P₀.support.Nonempty ∧ P₁.support.Nonempty ∧
      ∃ x ∈ safetyZone P₀.support a (sharpThresholdG0 (1 / 2) (3 / 4) 1 ⊤ 10 1),
        ∃ y ∈ P₁.support,
          ProbabilityTheory.distanceToMeasure P (3 / 4) ⊤ y <
            ProbabilityTheory.distanceToMeasure P (3 / 4) ⊤ x + 1 := by
  obtain ⟨hP₀, hP₁, hS₀, hS₁, hA0, hA2, heta⟩ :=
    prop36_std_pair (a₁ := 11) (b₁ := 12) (by norm_num) (by norm_num)
  let P₀ := unifIntervalMeasure (-1) 1 (by norm_num)
  let P₁ := unifIntervalMeasure 11 12 (by norm_num)
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ENNReal.ofReal (1 - 1 / 2) • P₀ + ENNReal.ofReal (1 / 2) • P₁
  have hmix : IsHuberMixture P P₀ P₁ (1 / 2) := by
    rw [isHuberMixture_def]; exact ⟨by norm_num, by norm_num, rfl⟩
  have hP := hmix.isProbabilityMeasure
  have hg₀_lt : sharpThresholdG0 (1 / 2) (3 / 4) 1 ⊤ 10 1 < 1 / 2 := by
    rw [sharpThresholdG0_def]; simp only [↓reduceIte]; norm_num
  let y : EuclideanSpace ℝ (Fin 1) := toE1 11
  have hx_supp : (0 : EuclideanSpace ℝ (Fin 1)) ∈ P₀.support := by rw [hS₀]; simp [iccSet1]
  have hy_supp : y ∈ P₁.support := by rw [hS₁]; simp [iccSet1, y, toE1_apply]; norm_num
  have hx_dtm : 11 < ProbabilityTheory.distanceToMeasure P (3 / 4) ⊤ 0 := by
    rw [ProbabilityTheory.distanceToMeasure_top (by norm_num) (by norm_num)]
    refine ProbabilityTheory.lt_of_measureReal_lt_nnRadius (by norm_num) (by norm_num) ?_
    rw [hmix.real_apply, unifIcc_real_closedBall (by norm_num),
      unifIcc_real_closedBall (by norm_num)]; norm_num
  have hy_dtm : ProbabilityTheory.distanceToMeasure P (3 / 4) ⊤ y ≤ 11 := by
    refine distanceToMeasure_le_of_le_measureReal (by norm_num) (by norm_num) (by norm_num) ?_
    rw [hmix.real_apply, unifIcc_real_closedBall (by norm_num),
      unifIcc_real_closedBall (by norm_num)]; simp [y, toE1_apply]; norm_num
  refine ⟨P, P₀, P₁, fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, 1, hP₀, hP₁, hmix, hA0, hA2,
    one_pos, monotoneOn_const, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, by norm_num at heta; exact heta,
    hg₀_lt.le, ⟨0, hx_supp⟩, ⟨y, hy_supp⟩, 0, mem_safetyZone_iff.mpr ⟨hx_supp, hg₀_lt⟩, y,
    hy_supp, ?_⟩
  linarith

/-- On the non-strict safety zone `safetyZoneLe`, the strict inequality `d(x) + h < d(y)` can
attain equality even when all repaired hypotheses (including `AssumptionA2`, `m ≤ 1 - ε`, and
`sharpThresholdG0`) hold. -/
theorem erratum_prop36_nonstrict_safetyZoneLe :
    ∃ (P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin 1))) (a : EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : ℝ → ℝ) (z₀ : ℝ),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      IsHuberMixture P P₀ P₁ 0 ∧ AssumptionA0 P₀ P₁ ∧ AssumptionA2 P₀ 1 a ∧
      0 < z₀ ∧ MonotoneOn g (Set.Ico 0 z₀) ∧ (∀ z ≥ z₀, g z₀ ≤ g z) ∧
      (∀ x ∈ P₀.support, a x = g (Metric.infDist x (frontier P₀.support))) ∧
      supportDist P₀.support P₁.support = 12 ∧
      sharpThresholdG0 0 (1 / 2) 1 ⊤ 12 10 ≤ g z₀ ∧
      P₀.support.Nonempty ∧ P₁.support.Nonempty ∧
      ∃ x ∈ safetyZoneLe P₀.support a (sharpThresholdG0 0 (1 / 2) 1 ⊤ 12 10),
        ∃ y ∈ P₁.support,
          ProbabilityTheory.distanceToMeasure P (1 / 2) ⊤ x + 10 =
            ProbabilityTheory.distanceToMeasure P (1 / 2) ⊤ y ∧
          ¬ (ProbabilityTheory.distanceToMeasure P (1 / 2) ⊤ x + 10 <
            ProbabilityTheory.distanceToMeasure P (1 / 2) ⊤ y) := by
  classical
  let U := unifIntervalMeasure (-2) 0 (by norm_num)
  let D₀ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
  let P₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ENNReal.ofReal (1 / 2) • D₀ + ENNReal.ofReal (1 / 2) • U
  let P₁ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac (toE1 12)
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ENNReal.ofReal (1 - 0) • P₀ + ENNReal.ofReal 0 • P₁
  have hU := isProbabilityMeasure_unifIntervalMeasure (by norm_num : (-2 : ℝ) < 0)
  have hP₀ := two_measure_mixture_prob (μ₀ := D₀) (μ₁ := U) (w₀ := 1 / 2) (w₁ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hP₁ : IsProbabilityMeasure P₁ := inferInstance
  have hmix : IsHuberMixture P P₀ P₁ 0 := by
    rw [isHuberMixture_def]; exact ⟨le_rfl, zero_lt_one, rfl⟩
  have hP := hmix.isProbabilityMeasure; have hP_eq : P = P₀ := by simp [P]
  have hS₀ : P₀.support = iccSet1 (-2) 0 := by
    rw [Measure.support_add, smul_support_eq (ENNReal.ofReal_pos.mpr (by norm_num)).ne',
      smul_support_eq (ENNReal.ofReal_pos.mpr (by norm_num)).ne', dirac_support_eq,
      support_unifIntervalMeasure (by norm_num)]
    exact Set.union_eq_self_of_subset_left (by simp)
  have hS₁ : P₁.support = {toE1 12} := dirac_support_eq (toE1 12)
  have hA0 : AssumptionA0 P₀ P₁ := by
    rw [assumptionA0_def]
    refine ⟨?_, Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_⟩
    · rw [hS₀]
      have hsub : iccSet1 (-2) 0 = (unifIntervalMeasure (-2) 0 (by norm_num)).support :=
        (support_unifIntervalMeasure (by norm_num)).symm
      rw [hsub]; exact isCompact_support_unifIntervalMeasure (by norm_num)
    · rw [hS₀] at hx0; rw [hS₁, Set.mem_singleton_iff] at hx1; rw [hx1] at hx0
      simp only [iccSet1, Set.mem_ofPred_eq, toE1_apply, Set.mem_Icc] at hx0; linarith [hx0.2]
  have hP₀_eval : ∀ x r, P₀.real (Metric.closedBall x r) =
      (1 / 2) * D₀.real (Metric.closedBall x r) + (1 / 2) * U.real (Metric.closedBall x r) :=
    fun x r ↦ two_measure_mixture_real_apply D₀ U (by norm_num) (by norm_num) _
  have hD_eval : ∀ x r, D₀.real (Metric.closedBall x r) =
      if (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall x r then 1 else 0 := fun x r ↦ by
    rw [measureReal_def, Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet]
    by_cases h : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall x r <;> simp [h]
  have hA2_U := unifIntervalMeasure_assumptionA2 (a := -2) (b := 0) (by norm_num)
  rw [assumptionA2_def] at hA2_U
  have hA2 : AssumptionA2 P₀ 1 (fun _ ↦ 1 / 4) := by
    rw [assumptionA2_def]; refine ⟨one_pos, fun x hx ↦ ⟨by norm_num, fun r hr ↦ ?_⟩⟩
    rw [hS₀] at hx
    have hxU : x ∈ U.support :=
      (support_unifIntervalMeasure (by norm_num : (-2 : ℝ) < 0)).symm ▸ hx
    have hU_bd := (hA2_U.2 x hxU).2 r hr
    rw [show ((0 : ℝ) - (-2))⁻¹ = 1 / 2 by norm_num, Real.rpow_one] at hU_bd
    rw [hP₀_eval, Real.rpow_one]
    rcases le_or_gt 1 ((1 / 2 : ℝ) * r) with hle | hlt
    · change x ∈ iccSet1 (-2) 0 at hx
      simp only [iccSet1, Set.mem_ofPred_eq] at hx
      have hUr : U.real (Metric.closedBall x r) = 1 := by
        rw [unifIcc_real_closedBall (by norm_num), min_eq_right (by linarith [hx.1] : 0 ≤ x 0 + r),
          max_eq_right (by linarith [hx.2] : x 0 - r ≤ -2)]; norm_num
      have h0in : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall x r := by
        rw [Metric.mem_closedBall, dist_e1, PiLp.zero_apply, zero_sub, abs_neg, abs_le]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [hUr, hD_eval]; simp only [h0in, ↓reduceIte]; norm_num
    · rw [min_eq_right hlt.le] at hU_bd
      linarith [min_le_right (1 : ℝ) ((1 / 4 : ℝ) * r),
        measureReal_nonneg (μ := D₀) (s := Metric.closedBall x r)]
  have heta : supportDist P₀.support P₁.support = 12 := by
    rw [hS₀, hS₁]; refine le_antisymm ?_ ?_
    · refine (supportDist_le_dist (by simp [iccSet1] : (0 : EuclideanSpace ℝ (Fin 1)) ∈
          iccSet1 (-2) 0) (Set.mem_singleton (toE1 12))).trans_eq ?_
      rw [dist_e1, PiLp.zero_apply, toE1_apply]; norm_num
    · rw [supportDist_def]
      refine le_csInf ⟨dist (0 : EuclideanSpace ℝ (Fin 1)) (toE1 12),
        ⟨0, toE1 12⟩, ⟨by simp [iccSet1], rfl⟩, rfl⟩ ?_
      rintro _ ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩; dsimp only at hx' hy' ⊢
      rw [Set.mem_singleton_iff] at hy'; rw [hy', dist_e1, toE1_apply]
      exact (show 12 ≤ 12 - x' 0 by linarith [hx'.2]).trans
        ((le_abs_self (12 - x' 0)).trans (by rw [abs_sub_comm]))
  have hg₀_eq : sharpThresholdG0 0 (1 / 2) 1 ⊤ 12 10 = 1 / 4 := by
    rw [sharpThresholdG0_def]; simp only [↓reduceIte]; norm_num
  let x : EuclideanSpace ℝ (Fin 1) := toE1 (-2); let y : EuclideanSpace ℝ (Fin 1) := toE1 12
  have hx_supp : x ∈ P₀.support := by rw [hS₀]; simp [iccSet1, x, toE1_apply]
  have hy_supp : y ∈ P₁.support := by rw [hS₁]; rfl
  have hx_dtm : ProbabilityTheory.distanceToMeasure P (1 / 2) ⊤ x = 2 := by
    rw [ProbabilityTheory.distanceToMeasure_top (by norm_num) (by norm_num), hP_eq]
    refine le_antisymm ?_ (le_of_not_gt fun hlt ↦ ?_)
    · refine ProbabilityTheory.nnRadius_le_of_le_measureReal (by norm_num) ?_
      have h0in : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall x 2 := by
        rw [Metric.mem_closedBall, dist_e1, PiLp.zero_apply, show x 0 = -2 from rfl]; norm_num
      rw [hP₀_eval, hD_eval, unifIcc_real_closedBall (by norm_num), show x 0 = -2 from rfl]
      simp only [h0in, ↓reduceIte]; norm_num
    · have hmass := ProbabilityTheory.le_measureReal_closedBall_nnRadius (P := P₀)
        (p := 1 / 2) (by norm_num) x
      let r := ProbabilityTheory.nnRadius P₀ (1 / 2) x
      have h0notin : (0 : EuclideanSpace ℝ (Fin 1)) ∉ Metric.closedBall x r := by
        simp only [Metric.mem_closedBall, dist_e1, PiLp.zero_apply, show x 0 = -2 from rfl,
          zero_sub, neg_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact not_le_of_gt hlt
      have hUr : U.real (Metric.closedBall x r) < 1 := by
        rw [unifIcc_real_closedBall (by norm_num), show x 0 = -2 from rfl,
          min_eq_left (by linarith : -2 + r ≤ 0),
          max_eq_right (by linarith [ProbabilityTheory.nnRadius_nonneg P₀ (1 / 2) x] :
            -2 - r ≤ -2),
          div_lt_one (by norm_num), max_lt_iff]
        exact ⟨by linarith, by norm_num⟩
      rw [hP₀_eval, hD_eval, ite_eq_right h0notin] at hmass; linarith
  have hy_dtm : ProbabilityTheory.distanceToMeasure P (1 / 2) ⊤ y = 12 := by
    rw [ProbabilityTheory.distanceToMeasure_top (by norm_num) (by norm_num), hP_eq]
    refine le_antisymm ?_ (le_of_not_gt fun hlt ↦ ?_)
    · refine ProbabilityTheory.nnRadius_le_of_le_measureReal (by norm_num) ?_
      have h0in : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall y 12 := by
        rw [Metric.mem_closedBall, dist_e1, PiLp.zero_apply, show y 0 = 12 from rfl]; norm_num
      rw [hP₀_eval, hD_eval]; simp only [h0in, ↓reduceIte]
      linarith [measureReal_nonneg (μ := U) (s := Metric.closedBall y 12)]
    · have hmass := ProbabilityTheory.le_measureReal_closedBall_nnRadius (P := P₀)
        (p := 1 / 2) (by norm_num) y
      let r := ProbabilityTheory.nnRadius P₀ (1 / 2) y
      have h0notin : (0 : EuclideanSpace ℝ (Fin 1)) ∉ Metric.closedBall y r := by
        simp only [Metric.mem_closedBall, dist_e1, PiLp.zero_apply, show y 0 = 12 from rfl,
          zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12)]; exact not_le_of_gt hlt
      have hUr : U.real (Metric.closedBall y r) = 0 := by
        rw [unifIcc_real_closedBall (by norm_num)]
        have : min (y 0 + r) 0 - max (y 0 - r) (-2) ≤ 0 := by
          rw [show y 0 = 12 from rfl]; linarith [min_le_right (12 + r) 0, le_max_left (12 - r) (-2)]
        rw [max_eq_right this, zero_div]
      rw [hP₀_eval, hD_eval, ite_eq_right h0notin, hUr] at hmass; norm_num at hmass
  have heq : ProbabilityTheory.distanceToMeasure P (1 / 2) ⊤ x + 10 =
      ProbabilityTheory.distanceToMeasure P (1 / 2) ⊤ y := by rw [hx_dtm, hy_dtm]; norm_num
  refine ⟨P, P₀, P₁, fun _ ↦ 1 / 4, fun _ ↦ 1 / 4, 1, hP₀, hP₁, hmix, hA0, hA2,
    one_pos, monotoneOn_const, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, heta, by rw [hg₀_eq],
    ⟨x, hx_supp⟩, ⟨y, hy_supp⟩, x, mem_safetyZoneLe_iff.mpr ⟨hx_supp, by rw [hg₀_eq]⟩, y,
    hy_supp, heq, by rw [heq]; exact lt_irrefl _⟩

/-- The full-support condition with negative exponent `-1 / q` holds at `η = 10` and `h = 20`
even though DTM separation fails. -/
theorem erratum_remark_neg_exponent :
    ∃ (P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin 1))) (a : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      IsHuberMixture P P₀ P₁ (1 / 100) ∧ AssumptionA0 P₀ P₁ ∧ AssumptionA2 P₀ 1 a ∧
      let ε : ℝ := 1 / 100; let m : ℝ := 1 / 2; let q : ℝ≥0∞ := 2
      let b : ℝ := 1; let a₀ : ℝ := 1 / 2; let h : ℝ := 20
      let η : ℝ := supportDist P₀.support P₁.support
      η = 10 ∧
      ((m / (m - ε)) * ((b / (b + q.toReal)) * (m / (a₀ * (1 - ε))) ^ (q.toReal / b) + h)) ^
          (-1 / q.toReal) < η ∧
      ∃ x ∈ P₀.support, ∃ y ∈ P₁.support,
        ProbabilityTheory.distanceToMeasure P m q y <
          ProbabilityTheory.distanceToMeasure P m q x + h := by
  obtain ⟨hP₀, hP₁, hS₀, _, hA0, hA2, heta⟩ :=
    prop36_std_pair (a₁ := 11) (b₁ := 12) (by norm_num) (by norm_num)
  obtain ⟨hmix, hy_supp, hy_dtm⟩ := prop36_q2_dtm_bound; norm_num at heta
  have hrhs_lt :
      (((1 / 2 : ℝ) / (1 / 2 - 1 / 100)) *
          ((1 / (1 + (2 : ℝ≥0∞).toReal)) *
            ((1 / 2) / ((1 / 2) * (1 - 1 / 100))) ^ ((2 : ℝ≥0∞).toReal / 1) + 20)) ^
          (-1 / (2 : ℝ≥0∞).toReal) < 10 := by
    simp only [ENNReal.toReal_ofNat, div_one]
    have hbase : 1 ≤ ((1 / 2 : ℝ) / (1 / 2 - 1 / 100)) *
        ((1 / (1 + 2)) * ((1 / 2) / ((1 / 2) * (1 - 1 / 100))) ^ (2 : ℝ) + 20) := by norm_num
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num : (-(1 : ℝ) / 2 ≤ 0))]
  have hx_supp : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      (unifIntervalMeasure (-1) 1 (by norm_num)).support := by
    rw [hS₀]; simp [iccSet1]
  refine ⟨_, _, _, fun _ ↦ 1 / 2, hP₀, hP₁, hmix, hA0, hA2, heta,
    by rw [heta]; exact hrhs_lt, 0, hx_supp, _, hy_supp, ?_⟩
  linarith [ProbabilityTheory.distanceToMeasure_nonneg
    (ENNReal.ofReal (1 - 1 / 100) • unifIntervalMeasure (-1) 1 (by norm_num) +
      ENNReal.ofReal (1 / 100) • unifIntervalMeasure 11 12 (by norm_num))
    (1 / 2) 2 0]

end SeparationErrata

end Papers.arxiv_1907_03813

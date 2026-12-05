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

public import PaperLib.Probability.EmpiricalProcess.ClosedBallsVC
public import PaperLib.Statistics.Nonparametric.DistanceToMeasure
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Problem Setup, Standing Assumptions, and DTM Definitions (`arXiv:1907.03813v1`)

Definitions and basic API for Gu, Akoglu, and Rinaldo (*Statistical Analysis of Nearest Neighbor
Methods for Anomaly Detection*, `arXiv:1907.03813v1`), Section 3.1,
Section 3.2, Section 3.3, and Appendix A:

1. Empirical $p$-nearest-neighbor radius `empNnRadius`, empirical DTM `empDtm`, and the
   Appendix A anomaly scores `dtm2Score` and `dtmf2Score`, bridged to `ProbabilityTheory.nnRadius`
   and `ProbabilityTheory.distanceToMeasure`.
2. Huber contamination model `IsHuberMixture` and support separation `supportDist`.
3. Standing assumptions `AssumptionA0`, `AssumptionA1AE` (literal `P`-a.e. condition),
   `AssumptionA1` (repaired global condition with exact ball mass `p`), `AssumptionA1UniformLit`
   (vacuous literal uniform version), `AssumptionA1Uniform`, `AssumptionA1UniformAE` (positive-mass
   uniform conditions), `AssumptionA2Lit` (literal existential `(a, b)`-condition), and
   `AssumptionA2` (repaired universal `(a, b)`-condition).
4. High-probability rate constants `betaN`, `alphaN`, literal and sharp separation thresholds
   `paperThresholdG0`, `sharpThresholdG0`, and safety zones `safetyZone`.

## Main declarations

- `Papers.arxiv_1907_03813.empNnRadius`,
  `Papers.arxiv_1907_03813.le_empSetProb_closedBall_empNnRadius`,
  `Papers.arxiv_1907_03813.empDtm`, `Papers.arxiv_1907_03813.empDtm_eq_sum_knnSet`,
  `Papers.arxiv_1907_03813.empDtm_one_eq_sum_knnSet`,
  `Papers.arxiv_1907_03813.empDtm_top_eq_empNnRadius`,
  `Papers.arxiv_1907_03813.empDtm_top_eq_sup'_knnSet`, `Papers.arxiv_1907_03813.dtm2Score`,
  `Papers.arxiv_1907_03813.dtmf2Score`.
- `Papers.arxiv_1907_03813.IsHuberMixture`, `Papers.arxiv_1907_03813.supportDist`.
- `Papers.arxiv_1907_03813.AssumptionA0`, `Papers.arxiv_1907_03813.AssumptionA1AE`,
  `Papers.arxiv_1907_03813.AssumptionA1`, `Papers.arxiv_1907_03813.AssumptionA1UniformLit`,
  `Papers.arxiv_1907_03813.AssumptionA1Uniform`,
  `Papers.arxiv_1907_03813.AssumptionA1UniformAE`, `Papers.arxiv_1907_03813.AssumptionA2Lit`,
  `Papers.arxiv_1907_03813.AssumptionA2`.
- `Papers.arxiv_1907_03813.betaN`, `Papers.arxiv_1907_03813.alphaN`,
  `Papers.arxiv_1907_03813.paperThresholdG0`, `Papers.arxiv_1907_03813.sharpThresholdG0`,
  `Papers.arxiv_1907_03813.safetyZone`.

## Source correspondence

From `main.tex` (`arXiv:1907.03813v1`):
- Section 3.1 (lines 214–221): `IsHuberMixture`.
- Definition 3.1 ($p$-NN radius, lines 223–232): `ProbabilityTheory.nnRadius`, `empNnRadius`,
  `le_empSetProb_closedBall_empNnRadius`.
- Assumptions (A0)–(A2) (lines 234–245): `AssumptionA0`, `AssumptionA1AE`, `AssumptionA1`,
  `AssumptionA1UniformLit`, `AssumptionA1Uniform`, `AssumptionA1UniformAE`,
  `AssumptionA2Lit`, `AssumptionA2`.
- Definition 3.2 / Eq. (1) (DTM, lines 249–264): `ProbabilityTheory.distanceToMeasure`,
  `empDtm`, `empDtm_eq_sum_knnSet`, `empDtm_one_eq_sum_knnSet`, `empDtm_top_eq_empNnRadius`,
  `empDtm_top_eq_sup'_knnSet`.
- Section 3.2 (lines 270–298): `betaN`, `alphaN`.
- Section 3.3 (Eq. (4)–(6), lines 321–335):
  `supportDist`, `paperThresholdG0`, `sharpThresholdG0`, `safetyZone`.
- Appendix A (lines 403–411): `dtm2Score`, `dtmf2Score`.

## Formalization Notes

Literal `(A1)` (`AssumptionA1AE`, `main.tex:241`) quantifies over `P`-almost every `x` and omits
continuity `P.real (closedBall x (nnRadius P p x)) = p`, and its unguarded uniform extension
`AssumptionA1UniformLit` across all `p ∈ (0, m]` with fixed `ε₀` is vacuous at `p < ε₀` unless
restricted to positive-mass balls `0 < P.real (closedBall x (nnRadius P p x + η))`; literal
`(A2)` (`AssumptionA2Lit`, `main.tex:243`) writes `∃ r > 0` instead of `∀ r > 0`; literal
Eq. (5) (`paperThresholdG0`, `main.tex:328`) omits the `1/q` power on DTM. See
`Papers/arxiv-1907.03813/README.md` and `ErrataAssumptions.lean`, `ErrataSeparation.lean`,
`ErrataFiniteSample.lean`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1907_03813

/-! ### 1. Empirical $p$-NN Radius, Empirical DTM, and Appendix A Scores -/

section EmpiricalQuantities

/-- Empirical $p$-nearest-neighbor radius $\hat{r}_p(x)$ of a sample
`X : Fin n → EuclideanSpace ℝ (Fin d)` (`n ≥ 1`), defined as `ProbabilityTheory.nnRadius` of the
canonical empirical probability measure `TauCeti.Probability.empiricalMeasureOfFintype X`. -/
def empNnRadius {d n : ℕ} [NeZero n] (X : Fin n → EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.nnRadius
    (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ (Fin d))) p x

/-- Definitional unfolding of `empNnRadius`. -/
lemma empNnRadius_def {d n : ℕ} [NeZero n] (X : Fin n → EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    empNnRadius X p x =
      ProbabilityTheory.nnRadius
        (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ (Fin d)))
        p x := by
  rw [empNnRadius]

/-- Unconditional nonnegativity of `empNnRadius`. -/
theorem empNnRadius_nonneg {d n : ℕ} [NeZero n] (X : Fin n → EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ empNnRadius X p x :=
  nnRadius_nonneg _ p x

/-- Spatial $1$-Lipschitz bound for `empNnRadius` when `p < 1`. -/
theorem abs_empNnRadius_sub_le_dist {d n : ℕ} [NeZero n] (X : Fin n → EuclideanSpace ℝ (Fin d))
    {p : ℝ} (hp : p < 1) (x y : EuclideanSpace ℝ (Fin d)) :
    |empNnRadius X p x - empNnRadius X p y| ≤ dist x y :=
  abs_nnRadius_sub_le_dist hp x y

/-- For `p < 1`, the closed ball centered at `x` of radius `empNnRadius X p x` carries empirical
probability at least `p`. -/
theorem le_empSetProb_closedBall_empNnRadius {d n : ℕ} [NeZero n]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp : p < 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    p ≤ empSetProb X (Metric.closedBall x (empNnRadius X p x)) := by
  rw [empNnRadius_def, empSetProb_eq_empiricalMeasureOfFintype X
    Metric.isClosed_closedBall.measurableSet]
  exact le_measureReal_closedBall_nnRadius hp x

/-- Empirical distance-to-a-measure $\hat{d}_{P, m, q}(x)$ of a sample
`X : Fin n → EuclideanSpace ℝ (Fin d)` (`n ≥ 1`) at smoothing level `m` and order `q`. -/
def empDtm {d n : ℕ} [NeZero n] (X : Fin n → EuclideanSpace ℝ (Fin d)) (m : ℝ) (q : ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.distanceToMeasure
    (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ (Fin d))) m q x

/-- Definitional unfolding of `empDtm`. -/
lemma empDtm_def {d n : ℕ} [NeZero n] (X : Fin n → EuclideanSpace ℝ (Fin d)) (m : ℝ) (q : ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin d)) :
    empDtm X m q x =
      ProbabilityTheory.distanceToMeasure
        (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ (Fin d)))
        m q x := by
  rw [empDtm]

/-- Unconditional nonnegativity of `empDtm`. -/
theorem empDtm_nonneg {d n : ℕ} [NeZero n] (X : Fin n → EuclideanSpace ℝ (Fin d)) (m : ℝ)
    (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ empDtm X m q x :=
  distanceToMeasure_nonneg _ m q x

/-- Spatial $1$-Lipschitz bound for `empDtm` when `m ∈ (0, 1)` and `1 ≤ q`. -/
theorem abs_empDtm_sub_le_dist {d n : ℕ} [NeZero n] (X : Fin n → EuclideanSpace ℝ (Fin d))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |empDtm X m q x - empDtm X m q y| ≤ dist x y :=
  abs_distanceToMeasure_sub_le_dist hm0 hm1 hq x y

/-- Under pairwise distinct distances from `x`, `1 ≤ k < n`, `k = m * n`, and `1 ≤ q < ⊤`,
`empDtm X m q x` equals the $L^q$ mean of distances over `ProbabilityTheory.knnSet k X x`. -/
theorem empDtm_eq_sum_knnSet {d n : ℕ} [NeZero n] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective (fun i : Fin n ↦ dist x (X i)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {m : ℝ} (hm_eq : (k : ℝ) = m * (n : ℝ))
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqtop : q ≠ ⊤) :
    empDtm X m q x =
      ((k : ℝ)⁻¹ *
        ∑ i ∈ ProbabilityTheory.knnSet k X x, dist (X i) x ^ q.toReal) ^ q.toReal⁻¹ := by
  rw [empDtm_def, ProbabilityTheory.distanceToMeasure_empirical_eq_sum_knnSet X x hinj hk1
    (by simpa [Fintype.card_fin] using hkn) (by simpa [Fintype.card_fin] using hm_eq) hq hqtop]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dist_comm]

/-- When `q = 1`, under pairwise distinct distances from `x`, `1 ≤ k < n`, and `k = m * n`,
`empDtm X m 1 x` equals the average distance to the `k` nearest neighbors in
`ProbabilityTheory.knnSet k X x`. -/
theorem empDtm_one_eq_sum_knnSet {d n : ℕ} [NeZero n] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective (fun i : Fin n ↦ dist x (X i)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {m : ℝ} (hm_eq : (k : ℝ) = m * (n : ℝ)) :
    empDtm X m 1 x =
      (k : ℝ)⁻¹ * ∑ i ∈ ProbabilityTheory.knnSet k X x, dist (X i) x := by
  have h := empDtm_eq_sum_knnSet X x hinj hk1 hkn hm_eq le_rfl (by norm_num)
  simpa only [ENNReal.toReal_one, Real.rpow_one, inv_one] using h

/-- When `0 < m < 1`, `empDtm X m ⊤ x` coincides with `empNnRadius X m x`. -/
theorem empDtm_top_eq_empNnRadius {d n : ℕ} [NeZero n] (X : Fin n → EuclideanSpace ℝ (Fin d))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (x : EuclideanSpace ℝ (Fin d)) :
    empDtm X m ⊤ x = empNnRadius X m x := by
  rw [empDtm_def, empNnRadius_def, distanceToMeasure_top hm0 hm1 x]

/-- When `q = ⊤`, under pairwise distinct distances from `x`, `1 ≤ k < n`, and `k = m * n`,
`empDtm X m ⊤ x` equals the maximum distance in `ProbabilityTheory.knnSet k X x` (the $k$-th
nearest neighbor distance). -/
theorem empDtm_top_eq_sup'_knnSet {d n : ℕ} [NeZero n] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective (fun i : Fin n ↦ dist x (X i)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {m : ℝ} (hm_eq : (k : ℝ) = m * (n : ℝ)) :
    empDtm X m ⊤ x =
      (ProbabilityTheory.knnSet k X x).sup'
        (ProbabilityTheory.knnSet_nonempty_of_injective_dist hk1
          (by simpa [Fintype.card_fin] using hkn.le) hinj)
        (fun i ↦ dist (X i) x) := by
  rw [empDtm_def, ProbabilityTheory.distanceToMeasure_empirical_top_knnSet X x hinj hk1
    (by simpa [Fintype.card_fin] using hkn) (by simpa [Fintype.card_fin] using hm_eq)]
  simp only [dist_comm]

/-- Empirical $\mathrm{DTM}_2(x)$ score computed from the $k$-nearest neighbor set
`ProbabilityTheory.knnSet k X x`. -/
def dtm2Score {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((k : ℝ)⁻¹ * ∑ i ∈ ProbabilityTheory.knnSet k X x, dist (X i) x ^ 2) ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `dtm2Score`. -/
lemma dtm2Score_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dtm2Score X k x =
      ((k : ℝ)⁻¹ * ∑ i ∈ ProbabilityTheory.knnSet k X x, dist (X i) x ^ 2) ^ (1 / 2 : ℝ) := by
  rw [dtm2Score]

/-- Nonnegativity of `dtm2Score`. -/
theorem dtm2Score_nonneg {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ dtm2Score X k x := by
  rw [dtm2Score_def]
  exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) _

/-- Under pairwise distinct distances from `x`, `1 ≤ k < n`, and `k = m * n`, `dtm2Score X k x`
equals `empDtm X m 2 x`. -/
theorem dtm2Score_eq_empDtm {d n : ℕ} [NeZero n] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective (fun i : Fin n ↦ dist x (X i)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {m : ℝ} (hm_eq : (k : ℝ) = m * (n : ℝ)) :
    dtm2Score X k x = empDtm X m 2 x := by
  have h := ProbabilityTheory.distanceToMeasure_empirical_eq_sum_knnSet X x hinj hk1
    (by simpa [Fintype.card_fin] using hkn) (by simpa [Fintype.card_fin] using hm_eq)
    (q := 2) (by norm_num) (by norm_num)
  rw [empDtm_def, h, dtm2Score_def]
  simp only [ENNReal.toReal_ofNat, one_div]
  congr 1
  refine congrArg ((k : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [dist_comm, Real.rpow_two]

/-- Empirical $\mathrm{DTMF}_2(x)$ score: average ratio of `dtm2Score X k (X i)` to
`dtm2Score X k x` over the $k$-nearest neighbor set `ProbabilityTheory.knnSet k X x`. -/
def dtmf2Score {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((ProbabilityTheory.knnSet k X x).card : ℝ)⁻¹ *
    ∑ i ∈ ProbabilityTheory.knnSet k X x, dtm2Score X k (X i) / dtm2Score X k x

/-- Definitional unfolding of `dtmf2Score`. -/
lemma dtmf2Score_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dtmf2Score X k x =
      ((ProbabilityTheory.knnSet k X x).card : ℝ)⁻¹ *
        ∑ i ∈ ProbabilityTheory.knnSet k X x, dtm2Score X k (X i) / dtm2Score X k x := by
  rw [dtmf2Score]

/-- Nonnegativity of `dtmf2Score`. -/
theorem dtmf2Score_nonneg {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ dtmf2Score X k x := by
  rw [dtmf2Score_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (dtm2Score_nonneg _ _ _) (dtm2Score_nonneg _ _ _))

end EmpiricalQuantities

/-! ### 2. Huber Contamination Model and Standing Assumptions -/

section HuberAndAssumptions

/-- Huber contamination mixture $P = (1 - \varepsilon) P_0 + \varepsilon P_1$ with contamination
proportion $\varepsilon \in [0, 1)$. -/
def IsHuberMixture {d : ℕ} (P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ε < 1 ∧ P = ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • P₁

/-- Definitional unfolding of `IsHuberMixture`. -/
lemma isHuberMixture_def {d : ℕ} (P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    IsHuberMixture P P₀ P₁ ε =
      (0 ≤ ε ∧ ε < 1 ∧ P = ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • P₁) := by
  rw [IsHuberMixture]

/-- If `P₀` and `P₁` are probability measures and `IsHuberMixture P P₀ P₁ ε`, then `P` is a
probability measure. -/
theorem IsHuberMixture.isProbabilityMeasure {d : ℕ}
    {P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} {ε : ℝ} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (h : IsHuberMixture P P₀ P₁ ε) : IsProbabilityMeasure P := by
  rcases h with ⟨hε0, hε1, rfl⟩
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1.le) hε0, sub_add_cancel, ENNReal.ofReal_one]

/-- Real-valued measure evaluation for a Huber mixture. -/
theorem IsHuberMixture.real_apply {d : ℕ} {P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h : IsHuberMixture P P₀ P₁ ε) (s : Set (EuclideanSpace ℝ (Fin d))) :
    P.real s = (1 - ε) * P₀.real s + ε * P₁.real s := by
  rcases h with ⟨hε0, hε1, rfl⟩
  simp only [measureReal_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₀ s))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₁ s)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1.le),
    ENNReal.toReal_ofReal hε0]

/-- Monotonicity lower bound `P.real s ≥ (1 - ε) * P₀.real s` for a Huber mixture. -/
theorem IsHuberMixture.mul_le_real {d : ℕ} {P P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h : IsHuberMixture P P₀ P₁ ε) (s : Set (EuclideanSpace ℝ (Fin d))) :
    (1 - ε) * P₀.real s ≤ P.real s := by
  rw [h.real_apply]
  linarith [mul_nonneg h.1 (measureReal_nonneg (μ := P₁) (s := s))]

/-- Standing assumption (A0): `P₀.support` is compact and disjoint from `P₁.support`. -/
def AssumptionA0 {d : ℕ} (P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact P₀.support ∧ Disjoint P₀.support P₁.support

/-- Definitional unfolding of `AssumptionA0`. -/
lemma assumptionA0_def {d : ℕ} (P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))) :
    AssumptionA0 P₀ P₁ = (IsCompact P₀.support ∧ Disjoint P₀.support P₁.support) := by
  rw [AssumptionA0]

/-- Literal $P$-almost-everywhere regularity assumption (A1) at level `p` with sensitivity
constant `C` and perturbation threshold `ε₀`. -/
def AssumptionA1AE {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (p C ε₀ : ℝ) : Prop :=
  0 < C ∧ 0 < ε₀ ∧
    ∀ᵐ x ∂P, ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ → ∀ η : ℝ,
      |P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
          P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x))| ≤ ε →
        |η| < C * ε

/-- Definitional unfolding of `AssumptionA1AE`. -/
lemma assumptionA1AE_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (p C ε₀ : ℝ) :
    AssumptionA1AE P p C ε₀ =
      (0 < C ∧ 0 < ε₀ ∧
        ∀ᵐ x ∂P, ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ → ∀ η : ℝ,
          |P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
              P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x))| ≤ ε →
            |η| < C * ε) := by
  rw [AssumptionA1AE]

/-- Repaired global assumption (A1) at level `p`: holds for every `x` with exact ball mass `p`. -/
def AssumptionA1 {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (p C ε₀ : ℝ) : Prop :=
  0 < C ∧ 0 < ε₀ ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) = p) ∧
    (∀ (x : EuclideanSpace ℝ (Fin d)) ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ → ∀ η : ℝ,
      |P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
          P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x))| ≤ ε →
        |η| < C * ε)

/-- Definitional unfolding of `AssumptionA1`. -/
lemma assumptionA1_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (p C ε₀ : ℝ) :
    AssumptionA1 P p C ε₀ =
      (0 < C ∧ 0 < ε₀ ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) = p) ∧
        (∀ (x : EuclideanSpace ℝ (Fin d)) ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ → ∀ η : ℝ,
          |P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
              P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x))| ≤ ε →
            |η| < C * ε)) := by
  rw [AssumptionA1]

/-- Repaired `P`-a.e. assumption (A1) at level `p` with exact ball mass `p`. -/
def AssumptionA1AEContinuous {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (p C ε₀ : ℝ) : Prop :=
  0 < C ∧ 0 < ε₀ ∧
    ∀ᵐ x ∂P,
      P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) = p ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ → ∀ η : ℝ,
        |P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
            P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x))| ≤ ε →
          |η| < C * ε

/-- Definitional unfolding of `AssumptionA1AEContinuous`. -/
lemma assumptionA1AEContinuous_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (p C ε₀ : ℝ) :
    AssumptionA1AEContinuous P p C ε₀ =
      (0 < C ∧ 0 < ε₀ ∧
        ∀ᵐ x ∂P,
          P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) = p ∧
          ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ → ∀ η : ℝ,
            |P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
                P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x))| ≤ ε →
              |η| < C * ε) := by
  rw [AssumptionA1AEContinuous]

/-- `AssumptionA1` implies `AssumptionA1AEContinuous` and `AssumptionA1AE`. -/
theorem AssumptionA1.to_aeContinuous {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    {p C ε₀ : ℝ} (h : AssumptionA1 P p C ε₀) : AssumptionA1AEContinuous P p C ε₀ :=
  ⟨h.1, h.2.1, ae_of_all P fun x ↦ ⟨h.2.2.1 x, h.2.2.2 x⟩⟩

/-- `AssumptionA1AEContinuous` implies `AssumptionA1AE`. -/
theorem AssumptionA1AEContinuous.to_ae {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    {p C ε₀ : ℝ} (h : AssumptionA1AEContinuous P p C ε₀) : AssumptionA1AE P p C ε₀ :=
  ⟨h.1, h.2.1, h.2.2.mono fun _ hx ↦ hx.2⟩

/-- Literal uniform assumption (A1) across all levels `p ∈ Set.Ioc 0 m` without restricting to
positive-mass balls; uninhabitable for every probability measure `P`
(see `ErrataAssumptions.lean`). -/
def AssumptionA1UniformLit {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (m C ε₀ : ℝ) : Prop :=
  0 < C ∧ 0 < ε₀ ∧ ∀ p ∈ Set.Ioc (0 : ℝ) m, AssumptionA1 P p C ε₀

/-- Definitional unfolding of `AssumptionA1UniformLit`. -/
lemma assumptionA1UniformLit_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (m C ε₀ : ℝ) :
    AssumptionA1UniformLit P m C ε₀ =
      (0 < C ∧ 0 < ε₀ ∧ ∀ p ∈ Set.Ioc (0 : ℝ) m, AssumptionA1 P p C ε₀) := by
  rw [AssumptionA1UniformLit]

/-- Repaired uniform global assumption (A1) across all levels `p ∈ Set.Ioc 0 m`, restricting the
perturbation bound to balls `B(x, r_p(x) + η)` of positive `P`-measure. -/
def AssumptionA1Uniform {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (m C ε₀ : ℝ) : Prop :=
  0 < C ∧ 0 < ε₀ ∧
    (∀ p ∈ Set.Ioc (0 : ℝ) m, ∀ x : EuclideanSpace ℝ (Fin d),
      P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) = p) ∧
    (∀ p ∈ Set.Ioc (0 : ℝ) m, ∀ (x : EuclideanSpace ℝ (Fin d)) ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ →
      ∀ η : ℝ, 0 < P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) →
        |P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
            P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x))| ≤ ε →
          |η| < C * ε)

/-- Definitional unfolding of `AssumptionA1Uniform`. -/
lemma assumptionA1Uniform_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (m C ε₀ : ℝ) :
    AssumptionA1Uniform P m C ε₀ =
      (0 < C ∧ 0 < ε₀ ∧
        (∀ p ∈ Set.Ioc (0 : ℝ) m, ∀ x : EuclideanSpace ℝ (Fin d),
          P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) = p) ∧
        (∀ p ∈ Set.Ioc (0 : ℝ) m, ∀ (x : EuclideanSpace ℝ (Fin d)) ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ →
          ∀ η : ℝ, 0 < P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) →
            |P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
                P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x))| ≤ ε →
              |η| < C * ε)) := by
  rw [AssumptionA1Uniform]

/-- Uniform `P`-a.e. assumption (A1) across all levels `p ∈ Set.Ioc 0 m` outside one `P`-null
set, restricted to positive-mass balls. -/
def AssumptionA1UniformAE {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (m C ε₀ : ℝ) : Prop :=
  0 < C ∧ 0 < ε₀ ∧
    ∀ᵐ x ∂P, ∀ p ∈ Set.Ioc (0 : ℝ) m,
      P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) = p ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ → ∀ η : ℝ,
        0 < P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) →
          |P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
              P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x))| ≤ ε →
            |η| < C * ε

/-- Definitional unfolding of `AssumptionA1UniformAE`. -/
lemma assumptionA1UniformAE_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (m C ε₀ : ℝ) :
    AssumptionA1UniformAE P m C ε₀ =
      (0 < C ∧ 0 < ε₀ ∧
        ∀ᵐ x ∂P, ∀ p ∈ Set.Ioc (0 : ℝ) m,
          P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) = p ∧
          ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ → ∀ η : ℝ,
            0 < P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) →
              |P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
                  P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x))| ≤ ε →
                |η| < C * ε) := by
  rw [AssumptionA1UniformAE]

/-- `AssumptionA1Uniform` implies `AssumptionA1UniformAE`. -/
theorem AssumptionA1Uniform.to_ae {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    {m C ε₀ : ℝ} (h : AssumptionA1Uniform P m C ε₀) : AssumptionA1UniformAE P m C ε₀ :=
  ⟨h.1, h.2.1, ae_of_all P fun x p hp ↦ ⟨h.2.2.1 p hp x, h.2.2.2 p hp x⟩⟩

/-- Sufficient lower-slope criterion for `AssumptionA1`: if `F_x` is continuous at `r_p(x)` with
`F_x(r_p(x)) = p` and has lower slope `≥ c > 1 / C` on a fixed `δ₀`-neighborhood of `r_p(x)`
(with `c * δ₀ ≤ p`), then `AssumptionA1 P p C (c * δ₀)` holds. -/
theorem assumptionA1_of_lower_slope {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {p C c δ₀ : ℝ} (hC : 0 < C) (hc : 0 < c) (hcC : 1 / C < c)
    (hδ₀ : 0 < δ₀) (hcδ : c * δ₀ ≤ p)
    (hmass : ∀ x : EuclideanSpace ℝ (Fin d),
      P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) = p)
    (hslope : ∀ (x : EuclideanSpace ℝ (Fin d)) (η : ℝ), |η| ≤ δ₀ →
      0 ≤ ProbabilityTheory.nnRadius P p x + η →
      c * |η| ≤ |P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
        P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x))|) :
    AssumptionA1 P p C (c * δ₀) := by
  refine ⟨hC, mul_pos hc hδ₀, hmass, fun x ε hε0 hε_lt η hη ↦ ?_⟩
  have hmono : ∀ u v : ℝ, u ≤ v →
      P.real (Metric.closedBall x u) ≤ P.real (Metric.closedBall x v) := fun _ _ huv ↦
    measureReal_mono (Metric.closedBall_subset_closedBall huv)
  by_cases hpos : 0 ≤ ProbabilityTheory.nnRadius P p x + η
  · rcases le_or_gt |η| δ₀ with hle | hgt
    · have h1 := (hslope x η hle hpos).trans hη
      have h2 : |η| ≤ ε / c := (le_div_iff₀' hc).mpr h1
      have hdiv : ε / c < C * ε := by
        rw [div_eq_mul_inv, mul_comm ε c⁻¹, mul_lt_mul_iff_left₀ hε0]
        exact (inv_lt_comm₀ hC hc).mp (by simpa using hcC)
      exact h2.trans_lt hdiv
    · exfalso
      rcases le_or_gt 0 η with hη_nn | hη_neg
      · have hδ_le : δ₀ < η := by rwa [abs_of_nonneg hη_nn] at hgt
        have hm1 := hmono _ _ (show ProbabilityTheory.nnRadius P p x + δ₀ ≤
          ProbabilityTheory.nnRadius P p x + η by linarith)
        have hm0 := hmono _ _ (show ProbabilityTheory.nnRadius P p x ≤
          ProbabilityTheory.nnRadius P p x + δ₀ by linarith)
        have hs := hslope x δ₀ (by rw [abs_of_pos hδ₀]) (by linarith [nnRadius_nonneg P p x])
        rw [abs_of_pos hδ₀, abs_of_nonneg (sub_nonneg.mpr hm0)] at hs
        have hdiff_nn : 0 ≤ P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
            P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) :=
          sub_nonneg.mpr (hm0.trans hm1)
        rw [abs_of_nonneg hdiff_nn] at hη
        linarith
      · have hδ_le : δ₀ < -η := by rwa [abs_of_neg hη_neg] at hgt
        have hm1 := hmono _ _ (show ProbabilityTheory.nnRadius P p x + η ≤
          ProbabilityTheory.nnRadius P p x - δ₀ by linarith)
        have hm0 := hmono _ _ (show ProbabilityTheory.nnRadius P p x - δ₀ ≤
          ProbabilityTheory.nnRadius P p x by linarith)
        have hs := hslope x (-δ₀) (by rw [abs_neg, abs_of_pos hδ₀]) (by linarith)
        rw [abs_neg, abs_of_pos hδ₀, ← sub_eq_add_neg (nnRadius P p x) δ₀,
          abs_of_nonpos (sub_nonpos.mpr hm0), neg_sub] at hs
        have hdiff_np : P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
            P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) ≤ 0 :=
          sub_nonpos.mpr (hm1.trans hm0)
        rw [abs_of_nonpos hdiff_np, neg_sub] at hη
        linarith
  · exfalso
    have hball_empty : Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η) = ∅ := by
      ext y; simp only [Metric.mem_closedBall, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [dist_nonneg (x := y) (y := x)]
    have hdiff0 : |0 - p| ≤ ε := by simpa [hball_empty, hmass x] using hη
    have hp0 : 0 ≤ p := hmass x ▸ measureReal_nonneg
    rw [zero_sub, abs_neg, abs_of_nonneg hp0] at hdiff0
    linarith

/-- Sufficient uniform derivative criterion for `AssumptionA1Uniform`: if for each
`p ∈ Set.Ioc 0 m` and every `x`, `F_x(r_p(x)) = p` and `F_x` has lower slope `≥ c > 1 / C` on a
`δ₀`-neighborhood of `r_p(x)` restricted to balls of positive `P`-measure, then
`AssumptionA1Uniform P m C (c * δ₀)` holds. -/
theorem assumptionA1Uniform_of_lower_slope {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {m C c δ₀ : ℝ} (hC : 0 < C) (hc : 0 < c) (hcC : 1 / C < c)
    (hδ₀ : 0 < δ₀)
    (hmass : ∀ p ∈ Set.Ioc (0 : ℝ) m, ∀ x : EuclideanSpace ℝ (Fin d),
      P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) = p)
    (hslope : ∀ p ∈ Set.Ioc (0 : ℝ) m, ∀ (x : EuclideanSpace ℝ (Fin d)) (η : ℝ), |η| ≤ δ₀ →
      0 < P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) →
      c * |η| ≤ |P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
        P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x))|) :
    AssumptionA1Uniform P m C (c * δ₀) := by
  refine ⟨hC, mul_pos hc hδ₀, hmass, fun p hp x ε hε0 hε_lt η hpos hη ↦ ?_⟩
  have hmono : ∀ u v : ℝ, u ≤ v →
      P.real (Metric.closedBall x u) ≤ P.real (Metric.closedBall x v) := fun _ _ huv ↦
    measureReal_mono (Metric.closedBall_subset_closedBall huv)
  rcases le_or_gt |η| δ₀ with hle | hgt
  · have h1 := (hslope p hp x η hle hpos).trans hη
    have h2 : |η| ≤ ε / c := (le_div_iff₀' hc).mpr h1
    have hdiv : ε / c < C * ε := by
      rw [div_eq_mul_inv, mul_comm ε c⁻¹, mul_lt_mul_iff_left₀ hε0]
      exact (inv_lt_comm₀ hC hc).mp (by simpa using hcC)
    exact h2.trans_lt hdiv
  · exfalso
    rcases le_or_gt 0 η with hη_nn | hη_neg
    · have hδ_le : δ₀ < η := by rwa [abs_of_nonneg hη_nn] at hgt
      have hm1 := hmono _ _ (show ProbabilityTheory.nnRadius P p x + δ₀ ≤
        ProbabilityTheory.nnRadius P p x + η by linarith)
      have hm0 := hmono _ _ (show ProbabilityTheory.nnRadius P p x ≤
        ProbabilityTheory.nnRadius P p x + δ₀ by linarith)
      have hposδ : 0 < P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + δ₀)) :=
        hp.1.trans_le ((hmass p hp x).symm.le.trans hm0)
      have hs := hslope p hp x δ₀ (by rw [abs_of_pos hδ₀]) hposδ
      rw [abs_of_pos hδ₀, abs_of_nonneg (sub_nonneg.mpr hm0)] at hs
      have hdiff_nn : 0 ≤ P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
          P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) :=
        sub_nonneg.mpr (hm0.trans hm1)
      rw [abs_of_nonneg hdiff_nn] at hη
      linarith
    · have hδ_le : δ₀ < -η := by rwa [abs_of_neg hη_neg] at hgt
      have hm1 := hmono _ _ (show ProbabilityTheory.nnRadius P p x + η ≤
        ProbabilityTheory.nnRadius P p x - δ₀ by linarith)
      have hm0 := hmono _ _ (show ProbabilityTheory.nnRadius P p x - δ₀ ≤
        ProbabilityTheory.nnRadius P p x by linarith)
      have hposδ : 0 < P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + -δ₀)) := by
        rw [← sub_eq_add_neg]; exact hpos.trans_le hm1
      have hs := hslope p hp x (-δ₀) (by rw [abs_neg, abs_of_pos hδ₀]) hposδ
      rw [abs_neg, abs_of_pos hδ₀, ← sub_eq_add_neg (nnRadius P p x) δ₀,
        abs_of_nonpos (sub_nonpos.mpr hm0), neg_sub] at hs
      have hdiff_np : P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
          P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) ≤ 0 :=
        sub_nonpos.mpr (hm1.trans hm0)
      rw [abs_of_nonpos hdiff_np, neg_sub] at hη
      linarith

/-- Literal $(a, b)$-regularity assumption (A2) using an existential radius quantifier
`∃ r > 0`. -/
def AssumptionA2Lit {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (b : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < b ∧ ∀ x ∈ P₀.support, 0 < a x ∧ ∃ r > 0, min 1 (a x * r ^ b) ≤ P₀.real (Metric.closedBall x r)

/-- Definitional unfolding of `AssumptionA2Lit`. -/
lemma assumptionA2Lit_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (b : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → ℝ) :
    AssumptionA2Lit P₀ b a =
      (0 < b ∧ ∀ x ∈ P₀.support, 0 < a x ∧
        ∃ r > 0, min 1 (a x * r ^ b) ≤ P₀.real (Metric.closedBall x r)) := by
  rw [AssumptionA2Lit]

/-- Repaired standing assumption (A2): the $(a, b)$-condition holds for every $r > 0$. -/
def AssumptionA2 {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (b : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < b ∧ ∀ x ∈ P₀.support, 0 < a x ∧ ∀ r > 0, min 1 (a x * r ^ b) ≤ P₀.real (Metric.closedBall x r)

/-- Definitional unfolding of `AssumptionA2`. -/
lemma assumptionA2_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (b : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → ℝ) :
    AssumptionA2 P₀ b a =
      (0 < b ∧ ∀ x ∈ P₀.support, 0 < a x ∧
        ∀ r > 0, min 1 (a x * r ^ b) ≤ P₀.real (Metric.closedBall x r)) := by
  rw [AssumptionA2]

/-- Repaired `AssumptionA2` implies literal `AssumptionA2Lit`. -/
theorem AssumptionA2.to_lit {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))} {b : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℝ} (h : AssumptionA2 P₀ b a) : AssumptionA2Lit P₀ b a :=
  ⟨h.1, fun x hx ↦ ⟨(h.2 x hx).1, 1, one_pos, (h.2 x hx).2 1 one_pos⟩⟩

end HuberAndAssumptions

/-! ### 3. Concentration Constants, Support Distance, and Safety Zones -/

section ConstantsAndSeparation

/-- Uniform $p$-NN radius concentration rate constant
$\beta_n = \sqrt{(4 / n) ((d + 1) \log(2n) + \log(8 / \delta))}$. -/
def betaN (d n : ℕ) (δ : ℝ) : ℝ :=
  √((4 / (n : ℝ)) * (((d : ℝ) + 1) * Real.log (2 * (n : ℝ)) + Real.log (8 / δ)))

/-- Definitional unfolding of `betaN`. -/
lemma betaN_def (d n : ℕ) (δ : ℝ) :
    betaN d n δ =
      √((4 / (n : ℝ)) * (((d : ℝ) + 1) * Real.log (2 * (n : ℝ)) + Real.log (8 / δ))) := by
  rw [betaN]

/-- Nonnegativity of `betaN`. -/
theorem betaN_nonneg (d n : ℕ) (δ : ℝ) : 0 ≤ betaN d n δ :=
  Real.sqrt_nonneg _

/-- Positivity of `betaN` for `n ≥ 1` and `δ ∈ (0, 1)`. -/
theorem betaN_pos (d : ℕ) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < betaN d n δ := by
  rw [betaN_def]
  have hlog1 : 0 < Real.log (2 * (n : ℝ)) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log (8 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  exact Real.sqrt_pos.mpr (mul_pos (div_pos (by norm_num) (Nat.cast_pos.mpr hn)) (by positivity))

/-- Leave-one-out sample-point concentration rate constant
$\alpha_n = \sqrt{(4 / (n - 1)) (\log(2(n - 1)) + \log(8n / \delta))}$. -/
def alphaN (n : ℕ) (δ : ℝ) : ℝ :=
  √((4 / ((n : ℝ) - 1)) * (Real.log (2 * ((n : ℝ) - 1)) + Real.log (8 * (n : ℝ) / δ)))

/-- Definitional unfolding of `alphaN`. -/
lemma alphaN_def (n : ℕ) (δ : ℝ) :
    alphaN n δ =
      √((4 / ((n : ℝ) - 1)) * (Real.log (2 * ((n : ℝ) - 1)) + Real.log (8 * (n : ℝ) / δ))) := by
  rw [alphaN]

/-- Nonnegativity of `alphaN`. -/
theorem alphaN_nonneg (n : ℕ) (δ : ℝ) : 0 ≤ alphaN n δ :=
  Real.sqrt_nonneg _

/-- Positivity of `alphaN` for `n ≥ 2` and `δ ∈ (0, 1)`. -/
theorem alphaN_pos {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < alphaN n δ := by
  rw [alphaN_def]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 0 < Real.log (2 * ((n : ℝ) - 1)) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log (8 * (n : ℝ) / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  exact Real.sqrt_pos.mpr (mul_pos (div_pos (by norm_num) (by linarith)) (add_pos hlog1 hlog2))

/-- Minimum pairwise distance $\eta = \inf_{x \in S_0, y \in S_1} \|x - y\|$ between sets
`S₀` and `S₁`. -/
def supportDist {d : ℕ} (S₀ S₁ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ dist p.1 p.2) '' (S₀ ×ˢ S₁))

/-- Definitional unfolding of `supportDist`. -/
lemma supportDist_def {d : ℕ} (S₀ S₁ : Set (EuclideanSpace ℝ (Fin d))) :
    supportDist S₀ S₁ =
      sInf ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        dist p.1 p.2) '' (S₀ ×ˢ S₁)) := by
  rw [supportDist]

/-- Nonnegativity of `supportDist`. -/
theorem supportDist_nonneg {d : ℕ} (S₀ S₁ : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ supportDist S₀ S₁ := by
  rw [supportDist_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ dist_nonneg

/-- `supportDist S₀ S₁` bounds `dist x y` from below for all `x ∈ S₀` and `y ∈ S₁`. -/
theorem supportDist_le_dist {d : ℕ} {S₀ S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S₀) (hy : y ∈ S₁) :
    supportDist S₀ S₁ ≤ dist x y := by
  rw [supportDist_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ dist_nonneg⟩ ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- When `S₀` is compact and nonempty and `S₁` is closed and nonempty, `supportDist S₀ S₁` is
attained at a pair `(x₀, y₀) ∈ S₀ ×ˢ S₁`. -/
theorem exists_mem_supportDist_eq {d : ℕ} {S₀ S₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₀_comp : IsCompact S₀) (hS₀_ne : S₀.Nonempty) (hS₁_closed : IsClosed S₁)
    (hS₁_ne : S₁.Nonempty) :
    ∃ x₀ ∈ S₀, ∃ y₀ ∈ S₁, dist x₀ y₀ = supportDist S₀ S₁ := by
  obtain ⟨x₀, hx₀, hx₀_min⟩ := hS₀_comp.exists_isMinOn hS₀_ne
    (Metric.continuous_infDist_pt S₁).continuousOn
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := hS₁_closed.exists_infDist_eq_dist hS₁_ne x₀
  refine ⟨x₀, hx₀, y₀, hy₀, le_antisymm ?_ (supportDist_le_dist hx₀ hy₀)⟩
  rw [supportDist_def]
  refine le_csInf (Set.Nonempty.image _ (hS₀_ne.prod hS₁_ne)) ?_
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩
  rw [← h]
  have h1 : Metric.infDist x₀ S₁ ≤ Metric.infDist x S₁ := hx₀_min hx
  have h2 : Metric.infDist x S₁ ≤ dist x y := Metric.infDist_le_dist_of_mem hy
  linarith

/-- Strict positivity of `supportDist S₀ S₁` when `S₀` is compact nonempty and `S₁` is closed
nonempty and disjoint from `S₀`. -/
theorem supportDist_pos {d : ℕ} {S₀ S₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₀_comp : IsCompact S₀) (hS₀_ne : S₀.Nonempty) (hS₁_closed : IsClosed S₁)
    (hS₁_ne : S₁.Nonempty) (hdisj : Disjoint S₀ S₁) :
    0 < supportDist S₀ S₁ := by
  obtain ⟨x₀, hx₀, y₀, hy₀, h_eq⟩ :=
    exists_mem_supportDist_eq hS₀_comp hS₀_ne hS₁_closed hS₁_ne
  rw [← h_eq, dist_pos]
  exact fun heq ↦ Set.disjoint_left.mp hdisj (heq ▸ hx₀) hy₀

/-- Literal threshold formula $g_0$ omitting the $1/q$ DTM root before subtracting the
margin $h$. -/
def paperThresholdG0 (ε m b : ℝ) (q : ℝ≥0∞) (η h : ℝ) : ℝ :=
  if q = ⊤ then (m / (1 - ε)) * (η - h) ^ (-b)
  else (m / (1 - ε)) * (((b + q.toReal) / b) * ((m - ε) / m * η ^ q.toReal - h)) ^ (-b / q.toReal)

/-- Definitional unfolding of `paperThresholdG0`. -/
lemma paperThresholdG0_def (ε m b : ℝ) (q : ℝ≥0∞) (η h : ℝ) :
    paperThresholdG0 ε m b q η h =
      if q = ⊤ then (m / (1 - ε)) * (η - h) ^ (-b)
      else (m / (1 - ε)) *
        (((b + q.toReal) / b) * ((m - ε) / m * η ^ q.toReal - h)) ^ (-b / q.toReal) := by
  rw [paperThresholdG0]

/-- Sharp repaired threshold formula $g_0^{\mathrm{sharp}}$ restoring the missing $1/q$ DTM root
before subtracting the margin $h$. -/
def sharpThresholdG0 (ε m b : ℝ) (q : ℝ≥0∞) (η h : ℝ) : ℝ :=
  if q = ⊤ then (m / (1 - ε)) * (η - h) ^ (-b)
  else
    (m / (1 - ε)) *
      (((b + q.toReal) / b) ^ (1 / q.toReal) * (((m - ε) / m) ^ (1 / q.toReal) * η - h)) ^ (-b)

/-- Definitional unfolding of `sharpThresholdG0`. -/
lemma sharpThresholdG0_def (ε m b : ℝ) (q : ℝ≥0∞) (η h : ℝ) :
    sharpThresholdG0 ε m b q η h =
      if q = ⊤ then (m / (1 - ε)) * (η - h) ^ (-b)
      else
        (m / (1 - ε)) *
          (((b + q.toReal) / b) ^ (1 / q.toReal) *
            (((m - ε) / m) ^ (1 / q.toReal) * η - h)) ^ (-b) := by
  rw [sharpThresholdG0]

/-- Strict safety zone $\{x \in S_0 : g_0 < a(x)\}$ inside the normal support `S₀`. -/
def safetyZone {d : ℕ} (S₀ : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → ℝ) (g₀ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ S₀ | g₀ < a x}

/-- Definitional unfolding of `safetyZone`. -/
lemma safetyZone_def {d : ℕ} (S₀ : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → ℝ) (g₀ : ℝ) :
    safetyZone S₀ a g₀ = {x ∈ S₀ | g₀ < a x} := by
  rw [safetyZone]

/-- Non-strict safety zone $\{x \in S_0 : g_0 \le a(x)\}$ inside the normal support `S₀`. -/
def safetyZoneLe {d : ℕ} (S₀ : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → ℝ) (g₀ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ S₀ | g₀ ≤ a x}

/-- Definitional unfolding of `safetyZoneLe`. -/
lemma safetyZoneLe_def {d : ℕ} (S₀ : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → ℝ) (g₀ : ℝ) :
    safetyZoneLe S₀ a g₀ = {x ∈ S₀ | g₀ ≤ a x} := by
  rw [safetyZoneLe]

/-- Membership characterization for `safetyZone`. -/
@[simp] theorem mem_safetyZone_iff {d : ℕ} {S₀ : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → ℝ} {g₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ safetyZone S₀ a g₀ ↔ x ∈ S₀ ∧ g₀ < a x := by
  rw [safetyZone_def]; rfl

/-- Membership characterization for `safetyZoneLe`. -/
@[simp] theorem mem_safetyZoneLe_iff {d : ℕ} {S₀ : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → ℝ} {g₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ safetyZoneLe S₀ a g₀ ↔ x ∈ S₀ ∧ g₀ ≤ a x := by
  rw [safetyZoneLe_def]; rfl

end ConstantsAndSeparation

end Papers.arxiv_1907_03813

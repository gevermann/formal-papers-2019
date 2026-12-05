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

public import Papers.arxiv_1907_03813.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform Convergence Bounds for Empirical $p$-NN Radii (`arXiv:1907.03813v1`)

Formalization of Section 3.2 Theorems 3.3 and 3.4 and Appendix B.1–B.2 of Gu, Akoglu, and
Rinaldo (*Statistical Analysis of Nearest Neighbor Methods for Anomaly Detection*,
`arXiv:1907.03813v1`):

1. Borel measurability of the empirical $p$-nearest-neighbor radius `empNnRadius` at fixed queries
   and at sample coordinates, countable dense reduction via spatial $1$-Lipschitzness, and
   measurability of the uniform radius-deviation event.
2. Theorem 3.3: deterministic relative-VC conversion
   `abs_empNnRadius_sub_nnRadius_le_of_not_vc`, exponential tail calibration for `betaN`, and
   uniform high-probability bounds `probReal_uniform_nnRadius_bound` and
   `probReal_iSup_nnRadius_bound`.
3. Theorem 3.4: leave-one-out empirical set-probability identities,
   dimension-free sample-point deviation bound `abs_empNnRadius_sub_nnRadius_sample_le` (valid
   under arbitrary distance ties without needing $p + \varepsilon < 1$), exponential tail
   calibration for `alphaN`, and high-probability sample-point guarantees
   `probReal_sample_nnRadius_bound` and `probReal_sample_nnRadius_bound_of_a1`.

## Main declarations

- `Papers.arxiv_1907_03813.measurable_empNnRadius`,
  `Papers.arxiv_1907_03813.measurable_empNnRadius_eval`,
  `Papers.arxiv_1907_03813.forall_abs_empNnRadius_sub_le_iff_denseSeq`,
  `Papers.arxiv_1907_03813.measurableSet_uniform_nnRadius_le`.
- `Papers.arxiv_1907_03813.abs_empNnRadius_sub_nnRadius_le_of_not_vc`,
  `Papers.arxiv_1907_03813.five_le_mul_betaN_sq`,
  `Papers.arxiv_1907_03813.four_mul_pow_mul_exp_betaN_eq`,
  `Papers.arxiv_1907_03813.four_mul_pow_mul_exp_betaN_le`,
  `Papers.arxiv_1907_03813.probReal_uniform_nnRadius_bound`,
  `Papers.arxiv_1907_03813.probReal_iSup_nnRadius_bound`.
- `Papers.arxiv_1907_03813.empSetProb_eq_succAbove`,
  `Papers.arxiv_1907_03813.empSetProb_succAbove_le`,
  `Papers.arxiv_1907_03813.abs_empNnRadius_sub_nnRadius_sample_le`,
  `Papers.arxiv_1907_03813.five_le_mul_alphaN_sq`,
  `Papers.arxiv_1907_03813.four_mul_exp_alphaN_le`,
  `Papers.arxiv_1907_03813.probReal_sample_nnRadius_bound`,
  `Papers.arxiv_1907_03813.probReal_sample_nnRadius_bound_of_a1`.

## Source correspondence

From `main.tex` (`arXiv:1907.03813v1`):
- Section 3.2, Theorem 3.3 (lines 270–275) and Appendix B.1 (lines 414–463):
  `abs_empNnRadius_sub_nnRadius_le_of_not_vc`, `probReal_uniform_nnRadius_bound`,
  `probReal_iSup_nnRadius_bound`.
- Section 3.2, Theorem 3.4 (lines 279–285) and Appendix B.2 (lines
  465–503): `empSetProb_eq_succAbove`, `abs_empNnRadius_sub_nnRadius_sample_le`,
  `probReal_sample_nnRadius_bound`, `probReal_sample_nnRadius_bound_of_a1`.

## Formalization Notes

Theorem 3.3 requires global `(A1)` with exact ball mass `p` (`AssumptionA1`) and `p + β_n^2 +
β_n √p < 1` alongside `β_n^2 + β_n √p < ε₀`, while Theorem 3.4 requires `P`-almost-everywhere
continuity of ball mass at `r_p(x)` (`AssumptionA1AEContinuous`) and `α_n^2 + α_n √p' + 1 / n <
ε₀`; see `Papers/arxiv-1907.03813/README.md`, `ErrataAssumptions.lean`, and
`ErrataFiniteSample.lean`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1907_03813

/-! ### 1. Measurability and Countable Dense Reduction -/

section MeasurabilityAndDense

/-- Measurability of the empirical $p$-nearest-neighbor radius `S ↦ empNnRadius S p x` at a fixed
query point `x` when `p < 1`. -/
theorem measurable_empNnRadius {d n : ℕ} [NeZero n] {p : ℝ} (hp : p < 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ empNnRadius S p x := by
  refine measurable_of_Iic fun r ↦ ?_
  by_cases hr : 0 ≤ r
  · have hpre :
        (fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ empNnRadius S p x) ⁻¹' Set.Iic r =
          (fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦
            empSetProb S (Metric.closedBall x r)) ⁻¹' Set.Ici p := by
      ext S
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, empNnRadius_def]
      rw [nnRadius_le_iff_le_measureReal hp x hr,
        ← empSetProb_eq_empiricalMeasureOfFintype S Metric.isClosed_closedBall.measurableSet]
    rw [hpre]
    exact (measurable_empSetProb n Metric.isClosed_closedBall.measurableSet) measurableSet_Ici
  · have hpre :
        (fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ empNnRadius S p x) ⁻¹' Set.Iic r = ∅ := by
      ext S
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hr) (empNnRadius_nonneg S p x)
    rw [hpre]
    exact MeasurableSet.empty

/-- Measurability of the empirical $p$-nearest-neighbor radius evaluated at the `i`-th sample point
`S ↦ empNnRadius S p (S i)` when `p < 1`. -/
theorem measurable_empNnRadius_eval {d n : ℕ} [NeZero n] {p : ℝ} (hp : p < 1) (i : Fin n) :
    Measurable fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ empNnRadius S p (S i) := by
  classical
  refine measurable_of_Iic fun r ↦ ?_
  by_cases hr : 0 ≤ r
  · let countFn : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun S ↦
      (∑ j : Fin n, (Set.Iic r).indicator (1 : ℝ → ℝ) (dist (S i) (S j))) / n
    have hcount_meas : Measurable countFn :=
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_one.indicator measurableSet_Iic).comp
          (continuous_dist.measurable.comp
            ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))).div_const _
    have hpre :
        (fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ empNnRadius S p (S i)) ⁻¹' Set.Iic r =
          countFn ⁻¹' Set.Ici p := by
      ext S
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, empNnRadius_def]
      rw [nnRadius_le_iff_le_measureReal hp (S i) hr,
        ← empSetProb_eq_empiricalMeasureOfFintype S Metric.isClosed_closedBall.measurableSet,
        empSetProb_eq_sum_indicator]
      have hsum :
          ∑ j : Fin n, (Metric.closedBall (S i) r).indicator
              (1 : EuclideanSpace ℝ (Fin d) → ℝ) (S j) =
            ∑ j : Fin n, (Set.Iic r).indicator (1 : ℝ → ℝ) (dist (S i) (S j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : dist (S i) (S j) ≤ r
        · have hm : S j ∈ Metric.closedBall (S i) r := by
            rwa [Metric.mem_closedBall, dist_comm]
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem (Set.mem_Iic.mpr hj),
            Pi.one_apply, Pi.one_apply]
        · have hm : S j ∉ Metric.closedBall (S i) r := by
            simpa [Metric.mem_closedBall, dist_comm] using hj
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (Set.mem_Iic.not.mpr hj)]
      rw [hsum]
    rw [hpre]
    exact hcount_meas measurableSet_Ici
  · have hpre :
        (fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ empNnRadius S p (S i)) ⁻¹' Set.Iic r = ∅ := by
      ext S
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hr) (empNnRadius_nonneg S p (S i))
    rw [hpre]
    exact MeasurableSet.empty

/-- Reduction of the all-points uniform deviation `|empNnRadius S p x - nnRadius P p x| ≤ B`
to the countable dense sequence `TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d))`. -/
theorem forall_abs_empNnRadius_sub_le_iff_denseSeq {d n : ℕ} [NeZero n]
    (S : Fin n → EuclideanSpace ℝ (Fin d)) (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {p : ℝ} (hp : p < 1) (B : ℝ) :
    (∀ x : EuclideanSpace ℝ (Fin d), |empNnRadius S p x - nnRadius P p x| ≤ B) ↔
      ∀ k : ℕ, |empNnRadius S p (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k) -
        nnRadius P p (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k)| ≤ B := by
  refine ⟨fun h k ↦ h _, fun h x ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp
    (TopologicalSpace.denseRange_denseSeq (EuclideanSpace ℝ (Fin d))) x (ε / 2) (by positivity)
  let y := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k
  have h1 := abs_empNnRadius_sub_le_dist S hp x y
  have h2 := h k
  have h3 := abs_nnRadius_sub_le_dist (P := P) hp y x
  rw [dist_comm] at h3
  have habs1 := abs_add_le (empNnRadius S p x - empNnRadius S p y)
    ((empNnRadius S p y - nnRadius P p y) + (nnRadius P p y - nnRadius P p x))
  have habs2 := abs_add_le (empNnRadius S p y - nnRadius P p y)
    (nnRadius P p y - nnRadius P p x)
  have hsplit : empNnRadius S p x - nnRadius P p x =
      (empNnRadius S p x - empNnRadius S p y) +
        ((empNnRadius S p y - nnRadius P p y) + (nnRadius P p y - nnRadius P p x)) := by ring
  rw [← hsplit] at habs1
  linarith

/-- Measurability of the uniform $p$-NN radius deviation event over all `x`. -/
theorem measurableSet_uniform_nnRadius_le {d n : ℕ} [NeZero n]
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {p : ℝ} (hp : p < 1)
    (B : ℝ) :
    MeasurableSet {S : Fin n → EuclideanSpace ℝ (Fin d) |
      ∀ x : EuclideanSpace ℝ (Fin d), |empNnRadius S p x - nnRadius P p x| ≤ B} := by
  have heq : {S : Fin n → EuclideanSpace ℝ (Fin d) |
        ∀ x : EuclideanSpace ℝ (Fin d), |empNnRadius S p x - nnRadius P p x| ≤ B} =
      ⋂ k : ℕ, {S : Fin n → EuclideanSpace ℝ (Fin d) |
        |empNnRadius S p (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k) -
          nnRadius P p (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k)| ≤ B} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact forall_abs_empNnRadius_sub_le_iff_denseSeq S P hp B
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ ?_
  let y := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k
  exact (continuous_abs.measurable.comp ((measurable_empNnRadius hp y).sub measurable_const))
    measurableSet_Iic

end MeasurabilityAndDense

/-! ### 2. Uniform Euclidean Bounds (Theorem 3.3) -/

section UniformEuclideanBounds

/-- Pointwise deterministic radius-deviation bound from the two-sided relative-VC inequalities
over all closed balls under local `(A1)` continuity and perturbation assumptions at `x`. -/
theorem abs_empNnRadius_sub_nnRadius_le_of_not_vc {d n : ℕ} [NeZero n]
    {S : Fin n → EuclideanSpace ℝ (Fin d)} {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] {x : EuclideanSpace ℝ (Fin d)} {p C ε₀ β : ℝ}
    (hC : 0 < C) (hβ : 0 < β) (hε_lt : β ^ 2 + β * √p < ε₀)
    (hp_add : p + β ^ 2 + β * √p < 1)
    (hmass : P.real (Metric.closedBall x (nnRadius P p x)) = p)
    (hpert : ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ → ∀ η : ℝ,
      |P.real (Metric.closedBall x (nnRadius P p x + η)) -
          P.real (Metric.closedBall x (nnRadius P p x))| ≤ ε →
        |η| < C * ε)
    (hlower : ∀ B ∈ allClosedBalls (EuclideanSpace ℝ (Fin d)),
      ¬ (β ^ 2 + β * √(empSetProb S B) < P.real B - empSetProb S B))
    (hupper : ∀ B ∈ allClosedBalls (EuclideanSpace ℝ (Fin d)),
      ¬ (β ^ 2 + β * √(P.real B) < empSetProb S B - P.real B)) :
    |empNnRadius S p x - nnRadius P p x| ≤ C * (β ^ 2 + β * √p) := by
  set ε' : ℝ := β ^ 2 + β * √p
  have hε'_pos : 0 < ε' := add_pos_of_pos_of_nonneg (sq_pos_of_pos hβ)
    (mul_nonneg hβ.le (Real.sqrt_nonneg p))
  have hp_add' : p + ε' < 1 := by simpa only [ε', add_assoc] using hp_add
  have hp_lt : p < 1 := by linarith
  have hCε'_pos : 0 < C * ε' := mul_pos hC hε'_pos
  have h_upper : empNnRadius S p x ≤ nnRadius P p x + C * ε' := by
    let rPlus : ℝ := nnRadius P (p + ε') x
    have hrPlus_mass : p + β ^ 2 + β * √p ≤ P.real (Metric.closedBall x rPlus) := by
      simpa only [ε', add_assoc] using le_measureReal_closedBall_nnRadius hp_add' x
    have hemp_ge : p ≤ empSetProb S (Metric.closedBall x rPlus) :=
      le_empSetProb_of_not_relative_lower hβ.le
        (hlower (Metric.closedBall x rPlus) (closedBall_mem_allClosedBalls x rPlus)) hrPlus_mass
    have hemp_le : empNnRadius S p x ≤ rPlus := by
      rw [empNnRadius_def]
      refine nnRadius_le_of_le_measureReal (nnRadius_nonneg P (p + ε') x) ?_
      rwa [← empSetProb_eq_empiricalMeasureOfFintype S Metric.isClosed_closedBall.measurableSet]
    refine hemp_le.trans (le_of_not_gt fun hlt ↦ ?_)
    let s : ℝ := nnRadius P p x + C * ε'
    have hs_nn : 0 ≤ s := add_nonneg (nnRadius_nonneg P p x) hCε'_pos.le
    have hs_lt : P.real (Metric.closedBall x s) < p + ε' :=
      (lt_nnRadius_iff_measureReal_lt hp_add' x hs_nn).mp hlt
    have hs_ge : p ≤ P.real (Metric.closedBall x s) := by
      rw [← hmass]
      exact measureReal_mono (Metric.closedBall_subset_closedBall (by dsimp [s]; linarith))
    have hdiff : |P.real (Metric.closedBall x (nnRadius P p x + C * ε')) -
        P.real (Metric.closedBall x (nnRadius P p x))| ≤ ε' := by
      dsimp only [s] at hs_lt hs_ge
      rw [hmass, abs_of_nonneg (sub_nonneg.mpr hs_ge)]
      linarith
    have habs := hpert hε'_pos hε_lt (C * ε') hdiff
    rw [abs_of_pos hCε'_pos] at habs
    exact lt_irrefl _ habs
  have h_lower : nnRadius P p x ≤ empNnRadius S p x + C * ε' := by
    refine le_of_not_gt fun hlt ↦ ?_
    let u : ℝ := nnRadius P p x - C * ε'
    have hu_gt : empNnRadius S p x < u := by dsimp [u]; linarith
    have hu_nn : 0 ≤ u := (empNnRadius_nonneg S p x).trans hu_gt.le
    have hemp_ge : p ≤ empSetProb S (Metric.closedBall x u) := by
      rw [empSetProb_eq_empiricalMeasureOfFintype S Metric.isClosed_closedBall.measurableSet,
        ← nnRadius_le_iff_le_measureReal hp_lt x hu_nn, ← empNnRadius_def]
      exact hu_gt.le
    have hu_lt_p : P.real (Metric.closedBall x u) < p :=
      (lt_nnRadius_iff_measureReal_lt hp_lt x hu_nn).mp (by dsimp [u]; linarith)
    have hnot_lt_sub : ¬ (P.real (Metric.closedBall x u) < p - β ^ 2 - β * √p) := fun hsub ↦ by
      have hemp_lt := empSetProb_lt_of_not_relative_upper hβ.le
        (hupper (Metric.closedBall x u) (closedBall_mem_allClosedBalls x u)) hsub
      linarith
    have hdiff : |P.real (Metric.closedBall x (nnRadius P p x + -(C * ε'))) -
        P.real (Metric.closedBall x (nnRadius P p x))| ≤ ε' := by
      rw [← sub_eq_add_neg]
      change |P.real (Metric.closedBall x u) - P.real (Metric.closedBall x (nnRadius P p x))| ≤ ε'
      rw [hmass, abs_of_neg (sub_neg.mpr hu_lt_p), neg_sub]
      linarith
    have habs := hpert hε'_pos hε_lt (-(C * ε')) hdiff
    rw [abs_neg, abs_of_pos hCε'_pos] at habs
    exact lt_irrefl _ habs
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Calibration lower bound `5 ≤ n * (betaN d n δ)^2` for `1 ≤ n` and `δ ∈ (0, 1)`. -/
theorem five_le_mul_betaN_sq (d : ℕ) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    5 ≤ (n : ℝ) * betaN d n δ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : 0 ≤ Real.log (2 * (n : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hexp2 : Real.exp 2 < 8 := by
    have he1 := Real.exp_one_lt_d9
    have hsq : Real.exp 1 ^ 2 < 8 := by nlinarith [Real.exp_pos 1]
    simpa [← Real.exp_nat_mul] using hsq
  have hlog8 : 2 < Real.log (8 / δ) := by
    rw [Real.lt_log_iff_exp_lt (div_pos (by norm_num) hδ0)]
    have h8lt : (8 : ℝ) < 8 / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
    exact hexp2.trans h8lt
  have hsum_pos : 0 ≤ ((d : ℝ) + 1) * Real.log (2 * (n : ℝ)) + Real.log (8 / δ) :=
    add_nonneg (mul_nonneg (by positivity) hlog2) (by linarith)
  rw [betaN_def, Real.sq_sqrt (mul_nonneg (div_nonneg (by norm_num) hn_pos.le) hsum_pos),
    ← mul_assoc, mul_div_cancel₀ _ hn_pos.ne']
  have h1 : 0 ≤ ((d : ℝ) + 1) * Real.log (2 * (n : ℝ)) := mul_nonneg (by positivity) hlog2
  linarith

/-- Exact exponential identity `4 * (2n)^(d+1) * exp(-n * (betaN d n δ)^2 / 4) = δ / 2`. -/
theorem four_mul_pow_mul_exp_betaN_eq (d : ℕ) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    4 * (2 * (n : ℝ)) ^ (d + 1) * Real.exp (-(n : ℝ) * betaN d n δ ^ 2 / 4) = δ / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n_pos : 0 < 2 * (n : ℝ) := by positivity
  have h8δ_pos : 0 < 8 / δ := div_pos (by norm_num) hδ0
  have hlog1 : 0 ≤ Real.log (2 * (n : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlog2 : 0 ≤ Real.log (8 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hsum_nn : 0 ≤ ((d : ℝ) + 1) * Real.log (2 * (n : ℝ)) + Real.log (8 / δ) :=
    add_nonneg (mul_nonneg (by positivity) hlog1) hlog2
  have hsq : betaN d n δ ^ 2 =
      (4 / (n : ℝ)) * (((d : ℝ) + 1) * Real.log (2 * (n : ℝ)) + Real.log (8 / δ)) := by
    rw [betaN_def, Real.sq_sqrt (mul_nonneg (div_nonneg (by norm_num) hn_pos.le) hsum_nn)]
  have hexp_arg : -(n : ℝ) * betaN d n δ ^ 2 / 4 =
      -(((d : ℝ) + 1) * Real.log (2 * (n : ℝ)) + Real.log (8 / δ)) := by
    rw [hsq]
    field_simp [hn_pos.ne']
  have hcast : ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hexp_arg, Real.exp_neg, Real.exp_add, hcast, Real.exp_nat_mul,
    Real.exp_log h2n_pos, Real.exp_log h8δ_pos]
  field_simp [h2n_pos.ne', hδ0.ne']
  ring

/-- Tail upper bound `4 * (2n)^(d+1) * exp(-n * (betaN d n δ)^2 / 4) ≤ δ`. -/
theorem four_mul_pow_mul_exp_betaN_le (d : ℕ) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    4 * (2 * (n : ℝ)) ^ (d + 1) * Real.exp (-(n : ℝ) * betaN d n δ ^ 2 / 4) ≤ δ := by
  rw [four_mul_pow_mul_exp_betaN_eq d hn hδ0 hδ1]
  linarith

/-- **Uniform $p$-NN radius convergence bound over $\mathbb{R}^d$**: under `AssumptionA1 P p C ε₀`,
for $d \ge 1$, $n \ge 1$, $\delta \in (0, 1)$, $\beta_n^2 + \beta_n \sqrt{p} < \varepsilon_0$, and
$p + \beta_n^2 + \beta_n \sqrt{p} < 1$, with probability at least $1 - \delta$ we have
$\sup_x |\hat{r}_p(x) - r_p(x)| \le C (\beta_n^2 + \beta_n \sqrt{p})$. -/
theorem probReal_uniform_nnRadius_bound {d n : ℕ} (hd : 1 ≤ d) [NeZero n]
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {p C ε₀ δ : ℝ} (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha1 : AssumptionA1 P p C ε₀)
    (hε_lt : betaN d n δ ^ 2 + betaN d n δ * √p < ε₀)
    (hp_add : p + betaN d n δ ^ 2 + betaN d n δ * √p < 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {S : Fin n → EuclideanSpace ℝ (Fin d) |
        ∀ x : EuclideanSpace ℝ (Fin d),
          |empNnRadius S p x - nnRadius P p x| ≤ C * (betaN d n δ ^ 2 + betaN d n δ * √p)} := by
  rw [assumptionA1_def] at ha1
  rcases ha1 with ⟨hC, _, hmass, hpert⟩
  let μn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
  let B : ℝ := C * (betaN d n δ ^ 2 + betaN d n δ * √p)
  let good : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {S | ∀ x : EuclideanSpace ℝ (Fin d), |empNnRadius S p x - nnRadius P p x| ≤ B}
  let bad : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {S | (∃ C' ∈ allClosedBalls (EuclideanSpace ℝ (Fin d)),
        betaN d n δ ^ 2 + betaN d n δ * √(empSetProb S C') < P.real C' - empSetProb S C') ∨
      (∃ C' ∈ allClosedBalls (EuclideanSpace ℝ (Fin d)),
        betaN d n δ ^ 2 + betaN d n δ * √(P.real C') < empSetProb S C' - P.real C')}
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hsub : goodᶜ ⊆ bad := by
    intro S hS
    by_contra hnot
    simp only [bad, Set.mem_ofPred_eq, not_or, not_exists, not_and] at hnot
    apply hS
    intro x
    exact abs_empNnRadius_sub_nnRadius_le_of_not_vc hC (betaN_pos d hn hδ0 hδ1) hε_lt hp_add
      (hmass x) (hpert x) hnot.1 hnot.2
  have hgood_meas : MeasurableSet good := measurableSet_uniform_nnRadius_le P hp1 B
  have hcompl_eq : μn.real goodᶜ = 1 - μn.real good := by
    rw [measureReal_compl hgood_meas, probReal_univ]
  have hbad_le : μn.real bad ≤ δ := by
    have hvc := measureReal_relative_allClosedBalls_euclidean_gt_le hd hn P
      (betaN_pos d hn hδ0 hδ1) (five_le_mul_betaN_sq d hn hδ0 hδ1)
    exact hvc.trans (four_mul_pow_mul_exp_betaN_le d hn hδ0 hδ1)
  have hcompl_le : μn.real goodᶜ ≤ δ := (measureReal_mono hsub).trans hbad_le
  linarith

/-- Supremum-norm formulation of `probReal_uniform_nnRadius_bound`. -/
theorem probReal_iSup_nnRadius_bound {d n : ℕ} (hd : 1 ≤ d) [NeZero n]
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {p C ε₀ δ : ℝ} (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha1 : AssumptionA1 P p C ε₀)
    (hε_lt : betaN d n δ ^ 2 + betaN d n δ * √p < ε₀)
    (hp_add : p + betaN d n δ ^ 2 + betaN d n δ * √p < 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {S : Fin n → EuclideanSpace ℝ (Fin d) |
        BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
          |empNnRadius S p x - nnRadius P p x|) ∧
        (⨆ x : EuclideanSpace ℝ (Fin d), |empNnRadius S p x - nnRadius P p x|) ≤
          C * (betaN d n δ ^ 2 + betaN d n δ * √p)} := by
  have heq : {S : Fin n → EuclideanSpace ℝ (Fin d) |
        BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
          |empNnRadius S p x - nnRadius P p x|) ∧
        (⨆ x : EuclideanSpace ℝ (Fin d), |empNnRadius S p x - nnRadius P p x|) ≤
          C * (betaN d n δ ^ 2 + betaN d n δ * √p)} =
      {S : Fin n → EuclideanSpace ℝ (Fin d) |
        ∀ x : EuclideanSpace ℝ (Fin d),
          |empNnRadius S p x - nnRadius P p x| ≤ C * (betaN d n δ ^ 2 + betaN d n δ * √p)} := by
    ext S
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hbdd, hsup⟩ x ↦ (le_ciSup hbdd x).trans hsup, fun h ↦ ?_⟩
    exact ⟨⟨_, Set.forall_mem_range.mpr h⟩, ciSup_le h⟩
  rw [heq]
  exact probReal_uniform_nnRadius_bound hd P hp1 hδ0 hδ1 ha1 hε_lt hp_add

end UniformEuclideanBounds

/-! ### 3. Sample-Point Bounds (Theorem 3.4) -/

section SamplePointBounds

/-- Leave-one-out empirical probability identity: when `X i ∈ B`, removing index `i` via
`i.succAbove` expresses `empSetProb X B` as `(1 + m * empSetProb (X ∘ i.succAbove) B) / (m + 1)`.
-/
theorem empSetProb_eq_succAbove {E : Type*} {m : ℕ} (hm : 1 ≤ m) (X : Fin (m + 1) → E)
    (i : Fin (m + 1)) {B : Set E} (hi : X i ∈ B) :
    empSetProb X B = (1 + (m : ℝ) * empSetProb (X ∘ i.succAbove) B) / (m + 1) := by
  classical
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [empSetProb_eq_sum_indicator, empSetProb_eq_sum_indicator,
    Fin.sum_univ_succAbove (fun j ↦ B.indicator (1 : E → ℝ) (X j)) i,
    Set.indicator_of_mem hi, Pi.one_apply, Nat.cast_add, Nat.cast_one]
  have hmul : (m : ℝ) * ((∑ j : Fin m, B.indicator (1 : E → ℝ) (X (i.succAbove j))) / m) =
      ∑ j : Fin m, B.indicator (1 : E → ℝ) (X (i.succAbove j)) :=
    mul_div_cancel₀ _ hm_ne
  simp only [Function.comp_apply, hmul]

/-- Leave-one-out monotonicity: when `X i ∈ B` and `1 ≤ m`,
`empSetProb (X ∘ i.succAbove) B ≤ empSetProb X B`. -/
theorem empSetProb_succAbove_le {E : Type*} {m : ℕ} (hm : 1 ≤ m) (X : Fin (m + 1) → E)
    (i : Fin (m + 1)) {B : Set E} (hi : X i ∈ B) :
    empSetProb (X ∘ i.succAbove) B ≤ empSetProb X B := by
  rw [empSetProb_eq_succAbove hm X i hi, le_div_iff₀ (by positivity)]
  have hle : empSetProb (X ∘ i.succAbove) B ≤ 1 := empSetProb_le_one _ _
  linarith

/-- Deterministic leave-one-out bound at sample point `X i` for `p = k / (m + 1)` and
`p' = (k - 1) / m` (`1 ≤ m`, `1 ≤ k < m + 1`), valid under arbitrary distance ties and without
assuming `p + ... < 1`. -/
theorem abs_empNnRadius_sub_nnRadius_sample_le {d m k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k)
    (hkm : k < m + 1) (X : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (m + 1))
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] {C ε₀ α : ℝ}
    (hC : 0 < C) (hα : 0 < α)
    (hε_lt : α ^ 2 + α * √(((k - 1 : ℕ) : ℝ) / (m : ℝ)) + 1 / ((m + 1 : ℕ) : ℝ) < ε₀)
    (hmass : P.real (Metric.closedBall (X i) (nnRadius P ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) (X i))) =
      (k : ℝ) / ((m + 1 : ℕ) : ℝ))
    (hpert : ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ → ∀ η : ℝ,
      |P.real (Metric.closedBall (X i) (nnRadius P ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) (X i) + η)) -
          P.real (Metric.closedBall (X i) (nnRadius P ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) (X i)))| ≤ ε →
        |η| < C * ε)
    (hlower : ∀ B ∈ concentricClosedBalls (X i),
      ¬ (α ^ 2 + α * √(empSetProb (X ∘ i.succAbove) B) <
        P.real B - empSetProb (X ∘ i.succAbove) B))
    (hupper : ∀ B ∈ concentricClosedBalls (X i),
      ¬ (α ^ 2 + α * √(P.real B) <
        empSetProb (X ∘ i.succAbove) B - P.real B)) :
    |empNnRadius X ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) (X i) -
        nnRadius P ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) (X i)| ≤
      C * (α ^ 2 + α * √(((k - 1 : ℕ) : ℝ) / (m : ℝ)) + 1 / ((m + 1 : ℕ) : ℝ)) := by
  let n : ℕ := m + 1
  let p : ℝ := (k : ℝ) / (n : ℝ)
  let p' : ℝ := ((k - 1 : ℕ) : ℝ) / (m : ℝ)
  let x : EuclideanSpace ℝ (Fin d) := X i
  let X_loo : Fin m → EuclideanSpace ℝ (Fin d) := X ∘ i.succAbove
  let ε : ℝ := α ^ 2 + α * √p' + 1 / (n : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_lt : p < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkm)
  have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
  have hn_eq : (n : ℝ) = (m : ℝ) + 1 := by simp only [n, Nat.cast_add, Nat.cast_one]
  have hp_sub_p' : p - p' ≤ 1 / (n : ℝ) := by
    dsimp only [p', p]
    rw [hkm1, div_sub_div _ _ hn_pos.ne' hm_pos.ne', one_div,
      div_le_iff₀ (mul_pos hn_pos hm_pos)]
    have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hmul : (n : ℝ)⁻¹ * ((n : ℝ) * (m : ℝ)) = (m : ℝ) := by
      rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    rw [hmul, hn_eq]
    nlinarith
  have hmass' : P.real (Metric.closedBall x (nnRadius P p x)) = p := hmass
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have h1 : 0 < α ^ 2 := sq_pos_of_pos hα
    have h2 : 0 ≤ α * √p' := mul_nonneg hα.le (Real.sqrt_nonneg _)
    have h3 : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
    linarith
  have hCε_pos : 0 < C * ε := mul_pos hC hε_pos
  have h_upper : empNnRadius X p x ≤ nnRadius P p x + C * ε := by
    refine le_of_not_gt fun hlt ↦ ?_
    let s : ℝ := nnRadius P p x + C * ε
    have hs_nn : 0 ≤ s := add_nonneg (nnRadius_nonneg P p x) hCε_pos.le
    have hemp_lt : empSetProb X (Metric.closedBall x s) < p := by
      rw [empSetProb_eq_empiricalMeasureOfFintype X Metric.isClosed_closedBall.measurableSet]
      rw [empNnRadius_def] at hlt
      exact (lt_nnRadius_iff_measureReal_lt hp_lt x hs_nn).mp hlt
    have hs_mem : X i ∈ Metric.closedBall x s := Metric.mem_closedBall_self hs_nn
    have hloo_lt : empSetProb X_loo (Metric.closedBall x s) < p' := by
      rw [empSetProb_eq_succAbove hm X i hs_mem] at hemp_lt
      dsimp only [p, p'] at hemp_lt ⊢
      rw [hkm1, lt_div_iff₀ hm_pos]
      have h1 : 1 + (m : ℝ) * empSetProb X_loo (Metric.closedBall x s) < (k : ℝ) := by
        have h' := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1) hn_pos).mp hemp_lt
        rw [hn_eq] at h'
        nlinarith
      linarith
    have hnot := hlower (Metric.closedBall x s) (closedBall_mem_concentricClosedBalls x s)
    have hP_lt : P.real (Metric.closedBall x s) < p + ε := by
      have hsqrt_le : √(empSetProb X_loo (Metric.closedBall x s)) ≤ √p' :=
        Real.sqrt_le_sqrt hloo_lt.le
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le hα.le
      have hle_not : P.real (Metric.closedBall x s) - empSetProb X_loo (Metric.closedBall x s) ≤
          α ^ 2 + α * √(empSetProb X_loo (Metric.closedBall x s)) := not_lt.mp hnot
      have hp'_le_p : p' ≤ p := by
        dsimp only [p', p]
        rw [div_le_div_iff₀ hm_pos hn_pos, hkm1, hn_eq]
        have hle : (k : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ hkm
        nlinarith
      dsimp only [ε]
      linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
    have hP_ge : p ≤ P.real (Metric.closedBall x s) := by
      rw [← hmass']
      exact measureReal_mono (Metric.closedBall_subset_closedBall (by dsimp [s]; linarith))
    have hdiff : |P.real (Metric.closedBall x (nnRadius P p x + C * ε)) -
        P.real (Metric.closedBall x (nnRadius P p x))| ≤ ε := by
      dsimp only [s] at hP_lt hP_ge
      rw [hmass', abs_of_nonneg (sub_nonneg.mpr hP_ge)]
      linarith
    have habs := hpert hε_pos hε_lt (C * ε) hdiff
    rw [abs_of_pos hCε_pos] at habs
    exact lt_irrefl _ habs
  have h_lower : nnRadius P p x ≤ empNnRadius X p x + C * ε := by
    refine le_of_not_gt fun hlt ↦ ?_
    let u : ℝ := nnRadius P p x - C * ε
    have hu_gt : empNnRadius X p x < u := by dsimp [u]; linarith
    have hu_nn : 0 ≤ u := (empNnRadius_nonneg X p x).trans hu_gt.le
    have hemp_ge : p ≤ empSetProb X (Metric.closedBall x u) := by
      rw [empSetProb_eq_empiricalMeasureOfFintype X Metric.isClosed_closedBall.measurableSet,
        ← nnRadius_le_iff_le_measureReal hp_lt x hu_nn, ← empNnRadius_def]
      exact hu_gt.le
    have hu_mem : X i ∈ Metric.closedBall x u := Metric.mem_closedBall_self hu_nn
    have hloo_ge : p' ≤ empSetProb X_loo (Metric.closedBall x u) := by
      rw [empSetProb_eq_succAbove hm X i hu_mem] at hemp_ge
      dsimp only [p, p'] at hemp_ge ⊢
      rw [hkm1, div_le_iff₀ hm_pos]
      have h1 : (k : ℝ) ≤ 1 + (m : ℝ) * empSetProb X_loo (Metric.closedBall x u) := by
        have h' := (div_le_div_iff₀ hn_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp hemp_ge
        rw [hn_eq] at h'
        nlinarith
      linarith
    have hu_lt_p : P.real (Metric.closedBall x u) < p :=
      (lt_nnRadius_iff_measureReal_lt hp_lt x hu_nn).mp (by dsimp [u]; linarith)
    have hnot := hupper (Metric.closedBall x u) (closedBall_mem_concentricClosedBalls x u)
    have hle_not : empSetProb X_loo (Metric.closedBall x u) - P.real (Metric.closedBall x u) ≤
        α ^ 2 + α * √(P.real (Metric.closedBall x u)) := not_lt.mp hnot
    have hp_sub_le : p - P.real (Metric.closedBall x u) ≤ ε := by
      rcases lt_or_ge (P.real (Metric.closedBall x u)) p' with hlt_p' | hge_p'
      · have hmul := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlt_p'.le) hα.le
        dsimp only [ε]
        linarith
      · have hsq_nn : 0 ≤ α ^ 2 + α * √p' :=
          add_nonneg (sq_nonneg _) (mul_nonneg hα.le (Real.sqrt_nonneg _))
        dsimp only [ε]
        linarith
    have hdiff : |P.real (Metric.closedBall x (nnRadius P p x + -(C * ε))) -
        P.real (Metric.closedBall x (nnRadius P p x))| ≤ ε := by
      rw [← sub_eq_add_neg]
      change |P.real (Metric.closedBall x u) - P.real (Metric.closedBall x (nnRadius P p x))| ≤ ε
      rw [hmass', abs_of_neg (sub_neg.mpr hu_lt_p), neg_sub]
      exact hp_sub_le
    have habs := hpert hε_pos hε_lt (-(C * ε)) hdiff
    rw [abs_neg, abs_of_pos hCε_pos] at habs
    exact lt_irrefl _ habs
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Calibration lower bound `5 ≤ (n - 1) * (alphaN n δ)^2` for `2 ≤ n` and `δ ∈ (0, 1)`. -/
theorem five_le_mul_alphaN_sq {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    5 ≤ ((n - 1 : ℕ) : ℝ) * alphaN n δ ^ 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlog1 : 0 ≤ Real.log (2 * ((n : ℝ) - 1)) := Real.log_nonneg (by linarith)
  have hexp2 : Real.exp 2 < 8 := by
    have he1 := Real.exp_one_lt_d9
    have hsq : Real.exp 1 ^ 2 < 8 := by nlinarith [Real.exp_pos 1]
    simpa [← Real.exp_nat_mul] using hsq
  have hlog8 : 2 < Real.log (8 * (n : ℝ) / δ) := by
    rw [Real.lt_log_iff_exp_lt (div_pos (by positivity) hδ0)]
    have h8lt : (8 : ℝ) < 8 * (n : ℝ) / δ := (lt_div_iff₀ hδ0).mpr (by nlinarith)
    exact hexp2.trans h8lt
  have hsum_nn : 0 ≤ Real.log (2 * ((n : ℝ) - 1)) + Real.log (8 * (n : ℝ) / δ) :=
    add_nonneg hlog1 (by linarith)
  have hsq : alphaN n δ ^ 2 =
      (4 / ((n : ℝ) - 1)) * (Real.log (2 * ((n : ℝ) - 1)) + Real.log (8 * (n : ℝ) / δ)) := by
    rw [alphaN_def, Real.sq_sqrt (mul_nonneg (div_nonneg (by norm_num) hm_pos.le) hsum_nn)]
  rw [hm_eq, hsq, ← mul_assoc, mul_div_cancel₀ _ hm_pos.ne']
  linarith

/-- Tail upper bound `4 * (2(n - 1) + 1) * exp(-(n - 1) * (alphaN n δ)^2 / 4) ≤ δ / n` for
`2 ≤ n` and `δ ∈ (0, 1)`. -/
theorem four_mul_exp_alphaN_le {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    4 * (2 * ((n - 1 : ℕ) : ℝ) + 1) *
        Real.exp (-((n - 1 : ℕ) : ℝ) * alphaN n δ ^ 2 / 4) ≤
      δ / (n : ℝ) := by
  have hm_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2m_pos : 0 < 2 * ((n : ℝ) - 1) := by linarith
  have h8n_pos : 0 < 8 * (n : ℝ) / δ := div_pos (by positivity) hδ0
  have hlog1 : 0 ≤ Real.log (2 * ((n : ℝ) - 1)) := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log (8 * (n : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hsum_nn : 0 ≤ Real.log (2 * ((n : ℝ) - 1)) + Real.log (8 * (n : ℝ) / δ) :=
    add_nonneg hlog1 hlog2
  have hsq : alphaN n δ ^ 2 =
      (4 / ((n : ℝ) - 1)) * (Real.log (2 * ((n : ℝ) - 1)) + Real.log (8 * (n : ℝ) / δ)) := by
    rw [alphaN_def, Real.sq_sqrt (mul_nonneg (div_nonneg (by norm_num) hm_pos.le) hsum_nn)]
  have hexp_arg : -((n - 1 : ℕ) : ℝ) * alphaN n δ ^ 2 / 4 =
      -(Real.log (2 * ((n : ℝ) - 1)) + Real.log (8 * (n : ℝ) / δ)) := by
    rw [hm_eq, hsq]
    field_simp [hm_pos.ne']
  rw [hexp_arg, Real.exp_neg, Real.exp_add, Real.exp_log h2m_pos, Real.exp_log h8n_pos,
    mul_inv, hm_eq]
  have hratio : 4 * (2 * ((n : ℝ) - 1) + 1) * ((2 * ((n : ℝ) - 1))⁻¹ * (8 * (n : ℝ) / δ)⁻¹) =
      ((2 * ((n : ℝ) - 1) + 1) / (4 * ((n : ℝ) - 1))) * (δ / (n : ℝ)) := by
    field_simp [hm_pos.ne', hn_pos.ne', hδ0.ne']
    ring
  rw [hratio]
  have hcoeff : (2 * ((n : ℝ) - 1) + 1) / (4 * ((n : ℝ) - 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  calc ((2 * ((n : ℝ) - 1) + 1) / (4 * ((n : ℝ) - 1))) * (δ / (n : ℝ))
      ≤ 1 * (δ / (n : ℝ)) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = δ / (n : ℝ) := one_mul _

/-- **Sample-point $p$-NN radius convergence bound**: under `AssumptionA1AEContinuous P (k / n) C
ε₀`, for $n \ge 2$, $1 \le k < n$, $\delta \in (0, 1)$, and
$\alpha_n^2 + \alpha_n \sqrt{p'} + 1 / n < \varepsilon_0$, with probability at least $1 - \delta$
we have
$\max_{i=1,\dots,n} |\hat{r}_p(X_i) - r_p(X_i)| \le C (\alpha_n^2 + \alpha_n \sqrt{p'} + 1 / n)$. -/
theorem probReal_sample_nnRadius_bound {d n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k < n) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {C ε₀ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ha1 : AssumptionA1AEContinuous P ((k : ℝ) / (n : ℝ)) C ε₀)
    (hε_lt : alphaN n δ ^ 2 +
      alphaN n δ * √(((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) + 1 / (n : ℝ) < ε₀) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → EuclideanSpace ℝ (Fin d) | ∀ i : Fin n,
        |empNnRadius X ((k : ℝ) / (n : ℝ)) (X i) -
            nnRadius P ((k : ℝ) / (n : ℝ)) (X i)| ≤
          C * (alphaN n δ ^ 2 +
            alphaN n δ * √(((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) + 1 / (n : ℝ))} := by
  obtain ⟨m, hm_succ⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  subst hm_succ
  change 1 - δ ≤ (Measure.pi fun _ : Fin (m + 1) ↦ P).real
    {X : Fin (m + 1) → EuclideanSpace ℝ (Fin d) | ∀ i : Fin (m + 1),
      |empNnRadius X ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) (X i) -
          nnRadius P ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) (X i)| ≤
        C * (alphaN (m + 1) δ ^ 2 +
          alphaN (m + 1) δ * √(((k - 1 : ℕ) : ℝ) / (((m + 1 - 1 : ℕ)) : ℝ)) +
          1 / ((m + 1 : ℕ) : ℝ))}
  rw [assumptionA1AEContinuous_def] at ha1
  rcases ha1 with ⟨hC, _, hae⟩
  have hm : 1 ≤ m := by omega
  let p : ℝ := (k : ℝ) / ((m + 1 : ℕ) : ℝ)
  let p' : ℝ := ((k - 1 : ℕ) : ℝ) / (m : ℝ)
  let B : ℝ := C * (alphaN (m + 1) δ ^ 2 + alphaN (m + 1) δ * √p' + 1 / ((m + 1 : ℕ) : ℝ))
  let E : Type _ := EuclideanSpace ℝ (Fin d)
  let μn : Measure (Fin (m + 1) → E) := Measure.pi fun _ ↦ P
  let μm : Measure (Fin m → E) := Measure.pi fun _ ↦ P
  let good_i (i : Fin (m + 1)) : Set (Fin (m + 1) → E) :=
    {X | |empNnRadius X p (X i) - nnRadius P p (X i)| ≤ B}
  let good : Set (Fin (m + 1) → E) := {X | ∀ i : Fin (m + 1), X ∈ good_i i}
  have hp1 : p < 1 := (div_lt_one (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).mpr
    (by exact_mod_cast hkn)
  have hgood_i_meas : ∀ i : Fin (m + 1), MeasurableSet (good_i i) := fun i ↦ by
    have hm1 : Measurable fun X : Fin (m + 1) → E ↦ empNnRadius X p (X i) :=
      measurable_empNnRadius_eval hp1 i
    have hm2 : Measurable fun X : Fin (m + 1) → E ↦ nnRadius P p (X i) :=
      (continuous_nnRadius hp1).measurable.comp (measurable_pi_apply i)
    exact (continuous_abs.measurable.comp (hm1.sub hm2)) measurableSet_Iic
  have hgood_meas : MeasurableSet good := by
    rw [show good = ⋂ i : Fin (m + 1), good_i i by ext X; simp [good]]
    exact MeasurableSet.iInter hgood_i_meas
  have hα_pos : 0 < alphaN (m + 1) δ := alphaN_pos hn hδ0 hδ1
  have h5 : 5 ≤ (m : ℝ) * alphaN (m + 1) δ ^ 2 := by
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
      five_le_mul_alphaN_sq hn hδ0 hδ1
  have htail : 4 * (2 * (m : ℝ) + 1) * Real.exp (-(m : ℝ) * alphaN (m + 1) δ ^ 2 / 4) ≤
      δ / ((m + 1 : ℕ) : ℝ) := by
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
      four_mul_exp_alphaN_le hn hδ0 hδ1
  have hbad_i : ∀ i : Fin (m + 1), μn (good_i i)ᶜ ≤ ENNReal.ofReal (δ / ((m + 1 : ℕ) : ℝ)) := by
    intro i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) i
    have mp : MeasurePreserving e μn (P.prod μm) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P) i
    have hpre_meas : MeasurableSet (e.symm ⁻¹' (good_i i)ᶜ) :=
      (hgood_i_meas i).compl.preimage e.symm.measurable
    rw [← mp.symm.measure_preimage (hgood_i_meas i).compl.nullMeasurableSet,
      Measure.prod_apply hpre_meas]
    have hae_meas : (fun x : E ↦ μm (Prod.mk x ⁻¹' (e.symm ⁻¹' (good_i i)ᶜ))) ≤ᵐ[P]
        fun _ ↦ ENNReal.ofReal (δ / ((m + 1 : ℕ) : ℝ)) := by
      refine hae.mono fun x ⟨hx_mass, hx_pert⟩ ↦ ?_
      let bad_rel : Set (Fin m → E) :=
        {S_loo | (∃ C' ∈ concentricClosedBalls x,
            alphaN (m + 1) δ ^ 2 + alphaN (m + 1) δ * √(empSetProb S_loo C') <
              P.real C' - empSetProb S_loo C') ∨
          (∃ C' ∈ concentricClosedBalls x,
            alphaN (m + 1) δ ^ 2 + alphaN (m + 1) δ * √(P.real C') <
              empSetProb S_loo C' - P.real C')}
      have hsub_rel : Prod.mk x ⁻¹' (e.symm ⁻¹' (good_i i)ᶜ) ⊆ bad_rel := by
        intro S_loo hS_loo
        by_contra hnot
        simp only [bad_rel, Set.mem_ofPred_eq, not_or, not_exists, not_and] at hnot
        simp only [Set.mem_preimage, Set.mem_compl_iff, good_i, Set.mem_ofPred_eq] at hS_loo
        apply hS_loo
        let X : Fin (m + 1) → E := e.symm (x, S_loo)
        have hXi : X i = x := by
          dsimp [X, e]
          rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            Fin.insertNth_apply_same]
        have hXloo : X ∘ i.succAbove = S_loo := by
          funext j
          dsimp [X, e]
          rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            Fin.insertNth_apply_succAbove]
        have hres := abs_empNnRadius_sub_nnRadius_sample_le hm hk1 hkn X i hC hα_pos
          (by simpa [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hε_lt)
          (by simpa only [Nat.succ_eq_add_one, hXi] using hx_mass)
          (by simpa only [Nat.succ_eq_add_one, hXi] using hx_pert)
          (by simpa only [hXi, hXloo] using hnot.1)
          (by simpa only [hXi, hXloo] using hnot.2)
        simpa only [B, p, p'] using hres
      have hrel := measureReal_relative_concentricClosedBalls_gt_le P x hm hα_pos h5
      have hle_real : μm.real bad_rel ≤ δ / ((m + 1 : ℕ) : ℝ) := hrel.trans htail
      have hle_enn : μm bad_rel ≤ ENNReal.ofReal (δ / ((m + 1 : ℕ) : ℝ)) :=
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μm _) (by positivity)).mpr hle_real
      exact (measure_mono hsub_rel).trans hle_enn
    calc ∫⁻ x, μm (Prod.mk x ⁻¹' (e.symm ⁻¹' (good_i i)ᶜ)) ∂P
        ≤ ∫⁻ _ : E, ENNReal.ofReal (δ / ((m + 1 : ℕ) : ℝ)) ∂P := lintegral_mono_ae hae_meas
      _ = ENNReal.ofReal (δ / ((m + 1 : ℕ) : ℝ)) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hcompl_eq : goodᶜ = ⋃ i : Fin (m + 1), (good_i i)ᶜ := by
    ext X
    simp [good]
  have hbad_total : μn goodᶜ ≤ ENNReal.ofReal δ := by
    rw [hcompl_eq]
    calc μn (⋃ i : Fin (m + 1), (good_i i)ᶜ)
        ≤ ∑' i : Fin (m + 1), μn (good_i i)ᶜ := measure_iUnion_le _
      _ = ∑ i : Fin (m + 1), μn (good_i i)ᶜ := tsum_fintype _
      _ ≤ ∑ _i : Fin (m + 1), ENNReal.ofReal (δ / ((m + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hbad_i i
      _ = ENNReal.ofReal δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            mul_div_cancel₀ _ (by positivity)]
  have hcompl_real_le : μn.real goodᶜ ≤ δ := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hδ0.le hbad_total
  have hcompl_real_eq : μn.real goodᶜ = 1 - μn.real good := by
    rw [measureReal_compl hgood_meas, probReal_univ]
  have hgood_ge : 1 - δ ≤ μn.real good := by linarith
  have hset_eq : good =
      {X : Fin (m + 1) → EuclideanSpace ℝ (Fin d) | ∀ i : Fin (m + 1),
        |empNnRadius X ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) (X i) -
            nnRadius P ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) (X i)| ≤
          C * (alphaN (m + 1) δ ^ 2 +
            alphaN (m + 1) δ * √(((k - 1 : ℕ) : ℝ) / (((m + 1 - 1 : ℕ)) : ℝ)) +
            1 / ((m + 1 : ℕ) : ℝ))} := by
    ext X
    simp only [good, good_i, B, p, p', Set.mem_ofPred_eq, Nat.add_sub_cancel]
    exact Iff.rfl
  simpa only [μn, hset_eq] using hgood_ge

/-- Specialization of `probReal_sample_nnRadius_bound` under global `AssumptionA1`. -/
theorem probReal_sample_nnRadius_bound_of_a1 {d n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k < n) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {C ε₀ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ha1 : AssumptionA1 P ((k : ℝ) / (n : ℝ)) C ε₀)
    (hε_lt : alphaN n δ ^ 2 +
      alphaN n δ * √(((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) + 1 / (n : ℝ) < ε₀) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → EuclideanSpace ℝ (Fin d) | ∀ i : Fin n,
        |empNnRadius X ((k : ℝ) / (n : ℝ)) (X i) -
            nnRadius P ((k : ℝ) / (n : ℝ)) (X i)| ≤
          C * (alphaN n δ ^ 2 +
            alphaN n δ * √(((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) + 1 / (n : ℝ))} :=
  probReal_sample_nnRadius_bound hn hk1 hkn P hδ0 hδ1 ha1.to_aeContinuous hε_lt

end SamplePointBounds

end Papers.arxiv_1907_03813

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

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Counterexamples for Empirical DTM Rounding and Assumption (A1) (`arXiv:1907.03813v1`)

Formal disproofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for the
empirical DTM `k = ⌈m * n⌉` rounding discrepancy and the standing Assumption `(A1)` discrepancies
in Gu, Akoglu, and Rinaldo (*Statistical Analysis of Nearest Neighbor Methods for Anomaly
Detection*, `arXiv:1907.03813v1`).

## Main declarations

- `Papers.arxiv_1907_03813.erratum_empirical_dtm_noninteger_mn`
- `Papers.arxiv_1907_03813.erratum_a1_vacuous_below_eps0`
- `Papers.arxiv_1907_03813.erratum_a1_ae_continuous_vacuous_below_eps0`
- `Papers.arxiv_1907_03813.erratum_uniform_a1_lit_uninhabitable`
- `Papers.arxiv_1907_03813.erratum_a1_ae_insufficient_thm33`

## Source correspondence

From `main.tex` (`arXiv:1907.03813v1`):
- Empirical DTM (`main.tex:260–263`): `erratum_empirical_dtm_noninteger_mn`.
- Assumption `(A1)` (`main.tex:239–241`) & Theorem 3.3 (`main.tex:270–275`):
  `erratum_a1_vacuous_below_eps0`, `erratum_a1_ae_continuous_vacuous_below_eps0`,
  `erratum_uniform_a1_lit_uninhabitable`, `erratum_a1_ae_insufficient_thm33`.

## Formalization Notes

See `Papers/arxiv-1907.03813/README.md` for mathematical explanations of each counterexample.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1907_03813

/-! ### 1. Empirical DTM Formula When `m * n ∉ ℕ` -/

section EmpiricalDtmErratum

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

private lemma orderStatistic_fin3_of_strictMono {d : Fin 3 → ℝ} (hd : StrictMono d)
    (j : Fin (Fintype.card (Fin 3))) :
    Fintype.orderStatistic j d = d (j.cast (Fintype.card_fin 3)) := by
  let j' := j.cast (Fintype.card_fin 3)
  rw [Fintype.orderStatistic_eq_iff, show (Finset.univ.filter fun i : Fin 3 ↦ d i ≤ d j') =
      Finset.Iic j' by ext i; simp [hd.le_iff_le],
    show (Finset.univ.filter fun i : Fin 3 ↦ d i < d j') =
      Finset.Iio j' by ext i; simp [hd.lt_iff_lt], Fin.card_Iic, Fin.card_Iio]
  exact ⟨by simp [j'], by simp [j']⟩

private lemma dist_zero_toLp1 (a : ℝ) :
    dist (0 : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![a]) = |a| := by
  rw [PiLp.dist_eq_of_L2]; simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, PiLp.zero_apply, Matrix.cons_val_zero, Real.dist_eq, zero_sub, abs_neg]
  exact Real.sqrt_sq (abs_nonneg a)

/-- Concrete counterexample to the ceiling `k = ⌈m * n⌉` empirical DTM formula when `m * n ∉ ℕ`:
for `X = (1, 2, 4)` in `ℝ¹`, `m = 1 / 2`, `q = 1`, and `k = ⌈m * 3⌉ = 2`, the empirical DTM
`empDtm X (1 / 2) 1 0` equals `4 / 3`, whereas the `k`-NN average over `knnSet 2 X 0` equals
`3 / 2`. -/
theorem erratum_empirical_dtm_noninteger_mn :
    let X : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![2], WithLp.toLp 2 ![4]]
    let k : ℕ := Nat.ceil ((1 / 2 : ℝ) * 3)
    Function.Injective (fun i : Fin 3 ↦ dist (0 : EuclideanSpace ℝ (Fin 1)) (X i)) ∧
      k = 2 ∧ ProbabilityTheory.knnSet k X 0 = {0, 1} ∧ empDtm X (1 / 2) 1 0 = 4 / 3 ∧
      ((k : ℝ)⁻¹ *
        ∑ i ∈ ProbabilityTheory.knnSet k X 0, dist (X i) 0 ^ (1 : ℝ)) ^ (1 : ℝ)⁻¹ =
        3 / 2 ∧
      empDtm X (1 / 2) 1 0 ≠
        ((k : ℝ)⁻¹ *
          ∑ i ∈ ProbabilityTheory.knnSet k X 0, dist (X i) 0 ^ (1 : ℝ)) ^ (1 : ℝ)⁻¹ := by
  classical
  intro X k
  have hk : k = 2 := by
    change Nat.ceil ((1 / 2 : ℝ) * 3) = 2
    rw [show (1 / 2 : ℝ) * 3 = 3 / 2 by norm_num, Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hd : ∀ i : Fin 3, dist (0 : EuclideanSpace ℝ (Fin 1)) (X i) = ![1, 2, 4] i := fun i ↦ by
    fin_cases i <;> simp [X, dist_zero_toLp1]
  have hmono : StrictMono (fun i : Fin 3 ↦ dist (0 : EuclideanSpace ℝ (Fin 1)) (X i)) := by
    intro i j hij; dsimp only; rw [hd i, hd j]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]; norm_num
  have hknn : ProbabilityTheory.knnSet k X 0 = {0, 1} := by
    rw [hk]
    have h0 := ProbabilityTheory.knnCloserOrEqualCount_lt_of_dist_lt (X := X) (x := 0)
      (i₁ := 0) (i₂ := 1) (by rw [hd 0, hd 1]; norm_num)
    have h1 := ProbabilityTheory.knnCloserOrEqualCount_lt_of_dist_lt (X := X) (x := 0)
      (i₁ := 1) (i₂ := 2) (by rw [hd 1, hd 2]; norm_num)
    have h0ge := ProbabilityTheory.one_le_knnCloserOrEqualCount X 0 0
    have h2le : ProbabilityTheory.knnCloserOrEqualCount X 0 2 ≤ 3 := by
      simpa using ProbabilityTheory.knnCloserOrEqualCount_le_card X 0 2
    ext i; fin_cases i <;> simp only [ProbabilityTheory.mem_knnSet_iff] <;> simp <;> omega
  have hdtm : empDtm X (1 / 2) 1 0 = 4 / 3 := by
    let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ (Fin 1)))
    rw [empDtm_def, ProbabilityTheory.distanceToMeasure_eq_integral
      (by norm_num) (by norm_num) le_rfl (by norm_num) 0]
    simp only [ENNReal.toReal_one, Real.rpow_one, inv_one]
    have hpart : Set.Ioc (0 : ℝ) (1 / 2) = Set.Ioc 0 (1 / 3) ∪ Set.Ioc (1 / 3) (1 / 2) := by
      ext p; simp only [Set.mem_Ioc, Set.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ (le_or_gt p (1 / 3)).imp (⟨h1, ·⟩) (⟨·, h2⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩) (fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩)⟩
    have hint : IntegrableOn (fun p ↦ ProbabilityTheory.nnRadius P p 0)
        (Set.Ioc 0 (1 / 2)) volume := by
      refine Integrable.of_bound
        (ProbabilityTheory.measurable_nnRadius (P := P) 0).aestronglyMeasurable 4
        ((ae_restrict_mem measurableSet_Ioc).mono fun p hp ↦ ?_)
      rw [Real.norm_of_nonneg (ProbabilityTheory.nnRadius_nonneg P p 0)]
      refine ProbabilityTheory.nnRadius_le_of_le_measureReal (by norm_num) (hp.2.trans ?_)
      have hsub : ∀ i : Fin 3, X i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4 :=
        fun i ↦ by rw [Metric.mem_closedBall, dist_comm, hd i]; fin_cases i <;> norm_num
      rw [show P = _ from rfl, empirical_real_closedBall_eq_card,
        Finset.filter_true_of_mem fun i _ ↦ hsub i, Finset.card_fin]; norm_num
    have hc1 : Set.EqOn (fun p ↦ ProbabilityTheory.nnRadius P p 0) (fun _ ↦ (1 : ℝ))
        (Set.Ioc 0 (1 / 3)) := fun p hp ↦ by
      have heq := ProbabilityTheory.nnRadius_empirical_eq_orderStatistic X
        (0 : EuclideanSpace ℝ (Fin 1)) (j := 0) (p := p) (by decide)
        (by simpa using hp.1) (by simpa using hp.2)
      rw [orderStatistic_fin3_of_strictMono hmono ⟨0, by decide⟩] at heq; simpa [P, hd 0] using heq
    have hc2 : Set.EqOn (fun p ↦ ProbabilityTheory.nnRadius P p 0) (fun _ ↦ (2 : ℝ))
        (Set.Ioc (1 / 3) (1 / 2)) := fun p hp ↦ by
      have heq := ProbabilityTheory.nnRadius_empirical_eq_orderStatistic X
        (0 : EuclideanSpace ℝ (Fin 1)) (j := 1) (p := p) (by decide)
        (by simpa using hp.1) (by simpa using hp.2.trans (by norm_num))
      rw [orderStatistic_fin3_of_strictMono hmono ⟨1, by decide⟩] at heq; simpa [P, hd 1] using heq
    rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc, hpart,
      MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (Set.Ioc_subset_Ioc le_rfl (by norm_num)))
        (hint.mono_set (Set.Ioc_subset_Ioc (by norm_num) le_rfl)),
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hc1,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hc2, MeasureTheory.setIntegral_const,
      MeasureTheory.setIntegral_const, measureReal_def, measureReal_def, Real.volume_Ioc,
      Real.volume_Ioc, smul_eq_mul, smul_eq_mul]; norm_num
  have hknn_avg :
      ((k : ℝ)⁻¹ * ∑ i ∈ ProbabilityTheory.knnSet k X 0, dist (X i) 0 ^ (1 : ℝ)) ^ (1 : ℝ)⁻¹ =
        3 / 2 := by
    rw [hknn, hk]; simp only [Real.rpow_one, inv_one]
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), dist_comm (X 0), dist_comm (X 1),
      hd 0, hd 1]; norm_num
  refine ⟨hmono.injective, hk, hknn, hdtm, hknn_avg, ?_⟩; rw [hdtm, hknn_avg]; norm_num

end EmpiricalDtmErratum

/-! ### 2. Literal Uniform `(A1)` Is Universally Uninhabitable -/

section UniformA1Erratum

private lemma empty_ball_neg_radius_contradiction {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) {p C ε₀ : ℝ} (hp0 : 0 < p) (hpε : p < ε₀)
    (x : EuclideanSpace ℝ (Fin d))
    (hmass : P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x)) = p)
    (hbound : ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ → ∀ η : ℝ,
      |P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η)) -
          P.real (Metric.closedBall x (ProbabilityTheory.nnRadius P p x))| ≤ ε →
        |η| < C * ε) : False := by
  let η : ℝ := -(ProbabilityTheory.nnRadius P p x + max 1 (C * p) + 1)
  have hemp : Metric.closedBall x (ProbabilityTheory.nnRadius P p x + η) = ∅ := by
    ext y; simp only [Metric.mem_closedBall, Set.mem_empty_iff_false, iff_false, not_le]
    linarith [dist_nonneg (x := y) (y := x), le_max_left (1 : ℝ) (C * p)]
  have hlt := hbound hp0 hpε η
    (by rw [hemp, measureReal_empty, hmass, zero_sub, abs_neg, abs_of_pos hp0])
  have hr_nn := ProbabilityTheory.nnRadius_nonneg P p x
  have hneg : C * p < -η := by dsimp only [η]; linarith [le_max_right (1 : ℝ) (C * p)]
  linarith [neg_le_abs η]

/-- For every dimension `d : ℕ`, measure `P` on `ℝ^d`, and parameters `0 < p < ε₀`, the unguarded
global condition `AssumptionA1 P p C ε₀` is uninhabitable. -/
theorem erratum_a1_vacuous_below_eps0 {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    {p C ε₀ : ℝ} (hp0 : 0 < p) (hpε : p < ε₀) : ¬ AssumptionA1 P p C ε₀ := by
  intro hA1; rw [assumptionA1_def] at hA1; rcases hA1 with ⟨_, _, hm, hb⟩
  exact empty_ball_neg_radius_contradiction P hp0 hpε 0 (hm 0) (hb 0)

/-- Under `[IsProbabilityMeasure P]`, the `P`-a.e. continuous variant
`AssumptionA1AEContinuous P p C ε₀` is uninhabitable whenever `0 < p < ε₀`. -/
theorem erratum_a1_ae_continuous_vacuous_below_eps0 {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {p C ε₀ : ℝ} (hp0 : 0 < p) (hpε : p < ε₀) : ¬ AssumptionA1AEContinuous P p C ε₀ := by
  intro hA1; rw [assumptionA1AEContinuous_def] at hA1; rcases hA1 with ⟨_, _, hae⟩
  obtain ⟨x, hm, hb⟩ := hae.exists; exact empty_ball_neg_radius_contradiction P hp0 hpε x hm hb

/-- Unguarded uniform regularity `AssumptionA1UniformLit P m C ε₀` across all levels
`p ∈ Set.Ioc 0 m` with fixed `ε₀ > 0` is uninhabitable for every measure `P` on `ℝ^d` whenever
`0 < m`. -/
theorem erratum_uniform_a1_lit_uninhabitable {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) {m C ε₀ : ℝ} (hm : 0 < m) :
    ¬ AssumptionA1UniformLit P m C ε₀ := by
  intro hUnif; rw [assumptionA1UniformLit_def] at hUnif; rcases hUnif with ⟨_, hε0, hAll⟩
  exact erratum_a1_vacuous_below_eps0 P (lt_min hm (half_pos hε0))
    ((min_le_right m (ε₀ / 2)).trans_lt (half_lt_self hε0))
    (hAll (min m (ε₀ / 2)) ⟨lt_min hm (half_pos hε0), min_le_left m (ε₀ / 2)⟩)

end UniformA1Erratum

/-! ### 3. `P`-a.e. `(A1)` Is Insufficient for the All-`x` Uniform Radius Bound -/

section CounterexampleA1AE

private def rayVec (j : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-(1 / 2), √3 / 2],
    WithLp.toLp 2 ![-(1 / 2), -(√3 / 2)]] j

private lemma rayVec_norm (j : Fin 3) : ‖rayVec j‖ = 1 := by
  have hsq : ‖rayVec j‖ ^ 2 = 1 := by
    fin_cases j <;> rw [PiLp.norm_sq_eq_of_L2] <;> simp [rayVec, Fin.sum_univ_two] <;>
      norm_num [div_pow]
  nlinarith [norm_nonneg (rayVec j)]

private lemma rayVec_inner {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂) :
    inner ℝ (rayVec j₁) (rayVec j₂) = -(1 / 2) := by
  have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases j₁ <;> fin_cases j₂
  all_goals try exact absurd rfl hne
  all_goals
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [rayVec, Fin.isValue, RCLike.inner_apply, conj_trivial]
  all_goals norm_num
  all_goals nlinarith

private def twoRayDist (s t : ℝ) : ℝ := √(s ^ 2 + s * t + t ^ 2)

private lemma dist_smul_rayVec_self (s t : ℝ) (j : Fin 3) :
    dist (s • rayVec j) (t • rayVec j) = |s - t| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, rayVec_norm, mul_one, Real.norm_eq_abs]

private lemma dist_smul_rayVec_ne (s t : ℝ) {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂) :
    dist (s • rayVec j₁) (t • rayVec j₂) = twoRayDist s t := by
  have hsq : ‖s • rayVec j₁ - t • rayVec j₂‖ ^ 2 = s ^ 2 + s * t + t ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      rayVec_norm, rayVec_norm, mul_one, mul_one, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, rayVec_inner hne]; ring
  rw [dist_eq_norm, twoRayDist, ← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma abs_twoRayDist_sub_le (s t₁ t₂ : ℝ) :
    |twoRayDist s t₂ - twoRayDist s t₁| ≤ |t₂ - t₁| := by
  rw [← dist_smul_rayVec_ne s t₂ (by decide : (0 : Fin 3) ≠ 1),
    ← dist_smul_rayVec_ne s t₁ (by decide : (0 : Fin 3) ≠ 1)]
  have h1 := dist_triangle_right (s • rayVec 0) (t₂ • rayVec 1) (t₁ • rayVec 1)
  have h2 := dist_triangle_right (s • rayVec 0) (t₁ • rayVec 1) (t₂ • rayVec 1)
  rw [dist_smul_rayVec_self] at h1 h2; rw [abs_sub_comm t₁ t₂] at h2
  rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩

private lemma continuous_twoRayDist_right (s : ℝ) : Continuous (twoRayDist s) :=
  ((continuous_const.add (continuous_const.mul continuous_id)).add (continuous_id.pow 2)).sqrt

private def segIcc (k : Fin 2) : Set ℝ := Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 11 / 10)

private lemma mem_segIcc_zero {t : ℝ} : t ∈ segIcc 0 ↔ 1 ≤ t ∧ t ≤ 11 / 10 := by simp [segIcc]

private lemma mem_segIcc_one {t : ℝ} : t ∈ segIcc 1 ↔ 2 ≤ t ∧ t ≤ 21 / 10 := by
  simp [segIcc]; norm_num

private lemma segIcc_subset_Icc {k : Fin 2} {t : ℝ} (ht : t ∈ segIcc k) :
    t ∈ Set.Icc (1 : ℝ) (21 / 10) := by
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg k
  have hk1 : ((k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private def segMeas (k : Fin 2) (j : Fin 3) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal 10 • (volume.restrict (segIcc k)).map (fun t : ℝ ↦ t • rayVec j)

private lemma continuous_smul_rayVec (j : Fin 3) : Continuous (fun t : ℝ ↦ t • rayVec j) :=
  continuous_id.smul continuous_const

private lemma segIcc_vol (k : Fin 2) : ENNReal.ofReal 10 * volume (segIcc k) = 1 := by
  rw [segIcc, Real.volume_Icc, add_sub_add_left_eq_sub, show (11 / 10 : ℝ) - 1 = 1 / 10 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]; norm_num

private lemma isProbabilityMeasure_segMeas (k : Fin 2) (j : Fin 3) :
    IsProbabilityMeasure (segMeas k j) := ⟨by
  rw [segMeas, smul_apply, smul_eq_mul,
    Measure.map_apply (continuous_smul_rayVec j).measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, segIcc_vol]⟩

private lemma sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, add_apply, ih]

private lemma segMeas_closedBall (k : Fin 2) (j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : segMeas k j (Metric.closedBall x r) =
      ENNReal.ofReal 10 * volume ((fun t : ℝ ↦ t • rayVec j) ⁻¹' Metric.closedBall x r ∩
        segIcc k) := by
  rw [segMeas, smul_apply, smul_eq_mul,
    Measure.map_apply (continuous_smul_rayVec j).measurable
      Metric.isClosed_closedBall.measurableSet,
    Measure.restrict_apply
      ((continuous_smul_rayVec j).measurable Metric.isClosed_closedBall.measurableSet)]

private def P₆ : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal (1 / 6) • ∑ k : Fin 2, ∑ j : Fin 3, segMeas k j

private lemma isProbabilityMeasure_P₆ : IsProbabilityMeasure P₆ := ⟨by
  have h1 : ∀ k j, segMeas k j Set.univ = 1 :=
    fun k j ↦ (isProbabilityMeasure_segMeas k j).measure_univ
  rw [P₆, smul_apply, smul_eq_mul, sum_measure_apply]
  simp only [sum_measure_apply, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [show ((2 : ℕ) : ℝ≥0∞) * ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]; norm_num⟩

private lemma P₆_real_apply {A : Set (EuclideanSpace ℝ (Fin 2))} :
    P₆.real A = (1 / 6) * ∑ k : Fin 2, ∑ j : Fin 3, (segMeas k j).real A := by
  have hfin : ∀ k j, segMeas k j A ≠ ⊤ := fun k j ↦
    have := isProbabilityMeasure_segMeas k j; measure_ne_top (segMeas k j) A
  rw [measureReal_def, P₆, smul_apply, smul_eq_mul, sum_measure_apply]; simp_rw [sum_measure_apply]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_sum (fun k _ ↦ ENNReal.sum_ne_top.mpr fun j _ ↦ hfin k j)]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_sum (fun j _ ↦ hfin k j)]; rfl

private def S₆ : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ k : Fin 2, ⋃ j : Fin 3, (fun t : ℝ ↦ t • rayVec j) '' segIcc k

private lemma isCompact_S₆ : IsCompact S₆ :=
  isCompact_iUnion fun k ↦ isCompact_iUnion fun j ↦
    (isCompact_Icc : IsCompact (segIcc k)).image (continuous_smul_rayVec j)

private lemma P₆_compl_S₆ : P₆ S₆ᶜ = 0 := by
  rw [P₆, smul_apply, smul_eq_mul, sum_measure_apply]; simp_rw [sum_measure_apply]
  suffices h0 : ∀ k j, segMeas k j S₆ᶜ = 0 by simp [h0]
  intro k j
  refine measure_mono_null (Set.compl_subset_compl.mpr
    (Set.subset_iUnion_of_subset k (Set.subset_iUnion _ j))) ?_
  have hclosed : IsClosed ((fun t : ℝ ↦ t • rayVec j) '' segIcc k) :=
    ((isCompact_Icc : IsCompact (segIcc k)).image (continuous_smul_rayVec j)).isClosed
  rw [segMeas, smul_apply, smul_eq_mul,
    Measure.map_apply (continuous_smul_rayVec j).measurable hclosed.isOpen_compl.measurableSet,
    Measure.restrict_apply
      ((continuous_smul_rayVec j).measurable hclosed.isOpen_compl.measurableSet)]
  have hemp : (fun t : ℝ ↦ t • rayVec j) ⁻¹' ((fun t : ℝ ↦ t • rayVec j) '' segIcc k)ᶜ ∩
      segIcc k = ∅ := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_image,
      not_exists, not_and, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 ↦ h1 t h2 rfl
  rw [hemp, measure_empty, mul_zero]

private lemma P₆_closedBall_twoRayDist {s : ℝ} (hs : s ∈ Set.Icc 1 (21 / 10))
    (j₀ : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc 1 (11 / 10)) :
    P₆.real (Metric.closedBall (s • rayVec j₀) (twoRayDist s t)) = 1 / 3 + (10 / 3) * (t - 1) := by
  have hr_gt11 : 11 / 10 < twoRayDist s t := by
    rw [twoRayDist, Real.lt_sqrt (by norm_num)]; nlinarith [hs.1, ht.1]
  have hsame : ∀ k : Fin 2,
      (segMeas k j₀).real (Metric.closedBall (s • rayVec j₀) (twoRayDist s t)) = 1 := fun k ↦ by
    have hprob := isProbabilityMeasure_segMeas k j₀; refine le_antisymm measureReal_le_one ?_
    have hsub : segIcc k ⊆ (fun u : ℝ ↦ u • rayVec j₀) ⁻¹'
        Metric.closedBall (s • rayVec j₀) (twoRayDist s t) := fun u hu ↦ by
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_comm, dist_smul_rayVec_self]
      have hu' := segIcc_subset_Icc hu
      exact (abs_le.mpr ⟨by linarith [hs.1, hu'.2], by linarith [hs.2, hu'.1]⟩).trans hr_gt11.le
    rw [measureReal_def, segMeas_closedBall]
    have hle : ENNReal.ofReal 10 * volume (segIcc k) ≤ ENNReal.ofReal 10 * volume ((fun u : ℝ ↦
        u • rayVec j₀) ⁻¹' Metric.closedBall (s • rayVec j₀) (twoRayDist s t) ∩ segIcc k) :=
      mul_le_mul_right (measure_mono (Set.subset_inter hsub le_rfl)) _
    rw [segIcc_vol] at hle
    exact ENNReal.toReal_mono (by rw [← segMeas_closedBall]; exact measure_ne_top _ _) hle
  have houter : ∀ j : Fin 3, j ≠ j₀ →
      (segMeas 1 j).real (Metric.closedBall (s • rayVec j₀) (twoRayDist s t)) = 0 := fun j hne ↦ by
    rw [measureReal_def, segMeas_closedBall]
    have hemp : (fun u : ℝ ↦ u • rayVec j) ⁻¹'
        Metric.closedBall (s • rayVec j₀) (twoRayDist s t) ∩ segIcc 1 = ∅ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_closedBall, mem_segIcc_one,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hle hu1 _
      rw [dist_comm, dist_smul_rayVec_ne s u hne.symm, twoRayDist, twoRayDist] at hle
      have hsq := (Real.sqrt_le_sqrt_iff (by nlinarith [hs.1, hu1])).mp hle
      have hpos1 : 0 < s * (u - t) := mul_pos (by linarith [hs.1]) (by linarith [ht.2, hu1])
      have hpos2 : 0 < (u - t) * (u + t) :=
        mul_pos (by linarith [ht.2, hu1]) (by linarith [ht.1, hu1])
      linarith
    rw [hemp, measure_empty, mul_zero, ENNReal.toReal_zero]
  have hinner : ∀ j : Fin 3, j ≠ j₀ →
      (segMeas 0 j).real (Metric.closedBall (s • rayVec j₀) (twoRayDist s t)) =
        10 * (t - 1) := fun j hne ↦ by
    rw [measureReal_def, segMeas_closedBall]
    have hinter : (fun u : ℝ ↦ u • rayVec j) ⁻¹'
        Metric.closedBall (s • rayVec j₀) (twoRayDist s t) ∩ segIcc 0 = Set.Icc 1 t := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_closedBall, mem_segIcc_zero,
        Set.mem_Icc]
      refine ⟨fun ⟨hle, hu⟩ ↦ ?_, fun ⟨hu1, hut⟩ ↦ ?_⟩
      · rw [dist_comm, dist_smul_rayVec_ne s u hne.symm, twoRayDist, twoRayDist] at hle
        have hsq := (Real.sqrt_le_sqrt_iff (by nlinarith [hs.1, hu.1])).mp hle
        exact ⟨hu.1, by nlinarith [hs.1, hu.1, ht.1]⟩
      · refine ⟨?_, hu1, hut.trans ht.2⟩
        rw [dist_comm, dist_smul_rayVec_ne s u hne.symm, twoRayDist, twoRayDist]
        exact Real.sqrt_le_sqrt (by nlinarith [hs.1, hu1, hut])
    rw [hinter, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by linarith [ht.1])]
  rw [P₆_real_apply, Fin.sum_univ_two,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hsame 0, hsame 1]
  have hs0 : ∑ j ∈ Finset.univ.erase j₀,
      (segMeas 0 j).real (Metric.closedBall (s • rayVec j₀) (twoRayDist s t)) =
      2 * (10 * (t - 1)) := by
    rw [Finset.sum_congr rfl fun j hj ↦ hinner j (Finset.mem_erase.mp hj).1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
      Fintype.card_fin]; norm_num
  have hs1 : ∑ j ∈ Finset.univ.erase j₀,
      (segMeas 1 j).real (Metric.closedBall (s • rayVec j₀) (twoRayDist s t)) = 0 := by
    rw [Finset.sum_congr rfl fun j hj ↦ houter j (Finset.mem_erase.mp hj).1, Finset.sum_const_zero]
  rw [hs0, hs1]; ring

private lemma nnRadius_P₆_on_S₆ {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S₆) :
    P₆.real (Metric.closedBall x (ProbabilityTheory.nnRadius P₆ (1 / 2) x)) = 1 / 2 ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 / 20 → ∀ η : ℝ,
        |P₆.real (Metric.closedBall x (ProbabilityTheory.nnRadius P₆ (1 / 2) x + η)) -
            P₆.real (Metric.closedBall x (ProbabilityTheory.nnRadius P₆ (1 / 2) x))| ≤ ε →
          |η| < 5 * ε := by
  rcases Set.mem_iUnion.mp hx with ⟨k₀, hxk⟩
  rcases Set.mem_iUnion.mp hxk with ⟨j₀, s, hs_seg, rfl⟩
  have hs := segIcc_subset_Icc hs_seg; have hP := isProbabilityMeasure_P₆
  have hhalf : P₆.real (Metric.closedBall (s • rayVec j₀) (twoRayDist s (21 / 20))) = 1 / 2 := by
    rw [P₆_closedBall_twoRayDist hs j₀ (by norm_num)]; norm_num
  have hthird : P₆.real (Metric.closedBall (s • rayVec j₀) (twoRayDist s 1)) = 1 / 3 := by
    rw [P₆_closedBall_twoRayDist hs j₀ (by norm_num)]; norm_num
  have htwothirds :
      P₆.real (Metric.closedBall (s • rayVec j₀) (twoRayDist s (11 / 10))) = 2 / 3 := by
    rw [P₆_closedBall_twoRayDist hs j₀ (by norm_num)]; norm_num
  have hnn_eq : ProbabilityTheory.nnRadius P₆ (1 / 2) (s • rayVec j₀) = twoRayDist s (21 / 20) := by
    refine le_antisymm
      (ProbabilityTheory.nnRadius_le_of_le_measureReal (Real.sqrt_nonneg _) hhalf.symm.le)
      (le_of_not_gt fun hlt ↦ ?_)
    let r := ProbabilityTheory.nnRadius P₆ (1 / 2) (s • rayVec j₀)
    have hr_mass : 1 / 2 ≤ P₆.real (Metric.closedBall (s • rayVec j₀) r) :=
      ProbabilityTheory.le_measureReal_closedBall_nnRadius (P := P₆) (p := 1 / 2) (by norm_num) _
    rcases le_or_gt r (twoRayDist s 1) with hle | hgt
    · linarith [(measureReal_mono (μ := P₆) (Metric.closedBall_subset_closedBall hle)).trans_eq
        hthird]
    · obtain ⟨t, ht, htr⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 21 / 20)
        (continuous_twoRayDist_right s).continuousOn ⟨hgt.le, hlt.le⟩
      have hval := P₆_closedBall_twoRayDist hs j₀ ⟨ht.1, ht.2.trans (by norm_num)⟩; rw [htr] at hval
      have ht_eq : t = 21 / 20 := by linarith [ht.2, hr_mass, hval]
      rw [ht_eq] at htr; linarith
  refine ⟨by rw [hnn_eq, hhalf], fun ε hε0 hε_lt η hη ↦ ?_⟩
  rw [hnn_eq, hhalf] at hη
  have hlo : 1 / 3 < P₆.real (Metric.closedBall (s • rayVec j₀) (twoRayDist s (21 / 20) + η)) := by
    linarith [(abs_le.mp hη).1]
  have hhi : P₆.real (Metric.closedBall (s • rayVec j₀) (twoRayDist s (21 / 20) + η)) < 2 / 3 := by
    linarith [(abs_le.mp hη).2]
  have hr_gt : twoRayDist s 1 < twoRayDist s (21 / 20) + η := by
    by_contra hle; linarith [(measureReal_mono (μ := P₆)
      (Metric.closedBall_subset_closedBall (not_lt.mp hle))).trans_eq hthird]
  have hr_lt : twoRayDist s (21 / 20) + η < twoRayDist s (11 / 10) := by
    by_contra hle; linarith [htwothirds.symm.le.trans (measureReal_mono (μ := P₆)
      (Metric.closedBall_subset_closedBall (not_lt.mp hle)))]
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 11 / 10)
    (continuous_twoRayDist_right s).continuousOn ⟨hr_gt.le, hr_lt.le⟩
  have hval := P₆_closedBall_twoRayDist hs j₀ ht; rw [htr] at hval
  rw [hval, show (1 / 3 : ℝ) + (10 / 3) * (t - 1) - 1 / 2 = (10 / 3) * (t - 21 / 20) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10 / 3)] at hη
  have hlip := abs_twoRayDist_sub_le s (21 / 20) t; rw [htr, add_sub_cancel_left] at hlip; linarith

private def swapSeg (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x = 0 then 0 else if ‖x‖ ≤ 3 / 2 then (1 + ‖x‖⁻¹) • x else (1 - ‖x‖⁻¹) • x

private lemma measurable_swapSeg : Measurable swapSeg :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite (continuous_norm.measurable measurableSet_Iic)
      ((measurable_const.add continuous_norm.measurable.inv).smul measurable_id)
      ((measurable_const.sub continuous_norm.measurable.inv).smul measurable_id))

private lemma swapSeg_smul_inner {t : ℝ} (ht : t ∈ segIcc 0) (j : Fin 3) :
    swapSeg (t • rayVec j) = (t + 1) • rayVec j := by
  rw [mem_segIcc_zero] at ht
  have hnorm : ‖t • rayVec j‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, rayVec_norm, mul_one, abs_of_pos (by linarith [ht.1])]
  have hne : t • rayVec j ≠ 0 := fun h ↦ by
    have := congrArg norm h; rw [hnorm, norm_zero] at this; linarith [ht.1]
  rw [swapSeg, ite_eq_right hne, ite_eq_left (by rw [hnorm]; linarith [ht.2]), smul_smul, hnorm]
  congr 1; field_simp [show t ≠ 0 by linarith [ht.1]]

private lemma swapSeg_smul_outer {t : ℝ} (ht : t ∈ segIcc 1) (j : Fin 3) :
    swapSeg (t • rayVec j) = (t - 1) • rayVec j := by
  rw [mem_segIcc_one] at ht
  have hnorm : ‖t • rayVec j‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, rayVec_norm, mul_one, abs_of_pos (by linarith [ht.1])]
  have hne : t • rayVec j ≠ 0 := fun h ↦ by
    have := congrArg norm h; rw [hnorm, norm_zero] at this; linarith [ht.1]
  rw [swapSeg, ite_eq_right hne, ite_eq_right (by rw [hnorm]; linarith [ht.1]), smul_smul, hnorm]
  congr 1; field_simp [show t ≠ 0 by linarith [ht.1]]

private lemma measurePreserving_swapSeg : MeasurePreserving swapSeg P₆ P₆ := by
  refine ⟨measurable_swapSeg, ?_⟩
  have hmap : ∀ (k : Fin 2) (j : Fin 3), (segMeas k j).map swapSeg = segMeas (1 - k) j := by
    intro k j; ext A hA
    rw [segMeas, segMeas, Measure.map_apply measurable_swapSeg hA, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul,
      Measure.map_apply (continuous_smul_rayVec j).measurable (measurable_swapSeg hA),
      Measure.map_apply (continuous_smul_rayVec j).measurable hA,
      Measure.restrict_apply ((continuous_smul_rayVec j).measurable (measurable_swapSeg hA)),
      Measure.restrict_apply ((continuous_smul_rayVec j).measurable hA)]
    congr 1; fin_cases k <;> dsimp only
    · have hpre : (fun t : ℝ ↦ t • rayVec j) ⁻¹' (swapSeg ⁻¹' A) ∩ segIcc 0 =
          (fun t : ℝ ↦ t + 1) ⁻¹' ((fun t : ℝ ↦ t • rayVec j) ⁻¹' A ∩ segIcc 1) := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, mem_segIcc_zero, mem_segIcc_one]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
        · rw [swapSeg_smul_inner (mem_segIcc_zero.mpr h2) j] at h1
          exact ⟨h1, by linarith [h2.1], by linarith [h2.2]⟩
        · have h2' : t ∈ segIcc 0 := mem_segIcc_zero.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
          exact ⟨by rwa [swapSeg_smul_inner h2' j], mem_segIcc_zero.mp h2'⟩
      rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hpre]
      exact (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) 1).measure_preimage
        (((continuous_smul_rayVec j).measurable hA).inter measurableSet_Icc).nullMeasurableSet
    · have hpre : (fun t : ℝ ↦ t • rayVec j) ⁻¹' (swapSeg ⁻¹' A) ∩ segIcc 1 =
          (fun t : ℝ ↦ t + (-1)) ⁻¹' ((fun t : ℝ ↦ t • rayVec j) ⁻¹' A ∩ segIcc 0) := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, mem_segIcc_zero, mem_segIcc_one]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
        · rw [swapSeg_smul_outer (mem_segIcc_one.mpr h2) j] at h1
          exact ⟨by simpa [sub_eq_add_neg] using h1, by linarith [h2.1], by linarith [h2.2]⟩
        · have h2' : t ∈ segIcc 1 := mem_segIcc_one.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
          exact ⟨by rw [swapSeg_smul_outer h2' j]; simpa [sub_eq_add_neg] using h1,
            mem_segIcc_one.mp h2'⟩
      rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hpre]
      exact (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (-1)).measure_preimage
        (((continuous_smul_rayVec j).measurable hA).inter measurableSet_Icc).nullMeasurableSet
  ext A hA
  rw [Measure.map_apply measurable_swapSeg hA, P₆, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, sum_measure_apply]; simp_rw [sum_measure_apply]; congr 1
  have hsum : ∀ k j, segMeas k j (swapSeg ⁻¹' A) = segMeas (1 - k) j A := fun k j ↦ by
    rw [← Measure.map_apply measurable_swapSeg hA, hmap k j]
  simp_rw [hsum, Fin.sum_univ_two]; norm_num; exact add_comm _ _

/-- `P`-almost-everywhere regularity `AssumptionA1AE` (and even `AssumptionA1AEContinuous`) is
insufficient for an all-`x` uniform deviation bound with rate `C * (βₙ² + βₙ √p)`: on `ℝ²`, the
six-segment mixture `P₆` satisfies both `AssumptionA1AEContinuous P₆ (1 / 2) 5 (1 / 20)` and
`AssumptionA1AE P₆ (1 / 2) 5 (1 / 20)`, yet for every `δ ∈ (0, 1 / 2)` and all sufficiently large
odd `n`, the uniform event has probability `< 1 - δ`. -/
theorem erratum_a1_ae_insufficient_thm33 :
    ∃ P : Measure (EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      AssumptionA1AEContinuous P (1 / 2) 5 (1 / 20) ∧
      AssumptionA1AE P (1 / 2) 5 (1 / 20) ∧
      ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
        ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → Odd n →
          (Measure.pi fun _ : Fin n ↦ P).real
            {S : Fin n → EuclideanSpace ℝ (Fin 2) |
              ∀ x : EuclideanSpace ℝ (Fin 2),
                |empNnRadius S (1 / 2) x - ProbabilityTheory.nnRadius P (1 / 2) x| ≤
                  5 * (betaN 2 n δ ^ 2 + betaN 2 n δ * √(1 / 2))} < 1 - δ := by
  classical
  have hP := isProbabilityMeasure_P₆
  have hA1C : AssumptionA1AEContinuous P₆ (1 / 2) 5 (1 / 20) := by
    rw [assumptionA1AEContinuous_def]
    exact ⟨by norm_num, by norm_num, (ae_iff.mpr P₆_compl_S₆).mono fun x hx ↦ nnRadius_P₆_on_S₆ hx⟩
  refine ⟨P₆, hP, hA1C, hA1C.to_ae, fun {δ} hδ0 hδ12 ↦ ?_⟩
  let M : ℝ := 10000 + 1000 * max 0 (Real.log (8 / δ))
  refine ⟨Nat.ceil (M ^ 2) + 1, fun n hn_nz hnN hnOdd ↦ ?_⟩
  have hn_pos_nat : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  have hM_ge : 10000 ≤ M := by dsimp [M]; linarith [le_max_left (0 : ℝ) (Real.log (8 / δ))]
  have hM_sq_le : M ^ 2 ≤ n :=
    (Nat.le_ceil (M ^ 2)).trans (by exact_mod_cast (by omega : Nat.ceil (M ^ 2) ≤ n))
  have hM_le_sqrt : M ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le hM_sq_le
  have hlog2n : Real.log (2 * (n : ℝ)) ≤ 2 * √(2 * (n : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 2 * (n : ℝ)))
    have h2 : Real.log (2 * (n : ℝ)) = 2 * Real.log √(2 * (n : ℝ)) := by
      nth_rw 1 [← Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ)), Real.log_pow]; norm_num
    linarith
  have hsqrt2n : √(2 * (n : ℝ)) ≤ 2 * √(n : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    have : √2 ≤ 2 := (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    nlinarith [Real.sqrt_nonneg n]
  have hbeta_le : betaN 2 n δ ≤ 1 / 10 := by
    rw [betaN_def]
    have h1 : 4 * (((2 : ℝ) + 1) * Real.log (2 * (n : ℝ))) ≤ 48 * √(n : ℝ) := by linarith
    have h2 : 48 * √(n : ℝ) ≤ (48 / 10000 : ℝ) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right (hM_ge.trans hM_le_sqrt) (Real.sqrt_nonneg n)
      rw [Real.mul_self_sqrt hn_pos.le] at this; linarith
    have h3 : 4 * Real.log (8 / δ) ≤ (4 / 1000 : ℝ) * (n : ℝ) := by
      have : Real.log (8 / δ) ≤ M / 1000 := by
        dsimp [M]; linarith [le_max_right (0 : ℝ) (Real.log (8 / δ))]
      linarith [hM_ge, (by nlinarith : M ≤ M ^ 2), hM_sq_le]
    have harg : (4 / (n : ℝ)) * (((2 : ℝ) + 1) * Real.log (2 * (n : ℝ)) +
        Real.log (8 / δ)) ≤ 1 / 100 := by rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]; linarith
    exact (Real.sqrt_le_sqrt harg).trans_eq
      (by rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hrhs_lt : 5 * (betaN 2 n δ ^ 2 + betaN 2 n δ * √(1 / 2)) < 9 / 10 := by
    have hsq := pow_le_pow_left₀ (betaN_nonneg 2 n δ) hbeta_le 2
    have hrt : √(1 / 2 : ℝ) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (by norm_num : (1 / 2 : ℝ) ≤ 1)
    nlinarith [betaN_nonneg 2 n δ]
  let μn : Measure (Fin n → EuclideanSpace ℝ (Fin 2)) := Measure.pi fun _ ↦ P₆
  let innerRing : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ ≤ 3 / 2}
  have hIR_meas : MeasurableSet innerRing := continuous_norm.measurable measurableSet_Iic
  let E_in : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    {S | n / 2 < (Finset.univ.filter fun i : Fin n ↦ S i ∈ innerRing).card}
  let S_supp_n : Set (Fin n → EuclideanSpace ℝ (Fin 2)) := {S | ∀ i : Fin n, S i ∈ S₆}
  have hS₆_meas : MeasurableSet S₆ := isCompact_S₆.isClosed.measurableSet
  have hS_supp_meas : MeasurableSet S_supp_n := by
    rw [show S_supp_n = ⋂ i : Fin n, (fun S : Fin n → _ ↦ S i) ⁻¹' S₆ by ext S; simp [S_supp_n]]
    exact MeasurableSet.iInter fun i ↦ hS₆_meas.preimage (measurable_pi_apply i)
  have hE_in_meas : MeasurableSet E_in := by
    let cnt : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ := fun S ↦
      ∑ i : Fin n, innerRing.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (S i)
    have hcnt : Measurable cnt := Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_one.indicator hIR_meas).comp (measurable_pi_apply i)
    have hpre : E_in = cnt ⁻¹' Set.Ioi ((n / 2 : ℕ) : ℝ) := by
      ext S; simp only [E_in, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
      have heq : cnt S = ((Finset.univ.filter fun i : Fin n ↦ S i ∈ innerRing).card : ℝ) := by
        dsimp [cnt]; simp_rw [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
      rw [heq, Nat.cast_lt]
    rw [hpre]; exact hcnt measurableSet_Ioi
  have hS_supp_compl : μn S_supp_nᶜ = 0 := by
    rw [show S_supp_nᶜ = ⋃ i : Fin n, (fun S : Fin n → _ ↦ S i) ⁻¹' S₆ᶜ by ext S; simp [S_supp_n]]
    refine measure_iUnion_null fun i ↦ ?_
    rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P₆) i).measure_preimage
      hS₆_meas.compl.nullMeasurableSet, P₆_compl_S₆]
  have hswap_ring : ∀ x ∈ S₆, (swapSeg x ∈ innerRing ↔ x ∉ innerRing) := fun x hx ↦ by
    rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩; rcases Set.mem_iUnion.mp hxk with ⟨j, t, ht, rfl⟩
    fin_cases k <;> dsimp only at ht ⊢
    · change t ∈ segIcc 0 at ht; rw [swapSeg_smul_inner ht j]; rw [mem_segIcc_zero] at ht
      have h1 : ‖t • rayVec j‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, rayVec_norm, mul_one, abs_of_pos (by linarith [ht.1])]
      have h2 : ‖(t + 1) • rayVec j‖ = t + 1 := by
        rw [norm_smul, Real.norm_eq_abs, rayVec_norm, mul_one, abs_of_pos (by linarith [ht.1])]
      simp only [innerRing, Set.mem_ofPred_eq, h1, h2]
      exact ⟨fun h ↦ by linarith [ht.1, ht.2], fun h ↦ by linarith [ht.1, ht.2]⟩
    · change t ∈ segIcc 1 at ht; rw [swapSeg_smul_outer ht j]; rw [mem_segIcc_one] at ht
      have h1 : ‖t • rayVec j‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, rayVec_norm, mul_one, abs_of_pos (by linarith [ht.1])]
      have h2 : ‖(t - 1) • rayVec j‖ = t - 1 := by
        rw [norm_smul, Real.norm_eq_abs, rayVec_norm, mul_one, abs_of_pos (by linarith [ht.1])]
      simp only [innerRing, Set.mem_ofPred_eq, h1, h2]
      exact ⟨fun h ↦ by linarith [ht.1, ht.2], fun h ↦ by linarith [ht.1, ht.2]⟩
  let Φ : (Fin n → EuclideanSpace ℝ (Fin 2)) → (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    fun S i ↦ swapSeg (S i)
  have hΦ_mp : MeasurePreserving Φ μn μn :=
    MeasureTheory.measurePreserving_pi (fun _ ↦ P₆) (fun _ ↦ P₆)
      (fun _ ↦ measurePreserving_swapSeg)
  have hpre_eq : Φ ⁻¹' E_in ∩ S_supp_n = E_inᶜ ∩ S_supp_n := by
    ext S; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, E_in,
      Set.mem_ofPred_eq]
    refine and_congr_left fun hS ↦ ?_
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ Φ S i ∈ innerRing) =
        Finset.univ.filter fun i : Fin n ↦ ¬ (S i ∈ innerRing) := by
      ext i; simp [Φ, hswap_ring (S i) (hS i)]
    have hsum' := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ S i ∈ innerRing)
    rw [Finset.card_univ, Fintype.card_fin] at hsum'
    rw [hfilt]; rcases hnOdd with ⟨k, rfl⟩; omega
  have hinter_eq : ∀ A : Set (Fin n → EuclideanSpace ℝ (Fin 2)), μn (A ∩ S_supp_n) = μn A :=
    fun A ↦ by
      have h := measure_inter_add_sdiff A hS_supp_meas (μ := μn)
      have h0 : μn (A \ S_supp_n) = 0 :=
        measure_mono_null (fun _ (hx : _ ∈ A \ S_supp_n) ↦ hx.2) hS_supp_compl
      rw [h0, add_zero] at h; exact h
  have hE_eq : μn E_in = μn E_inᶜ := calc
    μn E_in = μn (Φ ⁻¹' E_in) := (hΦ_mp.measure_preimage hE_in_meas.nullMeasurableSet).symm
    _ = μn (Φ ⁻¹' E_in ∩ S_supp_n) := (hinter_eq _).symm
    _ = μn (E_inᶜ ∩ S_supp_n) := by rw [hpre_eq]
    _ = μn E_inᶜ := hinter_eq _
  have hE_half : μn.real E_in = 1 / 2 := by
    have hreal : μn.real E_in = μn.real E_inᶜ := by simp [measureReal_def, hE_eq]
    rw [measureReal_compl hE_in_meas, probReal_univ] at hreal; linarith
  have hgood_event : μn.real (E_inᶜ ∩ S_supp_n) = 1 / 2 := by
    have hreal : μn.real (E_inᶜ ∩ S_supp_n) = μn.real E_inᶜ := by
      simp [measureReal_def, hinter_eq E_inᶜ]
    rw [hreal, measureReal_compl hE_in_meas, probReal_univ, hE_half]; norm_num
  have hP₆_origin : ProbabilityTheory.nnRadius P₆ (1 / 2) 0 ≤ 11 / 10 := by
    refine ProbabilityTheory.nnRadius_le_of_le_measureReal (by norm_num) ?_
    have hseg : ∀ j : Fin 3, (segMeas 0 j).real (Metric.closedBall 0 (11 / 10)) = 1 := fun j ↦ by
      have hp := isProbabilityMeasure_segMeas 0 j; refine le_antisymm measureReal_le_one ?_
      have hsub : segIcc 0 ⊆ (fun t : ℝ ↦ t • rayVec j) ⁻¹' Metric.closedBall 0 (11 / 10) := by
        intro t ht; rw [mem_segIcc_zero] at ht
        rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          rayVec_norm, mul_one, abs_of_pos (by linarith [ht.1])]; exact ht.2
      rw [measureReal_def, segMeas_closedBall]
      have hle : ENNReal.ofReal 10 * volume (segIcc 0) ≤ ENNReal.ofReal 10 * volume ((fun t : ℝ ↦
          t • rayVec j) ⁻¹' Metric.closedBall 0 (11 / 10) ∩ segIcc 0) :=
        mul_le_mul_right (measure_mono (Set.subset_inter hsub le_rfl)) _
      rw [segIcc_vol] at hle
      exact ENNReal.toReal_mono (by rw [← segMeas_closedBall]; exact measure_ne_top _ _) hle
    rw [P₆_real_apply, Fin.sum_univ_two]; simp only [Fin.sum_univ_three, hseg]
    linarith [measureReal_nonneg (μ := segMeas 1 0) (s := Metric.closedBall 0 (11 / 10)),
      measureReal_nonneg (μ := segMeas 1 1) (s := Metric.closedBall 0 (11 / 10)),
      measureReal_nonneg (μ := segMeas 1 2) (s := Metric.closedBall 0 (11 / 10))]
  let G : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    {S | ∀ x : EuclideanSpace ℝ (Fin 2),
      |empNnRadius S (1 / 2) x - ProbabilityTheory.nnRadius P₆ (1 / 2) x| ≤
        5 * (betaN 2 n δ ^ 2 + betaN 2 n δ * √(1 / 2))}
  have hG_sub : G ⊆ (E_inᶜ ∩ S_supp_n)ᶜ := fun S hS ⟨hSE, hSS⟩ ↦ by
    have hcount_le := not_lt.mp (by simpa [E_in] using hSE)
    have hemp_ge : 2 ≤ empNnRadius S (1 / 2) 0 := by
      refine le_of_not_gt fun hlt ↦ ?_; let r := empNnRadius S (1 / 2) 0
      have hmass := ProbabilityTheory.le_measureReal_closedBall_nnRadius
        (P := (TauCeti.Probability.empiricalMeasureOfFintype S :
          Measure (EuclideanSpace ℝ (Fin 2)))) (by norm_num : (1 / 2 : ℝ) < 1) 0
      rw [← empNnRadius_def, empirical_real_closedBall_eq_card] at hmass
      have hsub_ir : Finset.univ.filter (fun i : Fin n ↦ S i ∈ Metric.closedBall 0 r) ⊆
          Finset.univ.filter (fun i : Fin n ↦ S i ∈ innerRing) := fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢; refine ⟨hi.1, ?_⟩
        have hball : ‖S i‖ < 2 := lt_of_le_of_lt
          (by rw [Metric.mem_closedBall, dist_zero_right] at hi; exact hi.2) hlt
        rcases Set.mem_iUnion.mp (hSS i) with ⟨k, hxk⟩
        rcases Set.mem_iUnion.mp hxk with ⟨j, t, ht, htx⟩
        simp only [innerRing, Set.mem_ofPred_eq]
        rw [← htx, norm_smul, Real.norm_eq_abs, rayVec_norm, mul_one] at hball ⊢
        fin_cases k <;> dsimp only at ht
        · change t ∈ segIcc 0 at ht; rw [mem_segIcc_zero] at ht
          rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2]
        · change t ∈ segIcc 1 at ht; rw [mem_segIcc_one] at ht
          rw [abs_of_pos (by linarith [ht.1])] at hball; linarith [ht.1]
      rw [le_div_iff₀ hn_pos] at hmass
      have hcard_le :
          ((Finset.univ.filter (fun i : Fin n ↦ S i ∈ Metric.closedBall 0 r)).card : ℝ) ≤
            ((n / 2 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_ir).trans hcount_le
      have hhalf_lt : ((n / 2 : ℕ) : ℝ) < (1 / 2 : ℝ) * (n : ℝ) := by
        rcases hnOdd with ⟨k, rfl⟩
        rw [show (2 * k + 1) / 2 = k by omega]; push_cast; linarith
      linarith
    have hdiff : 9 / 10 ≤ |empNnRadius S (1 / 2) 0 - ProbabilityTheory.nnRadius P₆ (1 / 2) 0| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    linarith [hS 0]
  have hG_le : μn.real G ≤ 1 / 2 := (measureReal_mono hG_sub).trans_eq (by
    rw [measureReal_compl (hE_in_meas.compl.inter hS_supp_meas), probReal_univ, hgood_event]
    norm_num)
  exact hG_le.trans_lt (by linarith)

end CounterexampleA1AE

end Papers.arxiv_1907_03813

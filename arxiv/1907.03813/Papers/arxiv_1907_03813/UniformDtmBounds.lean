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

public import Papers.arxiv_1907_03813.UniformRadiusBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform Convergence Bounds for Empirical DTM (`arXiv:1907.03813v1`)

Formalization of Section 3.2 Theorem 3.5 (Eq. (2)–(3)), the accompanying remark, and
Appendix B.3 of Gu, Akoglu, and Rinaldo (*Statistical Analysis of Nearest Neighbor Methods for
Anomaly Detection*, `arXiv:1907.03813v1`):

1. Borel measurability of distance order statistics, the empirical distance-to-a-measure `empDtm`
   at fixed queries and at sample coordinates (across all orders $q \in [1, \infty]$), countable
   dense reduction via spatial $1$-Lipschitzness, and measurability of the uniform DTM deviation
   event.
2. Support-positivity helpers: full `P.support` concentration under `Measure.pi` and positivity
   of `P.real (Metric.closedBall x u)` around any support point inside an open sub-ball.
3. Theorem 3.5 (Eq. (2)): deterministic positive-mass radius conversion
   `abs_empNnRadius_sub_nnRadius_le_of_not_vc_support`, and uniform DTM convergence bounds
   `probReal_uniform_dtm_bound` and `probReal_iSup_dtm_bound` under `AssumptionA1Uniform`.
4. Theorem 3.5 (Eq. (3)): tightened leave-one-out concentration
   parameter `tildeAlphaN` absorbing the $1 / n$ term via $1 < 4 \log(4 / 3)$, support-guarded
   leave-one-out radius bound `abs_empNnRadius_sub_nnRadius_sample_support_le`, and dimension-free
   sample-point DTM bounds `probReal_sample_dtm_bound` and
   `probReal_sample_dtm_bound_of_uniform`.
5. Section 3.2 Remark (`main.tex:300-302`): integral-rate comparison `dtm_rate_integral_comparison`.

## Main declarations

- `Papers.arxiv_1907_03813.measurable_orderStatistic_dist`,
  `Papers.arxiv_1907_03813.measurable_orderStatistic_dist_eval`,
  `Papers.arxiv_1907_03813.measurable_empDtm`,
  `Papers.arxiv_1907_03813.measurable_empDtm_eval`,
  `Papers.arxiv_1907_03813.forall_abs_empDtm_sub_le_iff_denseSeq`,
  `Papers.arxiv_1907_03813.measurableSet_uniform_dtm_le`.
- `Papers.arxiv_1907_03813.measureReal_pi_forall_mem_support`,
  `Papers.arxiv_1907_03813.pos_measureReal_closedBall_of_mem_support_of_lt`.
- `Papers.arxiv_1907_03813.abs_empNnRadius_sub_nnRadius_le_of_not_vc_support`,
  `Papers.arxiv_1907_03813.probReal_uniform_dtm_bound`,
  `Papers.arxiv_1907_03813.probReal_iSup_dtm_bound`.
- `Papers.arxiv_1907_03813.abs_empNnRadius_sub_nnRadius_sample_support_le`,
  `Papers.arxiv_1907_03813.probReal_sample_dtm_bound`,
  `Papers.arxiv_1907_03813.probReal_sample_dtm_bound_of_uniform`.
- `Papers.arxiv_1907_03813.dtm_rate_integral_comparison`.

## Source correspondence

From `main.tex` (`arXiv:1907.03813v1`):
- Section 3.2, Theorem 3.5 (lines 287–298) and Appendix B.3 (lines 506–516):
  Eq. (2) (`probReal_uniform_dtm_bound`, `probReal_iSup_dtm_bound`), Eq. (3)
  (`probReal_sample_dtm_bound`, `probReal_sample_dtm_bound_of_uniform`).
- Section 3.2 Remark (lines 300–302): `dtm_rate_integral_comparison`.

## Formalization Notes

Uniform DTM convergence over all $p \in (0, m)$ uses the positive-mass uniform condition
`AssumptionA1Uniform` (respectively `P`-a.e. `AssumptionA1UniformAE`) in place of the vacuous
unguarded uniform condition `AssumptionA1UniformLit`, together with `m + β_n^2 + β_n √m < 1`
in Eq. (2); see `Papers/arxiv-1907.03813/README.md` and `ErrataAssumptions.lean`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1907_03813

/-! ### 1. Measurability and Countable Dense Reduction for Empirical DTM -/

section MeasurabilityAndDenseDtm

private lemma measurable_orderStatistic_of {α : Type*} [MeasurableSpace α] {n : ℕ}
    (k : Fin (Fintype.card (Fin n))) (f : (Fin n → α) → Fin n → ℝ)
    (hf : ∀ l : Fin n, Measurable fun S ↦ f S l) :
    Measurable fun S : Fin n → α ↦ Fintype.orderStatistic k (f S) := by
  classical
  refine measurable_of_Iic fun t ↦ ?_
  let countFn : (Fin n → α) → ℝ := fun S ↦
    ∑ l : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (f S l)
  have hcount_meas : Measurable countFn :=
    Finset.measurable_sum Finset.univ fun l _ ↦
      (measurable_one.indicator measurableSet_Iic).comp (hf l)
  have hpre :
      (fun S : Fin n → α ↦ Fintype.orderStatistic k (f S)) ⁻¹' Set.Iic t =
        countFn ⁻¹' Set.Ioi (k : ℝ) := by
    ext S
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi, Fintype.orderStatistic_le_iff]
    have hsum : countFn S = ((Finset.univ.filter fun l : Fin n ↦ f S l ≤ t).card : ℝ) := by
      dsimp only [countFn]
      have hcongr : ∀ l : Fin n,
          (Set.Iic t).indicator (1 : ℝ → ℝ) (f S l) =
            if f S l ≤ t then (1 : ℝ) else 0 := fun l ↦ by
        simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
      simp_rw [hcongr, Finset.sum_boole]
    rw [hsum, Nat.cast_lt]
  rw [hpre]
  exact hcount_meas measurableSet_Ioi

/-- Measurability of the `j`-th sample distance order statistic from a fixed query point `x`. -/
theorem measurable_orderStatistic_dist {d n j : ℕ} (hj : j < n)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦
      Fintype.orderStatistic ⟨j, by simpa only [Fintype.card_fin] using hj⟩
        (fun i ↦ dist x (S i)) :=
  measurable_orderStatistic_of _ (fun S i ↦ dist x (S i)) fun i ↦
    continuous_dist.measurable.comp (measurable_const.prodMk (measurable_pi_apply i))

/-- Measurability of the `j`-th sample distance order statistic centered at the `i`-th sample
coordinate `S i`. -/
theorem measurable_orderStatistic_dist_eval {d n j : ℕ} (hj : j < n) (i : Fin n) :
    Measurable fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦
      Fintype.orderStatistic ⟨j, by simpa only [Fintype.card_fin] using hj⟩
        (fun l ↦ dist (S i) (S l)) :=
  measurable_orderStatistic_of _ (fun S l ↦ dist (S i) (S l)) fun l ↦
    continuous_dist.measurable.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply l))

private lemma empDtm_eq_sum_orderStatistic {d n : ℕ} [NeZero n]
    (S : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hqtop : q ≠ ⊤) :
    empDtm S m q y =
      (m⁻¹ * ∑ j : Fin n,
        volume.real (Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n) ∩ Set.Ioo (0 : ℝ) m) *
          Fintype.orderStatistic ⟨j.1, by simpa only [Fintype.card_fin] using j.isLt⟩
            (fun l ↦ dist y (S l)) ^ q.toReal) ^ q.toReal⁻¹ := by
  let P : Measure (EuclideanSpace ℝ (Fin d)) :=
    (TauCeti.Probability.empiricalMeasureOfFintype S : Measure (EuclideanSpace ℝ (Fin d)))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [empDtm_def, distanceToMeasure_eq_integral hm0 hm1 hq hqtop y]
  let I : Fin n → Set ℝ := fun j ↦
    Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n) ∩ Set.Ioo (0 : ℝ) m
  have hcover : Set.Ioo (0 : ℝ) m = ⋃ j ∈ (Finset.univ : Finset (Fin n)), I j := by
    ext p
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and, I, Set.mem_inter_iff]
    refine ⟨fun hp ↦ ?_, fun ⟨_, hp⟩ ↦ hp.2⟩
    have hp1 : p < 1 := hp.2.trans hm1
    have hpn_pos : 0 < p * (n : ℝ) := mul_pos hp.1 hn_pos
    have hceil_pos : 1 ≤ Nat.ceil (p * (n : ℝ)) := Nat.ceil_pos.mpr hpn_pos
    have hceil_le : Nat.ceil (p * (n : ℝ)) ≤ n :=
      Nat.ceil_le.mpr (by nlinarith)
    have hj_lt : Nat.ceil (p * (n : ℝ)) - 1 < n := by omega
    refine ⟨⟨Nat.ceil (p * (n : ℝ)) - 1, hj_lt⟩, ⟨?_, ?_⟩, hp⟩
    · rw [div_lt_iff₀ hn_pos]
      change ((Nat.ceil (p * (n : ℝ)) - 1 : ℕ) : ℝ) < p * (n : ℝ)
      by_contra hle
      have hceil := Nat.ceil_le.mpr (not_lt.mp hle)
      omega
    · rw [le_div_iff₀ hn_pos]
      change p * (n : ℝ) ≤ ((Nat.ceil (p * (n : ℝ)) - 1 : ℕ) : ℝ) + 1
      have hcast : ((Nat.ceil (p * (n : ℝ)) - 1 : ℕ) : ℝ) + 1 = (Nat.ceil (p * (n : ℝ)) : ℝ) := by
        exact_mod_cast (show Nat.ceil (p * (n : ℝ)) - 1 + 1 = Nat.ceil (p * (n : ℝ)) by omega)
      simpa only [hcast] using Nat.le_ceil (p * (n : ℝ))
  have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (Function.onFun Disjoint I) := by
    intro j₁ _ j₂ _ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : ((j₁ : ℝ) + 1) / n ≤ (j₂ : ℝ) / n := by
        gcongr
        exact_mod_cast Nat.succ_le_of_lt hlt
      exact (Set.Ioc_disjoint_Ioc_of_le hle).mono Set.inter_subset_left Set.inter_subset_left
    · have hle : ((j₂ : ℝ) + 1) / n ≤ (j₁ : ℝ) / n := by
        gcongr
        exact_mod_cast Nat.succ_le_of_lt hlt
      exact (Set.Ioc_disjoint_Ioc_of_le hle).symm.mono Set.inter_subset_left Set.inter_subset_left
  have hint_Ioo : IntegrableOn (fun p ↦ nnRadius P p y ^ q.toReal) (Set.Ioo (0 : ℝ) m) volume := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) m)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound ((measurable_nnRadius y).pow_const q.toReal).aestronglyMeasurable
      (nnRadius P m y ^ q.toReal) ((ae_restrict_mem measurableSet_Ioo).mono fun p hp ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (nnRadius_nonneg P p y) _)]
    exact Real.rpow_le_rpow (nnRadius_nonneg P p y) (nnRadius_mono_left hm1 hp.2.le y)
      ENNReal.toReal_nonneg
  have hint_eq : ∫ p in Set.Ioo (0 : ℝ) m, nnRadius P p y ^ q.toReal =
      ∑ j : Fin n,
        volume.real (I j) *
          Fintype.orderStatistic ⟨j.1, by simpa only [Fintype.card_fin] using j.isLt⟩
            (fun l ↦ dist y (S l)) ^ q.toReal := by
    have hint_I : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        IntegrableOn (fun p ↦ nnRadius P p y ^ q.toReal) (I j) volume :=
      fun j _ ↦ hint_Ioo.mono_set Set.inter_subset_right
    rw [hcover, MeasureTheory.integral_biUnion_finset Finset.univ
      (fun _ _ ↦ measurableSet_Ioc.inter measurableSet_Ioo) hdisj hint_I]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_card : j.1 < Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using j.isLt
    have hcongr : Set.EqOn (fun p ↦ nnRadius P p y ^ q.toReal)
        (fun _ ↦ Fintype.orderStatistic ⟨j.1, hj_card⟩ (fun l ↦ dist y (S l)) ^ q.toReal)
        (I j) := fun p hp ↦ by
      dsimp only
      congr 1
      exact nnRadius_empirical_eq_orderStatistic S y hj_card
        (by simpa only [Fintype.card_fin] using hp.1.1)
        (by simpa only [Fintype.card_fin] using hp.1.2)
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_Ioc.inter measurableSet_Ioo) hcongr,
      MeasureTheory.setIntegral_const, smul_eq_mul]
  rw [hint_eq]

/-- Measurability of the empirical DTM `S ↦ empDtm S m q x` at a fixed query point `x` for
`0 < m < 1` and `1 ≤ q ≤ ∞`. -/
theorem measurable_empDtm {d n : ℕ} [NeZero n] {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ empDtm S m q x := by
  by_cases hqtop : q = ⊤
  · subst hqtop
    have hfun : (fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ empDtm S m ⊤ x) =
        fun S ↦ empNnRadius S m x := by
      ext S
      rw [empDtm_def, empNnRadius_def, distanceToMeasure_top hm0 hm1 x]
    rw [hfun]
    exact measurable_empNnRadius hm1 x
  · have hfun : (fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ empDtm S m q x) =
        fun S ↦ (m⁻¹ * ∑ j : Fin n,
          volume.real (Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n) ∩ Set.Ioo (0 : ℝ) m) *
            Fintype.orderStatistic ⟨j.1, by simpa only [Fintype.card_fin] using j.isLt⟩
              (fun l ↦ dist x (S l)) ^ q.toReal) ^ q.toReal⁻¹ := by
      ext S
      exact empDtm_eq_sum_orderStatistic S x hm0 hm1 hq hqtop
    rw [hfun]
    refine (((Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_orderStatistic_dist j.isLt x).pow_const q.toReal).const_mul _).const_mul
      m⁻¹).pow_const q.toReal⁻¹)

/-- Measurability of the empirical DTM evaluated at the `i`-th sample coordinate
`S ↦ empDtm S m q (S i)` for `0 < m < 1` and `1 ≤ q ≤ ∞`. -/
theorem measurable_empDtm_eval {d n : ℕ} [NeZero n] {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (i : Fin n) :
    Measurable fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ empDtm S m q (S i) := by
  by_cases hqtop : q = ⊤
  · subst hqtop
    have hfun : (fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ empDtm S m ⊤ (S i)) =
        fun S ↦ empNnRadius S m (S i) := by
      ext S
      rw [empDtm_def, empNnRadius_def, distanceToMeasure_top hm0 hm1 (S i)]
    rw [hfun]
    exact measurable_empNnRadius_eval hm1 i
  · have hfun : (fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ empDtm S m q (S i)) =
        fun S ↦ (m⁻¹ * ∑ j : Fin n,
          volume.real (Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n) ∩ Set.Ioo (0 : ℝ) m) *
            Fintype.orderStatistic ⟨j.1, by simpa only [Fintype.card_fin] using j.isLt⟩
              (fun l ↦ dist (S i) (S l)) ^ q.toReal) ^ q.toReal⁻¹ := by
      ext S
      exact empDtm_eq_sum_orderStatistic S (S i) hm0 hm1 hq hqtop
    rw [hfun]
    refine (((Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_orderStatistic_dist_eval j.isLt i).pow_const q.toReal).const_mul _).const_mul
      m⁻¹).pow_const q.toReal⁻¹)

/-- Reduction of the all-points uniform DTM deviation
`|empDtm S m q x - distanceToMeasure P m q x| ≤ B` to the countable dense sequence
`TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d))`. -/
theorem forall_abs_empDtm_sub_le_iff_denseSeq {d n : ℕ} [NeZero n]
    (S : Fin n → EuclideanSpace ℝ (Fin d)) (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (B : ℝ) :
    (∀ x : EuclideanSpace ℝ (Fin d), |empDtm S m q x - distanceToMeasure P m q x| ≤ B) ↔
      ∀ k : ℕ,
        |empDtm S m q (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k) -
          distanceToMeasure P m q
            (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k)| ≤ B := by
  refine ⟨fun h k ↦ h _, fun h x ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp
    (TopologicalSpace.denseRange_denseSeq (EuclideanSpace ℝ (Fin d))) x (ε / 2) (by positivity)
  let y := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k
  have h1 := abs_empDtm_sub_le_dist S hm0 hm1 hq x y
  have h2 := h k
  have h3 := abs_distanceToMeasure_sub_le_dist (P := P) hm0 hm1 hq y x
  rw [dist_comm] at h3
  have habs1 := abs_add_le (empDtm S m q x - empDtm S m q y)
    ((empDtm S m q y - distanceToMeasure P m q y) +
      (distanceToMeasure P m q y - distanceToMeasure P m q x))
  have habs2 := abs_add_le (empDtm S m q y - distanceToMeasure P m q y)
    (distanceToMeasure P m q y - distanceToMeasure P m q x)
  have hsplit : empDtm S m q x - distanceToMeasure P m q x =
      (empDtm S m q x - empDtm S m q y) +
        ((empDtm S m q y - distanceToMeasure P m q y) +
          (distanceToMeasure P m q y - distanceToMeasure P m q x)) := by ring
  rw [← hsplit] at habs1
  linarith

/-- Measurability of the uniform DTM deviation event over all `x`. -/
theorem measurableSet_uniform_dtm_le {d n : ℕ} [NeZero n]
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {m : ℝ} (hm0 : 0 < m)
    (hm1 : m < 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (B : ℝ) :
    MeasurableSet {S : Fin n → EuclideanSpace ℝ (Fin d) |
      ∀ x : EuclideanSpace ℝ (Fin d), |empDtm S m q x - distanceToMeasure P m q x| ≤ B} := by
  have heq : {S : Fin n → EuclideanSpace ℝ (Fin d) |
        ∀ x : EuclideanSpace ℝ (Fin d), |empDtm S m q x - distanceToMeasure P m q x| ≤ B} =
      ⋂ k : ℕ, {S : Fin n → EuclideanSpace ℝ (Fin d) |
        |empDtm S m q (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k) -
          distanceToMeasure P m q (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k)| ≤
            B} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact forall_abs_empDtm_sub_le_iff_denseSeq S P hm0 hm1 hq B
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ ?_
  let y := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k
  exact (continuous_abs.measurable.comp ((measurable_empDtm hm0 hm1 hq y).sub measurable_const))
    measurableSet_Iic

end MeasurabilityAndDenseDtm

/-! ### 2. Support-Positivity Helpers -/

section SupportHelpers

/-- The event `{S | ∀ i, S i ∈ P.support}` is measurable and has full probability `1` under
`Measure.pi (fun _ : Fin n ↦ P)`. -/
theorem measureReal_pi_forall_mem_support {d n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] :
    (Measure.pi fun _ : Fin n ↦ P).real
      {S : Fin n → EuclideanSpace ℝ (Fin d) | ∀ i : Fin n, S i ∈ P.support} = 1 := by
  have hpi : {S : Fin n → EuclideanSpace ℝ (Fin d) | ∀ i : Fin n, S i ∈ P.support} =
      Set.univ.pi fun _ : Fin n ↦ P.support := by
    ext S
    simp
  have hP_supp : P P.support = 1 := by
    have h1 := measure_add_measure_compl (μ := P)
      (Measure.isClosed_support.measurableSet : MeasurableSet P.support)
    rw [Measure.measure_compl_support, add_zero, measure_univ] at h1
    exact h1
  rw [hpi, measureReal_def, Measure.pi_pi, hP_supp, Finset.prod_const_one, ENNReal.toReal_one]

/-- Measurability of `{S | ∀ i, S i ∈ P.support}`. -/
theorem measurableSet_pi_forall_mem_support {d n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) :
    MeasurableSet {S : Fin n → EuclideanSpace ℝ (Fin d) | ∀ i : Fin n, S i ∈ P.support} := by
  have heq : {S : Fin n → EuclideanSpace ℝ (Fin d) | ∀ i : Fin n, S i ∈ P.support} =
      ⋂ i : Fin n, (fun S : Fin n → EuclideanSpace ℝ (Fin d) ↦ S i) ⁻¹' P.support := by
    ext S
    simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    Measure.isClosed_support.measurableSet.preimage (measurable_pi_apply i)

/-- If a point `y ∈ P.support` lies in `Metric.closedBall x r` with `r < u`, then
`Metric.closedBall x u` has strictly positive `P`-measure. -/
theorem pos_measureReal_closedBall_of_mem_support_of_lt {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {x y : EuclideanSpace ℝ (Fin d)} {r u : ℝ} (hy_supp : y ∈ P.support)
    (hy_ball : y ∈ Metric.closedBall x r) (hru : r < u) :
    0 < P.real (Metric.closedBall x u) := by
  have hy_open : y ∈ Metric.ball x u := lt_of_le_of_lt (Metric.mem_closedBall.mp hy_ball) hru
  have hpos : 0 < P (Metric.ball x u) :=
    (Measure.mem_support_iff_forall y).mp hy_supp (Metric.ball x u)
      (Metric.isOpen_ball.mem_nhds hy_open)
  have hpos_real : 0 < P.real (Metric.ball x u) :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top P _)
  exact hpos_real.trans_le (measureReal_mono Metric.ball_subset_closedBall)

end SupportHelpers

/-! ### 3. Uniform DTM Convergence Bounds (Eq. (2)) -/

section UniformDtmBounds

/-- Deterministic pointwise radius conversion under positive-mass `(A1)` conditions at `(x, p)`
when all sample points lie in `P.support` and `0 < p`. -/
theorem abs_empNnRadius_sub_nnRadius_le_of_not_vc_support {d n : ℕ} [NeZero n]
    {S : Fin n → EuclideanSpace ℝ (Fin d)} {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] {x : EuclideanSpace ℝ (Fin d)} {p C ε₀ β : ℝ}
    (hp0 : 0 < p) (hC : 0 < C) (hβ : 0 < β) (hε_lt : β ^ 2 + β * √p < ε₀)
    (hp_add : p + β ^ 2 + β * √p < 1)
    (hsupp : ∀ i : Fin n, S i ∈ P.support)
    (hmass : P.real (Metric.closedBall x (nnRadius P p x)) = p)
    (hpert : ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ → ∀ η : ℝ,
      0 < P.real (Metric.closedBall x (nnRadius P p x + η)) →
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
    have hs_pos : 0 < P.real (Metric.closedBall x (nnRadius P p x + C * ε')) :=
      hp0.trans_le hs_ge
    have hdiff : |P.real (Metric.closedBall x (nnRadius P p x + C * ε')) -
        P.real (Metric.closedBall x (nnRadius P p x))| ≤ ε' := by
      dsimp only [s] at hs_lt hs_ge
      rw [hmass, abs_of_nonneg (sub_nonneg.mpr hs_ge)]
      linarith
    have habs := hpert hε'_pos hε_lt (C * ε') hs_pos hdiff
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
    have hu_pos : 0 < P.real (Metric.closedBall x (nnRadius P p x + -(C * ε'))) := by
      classical
      have hemp_r : p ≤ empSetProb S (Metric.closedBall x (empNnRadius S p x)) := by
        rw [empSetProb_eq_empiricalMeasureOfFintype S Metric.isClosed_closedBall.measurableSet,
          empNnRadius_def]
        exact le_measureReal_closedBall_nnRadius hp_lt x
      have hcard_pos : 0 < (Finset.univ.filter fun i : Fin n ↦
          S i ∈ Metric.closedBall x (empNnRadius S p x)).card := by
        by_contra hzero
        have hcz : (Finset.univ.filter fun i : Fin n ↦
            S i ∈ Metric.closedBall x (empNnRadius S p x)).card = 0 := by omega
        have hemp0 : empSetProb S (Metric.closedBall x (empNnRadius S p x)) = 0 := by
          rw [empSetProb_def, hcz, Nat.cast_zero, zero_div]
        linarith
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
      have hi_mem : S i ∈ Metric.closedBall x (empNnRadius S p x) := (Finset.mem_filter.mp hi).2
      rw [← sub_eq_add_neg]
      exact pos_measureReal_closedBall_of_mem_support_of_lt (hsupp i) hi_mem hu_gt
    have hdiff : |P.real (Metric.closedBall x (nnRadius P p x + -(C * ε'))) -
        P.real (Metric.closedBall x (nnRadius P p x))| ≤ ε' := by
      rw [← sub_eq_add_neg]
      change |P.real (Metric.closedBall x u) - P.real (Metric.closedBall x (nnRadius P p x))| ≤ ε'
      rw [hmass, abs_of_neg (sub_neg.mpr hu_lt_p), neg_sub]
      linarith
    have habs := hpert hε'_pos hε_lt (-(C * ε')) hu_pos hdiff
    rw [abs_neg, abs_of_pos hCε'_pos] at habs
    exact lt_irrefl _ habs
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Uniform DTM convergence bound over $\mathbb{R}^d$**: under `AssumptionA1Uniform P m C
ε₀`, for $d \ge 1$, $n \ge 1$, $m \in (0, 1)$, $\delta \in (0, 1)$, $q \ge 1$,
$\beta_n^2 + \beta_n \sqrt{m} < \varepsilon_0$, and $m + \beta_n^2 + \beta_n \sqrt{m} < 1$, with
probability at least $1 - \delta$ we have
$\sup_x |\hat{d}(x) - d(x)| \le C \beta_n (\beta_n + \sqrt{m})$. -/
theorem probReal_uniform_dtm_bound {d n : ℕ} (hd : 1 ≤ d) [NeZero n]
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {m C ε₀ δ : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (ha1 : AssumptionA1Uniform P m C ε₀)
    (hε_lt : betaN d n δ ^ 2 + betaN d n δ * √m < ε₀)
    (hm_add : m + betaN d n δ ^ 2 + betaN d n δ * √m < 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {S : Fin n → EuclideanSpace ℝ (Fin d) |
        ∀ x : EuclideanSpace ℝ (Fin d),
          |empDtm S m q x - distanceToMeasure P m q x| ≤
            C * betaN d n δ * (betaN d n δ + √m)} := by
  rw [assumptionA1Uniform_def] at ha1
  rcases ha1 with ⟨hC, _, hmass, hpert⟩
  let μn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
  let B : ℝ := C * betaN d n δ * (betaN d n δ + √m)
  let good : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {S | ∀ x : EuclideanSpace ℝ (Fin d), |empDtm S m q x - distanceToMeasure P m q x| ≤ B}
  let bad_vc : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {S | (∃ C' ∈ allClosedBalls (EuclideanSpace ℝ (Fin d)),
        betaN d n δ ^ 2 + betaN d n δ * √(empSetProb S C') < P.real C' - empSetProb S C') ∨
      (∃ C' ∈ allClosedBalls (EuclideanSpace ℝ (Fin d)),
        betaN d n δ ^ 2 + betaN d n δ * √(P.real C') < empSetProb S C' - P.real C')}
  let suppEvent : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {S | ∀ i : Fin n, S i ∈ P.support}
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hβ_pos : 0 < betaN d n δ := betaN_pos d hn hδ0 hδ1
  have hsub : goodᶜ ⊆ bad_vc ∪ suppEventᶜ := by
    intro S hS
    by_contra hnot
    rw [Set.mem_union, not_or, Set.notMem_compl_iff] at hnot
    rcases hnot with ⟨hnot_vc, hsupp⟩
    simp only [bad_vc, Set.mem_ofPred_eq, not_or, not_exists, not_and] at hnot_vc
    apply hS
    intro x
    rw [empDtm_def]
    refine abs_distanceToMeasure_sub_le_of_sqrt hm0 hm1 hq x hC.le hβ_pos.le fun p hp ↦ ?_
    have hp_ioc : p ∈ Set.Ioc (0 : ℝ) m := ⟨hp.1, hp.2.le⟩
    have hsqrt_le : √p ≤ √m := Real.sqrt_le_sqrt hp.2.le
    have hεp_lt : betaN d n δ ^ 2 + betaN d n δ * √p < ε₀ := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le hβ_pos.le
      linarith
    have hp_add : p + betaN d n δ ^ 2 + betaN d n δ * √p < 1 := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le hβ_pos.le
      linarith [hp.2]
    rw [← empNnRadius_def]
    exact abs_empNnRadius_sub_nnRadius_le_of_not_vc_support hp.1 hC hβ_pos hεp_lt hp_add
      hsupp (hmass p hp_ioc x) (hpert p hp_ioc x) hnot_vc.1 hnot_vc.2
  have hgood_meas : MeasurableSet good := measurableSet_uniform_dtm_le P hm0 hm1 hq B
  have hcompl_eq : μn.real goodᶜ = 1 - μn.real good := by
    rw [measureReal_compl hgood_meas, probReal_univ]
  have hbad_vc_le : μn.real bad_vc ≤ δ := by
    have hvc := measureReal_relative_allClosedBalls_euclidean_gt_le hd hn P
      hβ_pos (five_le_mul_betaN_sq d hn hδ0 hδ1)
    exact hvc.trans (four_mul_pow_mul_exp_betaN_le d hn hδ0 hδ1)
  have hsupp_compl_zero : μn.real suppEventᶜ = 0 := by
    rw [measureReal_compl (measurableSet_pi_forall_mem_support P), probReal_univ,
      measureReal_pi_forall_mem_support P, sub_self]
  have hcompl_le : μn.real goodᶜ ≤ δ := by
    calc μn.real goodᶜ
        ≤ μn.real (bad_vc ∪ suppEventᶜ) := measureReal_mono hsub
      _ ≤ μn.real bad_vc + μn.real suppEventᶜ := measureReal_union_le _ _
      _ ≤ δ + 0 := add_le_add hbad_vc_le hsupp_compl_zero.le
      _ = δ := add_zero _
  linarith

/-- Supremum-norm formulation of `probReal_uniform_dtm_bound`. -/
theorem probReal_iSup_dtm_bound {d n : ℕ} (hd : 1 ≤ d) [NeZero n]
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {m C ε₀ δ : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (ha1 : AssumptionA1Uniform P m C ε₀)
    (hε_lt : betaN d n δ ^ 2 + betaN d n δ * √m < ε₀)
    (hm_add : m + betaN d n δ ^ 2 + betaN d n δ * √m < 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {S : Fin n → EuclideanSpace ℝ (Fin d) |
        BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
          |empDtm S m q x - distanceToMeasure P m q x|) ∧
        (⨆ x : EuclideanSpace ℝ (Fin d), |empDtm S m q x - distanceToMeasure P m q x|) ≤
          C * betaN d n δ * (betaN d n δ + √m)} := by
  have heq : {S : Fin n → EuclideanSpace ℝ (Fin d) |
        BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
          |empDtm S m q x - distanceToMeasure P m q x|) ∧
        (⨆ x : EuclideanSpace ℝ (Fin d), |empDtm S m q x - distanceToMeasure P m q x|) ≤
          C * betaN d n δ * (betaN d n δ + √m)} =
      {S : Fin n → EuclideanSpace ℝ (Fin d) |
        ∀ x : EuclideanSpace ℝ (Fin d),
          |empDtm S m q x - distanceToMeasure P m q x| ≤
            C * betaN d n δ * (betaN d n δ + √m)} := by
    ext S
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hbdd, hsup⟩ x ↦ (le_ciSup hbdd x).trans hsup, fun h ↦ ?_⟩
    exact ⟨⟨_, Set.forall_mem_range.mpr h⟩, ciSup_le h⟩
  rw [heq]
  exact probReal_uniform_dtm_bound hd P hm0 hm1 hδ0 hδ1 hq ha1 hε_lt hm_add

end UniformDtmBounds

/-! ### 4. Sample-Point DTM Convergence Bounds (Eq. (3)) -/

section SampleDtmBounds

-- Tightened leave-one-out concentration parameter
-- $\tilde{\alpha}_n = \sqrt{(4 / (n - 1)) (\log(2(n - 1)) + \log(6n / \delta))}$, trading the
-- constant $8$ in `alphaN` for $6$ so that $(2(n - 1) + 1) / (3(n - 1)) \le 1$ and the $1 / n$
-- discretization gap is absorbed into $\alpha_n^2 - \tilde{\alpha}_n^2$.
private def tildeAlphaN (n : ℕ) (δ : ℝ) : ℝ :=
  √((4 / ((n : ℝ) - 1)) * (Real.log (2 * ((n : ℝ) - 1)) + Real.log (6 * (n : ℝ) / δ)))

private lemma tildeAlphaN_def (n : ℕ) (δ : ℝ) :
    tildeAlphaN n δ =
      √((4 / ((n : ℝ) - 1)) * (Real.log (2 * ((n : ℝ) - 1)) + Real.log (6 * (n : ℝ) / δ))) := by
  rw [tildeAlphaN]

private lemma tildeAlphaN_pos {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < tildeAlphaN n δ := by
  rw [tildeAlphaN_def]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 0 < Real.log (2 * ((n : ℝ) - 1)) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log (6 * (n : ℝ) / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  exact Real.sqrt_pos.mpr (mul_pos (div_pos (by norm_num) (by linarith)) (add_pos hlog1 hlog2))

private lemma five_le_mul_tildeAlphaN_sq {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    5 ≤ ((n - 1 : ℕ) : ℝ) * tildeAlphaN n δ ^ 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlog1 : 0 ≤ Real.log (2 * ((n : ℝ) - 1)) := Real.log_nonneg (by linarith)
  have hexp2 : Real.exp 2 < 8 := by
    have he1 := Real.exp_one_lt_d9
    have hsq : Real.exp 1 ^ 2 < 8 := by nlinarith [Real.exp_pos 1]
    simpa [← Real.exp_nat_mul] using hsq
  have hlog6 : 2 < Real.log (6 * (n : ℝ) / δ) := by
    rw [Real.lt_log_iff_exp_lt (div_pos (by positivity) hδ0)]
    have h8lt : (8 : ℝ) < 6 * (n : ℝ) / δ := (lt_div_iff₀ hδ0).mpr (by nlinarith)
    exact hexp2.trans h8lt
  have hsum_nn : 0 ≤ Real.log (2 * ((n : ℝ) - 1)) + Real.log (6 * (n : ℝ) / δ) :=
    add_nonneg hlog1 (by linarith)
  have hsq : tildeAlphaN n δ ^ 2 =
      (4 / ((n : ℝ) - 1)) * (Real.log (2 * ((n : ℝ) - 1)) + Real.log (6 * (n : ℝ) / δ)) := by
    rw [tildeAlphaN_def, Real.sq_sqrt (mul_nonneg (div_nonneg (by norm_num) hm_pos.le) hsum_nn)]
  rw [hm_eq, hsq, ← mul_assoc, mul_div_cancel₀ _ hm_pos.ne']
  linarith

-- Tail upper bound `4 * (2(n - 1) + 1) * exp(-(n - 1) * (tildeAlphaN n δ)^2 / 4) ≤ δ / n`
-- for `2 ≤ n` and `δ ∈ (0, 1)`.
private lemma four_mul_exp_tildeAlphaN_le {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    4 * (2 * ((n - 1 : ℕ) : ℝ) + 1) *
        Real.exp (-((n - 1 : ℕ) : ℝ) * tildeAlphaN n δ ^ 2 / 4) ≤
      δ / (n : ℝ) := by
  have hm_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2m_pos : 0 < 2 * ((n : ℝ) - 1) := by linarith
  have h6n_pos : 0 < 6 * (n : ℝ) / δ := div_pos (by positivity) hδ0
  have hlog1 : 0 ≤ Real.log (2 * ((n : ℝ) - 1)) := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log (6 * (n : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hsum_nn : 0 ≤ Real.log (2 * ((n : ℝ) - 1)) + Real.log (6 * (n : ℝ) / δ) :=
    add_nonneg hlog1 hlog2
  have hsq : tildeAlphaN n δ ^ 2 =
      (4 / ((n : ℝ) - 1)) * (Real.log (2 * ((n : ℝ) - 1)) + Real.log (6 * (n : ℝ) / δ)) := by
    rw [tildeAlphaN_def, Real.sq_sqrt (mul_nonneg (div_nonneg (by norm_num) hm_pos.le) hsum_nn)]
  have hexp_arg : -((n - 1 : ℕ) : ℝ) * tildeAlphaN n δ ^ 2 / 4 =
      -(Real.log (2 * ((n : ℝ) - 1)) + Real.log (6 * (n : ℝ) / δ)) := by
    rw [hm_eq, hsq]
    field_simp [hm_pos.ne']
  rw [hexp_arg, Real.exp_neg, Real.exp_add, Real.exp_log h2m_pos, Real.exp_log h6n_pos,
    mul_inv, hm_eq]
  have hratio : 4 * (2 * ((n : ℝ) - 1) + 1) * ((2 * ((n : ℝ) - 1))⁻¹ * (6 * (n : ℝ) / δ)⁻¹) =
      ((2 * ((n : ℝ) - 1) + 1) / (3 * ((n : ℝ) - 1))) * (δ / (n : ℝ)) := by
    field_simp [hm_pos.ne', hn_pos.ne', hδ0.ne']
    ring
  rw [hratio]
  have hcoeff : (2 * ((n : ℝ) - 1) + 1) / (3 * ((n : ℝ) - 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  calc ((2 * ((n : ℝ) - 1) + 1) / (3 * ((n : ℝ) - 1))) * (δ / (n : ℝ))
      ≤ 1 * (δ / (n : ℝ)) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = δ / (n : ℝ) := one_mul _

-- Rate absorption inequality: for `2 ≤ n`, `δ ∈ (0, 1)`, and `p ≤ m`,
-- `tildeAlphaN n δ ^ 2 + tildeAlphaN n δ * √p + 1 / n ≤ alphaN n δ ^ 2 + alphaN n δ * √m`.
private lemma tildeAlphaN_rate_le_alphaN {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {p m : ℝ} (hpm : p ≤ m) :
    tildeAlphaN n δ ^ 2 + tildeAlphaN n δ * √p + 1 / (n : ℝ) ≤
      alphaN n δ ^ 2 + alphaN n δ * √m := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have h6n_pos : 0 < 6 * (n : ℝ) / δ := div_pos (by positivity) hδ0
  have h8n_pos : 0 < 8 * (n : ℝ) / δ := div_pos (by positivity) hδ0
  have hlog1 : 0 ≤ Real.log (2 * ((n : ℝ) - 1)) := Real.log_nonneg (by linarith)
  have hlog6 : 0 ≤ Real.log (6 * (n : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hlog8 : 0 ≤ Real.log (8 * (n : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have htilde_sq : tildeAlphaN n δ ^ 2 =
      (4 / ((n : ℝ) - 1)) * (Real.log (2 * ((n : ℝ) - 1)) + Real.log (6 * (n : ℝ) / δ)) := by
    rw [tildeAlphaN_def, Real.sq_sqrt (mul_nonneg (div_nonneg (by norm_num) hm_pos.le)
      (add_nonneg hlog1 hlog6))]
  have halpha_sq : alphaN n δ ^ 2 =
      (4 / ((n : ℝ) - 1)) * (Real.log (2 * ((n : ℝ) - 1)) + Real.log (8 * (n : ℝ) / δ)) := by
    rw [alphaN_def, Real.sq_sqrt (mul_nonneg (div_nonneg (by norm_num) hm_pos.le)
      (add_nonneg hlog1 hlog8))]
  have htilde_le_alpha : tildeAlphaN n δ ≤ alphaN n δ := by
    rw [tildeAlphaN_def, alphaN_def]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
      (div_nonneg (by norm_num) hm_pos.le))
    exact Real.log_le_log h6n_pos (div_le_div_of_nonneg_right (by linarith) hδ0.le)
  have hlog_ratio : 1 < 4 * Real.log (4 / 3 : ℝ) := by
    have hexp1 : Real.exp 1 < (4 / 3 : ℝ) ^ 4 := by
      have he := Real.exp_one_lt_d9
      linarith [show (2.7182818286 : ℝ) < (4 / 3 : ℝ) ^ 4 by norm_num]
    have hlog_pow : 1 < Real.log ((4 / 3 : ℝ) ^ 4) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog_pow
  have hgap : 1 / (n : ℝ) ≤ alphaN n δ ^ 2 - tildeAlphaN n δ ^ 2 := by
    rw [halpha_sq, htilde_sq, ← mul_sub, show
        (Real.log (2 * ((n : ℝ) - 1)) + Real.log (8 * (n : ℝ) / δ)) -
          (Real.log (2 * ((n : ℝ) - 1)) + Real.log (6 * (n : ℝ) / δ)) =
        Real.log (8 * (n : ℝ) / δ) - Real.log (6 * (n : ℝ) / δ) by ring,
      ← Real.log_div h8n_pos.ne' h6n_pos.ne', show (8 * (n : ℝ) / δ) / (6 * (n : ℝ) / δ) =
        (4 / 3 : ℝ) by field_simp [hn_pos.ne', hδ0.ne']; norm_num]
    have h1 : 1 / (n : ℝ) ≤ 1 / ((n : ℝ) - 1) :=
      one_div_le_one_div_of_le hm_pos (by linarith)
    have h2 : 1 / ((n : ℝ) - 1) ≤ (4 / ((n : ℝ) - 1)) * Real.log (4 / 3 : ℝ) := by
      rw [show (4 / ((n : ℝ) - 1)) * Real.log (4 / 3 : ℝ) =
        (4 * Real.log (4 / 3 : ℝ)) / ((n : ℝ) - 1) by ring]
      exact div_le_div_of_nonneg_right hlog_ratio.le hm_pos.le
    exact h1.trans h2
  have hsqrt_le : √p ≤ √m := Real.sqrt_le_sqrt hpm
  have hmul_le : tildeAlphaN n δ * √p ≤ alphaN n δ * √m :=
    mul_le_mul htilde_le_alpha hsqrt_le (Real.sqrt_nonneg p) (alphaN_nonneg n δ)
  linarith

/-- Support-guarded leave-one-out bound at sample point `X i` for arbitrary level `p ∈ (0, 1)`
under local positive-mass `(A1)` conditions at `(X i, p)`. -/
theorem abs_empNnRadius_sub_nnRadius_sample_support_le {d m : ℕ} (hm : 1 ≤ m)
    (X : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (m + 1))
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {p C ε₀ α : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hC : 0 < C) (hα : 0 < α)
    (hε_lt : α ^ 2 + α * √p + 1 / ((m + 1 : ℕ) : ℝ) < ε₀)
    (hsupp : X i ∈ P.support)
    (hmass : P.real (Metric.closedBall (X i) (nnRadius P p (X i))) = p)
    (hpert : ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ → ∀ η : ℝ,
      0 < P.real (Metric.closedBall (X i) (nnRadius P p (X i) + η)) →
        |P.real (Metric.closedBall (X i) (nnRadius P p (X i) + η)) -
            P.real (Metric.closedBall (X i) (nnRadius P p (X i)))| ≤ ε →
          |η| < C * ε)
    (hlower : ∀ B ∈ concentricClosedBalls (X i),
      ¬ (α ^ 2 + α * √(empSetProb (X ∘ i.succAbove) B) <
        P.real B - empSetProb (X ∘ i.succAbove) B))
    (hupper : ∀ B ∈ concentricClosedBalls (X i),
      ¬ (α ^ 2 + α * √(P.real B) <
        empSetProb (X ∘ i.succAbove) B - P.real B)) :
    |empNnRadius X p (X i) - nnRadius P p (X i)| ≤
      C * (α ^ 2 + α * √p + 1 / ((m + 1 : ℕ) : ℝ)) := by
  let x : EuclideanSpace ℝ (Fin d) := X i
  let X_loo : Fin m → EuclideanSpace ℝ (Fin d) := X ∘ i.succAbove
  let ε : ℝ := α ^ 2 + α * √p + 1 / ((m + 1 : ℕ) : ℝ)
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have h1 : 0 < α ^ 2 := sq_pos_of_pos hα
    have h2 : 0 ≤ α * √p := mul_nonneg hα.le (Real.sqrt_nonneg _)
    have h3 : 0 < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hCε_pos : 0 < C * ε := mul_pos hC hε_pos
  have h_upper : empNnRadius X p x ≤ nnRadius P p x + C * ε := by
    refine le_of_not_gt fun hlt ↦ ?_
    let s : ℝ := nnRadius P p x + C * ε
    have hs_nn : 0 ≤ s := add_nonneg (nnRadius_nonneg P p x) hCε_pos.le
    have hemp_lt : empSetProb X (Metric.closedBall x s) < p := by
      rw [empSetProb_eq_empiricalMeasureOfFintype X Metric.isClosed_closedBall.measurableSet]
      rw [empNnRadius_def] at hlt
      exact (lt_nnRadius_iff_measureReal_lt hp1 x hs_nn).mp hlt
    have hs_mem : X i ∈ Metric.closedBall x s := Metric.mem_closedBall_self hs_nn
    have hloo_lt : empSetProb X_loo (Metric.closedBall x s) < p :=
      (empSetProb_succAbove_le hm X i hs_mem).trans_lt hemp_lt
    have hnot := hlower (Metric.closedBall x s) (closedBall_mem_concentricClosedBalls x s)
    have hP_lt : P.real (Metric.closedBall x s) < p + ε := by
      have hsqrt_le : √(empSetProb X_loo (Metric.closedBall x s)) ≤ √p :=
        Real.sqrt_le_sqrt hloo_lt.le
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le hα.le
      have hle_not : P.real (Metric.closedBall x s) - empSetProb X_loo (Metric.closedBall x s) ≤
          α ^ 2 + α * √(empSetProb X_loo (Metric.closedBall x s)) := not_lt.mp hnot
      dsimp only [ε]
      linarith [show (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) by positivity]
    have hP_ge : p ≤ P.real (Metric.closedBall x s) := by
      rw [← hmass]
      exact measureReal_mono (Metric.closedBall_subset_closedBall (by dsimp [s]; linarith))
    have hP_pos : 0 < P.real (Metric.closedBall x (nnRadius P p x + C * ε)) := hp0.trans_le hP_ge
    have hdiff : |P.real (Metric.closedBall x (nnRadius P p x + C * ε)) -
        P.real (Metric.closedBall x (nnRadius P p x))| ≤ ε := by
      dsimp only [s] at hP_lt hP_ge
      rw [hmass, abs_of_nonneg (sub_nonneg.mpr hP_ge)]
      linarith
    have habs := hpert hε_pos hε_lt (C * ε) hP_pos hdiff
    rw [abs_of_pos hCε_pos] at habs
    exact lt_irrefl _ habs
  have h_lower : nnRadius P p x ≤ empNnRadius X p x + C * ε := by
    refine le_of_not_gt fun hlt ↦ ?_
    let u : ℝ := nnRadius P p x - C * ε
    have hu_gt : empNnRadius X p x < u := by dsimp [u]; linarith
    have hu_pos : 0 < u := lt_of_le_of_lt (empNnRadius_nonneg X p x) hu_gt
    have hu_nn : 0 ≤ u := hu_pos.le
    have hemp_ge : p ≤ empSetProb X (Metric.closedBall x u) := by
      rw [empSetProb_eq_empiricalMeasureOfFintype X Metric.isClosed_closedBall.measurableSet,
        ← nnRadius_le_iff_le_measureReal hp1 x hu_nn, ← empNnRadius_def]
      exact hu_gt.le
    have hu_mem : X i ∈ Metric.closedBall x u := Metric.mem_closedBall_self hu_nn
    have hemp_sub : empSetProb X (Metric.closedBall x u) -
        empSetProb X_loo (Metric.closedBall x u) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [empSetProb_eq_succAbove hm X i hu_mem]
      have ha0 : 0 ≤ empSetProb X_loo (Metric.closedBall x u) := empSetProb_nonneg _ _
      have hm1_eq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
      rw [hm1_eq, one_div, div_sub' (by positivity : (m : ℝ) + 1 ≠ 0), div_le_iff₀ (by positivity)]
      have hmul : ((m : ℝ) + 1)⁻¹ * ((m : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
      nlinarith
    have hu_lt_p : P.real (Metric.closedBall x u) < p :=
      (lt_nnRadius_iff_measureReal_lt hp1 x hu_nn).mp (by dsimp [u]; linarith)
    have hnot := hupper (Metric.closedBall x u) (closedBall_mem_concentricClosedBalls x u)
    have hle_not : empSetProb X_loo (Metric.closedBall x u) - P.real (Metric.closedBall x u) ≤
        α ^ 2 + α * √(P.real (Metric.closedBall x u)) := not_lt.mp hnot
    have hsqrt_le : √(P.real (Metric.closedBall x u)) ≤ √p := Real.sqrt_le_sqrt hu_lt_p.le
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le hα.le
    have hp_sub_le : p - P.real (Metric.closedBall x u) ≤ ε := by
      dsimp only [ε]
      linarith
    have hu_P_pos : 0 < P.real (Metric.closedBall x (nnRadius P p x + -(C * ε))) := by
      rw [← sub_eq_add_neg]
      exact pos_measureReal_closedBall_of_mem_support_of_lt hsupp
        (Metric.mem_closedBall_self le_rfl) hu_pos
    have hdiff : |P.real (Metric.closedBall x (nnRadius P p x + -(C * ε))) -
        P.real (Metric.closedBall x (nnRadius P p x))| ≤ ε := by
      rw [← sub_eq_add_neg]
      change |P.real (Metric.closedBall x u) - P.real (Metric.closedBall x (nnRadius P p x))| ≤ ε
      rw [hmass, abs_of_neg (sub_neg.mpr hu_lt_p), neg_sub]
      exact hp_sub_le
    have habs := hpert hε_pos hε_lt (-(C * ε)) hu_P_pos hdiff
    rw [abs_neg, abs_of_pos hCε_pos] at habs
    exact lt_irrefl _ habs
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Sample-point DTM convergence bound**: under `AssumptionA1UniformAE P m C ε₀`, for $n \ge 2$,
$m \in (0, 1)$, $\delta \in (0, 1)$, $q \ge 1$, and
$\alpha_n^2 + \alpha_n \sqrt{m} < \varepsilon_0$, with probability at least $1 - \delta$ we have
$\max_{i=1,\dots,n} |\hat{d}(X_i) - d(X_i)| \le C \alpha_n (\alpha_n + \sqrt{m})$. -/
theorem probReal_sample_dtm_bound {d n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {m C ε₀ δ : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (ha1 : AssumptionA1UniformAE P m C ε₀)
    (hε_lt : alphaN n δ ^ 2 + alphaN n δ * √m < ε₀) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → EuclideanSpace ℝ (Fin d) | ∀ i : Fin n,
        |empDtm X m q (X i) - distanceToMeasure P m q (X i)| ≤
          C * alphaN n δ * (alphaN n δ + √m)} := by
  obtain ⟨k, hk_succ⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  subst hk_succ
  change 1 - δ ≤ (Measure.pi fun _ : Fin (k + 1) ↦ P).real
    {X : Fin (k + 1) → EuclideanSpace ℝ (Fin d) | ∀ i : Fin (k + 1),
      |empDtm X m q (X i) - distanceToMeasure P m q (X i)| ≤
        C * alphaN (k + 1) δ * (alphaN (k + 1) δ + √m)}
  rw [assumptionA1UniformAE_def] at ha1
  rcases ha1 with ⟨hC, _, hae⟩
  have hk : 1 ≤ k := by omega
  let B : ℝ := C * alphaN (k + 1) δ * (alphaN (k + 1) δ + √m)
  let E : Type _ := EuclideanSpace ℝ (Fin d)
  let μn : Measure (Fin (k + 1) → E) := Measure.pi fun _ ↦ P
  let μk : Measure (Fin k → E) := Measure.pi fun _ ↦ P
  let good_i (i : Fin (k + 1)) : Set (Fin (k + 1) → E) :=
    {X | |empDtm X m q (X i) - distanceToMeasure P m q (X i)| ≤ B}
  let good : Set (Fin (k + 1) → E) := {X | ∀ i : Fin (k + 1), X ∈ good_i i}
  have hgood_i_meas : ∀ i : Fin (k + 1), MeasurableSet (good_i i) := fun i ↦ by
    have hm1' : Measurable fun X : Fin (k + 1) → E ↦ empDtm X m q (X i) :=
      measurable_empDtm_eval hm0 hm1 hq i
    have hm2 : Measurable fun X : Fin (k + 1) → E ↦ distanceToMeasure P m q (X i) :=
      (lipschitzWith_distanceToMeasure hm0 hm1 hq).continuous.measurable.comp
        (measurable_pi_apply i)
    exact (continuous_abs.measurable.comp (hm1'.sub hm2)) measurableSet_Iic
  have hgood_meas : MeasurableSet good := by
    rw [show good = ⋂ i : Fin (k + 1), good_i i by ext X; simp [good]]
    exact MeasurableSet.iInter hgood_i_meas
  have hα_pos : 0 < tildeAlphaN (k + 1) δ := tildeAlphaN_pos hn hδ0 hδ1
  have h5 : 5 ≤ (k : ℝ) * tildeAlphaN (k + 1) δ ^ 2 := by
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
      five_le_mul_tildeAlphaN_sq hn hδ0 hδ1
  have htail : 4 * (2 * (k : ℝ) + 1) * Real.exp (-(k : ℝ) * tildeAlphaN (k + 1) δ ^ 2 / 4) ≤
      δ / ((k + 1 : ℕ) : ℝ) := by
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
      four_mul_exp_tildeAlphaN_le hn hδ0 hδ1
  have hae_supp : ∀ᵐ x ∂P, x ∈ P.support := Measure.support_mem_ae
  have hae_comb : ∀ᵐ x ∂P,
      x ∈ P.support ∧
      ∀ p ∈ Set.Ioc (0 : ℝ) m,
        P.real (Metric.closedBall x (nnRadius P p x)) = p ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ → ∀ η : ℝ,
          0 < P.real (Metric.closedBall x (nnRadius P p x + η)) →
            |P.real (Metric.closedBall x (nnRadius P p x + η)) -
                P.real (Metric.closedBall x (nnRadius P p x))| ≤ ε →
              |η| < C * ε := hae_supp.and hae
  have hbad_i : ∀ i : Fin (k + 1), μn (good_i i)ᶜ ≤ ENNReal.ofReal (δ / ((k + 1 : ℕ) : ℝ)) := by
    intro i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ E) i
    have mp : MeasurePreserving e μn (P.prod μk) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ P) i
    have hpre_meas : MeasurableSet (e.symm ⁻¹' (good_i i)ᶜ) :=
      (hgood_i_meas i).compl.preimage e.symm.measurable
    rw [← mp.symm.measure_preimage (hgood_i_meas i).compl.nullMeasurableSet,
      Measure.prod_apply hpre_meas]
    have hae_meas : (fun x : E ↦ μk (Prod.mk x ⁻¹' (e.symm ⁻¹' (good_i i)ᶜ))) ≤ᵐ[P]
        fun _ ↦ ENNReal.ofReal (δ / ((k + 1 : ℕ) : ℝ)) := by
      refine hae_comb.mono fun x ⟨hx_supp, hx_a1⟩ ↦ ?_
      let bad_rel : Set (Fin k → E) :=
        {S_loo | (∃ C' ∈ concentricClosedBalls x,
            tildeAlphaN (k + 1) δ ^ 2 + tildeAlphaN (k + 1) δ * √(empSetProb S_loo C') <
              P.real C' - empSetProb S_loo C') ∨
          (∃ C' ∈ concentricClosedBalls x,
            tildeAlphaN (k + 1) δ ^ 2 + tildeAlphaN (k + 1) δ * √(P.real C') <
              empSetProb S_loo C' - P.real C')}
      have hsub_rel : Prod.mk x ⁻¹' (e.symm ⁻¹' (good_i i)ᶜ) ⊆ bad_rel := by
        intro S_loo hS_loo
        by_contra hnot
        simp only [bad_rel, Set.mem_ofPred_eq, not_or, not_exists, not_and] at hnot
        simp only [Set.mem_preimage, Set.mem_compl_iff, good_i, Set.mem_ofPred_eq] at hS_loo
        apply hS_loo
        let X : Fin (k + 1) → E := e.symm (x, S_loo)
        have hXi : X i = x := by
          dsimp [X, e]
          rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            Fin.insertNth_apply_same]
        have hXloo : X ∘ i.succAbove = S_loo := by
          funext j
          dsimp [X, e]
          rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            Fin.insertNth_apply_succAbove]
        have hX_const : |empDtm X m q (X i) - distanceToMeasure P m q (X i)| ≤ B := by
          rw [empDtm_def]
          refine abs_distanceToMeasure_sub_le_of_const hm0 hm1 hq (X i) fun p hp ↦ ?_
          have hp_ioc : p ∈ Set.Ioc (0 : ℝ) m := ⟨hp.1, hp.2.le⟩
          have hrate := tildeAlphaN_rate_le_alphaN hn hδ0 hδ1 hp.2.le
          have hεp_lt : tildeAlphaN (k + 1) δ ^ 2 + tildeAlphaN (k + 1) δ * √p +
              1 / ((k + 1 : ℕ) : ℝ) < ε₀ := by
            have hε_lt' : alphaN (k + 1) δ ^ 2 + alphaN (k + 1) δ * √m < ε₀ := by
              simpa [Nat.succ_eq_add_one] using hε_lt
            linarith
          have hrad := abs_empNnRadius_sub_nnRadius_sample_support_le hk X i hp.1
            (hp.2.trans hm1) hC hα_pos hεp_lt (hXi ▸ hx_supp)
            (hXi ▸ (hx_a1 p hp_ioc).1) (hXi ▸ (hx_a1 p hp_ioc).2)
            (by simpa only [hXi, hXloo] using hnot.1)
            (by simpa only [hXi, hXloo] using hnot.2)
          rw [← empNnRadius_def]
          have hbound : C * (tildeAlphaN (k + 1) δ ^ 2 + tildeAlphaN (k + 1) δ * √p +
              1 / ((k + 1 : ℕ) : ℝ)) ≤ B := by
            have hrate' : tildeAlphaN (k + 1) δ ^ 2 + tildeAlphaN (k + 1) δ * √p +
                1 / ((k + 1 : ℕ) : ℝ) ≤ alphaN (k + 1) δ ^ 2 + alphaN (k + 1) δ * √m := by
              simpa [Nat.succ_eq_add_one] using hrate
            have hmul := mul_le_mul_of_nonneg_left hrate' hC.le
            have hB_eq : C * (alphaN (k + 1) δ ^ 2 + alphaN (k + 1) δ * √m) = B := by
              dsimp [B]
              ring
            exact hmul.trans_eq hB_eq
          exact hrad.trans hbound
        exact hX_const
      have hrel := measureReal_relative_concentricClosedBalls_gt_le P x hk hα_pos h5
      have hle_real : μk.real bad_rel ≤ δ / ((k + 1 : ℕ) : ℝ) := hrel.trans htail
      have hle_enn : μk bad_rel ≤ ENNReal.ofReal (δ / ((k + 1 : ℕ) : ℝ)) :=
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μk _) (by positivity)).mpr hle_real
      exact (measure_mono hsub_rel).trans hle_enn
    calc ∫⁻ x, μk (Prod.mk x ⁻¹' (e.symm ⁻¹' (good_i i)ᶜ)) ∂P
        ≤ ∫⁻ _ : E, ENNReal.ofReal (δ / ((k + 1 : ℕ) : ℝ)) ∂P := lintegral_mono_ae hae_meas
      _ = ENNReal.ofReal (δ / ((k + 1 : ℕ) : ℝ)) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hcompl_eq : goodᶜ = ⋃ i : Fin (k + 1), (good_i i)ᶜ := by
    ext X
    simp [good]
  have hbad_total : μn goodᶜ ≤ ENNReal.ofReal δ := by
    rw [hcompl_eq]
    calc μn (⋃ i : Fin (k + 1), (good_i i)ᶜ)
        ≤ ∑' i : Fin (k + 1), μn (good_i i)ᶜ := measure_iUnion_le _
      _ = ∑ i : Fin (k + 1), μn (good_i i)ᶜ := tsum_fintype _
      _ ≤ ∑ _i : Fin (k + 1), ENNReal.ofReal (δ / ((k + 1 : ℕ) : ℝ)) :=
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
      {X : Fin (k + 1) → EuclideanSpace ℝ (Fin d) | ∀ i : Fin (k + 1),
        |empDtm X m q (X i) - distanceToMeasure P m q (X i)| ≤
          C * alphaN (k + 1) δ * (alphaN (k + 1) δ + √m)} := by
    ext X
    simp only [good, good_i, B, Set.mem_ofPred_eq]
    exact Iff.rfl
  simpa only [μn, hset_eq, Nat.succ_eq_add_one] using hgood_ge

/-- Specialization of `probReal_sample_dtm_bound` under global `AssumptionA1Uniform`. -/
theorem probReal_sample_dtm_bound_of_uniform {d n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {m C ε₀ δ : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (ha1 : AssumptionA1Uniform P m C ε₀)
    (hε_lt : alphaN n δ ^ 2 + alphaN n δ * √m < ε₀) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → EuclideanSpace ℝ (Fin d) | ∀ i : Fin n,
        |empDtm X m q (X i) - distanceToMeasure P m q (X i)| ≤
          C * alphaN n δ * (alphaN n δ + √m)} :=
  probReal_sample_dtm_bound hn P hm0 hm1 hδ0 hδ1 hq ha1.to_ae hε_lt

end SampleDtmBounds

/-! ### 5. Integral-Rate Remark -/

section RemarkComparison

/-- Integral-rate comparison: for `0 < m`, `0 ≤ C`, `0 ≤ β`, and `1 ≤ q < ⊤`, the normalized
integral `m⁻¹ * ∫ p in Set.Ioo 0 m, (C * β * (β + √p)) ^ q.toReal` is sandwiched between
`(1 / 2) * (C * β * (β + √(m / 2))) ^ q.toReal` and `(C * β * (β + √m)) ^ q.toReal`, showing
that explicit evaluation of the integral does not yield a better asymptotic rate than
`(C * β * (β + √m))`. -/
theorem dtm_rate_integral_comparison {m C β : ℝ} (hm : 0 < m) (hC : 0 ≤ C) (hβ : 0 ≤ β)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqtop : q ≠ ⊤) :
    (1 / 2 : ℝ) * (C * β * (β + √(m / 2))) ^ q.toReal ≤
        m⁻¹ * ∫ p in Set.Ioo (0 : ℝ) m, (C * β * (β + √p)) ^ q.toReal ∧
      m⁻¹ * ∫ p in Set.Ioo (0 : ℝ) m, (C * β * (β + √p)) ^ q.toReal ≤
        (C * β * (β + √m)) ^ q.toReal := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqtop
  let f : ℝ → ℝ := fun p ↦ (C * β * (β + √p)) ^ q.toReal
  have hf_nn : ∀ p : ℝ, 0 ≤ f p := fun p ↦
    Real.rpow_nonneg (mul_nonneg (mul_nonneg hC hβ) (add_nonneg hβ (Real.sqrt_nonneg p))) _
  have hf_mono : ∀ {p₁ p₂ : ℝ}, p₁ ≤ p₂ → f p₁ ≤ f p₂ := fun hle ↦ by
    refine Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg hC hβ) (add_nonneg hβ (Real.sqrt_nonneg _))) ?_ hq_pos.le
    gcongr
  have hf_meas : Measurable f :=
    ((continuous_const.add continuous_sqrt).const_mul _).measurable.pow_const q.toReal
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) m)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hint_Ioo : IntegrableOn f (Set.Ioo (0 : ℝ) m) volume := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable (f m)
      ((ae_restrict_mem measurableSet_Ioo).mono fun p hp ↦ ?_)
    rw [Real.norm_of_nonneg (hf_nn p)]
    exact hf_mono hp.2.le
  have h_lower : (1 / 2 : ℝ) * f (m / 2) ≤ m⁻¹ * ∫ p in Set.Ioo (0 : ℝ) m, f p := by
    have hsub : Set.Ioo (m / 2) m ⊆ Set.Ioo (0 : ℝ) m :=
      Set.Ioo_subset_Ioo (by linarith) le_rfl
    have hint_half : IntegrableOn f (Set.Ioo (m / 2) m) volume := hint_Ioo.mono_set hsub
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ f (m / 2)) (Set.Ioo (m / 2) m) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have h1 : (m / 2) * f (m / 2) ≤ ∫ p in Set.Ioo (m / 2) m, f p := by
      have hvol : volume.real (Set.Ioo (m / 2) m) = m / 2 := by
        rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
        ring
      calc (m / 2) * f (m / 2)
          = ∫ _ in Set.Ioo (m / 2) m, f (m / 2) ∂volume := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, hvol]
        _ ≤ ∫ p in Set.Ioo (m / 2) m, f p :=
            MeasureTheory.setIntegral_mono_on hconst_int hint_half measurableSet_Ioo
              fun p hp ↦ hf_mono hp.1.le
    have h2 : ∫ p in Set.Ioo (m / 2) m, f p ≤ ∫ p in Set.Ioo (0 : ℝ) m, f p :=
      MeasureTheory.setIntegral_mono_set hint_Ioo
        (Filter.Eventually.of_forall fun p ↦ hf_nn p) hsub.eventuallySubset
    have h3 : (m / 2) * f (m / 2) ≤ ∫ p in Set.Ioo (0 : ℝ) m, f p := h1.trans h2
    calc (1 / 2 : ℝ) * f (m / 2)
        = m⁻¹ * ((m / 2) * f (m / 2)) := by field_simp [hm.ne']
      _ ≤ m⁻¹ * ∫ p in Set.Ioo (0 : ℝ) m, f p :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hm.le)
  have h_upper : m⁻¹ * ∫ p in Set.Ioo (0 : ℝ) m, f p ≤ f m := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ f m) (Set.Ioo (0 : ℝ) m) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have h1 : ∫ p in Set.Ioo (0 : ℝ) m, f p ≤ m * f m := by
      have hvol : volume.real (Set.Ioo (0 : ℝ) m) = m := by
        rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hm.le]
      calc ∫ p in Set.Ioo (0 : ℝ) m, f p
          ≤ ∫ _ in Set.Ioo (0 : ℝ) m, f m ∂volume :=
            MeasureTheory.setIntegral_mono_on hint_Ioo hconst_int measurableSet_Ioo
              fun p hp ↦ hf_mono hp.2.le
        _ = m * f m := by rw [MeasureTheory.setIntegral_const, smul_eq_mul, hvol]
    calc m⁻¹ * ∫ p in Set.Ioo (0 : ℝ) m, f p
        ≤ m⁻¹ * (m * f m) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm.le)
      _ = f m := by field_simp [hm.ne']
  exact ⟨h_lower, h_upper⟩

end RemarkComparison

end Papers.arxiv_1907_03813

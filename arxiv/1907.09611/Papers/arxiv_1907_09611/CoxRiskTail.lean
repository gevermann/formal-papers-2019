module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_1907_09611.CoxRiskSet

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.IdentDistrib

/-!
# Cox survival tail bounds, population log-risk regularity, and empirical rank-tail estimates

This module establishes the survival-time cumulative distribution identities, logarithmic survival
integrability, population Cox log-risk sandwich bounds, measurability, and compact-interval
continuity, and the deterministic order-statistic rank-sum tail estimate supporting almost sure
pointwise Cox risk-set convergence (`lemma:cox-pointwise`) in Jeffrey W. Miller, *Asymptotic
normality, concentration, and coverage of generalized posteriors* (`arXiv:1907.09611`, v2).

## Main declarations
* `measure_singleton_eq_zero_of_continuous_cdf`, `measure_Ici_eq_one_sub_cdf`,
  `measure_Ioi_eq_one_sub_cdf`: atomlessness and survival-probability formulas $P(Y \ge y) =
  P(Y > y) = 1 - F(y)$ under a continuous survival c.d.f. $F$.
* `integrable_neg_log_one_sub_cdf`, `ae_one_sub_cdf_pos`: integrability of $-\log(1 - F(Y))$ and
  almost sure positivity $1 - F(Y) > 0$.
* `integrable_ite_le_exp_inner`, `exp_neg_mul_one_sub_cdf_le_integral_ite_exp`,
  `coxPopulationLogRisk_bounds`, `measurable_coxPopulationLogRisk`,
  `continuousOn_coxPopulationLogRisk_Icc`: integrability, lower/upper sandwich bounds,
  measurability, and continuity of $y \mapsto h_y(\theta)$ on $[0, c]$ when $F(c) < 1$.
* `abs_coxEmpiricalLogRisk_tail_sum_le`, `ae_pairwise_ne_of_indep_continuous_cdf`: deterministic
  order-statistic bound on the empirical Cox risk-set tail sum for $Y_i > c$ under distinct
  event/censoring times (`equation:cox-third`), and almost sure pairwise distinctness for i.i.d.
  observations with continuous c.d.f.

## Source correspondence
* `lemma:cox-pointwise`, `equation:cox-third` (`arXiv:1907.09611v2`) —
  `integrable_neg_log_one_sub_cdf`, `coxPopulationLogRisk_bounds`,
  `continuousOn_coxPopulationLogRisk_Icc`, `abs_coxEmpiricalLogRisk_tail_sum_le`,
  `ae_pairwise_ne_of_indep_continuous_cdf`.

## Formalization Notes
None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_1907_09611

section CoxRiskTail

/-- Under a continuous c.d.f. for $Y$, every singleton $\{y\}$ has pushforward measure zero. -/
theorem measure_singleton_eq_zero_of_continuous_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) (y : ℝ) :
    (P.map Y) {y} = 0 := by
  rw [← ProbabilityTheory.measure_cdf (μ := P.map Y), StieltjesFunction.measure_singleton,
    (hF.continuousAt.continuousWithinAt (s := Set.Iic y)).leftLim_eq, sub_self, ENNReal.ofReal_zero]

/-- Under a continuous c.d.f. $F$ for $Y$, the closed survival tail $P(Y \ge y)$ equals
$1 - F(y)$. -/
theorem measure_Ici_eq_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) (y : ℝ) :
    (P.map Y).real (Set.Ici y) = 1 - ProbabilityTheory.cdf (P.map Y) y := by
  conv_lhs => rw [Measure.real, ← ProbabilityTheory.measure_cdf (μ := P.map Y)]
  rw [(ProbabilityTheory.cdf (P.map Y)).measure_Ici (ProbabilityTheory.tendsto_cdf_atTop (P.map Y)),
    (hF.continuousAt.continuousWithinAt (s := Set.Iic y)).leftLim_eq,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one (P.map Y) y))]

/-- For any real random variable $Y$, the strict survival tail $P(Y > y)$ equals $1 - F(y)$. -/
theorem measure_Ioi_eq_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (y : ℝ) :
    (P.map Y).real (Set.Ioi y) = 1 - ProbabilityTheory.cdf (P.map Y) y := by
  conv_lhs => rw [Measure.real, ← ProbabilityTheory.measure_cdf (μ := P.map Y)]
  rw [(ProbabilityTheory.cdf (P.map Y)).measure_Ioi (ProbabilityTheory.tendsto_cdf_atTop (P.map Y)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one (P.map Y) y))]

private lemma measure_one_sub_cdf_lt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) {r : ℝ} (hr : 0 < r) :
    P {ω | 1 - ProbabilityTheory.cdf (P.map Y) (Y ω) < r} ≤ ENNReal.ofReal r := by
  let F := ProbabilityTheory.cdf (P.map Y)
  rcases le_or_gt 1 r with hr1 | hr1
  · exact (measure_mono (Set.subset_univ _)).trans (by simp [ENNReal.one_le_ofReal.mpr hr1])
  set S : Set ℝ := {y | 1 - r < F y}
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy⟩ := (ProbabilityTheory.tendsto_cdf_atTop (P.map Y) |>.eventually
      (Ioi_mem_nhds (sub_lt_self 1 hr))).exists
    exact ⟨y, hy⟩
  have hS_bdd : BddBelow S := by
    obtain ⟨y₀, hy₀⟩ := (ProbabilityTheory.tendsto_cdf_atBot (P.map Y) |>.eventually
      (Iio_mem_nhds (sub_pos.mpr hr1))).exists
    refine ⟨y₀, fun y hy ↦ le_of_not_gt fun hlt ↦ ?_⟩
    have := ProbabilityTheory.monotone_cdf (P.map Y) (le_of_lt hlt)
    linarith [show 1 - r < F y from hy, show F y₀ < 1 - r from hy₀]
  set q : ℝ := sInf S
  have hFq_ge : 1 - r ≤ F q := by
    have hmem : q ∈ closure S := csInf_mem_closure hS_ne hS_bdd
    have hcl : IsClosed {y | 1 - r ≤ F y} := isClosed_le continuous_const hF
    have hsub_cl : S ⊆ {y | 1 - r ≤ F y} := fun _ hy ↦ le_of_lt (show 1 - r < F _ from hy)
    exact (hcl.closure_subset_iff.mpr hsub_cl) hmem
  have hsub : {ω | 1 - F (Y ω) < r} ⊆ Y ⁻¹' Set.Ici q := fun ω hω ↦
    csInf_le hS_bdd (show 1 - r < F (Y ω) by linarith [show 1 - F (Y ω) < r from hω])
  calc P {ω | 1 - F (Y ω) < r}
      ≤ P (Y ⁻¹' Set.Ici q) := measure_mono hsub
    _ = (P.map Y) (Set.Ici q) := (Measure.map_apply_of_aemeasurable hY measurableSet_Ici).symm
    _ = ENNReal.ofReal (1 - F q) := by
        conv_lhs => rw [← ProbabilityTheory.measure_cdf (μ := P.map Y)]
        rw [(ProbabilityTheory.cdf (P.map Y)).measure_Ici
            (ProbabilityTheory.tendsto_cdf_atTop (P.map Y)),
          (hF.continuousAt.continuousWithinAt (s := Set.Iic q)).leftLim_eq]
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith)

/-- When the c.d.f. $F$ of $Y$ is continuous on $\mathbb{R}$, $-\log(1 - F(Y))$ is $P$-integrable.
-/
theorem integrable_neg_log_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) :
    Integrable (fun ω ↦ -Real.log (1 - ProbabilityTheory.cdf (P.map Y) (Y ω))) P := by
  let F := ProbabilityTheory.cdf (P.map Y)
  have hmeas : AEMeasurable (fun ω ↦ -Real.log (1 - F (Y ω))) P :=
    (Real.measurable_log.comp (continuous_const.sub hF).measurable).neg.comp_aemeasurable hY
  have hnn : 0 ≤ᵐ[P] fun ω ↦ -Real.log (1 - F (Y ω)) := ae_of_all _ fun ω ↦ by
    have h1 := ProbabilityTheory.cdf_le_one (P.map Y) (Y ω)
    rcases eq_or_lt_of_le h1 with hF1 | hF1
    · simp [F, hF1]
    · exact neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr h1)
        (by linarith [ProbabilityTheory.cdf_nonneg (P.map Y) (Y ω)]))
  have hlt_top : ∫⁻ ω, ENNReal.ofReal (-Real.log (1 - F (Y ω))) ∂P < ⊤ := by
    rw [lintegral_eq_lintegral_meas_lt P hnn hmeas]
    have hmono : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < -Real.log (1 - F (Y ω))} ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) := by
      refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t ht ↦ ?_)
      have hsub : {ω | t < -Real.log (1 - F (Y ω))} ⊆ {ω | 1 - F (Y ω) < Real.exp (-t)} := by
        intro ω hω
        have hlt : Real.log (1 - F (Y ω)) < -t := by
          linarith [show t < -Real.log (1 - F (Y ω)) from hω]
        have hpos : 0 < 1 - F (Y ω) := by
          by_contra hle
          have h0 : 1 - F (Y ω) = 0 := le_antisymm (not_lt.mp hle)
            (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one (P.map Y) (Y ω)))
          rw [h0, Real.log_zero] at hlt
          linarith [show (0 : ℝ) < t from ht]
        exact (Real.log_lt_iff_lt_exp hpos).mp hlt
      exact (measure_mono hsub).trans (measure_one_sub_cdf_lt_le hY hF (Real.exp_pos (-t)))
    have hexp_lt : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) < ⊤ := by
      have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) volume := by
        simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ le_of_lt (Real.exp_pos _))]
      exact ENNReal.ofReal_lt_top
    exact hmono.trans_lt hexp_lt
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine (lintegral_congr_ae (hnn.mono fun ω hω ↦ ?_)).trans_lt hlt_top
  rw [← ofReal_norm, Real.norm_of_nonneg hω]

/-- Under a continuous c.d.f. $F$ for $Y$, $1 - F(Y(\omega)) > 0$ holds $P$-almost surely. -/
theorem ae_one_sub_cdf_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) :
    ∀ᵐ ω ∂P, 0 < 1 - ProbabilityTheory.cdf (P.map Y) (Y ω) := by
  let F := ProbabilityTheory.cdf (P.map Y)
  have h0 : P {ω | 1 - F (Y ω) ≤ 0} = 0 := by
    refine le_antisymm ?_ (zero_le)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact le_top
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    calc P {ω | 1 - F (Y ω) ≤ 0}
        ≤ P {ω | 1 - F (Y ω) < ε.toReal} :=
          measure_mono fun ω hω ↦ (show 1 - F (Y ω) ≤ 0 from hω).trans_lt hεr
      _ ≤ ENNReal.ofReal ε.toReal := measure_one_sub_cdf_lt_le hY hF hεr
      _ = ε := ENNReal.ofReal_toReal hε_top
  rw [ae_iff]
  simpa only [not_lt] using h0

/-- Under bounded covariates $\|X(\omega)\| \le m$, the risk-set integrand
$\omega \mapsto \exp\langle \theta, X(\omega)\rangle \mathbf{1}_{Y(\omega) \ge y}$ is integrable
under any finite measure $P$. -/
theorem integrable_ite_le_exp_inner {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    {m : ℝ} (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (θ : EuclideanSpace ℝ (Fin D)) (y : ℝ) :
    Integrable (fun ω ↦ if y ≤ Y ω then Real.exp ⟪θ, X ω⟫_ℝ else 0) P := by
  have hY_ind : AEStronglyMeasurable (fun ω ↦ if y ≤ Y ω then (1 : ℝ) else 0) P :=
    (((measurable_const (a := (1 : ℝ))).indicator (measurableSet_Ici (a := y))).comp_aemeasurable
      hY_meas).aestronglyMeasurable.congr (ae_of_all _ fun ω ↦ by
        simp [Set.indicator_apply, Set.mem_Ici])
  have hX_exp : AEStronglyMeasurable (fun ω ↦ Real.exp ⟪θ, X ω⟫_ℝ) P :=
    ((Real.continuous_exp.comp (continuous_inner.comp
      (continuous_const.prodMk continuous_id))).measurable.comp_aemeasurable
      hX_meas).aestronglyMeasurable
  have hsm : AEStronglyMeasurable (fun ω ↦ if y ≤ Y ω then Real.exp ⟪θ, X ω⟫_ℝ else 0) P :=
    (hX_exp.mul hY_ind).congr (ae_of_all _ fun ω ↦ by
      simp only [Pi.mul_apply]; split_ifs <;> simp)
  refine (integrable_const (Real.exp (m * ‖θ‖))).mono' hsm (ae_of_all _ fun ω ↦ ?_)
  split_ifs
  · rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    exact Real.exp_le_exp.mpr ((real_inner_le_norm θ (X ω)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hX_bdd ω) (norm_nonneg θ)))
  · simp [le_of_lt (Real.exp_pos _)]

/-- Lower bound $\exp(-m\|\theta\|)(1 - F(y)) \le \int \exp\langle \theta, X\rangle
\mathbf{1}_{Y \ge y}\,\mathrm{d}P$ under bounded covariates and continuous survival c.d.f. $F$. -/
theorem exp_neg_mul_one_sub_cdf_le_integral_ite_exp {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y)))
    {m : ℝ} (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (θ : EuclideanSpace ℝ (Fin D)) (y : ℝ) :
    Real.exp (-m * ‖θ‖) * (1 - ProbabilityTheory.cdf (P.map Y) y) ≤
      ∫ ω, (if y ≤ Y ω then Real.exp ⟪θ, X ω⟫_ℝ else 0) ∂P := by
  have hset : MeasurableSet (Set.Ici y) := measurableSet_Ici
  have hY_ind : AEStronglyMeasurable (fun ω ↦ if y ≤ Y ω then (1 : ℝ) else 0) P :=
    (((measurable_const (a := (1 : ℝ))).indicator hset).comp_aemeasurable
      hY_meas).aestronglyMeasurable.congr (ae_of_all _ fun ω ↦ by
        simp [Set.indicator_apply, Set.mem_Ici])
  have hint_ind : Integrable (fun ω ↦ if y ≤ Y ω then (1 : ℝ) else 0) P :=
    (integrable_const (1 : ℝ)).mono' hY_ind (ae_of_all _ fun ω ↦ by split_ifs <;> norm_num)
  have hint_main := integrable_ite_le_exp_inner hX_meas hY_meas hX_bdd θ y
  have hint_ind_eq : ∫ ω, (if y ≤ Y ω then (1 : ℝ) else 0) ∂P =
      1 - ProbabilityTheory.cdf (P.map Y) y := by
    have h1 : (fun ω ↦ if y ≤ Y ω then (1 : ℝ) else 0) =
        fun ω ↦ (Set.Ici y).indicator (fun _ ↦ (1 : ℝ)) (Y ω) := by
      ext ω; simp [Set.indicator_apply, Set.mem_Ici]
    rw [h1, ← integral_map hY_meas (aestronglyMeasurable_const.indicator hset),
      integral_indicator hset, setIntegral_const, smul_eq_mul, mul_one,
      measure_Ici_eq_one_sub_cdf hF]
  rw [← hint_ind_eq, ← integral_const_mul]
  refine integral_mono (hint_ind.const_mul _) hint_main fun ω ↦ ?_
  split_ifs
  · rw [mul_one]; apply Real.exp_le_exp.mpr
    have := neg_le_of_abs_le (abs_real_inner_le_norm θ (X ω))
    nlinarith [hX_bdd ω, norm_nonneg θ]
  · simp

/-- Sandwich bounds $-m\|\theta\| + \log(1 - F(y)) \le h_y(\theta) \le m\|\theta\| +
\log(1 - F(y))$ for the population Cox log-risk whenever $1 - F(y) > 0$. -/
theorem coxPopulationLogRisk_bounds {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y)))
    {m : ℝ} (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (θ : EuclideanSpace ℝ (Fin D))
    {y : ℝ} (hy_pos : 0 < 1 - ProbabilityTheory.cdf (P.map Y) y) :
    -m * ‖θ‖ + Real.log (1 - ProbabilityTheory.cdf (P.map Y) y) ≤
        coxPopulationLogRisk P X Y y θ ∧
      coxPopulationLogRisk P X Y y θ ≤
        m * ‖θ‖ + Real.log (1 - ProbabilityTheory.cdf (P.map Y) y) := by
  have hset : MeasurableSet (Set.Ici y) := measurableSet_Ici
  have hY_ind : AEStronglyMeasurable (fun ω ↦ if y ≤ Y ω then (1 : ℝ) else 0) P :=
    (((measurable_const (a := (1 : ℝ))).indicator hset).comp_aemeasurable
      hY_meas).aestronglyMeasurable.congr (ae_of_all _ fun ω ↦ by
        simp [Set.indicator_apply, Set.mem_Ici])
  have hint_ind : Integrable (fun ω ↦ if y ≤ Y ω then (1 : ℝ) else 0) P :=
    (integrable_const (1 : ℝ)).mono' hY_ind (ae_of_all _ fun ω ↦ by split_ifs <;> norm_num)
  have hint_main := integrable_ite_le_exp_inner hX_meas hY_meas hX_bdd θ y
  have hint_ind_eq : ∫ ω, (if y ≤ Y ω then (1 : ℝ) else 0) ∂P =
      1 - ProbabilityTheory.cdf (P.map Y) y := by
    have h1 : (fun ω ↦ if y ≤ Y ω then (1 : ℝ) else 0) =
        fun ω ↦ (Set.Ici y).indicator (fun _ ↦ (1 : ℝ)) (Y ω) := by
      ext ω; simp [Set.indicator_apply, Set.mem_Ici]
    rw [h1, ← integral_map hY_meas (aestronglyMeasurable_const.indicator hset),
      integral_indicator hset, setIntegral_const, smul_eq_mul, mul_one,
      measure_Ici_eq_one_sub_cdf hF]
  have hlo := exp_neg_mul_one_sub_cdf_le_integral_ite_exp hX_meas hY_meas hF hX_bdd θ y
  have hhi : ∫ ω, (if y ≤ Y ω then Real.exp ⟪θ, X ω⟫_ℝ else 0) ∂P ≤
      Real.exp (m * ‖θ‖) * (1 - ProbabilityTheory.cdf (P.map Y) y) := by
    rw [← hint_ind_eq, ← integral_const_mul]
    refine integral_mono hint_main (hint_ind.const_mul _) fun ω ↦ ?_
    split_ifs
    · rw [mul_one]; apply Real.exp_le_exp.mpr
      have := real_inner_le_norm θ (X ω)
      nlinarith [hX_bdd ω, norm_nonneg θ]
    · simp
  have hlo_pos : 0 < Real.exp (-m * ‖θ‖) * (1 - ProbabilityTheory.cdf (P.map Y) y) :=
    mul_pos (Real.exp_pos _) hy_pos
  have hint_pos : 0 < ∫ ω, (if y ≤ Y ω then Real.exp ⟪θ, X ω⟫_ℝ else 0) ∂P :=
    hlo_pos.trans_le hlo
  rw [coxPopulationLogRisk_apply]
  refine ⟨?_, ?_⟩
  · calc -m * ‖θ‖ + Real.log (1 - ProbabilityTheory.cdf (P.map Y) y)
        = Real.log (Real.exp (-m * ‖θ‖) * (1 - ProbabilityTheory.cdf (P.map Y) y)) := by
          rw [Real.log_mul (Real.exp_pos _).ne' hy_pos.ne', Real.log_exp]
      _ ≤ Real.log (∫ ω, (if y ≤ Y ω then Real.exp ⟪θ, X ω⟫_ℝ else 0) ∂P) :=
          Real.log_le_log hlo_pos hlo
  · calc Real.log (∫ ω, (if y ≤ Y ω then Real.exp ⟪θ, X ω⟫_ℝ else 0) ∂P)
        ≤ Real.log (Real.exp (m * ‖θ‖) * (1 - ProbabilityTheory.cdf (P.map Y) y)) :=
          Real.log_le_log hint_pos hhi
      _ = m * ‖θ‖ + Real.log (1 - ProbabilityTheory.cdf (P.map Y) y) := by
          rw [Real.log_mul (Real.exp_pos _).ne' hy_pos.ne', Real.log_exp]

/-- For fixed $\theta \in \mathbb{R}^D$, the population Cox log-risk $y \mapsto h_y(\theta)$ is
Borel measurable on $\mathbb{R}$. -/
theorem measurable_coxPopulationLogRisk {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    {m : ℝ} (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (θ : EuclideanSpace ℝ (Fin D)) :
    Measurable (fun y ↦ coxPopulationLogRisk P X Y y θ) := by
  have hanti : Antitone (fun y ↦ ∫ ω, (if y ≤ Y ω then Real.exp ⟪θ, X ω⟫_ℝ else 0) ∂P) := by
    intro y₁ y₂ hy
    exact integral_mono (integrable_ite_le_exp_inner hX_meas hY_meas hX_bdd θ y₂)
      (integrable_ite_le_exp_inner hX_meas hY_meas hX_bdd θ y₁) fun ω ↦ by
        split_ifs with h2 h1
        · exact le_rfl
        · exact absurd (hy.trans h2) h1
        · exact le_of_lt (Real.exp_pos _)
        · exact le_rfl
  have heq : (fun y ↦ coxPopulationLogRisk P X Y y θ) =
      Real.log ∘ fun y ↦ ∫ ω, (if y ≤ Y ω then Real.exp ⟪θ, X ω⟫_ℝ else 0) ∂P :=
    funext fun y ↦ coxPopulationLogRisk_apply P X Y y θ
  rw [heq]
  exact Real.measurable_log.comp hanti.measurable

/-- Continuity of the population Cox log-risk $y \mapsto h_y(\theta)$ on $[0, c]$ whenever $F$ is
continuous and $F(c) < 1$. -/
theorem continuousOn_coxPopulationLogRisk_Icc {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) {m : ℝ} (hX_bdd : ∀ ω, ‖X ω‖ ≤ m)
    (θ : EuclideanSpace ℝ (Fin D)) {c : ℝ} (hc : ProbabilityTheory.cdf (P.map Y) c < 1) :
    ContinuousOn (fun y ↦ coxPopulationLogRisk P X Y y θ) (Set.Icc 0 c) := by
  let g : ℝ → ℝ := fun y ↦ ∫ ω, (if y ≤ Y ω then Real.exp ⟪θ, X ω⟫_ℝ else 0) ∂P
  have hg_pos : ∀ y ∈ Set.Icc 0 c, 0 < g y := fun y hy ↦ by
    have hFy : ProbabilityTheory.cdf (P.map Y) y < 1 :=
      (ProbabilityTheory.monotone_cdf (P.map Y) hy.2).trans_lt hc
    exact (mul_pos (Real.exp_pos _) (sub_pos.mpr hFy)).trans_le
      (exp_neg_mul_one_sub_cdf_le_integral_ite_exp hX_meas hY_meas hF hX_bdd θ y)
  have hg_cont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
    refine continuousAt_of_dominated (bound := fun _ ↦ Real.exp (m * ‖θ‖)) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun y ↦
        (integrable_ite_le_exp_inner hX_meas hY_meas hX_bdd θ y).aestronglyMeasurable
    · refine Eventually.of_forall fun y ↦ ae_of_all _ fun ω ↦ ?_
      split_ifs
      · rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
        exact Real.exp_le_exp.mpr ((real_inner_le_norm θ (X ω)).trans
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hX_bdd ω) (norm_nonneg θ)))
      · simp [le_of_lt (Real.exp_pos _)]
    · have hae : ∀ᵐ ω ∂P, Y ω ≠ y₀ := by
        rw [ae_iff]
        have h0 := measure_singleton_eq_zero_of_continuous_cdf hF y₀
        rw [Measure.map_apply_of_aemeasurable hY_meas (measurableSet_singleton y₀)] at h0
        have hset_eq : {ω | ¬Y ω ≠ y₀} = Y ⁻¹' {y₀} := by ext ω; simp
        rwa [hset_eq]
      filter_upwards [hae] with ω hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine (continuousAt_const (y := (0 : ℝ))).congr
          (Filter.eventually_of_mem (Ioi_mem_nhds hlt) fun y hy ↦ ?_)
        simp [not_le.mpr (show Y ω < y from hy)]
      · refine (continuousAt_const (y := Real.exp ⟪θ, X ω⟫_ℝ)).congr
          (Filter.eventually_of_mem (Iio_mem_nhds hgt) fun y hy ↦ ?_)
        simp [le_of_lt (show y < Y ω from hy)]
  have heq : (fun y ↦ coxPopulationLogRisk P X Y y θ) = Real.log ∘ g :=
    funext fun y ↦ coxPopulationLogRisk_apply P X Y y θ
  rw [heq]
  intro y hy
  exact ((Real.continuousAt_log (hg_pos y hy).ne').comp hg_cont.continuousAt).continuousWithinAt

private lemma sum_neg_log_div_le (n K : ℕ) (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (-Real.log (((k + 1 : ℕ) : ℝ) / n)) ≤
      -((K : ℝ) / n) * Real.log ((K : ℝ) / n) + (K : ℝ) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases Nat.eq_zero_or_pos K with rfl | _
  · simp
  have hstep : ∀ k : ℕ,
      -Real.log (((k + 1 : ℕ) : ℝ) / n) ≤
        ((k + 1 : ℕ) : ℝ) * (-Real.log (((k + 1 : ℕ) : ℝ) / n) + 1) -
          (k : ℝ) * (-Real.log ((k : ℝ) / n) + 1) := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, Nat.cast_one, one_mul]
      linarith
    · have ha : (0 : ℝ) < (k : ℝ) / n := div_pos (Nat.cast_pos.mpr hk_pos) hn_pos
      have hb : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / n := div_pos (by positivity) hn_pos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
      rw [Real.log_div hb.ne' ha.ne'] at hlog
      have hrat : (((k + 1 : ℕ) : ℝ) / n) / ((k : ℝ) / n) = ((k : ℝ) + 1) / k := by
        push_cast; field_simp [hn_pos.ne', (Nat.cast_pos.mpr hk_pos).ne']
      rw [hrat] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
      have hcancel : (k : ℝ) * (((k : ℝ) + 1) / k - 1) = 1 := by
        field_simp [(Nat.cast_pos.mpr hk_pos).ne']; ring
      rw [hcancel] at hmul
      have halg : ((k + 1 : ℕ) : ℝ) * (-Real.log (((k + 1 : ℕ) : ℝ) / n) + 1) -
          (k : ℝ) * (-Real.log ((k : ℝ) / n) + 1) =
          -Real.log (((k + 1 : ℕ) : ℝ) / n) -
            (k : ℝ) * (Real.log (((k + 1 : ℕ) : ℝ) / n) - Real.log ((k : ℝ) / n)) + 1 := by
        push_cast; ring
      linarith
  have hsum : ∑ k ∈ Finset.range K, (-Real.log (((k + 1 : ℕ) : ℝ) / n)) ≤
      (K : ℝ) * (-Real.log ((K : ℝ) / n) + 1) := by
    calc ∑ k ∈ Finset.range K, (-Real.log (((k + 1 : ℕ) : ℝ) / n))
        ≤ ∑ k ∈ Finset.range K,
            (((k + 1 : ℕ) : ℝ) * (-Real.log (((k + 1 : ℕ) : ℝ) / n) + 1) -
              (k : ℝ) * (-Real.log ((k : ℝ) / n) + 1)) := Finset.sum_le_sum fun k _ ↦ hstep k
      _ = (K : ℝ) * (-Real.log ((K : ℝ) / n) + 1) - 0 * (-Real.log ((0 : ℝ) / n) + 1) := by
          simpa using Finset.sum_range_sub
            (fun k : ℕ ↦ (k : ℝ) * (-Real.log ((k : ℝ) / n) + 1)) K
      _ = (K : ℝ) * (-Real.log ((K : ℝ) / n) + 1) := by ring
  calc (n : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (-Real.log (((k + 1 : ℕ) : ℝ) / n))
      ≤ (n : ℝ)⁻¹ * ((K : ℝ) * (-Real.log ((K : ℝ) / n) + 1)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hn_pos))
    _ = -((K : ℝ) / n) * Real.log ((K : ℝ) / n) + (K : ℝ) / n := by ring

private lemma sum_neg_log_riskCard_eq_sum_range {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (hinj : ∀ i < n, ∀ j < n, i ≠ j → Y i ω ≠ Y j ω) (c : ℝ) :
    let S := (Finset.range n).filter (fun i ↦ c < Y i ω)
    ∑ i ∈ S, (-Real.log ((((Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω)).card : ℝ) / n)) =
      ∑ k ∈ Finset.range S.card, (-Real.log (((k + 1 : ℕ) : ℝ) / n)) := by
  intro S
  set K := S.card
  set T : Finset ℝ := S.image (fun i ↦ Y i ω)
  have hY_injOn : Set.InjOn (fun i ↦ Y i ω) (S : Set ℕ) := fun i hi j hj hEq ↦ by
    by_contra hne
    exact hinj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hne hEq
  have hT_card : T.card = K := Finset.card_image_of_injOn hY_injOn
  have hcard_rank : ∀ i ∈ S,
      ((Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω)).card =
        (T.filter (fun y ↦ Y i ω ≤ y)).card := fun i hi ↦ by
    have hsub : (Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω) =
        S.filter (fun j ↦ Y i ω ≤ Y j ω) := by
      ext j; simp only [Finset.mem_filter, S]
      exact ⟨fun ⟨hjr, hij⟩ ↦ ⟨⟨hjr, (Finset.mem_filter.mp hi).2.trans_le hij⟩, hij⟩,
        fun ⟨⟨hjr, _⟩, hij⟩ ↦ ⟨hjr, hij⟩⟩
    rw [hsub]
    have himg : (S.filter (fun j ↦ Y i ω ≤ Y j ω)).image (fun j ↦ Y j ω) =
        T.filter (fun y ↦ Y i ω ≤ y) := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, T]
      constructor
      · rintro ⟨j, ⟨hjS, hij⟩, rfl⟩; exact ⟨⟨j, hjS, rfl⟩, hij⟩
      · rintro ⟨⟨j, hjS, rfl⟩, hij⟩; exact ⟨j, ⟨hjS, hij⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injOn (hY_injOn.mono (Finset.filter_subset _ _))]
  let gT : ℝ → ℝ := fun y ↦ -Real.log (((T.filter (fun z ↦ y ≤ z)).card : ℝ) / n)
  calc ∑ i ∈ S, (-Real.log ((((Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω)).card : ℝ) / n))
      = ∑ i ∈ S, gT (Y i ω) := Finset.sum_congr rfl fun i hi ↦ by
        dsimp only [gT]; rw [hcard_rank i hi]
    _ = ∑ y ∈ T, gT y := (Finset.sum_image (f := gT) (fun a ha b hb h ↦ hY_injOn ha hb h)).symm
    _ = ∑ y ∈ Finset.image (T.orderEmbOfFin hT_card) Finset.univ, gT y := by
        rw [Finset.image_orderEmbOfFin_univ T hT_card]
    _ = ∑ r : Fin K, gT (T.orderEmbOfFin hT_card r) := by
        rw [Finset.sum_image (f := gT) (fun a _ b _ h ↦ (T.orderEmbOfFin hT_card).injective h)]
    _ = ∑ r : Fin K, (-Real.log ((((K - r.1 : ℕ) : ℝ)) / n)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [gT]
        have hflt : (T.filter (fun z ↦ T.orderEmbOfFin hT_card r ≤ z)).card = K - r.1 := by
          have hbi : Finset.image (T.orderEmbOfFin hT_card)
              (Finset.univ.filter (fun q : Fin K ↦ r ≤ q)) =
              T.filter (fun z ↦ T.orderEmbOfFin hT_card r ≤ z) := by
            ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨q, hrq, rfl⟩
              exact ⟨Finset.orderEmbOfFin_mem T hT_card q, (T.orderEmbOfFin hT_card).monotone hrq⟩
            · rintro ⟨hzT, hrz⟩
              have hz' : z ∈ Finset.image (T.orderEmbOfFin hT_card) Finset.univ := by
                rwa [Finset.image_orderEmbOfFin_univ]
              obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz'
              exact ⟨q, (T.orderEmbOfFin hT_card).le_iff_le.mp hrz, rfl⟩
          rw [← hbi, Finset.card_image_of_injective _ (T.orderEmbOfFin hT_card).injective]
          have hcard : (Finset.univ.filter (fun q : Fin K ↦ r ≤ q)).card =
              (Finset.Ico r.1 K).card := by
            refine Finset.card_bij (fun q _ ↦ q.1) (fun q hq ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
              (fun m hm ↦ ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
              exact Finset.mem_Ico.mpr ⟨hq, q.2⟩
            · obtain ⟨hrm, hmK⟩ := Finset.mem_Ico.mp hm
              exact ⟨⟨m, hmK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩, rfl⟩
          rw [hcard, Nat.card_Ico]
        rw [hflt]
    _ = ∑ r : Fin K, (-Real.log ((((Fin.rev r).1 + 1 : ℕ) : ℝ) / n)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Fin.val_rev]
        have hnat : K - r.1 = K - (r.1 + 1) + 1 := by omega
        rw [hnat]
    _ = ∑ r : Fin K, (-Real.log (((r.1 + 1 : ℕ) : ℝ) / n)) :=
        Equiv.sum_comp (Equiv.ofBijective (fun r : Fin K ↦ Fin.rev r)
          ⟨Fin.rev_injective, Fin.rev_surjective⟩)
          (fun r : Fin K ↦ -Real.log (((r.1 + 1 : ℕ) : ℝ) / n))
    _ = ∑ k ∈ Finset.range K, (-Real.log (((k + 1 : ℕ) : ℝ) / n)) :=
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ -Real.log (((k + 1 : ℕ) : ℝ) / n)) K

/-- Deterministic order-statistic bound on the empirical Cox risk-set tail sum
(`equation:cox-third`): when $n \ge 1$, $\|X_i(\omega)\| \le m$, $Z_i(\omega) \in \{0, 1\}$, and
$Y_0(\omega), \dots, Y_{n-1}(\omega)$ are pairwise distinct, the tail risk-set average over
$Y_i(\omega) > c$ with count $K = \#\{i < n : Y_i(\omega) > c\}$ is bounded by
$m\|\theta\|(K/n) - (K/n)\log(K/n) + K/n$. -/
theorem abs_coxEmpiricalLogRisk_tail_sum_le {D : ℕ} {Ω : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y Z : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) {m : ℝ} (hX : ∀ i < n, ‖X i ω‖ ≤ m)
    (hZ : ∀ i < n, Z i ω = 0 ∨ Z i ω = 1)
    (hinj : ∀ i < n, ∀ j < n, i ≠ j → Y i ω ≠ Y j ω) (c : ℝ) :
    let K : ℕ := ((Finset.range n).filter (fun i ↦ c < Y i ω)).card
    |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (if c < Y i ω then coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω else 0)| ≤
      m * ‖θ‖ * ((K : ℝ) / n) - ((K : ℝ) / n) * Real.log ((K : ℝ) / n) + (K : ℝ) / n := by
  intro K
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set S := (Finset.range n).filter (fun i ↦ c < Y i ω)
  have hS_card : S.card = K := rfl
  have habs_H : ∀ i ∈ S,
      |coxEmpiricalLogRisk X Y n (Y i ω) θ ω| ≤
        m * ‖θ‖ -
          Real.log (((((Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω)).card : ℝ)) / n) := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    set C_i := ((Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω)).card
    have hCi_pos : 0 < C_i :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, le_rfl⟩⟩
    have hCi_le : C_i ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
    have hdiv_pos : 0 < (C_i : ℝ) / n := div_pos (Nat.cast_pos.mpr hCi_pos) hn_pos
    have hdiv_le_one : (C_i : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hCi_le)
    have hsum_lo : Real.exp (-m * ‖θ‖) * ((C_i : ℝ) / n) ≤
        (n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0) := by
      have h1 : Real.exp (-m * ‖θ‖) * (C_i : ℝ) ≤
          ∑ j ∈ Finset.range n, if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0 := by
        rw [← Finset.sum_filter, show Real.exp (-m * ‖θ‖) * (C_i : ℝ) =
          ∑ _j ∈ (Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω), Real.exp (-m * ‖θ‖) by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]]
        refine Finset.sum_le_sum fun j hj ↦ Real.exp_le_exp.mpr ?_
        have hj_lt : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have := neg_le_of_abs_le (abs_real_inner_le_norm θ (X j ω))
        nlinarith [hX j hj_lt, norm_nonneg θ]
      calc Real.exp (-m * ‖θ‖) * ((C_i : ℝ) / n)
          = (n : ℝ)⁻¹ * (Real.exp (-m * ‖θ‖) * (C_i : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hn_pos))
    have hsum_hi :
        (n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0) ≤
          Real.exp (m * ‖θ‖) * ((C_i : ℝ) / n) := by
      have h1 : (∑ j ∈ Finset.range n, if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0) ≤
          Real.exp (m * ‖θ‖) * (C_i : ℝ) := by
        rw [← Finset.sum_filter, show Real.exp (m * ‖θ‖) * (C_i : ℝ) =
          ∑ _j ∈ (Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω), Real.exp (m * ‖θ‖) by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]]
        refine Finset.sum_le_sum fun j hj ↦ Real.exp_le_exp.mpr ?_
        have hj_lt : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have := real_inner_le_norm θ (X j ω)
        nlinarith [hX j hj_lt, norm_nonneg θ]
      calc (n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0)
          ≤ (n : ℝ)⁻¹ * (Real.exp (m * ‖θ‖) * (C_i : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hn_pos))
        _ = Real.exp (m * ‖θ‖) * ((C_i : ℝ) / n) := by ring
    have hH_lo : -m * ‖θ‖ + Real.log ((C_i : ℝ) / n) ≤ coxEmpiricalLogRisk X Y n (Y i ω) θ ω := by
      rw [coxEmpiricalLogRisk_apply]
      calc -m * ‖θ‖ + Real.log ((C_i : ℝ) / n)
          = Real.log (Real.exp (-m * ‖θ‖) * ((C_i : ℝ) / n)) := by
            rw [Real.log_mul (Real.exp_pos _).ne' hdiv_pos.ne', Real.log_exp]
        _ ≤ _ := Real.log_le_log (mul_pos (Real.exp_pos _) hdiv_pos) hsum_lo
    have hH_hi : coxEmpiricalLogRisk X Y n (Y i ω) θ ω ≤ m * ‖θ‖ + Real.log ((C_i : ℝ) / n) := by
      rw [coxEmpiricalLogRisk_apply]
      have hpos := mul_pos (inv_pos.mpr hn_pos) (coxRiskSum_pos_of_lt X Y hi_lt θ ω)
      calc _ ≤ Real.log (Real.exp (m * ‖θ‖) * ((C_i : ℝ) / n)) := Real.log_le_log hpos hsum_hi
        _ = m * ‖θ‖ + Real.log ((C_i : ℝ) / n) := by
            rw [Real.log_mul (Real.exp_pos _).ne' hdiv_pos.ne', Real.log_exp]
    have hlog_nonpos : Real.log ((C_i : ℝ) / n) ≤ 0 :=
      Real.log_nonpos (le_of_lt hdiv_pos) hdiv_le_one
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_log :
      ∑ i ∈ S, (-Real.log ((((Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω)).card : ℝ) / n)) =
        ∑ k ∈ Finset.range K, (-Real.log (((k + 1 : ℕ) : ℝ) / n)) :=
    sum_neg_log_riskCard_eq_sum_range Y n ω hinj c
  have habs_Z : ∀ i < n, |Z i ω| ≤ 1 := fun i hi ↦ by
    rcases hZ i hi with h0 | h1
    · simp [h0]
    · simp [h1]
  calc |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          (if c < Y i ω then coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω else 0)|
      = (n : ℝ)⁻¹ * |∑ i ∈ S, coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos), ← Finset.sum_filter]
    _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ S, |coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (le_of_lt hn_pos))
    _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ S, |coxEmpiricalLogRisk X Y n (Y i ω) θ ω| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_)
          (inv_nonneg.mpr (le_of_lt hn_pos))
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left
          (habs_Z i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
          (abs_nonneg _)).trans_eq (mul_one _)
    _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ S, (m * ‖θ‖ -
          Real.log ((((Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω)).card : ℝ) / n)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum habs_H) (inv_nonneg.mpr (le_of_lt hn_pos))
    _ = m * ‖θ‖ * ((K : ℝ) / n) +
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (-Real.log (((k + 1 : ℕ) : ℝ) / n)) := by
        simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, hS_card, nsmul_eq_mul,
          hsum_log]
        ring
    _ ≤ m * ‖θ‖ * ((K : ℝ) / n) +
          (-((K : ℝ) / n) * Real.log ((K : ℝ) / n) + (K : ℝ) / n) :=
        add_le_add_right (sum_neg_log_div_le n K hn) _
    _ = m * ‖θ‖ * ((K : ℝ) / n) - ((K : ℝ) / n) * Real.log ((K : ℝ) / n) + (K : ℝ) / n := by ring

/-- Pairwise independent copies $(Y_n)_{n \in \mathbb{N}}$ of a random variable $Y$ with continuous
c.d.f. are almost surely pairwise distinct. -/
theorem ae_pairwise_ne_of_indep_continuous_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y_n : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on Y_n))
    (hident : ∀ i, IdentDistrib (Y_n i) Y P P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) :
    ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j → Y_n i ω ≠ Y_n j ω := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · exact ae_of_all _ fun _ hne ↦ absurd hij hne
  have hzero : P {ω | Y_n i ω = Y_n j ω} = 0 := by
    have hpair := (indepFun_iff_map_prod_eq_prod_map_map (hident i).aemeasurable_fst
      (hident j).aemeasurable_fst).mp (hindep hij)
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hpre : {ω | Y_n i ω = Y_n j ω} =
        (fun ω ↦ (Y_n i ω, Y_n j ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable
        ((hident i).aemeasurable_fst.prodMk (hident j).aemeasurable_fst) hdiag,
      hpair, (hident i).map_eq, (hident j).map_eq, Measure.prod_apply hdiag]
    have hsec : ∀ x : ℝ, (P.map Y) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
      have heq : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      rw [heq]; exact measure_singleton_eq_zero_of_continuous_cdf hF x
    have hlint : ∫⁻ x : ℝ, (P.map Y) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) ∂(P.map Y) = 0 := by
      simp_rw [hsec]; exact lintegral_zero
    exact hlint
  rw [ae_iff]
  simpa [hij] using hzero

end CoxRiskTail

end Papers.arxiv_1907_09611

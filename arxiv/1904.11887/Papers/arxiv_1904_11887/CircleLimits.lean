module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Arestov's theorems on
   Bernstein's inequality", arXiv:1904.11887v1, https://arxiv.org/abs/1904.11887. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1904_11887.CircleMeans

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Field

/-!
# Endpoint Limits of Unit-Circle $L^p$ Means

This module establishes the monotonicity bound $M_0(f) \le M_p(f)$ for $p > 0$ and the two
endpoint asymptotic formulas $M_0(f) = \lim_{p \to 0^+} M_p(f)$ and
$M_\infty(f) = \lim_{p \to \infty} M_p(f)$ for unit-circle $L^p$ means of complex Laurent
(trigonometric) polynomials and complex algebraic polynomials, following Section 1 of
Tamás Erdélyi, *Arestov's theorems on Bernstein's inequality* (`arXiv:1904.11887v1`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_11887.trigMahlerMeasure_le_trigCircleLpNorm`: the Mahler measure of a
  complex Laurent polynomial is bounded above by its unit-circle $L^p$ mean for every $p > 0$.
- `Papers.arxiv_1904_11887.tendsto_trigCircleLpNorm_nhdsGT_zero`: right-hand limit
  $\lim_{p \to 0^+} M_p(f) = M_0(f)$ for complex Laurent polynomials.
- `Papers.arxiv_1904_11887.tendsto_trigCircleLpNorm_atTop`: upper-exponent limit
  $\lim_{p \to \infty} M_p(f) = M_\infty(f)$ for complex Laurent polynomials.
- `Papers.arxiv_1904_11887.mahlerMeasure_le_circleLpNorm_polynomial`,
  `Papers.arxiv_1904_11887.tendsto_circleLpNorm_nhdsGT_zero_polynomial`,
  `Papers.arxiv_1904_11887.tendsto_circleLpNorm_atTop_polynomial`: specializations to complex
  algebraic polynomials `Polynomial ℂ` via `Polynomial.toLaurent`.

## Source correspondence

Corresponds to Section 1 of `main.tex` (`lines 58` and `63`):
- Small-exponent limit $\|Q\|_0 = M_0(Q) = \lim_{p \to 0^+} M_p(Q)$ (`line 58`):
  `Papers.arxiv_1904_11887.trigMahlerMeasure_le_trigCircleLpNorm`,
  `Papers.arxiv_1904_11887.tendsto_trigCircleLpNorm_nhdsGT_zero`,
  `Papers.arxiv_1904_11887.mahlerMeasure_le_circleLpNorm_polynomial`,
  `Papers.arxiv_1904_11887.tendsto_circleLpNorm_nhdsGT_zero_polynomial`
- Large-exponent limit $\|Q\|_\infty = M_\infty(Q) = \lim_{p \to \infty} M_p(Q)$ (`line 63`):
  `Papers.arxiv_1904_11887.tendsto_trigCircleLpNorm_atTop`,
  `Papers.arxiv_1904_11887.tendsto_circleLpNorm_atTop_polynomial`
-/

public section

namespace Papers.arxiv_1904_11887

open Filter LaurentPolynomial MeasureTheory Metric Set Real
open scoped Polynomial LaurentPolynomial Real Interval Topology

/-! ### Continuity, integrability, and real-power difference-quotient bounds -/

private lemma continuous_norm_evalComplex_circleMap (f : LaurentPolynomial ℂ) :
    Continuous fun θ : ℝ ↦ ‖evalComplex f (circleMap 0 1 θ)‖ :=
  (continuousOn_evalComplex_sphere f).norm.comp_continuous (continuous_circleMap 0 1) fun θ ↦
    circleMap_mem_sphere 0 one_pos.le θ

private lemma circleIntegrable_of_continuous {g : ℂ → ℝ}
    (hg : Continuous fun θ : ℝ ↦ g (circleMap 0 1 θ)) :
    CircleIntegrable g 0 1 :=
  (circleIntegrable_def g 0 1).mpr (hg.intervalIntegrable 0 (2 * π))

private lemma ae_evalComplex_circleMap_ne_zero {f : LaurentPolynomial ℂ} (hf : f ≠ 0) :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * π)), evalComplex f (circleMap 0 1 θ) ≠ 0 := by
  obtain ⟨n, hfn⟩ := exists_mem_trigPolySubmodule f
  have hp0 : associatedPoly n f ≠ 0 := (associatedPoly_eq_zero_iff hfn).not.mpr hf
  let S : Set ℝ := {θ ∈ Ioc 0 (2 * π) | evalComplex f (circleMap 0 1 θ) = 0}
  have hS_fin : S.Finite := by
    refine Set.Finite.of_finite_image (f := circleMap 0 1) ?_ ?_
    · refine (associatedPoly n f).roots.finite_toSet.subset ?_
      rintro z ⟨θ, ⟨_, hθz⟩, rfl⟩
      have hz0 : circleMap 0 1 θ ≠ 0 := by simp
      change circleMap 0 1 θ ∈ (associatedPoly n f).roots
      rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, eval_associatedPoly_eq_zero_iff hfn hz0]
      exact hθz
    · have hinj : (Ι (0 : ℝ) (2 * π)).InjOn (circleMap 0 1) :=
        injOn_circleMap_of_abs_sub_le one_ne_zero
          (by rw [zero_sub, abs_neg, abs_of_nonneg Real.two_pi_pos.le])
      rw [Set.uIoc_of_le Real.two_pi_pos.le] at hinj
      exact hinj.mono fun _ hθ ↦ hθ.1
  have hS_ae : ∀ᵐ θ ∂volume, θ ∉ S :=
    ae_iff.mpr (by simpa [S, and_assoc] using hS_fin.measure_zero volume)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hS_ae] with θ hθIoc hθnS
  exact fun h0 ↦ hθnS ⟨hθIoc, h0⟩

private lemma log_le_rpow_sub_one_div_and_le {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    Real.log x ≤ (x ^ p - 1) / p ∧ (x ^ p - 1) / p ≤ x ^ p * Real.log x := by
  have hrpow : x ^ p = Real.exp (Real.log x * p) := Real.rpow_def_of_pos hx p
  refine ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · have h1 := Real.add_one_le_exp (Real.log x * p)
    linarith [hrpow]
  · have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(Real.log x * p)))
      (Real.exp_pos (Real.log x * p)).le
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ← hrpow] at h2
    linarith

private lemma abs_rpow_sub_one_div_le {x p M : ℝ} (hx : 0 < x) (hxM : x ≤ M) (h1M : 1 ≤ M)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    |(x ^ p - 1) / p| ≤ M * |Real.log x| := by
  obtain ⟨hlo, hhi⟩ := log_le_rpow_sub_one_div_and_le hx hp0
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hM : |Real.log x| ≤ M * |Real.log x| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1M (abs_nonneg (Real.log x))
    linarith [neg_abs_le (Real.log x)]
  · have hxp_le : x ^ p ≤ M :=
      (Real.rpow_le_rpow hx.le hxM hp0.le).trans
        ((Real.rpow_le_rpow_of_exponent_le h1M hp1).trans_eq (Real.rpow_one M))
    calc
      (x ^ p - 1) / p ≤ x ^ p * Real.log x := hhi
      _ ≤ x ^ p * |Real.log x| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hx.le p)
      _ ≤ M * |Real.log x| := mul_le_mul_of_nonneg_right hxp_le (abs_nonneg _)

private lemma tendsto_rpow_sub_one_div_nhdsGT_zero {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun p ↦ (x ^ p - 1) / p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log x)) := by
  have hup : Filter.Tendsto (fun p : ℝ ↦ x ^ p * Real.log x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log x)) := by
    have hc : Filter.Tendsto (fun p : ℝ ↦ x ^ p) (nhds 0) (nhds (x ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hx.ne').tendsto
    rw [Real.rpow_zero] at hc
    simpa only [one_mul] using
      (tendsto_nhdsWithin_of_tendsto_nhds hc).mul_const (Real.log x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact (log_le_rpow_sub_one_div_and_le hx hp).1
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact (log_le_rpow_sub_one_div_and_le hx hp).2

/-! ### Monotonicity bound $M_0(f) \le M_p(f)$ and small-exponent limit $p \to 0^+$ -/

/-- For every $0 < p$, the Mahler measure of a complex Laurent polynomial is bounded above by its
unit-circle $L^p$ mean. -/
theorem trigMahlerMeasure_le_trigCircleLpNorm {p : ℝ} (hp : 0 < p) (f : LaurentPolynomial ℂ) :
    trigMahlerMeasure f ≤ trigCircleLpNorm p f := by
  by_cases hf : f = 0
  · subst hf
    rw [trigMahlerMeasure_zero]
    exact trigCircleLpNorm_nonneg p 0
  set L : ℝ := trigLogMahlerMeasure f with hL_def
  have hint_log : IntervalIntegrable
      (fun θ ↦ Real.log ‖evalComplex f (circleMap 0 1 θ)‖) volume 0 (2 * π) :=
    (circleIntegrable_def _ 0 1).mp (circleIntegrable_log_norm_evalComplex f)
  have hint_sub : IntervalIntegrable
      (fun θ ↦ Real.log ‖evalComplex f (circleMap 0 1 θ)‖ - L) volume 0 (2 * π) :=
    hint_log.sub intervalIntegrable_const
  have hint_lhs : IntervalIntegrable
      (fun θ ↦ p * (Real.log ‖evalComplex f (circleMap 0 1 θ)‖ - L) + 1) volume 0 (2 * π) :=
    (hint_sub.const_mul p).add intervalIntegrable_const
  have hint_rpow : IntervalIntegrable
      (fun θ ↦ ‖evalComplex f (circleMap 0 1 θ)‖ ^ p) volume 0 (2 * π) :=
    ((Real.continuous_rpow_const hp.le).comp
      (continuous_norm_evalComplex_circleMap f)).intervalIntegrable 0 (2 * π)
  have hint_rhs : IntervalIntegrable
      (fun θ ↦ Real.exp (-(p * L)) * ‖evalComplex f (circleMap 0 1 θ)‖ ^ p) volume 0 (2 * π) :=
    hint_rpow.const_mul (Real.exp (-(p * L)))
  have hmono : (∫ θ in (0 : ℝ)..(2 * π),
        (p * (Real.log ‖evalComplex f (circleMap 0 1 θ)‖ - L) + 1)) ≤
      ∫ θ in (0 : ℝ)..(2 * π),
        Real.exp (-(p * L)) * ‖evalComplex f (circleMap 0 1 θ)‖ ^ p := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine MeasureTheory.integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hint_lhs)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hint_rhs) ?_
    filter_upwards [ae_evalComplex_circleMap_ne_zero hf] with θ hθ
    have hx : 0 < ‖evalComplex f (circleMap 0 1 θ)‖ := norm_pos_iff.mpr hθ
    calc
      p * (Real.log ‖evalComplex f (circleMap 0 1 θ)‖ - L) + 1
        ≤ Real.exp (p * (Real.log ‖evalComplex f (circleMap 0 1 θ)‖ - L)) :=
          Real.add_one_le_exp _
      _ = Real.exp (-(p * L) + Real.log ‖evalComplex f (circleMap 0 1 θ)‖ * p) := by
          congr 1; ring
      _ = Real.exp (-(p * L)) * ‖evalComplex f (circleMap 0 1 θ)‖ ^ p := by
          rw [Real.exp_add, ← Real.rpow_def_of_pos hx p]
  have hlog_int :
      (∫ θ in (0 : ℝ)..(2 * π), Real.log ‖evalComplex f (circleMap 0 1 θ)‖) = 2 * π * L := by
    have hL : L = (2 * π)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * π), Real.log ‖evalComplex f (circleMap 0 1 θ)‖ := by
      rw [hL_def, trigLogMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul]
    calc
      (∫ θ in (0 : ℝ)..(2 * π), Real.log ‖evalComplex f (circleMap 0 1 θ)‖)
        = 2 * π * ((2 * π)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * π), Real.log ‖evalComplex f (circleMap 0 1 θ)‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
      _ = 2 * π * L := by rw [← hL]
  have hlhs_eq : (∫ θ in (0 : ℝ)..(2 * π),
      (p * (Real.log ‖evalComplex f (circleMap 0 1 θ)‖ - L) + 1)) = 2 * π := by
    rw [intervalIntegral.integral_add (hint_sub.const_mul p) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hint_log intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      smul_eq_mul, mul_one, hlog_int, sub_self, mul_zero, zero_add]
  rw [hlhs_eq, intervalIntegral.integral_const_mul] at hmono
  have havg_ineq : 1 ≤
      Real.exp (-(p * L)) * Real.circleAverage (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1 := by
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)
    rw [inv_mul_cancel₀ Real.two_pi_pos.ne'] at hmul
    simpa only [Real.circleAverage_def, smul_eq_mul, mul_left_comm (2 * π)⁻¹] using hmul
  have hexp_le :
      (Real.exp L) ^ p ≤ Real.circleAverage (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1 := by
    have hmul := mul_le_mul_of_nonneg_left havg_ineq (Real.exp_pos (p * L)).le
    rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      mul_comm p L, Real.exp_mul] at hmul
    exact hmul
  rw [trigMahlerMeasure_def_of_ne_zero hf, trigCircleLpNorm_def]
  calc
    Real.exp L = ((Real.exp L) ^ p) ^ p⁻¹ :=
      (Real.rpow_rpow_inv (Real.exp_pos L).le hp.ne').symm
    _ ≤ (Real.circleAverage (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1) ^ p⁻¹ :=
      Real.rpow_le_rpow (Real.rpow_nonneg (Real.exp_pos L).le p) hexp_le (inv_nonneg.mpr hp.le)

/-- As $p \to 0^+$, the unit-circle $L^p$ mean `trigCircleLpNorm p f` converges to the Mahler
measure `trigMahlerMeasure f`. -/
theorem tendsto_trigCircleLpNorm_nhdsGT_zero (f : LaurentPolynomial ℂ) :
    Filter.Tendsto (fun p ↦ trigCircleLpNorm p f)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (trigMahlerMeasure f)) := by
  by_cases hf : f = 0
  · subst hf
    rw [trigMahlerMeasure_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (trigCircleLpNorm_zero hp).symm
  set L : ℝ := trigLogMahlerMeasure f
  set M : ℝ := max 1 (trigCircleSupNorm f)
  let I : ℝ → ℝ := fun p ↦ Real.circleAverage (fun z ↦ (‖evalComplex f z‖ ^ p - 1) / p) 0 1
  have hI_tendsto : Filter.Tendsto I (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    have hint_log : IntegrableOn
        (fun θ ↦ Real.log ‖evalComplex f (circleMap 0 1 θ)‖) (Ioc 0 (2 * π)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
        ((circleIntegrable_def _ 0 1).mp (circleIntegrable_log_norm_evalComplex f))
    have hdom : Filter.Tendsto
        (fun p ↦ ∫ θ in Ioc 0 (2 * π), (‖evalComplex f (circleMap 0 1 θ)‖ ^ p - 1) / p)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∫ θ in Ioc 0 (2 * π), Real.log ‖evalComplex f (circleMap 0 1 θ)‖)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun θ ↦ M * ‖Real.log ‖evalComplex f (circleMap 0 1 θ)‖‖) ?_ ?_
        (hint_log.norm.const_mul M) ?_
      · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
        have hcont : Continuous
            fun θ : ℝ ↦ (‖evalComplex f (circleMap 0 1 θ)‖ ^ p - 1) / p :=
          (((Real.continuous_rpow_const hp.le).comp
            (continuous_norm_evalComplex_circleMap f)).sub continuous_const).div_const p
        exact hcont.aestronglyMeasurable
      · filter_upwards [Ioc_mem_nhdsGT one_pos] with p hp
        filter_upwards [ae_evalComplex_circleMap_ne_zero hf] with θ hθ
        have hx : 0 < ‖evalComplex f (circleMap 0 1 θ)‖ := norm_pos_iff.mpr hθ
        have hxM : ‖evalComplex f (circleMap 0 1 θ)‖ ≤ M :=
          (norm_evalComplex_le_trigCircleSupNorm
            (circleMap_mem_sphere 0 one_pos.le θ)).trans (le_max_right 1 _)
        simpa only [Real.norm_eq_abs] using
          abs_rpow_sub_one_div_le hx hxM (le_max_left 1 _) hp.1 hp.2
      · filter_upwards [ae_evalComplex_circleMap_ne_zero hf] with θ hθ
        exact tendsto_rpow_sub_one_div_nhdsGT_zero (norm_pos_iff.mpr hθ)
    have hmul := hdom.const_mul (2 * π)⁻¹
    simpa only [I, L, trigLogMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le] using hmul
  have hlog_tendsto : Filter.Tendsto (fun p ↦ Real.log (trigCircleLpNorm p f))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hI_tendsto ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      rw [show L = Real.log (trigMahlerMeasure f) from
        trigLogMahlerMeasure_eq_log_trigMahlerMeasure f]
      exact Real.log_le_log (trigMahlerMeasure_pos_of_ne_zero hf)
        (trigMahlerMeasure_le_trigCircleLpNorm hp f)
    · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      have hIntSmul :
          CircleIntegrable (fun z ↦ p • ((‖evalComplex f z‖ ^ p - 1) / p)) 0 1 :=
        circleIntegrable_of_continuous
          (continuous_const.mul ((((Real.continuous_rpow_const hp.le).comp
            (continuous_norm_evalComplex_circleMap f)).sub continuous_const).div_const p))
      have havg_eq :
          Real.circleAverage (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1 = 1 + p * I p := by
        have hfun : (fun z : ℂ ↦ ‖evalComplex f z‖ ^ p) =
            (fun _ : ℂ ↦ (1 : ℝ)) + fun z : ℂ ↦ p • ((‖evalComplex f z‖ ^ p - 1) / p) := by
          ext z
          simp only [Pi.add_apply, smul_eq_mul]
          rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel]
        rw [hfun, Real.circleAverage_add (circleIntegrable_const (1 : ℝ) 0 1) hIntSmul,
          Real.circleAverage_const, Real.circleAverage_fun_smul, smul_eq_mul]
      have hLp_pos : 0 < trigCircleLpNorm p f :=
        (trigMahlerMeasure_pos_of_ne_zero hf).trans_le
          (trigMahlerMeasure_le_trigCircleLpNorm hp f)
      have havg_pos : 0 < 1 + p * I p := by
        rw [← havg_eq, ← trigCircleLpNorm_rpow hp f]
        exact Real.rpow_pos_of_pos hLp_pos p
      rw [trigCircleLpNorm_def, havg_eq, Real.log_rpow havg_pos]
      calc
        p⁻¹ * Real.log (1 + p * I p)
          ≤ p⁻¹ * (1 + p * I p - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos havg_pos)
              (inv_nonneg.mpr hp.le)
        _ = I p := by rw [add_sub_cancel_left, inv_mul_cancel_left₀ hp.ne']
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_tendsto
  rw [← trigMahlerMeasure_def_of_ne_zero hf] at hexp
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  exact Real.exp_log ((trigMahlerMeasure_pos_of_ne_zero hf).trans_le
    (trigMahlerMeasure_le_trigCircleLpNorm hp f))

/-! ### Large-exponent limit $p \to \infty$ -/

/-- As $p \to \infty$, the unit-circle $L^p$ mean `trigCircleLpNorm p f` converges to the
unit-circle supremum norm `trigCircleSupNorm f`. -/
theorem tendsto_trigCircleLpNorm_atTop (f : LaurentPolynomial ℂ) :
    Filter.Tendsto (fun p ↦ trigCircleLpNorm p f)
      Filter.atTop (nhds (trigCircleSupNorm f)) := by
  rw [tendsto_order]
  refine ⟨fun a' ha' ↦ ?_, fun a' ha' ↦ ?_⟩
  · by_cases ha0 : a' < 0
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p _
      exact ha0.trans_le (trigCircleLpNorm_nonneg p f)
    push Not at ha0
    set M : ℝ := trigCircleSupNorm f
    set m : ℝ := (a' + M) / 2 with hm_def
    have hm_pos : 0 < m := by rw [hm_def]; linarith
    have ha'_lt_m : a' < m := by rw [hm_def]; linarith
    have hm_lt_M : m < M := by rw [hm_def]; linarith
    obtain ⟨z₀, hz₀, hMz₀⟩ := (isGreatest_trigCircleSupNorm f).1
    have hz₀_im : z₀ ∈ circleMap 0 1 '' Ioc 0 (2 * π) := by
      rw [image_circleMap_Ioc, abs_one]
      exact hz₀
    obtain ⟨θ₀, hθ₀, rfl⟩ := hz₀_im
    let g : ℝ → ℝ := fun θ ↦ ‖evalComplex f (circleMap 0 1 θ)‖
    have hg_cont : Continuous g := continuous_norm_evalComplex_circleMap f
    have hg_gt : ∀ᶠ θ in nhds θ₀, m < g θ :=
      hg_cont.continuousAt.eventually (lt_mem_nhds (by simpa only [g, hMz₀] using hm_lt_M))
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hg_gt
    set δ : ℝ := min (r / 2) π
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) Real.pi_pos
    have hsub : ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 2 * π ∧ b - a = δ ∧
        ∀ θ ∈ Icc a b, m ≤ g θ := by
      by_cases hθπ : θ₀ ≤ π
      · refine ⟨θ₀, θ₀ + δ, hθ₀.1.le, by linarith, ?_, by ring, fun θ hθ ↦ ?_⟩
        · have hδπ : δ ≤ π := min_le_right _ _
          linarith
        · refine (hr (y := θ) ?_).le
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hθ.1)]
          have hδr : δ ≤ r / 2 := min_le_left _ _
          linarith [hθ.2]
      · push Not at hθπ
        refine ⟨θ₀ - δ, θ₀, ?_, by linarith, hθ₀.2, by ring, fun θ hθ ↦ ?_⟩
        · have hδπ : δ ≤ π := min_le_right _ _
          linarith
        · refine (hr (y := θ) ?_).le
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hθ.2)]
          have hδr : δ ≤ r / 2 := min_le_left _ _
          linarith [hθ.1]
    obtain ⟨a, b, ha0', hab, hb2π, hba, hgm⟩ := hsub
    have hlim : Filter.Tendsto (fun p : ℝ ↦ (δ / (2 * π)) ^ p⁻¹ * m)
        Filter.atTop (nhds m) := by
      have hc_pos : 0 < δ / (2 * π) := div_pos hδ_pos Real.two_pi_pos
      have hrpow : Filter.Tendsto (fun p : ℝ ↦ (δ / (2 * π)) ^ p⁻¹)
          Filter.atTop (nhds ((δ / (2 * π)) ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hc_pos.ne').tendsto.comp tendsto_inv_atTop_zero
      rw [Real.rpow_zero] at hrpow
      simpa only [one_mul] using hrpow.mul_const m
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      hlim.eventually (lt_mem_nhds ha'_lt_m)] with p hp hpm
    refine hpm.trans_le ?_
    have hcont_p : Continuous fun θ : ℝ ↦ g θ ^ p :=
      (Real.continuous_rpow_const hp.le).comp hg_cont
    have hint_0a : 0 ≤ ∫ θ in (0 : ℝ)..a, g θ ^ p :=
      intervalIntegral.integral_nonneg ha0' fun θ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    have hint_b2π : 0 ≤ ∫ θ in b..(2 * π), g θ ^ p :=
      intervalIntegral.integral_nonneg hb2π fun θ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    have hint_ab : δ * m ^ p ≤ ∫ θ in a..b, g θ ^ p := by
      have hconst : (∫ _ in a..b, m ^ p) = δ * m ^ p := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hba]
      rw [← hconst]
      exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (hcont_p.intervalIntegrable a b) fun θ hθ ↦
          Real.rpow_le_rpow hm_pos.le (hgm θ hθ) hp.le
    have hint_total : δ * m ^ p ≤ ∫ θ in (0 : ℝ)..(2 * π), g θ ^ p := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont_p.intervalIntegrable 0 a) (hcont_p.intervalIntegrable a (2 * π)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hcont_p.intervalIntegrable a b) (hcont_p.intervalIntegrable b (2 * π))]
      linarith
    have havg_lb :
        (δ / (2 * π)) * m ^ p ≤ Real.circleAverage (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1 := by
      have hmul := mul_le_mul_of_nonneg_left hint_total (inv_nonneg.mpr Real.two_pi_pos.le)
      simpa only [Real.circleAverage_def, smul_eq_mul, g, div_eq_inv_mul, mul_assoc] using hmul
    have hc_nn : 0 ≤ δ / (2 * π) := (div_pos hδ_pos Real.two_pi_pos).le
    rw [trigCircleLpNorm_def]
    calc
      (δ / (2 * π)) ^ p⁻¹ * m
        = ((δ / (2 * π)) * m ^ p) ^ p⁻¹ := by
          rw [Real.mul_rpow hc_nn (Real.rpow_nonneg hm_pos.le p),
            Real.rpow_rpow_inv hm_pos.le hp.ne']
      _ ≤ (Real.circleAverage (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1) ^ p⁻¹ :=
          Real.rpow_le_rpow (mul_nonneg hc_nn (Real.rpow_nonneg hm_pos.le p)) havg_lb
            (inv_nonneg.mpr hp.le)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
    exact (trigCircleLpNorm_le_trigCircleSupNorm hp f).trans_lt ha'

/-! ### Algebraic polynomial specializations via `Polynomial.toLaurent` -/

/-- For every $0 < p$, the Mahler measure of a complex polynomial is bounded above by its
unit-circle $L^p$ mean. -/
theorem mahlerMeasure_le_circleLpNorm_polynomial {p : ℝ} (hp : 0 < p) (P : Polynomial ℂ) :
    P.mahlerMeasure ≤ polyCircleLpNorm p P := by
  simpa only [trigMahlerMeasure_toLaurent, trigCircleLpNorm_toLaurent] using
    trigMahlerMeasure_le_trigCircleLpNorm hp P.toLaurent

/-- As $p \to 0^+$, the unit-circle $L^p$ mean `polyCircleLpNorm p P` of a complex polynomial
converges to its Mahler measure `P.mahlerMeasure`. -/
theorem tendsto_circleLpNorm_nhdsGT_zero_polynomial (P : Polynomial ℂ) :
    Filter.Tendsto (fun p ↦ polyCircleLpNorm p P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds P.mahlerMeasure) := by
  simpa only [trigMahlerMeasure_toLaurent, trigCircleLpNorm_toLaurent] using
    tendsto_trigCircleLpNorm_nhdsGT_zero P.toLaurent

/-- As $p \to \infty$, the unit-circle $L^p$ mean `polyCircleLpNorm p P` of a complex polynomial
converges to its unit-circle supremum norm `polyCircleSupNorm P`. -/
theorem tendsto_circleLpNorm_atTop_polynomial (P : Polynomial ℂ) :
    Filter.Tendsto (fun p ↦ polyCircleLpNorm p P)
      Filter.atTop (nhds (polyCircleSupNorm P)) := by
  simpa only [trigCircleSupNorm_toLaurent, trigCircleLpNorm_toLaurent] using
    tendsto_trigCircleLpNorm_atTop P.toLaurent

end Papers.arxiv_1904_11887

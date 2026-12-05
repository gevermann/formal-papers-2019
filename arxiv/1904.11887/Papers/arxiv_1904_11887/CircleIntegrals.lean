module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Arestov's theorems on
   Bernstein's inequality", arXiv:1904.11887v1, https://arxiv.org/abs/1904.11887. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Papers.arxiv_1904_11887.CircleMeans

import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Circular Mean-Value, Layer-Cake, and Fubini Identities for $\log^+$ and $L^p$ Means

This module establishes the integral representations and Fubini swaps used in Section 3 of
Tamás Erdélyi, *Arestov's theorems on Bernstein's inequality* (`arXiv:1904.11887v1`), to deduce
the $\log^+$ inequality (Theorem 1.2) from the Mahler-measure inequality (Theorem 1.1) and the
$L^p$ inequality (Theorem 1.3) from the $\log^+$ inequality.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_11887.circleAverage_log_norm_add_mul_eq_posLog`: rotated circular mean-value
  formula $\frac{1}{2\pi}\int_{\partial D} \log |v + w u|\,|dw| = \log^+ |v|$ for $|u| = 1$.
- `Papers.arxiv_1904_11887.circleIntegrable_posLog_norm_evalComplex`: circle integrability of
  $z \mapsto \log^+ |f(z)|$ on the unit circle.
- `Papers.arxiv_1904_11887.circleIntegrable_circleAverage_log_norm_add` and
  `Papers.arxiv_1904_11887.circleAverage_circleAverage_log_norm_add`: circle integrability and
  Fubini swap for the iterated unit-circle average of $\log |f(z) + w z^k|$.
- `Papers.arxiv_1904_11887.integral_posLog_div_mul_rpow`: layer-cake formula
  $u^p = \int_0^\infty \log^+(u/a)\,p^2 a^{p-1}\,da$ for $p > 0$ and $u \ge 0$.
- `Papers.arxiv_1904_11887.integrableOn_circleAverage_posLog_mul_rpow` and
  `Papers.arxiv_1904_11887.circleAverage_rpow_eq_integral_circleAverage_posLog`: integrability on
  $(0, \infty)$ and Fubini/Tonelli swap expressing the unit-circle $L^p$ moment via circular
  averages of $\log^+ |f(z)/a|$.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`lines 194–223`):
- Circular mean-value identity `(3.1)` and Fubini swap (`lines 196–206`):
  `Papers.arxiv_1904_11887.circleAverage_log_norm_add_mul_eq_posLog`,
  `Papers.arxiv_1904_11887.circleIntegrable_circleAverage_log_norm_add`,
  `Papers.arxiv_1904_11887.circleAverage_circleAverage_log_norm_add`
- Layer-cake representation `(3.2)` and Fubini swap (`lines 210–222`):
  `Papers.arxiv_1904_11887.integral_posLog_div_mul_rpow`,
  `Papers.arxiv_1904_11887.integrableOn_circleAverage_posLog_mul_rpow`,
  `Papers.arxiv_1904_11887.circleAverage_rpow_eq_integral_circleAverage_posLog`
-/

public section

namespace Papers.arxiv_1904_11887

open LaurentPolynomial MeasureTheory Metric Set Real
open scoped Polynomial LaurentPolynomial Real Interval

/-! ### Circular mean-value identity for $\log^+$ and Fubini swap -/

/-- Rotated circular mean-value identity for $\log^+$: for any $v, u \in \mathbb{C}$ with
$|u| = 1$, $\frac{1}{2\pi}\int_{\partial D} \log |v + w u|\,|dw| = \log^+ |v|$. -/
theorem circleAverage_log_norm_add_mul_eq_posLog (v u : ℂ) (hu : ‖u‖ = 1) :
    Real.circleAverage (fun w ↦ Real.log ‖v + w * u‖) 0 1 = log⁺ ‖v‖ := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  have hfun : (fun w : ℂ ↦ Real.log ‖v + w * u‖) = fun w ↦ Real.log ‖w + v * u⁻¹‖ := by
    ext w
    have hmul : (w + v * u⁻¹) * u = v + w * u := by
      rw [add_mul, mul_assoc, inv_mul_cancel₀ hu0, mul_one, add_comm]
    rw [← hmul, norm_mul, hu, mul_one]
  rw [hfun, circleAverage_log_norm_add_const_eq_posLog, norm_mul, norm_inv, hu, inv_one, mul_one]

/-- For every complex Laurent polynomial `f`, `z ↦ log⁺ ‖evalComplex f z‖` is circle integrable
on the unit circle. -/
theorem circleIntegrable_posLog_norm_evalComplex (f : LaurentPolynomial ℂ) :
    CircleIntegrable (fun z ↦ log⁺ ‖evalComplex f z‖) 0 1 := by
  have hlog : CircleIntegrable (fun z ↦ Real.log ‖evalComplex f z‖) 0 1 :=
    circleIntegrable_log_norm_evalComplex f
  have hfun : (fun z ↦ log⁺ ‖evalComplex f z‖) =
      fun z ↦ (2 : ℝ)⁻¹ * Real.log ‖evalComplex f z‖ +
        (2 : ℝ)⁻¹ * |Real.log ‖evalComplex f z‖| := by
    ext z
    rw [← mul_add, Real.half_mul_log_add_log_abs]
  rw [hfun]
  exact ((hlog.const_mul (2 : ℝ)⁻¹).add (hlog.abs.const_mul (2 : ℝ)⁻¹))

private lemma abs_log_eq_two_mul_posLog_sub_log (x : ℝ) :
    |Real.log x| = 2 * log⁺ x - Real.log x := by
  linarith [Real.half_mul_log_add_log_abs (x := x)]

private lemma integrableOn_prod_log_norm_add (f : LaurentPolynomial ℂ) (k : ℤ) :
    IntegrableOn
      (Function.uncurry fun s t : ℝ ↦
        Real.log ‖evalComplex f (circleMap 0 1 t) + circleMap 0 1 s * (circleMap 0 1 t) ^ k‖)
      (uIoc 0 (2 * π) ×ˢ uIoc 0 (2 * π)) := by
  let F : ℝ → ℝ → ℝ :=
    fun s t ↦ Real.log ‖evalComplex f (circleMap 0 1 t) +
      circleMap 0 1 s * (circleMap 0 1 t) ^ k‖
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hne : ∀ t : ℝ, circleMap 0 1 t ≠ 0 :=
    fun t ↦ circleMap_ne_center (zero_ne_one' ℝ).symm
  have hcont_base :
      Continuous fun p : ℝ × ℝ ↦ evalComplex f (circleMap 0 1 p.2) +
        circleMap 0 1 p.1 * (circleMap 0 1 p.2) ^ k := by
    have hev : Continuous fun t : ℝ ↦ evalComplex f (circleMap 0 1 t) :=
      (continuousOn_evalComplex f).comp_continuous (continuous_circleMap 0 1) hne
    have hpow : Continuous fun t : ℝ ↦ (circleMap 0 1 t) ^ k :=
      (continuousOn_zpow₀ k).comp_continuous (continuous_circleMap 0 1) hne
    exact (hev.comp continuous_snd).add
      (((continuous_circleMap 0 1).comp continuous_fst).mul (hpow.comp continuous_snd))
  have hmeas : StronglyMeasurable (Function.uncurry F) :=
    (Real.measurable_log.comp hcont_base.norm.measurable).stronglyMeasurable
  have hint_s : ∀ t : ℝ, Integrable (fun s ↦ F s t) μ := by
    intro t
    let v : ℂ := evalComplex f (circleMap 0 1 t)
    let u : ℂ := (circleMap 0 1 t) ^ k
    have hu : ‖u‖ = 1 := by simp [u]
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
    have hEq : (fun s ↦ F s t) = fun s ↦ Real.log ‖circleMap 0 1 s - -(v * u⁻¹)‖ := by
      ext s
      have hmul : (circleMap 0 1 s + v * u⁻¹) * u = v + circleMap 0 1 s * u := by
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hu0, mul_one, add_comm]
      simp only [F, sub_neg_eq_add]
      rw [← hmul, norm_mul, hu, mul_one]
    rw [hEq]
    have hci : CircleIntegrable (fun w ↦ Real.log ‖w - -(v * u⁻¹)‖) 0 1 :=
      circleIntegrable_log_norm_sub_const (c := 0) (a := -(v * u⁻¹)) 1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      ((circleIntegrable_def _ 0 1).mp hci)
  let M : ℝ := trigCircleSupNorm f
  have hM0 : 0 ≤ M := trigCircleSupNorm_nonneg f
  have hint_t : Integrable (fun t ↦ ∫ s, ‖F s t‖ ∂μ) μ := by
    have hsm : AEStronglyMeasurable (fun t ↦ ∫ s, ‖F s t‖ ∂μ) μ :=
      hmeas.norm.integral_prod_left'.aestronglyMeasurable
    have hconst : Integrable (fun _ : ℝ ↦ 4 * π * Real.log (M + 1)) μ :=
      integrable_const _
    refine hconst.mono' hsm (ae_of_all μ fun t ↦ ?_)
    have hnonneg : 0 ≤ ∫ s, ‖F s t‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    let v : ℂ := evalComplex f (circleMap 0 1 t)
    let u : ℂ := (circleMap 0 1 t) ^ k
    have hv : ‖v‖ ≤ M := norm_evalComplex_le_trigCircleSupNorm
      (circleMap_mem_sphere (0 : ℂ) one_pos.le t)
    have hu : ‖u‖ = 1 := by simp [u]
    have hF_split : (fun s ↦ ‖F s t‖) =
        fun s ↦ 2 * log⁺ ‖v + circleMap 0 1 s * u‖ - F s t := by
      ext s
      exact abs_log_eq_two_mul_posLog_sub_log _
    have hpos_int : Integrable (fun s ↦ log⁺ ‖v + circleMap 0 1 s * u‖) μ := by
      have hhalf : (fun s ↦ log⁺ ‖v + circleMap 0 1 s * u‖) =
          fun s ↦ (2 : ℝ)⁻¹ * (F s t + |F s t|) := by
        ext s; exact (Real.half_mul_log_add_log_abs).symm
      rw [hhalf]
      exact ((hint_s t).add (hint_s t).abs).const_mul _
    have hpos_le : ∀ s : ℝ, log⁺ ‖v + circleMap 0 1 s * u‖ ≤ Real.log (M + 1) := fun s ↦ by
      have hnorm_le : ‖v + circleMap 0 1 s * u‖ ≤ M + 1 := by
        calc
          ‖v + circleMap 0 1 s * u‖ ≤ ‖v‖ + ‖circleMap 0 1 s * u‖ := norm_add_le _ _
          _ ≤ M + 1 := by simp [hv, hu]
      have h1M : 1 ≤ M + 1 := by linarith
      calc
        log⁺ ‖v + circleMap 0 1 s * u‖ ≤ log⁺ (M + 1) :=
          Real.posLog_le_posLog (by linarith [norm_nonneg (v + circleMap 0 1 s * u)]) hnorm_le
        _ = Real.log (M + 1) := Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact h1M)
    have hpos_int_le : ∫ s, log⁺ ‖v + circleMap 0 1 s * u‖ ∂μ ≤ (2 * π) * Real.log (M + 1) := by
      calc
        ∫ s, log⁺ ‖v + circleMap 0 1 s * u‖ ∂μ ≤ ∫ _s, Real.log (M + 1) ∂μ :=
          integral_mono hpos_int (integrable_const _) hpos_le
        _ = (2 * π) * Real.log (M + 1) := by
          simp [μ, Real.two_pi_pos.le, smul_eq_mul]
    have hF_int_eq : ∫ s, F s t ∂μ = (2 * π) * log⁺ ‖v‖ := by
      have havg := circleAverage_log_norm_add_mul_eq_posLog v u hu
      rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne'] at havg
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact havg
    rw [hF_split, integral_sub (hpos_int.const_mul 2) (hint_s t), integral_const_mul, hF_int_eq]
    have hposv : 0 ≤ (2 * π) * log⁺ ‖v‖ := mul_nonneg Real.two_pi_pos.le Real.posLog_nonneg
    linarith
  rw [Set.uIoc_of_le Real.two_pi_pos.le, IntegrableOn, Measure.volume_eq_prod ℝ ℝ,
    ← Measure.prod_restrict]
  exact (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr ⟨ae_of_all μ hint_s, hint_t⟩

/-- As a function of $w \in \partial D$, the inner unit-circle average
$w \mapsto \frac{1}{2\pi}\int_{\partial D} \log |f(z) + w z^k|\,|dz|$ is circle integrable. -/
theorem circleIntegrable_circleAverage_log_norm_add (f : LaurentPolynomial ℂ) (k : ℤ) :
    CircleIntegrable
      (fun w ↦ Real.circleAverage (fun z ↦ Real.log ‖evalComplex f z + w * z ^ k‖) 0 1) 0 1 := by
  have hprod := integrableOn_prod_log_norm_add f k
  rw [IntegrableOn, Set.uIoc_of_le Real.two_pi_pos.le, Measure.volume_eq_prod ℝ ℝ,
    ← Measure.prod_restrict] at hprod
  have hleft := hprod.integral_prod_left
  have hIoc : IntegrableOn
      (fun s : ℝ ↦ Real.circleAverage
        (fun z ↦ Real.log ‖evalComplex f z + circleMap 0 1 s * z ^ k‖) 0 1)
      (Ioc 0 (2 * π)) := by
    have hscaled := hleft.const_mul (2 * π)⁻¹
    refine IntegrableOn.congr_fun hscaled (fun s _ ↦ ?_) measurableSet_Ioc
    simp only [Real.circleAverage_def, smul_eq_mul, Function.uncurry,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact (circleIntegrable_def _ 0 1).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr hIoc)

/-- Iterated unit-circle average of $\log |f(z) + w z^k|$ equals the unit-circle average of
$\log^+ |f(z)|$ by Fubini's theorem. -/
theorem circleAverage_circleAverage_log_norm_add (f : LaurentPolynomial ℂ) (k : ℤ) :
    Real.circleAverage
        (fun w ↦ Real.circleAverage (fun z ↦ Real.log ‖evalComplex f z + w * z ^ k‖) 0 1) 0 1 =
      Real.circleAverage (fun z ↦ log⁺ ‖evalComplex f z‖) 0 1 := by
  let F : ℝ → ℝ → ℝ :=
    fun s t ↦ Real.log ‖evalComplex f (circleMap 0 1 t) +
      circleMap 0 1 s * (circleMap 0 1 t) ^ k‖
  have hprod : IntegrableOn (Function.uncurry F) (uIoc 0 (2 * π) ×ˢ uIoc 0 (2 * π)) :=
    integrableOn_prod_log_norm_add f k
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap hprod
  have hinner : ∀ t : ℝ,
      (2 * π)⁻¹ * ∫ s in 0..2 * π, F s t = log⁺ ‖evalComplex f (circleMap 0 1 t)‖ :=
    fun t ↦ by
      have hu : ‖(circleMap 0 1 t) ^ k‖ = 1 := by simp
      simpa [Real.circleAverage_def, smul_eq_mul, F] using
        circleAverage_log_norm_add_mul_eq_posLog (evalComplex f (circleMap 0 1 t))
          ((circleMap 0 1 t) ^ k) hu
  calc
    Real.circleAverage
        (fun w ↦ Real.circleAverage (fun z ↦ Real.log ‖evalComplex f z + w * z ^ k‖) 0 1) 0 1
      = (2 * π)⁻¹ * ∫ s in 0..2 * π, (2 * π)⁻¹ * ∫ t in 0..2 * π, F s t := by
        simp [Real.circleAverage_def, F]
    _ = (2 * π)⁻¹ * ((2 * π)⁻¹ * ∫ s in 0..2 * π, ∫ t in 0..2 * π, F s t) := by
        rw [intervalIntegral.integral_const_mul]
    _ = (2 * π)⁻¹ * ((2 * π)⁻¹ * ∫ t in 0..2 * π, ∫ s in 0..2 * π, F s t) := by
        rw [hswap]
    _ = (2 * π)⁻¹ * ∫ t in 0..2 * π, (2 * π)⁻¹ * ∫ s in 0..2 * π, F s t := by
        rw [intervalIntegral.integral_const_mul]
    _ = (2 * π)⁻¹ * ∫ t in 0..2 * π, log⁺ ‖evalComplex f (circleMap 0 1 t)‖ := by
        refine congrArg ((2 * π)⁻¹ * ·) (intervalIntegral.integral_congr fun t _ ↦ hinner t)
    _ = Real.circleAverage (fun z ↦ log⁺ ‖evalComplex f z‖) 0 1 := by
        simp [Real.circleAverage_def]

/-! ### Layer-cake representation of $u^p$ via $\log^+$ and Fubini swap -/

private lemma integrableOn_and_integral_posLog_div_mul_rpow {p u : ℝ} (hp : 0 < p) (hu : 0 < u) :
    IntegrableOn (fun a : ℝ ↦ log⁺ (u / a) * (p ^ 2 * a ^ (p - 1))) (Ioc 0 u) ∧
      ∫ a in Ioc 0 u, log⁺ (u / a) * (p ^ 2 * a ^ (p - 1)) = u ^ p := by
  let g : ℝ → ℝ := fun a ↦ log⁺ (u / a) * (p ^ 2 * a ^ (p - 1))
  let F : ℝ → ℝ := fun a ↦ p * a ^ p * Real.log (u / a) + a ^ p
  let b : ℕ → ℝ := fun n ↦ u / ((n : ℝ) + 2)
  have hb_pos : ∀ n : ℕ, 0 < b n := fun n ↦ div_pos hu (by positivity)
  have hb_lt : ∀ n : ℕ, b n < u := fun n ↦ div_lt_self hu (by linarith)
  have hb_lim : Filter.Tendsto b Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt F (Real.log (u / x) * (p ^ 2 * x ^ (p - 1))) x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hpow : HasDerivAt (fun a : ℝ ↦ a ^ p) (p * x ^ (p - 1)) x := by
      simpa using Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have hlog : HasDerivAt (fun a : ℝ ↦ Real.log (u / a)) (-x⁻¹) x := by
      have h0 : HasDerivAt (fun a : ℝ ↦ Real.log u - Real.log a) (0 - x⁻¹) x :=
        (hasDerivAt_const x (Real.log u)).sub (Real.hasDerivAt_log hx0.ne')
      rw [zero_sub] at h0
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx0] with a ha
      exact Real.log_div hu.ne' ha.ne'
    have hsum := ((hpow.const_mul p).mul hlog).add hpow
    refine hsum.congr_deriv ?_
    have hrpow_inv : x ^ p * x⁻¹ = x ^ (p - 1) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0, sub_eq_add_neg]
    calc
      p * (p * x ^ (p - 1)) * Real.log (u / x) + p * x ^ p * -x⁻¹ + p * x ^ (p - 1)
        = p * (p * x ^ (p - 1)) * Real.log (u / x) - p * (x ^ p * x⁻¹) + p * x ^ (p - 1) := by
          ring
      _ = p * (p * x ^ (p - 1)) * Real.log (u / x) - p * x ^ (p - 1) + p * x ^ (p - 1) := by
          rw [hrpow_inv]
      _ = Real.log (u / x) * (p ^ 2 * x ^ (p - 1)) := by ring
  have hg_eq : ∀ x ∈ Ioc (0 : ℝ) u, g x = Real.log (u / x) * (p ^ 2 * x ^ (p - 1)) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1 : 1 ≤ u / x := (one_le_div hx0).mpr hx.2
    rw [show g x = log⁺ (u / x) * (p ^ 2 * x ^ (p - 1)) from rfl,
      Real.posLog_eq_log (by rw [abs_of_nonneg (div_pos hu hx0).le]; exact h1)]
  have hF_lim : Filter.Tendsto F (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hrpow : Filter.Tendsto (fun a : ℝ ↦ a ^ p) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hc : Filter.Tendsto (fun a : ℝ ↦ a ^ p) (nhds 0) (nhds ((0 : ℝ) ^ p)) :=
        (Real.continuous_rpow_const hp.le).continuousAt.tendsto
      simpa [Real.zero_rpow hp.ne'] using hc.mono_left nhdsWithin_le_nhds
    have hlogpow :
        Filter.Tendsto (fun a : ℝ ↦ Real.log a * a ^ p) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      _root_.tendsto_log_mul_rpow_nhdsGT_zero hp
    have hlim' :
        Filter.Tendsto (fun a : ℝ ↦ p * (Real.log u * a ^ p - Real.log a * a ^ p) + a ^ p)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hsub := ((hrpow.const_mul (Real.log u)).sub hlogpow).const_mul p |>.add hrpow
      simpa using hsub
    refine hlim'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha0 : 0 < a := ha
    simp only [F]
    rw [Real.log_div hu.ne' ha0.ne']
    ring
  have hFb_lim : Filter.Tendsto (fun n ↦ u ^ p - F (b n)) Filter.atTop (nhds (u ^ p)) := by
    have hb_gt : Filter.Tendsto b Filter.atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hb_lim, Filter.Eventually.of_forall hb_pos⟩
    simpa using tendsto_const_nhds.sub (hF_lim.comp hb_gt)
  have hfi : ∀ n : ℕ, IntegrableOn g (Ioc (b n) u) (volume.restrict (Ioc 0 u)) := by
    intro n
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_left (hb_pos n).le)]
    have hcont : ContinuousOn g (Icc (b n) u) := by
      have hlogc : ContinuousOn (fun a : ℝ ↦ Real.log (u / a)) (Icc (b n) u) :=
        ContinuousOn.log (continuousOn_const.div continuousOn_id fun a ha ↦
          ((hb_pos n).trans_le ha.1).ne') fun a ha ↦
            (div_pos hu ((hb_pos n).trans_le ha.1)).ne'
      have hpowc : ContinuousOn (fun a : ℝ ↦ p ^ 2 * a ^ (p - 1)) (Icc (b n) u) :=
        continuousOn_const.mul (continuousOn_id.rpow_const fun a ha ↦
          Or.inl ((hb_pos n).trans_le ha.1).ne')
      exact (hlogc.mul hpowc).congr fun a ha ↦ by
        rcases eq_or_lt_of_le ha.1 with rfl | ha_gt
        · exact hg_eq (b n) ⟨hb_pos n, (hb_lt n).le⟩
        · exact hg_eq a ⟨(hb_pos n).trans ha_gt, ha.2⟩
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_eq : ∀ n : ℕ, ∫ x in Ioc (b n) u, g x ∂(volume.restrict (Ioc 0 u)) = u ^ p - F (b n) :=
    fun n ↦ by
      rw [Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_left (hb_pos n).le),
        ← intervalIntegral.integral_of_le (hb_lt n).le]
      have hIcc : IntervalIntegrable g volume (b n) u :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (hb_lt n).le).mpr (by
          have := hfi n
          rwa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr (Ioc_subset_Ioc_left (hb_pos n).le)] at this)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := g)
        (a := b n) (b := u) (fun x hx ↦ by
          rw [uIcc_of_le (hb_lt n).le] at hx
          have hx0 : 0 < x := (hb_pos n).trans_le hx.1
          rw [hg_eq x ⟨hx0, hx.2⟩]
          exact hderiv x hx0) hIcc
      have hFu : F u = u ^ p := by simp [F, div_self hu.ne']
      rw [hftc, hFu]
  have hcov : AECover (volume.restrict (Ioc 0 u)) Filter.atTop fun n ↦ Ioc (b n) u :=
    aecover_Ioc_of_Ioc hb_lim tendsto_const_nhds
  have hnng : 0 ≤ᵐ[volume.restrict (Ioc 0 u)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg Real.posLog_nonneg (mul_nonneg (sq_nonneg p) (Real.rpow_nonneg hx.1.le _))
  have htend :
      Filter.Tendsto (fun n ↦ ∫ x in Ioc (b n) u, g x ∂(volume.restrict (Ioc 0 u)))
        Filter.atTop (nhds (u ^ p)) :=
    hFb_lim.congr fun n ↦ (hint_eq n).symm
  exact ⟨hcov.integrable_of_integral_tendsto_of_nonneg_ae (u ^ p) hfi hnng htend,
    hcov.integral_eq_of_tendsto_of_nonneg_ae (u ^ p) hnng hfi htend⟩

/-- Layer-cake representation of $u^p$ via $\log^+$: for $p > 0$ and $u \ge 0$,
$u^p = \int_0^\infty \log^+(u/a)\,p^2 a^{p-1}\,da$. -/
theorem integral_posLog_div_mul_rpow {p u : ℝ} (hp : 0 < p) (hu : 0 ≤ u) :
    ∫ a in Set.Ioi (0 : ℝ), log⁺ (u / a) * (p ^ 2 * a ^ (p - 1)) = u ^ p := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [Real.zero_rpow hp.ne']
  obtain ⟨hint_Ioc, heq_Ioc⟩ := integrableOn_and_integral_posLog_div_mul_rpow hp hu_pos
  have hzero_Ioi : Set.EqOn (fun a : ℝ ↦ log⁺ (u / a) * (p ^ 2 * a ^ (p - 1))) 0 (Ioi u) := by
    intro a ha
    have ha0 : 0 < a := hu_pos.trans ha
    have hle : |u / a| ≤ 1 := by
      rw [abs_of_nonneg (div_pos hu_pos ha0).le]
      exact (div_le_one ha0).mpr ha.le
    simp [(Real.posLog_eq_zero_iff _).mpr hle]
  have hint_Ioi : IntegrableOn (fun a : ℝ ↦ log⁺ (u / a) * (p ^ 2 * a ^ (p - 1))) (Ioi u) :=
    (integrableOn_zero.congr_fun (fun a ha ↦ (hzero_Ioi ha).symm) measurableSet_Ioi)
  have hint_zero : ∫ a in Ioi u, log⁺ (u / a) * (p ^ 2 * a ^ (p - 1)) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hzero_Ioi]
    simp
  rw [← Ioc_union_Ioi_eq_Ioi hu_pos.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Ioc hint_Ioi,
    heq_Ioc, hint_zero, add_zero]

private lemma integrableOn_and_circleAverage_rpow_eq {p : ℝ} (hp : 0 < p)
    (f : LaurentPolynomial ℂ) :
    IntegrableOn
      (fun a : ℝ ↦
        Real.circleAverage (fun z ↦ log⁺ ‖evalComplex f z / a‖) 0 1 * (p ^ 2 * a ^ (p - 1)))
      (Set.Ioi 0) ∧
    Real.circleAverage (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1 =
      ∫ a in Set.Ioi (0 : ℝ),
        Real.circleAverage (fun z ↦ log⁺ ‖evalComplex f z / a‖) 0 1 *
          (p ^ 2 * a ^ (p - 1)) := by
  let M : ℝ := trigCircleSupNorm f
  have hM0 : 0 ≤ M := trigCircleSupNorm_nonneg f
  have hM1_pos : 0 < M + 1 := by linarith
  let H : ℝ → ℝ → ℝ :=
    fun θ a ↦ log⁺ (‖evalComplex f (circleMap 0 1 θ)‖ / a) * (p ^ 2 * a ^ (p - 1))
  have hH_zero_above : ∀ θ : ℝ, ∀ a ∈ Ioi (M + 1), H θ a = 0 := by
    intro θ a ha
    have ha0 : 0 < a := hM1_pos.trans ha
    have hv : ‖evalComplex f (circleMap 0 1 θ)‖ ≤ M :=
      norm_evalComplex_le_trigCircleSupNorm (circleMap_mem_sphere (0 : ℂ) one_pos.le θ)
    have hle : |‖evalComplex f (circleMap 0 1 θ)‖ / a| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (norm_nonneg _) ha0.le)]
      exact (div_le_one ha0).mpr (hv.trans (by linarith [mem_Ioi.mp ha]))
    simp [H, (Real.posLog_eq_zero_iff _).mpr hle]
  have hH_eq_Ioc : ∀ θ : ℝ,
      ∫ a in Ioi (0 : ℝ), H θ a = ∫ a in Ioc (0 : ℝ) (M + 1), H θ a := by
    intro θ
    have hv : ‖evalComplex f (circleMap 0 1 θ)‖ ≤ M :=
      norm_evalComplex_le_trigCircleSupNorm (circleMap_mem_sphere (0 : ℂ) one_pos.le θ)
    have hD_int : IntegrableOn (fun a : ℝ ↦ log⁺ ((M + 1) / a) * (p ^ 2 * a ^ (p - 1)))
        (Ioc 0 (M + 1)) :=
      (integrableOn_and_integral_posLog_div_mul_rpow hp hM1_pos).1
    have hH_cont : ContinuousOn (fun a : ℝ ↦ H θ a) (Ioc 0 (M + 1)) := by
      have hdiv : ContinuousOn (fun a : ℝ ↦ ‖evalComplex f (circleMap 0 1 θ)‖ / a)
          (Ioc 0 (M + 1)) :=
        continuousOn_const.div continuousOn_id fun a (ha : a ∈ Ioc 0 (M + 1)) ↦ ha.1.ne'
      have hlogc : ContinuousOn (fun a : ℝ ↦ log⁺ (‖evalComplex f (circleMap 0 1 θ)‖ / a))
          (Ioc 0 (M + 1)) :=
        Real.continuous_posLog.continuousOn.comp hdiv fun _ _ ↦ mem_univ _
      have hpowc : ContinuousOn (fun a : ℝ ↦ p ^ 2 * a ^ (p - 1)) (Ioc 0 (M + 1)) :=
        continuousOn_const.mul
          (continuousOn_id.rpow_const fun a (ha : a ∈ Ioc 0 (M + 1)) ↦ Or.inl ha.1.ne')
      exact hlogc.mul hpowc
    have hH_Ioc : IntegrableOn (fun a : ℝ ↦ H θ a) (Ioc 0 (M + 1)) := by
      refine hD_int.mono' (hH_cont.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      have ha0 : 0 < a := ha.1
      have h0 : 0 ≤ H θ a :=
        mul_nonneg Real.posLog_nonneg (mul_nonneg (sq_nonneg p) (Real.rpow_nonneg ha0.le _))
      rw [Real.norm_of_nonneg h0]
      have hdiv : ‖evalComplex f (circleMap 0 1 θ)‖ / a ≤ (M + 1) / a :=
        div_le_div_of_nonneg_right (hv.trans (by linarith)) ha0.le
      have hnn : -1 ≤ ‖evalComplex f (circleMap 0 1 θ)‖ / a :=
        le_trans (by norm_num : (-1 : ℝ) ≤ 0) (div_nonneg (norm_nonneg _) ha0.le)
      exact mul_le_mul_of_nonneg_right (Real.posLog_le_posLog hnn hdiv)
        (mul_nonneg (sq_nonneg p) (Real.rpow_nonneg ha0.le _))
    have hH_Ioi : IntegrableOn (fun a : ℝ ↦ H θ a) (Ioi (M + 1)) :=
      integrableOn_zero.congr_fun (fun a ha ↦ (hH_zero_above θ a ha).symm) measurableSet_Ioi
    have hzero : ∫ a in Ioi (M + 1), H θ a = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (hH_zero_above θ)]
      simp
    rw [← Ioc_union_Ioi_eq_Ioi hM1_pos.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hH_Ioc hH_Ioi,
      hzero, add_zero]
  have hprod : IntegrableOn (Function.uncurry H) (uIoc 0 (2 * π) ×ˢ uIoc 0 (M + 1)) := by
    let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
    let ν : Measure ℝ := volume.restrict (Ioc 0 (M + 1))
    have hfin : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      dsimp only [μ]
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have hne : ∀ θ : ℝ, circleMap 0 1 θ ≠ 0 :=
      fun θ ↦ circleMap_ne_center (zero_ne_one' ℝ).symm
    have hH_cont : ContinuousOn (Function.uncurry H) (Ioc 0 (2 * π) ×ˢ Ioc 0 (M + 1)) := by
      have hev : Continuous fun θ : ℝ ↦ ‖evalComplex f (circleMap 0 1 θ)‖ :=
        ((continuousOn_evalComplex f).comp_continuous (continuous_circleMap 0 1) hne).norm
      have hdiv : ContinuousOn (fun q : ℝ × ℝ ↦ ‖evalComplex f (circleMap 0 1 q.1)‖ / q.2)
          (Ioc 0 (2 * π) ×ˢ Ioc 0 (M + 1)) :=
        (hev.comp continuous_fst).continuousOn.div continuousOn_snd
          fun q (hq : q ∈ Ioc 0 (2 * π) ×ˢ Ioc 0 (M + 1)) ↦ hq.2.1.ne'
      have hposlog : ContinuousOn
          (fun q : ℝ × ℝ ↦ log⁺ (‖evalComplex f (circleMap 0 1 q.1)‖ / q.2))
          (Ioc 0 (2 * π) ×ˢ Ioc 0 (M + 1)) :=
        Real.continuous_posLog.continuousOn.comp hdiv fun _ _ ↦ mem_univ _
      have hpow : ContinuousOn (fun q : ℝ × ℝ ↦ p ^ 2 * q.2 ^ (p - 1))
          (Ioc 0 (2 * π) ×ˢ Ioc 0 (M + 1)) :=
        continuousOn_const.mul (continuousOn_snd.rpow_const
          fun q (hq : q ∈ Ioc 0 (2 * π) ×ˢ Ioc 0 (M + 1)) ↦ Or.inl hq.2.1.ne')
      exact hposlog.mul hpow
    have hsm : AEStronglyMeasurable (Function.uncurry H) (μ.prod ν) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hH_cont.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
    let D : ℝ → ℝ := fun a ↦ log⁺ ((M + 1) / a) * (p ^ 2 * a ^ (p - 1))
    have hD_int : Integrable D ν := (integrableOn_and_integral_posLog_div_mul_rpow hp hM1_pos).1
    have hD_prod : Integrable (fun q : ℝ × ℝ ↦ D q.2) (μ.prod ν) := hD_int.comp_snd μ
    rw [Set.uIoc_of_le Real.two_pi_pos.le, Set.uIoc_of_le hM1_pos.le, IntegrableOn,
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    refine hD_prod.mono' hsm ?_
    have hae : ∀ᵐ q ∂(μ.prod ν), q ∈ Ioc 0 (2 * π) ×ˢ Ioc 0 (M + 1) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hae] with q hq
    have ha0 : 0 < q.2 := hq.2.1
    have h0 : 0 ≤ H q.1 q.2 :=
      mul_nonneg Real.posLog_nonneg (mul_nonneg (sq_nonneg p) (Real.rpow_nonneg ha0.le _))
    change ‖H q.1 q.2‖ ≤ D q.2
    rw [Real.norm_of_nonneg h0]
    have hv : ‖evalComplex f (circleMap 0 1 q.1)‖ ≤ M :=
      norm_evalComplex_le_trigCircleSupNorm (circleMap_mem_sphere (0 : ℂ) one_pos.le q.1)
    have hdiv : ‖evalComplex f (circleMap 0 1 q.1)‖ / q.2 ≤ (M + 1) / q.2 :=
      div_le_div_of_nonneg_right (hv.trans (by linarith)) ha0.le
    have hnn : -1 ≤ ‖evalComplex f (circleMap 0 1 q.1)‖ / q.2 :=
      le_trans (by norm_num : (-1 : ℝ) ≤ 0) (div_nonneg (norm_nonneg _) ha0.le)
    exact mul_le_mul_of_nonneg_right (Real.posLog_le_posLog hnn hdiv)
      (mul_nonneg (sq_nonneg p) (Real.rpow_nonneg ha0.le _))
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap hprod
  have hinner_avg : ∀ a ∈ Ioc (0 : ℝ) (M + 1),
      (2 * π)⁻¹ * ∫ θ in 0..2 * π, H θ a =
        Real.circleAverage (fun z ↦ log⁺ ‖evalComplex f z / a‖) 0 1 * (p ^ 2 * a ^ (p - 1)) := by
    intro a ha
    have ha0 : 0 < a := ha.1
    have hcongr : (fun θ ↦ H θ a) =
        fun θ ↦ log⁺ ‖evalComplex f (circleMap 0 1 θ) / a‖ * (p ^ 2 * a ^ (p - 1)) := by
      ext θ
      simp only [H, norm_div, Complex.norm_of_nonneg ha0.le]
    rw [hcongr, intervalIntegral.integral_mul_const, ← mul_assoc, Real.circleAverage_def,
      smul_eq_mul]
  let G : ℝ → ℝ :=
    fun a ↦ Real.circleAverage (fun z ↦ log⁺ ‖evalComplex f z / a‖) 0 1 * (p ^ 2 * a ^ (p - 1))
  have hG_eq_above : ∀ a ∈ Ioi (M + 1), G a = 0 := by
    intro a ha
    have ha0 : 0 < a := hM1_pos.trans ha
    have havg0 : Real.circleAverage (fun z ↦ log⁺ ‖evalComplex f z / a‖) 0 1 = 0 := by
      refine Real.circleAverage_const_on_circle fun z hz ↦ ?_
      rw [abs_one] at hz
      have hv : ‖evalComplex f z‖ ≤ M := norm_evalComplex_le_trigCircleSupNorm hz
      have hle : |‖evalComplex f z / (a : ℂ)‖| ≤ 1 := by
        rw [norm_div, Complex.norm_of_nonneg ha0.le, abs_of_nonneg (div_nonneg (norm_nonneg _)
          ha0.le)]
        exact (div_le_one ha0).mpr (hv.trans (by linarith [mem_Ioi.mp ha]))
      exact (Real.posLog_eq_zero_iff _).mpr hle
    change Real.circleAverage (fun z ↦ log⁺ ‖evalComplex f z / a‖) 0 1 * (p ^ 2 * a ^ (p - 1)) = 0
    rw [havg0, zero_mul]
  have hG_Ioc : IntegrableOn G (Ioc 0 (M + 1)) := by
    have hprod_int : Integrable (fun a ↦ ∫ θ in 0..2 * π, H θ a)
        (volume.restrict (Ioc 0 (M + 1))) := by
      rw [IntegrableOn, Set.uIoc_of_le Real.two_pi_pos.le, Set.uIoc_of_le hM1_pos.le,
        Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hprod
      have h := hprod.integral_prod_right
      refine h.congr (ae_of_all _ fun a ↦ ?_)
      simp only [← intervalIntegral.integral_of_le Real.two_pi_pos.le, Function.uncurry]
    have hG_int : Integrable (fun a ↦ (2 * π)⁻¹ * ∫ θ in 0..2 * π, H θ a)
        (volume.restrict (Ioc 0 (M + 1))) :=
      hprod_int.const_mul _
    exact IntegrableOn.congr_fun hG_int (fun a ha ↦ hinner_avg a ha) measurableSet_Ioc
  have hG_Ioi : IntegrableOn G (Ioi (M + 1)) :=
    integrableOn_zero.congr_fun (fun a ha ↦ (hG_eq_above a ha).symm) measurableSet_Ioi
  have hG_zero : ∫ a in Ioi (M + 1), G a = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hG_eq_above]
    simp
  have hG_int_full : IntegrableOn G (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hM1_pos.le]
    exact hG_Ioc.union hG_Ioi
  refine ⟨hG_int_full, ?_⟩
  calc
    Real.circleAverage (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1
      = (2 * π)⁻¹ * ∫ θ in 0..2 * π, ‖evalComplex f (circleMap 0 1 θ)‖ ^ p := by
        rw [Real.circleAverage_def, smul_eq_mul]
    _ = (2 * π)⁻¹ * ∫ θ in 0..2 * π, ∫ a in Ioi (0 : ℝ), H θ a := by
        refine congrArg ((2 * π)⁻¹ * ·) (intervalIntegral.integral_congr fun θ _ ↦ ?_)
        exact (integral_posLog_div_mul_rpow hp (norm_nonneg _)).symm
    _ = (2 * π)⁻¹ * ∫ θ in 0..2 * π, ∫ a in 0..(M + 1), H θ a := by
        refine congrArg ((2 * π)⁻¹ * ·) (intervalIntegral.integral_congr fun θ _ ↦ ?_)
        rw [intervalIntegral.integral_of_le hM1_pos.le, hH_eq_Ioc θ]
    _ = (2 * π)⁻¹ * ∫ a in 0..(M + 1), ∫ θ in 0..2 * π, H θ a := by
        rw [hswap]
    _ = ∫ a in 0..(M + 1), (2 * π)⁻¹ * ∫ θ in 0..2 * π, H θ a := by
        rw [intervalIntegral.integral_const_mul]
    _ = ∫ a in Ioc 0 (M + 1), G a := by
        rw [intervalIntegral.integral_of_le hM1_pos.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun a ha ↦ hinner_avg a ha
    _ = ∫ a in Ioi (0 : ℝ), G a := by
        rw [← Ioc_union_Ioi_eq_Ioi hM1_pos.le,
          setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hG_Ioc hG_Ioi,
          hG_zero, add_zero]

/-- For $0 < p$ and any complex Laurent polynomial `f`, the weighted circular $\log^+$ profile
$a \mapsto \bigl(\frac{1}{2\pi}\int_0^{2\pi} \log^+ |f(e^{it})/a|\,dt\bigr)\,p^2 a^{p-1}$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_circleAverage_posLog_mul_rpow {p : ℝ} (hp : 0 < p)
    (f : LaurentPolynomial ℂ) :
    IntegrableOn
      (fun a : ℝ ↦
        Real.circleAverage (fun z ↦ log⁺ ‖evalComplex f z / a‖) 0 1 * (p ^ 2 * a ^ (p - 1)))
      (Set.Ioi 0) :=
  (integrableOn_and_circleAverage_rpow_eq hp f).1

/-- Fubini/Tonelli swap representing the unit-circle $L^p$ moment of `evalComplex f` via the
circular averages of $\log^+ |f(z)/a|$:
$\frac{1}{2\pi}\int_0^{2\pi} |f(e^{it})|^p\,dt = \int_0^\infty \bigl(\frac{1}{2\pi}\int_0^{2\pi}
\log^+ |f(e^{it})/a|\,dt\bigr)\,p^2 a^{p-1}\,da$. -/
theorem circleAverage_rpow_eq_integral_circleAverage_posLog {p : ℝ} (hp : 0 < p)
    (f : LaurentPolynomial ℂ) :
    Real.circleAverage (fun z ↦ ‖evalComplex f z‖ ^ p) 0 1 =
      ∫ a in Set.Ioi (0 : ℝ),
        Real.circleAverage (fun z ↦ log⁺ ‖evalComplex f z / a‖) 0 1 *
          (p ^ 2 * a ^ (p - 1)) :=
  (integrableOn_and_circleAverage_rpow_eq hp f).2

end Papers.arxiv_1904_11887

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "Generalized Fourier
   transform applied to fractional derivatives and Quantum Statistics Distributions",
   arXiv:1912.11614 (v1), https://arxiv.org/abs/1912.11614. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_1912_11614.Basic

import PaperLib.Probability.Moments.FourierTailMoments
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Generalized Fourier Transforms of Power Functions

This module formalizes Section II (and the inverse-power derivative transforms of Eqs. (46)–(47)
in Section IV) of Cyril Belardinelli, *Generalized Fourier transform applied to fractional
derivatives and Quantum Statistics Distributions* (`arXiv:1912.11614v1`), establishing the
physics-normalized one-dimensional Fourier transforms of integer and half-integer power-law
functions in `𝓢'(ℝ, ℂ)` and via Abel-regularized improper integrals.

## Main declarations

* `Papers.arxiv_1912_11614.fourierPhysCLM_heavisideReal`,
  `Papers.arxiv_1912_11614.fourierPhysCLM_heavisideNegReal`: physics-normalized Fourier
  transforms of the Heaviside step functions $\Theta(x)$ and $\Theta(-x)$.
* `Papers.arxiv_1912_11614.fourierPhysCLM_pow_mul_heavisideReal`,
  `Papers.arxiv_1912_11614.fourierPhysCLM_monomial`: Fourier transforms of $x^n \Theta(x)$ and
  monomials $x^n$ for $n \in \mathbb{N}_0$.
* `Papers.arxiv_1912_11614.fourierPhysCLM_sgnDist`,
  `Papers.arxiv_1912_11614.fourierPhysCLM_pvInvReal`,
  `Papers.arxiv_1912_11614.dirichlet_discontinuous_integral`: Fourier transforms of
  $\mathrm{sgn}(x)$ and $\mathrm{pv}(1/x)$, and Dirichlet's discontinuous integral.
* `Papers.arxiv_1912_11614.invPowDist`, `Papers.arxiv_1912_11614.derivCLM_invPowDist`,
  `Papers.arxiv_1912_11614.fourierPhysCLM_invPowDist`,
  `Papers.arxiv_1912_11614.iterated_derivCLM_invPowDist`,
  `Papers.arxiv_1912_11614.fourierPhysCLM_iterated_derivCLM_invPowDist`: principal-value inverse
  power distributions $\mathrm{pv}(x^{-n})$ ($n \ge 1$), their derivative recurrences, and their
  Fourier transforms (including $m$-th derivatives).
* `Papers.arxiv_1912_11614.integral_Ioi_cpow_mul_cexp_neg_mul`,
  `Papers.arxiv_1912_11614.tendsto_integral_rpow_exp_halfLine`,
  `Papers.arxiv_1912_11614.tendsto_integral_halfIntPow_halfLine`,
  `Papers.arxiv_1912_11614.tendsto_integral_halfIntPow_pos_freq`,
  `Papers.arxiv_1912_11614.tendsto_integral_halfIntPow_neg_freq`: Abel-damped half-line
  complex-power Laplace-Fourier integrals and symmetric full-line half-integer power transforms.

## Source correspondence

* `Generalized_Fourier_Fresnel.tex` (`arXiv:1912.11614v1`), Section II and Section IV:
  * Section II.A, Eqs. (2)–(6): `fourierPhysCLM_heavisideReal`, `fourierPhysCLM_heavisideNegReal`.
  * Section II.A, Eqs. (7)–(8): `fourierPhysCLM_pow_mul_heavisideReal`, `fourierPhysCLM_monomial`.
  * Section II.B, Eqs. (10)–(13): `fourierPhysCLM_sgnDist`, `fourierPhysCLM_pvInvReal`,
    `dirichlet_discontinuous_integral`.
  * Section II.B, Eqs. (14)–(16): `invPowDist`, `derivCLM_invPowDist`, `fourierPhysCLM_invPowDist`.
  * Section IV, Eqs. (46)–(47): `fourierPhysCLM_iterated_derivCLM_invPowDist`,
    `iterated_derivCLM_invPowDist`.
  * Section II.C, Eqs. (17)–(19): `tendsto_integral_rpow_exp_halfLine`,
    `tendsto_integral_halfIntPow_halfLine`, `tendsto_integral_halfIntPow_pos_freq`,
    `tendsto_integral_halfIntPow_neg_freq`.

## Formalization notes

* In Eq. (13), the right-hand side is typeset as $i\pi\,\mathrm{sgn}(x)$ rather than
  $i\pi\,\mathrm{sgn}(k)$, where $x$ is the dummy integration variable and $k$ is the frequency
  parameter; `dirichlet_discontinuous_integral` uses `Real.sign k`.
* In Eq. (15), the intermediate case $n = 2$ omits a minus sign (writing $k\pi\,\mathrm{sgn}(k)$
  rather than $-k\pi\,\mathrm{sgn}(k)$); the general formula in Eq. (16) and
  `fourierPhysCLM_invPowDist` give the exact coefficient $\pi / (i^n (n - 1)!)$ (hence $-\pi k
  \,\mathrm{sgn}(k)$ at $n = 2$).
* In Eq. (46), the factor $\mathrm{sgn}(k)$ from Eq. (16) is omitted;
  `fourierPhysCLM_iterated_derivCLM_invPowDist` includes `sgnDist`.
* In Eqs. (17)–(19), the regularization limit is typeset as $\lim_{\epsilon \to \infty}$ rather
  than $\lim_{\epsilon \to 0^+}$, and convergence at $x = 0$ requires $\mathrm{Re}\,\alpha > -1$
  (hence $n \ge -1$ for $\alpha = n + 1/2$).
* In Eq. (19), the damping factor on $(-\infty, \infty)$ is typeset as $e^{-ikx - \epsilon x}$
  (which diverges as $x \to -\infty$ for $\epsilon > 0$) and the right-hand side is stated as
  $2\Gamma(n + 3/2)(ik)^{-n - 3/2}$ for all $k$; under symmetric Abel damping
  $e^{-ikx - \epsilon |x|}$ and the principal branch of $x^{n + 1/2}$, the limit equals
  $2\Gamma(n + 3/2)(ik)^{-n - 3/2}$ when $k > 0$ (`tendsto_integral_halfIntPow_pos_freq`) and $0$
  when $k < 0$ (`tendsto_integral_halfIntPow_neg_freq`).
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff NNReal Real SchwartzMap Topology

namespace Papers.arxiv_1912_11614

/-! ### Helper lemmas for iterated operators and reflection -/

private lemma iterate_clm_sub (T : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ)) (n : ℕ) (u v : 𝓢'(ℝ, ℂ)) :
    T^[n] (u - v) = T^[n] u - T^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', map_sub, ih]

private lemma iterate_clm_smul (T : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ)) (n : ℕ) (c : ℂ) (u : 𝓢'(ℝ, ℂ)) :
    T^[n] (c • u) = c • T^[n] u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', map_smul, ih]

private lemma iterate_clm_neg (T : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ)) (n : ℕ) (u : 𝓢'(ℝ, ℂ)) :
    T^[n] (-u) = -T^[n] u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', map_neg, ih]

private lemma reflectTemperedCLM_delta_zero :
    reflectTemperedCLM (TemperedDistribution.delta (0 : ℝ)) =
      TemperedDistribution.delta (0 : ℝ) := by
  ext φ; simp

private lemma reflectTemperedCLM_iterated_derivCLM (n : ℕ) (u : 𝓢'(ℝ, ℂ)) :
    reflectTemperedCLM ((TemperedDistribution.derivCLM ℂ)^[n] u) =
      (-1 : ℂ) ^ n • ((TemperedDistribution.derivCLM ℂ)^[n] (reflectTemperedCLM u)) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    calc reflectTemperedCLM ((TemperedDistribution.derivCLM ℂ)^[n + 1] u)
        = reflectTemperedCLM
            (TemperedDistribution.derivCLM ℂ ((TemperedDistribution.derivCLM ℂ)^[n] u)) := by
          rw [Function.iterate_succ_apply']
      _ = -(TemperedDistribution.derivCLM ℂ
            (reflectTemperedCLM ((TemperedDistribution.derivCLM ℂ)^[n] u))) := by
          rw [derivCLM_reflectTemperedCLM, neg_neg]
      _ = -(TemperedDistribution.derivCLM ℂ
            ((-1 : ℂ) ^ n • ((TemperedDistribution.derivCLM ℂ)^[n] (reflectTemperedCLM u)))) := by
          rw [ih]
      _ = (-1 : ℂ) ^ (n + 1) •
            ((TemperedDistribution.derivCLM ℂ)^[n + 1] (reflectTemperedCLM u)) := by
          rw [map_smul, ← Function.iterate_succ_apply' (TemperedDistribution.derivCLM ℂ) n
            (reflectTemperedCLM u), ← neg_smul, pow_succ', neg_one_mul]

/-! ### Section II.A: Fourier transforms of `f(x) = x^n, n ∈ ℕ₀` (Eqs. (2)–(8)) -/

private lemma intervalIntegral_cexp_neg_I_mul (k R : ℝ) :
    ∫ x in (0 : ℝ)..R, Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) =
      ((R * Real.sinc (k * R) : ℝ) : ℂ) -
        Complex.I * if k = 0 then (0 : ℂ) else (((1 - Real.cos (k * R)) / k : ℝ) : ℂ) := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hkc : (-Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hk)
    have heq : (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ))) =
        fun x : ℝ ↦ Complex.exp ((-Complex.I * (k : ℂ)) * (x : ℂ)) :=
      funext fun x ↦ by ring_nf
    rw [heq, integral_exp_mul_complex hkc, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      ite_eq_right hk]
    have hexp : Complex.exp ((-Complex.I * (k : ℂ)) * (R : ℂ)) =
        (Real.cos (k * R) : ℂ) - Complex.I * (Real.sin (k * R) : ℂ) := by
      have harg : (-Complex.I * (k : ℂ)) * (R : ℂ) = ((-(k * R) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    by_cases hR : R = 0
    · subst hR; simp
    · rw [hexp, Real.sinc_of_ne_zero (mul_ne_zero hk hR)]
      push_cast
      have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
      have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      field_simp [hk', hR', Complex.I_ne_zero]
      linear_combination (1 - Complex.cos ((k : ℂ) * (R : ℂ))) * hI2

private lemma sinc_primitive_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |∫ t in (0 : ℝ)..y, Real.sinc t| ≤ M := by
  obtain ⟨T₀, hT₀⟩ :=
    (Metric.tendsto_atTop.mp MeasureTheory.tendsto_intervalIntegral_sinc_atTop) 1 zero_lt_one
  let T₁ : ℝ := max 0 T₀
  have hcont : Continuous (fun T : ℝ ↦ |∫ t in (0 : ℝ)..T, Real.sinc t|) :=
    (intervalIntegral.continuous_primitive
      (fun a b ↦ Real.continuous_sinc.intervalIntegrable a b) 0).abs
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_max_left 0 T₀)) hcont.continuousOn
  let M₁ := |∫ t in (0 : ℝ)..t_max, Real.sinc t|
  refine ⟨max M₁ (Real.pi / 2 + 1), le_trans (abs_nonneg _) (le_max_left _ _), fun y ↦ ?_⟩
  have habs_nonneg :
      ∀ T : ℝ, 0 ≤ T → |∫ t in (0 : ℝ)..T, Real.sinc t| ≤ max M₁ (Real.pi / 2 + 1) := by
    intro T hT
    by_cases hle : T ≤ T₁
    · exact (ht_max ⟨hT, hle⟩).trans (le_max_left _ _)
    · push Not at hle
      have hdist := hT₀ T ((le_max_right 0 T₀).trans hle.le)
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist
      have habs : |∫ t in (0 : ℝ)..T, Real.sinc t| ≤ Real.pi / 2 + 1 :=
        abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith⟩
      exact habs.trans (le_max_right _ _)
  rcases le_total 0 y with hy | hy
  · exact habs_nonneg y hy
  · have hneg : ∫ t in (0 : ℝ)..y, Real.sinc t = -(∫ t in (0 : ℝ)..(-y), Real.sinc t) := by
      have hcomp := intervalIntegral.integral_comp_neg (f := Real.sinc) (a := 0) (b := -y)
      simp only [Real.sinc_neg, neg_neg, neg_zero] at hcomp
      rw [hcomp, intervalIntegral.integral_symm y 0]
    rw [hneg, abs_neg]
    exact habs_nonneg (-y) (neg_nonneg.mpr hy)

private lemma hasDerivAt_ofReal_sinc_primitive (R k : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (((∫ t in (0 : ℝ)..(x * R), Real.sinc t) : ℝ) : ℂ))
      ((R * Real.sinc (k * R) : ℝ) : ℂ) k := by
  let S : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, Real.sinc t
  have h1 : HasDerivAt S (Real.sinc (k * R)) (k * R) :=
    intervalIntegral.integral_hasDerivAt_right
      (Real.continuous_sinc.intervalIntegrable 0 (k * R))
      (Real.continuous_sinc.stronglyMeasurableAtFilter _ _)
      Real.continuous_sinc.continuousAt
  have h2 : HasDerivAt (fun x : ℝ ↦ x * R) R k := by
    simpa using (hasDerivAt_id k).mul_const R
  have h3 : HasDerivAt (fun x : ℝ ↦ S (x * R)) (Real.sinc (k * R) * R) k := by
    simpa [Function.comp_def] using h1.comp k h2
  have h4 : HasDerivAt (fun x : ℝ ↦ ((S (x * R) : ℝ) : ℂ))
      (((Real.sinc (k * R) * R : ℝ) : ℂ)) k :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt k h3
  simpa [S, mul_comm] using h4

private lemma tendsto_integral_sinc_mul_schwartz (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun R : ℝ ↦ ∫ k : ℝ, ((R * Real.sinc (k * R) : ℝ) : ℂ) * φ k)
      atTop (𝓝 ((Real.pi : ℂ) * φ 0)) := by
  let S : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, Real.sinc t
  let φ' : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ φ
  have hφ'_eq : ∀ k : ℝ, HasDerivAt (φ : ℝ → ℂ) (φ' k) k := fun k ↦ by
    have hd : (φ' : ℝ → ℂ) k = deriv (φ : ℝ → ℂ) k := by
      change (∂_{(1 : ℝ)} φ) k = deriv (φ : ℝ → ℂ) k
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
    rw [hd]
    exact φ.hasDerivAt k
  obtain ⟨M, _, hM⟩ := sinc_primitive_bound
  have hS_cont : Continuous S := intervalIntegral.continuous_primitive
    (fun a b ↦ Real.continuous_sinc.intervalIntegrable a b) 0
  have hibp : ∀ R : ℝ, ∫ k : ℝ, ((R * Real.sinc (k * R) : ℝ) : ℂ) * φ k =
      -∫ k : ℝ, ((S (k * R) : ℝ) : ℂ) * φ' k := by
    intro R
    have hprod_deriv : ∀ k : ℝ, HasDerivAt (fun x : ℝ ↦ ((S (x * R) : ℝ) : ℂ) * φ x)
        (((R * Real.sinc (k * R) : ℝ) : ℂ) * φ k + ((S (k * R) : ℝ) : ℂ) * φ' k) k :=
      fun k ↦ (hasDerivAt_ofReal_sinc_primitive R k).mul (hφ'_eq k)
    have h1_int : Integrable (fun k : ℝ ↦ ((R * Real.sinc (k * R) : ℝ) : ℂ) * φ k) := by
      refine φ.integrable.bdd_mul (c := |R|) ?_ (Eventually.of_forall fun k ↦ ?_)
      · exact (Complex.continuous_ofReal.comp
          (continuous_const.mul (Real.continuous_sinc.comp (continuous_id.mul continuous_const)))
          ).aestronglyMeasurable
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
    have h2_int : Integrable (fun k : ℝ ↦ ((S (k * R) : ℝ) : ℂ) * φ' k) := by
      refine φ'.integrable.bdd_mul (c := M) ?_ (Eventually.of_forall fun k ↦ ?_)
      · exact (Complex.continuous_ofReal.comp
          (hS_cont.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact hM (k * R)
    have hlim_zero : ∀ l : Filter ℝ, l ≤ cocompact ℝ →
        Tendsto (fun k : ℝ ↦ ((S (k * R) : ℝ) : ℂ) * φ k) l (𝓝 0) := fun l hl ↦ by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (g := fun k : ℝ ↦ M * ‖φ k‖) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM (k * R)) (norm_nonneg _)
      · simpa using ((tendsto_zero_iff_norm_tendsto_zero.mp
          (φ.tendsto_cocompact.mono_left hl)).const_mul M)
    have hzero : ∫ k : ℝ, (((R * Real.sinc (k * R) : ℝ) : ℂ) * φ k +
        ((S (k * R) : ℝ) : ℂ) * φ' k) = 0 := by
      simpa using integral_of_hasDerivAt_of_tendsto hprod_deriv (h1_int.add h2_int)
        (hlim_zero atBot atBot_le_cocompact) (hlim_zero atTop atTop_le_cocompact)
    rw [integral_add h1_int h2_int] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hdct : Tendsto (fun R : ℝ ↦ ∫ k : ℝ, ((S (k * R) : ℝ) : ℂ) * φ' k) atTop
      (𝓝 (∫ k : ℝ, ((if 0 < k then Real.pi / 2 else -(Real.pi / 2) : ℝ) : ℂ) * φ' k)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k : ℝ ↦ M * ‖φ' k‖)
      (Eventually.of_forall fun R ↦ ?_)
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun k ↦ ?_)
      (φ'.integrable.norm.const_mul M) ?_
    · exact ((Complex.continuous_ofReal.comp
        (hS_cont.comp (continuous_id.mul continuous_const))).mul φ'.continuous).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · have hne : ∀ᵐ k ∂volume, k ≠ (0 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [hne] with k hk
      rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · simp only [not_lt.mpr hk_neg.le, ↓reduceIte]
        have hlim : Tendsto (fun R : ℝ ↦ S (k * R)) atTop (𝓝 (-(Real.pi / 2))) := by
          have hneg : ∀ R : ℝ, S (k * R) = -S ((-k) * R) := fun R ↦ by
            dsimp only [S]
            have hcomp :=
              intervalIntegral.integral_comp_neg (f := Real.sinc) (a := 0) (b := (-k) * R)
            have hneg_arg : -((-k) * R) = k * R := by ring
            simp only [Real.sinc_neg, neg_zero] at hcomp
            rw [hneg_arg, intervalIntegral.integral_symm 0 (k * R)] at hcomp
            linarith
          simp_rw [hneg]
          exact (MeasureTheory.tendsto_intervalIntegral_sinc_atTop.comp
            (tendsto_id.const_mul_atTop (neg_pos.mpr hk_neg))).neg
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim).mul_const _
      · exact (hk rfl).elim
      · simp only [hk_pos, ↓reduceIte]
        have hlim : Tendsto (fun R : ℝ ↦ S (k * R)) atTop (𝓝 (Real.pi / 2)) :=
          MeasureTheory.tendsto_intervalIntegral_sinc_atTop.comp (tendsto_id.const_mul_atTop hk_pos)
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim).mul_const _
  have hlim_val : -(∫ k : ℝ, ((if 0 < k then Real.pi / 2 else -(Real.pi / 2) : ℝ) : ℂ) * φ' k) =
      (Real.pi : ℂ) * φ 0 := by
    have hsplit_int : Integrable (fun k : ℝ ↦
        ((if 0 < k then Real.pi / 2 else -(Real.pi / 2) : ℝ) : ℂ) * φ' k) := by
      refine φ'.integrable.bdd_mul (c := Real.pi / 2) ?_ (Eventually.of_forall fun k ↦ ?_)
      · refine Complex.continuous_ofReal.comp_aestronglyMeasurable ?_
        exact (Measurable.ite (measurableSet_Ioi (a := (0 : ℝ)))
          (measurable_const : Measurable (fun _ : ℝ ↦ Real.pi / 2))
          (measurable_const : Measurable (fun _ : ℝ ↦ -(Real.pi / 2)))).aestronglyMeasurable
      · rw [Complex.norm_real, Real.norm_eq_abs]
        split_ifs
        · exact (abs_of_pos (half_pos Real.pi_pos)).le
        · rw [abs_neg]; exact (abs_of_pos (half_pos Real.pi_pos)).le
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hsplit_int.integrableOn hsplit_int.integrableOn]
    have hleft : ∫ k in Set.Iic (0 : ℝ),
        ((if 0 < k then Real.pi / 2 else -(Real.pi / 2) : ℝ) : ℂ) * φ' k =
        -((Real.pi / 2 : ℝ) : ℂ) * φ 0 := by
      have hcongr : ∫ k in Set.Iic (0 : ℝ),
          ((if 0 < k then Real.pi / 2 else -(Real.pi / 2) : ℝ) : ℂ) * φ' k =
          ∫ k in Set.Iic (0 : ℝ), -((Real.pi / 2 : ℝ) : ℂ) * φ' k := by
        refine setIntegral_congr_fun measurableSet_Iic fun k hk ↦ ?_
        have hnot : ¬ (0 < k) := not_lt.mpr hk
        simp [hnot]
      rw [hcongr, integral_const_mul,
        integral_Iic_of_hasDerivAt_of_tendsto' (fun k _ ↦ hφ'_eq k) φ'.integrable.integrableOn
          (φ.tendsto_cocompact.mono_left atBot_le_cocompact)]
      simp
    have hright : ∫ k in Set.Ioi (0 : ℝ),
        ((if 0 < k then Real.pi / 2 else -(Real.pi / 2) : ℝ) : ℂ) * φ' k =
        -((Real.pi / 2 : ℝ) : ℂ) * φ 0 := by
      have hcongr : ∫ k in Set.Ioi (0 : ℝ),
          ((if 0 < k then Real.pi / 2 else -(Real.pi / 2) : ℝ) : ℂ) * φ' k =
          ∫ k in Set.Ioi (0 : ℝ), ((Real.pi / 2 : ℝ) : ℂ) * φ' k := by
        refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
        simp [Set.mem_Ioi.mp hk]
      rw [hcongr, integral_const_mul,
        integral_Ioi_of_hasDerivAt_of_tendsto' (fun k _ ↦ hφ'_eq k) φ'.integrable.integrableOn
          (φ.tendsto_cocompact.mono_left atTop_le_cocompact)]
      ring
    rw [hleft, hright]
    push_cast
    ring
  simpa only [hibp, hlim_val] using hdct.neg

private lemma norm_one_sub_cos_mul_div_le (k R : ℝ) :
    ‖if k = 0 then (0 : ℂ) else (((1 - Real.cos (k * R)) / k : ℝ) : ℂ)‖ ≤ |R| := by
  split_ifs with hk
  · simp [abs_nonneg]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
    have hcos : |1 - Real.cos (k * R)| ≤ |k| * |R| := by
      have h1 : 1 - Real.cos (k * R) = 2 * Real.sin (k * R / 2) ^ 2 := by
        rw [Real.sin_sq_eq_half_sub]; ring_nf
      rw [h1, abs_mul, abs_of_pos zero_lt_two, abs_pow]
      calc 2 * |Real.sin (k * R / 2)| ^ 2
          = 2 * (|Real.sin (k * R / 2)| * |Real.sin (k * R / 2)|) := by ring
        _ ≤ 2 * (|k * R / 2| * 1) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul Real.abs_sin_le_abs (Real.abs_sin_le_one _)
                (abs_nonneg _) (abs_nonneg _)) zero_le_two
        _ = |k| * |R| := by
            rw [abs_div, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; ring
    exact (div_le_div_of_nonneg_right hcos (abs_nonneg k)).trans_eq
      (mul_div_cancel_left₀ _ (abs_ne_zero.mpr hk))

private lemma integral_comp_neg_vol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : ∫ x : ℝ, g (-x) = ∫ x : ℝ, g x := by
  simpa using Measure.integral_comp_mul_left g (-1 : ℝ)

private lemma tendsto_integral_one_sub_cos_div_mul_schwartz (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun R : ℝ ↦ ∫ k : ℝ,
        (if k = 0 then (0 : ℂ) else (((1 - Real.cos (k * R)) / k : ℝ) : ℂ)) * φ k)
      atTop (𝓝 (pvInvReal φ)) := by
  let h : ℝ → ℂ := (Set.Ioi (0 : ℝ)).indicator (fun k : ℝ ↦ ((k : ℂ))⁻¹ * (φ k - φ (-k)))
  have hpv_int : IntegrableOn (fun k : ℝ ↦ ((k : ℂ))⁻¹ * (φ k - φ (-k))) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun k : ℝ ↦ ((k : ℂ))⁻¹ * (φ k - φ (-k))) (Set.Ioc 0 1) := by
      have hmeas : AEStronglyMeasurable (fun k : ℝ ↦ ((k : ℂ))⁻¹ * (φ k - φ (-k)))
          (volume.restrict (Set.Ioc 0 1)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        exact ((Complex.continuous_ofReal.continuousOn.inv₀
          (fun k hk ↦ Complex.ofReal_ne_zero.mpr (Set.mem_Ioc.mp hk).1.ne')).mul
          (φ.continuous.sub (φ.continuous.comp continuous_neg)).continuousOn)
      refine (integrableOn_const (hs := by simp)
        (C := 2 * SchwartzMap.seminorm ℝ 0 1 φ)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
      have hk0 : 0 < k := hk.1
      have hdiff : ∀ t : ℝ, HasDerivAt (φ : ℝ → ℂ) (fderiv ℝ (φ : ℝ → ℂ) t 1) t :=
        fun t ↦ (φ.differentiableAt (x := t)).hasDerivAt
      have hbound : ∀ t : ℝ, ‖fderiv ℝ (φ : ℝ → ℂ) t 1‖ ≤ SchwartzMap.seminorm ℝ 0 1 φ := fun t ↦ by
        have hsem := φ.le_seminorm ℝ 0 1 t
        rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at hsem
        calc ‖fderiv ℝ (φ : ℝ → ℂ) t 1‖
            ≤ ‖fderiv ℝ (φ : ℝ → ℂ) t‖ * ‖(1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ SchwartzMap.seminorm ℝ 0 1 φ * 1 := by
              rw [Real.norm_of_nonneg zero_le_one]
              exact mul_le_mul_of_nonneg_right hsem zero_le_one
          _ = SchwartzMap.seminorm ℝ 0 1 φ := mul_one _
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ ↦ (hdiff t).hasDerivWithinAt) (fun t _ ↦ hbound t) convex_univ
        (Set.mem_univ k) (Set.mem_univ (-k))
      have hdist : ‖-k - k‖ = 2 * k := by
        rw [Real.norm_eq_abs, show (-k - k : ℝ) = -(2 * k) by ring, abs_neg,
          abs_of_pos (mul_pos zero_lt_two hk0)]
      rw [hdist, norm_sub_rev] at hmvt
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0]
      calc k⁻¹ * ‖φ k - φ (-k)‖
          ≤ k⁻¹ * (SchwartzMap.seminorm ℝ 0 1 φ * (2 * k)) :=
            mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hk0.le)
        _ = 2 * SchwartzMap.seminorm ℝ 0 1 φ := by field_simp [hk0.ne']
    have h2 : IntegrableOn (fun k : ℝ ↦ ((k : ℂ))⁻¹ * (φ k - φ (-k))) (Set.Ioi 1) := by
      have hdom : IntegrableOn (fun k : ℝ ↦ φ k - φ (-k)) (Set.Ioi 1) :=
        (φ.integrable.sub φ.integrable.comp_neg).integrableOn
      refine hdom.norm.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        exact ((Complex.continuous_ofReal.continuousOn.inv₀
          (fun k hk ↦ Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hk).ne')).mul
          (φ.continuous.sub (φ.continuous.comp continuous_neg)).continuousOn)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        have hk1 : 1 < k := hk
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (zero_lt_one.trans hk1)]
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hk1.le)
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h1.union h2
  have hfold : ∀ R : ℝ,
      ∫ k : ℝ, (if k = 0 then (0 : ℂ) else (((1 - Real.cos (k * R)) / k : ℝ) : ℂ)) * φ k =
        pvInvReal φ - ∫ k : ℝ, ((Real.cos (k * R) : ℝ) : ℂ) * h k := by
    intro R
    let g : ℝ → ℂ := fun k ↦
      (if k = 0 then (0 : ℂ) else (((1 - Real.cos (k * R)) / k : ℝ) : ℂ)) * φ k
    have hg_int : Integrable g := by
      refine φ.integrable.bdd_mul ?_ (Eventually.of_forall (norm_one_sub_cos_mul_div_le · R))
      refine (Measurable.ite (measurableSet_singleton 0) measurable_const ?_).aestronglyMeasurable
      exact Complex.measurable_ofReal.comp ((measurable_const.sub
        (Real.measurable_cos.comp (measurable_id.mul measurable_const))).div measurable_id)
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hg_int.integrableOn hg_int.integrableOn]
    have hleft : ∫ k in Set.Iic (0 : ℝ), g k =
        ∫ k in Set.Ioi (0 : ℝ),
          -(((1 - Real.cos (k * R)) / k : ℝ) : ℂ) * φ (-k) := by
      rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi,
        ← integral_comp_neg_vol ((Set.Iio (0 : ℝ)).indicator g)]
      refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
      by_cases hk : 0 < k
      · have hk' : -k < 0 := neg_lt_zero.mpr hk
        simp only [Set.mem_Ioi, hk, Set.indicator_of_mem, Set.mem_Iio, hk', g,
          ite_eq_right (neg_ne_zero.mpr hk.ne'), Real.cos_neg, neg_mul]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hk.ne']
      · have hk' : ¬ (-k < 0) := by linarith
        simp [hk, hk']
    have hright : ∫ k in Set.Ioi (0 : ℝ), g k =
        ∫ k in Set.Ioi (0 : ℝ), (((1 - Real.cos (k * R)) / k : ℝ) : ℂ) * φ k := by
      refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
      have hk0 : k ≠ 0 := (Set.mem_Ioi.mp hk).ne'
      simp [g, hk0]
    have hleft_int : IntegrableOn
        (fun k : ℝ ↦ -(((1 - Real.cos (k * R)) / k : ℝ) : ℂ) * φ (-k)) (Set.Ioi 0) := by
      refine hg_int.comp_neg.integrableOn.congr_fun (fun k hk ↦ ?_) measurableSet_Ioi
      have hk0 : k ≠ 0 := (Set.mem_Ioi.mp hk).ne'
      simp only [g, ite_eq_right (neg_ne_zero.mpr hk0), Real.cos_neg, neg_mul]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hk0]
    have hright_int : IntegrableOn
        (fun k : ℝ ↦ (((1 - Real.cos (k * R)) / k : ℝ) : ℂ) * φ k) (Set.Ioi 0) := by
      refine hg_int.integrableOn.congr_fun (fun k hk ↦ ?_) measurableSet_Ioi
      have hk0 : k ≠ 0 := (Set.mem_Ioi.mp hk).ne'
      simp [g, hk0]
    rw [hleft, hright, add_comm, ← integral_add hright_int hleft_int]
    have hcos_int : IntegrableOn (fun k : ℝ ↦
        ((Real.cos (k * R) : ℝ) : ℂ) * (((k : ℂ))⁻¹ * (φ k - φ (-k)))) (Set.Ioi 0) := by
      refine hpv_int.bdd_mul (c := (1 : ℝ)) ?_ (Eventually.of_forall fun k ↦ ?_)
      · exact (Complex.continuous_ofReal.comp
          (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
    have hfull_cos : ∫ k : ℝ, ((Real.cos (k * R) : ℝ) : ℂ) * h k =
        ∫ k in Set.Ioi (0 : ℝ),
          ((Real.cos (k * R) : ℝ) : ℂ) * (((k : ℂ))⁻¹ * (φ k - φ (-k))) := by
      have hind : (fun k : ℝ ↦ ((Real.cos (k * R) : ℝ) : ℂ) * h k) =
          (Set.Ioi (0 : ℝ)).indicator (fun k : ℝ ↦
            ((Real.cos (k * R) : ℝ) : ℂ) * (((k : ℂ))⁻¹ * (φ k - φ (-k)))) := by
        ext k; by_cases hk : k ∈ Set.Ioi (0 : ℝ) <;> simp [h, hk]
      rw [hind, integral_indicator measurableSet_Ioi]
    rw [hfull_cos, pvInvReal_apply, ← integral_sub hpv_int hcos_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
    have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hk).ne'
    push_cast
    field_simp [hk0]
    ring
  have hrl : Tendsto (fun R : ℝ ↦ ∫ k : ℝ, ((Real.cos (k * R) : ℝ) : ℂ) * h k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ ∫ k : ℝ,
        Complex.exp (-(2 * (Real.pi : ℂ) * ((k : ℂ) * ((R / (2 * Real.pi) : ℝ) : ℂ)) *
          Complex.I)) * h k) atTop (𝓝 0) := by
      have hfreq : Tendsto (fun R : ℝ ↦ R / (2 * Real.pi)) atTop (cocompact ℝ) :=
        (tendsto_id.atTop_div_const Real.two_pi_pos).mono_right atTop_le_cocompact
      refine ((Real.tendsto_integral_exp_smul_cocompact h).comp hfreq).congr fun R ↦ ?_
      refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
      simp [Circle.smul_def, Real.fourierChar_apply]
    have h2 : Tendsto (fun R : ℝ ↦ ∫ k : ℝ,
        Complex.exp (-(2 * (Real.pi : ℂ) * ((k : ℂ) * ((-R / (2 * Real.pi) : ℝ) : ℂ)) *
          Complex.I)) * h k) atTop (𝓝 0) := by
      have hfreq : Tendsto (fun R : ℝ ↦ -R / (2 * Real.pi)) atTop (cocompact ℝ) :=
        ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const Real.two_pi_pos).mono_right
          atBot_le_cocompact
      refine ((Real.tendsto_integral_exp_smul_cocompact h).comp hfreq).congr fun R ↦ ?_
      refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
      simp [Circle.smul_def, Real.fourierChar_apply]
    have hcomb := ((h1.add h2).const_mul ((1 / 2 : ℂ)))
    rw [add_zero, mul_zero] at hcomb
    refine hcomb.congr fun R ↦ ?_
    have hint_h : Integrable h := (integrable_indicator_iff measurableSet_Ioi).mpr hpv_int
    have he1 : Integrable (fun k : ℝ ↦
        Complex.exp (-(2 * (Real.pi : ℂ) * ((k : ℂ) * ((R / (2 * Real.pi) : ℝ) : ℂ)) *
          Complex.I)) * h k) := by
      refine hint_h.bdd_mul (c := (1 : ℝ)) (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
      have hexp : Complex.exp (-(2 * (Real.pi : ℂ) * ((k : ℂ) *
          ((R / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I)) =
          Complex.exp (((-(2 * Real.pi * (k * (R / (2 * Real.pi)))) : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    have he2 : Integrable (fun k : ℝ ↦
        Complex.exp (-(2 * (Real.pi : ℂ) * ((k : ℂ) * ((-R / (2 * Real.pi) : ℝ) : ℂ)) *
          Complex.I)) * h k) := by
      refine hint_h.bdd_mul (c := (1 : ℝ)) (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
      have hexp : Complex.exp (-(2 * (Real.pi : ℂ) * ((k : ℂ) *
          ((-R / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I)) =
          Complex.exp (((-(2 * Real.pi * (k * (-R / (2 * Real.pi)))) : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    rw [← integral_add he1 he2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have ha1 : -(2 * (Real.pi : ℂ) * ((k : ℂ) * ((R / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I) =
        ((-(k * R) : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hpi]
    have ha2 : -(2 * (Real.pi : ℂ) * ((k : ℂ) * ((-R / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I) =
        ((k * R : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hpi]
    dsimp only
    rw [ha1, ha2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hsub := (tendsto_const_nhds (x := pvInvReal φ)).sub hrl
  rw [sub_zero] at hsub
  exact hsub.congr fun R ↦ (hfold R).symm

/-- Physics-normalized Fourier transform of the Heaviside step function `Θ(x)` (Eq. (6)):
`fourierPhysCLM ℝ ℂ heavisideReal = π • delta 0 - I • pvInvReal`. -/
theorem fourierPhysCLM_heavisideReal :
    TemperedDistribution.fourierPhysCLM ℝ ℂ TemperedDistribution.heavisideReal =
      (Real.pi : ℂ) • TemperedDistribution.delta (0 : ℝ) - Complex.I • pvInvReal := by
  ext φ
  rw [TemperedDistribution.fourierPhysCLM_apply, TemperedDistribution.heavisideReal_apply,
    sub_apply, smul_apply, smul_apply, TemperedDistribution.delta_apply, smul_eq_mul, smul_eq_mul]
  have hlim_ioi := intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    ((SchwartzMap.fourierPhysCLM ℝ ℂ φ).integrable (μ := volume)).integrableOn tendsto_id
  have hswap : ∀ R : ℝ, 0 ≤ R →
      ∫ x in (0 : ℝ)..R, SchwartzMap.fourierPhysCLM ℝ ℂ φ x =
        (∫ k : ℝ, ((R * Real.sinc (k * R) : ℝ) : ℂ) * φ k) -
          Complex.I * ∫ k : ℝ,
            (if k = 0 then (0 : ℂ) else (((1 - Real.cos (k * R)) / k : ℝ) : ℂ)) * φ k := by
    intro R hR
    rw [intervalIntegral.integral_of_le hR]
    let F : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) * φ p.2
    have hF_meas : AEStronglyMeasurable F
        ((volume.restrict (Set.Ioc 0 R)).prod volume) := by
      unfold F
      fun_prop
    have hF_int : Integrable F ((volume.restrict (Set.Ioc 0 R)).prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * ‖φ p.2‖)
          ((volume.restrict (Set.Ioc 0 R)).prod volume) :=
        (integrableOn_const (hs := by simp [ENNReal.ofReal_ne_top]) (C := (1 : ℝ))).mul_prod
          φ.integrable.norm
      refine hdom.mono' hF_meas (Eventually.of_forall fun p ↦ ?_)
      dsimp only [F]
      rw [norm_mul, Complex.norm_exp, one_mul]
      have hre : (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul]
    have hcongr : ∫ x in Set.Ioc (0 : ℝ) R, SchwartzMap.fourierPhysCLM ℝ ℂ φ x =
        ∫ x in Set.Ioc (0 : ℝ) R, ∫ k : ℝ, F (x, k) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      rw [SchwartzMap.fourierPhysCLM_apply_eq_integral]
      refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
      simp [F, smul_eq_mul, mul_assoc]
    rw [hcongr, integral_integral_swap hF_int]
    have hinner : ∀ k : ℝ, ∫ x in Set.Ioc (0 : ℝ) R, F (x, k) =
        ((R * Real.sinc (k * R) : ℝ) : ℂ) * φ k -
          Complex.I *
            ((if k = 0 then (0 : ℂ) else (((1 - Real.cos (k * R)) / k : ℝ) : ℂ)) * φ k) := by
      intro k
      dsimp only [F]
      rw [integral_mul_const, ← intervalIntegral.integral_of_le hR,
        intervalIntegral_cexp_neg_I_mul]
      ring
    simp_rw [hinner]
    have h1_int : Integrable (fun k : ℝ ↦ ((R * Real.sinc (k * R) : ℝ) : ℂ) * φ k) := by
      refine φ.integrable.bdd_mul (c := |R|) ?_ (Eventually.of_forall fun k ↦ ?_)
      · exact (Complex.continuous_ofReal.comp
          (continuous_const.mul (Real.continuous_sinc.comp (continuous_id.mul continuous_const)))
          ).aestronglyMeasurable
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
    have h2_int : Integrable (fun k : ℝ ↦
        (if k = 0 then (0 : ℂ) else (((1 - Real.cos (k * R)) / k : ℝ) : ℂ)) * φ k) := by
      refine φ.integrable.bdd_mul ?_ (Eventually.of_forall (norm_one_sub_cos_mul_div_le · R))
      refine (Measurable.ite (measurableSet_singleton 0) measurable_const ?_).aestronglyMeasurable
      exact Complex.measurable_ofReal.comp ((measurable_const.sub
        (Real.measurable_cos.comp (measurable_id.mul measurable_const))).div measurable_id)
    rw [integral_sub h1_int (h2_int.const_mul Complex.I), integral_const_mul]
  have hrhs := (tendsto_integral_sinc_mul_schwartz φ).sub
    ((tendsto_integral_one_sub_cos_div_mul_schwartz φ).const_mul Complex.I)
  have hlhs : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, SchwartzMap.fourierPhysCLM ℝ ℂ φ x) atTop
      (𝓝 ((Real.pi : ℂ) * φ 0 - Complex.I * pvInvReal φ)) :=
    hrhs.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact (hswap R hR).symm)
  exact tendsto_nhds_unique hlim_ioi hlhs

/-- Physics-normalized Fourier transform of the reflected Heaviside function `Θ(-x)`:
`fourierPhysCLM ℝ ℂ heavisideNegReal = π • delta 0 + I • pvInvReal`. -/
theorem fourierPhysCLM_heavisideNegReal :
    TemperedDistribution.fourierPhysCLM ℝ ℂ heavisideNegReal =
      (Real.pi : ℂ) • TemperedDistribution.delta (0 : ℝ) + Complex.I • pvInvReal := by
  rw [heavisideNegReal_def, fourierPhysCLM_reflectTemperedCLM, fourierPhysCLM_heavisideReal,
    map_sub, map_smul, map_smul, reflectTemperedCLM_delta_zero, reflectTemperedCLM_pvInvReal,
    smul_neg, sub_neg_eq_add]

/-- Physics-normalized Fourier transform of `x^n Θ(x)` for `n : ℕ` (Eq. (7)):
`fourierPhysCLM ℝ ℂ (x^n • heavisideReal) = (I^n * π) • (derivCLM ℂ)^[n] (delta 0) -
I^(n + 1) • (derivCLM ℂ)^[n] pvInvReal`. -/
theorem fourierPhysCLM_pow_mul_heavisideReal (n : ℕ) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ
        (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ n)
          TemperedDistribution.heavisideReal) =
      (Complex.I ^ n * (Real.pi : ℂ)) •
          ((TemperedDistribution.derivCLM ℂ)^[n] (TemperedDistribution.delta (0 : ℝ))) -
        Complex.I ^ (n + 1) • ((TemperedDistribution.derivCLM ℂ)^[n] pvInvReal) := by
  rw [fourierPhysCLM_smul_coord_pow, fourierPhysCLM_heavisideReal,
    iterate_clm_sub, iterate_clm_smul, iterate_clm_smul, smul_sub, smul_smul, smul_smul,
    pow_succ]

/-- Physics-normalized Fourier transform of the monomial distribution `x^n` for `n : ℕ`
(Eq. (8)): `fourierPhysCLM ℝ ℂ (x^n • 1) = (2 * π * I^n) • (derivCLM ℂ)^[n] (delta 0)`. -/
theorem fourierPhysCLM_monomial (n : ℕ) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ
        (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ n)
          MeasureTheory.volume.toTemperedDistribution) =
      (2 * (Real.pi : ℂ) * Complex.I ^ n) •
        ((TemperedDistribution.derivCLM ℂ)^[n] (TemperedDistribution.delta (0 : ℝ))) := by
  rw [← heavisideReal_add_heavisideNegReal, map_add, map_add,
    fourierPhysCLM_pow_mul_heavisideReal]
  have hneg_smul :
      TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ n) heavisideNegReal =
        (-1 : ℂ) ^ n • reflectTemperedCLM
          (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ n)
            TemperedDistribution.heavisideReal) := by
    ext φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, heavisideNegReal_def,
      reflectTemperedCLM_apply, smul_apply, reflectTemperedCLM_apply,
      TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.heavisideReal_apply,
      TemperedDistribution.heavisideReal_apply, smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [reflectSchwartzCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord_pow n),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord_pow n),
      reflectSchwartzCLM_apply, Complex.ofReal_neg, neg_eq_neg_one_mul, mul_pow]
    ring
  rw [hneg_smul, map_smul, fourierPhysCLM_reflectTemperedCLM, fourierPhysCLM_pow_mul_heavisideReal,
    map_sub, map_smul, map_smul, reflectTemperedCLM_iterated_derivCLM,
    reflectTemperedCLM_iterated_derivCLM, reflectTemperedCLM_delta_zero,
    reflectTemperedCLM_pvInvReal, iterate_clm_neg, smul_neg]
  ext φ
  simp only [add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination
    (Complex.I ^ n * (Real.pi : ℂ) *
        ((TemperedDistribution.derivCLM ℂ)^[n] (TemperedDistribution.delta (0 : ℝ))) φ +
      Complex.I ^ (n + 1) * ((TemperedDistribution.derivCLM ℂ)^[n] pvInvReal) φ) * hsign

/-! ### Section II.B: Fourier transform of `f(x) = x^{-n}, n ∈ ℕ` (Eqs. (9)–(16)) -/

/-- Physics-normalized Fourier transform of the signum distribution `sgn(x)` (Eq. (11)):
`fourierPhysCLM ℝ ℂ sgnDist = (-2 * I) • pvInvReal`. -/
theorem fourierPhysCLM_sgnDist :
    TemperedDistribution.fourierPhysCLM ℝ ℂ sgnDist = (-2 * Complex.I) • pvInvReal := by
  rw [sgnDist_def, map_sub, map_smul, fourierPhysCLM_heavisideReal, fourierPhysCLM_volume]
  ext φ
  simp only [sub_apply, smul_apply, smul_eq_mul]
  ring

/-- Physics-normalized Fourier transform of `pv(1/x)` (Eq. (12)):
`fourierPhysCLM ℝ ℂ pvInvReal = (-I * π) • sgnDist`. -/
theorem fourierPhysCLM_pvInvReal :
    TemperedDistribution.fourierPhysCLM ℝ ℂ pvInvReal = (-Complex.I * (Real.pi : ℂ)) • sgnDist := by
  have h := congrArg (TemperedDistribution.fourierPhysCLM ℝ ℂ) fourierPhysCLM_sgnDist
  rw [fourierPhysCLM_fourierPhysCLM, reflectTemperedCLM_sgnDist, map_smul] at h
  have hmul := congrArg (fun u : 𝓢'(ℝ, ℂ) ↦ (Complex.I / 2) • u) h
  ext φ
  have hφ := congrArg (fun u : 𝓢'(ℝ, ℂ) ↦ u φ) hmul
  simp only [smul_apply, neg_apply, smul_eq_mul] at hφ ⊢
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hcoeff : Complex.I / 2 * (-2 * Complex.I) = 1 := by
    calc Complex.I / 2 * (-2 * Complex.I) = -(Complex.I ^ 2) := by ring
      _ = 1 := by rw [hI2]; norm_num
  have hlhs : Complex.I / 2 * ((2 * (Real.pi : ℂ)) * -sgnDist φ) =
      (-Complex.I * (Real.pi : ℂ)) * sgnDist φ := by ring
  rw [hlhs, ← mul_assoc, hcoeff, one_mul] at hφ
  exact hφ.symm

/-- Dirichlet's discontinuous integral in symmetric principal-value form (Eq. (13)):
`∫ x in Ioc 0 R, (exp (I * k * x) - exp (-I * k * x)) / x → I * π * Real.sign k` as `R → ∞`. -/
theorem dirichlet_discontinuous_integral (k : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ x in Set.Ioc (0 : ℝ) R,
      (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) -
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) / (x : ℂ))
      atTop (𝓝 (Complex.I * (Real.pi : ℂ) * (Real.sign k : ℂ))) := by
  have heq : ∀ R : ℝ, 0 ≤ R →
      ∫ x in Set.Ioc (0 : ℝ) R,
        (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) -
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) / (x : ℂ) =
      (2 * Complex.I) * ((∫ x in (0 : ℝ)..R, k * Real.sinc (k * x) : ℝ) : ℂ) := by
    intro R hR
    rw [← intervalIntegral.integral_of_le hR]
    have hofReal : ((∫ x in (0 : ℝ)..R, k * Real.sinc (k * x) : ℝ) : ℂ) =
        ∫ x in (0 : ℝ)..R, ((k * Real.sinc (k * x) : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal.symm
    rw [hofReal, ← intervalIntegral.integral_const_mul]
    have hcongr : ∀ x : ℝ, x ≠ 0 →
        (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) -
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) / (x : ℂ) =
        (2 * Complex.I) * ((k * Real.sinc (k * x) : ℝ) : ℂ) := by
      intro x hx
      have ha1 : Complex.I * (k : ℂ) * (x : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have ha2 : -Complex.I * (k : ℂ) * (x : ℂ) = ((-(k * x) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [ha1, ha2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
          Complex.ofReal_cos, Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
          Real.sinc_of_ne_zero (mul_ne_zero hk0 hx)]
        push_cast
        have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
        have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
        field_simp [hx', hk']
        ring
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hx _
    exact hcongr x hx
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hsign : Real.sign k = -1 := Real.sign_of_neg hk
    rw [hsign]
    have hlim : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, k * Real.sinc (k * x))
        atTop (𝓝 (-(Real.pi / 2))) := by
      have hscale : ∀ R : ℝ, ∫ x in (0 : ℝ)..R, k * Real.sinc (k * x) =
          -∫ u in (0 : ℝ)..((-k) * R), Real.sinc u := by
        intro R
        have hcomp :=
          intervalIntegral.integral_comp_mul_left (f := Real.sinc) (a := 0) (b := R) hk.ne
        have hneg := intervalIntegral.integral_comp_neg (f := Real.sinc) (a := 0) (b := (-k) * R)
        have hneg_arg : -((-k) * R) = k * R := by ring
        simp only [mul_zero, smul_eq_mul, Real.sinc_neg, neg_zero] at hcomp hneg
        rw [hneg_arg, intervalIntegral.integral_symm 0 (k * R)] at hneg
        rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ hk.ne,
          one_mul, hneg, neg_neg]
      simp_rw [hscale]
      exact (MeasureTheory.tendsto_intervalIntegral_sinc_atTop.comp
        (tendsto_id.const_mul_atTop (neg_pos.mpr hk))).neg
    have hlim_c := (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim).const_mul
      (2 * Complex.I)
    have hval : (2 * Complex.I) * ((-(Real.pi / 2) : ℝ) : ℂ) =
        Complex.I * (Real.pi : ℂ) * ((-1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hval] at hlim_c
    exact hlim_c.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact (heq R hR).symm)
  · simp
  · have hsign : Real.sign k = 1 := Real.sign_of_pos hk
    rw [hsign]
    have hlim : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, k * Real.sinc (k * x))
        atTop (𝓝 (Real.pi / 2)) := by
      have hscale : ∀ R : ℝ, ∫ x in (0 : ℝ)..R, k * Real.sinc (k * x) =
          ∫ u in (0 : ℝ)..(k * R), Real.sinc u := by
        intro R
        have hcomp :=
          intervalIntegral.integral_comp_mul_left (f := Real.sinc) (a := 0) (b := R) hk.ne'
        simp only [mul_zero, smul_eq_mul] at hcomp
        rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc,
          mul_inv_cancel₀ hk.ne', one_mul]
      simp_rw [hscale]
      exact MeasureTheory.tendsto_intervalIntegral_sinc_atTop.comp (tendsto_id.const_mul_atTop hk)
    have hlim_c := (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim).const_mul
      (2 * Complex.I)
    have hval : (2 * Complex.I) * ((Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * (Real.pi : ℂ) * ((1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hval] at hlim_c
    exact hlim_c.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact (heq R hR).symm)

/-- The Cauchy principal-value inverse power tempered distribution `pv(x^{-n})` on `ℝ`, defined
as `((-1)^m / m!) • (derivCLM ℂ)^[m] pvInvReal` for `n = m + 1 ≥ 1` and `0` at `n = 0`. -/
def invPowDist : ℕ → 𝓢'(ℝ, ℂ)
  | 0 => 0
  | n + 1 =>
    ((-1 : ℂ) ^ n / (Nat.factorial n : ℂ)) • ((TemperedDistribution.derivCLM ℂ)^[n] pvInvReal)

/-- Definitional unfolding of `invPowDist`. -/
theorem invPowDist_def :
    invPowDist = fun n : ℕ ↦ match n with
      | 0 => 0
      | m + 1 =>
        ((-1 : ℂ) ^ m / (Nat.factorial m : ℂ)) •
          ((TemperedDistribution.derivCLM ℂ)^[m] pvInvReal) :=
  funext fun n ↦ by cases n <;> rfl

@[simp]
theorem invPowDist_zero : invPowDist 0 = 0 := by
  rw [invPowDist_def]

@[simp]
theorem invPowDist_one : invPowDist 1 = pvInvReal := by
  rw [invPowDist_def]; simp

@[simp, grind =]
theorem invPowDist_succ_apply (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    invPowDist (n + 1) φ =
      ((-1 : ℂ) ^ n / (Nat.factorial n : ℂ)) *
        ((TemperedDistribution.derivCLM ℂ)^[n] pvInvReal) φ := by
  rw [invPowDist_def]; rfl

/-- Distributional derivative recurrence `derivCLM ℂ (invPowDist (n + 1)) = -(n + 1) •
invPowDist (n + 2)` (Eq. (14)). -/
theorem derivCLM_invPowDist (n : ℕ) :
    TemperedDistribution.derivCLM ℂ (invPowDist (n + 1)) =
      -((n + 1 : ℂ)) • invPowDist (n + 2) := by
  rw [invPowDist_def]
  dsimp only
  rw [map_smul, Function.iterate_succ_apply' (TemperedDistribution.derivCLM ℂ) n pvInvReal,
    smul_smul]
  congr 1
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  push_cast
  field_simp [hn, hfac]

/-- Physics-normalized Fourier transform of `pv(x^{-n})` for `1 ≤ n` (Eq. (16)):
`fourierPhysCLM ℝ ℂ (invPowDist n) = (π / (I^n * (n - 1)!)) •
smulLeftCLM ℂ (k ↦ k^(n - 1)) sgnDist`. -/
theorem fourierPhysCLM_invPowDist {n : ℕ} (hn : 1 ≤ n) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ (invPowDist n) =
      ((Real.pi : ℂ) / (Complex.I ^ n * (Nat.factorial (n - 1) : ℂ))) •
        TemperedDistribution.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ) ^ (n - 1)) sgnDist := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [invPowDist_def]
  dsimp only
  rw [map_smul, fourierPhysCLM_iterated_derivCLM, fourierPhysCLM_pvInvReal]
  ext φ
  simp only [Nat.succ_sub_one, smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    smul_eq_mul]
  have htg_I : (fun k : ℝ ↦ Complex.I * (k : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const Complex.I).mul hasTemperateGrowth_coord_complex
  have htg_Im : (fun k : ℝ ↦ (Complex.I * (k : ℂ)) ^ m).HasTemperateGrowth := htg_I.pow m
  have hsmul_φ :
      sgnDist (SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ (Complex.I * (k : ℂ)) ^ m) φ) =
        Complex.I ^ m * sgnDist (SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ) ^ m) φ) := by
    have h1 : SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ (Complex.I * (k : ℂ)) ^ m) φ =
        Complex.I ^ m • SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ) ^ m) φ := by
      ext k
      rw [SchwartzMap.smulLeftCLM_apply_apply htg_Im, smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord_pow m), mul_pow,
        smul_eq_mul]
      ring
    rw [h1, map_smul, smul_eq_mul]
  rw [hsmul_φ]
  have hfac : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hIm : Complex.I ^ (m + 1) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hsign1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  have hpow_I : Complex.I ^ m * (-Complex.I) * Complex.I ^ (m + 1) = (-1 : ℂ) ^ m := by
    calc Complex.I ^ m * (-Complex.I) * Complex.I ^ (m + 1)
        = (Complex.I ^ 2) ^ m * (-Complex.I ^ 2) := by rw [pow_succ', ← pow_mul]; ring
      _ = (-1 : ℂ) ^ m := by rw [Complex.I_sq]; ring
  have hcoeff : (-1 : ℂ) ^ m * Complex.I ^ m * (-Complex.I) * Complex.I ^ (m + 1) = 1 := by
    calc (-1 : ℂ) ^ m * Complex.I ^ m * (-Complex.I) * Complex.I ^ (m + 1)
        = (-1 : ℂ) ^ m * (Complex.I ^ m * (-Complex.I) * Complex.I ^ (m + 1)) := by ring
      _ = (-1 : ℂ) ^ m * (-1 : ℂ) ^ m := by rw [hpow_I]
      _ = 1 := hsign1
  calc (-1 : ℂ) ^ m / (Nat.factorial m : ℂ) *
          (-Complex.I * (Real.pi : ℂ) *
            (Complex.I ^ m * sgnDist (SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ) ^ m) φ)))
      = (((-1 : ℂ) ^ m * Complex.I ^ m * (-Complex.I) * Complex.I ^ (m + 1)) * (Real.pi : ℂ) *
          sgnDist (SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ) ^ m) φ)) /
            (Complex.I ^ (m + 1) * (Nat.factorial m : ℂ)) := by
          field_simp [hfac, hIm]
    _ = (Real.pi : ℂ) / (Complex.I ^ (m + 1) * (Nat.factorial m : ℂ)) *
          sgnDist (SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ) ^ m) φ) := by
          rw [hcoeff]; ring

/-- Iterated distributional derivative of `invPowDist n` for `1 ≤ n` (distributional counterpart
of Eq. (47)): `(d^m/dx^m) pv(x^{-n}) = (-1)^m ((n + m - 1)! / (n - 1)!) • pv(x^{-(n + m)})`. -/
theorem iterated_derivCLM_invPowDist {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (TemperedDistribution.derivCLM ℂ)^[m] (invPowDist n) =
      ((-1 : ℂ) ^ m * (((n + m - 1).factorial / (n - 1).factorial : ℕ) : ℂ)) •
        invPowDist (n + m) := by
  induction m with
  | zero =>
    simp [Nat.div_self (Nat.factorial_pos _)]
  | succ m ihm =>
    rw [Function.iterate_succ_apply', ihm, map_smul]
    have hnm : n + m = (n + m - 1) + 1 := by omega
    have hnm' : n + (m + 1) = (n + m - 1) + 2 := by omega
    have hstep : TemperedDistribution.derivCLM ℂ (invPowDist (n + m)) =
        -(((n + m : ℕ) : ℂ)) • invPowDist (n + (m + 1)) := by
      conv_lhs => rw [hnm]
      rw [derivCLM_invPowDist (n + m - 1), ← hnm']
      congr 1
      have hcast : ((n + m - 1 : ℕ) : ℂ) + 1 = ((n + m : ℕ) : ℂ) := by exact_mod_cast hnm.symm
      rw [hcast]
    rw [hstep, smul_smul]
    congr 1
    have hdiv : (n - 1).factorial ∣ (n + m - 1).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have hfac : (n + (m + 1) - 1).factorial = (n + m) * (n + m - 1).factorial := by
      have heq : n + (m + 1) - 1 = (n + m - 1) + 1 := by omega
      rw [heq, Nat.factorial_succ, ← hnm]
    rw [hfac, Nat.mul_div_assoc _ hdiv, Nat.cast_mul, pow_succ]
    ring

/-- Physics-normalized Fourier transform of the `m`-th distributional derivative of `pv(x^{-n})`
for `1 ≤ n` (Eq. (46) repaired with `sgn(k)`):
`𝓕_phys [(d^m/dx^m) pv(x^{-n})] = (π / (I^(n - m) * (n - 1)!)) • (k^(n + m - 1) • sgn(k))`. -/
theorem fourierPhysCLM_iterated_derivCLM_invPowDist {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ
        ((TemperedDistribution.derivCLM ℂ)^[m] (invPowDist n)) =
      ((Real.pi : ℂ) / (Complex.I ^ ((n : ℤ) - (m : ℤ)) * (Nat.factorial (n - 1) : ℂ))) •
        TemperedDistribution.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ) ^ (n + m - 1)) sgnDist := by
  rw [fourierPhysCLM_iterated_derivCLM, fourierPhysCLM_invPowDist hn]
  ext φ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, smul_apply, smul_eq_mul]
  have htg_I : (fun k : ℝ ↦ Complex.I * (k : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const Complex.I).mul hasTemperateGrowth_coord_complex
  have htg_Im : (fun k : ℝ ↦ (Complex.I * (k : ℂ)) ^ m).HasTemperateGrowth := htg_I.pow m
  have hsmul :
      SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ) ^ (n - 1))
        (SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ (Complex.I * (k : ℂ)) ^ m) φ) =
      Complex.I ^ m • SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ) ^ (n + m - 1)) φ := by
    ext k
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord_pow (n - 1)),
      SchwartzMap.smulLeftCLM_apply_apply htg_Im, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord_pow (n + m - 1)),
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_pow]
    have hexp : n - 1 + m = n + m - 1 := by omega
    rw [← hexp, pow_add]
    ring
  rw [hsmul, map_smul, smul_eq_mul, zpow_sub₀ Complex.I_ne_zero, zpow_natCast, zpow_natCast]
  have hIn : Complex.I ^ n ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hIm : Complex.I ^ m ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hfac : (Nat.factorial (n - 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hIn, hIm, hfac]

/-! ### Section II.C: Fourier transforms of `f(x) = x^{n + 1/2}, n ∈ ℤ` (Eqs. (17)–(19)) -/

/-- Integrability of `x ↦ x^α exp(-z x)` on `(0, ∞)` for `-1 < Re α` and `0 < Re z`. -/
theorem integrableOn_Ioi_cpow_mul_cexp_neg_mul {α z : ℂ} (hα : -1 < α.re) (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ α * Complex.exp (-z * (x : ℂ))) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ α * Complex.exp (-z * (x : ℂ)))
      (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ (by fun_prop)
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (Set.mem_Ioi.mp hx).ne')).continuousWithinAt
  have hdom : IntegrableOn (fun x : ℝ ↦ z.re ^ (-α.re) *
      (Real.exp (-(z.re * x)) * (z.re * x) ^ (α.re + 1 - 1))) (Set.Ioi 0) := by
    have hcomp : IntegrableOn
        (fun x : ℝ ↦ Real.exp (-(z.re * x)) * (z.re * x) ^ (α.re + 1 - 1)) (Set.Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ ↦ Real.exp (-u) * u ^ (α.re + 1 - 1)) 0 hz).mpr
        (by simpa using Real.GammaIntegral_convergent (show 0 < α.re + 1 by linarith))
    exact hcomp.const_mul (z.re ^ (-α.re))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_exp,
    show (-z * (x : ℂ)).re = -(z.re * x) by simp, add_sub_cancel_right,
    Real.mul_rpow hz.le hx0.le]
  exact le_of_eq <| by
    calc x ^ α.re * Real.exp (-(z.re * x))
        = (z.re ^ (-α.re) * z.re ^ α.re) * (x ^ α.re * Real.exp (-(z.re * x))) := by
            rw [← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero, one_mul]
      _ = z.re ^ (-α.re) * (Real.exp (-(z.re * x)) * (z.re ^ α.re * x ^ α.re)) := by ring

private lemma integral_Ioi_cpow_mul_cexp_neg_mul_ofReal {α : ℂ} (hα : -1 < α.re) {t : ℝ}
    (ht : 0 < t) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ α * Complex.exp (-(t : ℂ) * (x : ℂ)) =
      Complex.Gamma (α + 1) * (t : ℂ) ^ (-α - 1) := by
  have hγ : Complex.Gamma (α + 1) =
      ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ α * Complex.exp (-(u : ℂ)) := by
    rw [Complex.Gamma_eq_integral (by simp; linarith), Complex.GammaIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [add_sub_cancel_right, Complex.ofReal_exp, Complex.ofReal_neg]
    ring
  have hind := Measure.integral_comp_mul_left
    (g := (Set.Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ (u : ℂ) ^ α * Complex.exp (-(u : ℂ)))) t
  rw [integral_indicator measurableSet_Ioi, ← hγ] at hind
  have hpre : (fun x : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
      (fun u : ℝ ↦ (u : ℂ) ^ α * Complex.exp (-(u : ℂ))) (t * x)) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun x : ℝ ↦ (t : ℂ) ^ α * ((x : ℂ) ^ α * Complex.exp (-(t : ℂ) * (x : ℂ)))) := by
    ext x
    by_cases hx : 0 < x
    · have htx : 0 < t * x := mul_pos ht hx
      simp only [Set.mem_Ioi, hx, htx, Set.indicator_of_mem, Complex.ofReal_mul]
      rw [Complex.mul_cpow_ofReal_nonneg ht.le hx.le]
      ring_nf
    · have htx : ¬ (0 < t * x) :=
        not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.mp hx))
      simp [hx, htx]
  rw [hpre, integral_indicator measurableSet_Ioi, integral_const_mul, abs_inv, abs_of_pos ht,
    Complex.real_smul, Complex.ofReal_inv] at hind
  have hmul := congrArg (fun w : ℂ ↦ (t : ℂ) ^ (-α) * w) hind
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpow1 : (t : ℂ) ^ (-α) * (t : ℂ) ^ α = 1 := by
    rw [← Complex.cpow_add _ _ ht0, neg_add_cancel, Complex.cpow_zero]
  have hpow2 : (t : ℂ) ^ (-α) * ((t : ℂ))⁻¹ = (t : ℂ) ^ (-α - 1) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ ht0, sub_eq_add_neg]
  rw [← mul_assoc, hpow1, one_mul, ← mul_assoc, hpow2, mul_comm ((t : ℂ) ^ (-α - 1))] at hmul
  exact hmul

private lemma differentiableOn_integral_Ioi_cpow_mul_cexp {α : ℂ} (hα : -1 < α.re) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ α * Complex.exp (-z * (x : ℂ)))
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_re : 0 < z₀.re := hz₀
  let r : ℝ := z₀.re / 2
  have hr : 0 < r := half_pos hz₀_re
  let bound : ℝ → ℝ := fun x ↦
    r ^ (-(α.re + 1)) * (Real.exp (-(r * x)) * (r * x) ^ ((α.re + 2) - 1))
  have hbound_int : IntegrableOn bound (Set.Ioi 0) := by
    have hcomp : IntegrableOn
        (fun x : ℝ ↦ Real.exp (-(r * x)) * (r * x) ^ ((α.re + 2) - 1)) (Set.Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ ↦ Real.exp (-u) * u ^ ((α.re + 2) - 1)) 0 hr).mpr
        (by simpa using Real.GammaIntegral_convergent (show 0 < α.re + 2 by linarith))
    exact hcomp.const_mul (r ^ (-(α.re + 1)))
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable
      (fun x : ℝ ↦ (x : ℂ) ^ α * Complex.exp (-z * (x : ℂ))) (volume.restrict (Set.Ioi 0)) := by
    intro z
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ (by fun_prop)
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (Set.mem_Ioi.mp hx).ne')).continuousWithinAt
  have hF'_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ (x : ℂ) ^ α * (-(x : ℂ) * Complex.exp (-z₀ * (x : ℂ))))
      (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ (by fun_prop)
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (Set.mem_Ioi.mp hx).ne')).continuousWithinAt
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z : ℂ ↦ fun x : ℝ ↦ (x : ℂ) ^ α * Complex.exp (-z * (x : ℂ)))
    (F' := fun z : ℂ ↦ fun x : ℝ ↦ (x : ℂ) ^ α * (-(x : ℂ) * Complex.exp (-z * (x : ℂ))))
    (Metric.ball_mem_nhds z₀ hr) (Eventually.of_forall hF_meas)
    (integrableOn_Ioi_cpow_mul_cexp_neg_mul hα hz₀_re) hF'_meas ?_ hbound_int ?_).2
  · exact hderiv.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro z hz
    have hx0 : 0 < x := hx
    have hz_re : r ≤ z.re := by
      have h1 : |z.re - z₀.re| < r := by
        calc |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
          _ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have h2 := (abs_lt.mp h1).1
      dsimp only [r] at h2 ⊢
      linarith
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, Complex.norm_exp,
      show (-z * (x : ℂ)).re = -(z.re * x) by simp]
    have hexp_le : Real.exp (-(z.re * x)) ≤ Real.exp (-(r * x)) := by
      rw [Real.exp_le_exp]; nlinarith
    have hrpow_eq : r ^ (-(α.re + 1)) * (r * x) ^ ((α.re + 2) - 1) = x ^ α.re * x := by
      have hsub : (α.re + 2) - 1 = α.re + 1 := by ring
      rw [hsub, Real.mul_rpow hr.le hx0.le, ← mul_assoc, ← Real.rpow_add hr,
        neg_add_cancel, Real.rpow_zero, one_mul, Real.rpow_add_one hx0.ne']
    dsimp only [bound]
    calc x ^ α.re * (x * Real.exp (-(z.re * x)))
        ≤ x ^ α.re * (x * Real.exp (-(r * x))) := by gcongr
      _ = (x ^ α.re * x) * Real.exp (-(r * x)) := by ring
      _ = r ^ (-(α.re + 1)) * (Real.exp (-(r * x)) * (r * x) ^ ((α.re + 2) - 1)) := by
          rw [← hrpow_eq]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    intro z _
    have h1 : HasDerivAt (fun w : ℂ ↦ -w * (x : ℂ)) (-(x : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (x : ℂ))
    convert (h1.cexp.const_mul ((x : ℂ) ^ α)) using 1
    ring

/-- Complex half-line Laplace-Gamma integral `∫_0^∞ x^α exp(-z x) dx = Γ(α + 1) z^{-α - 1}` for
`-1 < Re α` and `0 < Re z`. -/
theorem integral_Ioi_cpow_mul_cexp_neg_mul {α z : ℂ} (hα : -1 < α.re) (hz : 0 < z.re) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ α * Complex.exp (-z * (x : ℂ)) =
      Complex.Gamma (α + 1) * z ^ (-α - 1) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ α * Complex.exp (-w * (x : ℂ))) U :=
    (differentiableOn_integral_Ioi_cpow_mul_cexp hα).analyticOnNhd hU_open
  have h2 : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.Gamma (α + 1) * w ^ (-α - 1)) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    intro w hw
    have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    exact ((differentiableAt_id.cpow_const hslit).const_mul _).differentiableWithinAt
  have h3 : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ Complex.ofReal_ne_one.mpr ht)⟩
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ),
      (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ α * Complex.exp (-w * (x : ℂ))) =
        Complex.Gamma (α + 1) * w ^ (-α - 1) := by
    refine h3.frequently ?_
    exact ((Eventually.filter_mono nhdsWithin_le_nhds)
      (eventually_gt_nhds zero_lt_one)).frequently.mono fun t ht ↦
      integral_Ioi_cpow_mul_cexp_neg_mul_ofReal hα ht
  exact h1.eqOn_of_preconnected_of_frequently_eq h2 hU_conn (by simp [U]) hfreq hz

/-- Abel-regularized half-line Laplace-Fourier transform of `x^α` for `-1 < α.re` and `k ≠ 0`
(Eqs. (17)–(18)): `∫ x in Ioi 0, x^α * exp (-(I * k + ε) * x) → Γ(α + 1) * (I * k)^(-α - 1)`
as `ε → 0⁺`. -/
theorem tendsto_integral_rpow_exp_halfLine {α : ℂ} (hα : -1 < α.re) {k : ℝ} (hk : k ≠ 0) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ α * Complex.exp (-(Complex.I * (k : ℂ) + (ε : ℂ)) * (x : ℂ)))
      (𝓝[>] 0) (𝓝 (Complex.Gamma (α + 1) * (Complex.I * (k : ℂ)) ^ (-α - 1))) := by
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ α * Complex.exp (-(Complex.I * (k : ℂ) + (ε : ℂ)) * (x : ℂ))) =
      Complex.Gamma (α + 1) * (Complex.I * (k : ℂ) + (ε : ℂ)) ^ (-α - 1) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hre : 0 < (Complex.I * (k : ℂ) + (ε : ℂ)).re := by simpa using hε
    exact integral_Ioi_cpow_mul_cexp_neg_mul hα hre
  have hslit : Complex.I * (k : ℂ) + ((0 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hk]))
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ Complex.Gamma (α + 1) * (Complex.I * (k : ℂ) + (ε : ℂ)) ^ (-α - 1)) 0 := by
    have harg_cont : ContinuousAt (fun ε : ℝ ↦ Complex.I * (k : ℂ) + (ε : ℂ)) 0 :=
      Continuous.continuousAt (continuous_const.add Complex.continuous_ofReal)
    have hpow_cont : ContinuousAt
        ((fun z : ℂ ↦ z ^ (-α - 1)) ∘ (fun ε : ℝ ↦ Complex.I * (k : ℂ) + (ε : ℂ))) 0 :=
      ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (-α - 1))
        (f := fun ε : ℝ ↦ Complex.I * (k : ℂ) + (ε : ℂ))
        (differentiableAt_id.cpow_const hslit).continuousAt harg_cont
    exact continuousAt_const.mul hpow_cont
  have hlim : Tendsto
      (fun ε : ℝ ↦ Complex.Gamma (α + 1) * (Complex.I * (k : ℂ) + (ε : ℂ)) ^ (-α - 1))
      (𝓝[>] 0) (𝓝 (Complex.Gamma (α + 1) * (Complex.I * (k : ℂ)) ^ (-α - 1))) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [heq] with ε hε
  exact hε.symm

/-- Abel-regularized half-line Fourier transform of `x^{n + 1/2}` for `n : ℤ` with `-1 ≤ n`
and `k ≠ 0` (Eq. (18) specialized to `α = n + 1/2`). -/
theorem tendsto_integral_halfIntPow_halfLine {n : ℤ} (hn : -1 ≤ n) {k : ℝ} (hk : k ≠ 0) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ ((n : ℂ) + 1 / 2) *
          Complex.exp (-(Complex.I * (k : ℂ) + (ε : ℂ)) * (x : ℂ)))
      (𝓝[>] 0)
      (𝓝 (Complex.Gamma ((n : ℂ) + 3 / 2) * (Complex.I * (k : ℂ)) ^ (-(n : ℂ) - 3 / 2))) := by
  have hα : -1 < ((n : ℂ) + 1 / 2).re := by
    have hn' : (-1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [add_re, intCast_re, one_div, re_ofNat, inv_re, normSq_ofNat, div_self_mul_self']
    linarith
  have h1 : ((n : ℂ) + 1 / 2) + 1 = (n : ℂ) + 3 / 2 := by ring
  have h2 : -((n : ℂ) + 1 / 2) - 1 = -(n : ℂ) - 3 / 2 := by ring
  simpa only [h1, h2] using tendsto_integral_rpow_exp_halfLine hα hk

private lemma neg_ofReal_cpow_int_add_half (n : ℤ) {t : ℝ} (ht : 0 < t) :
    ((-t : ℂ)) ^ ((n : ℂ) + 1 / 2) =
      (-1 : ℂ) ^ n * Complex.I * (t : ℂ) ^ ((n : ℂ) + 1 / 2) := by
  have hnt_ne : (-t : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht.ne')
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.cpow_def_of_ne_zero hnt_ne, Complex.cpow_def_of_ne_zero ht_ne]
  have hlog : Complex.log (-t : ℂ) = Complex.log (t : ℂ) + (Real.pi : ℂ) * Complex.I := by
    rw [← Complex.ofReal_neg, Complex.log, Complex.log, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos ht,
      Complex.arg_ofReal_of_neg (neg_lt_zero.mpr ht), Complex.arg_ofReal_of_nonneg ht.le]
    simp
  rw [hlog, add_mul, Complex.exp_add]
  have hphase : Complex.exp ((Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1 / 2)) =
      (-1 : ℂ) ^ n * Complex.I := by
    have harg : (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) =
        (n : ℂ) * ((Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) / 2 * Complex.I := by ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I,
      Complex.exp_pi_div_two_mul_I]
  rw [hphase]
  ring

private lemma I_mul_ofReal_cpow {m : ℝ} (hm : 0 < m) (w : ℂ) :
    (Complex.I * (m : ℂ)) ^ w =
      (m : ℂ) ^ w * Complex.exp ((Real.pi : ℂ) / 2 * Complex.I * w) := by
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have him_ne : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hm_ne
  rw [Complex.cpow_def_of_ne_zero him_ne, Complex.cpow_def_of_ne_zero hm_ne]
  have hlog : Complex.log (Complex.I * (m : ℂ)) =
      Complex.log (m : ℂ) + (Real.pi : ℂ) / 2 * Complex.I := by
    have hmul : Complex.I * (m : ℂ) = (m : ℂ) * Complex.I := mul_comm _ _
    rw [hmul, Complex.log, Complex.log, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hm, Complex.arg_real_mul _ hm, Complex.arg_I,
      Complex.arg_ofReal_of_nonneg hm.le]
    simp
  rw [hlog, add_mul, Complex.exp_add, mul_comm]

private lemma neg_I_mul_ofReal_cpow {m : ℝ} (hm : 0 < m) (w : ℂ) :
    (-Complex.I * (m : ℂ)) ^ w =
      (m : ℂ) ^ w * Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I * w)) := by
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have him_ne : -Complex.I * (m : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hm_ne
  rw [Complex.cpow_def_of_ne_zero him_ne, Complex.cpow_def_of_ne_zero hm_ne]
  have hlog : Complex.log (-Complex.I * (m : ℂ)) =
      Complex.log (m : ℂ) - (Real.pi : ℂ) / 2 * Complex.I := by
    have hmul : -Complex.I * (m : ℂ) = (m : ℂ) * (-Complex.I) := mul_comm _ _
    rw [hmul, Complex.log, Complex.log, norm_mul, norm_neg, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, Complex.arg_real_mul _ hm,
      Complex.arg_neg_I, Complex.arg_ofReal_of_nonneg hm.le]
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_zero, zero_mul, add_zero]
    ring
  rw [hlog, sub_mul, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, mul_comm]

private lemma fullLine_halfIntPow_split {n : ℤ} (hn : -1 ≤ n) (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ x : ℝ, (x : ℂ) ^ ((n : ℂ) + 1 / 2) *
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ) - (ε : ℂ) * ((|x| : ℝ) : ℂ))) =
      (-1 : ℂ) ^ n * Complex.I *
        (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℂ) + 1 / 2) *
          Complex.exp (-(Complex.I * ((-k : ℝ) : ℂ) + (ε : ℂ)) * (t : ℂ))) +
      (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ ((n : ℂ) + 1 / 2) *
        Complex.exp (-(Complex.I * (k : ℂ) + (ε : ℂ)) * (x : ℂ))) := by
  have hα : -1 < ((n : ℂ) + 1 / 2).re := by
    have hn' : (-1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [add_re, intCast_re, one_div, re_ofNat, inv_re, normSq_ofNat, div_self_mul_self']
    linarith
  let g : ℝ → ℂ := fun x ↦ (x : ℂ) ^ ((n : ℂ) + 1 / 2) *
    Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ) - (ε : ℂ) * ((|x| : ℝ) : ℂ))
  have hint_pos : IntegrableOn g (Set.Ioi 0) := by
    refine (integrableOn_Ioi_cpow_mul_cexp_neg_mul hα (by simpa using hε :
      0 < (Complex.I * (k : ℂ) + (ε : ℂ)).re)).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    rw [abs_of_pos hx]
    congr 2; ring
  have hint_neg_ioi : IntegrableOn (fun t : ℝ ↦ g (-t)) (Set.Ioi 0) := by
    have hbase := (integrableOn_Ioi_cpow_mul_cexp_neg_mul hα (by simpa using hε :
      0 < (Complex.I * ((-k : ℝ) : ℂ) + (ε : ℂ)).re)).const_mul ((-1 : ℂ) ^ n * Complex.I)
    refine IntegrableOn.congr_fun hbase (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    dsimp only [g]
    simp only [Complex.ofReal_neg, abs_neg, abs_of_pos ht0]
    rw [neg_ofReal_cpow_int_add_half n ht0]
    ring_nf
  have hint_neg : IntegrableOn g (Set.Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio, ← integrable_indicator_iff measurableSet_Iio]
    have hind_ioi : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ g (-t))) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hint_neg_ioi
    refine hind_ioi.comp_neg.congr (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x < 0
    · have hx' : 0 < -x := neg_pos.mpr hx
      simp [hx, hx']
    · have hx' : ¬ (0 < -x) := by linarith
      simp [hx, hx']
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_neg hint_pos]
  congr 1
  · rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_comp_neg_vol ((Set.Iio (0 : ℝ)).indicator g), ← integral_const_mul,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · have ht' : -t < 0 := neg_lt_zero.mpr ht
      simp only [Set.mem_Ioi, ht, Set.indicator_of_mem, Set.mem_Iio, ht', g, Complex.ofReal_neg,
        abs_neg, abs_of_pos ht]
      rw [neg_ofReal_cpow_int_add_half n ht]
      ring_nf
    · have ht' : ¬ (-t < 0) := by linarith
      simp [ht, ht']
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    dsimp only [g]
    rw [abs_of_pos hx]
    congr 2; ring

/-- Symmetric Abel-damped full-line Fourier transform of `x^{n + 1/2}` for `n : ℤ` with `-1 ≤ n`
at positive frequencies `0 < k` (Eq. (19) repaired): converges as `ε → 0⁺` to
`2 * Γ(n + 3/2) * (I * k)^(-n - 3/2)`. -/
theorem tendsto_integral_halfIntPow_pos_freq {n : ℤ} (hn : -1 ≤ n) {k : ℝ} (hk : 0 < k) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x : ℝ,
        (x : ℂ) ^ ((n : ℂ) + 1 / 2) *
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ) - (ε : ℂ) * ((|x| : ℝ) : ℂ)))
      (𝓝[>] 0)
      (𝓝 (2 * Complex.Gamma ((n : ℂ) + 3 / 2) * (Complex.I * (k : ℂ)) ^ (-(n : ℂ) - 3 / 2))) := by
  have hpos := tendsto_integral_halfIntPow_halfLine hn hk.ne'
  have hneg := (tendsto_integral_halfIntPow_halfLine hn (neg_ne_zero.mpr hk.ne')).const_mul
    ((-1 : ℂ) ^ n * Complex.I)
  have hsum := hneg.add hpos
  have hphase_eq : (-1 : ℂ) ^ n * Complex.I *
      (Complex.Gamma ((n : ℂ) + 3 / 2) * (Complex.I * ((-k : ℝ) : ℂ)) ^ (-(n : ℂ) - 3 / 2)) =
      Complex.Gamma ((n : ℂ) + 3 / 2) * (Complex.I * (k : ℂ)) ^ (-(n : ℂ) - 3 / 2) := by
    have hneg_k : Complex.I * ((-k : ℝ) : ℂ) = -Complex.I * (k : ℂ) := by push_cast; ring
    rw [hneg_k, neg_I_mul_ofReal_cpow hk, I_mul_ofReal_cpow hk]
    have hphase_id : (-1 : ℂ) ^ n * Complex.I *
        Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I * (-(n : ℂ) - 3 / 2))) =
        Complex.exp ((Real.pi : ℂ) / 2 * Complex.I * (-(n : ℂ) - 3 / 2)) := by
      have h1 : (-1 : ℂ) ^ n = Complex.exp ((n : ℂ) * ((Real.pi : ℂ) * Complex.I)) := by
        rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
      have hI : Complex.I = Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) :=
        Complex.exp_pi_div_two_mul_I.symm
      rw [h1]
      conv_lhs => lhs; rhs; rw [hI]
      rw [← Complex.exp_add, ← Complex.exp_add]
      have hdiff : ((n : ℂ) * ((Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) / 2 * Complex.I +
          -((Real.pi : ℂ) / 2 * Complex.I * (-(n : ℂ) - 3 / 2))) =
          (Real.pi : ℂ) / 2 * Complex.I * (-(n : ℂ) - 3 / 2) +
            ((n + 1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    calc (-1 : ℂ) ^ n * Complex.I * (Complex.Gamma ((n : ℂ) + 3 / 2) *
            ((k : ℂ) ^ (-(n : ℂ) - 3 / 2) *
              Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I * (-(n : ℂ) - 3 / 2)))))
        = Complex.Gamma ((n : ℂ) + 3 / 2) * (k : ℂ) ^ (-(n : ℂ) - 3 / 2) *
            ((-1 : ℂ) ^ n * Complex.I *
              Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I * (-(n : ℂ) - 3 / 2)))) := by ring
      _ = Complex.Gamma ((n : ℂ) + 3 / 2) * ((k : ℂ) ^ (-(n : ℂ) - 3 / 2) *
            Complex.exp ((Real.pi : ℂ) / 2 * Complex.I * (-(n : ℂ) - 3 / 2))) := by
          rw [hphase_id]; ring
  rw [hphase_eq, ← two_mul] at hsum
  have htwo : 2 * (Complex.Gamma ((n : ℂ) + 3 / 2) *
      (Complex.I * (k : ℂ)) ^ (-(n : ℂ) - 3 / 2)) =
      2 * Complex.Gamma ((n : ℂ) + 3 / 2) * (Complex.I * (k : ℂ)) ^ (-(n : ℂ) - 3 / 2) := by ring
  rw [htwo] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (fullLine_halfIntPow_split hn k hε).symm

/-- Symmetric Abel-damped full-line Fourier transform of `x^{n + 1/2}` for `n : ℤ` with `-1 ≤ n`
at negative frequencies `k < 0` (Eq. (19) repaired): converges as `ε → 0⁺` to `0`. -/
theorem tendsto_integral_halfIntPow_neg_freq {n : ℤ} (hn : -1 ≤ n) {k : ℝ} (hk : k < 0) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x : ℝ,
        (x : ℂ) ^ ((n : ℂ) + 1 / 2) *
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ) - (ε : ℂ) * ((|x| : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 0) := by
  have hpos := tendsto_integral_halfIntPow_halfLine hn hk.ne
  have hneg := (tendsto_integral_halfIntPow_halfLine hn (neg_ne_zero.mpr hk.ne)).const_mul
    ((-1 : ℂ) ^ n * Complex.I)
  have hsum := hneg.add hpos
  let m : ℝ := -k
  have hm : 0 < m := neg_pos.mpr hk
  have hphase_eq : (-1 : ℂ) ^ n * Complex.I *
      (Complex.Gamma ((n : ℂ) + 3 / 2) * (Complex.I * ((-k : ℝ) : ℂ)) ^ (-(n : ℂ) - 3 / 2)) =
      -(Complex.Gamma ((n : ℂ) + 3 / 2) * (Complex.I * (k : ℂ)) ^ (-(n : ℂ) - 3 / 2)) := by
    have hk_eq : Complex.I * (k : ℂ) = -Complex.I * (m : ℂ) := by
      dsimp only [m]; push_cast; ring
    have hneg_k : Complex.I * ((-k : ℝ) : ℂ) = Complex.I * (m : ℂ) := by
      dsimp only [m]
    rw [hk_eq, hneg_k, I_mul_ofReal_cpow hm, neg_I_mul_ofReal_cpow hm]
    have hphase_id : (-1 : ℂ) ^ n * Complex.I *
        Complex.exp ((Real.pi : ℂ) / 2 * Complex.I * (-(n : ℂ) - 3 / 2)) =
        -Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I * (-(n : ℂ) - 3 / 2))) := by
      have h1 : (-1 : ℂ) ^ n = Complex.exp ((n : ℂ) * ((Real.pi : ℂ) * Complex.I)) := by
        rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
      have hI : Complex.I = Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) :=
        Complex.exp_pi_div_two_mul_I.symm
      rw [h1]
      conv_lhs => lhs; rhs; rw [hI]
      rw [← Complex.exp_add, ← Complex.exp_add]
      have hdiff : ((n : ℂ) * ((Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) / 2 * Complex.I +
          (Real.pi : ℂ) / 2 * Complex.I * (-(n : ℂ) - 3 / 2)) =
          -((Real.pi : ℂ) / 2 * Complex.I * (-(n : ℂ) - 3 / 2)) -
            ((Real.pi : ℂ) * Complex.I) := by ring
      rw [hdiff, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    calc (-1 : ℂ) ^ n * Complex.I * (Complex.Gamma ((n : ℂ) + 3 / 2) *
            ((m : ℂ) ^ (-(n : ℂ) - 3 / 2) *
              Complex.exp ((Real.pi : ℂ) / 2 * Complex.I * (-(n : ℂ) - 3 / 2))))
        = Complex.Gamma ((n : ℂ) + 3 / 2) * (m : ℂ) ^ (-(n : ℂ) - 3 / 2) *
            ((-1 : ℂ) ^ n * Complex.I *
              Complex.exp ((Real.pi : ℂ) / 2 * Complex.I * (-(n : ℂ) - 3 / 2))) := by ring
      _ = -(Complex.Gamma ((n : ℂ) + 3 / 2) * ((m : ℂ) ^ (-(n : ℂ) - 3 / 2) *
            Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I * (-(n : ℂ) - 3 / 2))))) := by
          rw [hphase_id]; ring
  rw [hphase_eq, neg_add_cancel] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (fullLine_halfIntPow_split hn k hε).symm

end Papers.arxiv_1912_11614

end

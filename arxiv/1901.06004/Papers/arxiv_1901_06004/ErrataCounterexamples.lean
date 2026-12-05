module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifu Zheng, "Generalized Watson Transforms
   II: The Complementary Series of GL(2, R)", arXiv:1901.06004 (v1),
   https://arxiv.org/abs/1901.06004. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_06004.RhoDenseAndBorel

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Formal Counterexamples for Source Discrepancies

This module formalizes four explicit counterexamples on the canonical weighted spaces $V_s$, $H_s$,
and $L^2(\mathbb{R})$ demonstrating why four printed statements in Qifu Zheng, *"Generalized
Watson Transforms II: The Complementary Series of $\mathrm{GL}(2, \mathbb{R})$"*
(`arXiv:1901.06004v1`) require repair:

1. **Misprinted right-hand side integrand in Pitt's inequality**: testing on dilated Gaussians
   $f_a(x) = e^{-a x^2 / 2}$ as $a \to 0^+$ disproves the printed inequality
   $\int_{\mathbb{R}} |\hat{f}(x)|^2 |x|^{-s}\,dx \le C \int_{\mathbb{R}} |\hat{f}(x)|^2 |x|^s\,dx$
   for every $0 < s < 1$.
2. **Gaussian and Hermite Fourier eigenfunction typos**: evaluating at $x = 0$ and $x = 1$
   disproves $\mathcal{F}\lambda = \mu$ and $\mathcal{F}\mu = -i\mu$ for $\lambda(x) = e^{-x^2/2}$
   and $\mu(x) = x e^{-x^2/2}$.
3. **Non-surjectivity of $\mathcal{F} : V_s \to H_s$ at $s = 1/2$**: the indicator function
   $g_0 = \mathbf{1}_{[-1, 1]}$ belongs to $H_{1/2}$ with inverse Fourier transform
   $\sin(x) / (\pi x) \notin V_{1/2}$, disproving $\mathcal{F} V_s = H_s$.
4. **Non-integrable exponent in the odd cyclic generator**: for every $0 < \mathrm{Re}(s) < 1$,
   the printed integrand $y \mapsto y (1 + y^2)^{-(s + 1)/2}$ (at $x = 0$) fails to belong to
   $L^1(\mathbb{R})$ or $V_{\mathrm{Re}(s)}$.

## Main declarations

* `Papers.arxiv_1901_06004.not_pitt_inequality_with_fourier_rhs`: disproof of the printed Pitt
  inequality having $|\hat{f}(x)|^2 |x|^s$ on the right-hand side for $0 < s < 1$.
* `Papers.arxiv_1901_06004.angularFourierIntegral_gaussianFun_ne_hermiteOneFun`,
  `Papers.arxiv_1901_06004.angularFourierIntegral_hermiteOneFun_ne_neg_I_mul`: disproofs of
  $\mathcal{F}\lambda = \mu$ and $\mathcal{F}\mu = -i\mu$.
* `Papers.arxiv_1901_06004.exists_mem_weightedL2H_not_mem_range_fourierVToH`: non-surjectivity
  of $\mathcal{F}_{V \to H} : V_{1/2} \to H_{1/2}$.
* `Papers.arxiv_1901_06004.paperPsiIntegrand`,
  `Papers.arxiv_1901_06004.not_integrable_paperPsiIntegrand`,
  `Papers.arxiv_1901_06004.not_memLp_paperPsiIntegrand_measureV`: non-integrability and
  non-membership in $V_{\mathrm{Re}(s)}$ of $y \mapsto y (1 + y^2)^{-(s + 1)/2}$ for
  $0 < \mathrm{Re}(s) < 1$.

## Source correspondence

* `main.tex`, Section 4, Theorem 4.1 (Eq. (4.1), lines 167--175):
  `not_pitt_inequality_with_fourier_rhs`.
* `main.tex`, Section 4, Lemma 4.2 proof (line 197):
  `angularFourierIntegral_gaussianFun_ne_hermiteOneFun`,
  `angularFourierIntegral_hermiteOneFun_ne_neg_I_mul`.
* `main.tex`, Section 4, Lemma 4.2 proof (Eq. (4.2), lines 213--218):
  `exists_mem_weightedL2H_not_mem_range_fourierVToH`.
* `main.tex`, Section 5, Lemma 5.4 (Eq. (5.4), line 354): `paperPsiIntegrand`,
  `not_integrable_paperPsiIntegrand`, `not_memLp_paperPsiIntegrand_measureV`.

## Formalization notes

* This module supplies the formal Lean counterexamples accompanying the four source discrepancies
  recorded in `README.md` (`## Formalization Notes`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace Real Topology

namespace Papers.arxiv_1901_06004

/-! ### 1. Counterexample to Pitt's Inequality with $|\hat{f}(x)|^2 |x|^s$ on the RHS -/

private lemma gaussianFun_eq (x : ℝ) : gaussianFun x = Real.exp (-x ^ 2 / 2) := rfl

private lemma hermiteOneFun_eq (x : ℝ) : hermiteOneFun x = (x : ℂ) * Real.exp (-x ^ 2 / 2) := rfl

private lemma integrable_dilatedGaussian_real {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ ↦ gaussianFun (Real.sqrt a * y)) volume := by
  have hcongr : (fun y : ℝ ↦ gaussianFun (Real.sqrt a * y)) =
      fun y : ℝ ↦ ((Real.exp (-(a / 2) * y ^ 2) : ℝ) : ℂ) := by
    ext y; rw [gaussianFun_eq]; congr 2; rw [mul_pow, Real.sq_sqrt ha.le]; ring
  rw [hcongr]
  refine (integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun y ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

private lemma angularFourierIntegral_dilatedGaussian {a : ℝ} (ha : 0 < a) (x : ℝ) :
    angularFourierIntegral (fun y : ℝ ↦ gaussianFun (Real.sqrt a * y)) x =
      ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) * gaussianFun (x / Real.sqrt a) := by
  have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  rw [angularFourierIntegral_def]
  have hcov := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ Complex.exp (-Complex.I * ((x / Real.sqrt a : ℝ) : ℂ) * (u : ℂ)) *
      gaussianFun u) (Real.sqrt a)
  have hcongr :
      (fun y : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * gaussianFun (Real.sqrt a * y)) =
        fun y : ℝ ↦ Complex.exp (-Complex.I * ((x / Real.sqrt a : ℝ) : ℂ) *
          ((Real.sqrt a * y : ℝ) : ℂ)) * gaussianFun (Real.sqrt a * y) := by
    ext y; congr 2; push_cast
    have hsq_c : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
    field_simp [hsq_c]
  rw [hcongr, hcov, abs_inv, abs_of_pos hsq_pos, Complex.real_smul,
    ← angularFourierIntegral_def, angularFourierIntegral_gaussianFun, ← mul_assoc,
    ← Complex.ofReal_mul]
  congr 2
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1; ring

private lemma norm_sq_angularFourierIntegral_dilatedGaussian {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ‖angularFourierIntegral (fun y : ℝ ↦ gaussianFun (Real.sqrt a * y)) x‖ ^ 2 =
      (2 * Real.pi / a) * Real.exp (-x ^ 2 / a) := by
  rw [angularFourierIntegral_dilatedGaussian ha x, gaussianFun_eq]
  rw [norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.sq_sqrt (by positivity), sq, ← Real.exp_add]
  congr 2
  rw [div_pow, Real.sq_sqrt ha.le]; ring

private lemma integrableOn_abs_rpow_Icc_neg_one_one {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun u : ℝ ↦ |u| ^ r) (Icc (-1 : ℝ) 1) volume := by
  have hIoc : IntegrableOn (fun u : ℝ ↦ |u| ^ r) (Ioc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hr)).congr_fun
      (fun u hu ↦ by rw [abs_of_pos hu.1]) measurableSet_Ioc
  have hIcc_pos : IntegrableOn (fun u : ℝ ↦ |u| ^ r) (Icc 0 1) volume := by
    have hu : Icc (0 : ℝ) 1 = {0} ∪ Ioc 0 1 := by
      ext u; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.imp Eq.symm (fun hlt ↦ ⟨hlt, h2⟩),
        fun h ↦ h.elim (fun h0 ↦ ⟨h0.ge, h0 ▸ zero_le_one⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩)⟩
    rw [hu, integrableOn_union]; exact ⟨integrableOn_singleton (hx := by simp), hIoc⟩
  have hIcc_neg : IntegrableOn (fun u : ℝ ↦ |u| ^ r) (Icc (-1) 0) volume := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc 0 1 = Icc (-1) 0 := by
      ext u; simp only [mem_preimage, mem_Icc]
      constructor <;> (rintro ⟨h1, h2⟩; constructor <;> linarith)
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun u : ℝ ↦ |u| ^ r) (s := Icc 0 1)
    rw [hpre] at hcomp
    exact (hcomp.mpr hIcc_pos).congr_fun (fun u _ ↦ by simp [abs_neg]) measurableSet_Icc
  rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one, integrableOn_union]
  exact ⟨hIcc_neg, hIcc_pos⟩

private lemma integrable_abs_rpow_mul_exp_neg_sq {r : ℝ} (hr : -1 < r) (hr1 : r < 1) :
    Integrable (fun u : ℝ ↦ |u| ^ r * Real.exp (-u ^ 2)) volume := by
  have hmeas : Measurable fun u : ℝ ↦ |u| ^ r * Real.exp (-u ^ 2) := by fun_prop
  have h_in : IntegrableOn (fun u : ℝ ↦ |u| ^ r * Real.exp (-u ^ 2)) (Icc (-1 : ℝ) 1) volume := by
    refine (integrableOn_abs_rpow_Icc_neg_one_one hr).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg u) _) (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg u) _)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
  have h_out : IntegrableOn (fun u : ℝ ↦ |u| ^ r * Real.exp (-u ^ 2)) (Icc (-1 : ℝ) 1)ᶜ volume := by
    have hsq : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-u ^ 2)) volume := by
      have hdom2 : Integrable (fun u : ℝ ↦ (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
      refine hdom2.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg u) (Real.exp_nonneg _))]
      have hu : u ^ 2 ≤ 2 * Real.exp ((1 / 2 : ℝ) * u ^ 2) := by
        have h := Real.add_one_le_exp ((1 / 2 : ℝ) * u ^ 2)
        linarith [Real.exp_pos ((1 / 2 : ℝ) * u ^ 2)]
      calc
        u ^ 2 * Real.exp (-u ^ 2)
          ≤ (2 * Real.exp ((1 / 2 : ℝ) * u ^ 2)) * Real.exp (-u ^ 2) :=
            mul_le_mul_of_nonneg_right hu (Real.exp_nonneg _)
        _ = 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    refine ((integrable_exp_neg_mul_sq zero_lt_one).add hsq).integrableOn.mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg u) _) (Real.exp_nonneg _))]
    have hu1 : 1 ≤ |u| := by
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hlt | hgt
      · linarith [neg_le_abs u]
      · exact hgt.le.trans (le_abs_self u)
    have hrpow : |u| ^ r ≤ 1 + u ^ 2 := by
      have h1 : |u| ^ r ≤ |u| ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 hr1.le
      rw [Real.rpow_one] at h1
      nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
    simp only [Pi.add_apply, neg_one_mul]
    nlinarith [Real.exp_pos (-u ^ 2)]
  rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1), integrableOn_union]
  exact ⟨h_in, h_out⟩

private lemma integral_abs_rpow_mul_exp_neg_sq_pos {r : ℝ} (hr : -1 < r) (hr1 : r < 1) :
    0 < ∫ u : ℝ, |u| ^ r * Real.exp (-u ^ 2) := by
  let c : ℝ := min 1 ((2 : ℝ) ^ r) * Real.exp (-4)
  have hc_pos : 0 < c :=
    mul_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos r)) (Real.exp_pos _)
  have hind_int : Integrable ((Icc (1 : ℝ) 2).indicator fun _ : ℝ ↦ c) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hle : (∫ u : ℝ, (Icc (1 : ℝ) 2).indicator (fun _ : ℝ ↦ c) u) ≤
      ∫ u : ℝ, |u| ^ r * Real.exp (-u ^ 2) := by
    refine integral_mono hind_int (integrable_abs_rpow_mul_exp_neg_sq hr hr1) fun u ↦ ?_
    by_cases hu : u ∈ Icc (1 : ℝ) 2
    · rw [indicator_of_mem hu]
      have hu_abs : |u| = u := abs_of_pos (by linarith [hu.1])
      have hrpow_ge : min 1 ((2 : ℝ) ^ r) ≤ |u| ^ r := by
        rw [hu_abs]
        rcases le_or_gt 0 r with hr0 | hr0
        · exact (min_le_left _ _).trans (Real.one_le_rpow hu.1 hr0)
        · exact (min_le_right _ _).trans
            (Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2 hr0.le)
      exact mul_le_mul hrpow_ge (Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2]))
        (Real.exp_nonneg _) (Real.rpow_nonneg (abs_nonneg u) _)
    · rw [indicator_of_notMem hu]
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg u) _) (Real.exp_nonneg _)
  have hind_eval : (∫ u : ℝ, (Icc (1 : ℝ) 2).indicator (fun _ : ℝ ↦ c) u) = c := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Icc]
    norm_num
  linarith

private lemma integrable_and_integral_fourier_dilatedGaussian_rpow
    {a r : ℝ} (ha : 0 < a) (hr : -1 < r) (hr1 : r < 1) :
    Integrable (fun x : ℝ ↦
      ‖angularFourierIntegral (fun y : ℝ ↦ gaussianFun (Real.sqrt a * y)) x‖ ^ 2 * |x| ^ r) volume ∧
    (∫ x : ℝ,
      ‖angularFourierIntegral (fun y : ℝ ↦ gaussianFun (Real.sqrt a * y)) x‖ ^ 2 * |x| ^ r) =
      (2 * Real.pi * a ^ ((r - 1) / 2)) * ∫ u : ℝ, |u| ^ r * Real.exp (-u ^ 2) := by
  have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  let K : ℝ := 2 * Real.pi * a ^ ((r - 1) / 2)
  have hcongr_scale :
      (fun u : ℝ ↦
        ‖angularFourierIntegral (fun y : ℝ ↦ gaussianFun (Real.sqrt a * y))
          (Real.sqrt a * u)‖ ^ 2 * |Real.sqrt a * u| ^ r) =
      fun u : ℝ ↦ (K * Real.sqrt a⁻¹) * (|u| ^ r * Real.exp (-u ^ 2)) := by
    ext u
    rw [norm_sq_angularFourierIntegral_dilatedGaussian ha, abs_mul, abs_of_pos hsq_pos,
      Real.mul_rpow hsq_pos.le (abs_nonneg u)]
    have hexp : -(Real.sqrt a * u) ^ 2 / a = -u ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha.le]; field_simp [ha.ne']
    have hpow : (2 * Real.pi / a) * (Real.sqrt a) ^ r = K * Real.sqrt a⁻¹ := by
      dsimp only [K]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.inv_rpow ha.le,
        ← Real.rpow_mul ha.le, ← Real.rpow_neg ha.le, div_eq_mul_inv,
        ← Real.rpow_neg_one a]
      calc
        2 * Real.pi * a ^ (-1 : ℝ) * a ^ (1 / 2 * r)
          = 2 * Real.pi * (a ^ (-1 : ℝ) * a ^ (1 / 2 * r)) := by ring
        _ = 2 * Real.pi * a ^ (-1 + 1 / 2 * r) := by rw [← Real.rpow_add ha]
        _ = 2 * Real.pi * (a ^ ((r - 1) / 2) * a ^ (-(1 / 2 : ℝ))) := by
            rw [← Real.rpow_add ha]; congr 2; ring
        _ = 2 * Real.pi * a ^ ((r - 1) / 2) * a ^ (-(1 / 2 : ℝ)) := by ring
    rw [hexp]
    calc
      2 * Real.pi / a * Real.exp (-u ^ 2) * ((Real.sqrt a) ^ r * |u| ^ r)
        = ((2 * Real.pi / a) * (Real.sqrt a) ^ r) * (|u| ^ r * Real.exp (-u ^ 2)) := by ring
      _ = (K * Real.sqrt a⁻¹) * (|u| ^ r * Real.exp (-u ^ 2)) := by rw [hpow]
  have hint_comp : Integrable (fun u : ℝ ↦
      ‖angularFourierIntegral (fun y : ℝ ↦ gaussianFun (Real.sqrt a * y)) (Real.sqrt a * u)‖ ^ 2 *
        |Real.sqrt a * u| ^ r) volume := by
    rw [hcongr_scale]
    exact (integrable_abs_rpow_mul_exp_neg_sq hr hr1).const_mul _
  have hint : Integrable (fun x : ℝ ↦
      ‖angularFourierIntegral (fun y : ℝ ↦ gaussianFun (Real.sqrt a * y)) x‖ ^ 2 * |x| ^ r)
      volume :=
    (integrable_comp_mul_left_iff (g := fun x : ℝ ↦
      ‖angularFourierIntegral (fun y : ℝ ↦ gaussianFun (Real.sqrt a * y)) x‖ ^ 2 * |x| ^ r)
      hsq_pos.ne').mp hint_comp
  refine ⟨hint, ?_⟩
  have hcov := Measure.integral_comp_mul_left
    (fun x : ℝ ↦
      ‖angularFourierIntegral (fun y : ℝ ↦ gaussianFun (Real.sqrt a * y)) x‖ ^ 2 * |x| ^ r)
    (Real.sqrt a)
  rw [hcongr_scale, integral_const_mul, abs_inv, abs_of_pos hsq_pos, smul_eq_mul] at hcov
  have hsq_inv : Real.sqrt a * (Real.sqrt a)⁻¹ = 1 := mul_inv_cancel₀ hsq_pos.ne'
  have hsq_inv' : Real.sqrt a⁻¹ * Real.sqrt a = 1 := by
    rw [Real.sqrt_inv, inv_mul_cancel₀ hsq_pos.ne']
  calc
    (∫ x : ℝ,
        ‖angularFourierIntegral (fun y : ℝ ↦ gaussianFun (Real.sqrt a * y)) x‖ ^ 2 * |x| ^ r)
      = Real.sqrt a * ((Real.sqrt a)⁻¹ *
          ∫ x : ℝ, ‖angularFourierIntegral
            (fun y : ℝ ↦ gaussianFun (Real.sqrt a * y)) x‖ ^ 2 * |x| ^ r) := by
        rw [← mul_assoc, hsq_inv, one_mul]
    _ = Real.sqrt a * (K * Real.sqrt a⁻¹ * ∫ u : ℝ, |u| ^ r * Real.exp (-u ^ 2)) := by
        rw [hcov]
    _ = K * (Real.sqrt a⁻¹ * Real.sqrt a) * ∫ u : ℝ, |u| ^ r * Real.exp (-u ^ 2) := by ring
    _ = K * ∫ u : ℝ, |u| ^ r * Real.exp (-u ^ 2) := by rw [hsq_inv', mul_one]

/-- **Counterexample to the printed RHS integrand in Pitt's inequality**: for every $0 < s < 1$,
there is no constant $C \in \mathbb{R}$ such that
$$\int_{\mathbb{R}} |\hat{f}(x)|^2 |x|^{-s}\,dx \le C \int_{\mathbb{R}} |\hat{f}(x)|^2 |x|^s\,dx$$
holds for all $f \in L^1(\mathbb{R}) \cap H_s$ with $|\hat{f}(x)|^2 |x|^s \in L^1(\mathbb{R})$.
Testing on $f_a(x) = e^{-a x^2 / 2}$ yields $I(-s) \le C a^s I(s)$ with $I(\pm s) > 0$, which fails
as $a \to 0^+$. -/
theorem not_pitt_inequality_with_fourier_rhs {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ¬ ∃ C : ℝ, ∀ f : ℝ → ℂ,
      Integrable f volume →
      MemLp f 2 (measureH s) →
      Integrable (fun x : ℝ ↦ ‖angularFourierIntegral f x‖ ^ 2 * |x| ^ s) volume →
      (∫ x : ℝ, ‖angularFourierIntegral f x‖ ^ 2 * |x| ^ (-s)) ≤
        C * ∫ x : ℝ, ‖angularFourierIntegral f x‖ ^ 2 * |x| ^ s := by
  rintro ⟨C, hC⟩
  let I_neg : ℝ := ∫ u : ℝ, |u| ^ (-s) * Real.exp (-u ^ 2)
  let I_pos : ℝ := ∫ u : ℝ, |u| ^ s * Real.exp (-u ^ 2)
  have hI_neg_pos : 0 < I_neg :=
    integral_abs_rpow_mul_exp_neg_sq_pos (by linarith) (by linarith)
  have hbound : ∀ n : ℕ, I_neg ≤ C * (((n + 1 : ℝ))⁻¹) ^ s * I_pos := by
    intro n
    let a : ℝ := ((n + 1 : ℝ))⁻¹
    have ha : 0 < a := inv_pos.mpr (by positivity)
    let ua : ℝˣ := Units.mk0 (Real.sqrt a) (Real.sqrt_pos.mpr ha).ne'
    have hmemH : MemLp (fun y : ℝ ↦ gaussianFun (Real.sqrt a * y)) 2 (measureH s) :=
      memLp_gaussianFun_dilated_measureH hs0.le hs1 ua
    obtain ⟨_, heval_neg⟩ :=
      integrable_and_integral_fourier_dilatedGaussian_rpow ha (by linarith : -1 < -s)
        (by linarith : -s < 1)
    obtain ⟨hint_pos, heval_pos⟩ :=
      integrable_and_integral_fourier_dilatedGaussian_rpow ha (by linarith : -1 < s) hs1
    have hineq := hC (fun y : ℝ ↦ gaussianFun (Real.sqrt a * y))
      (integrable_dilatedGaussian_real ha) hmemH hint_pos
    rw [heval_neg, heval_pos] at hineq
    have hscale_pos : 0 < (2 * Real.pi)⁻¹ * a ^ ((s + 1) / 2) :=
      mul_pos (inv_pos.mpr Real.two_pi_pos) (Real.rpow_pos_of_pos ha _)
    have hmul := mul_le_mul_of_nonneg_left hineq hscale_pos.le
    have hpi_cancel : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 :=
      inv_mul_cancel₀ Real.two_pi_pos.ne'
    have ha_lhs : a ^ ((s + 1) / 2) * a ^ ((-s - 1) / 2) = 1 := by
      rw [← Real.rpow_add ha]
      have hexp0 : (s + 1) / 2 + (-s - 1) / 2 = 0 := by ring
      rw [hexp0, Real.rpow_zero]
    have ha_rhs : a ^ ((s + 1) / 2) * a ^ ((s - 1) / 2) = a ^ s := by
      rw [← Real.rpow_add ha]; congr 1; ring
    have hlhs_eq :
        ((2 * Real.pi)⁻¹ * a ^ ((s + 1) / 2)) * (2 * Real.pi * a ^ ((-s - 1) / 2) * I_neg) =
          I_neg := by
      calc
        ((2 * Real.pi)⁻¹ * a ^ ((s + 1) / 2)) * (2 * Real.pi * a ^ ((-s - 1) / 2) * I_neg)
          = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * (a ^ ((s + 1) / 2) * a ^ ((-s - 1) / 2)) *
              I_neg := by ring
        _ = I_neg := by rw [hpi_cancel, ha_lhs, one_mul, one_mul]
    have hrhs_eq :
        ((2 * Real.pi)⁻¹ * a ^ ((s + 1) / 2)) *
            (C * (2 * Real.pi * a ^ ((s - 1) / 2) * I_pos)) =
          C * a ^ s * I_pos := by
      calc
        ((2 * Real.pi)⁻¹ * a ^ ((s + 1) / 2)) *
            (C * (2 * Real.pi * a ^ ((s - 1) / 2) * I_pos))
          = C * ((2 * Real.pi)⁻¹ * (2 * Real.pi)) *
              (a ^ ((s + 1) / 2) * a ^ ((s - 1) / 2)) * I_pos := by ring
        _ = C * a ^ s * I_pos := by rw [hpi_cancel, ha_rhs, mul_one]
    rwa [hlhs_eq, hrhs_eq] at hmul
  have htend_inv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
  have htend_rpow : Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ))⁻¹) ^ s) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hs0.ne'] using htend_inv.rpow_const (Or.inr hs0.le)
  have htend_rhs : Tendsto (fun n : ℕ ↦ C * (((n + 1 : ℝ))⁻¹) ^ s * I_pos) atTop (𝓝 0) := by
    simpa using (htend_rpow.const_mul C).mul_const I_pos
  have hle_zero : I_neg ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend_rhs hbound
  linarith

/-! ### 2. Counterexamples to the Gaussian and Hermite Fourier Eigenfunction Identities -/

/-- **Counterexample to $\mathcal{F}\lambda = \mu$**: evaluating at $x = 0$ gives
$(\mathcal{F}\lambda)(0) = \sqrt{2\pi} \neq 0 = \mu(0)$. -/
theorem angularFourierIntegral_gaussianFun_ne_hermiteOneFun :
    angularFourierIntegral gaussianFun ≠ hermiteOneFun := by
  intro h
  have h0 := congrFun h 0
  rw [angularFourierIntegral_gaussianFun 0, gaussianFun_eq, hermiteOneFun_eq] at h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, Complex.ofReal_one, mul_one, Complex.ofReal_zero] at h0
  exact (Real.sqrt_pos.mpr Real.two_pi_pos).ne' (Complex.ofReal_eq_zero.mp h0)

/-- **Counterexample to $\mathcal{F}\mu = -i\mu$**: evaluating at $x = 1$ gives
$(\mathcal{F}\mu)(1) = -i\sqrt{2\pi}\,e^{-1/2} \neq -i e^{-1/2} = (-i\mu)(1)$. -/
theorem angularFourierIntegral_hermiteOneFun_ne_neg_I_mul :
    angularFourierIntegral hermiteOneFun ≠ (-Complex.I) • hermiteOneFun := by
  intro h
  have h1 := congrFun h 1
  rw [angularFourierIntegral_hermiteOneFun 1, Pi.smul_apply, smul_eq_mul] at h1
  have hmu1 : hermiteOneFun 1 ≠ 0 := by
    rw [hermiteOneFun_eq]; simp
  have hcancel :
      (-Complex.I * hermiteOneFun 1) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
        (-Complex.I * hermiteOneFun 1) * 1 := by
    linear_combination h1
  have hsqrt_c : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) = 1 :=
    mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hmu1) hcancel
  have hsqrt : Real.sqrt (2 * Real.pi) = 1 := by exact_mod_cast hsqrt_c
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hsqrt
  rw [Real.sq_sqrt Real.two_pi_pos.le, one_pow] at hsq
  linarith [Real.two_le_pi]

/-! ### 3. Counterexample to Surjectivity of $\mathcal{F} : V_s \to H_s$ for $s = 1/2$ -/

private def indicatorNegOneOne (y : ℝ) : ℂ :=
  (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) y

private lemma integrable_indicatorNegOneOne : Integrable indicatorNegOneOne volume :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

private lemma memLp_indicatorNegOneOne_volume : MemLp indicatorNegOneOne 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm integrable_indicatorNegOneOne.aestronglyMeasurable]
  have heq : (fun y : ℝ ↦ ‖indicatorNegOneOne y‖ ^ 2) =
      (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
    ext y; dsimp only [indicatorNegOneOne]
    by_cases hy : y ∈ Icc (-1 : ℝ) 1 <;> simp [hy]
  rw [heq]
  exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

private lemma memLp_indicatorNegOneOne_measureH :
    MemLp indicatorNegOneOne 2 (measureH (1 / 2)) := by
  rw [memLp_two_measureH_iff]
  refine ⟨integrable_indicatorNegOneOne.aestronglyMeasurable, ?_⟩
  have heq : (fun y : ℝ ↦ ‖indicatorNegOneOne y‖ ^ 2 * |y| ^ (-(1 / 2 : ℝ))) =
      (Icc (-1 : ℝ) 1).indicator (fun y : ℝ ↦ |y| ^ (-(1 / 2 : ℝ))) := by
    ext y; dsimp only [indicatorNegOneOne]
    by_cases hy : y ∈ Icc (-1 : ℝ) 1 <;> simp [hy]
  rw [heq]
  exact (integrableOn_abs_rpow_Icc_neg_one_one
    (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).integrable_indicator measurableSet_Icc

private lemma integral_exp_mul_indicatorNegOneOne {x : ℝ} (hx : x ≠ 0) :
    (∫ y : ℝ, Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) * indicatorNegOneOne y) =
      ((2 * Real.sin x / x : ℝ) : ℂ) := by
  have hind : (fun y : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) * indicatorNegOneOne y) =
      (Icc (-1 : ℝ) 1).indicator (fun y : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (y : ℂ))) := by
    ext y; dsimp only [indicatorNegOneOne]
    by_cases hy : y ∈ Icc (-1 : ℝ) 1 <;> simp [hy]
  rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hxc : Complex.I * (x : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx)
  have hderiv : ∀ y ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) /
        (Complex.I * (x : ℂ))) (Complex.exp (Complex.I * (x : ℂ) * (y : ℂ))) y := by
    intro y _
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (x : ℂ) * (t : ℂ))
        (Complex.I * (x : ℂ) * 1) y :=
      (Complex.ofRealCLM.hasDerivAt).const_mul (Complex.I * (x : ℂ))
    exact (hlin.cexp.div_const (Complex.I * (x : ℂ))).congr_deriv
      (by rw [mul_one, mul_div_cancel_right₀ _ hxc])
  have hcont_exp : Continuous fun t : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_exp.intervalIntegrable _ _)]
  have hexp_pos : Complex.I * (x : ℂ) * (1 : ℝ) = (x : ℂ) * Complex.I := by push_cast; ring
  have hexp_neg : Complex.I * (x : ℂ) * ((-1 : ℝ) : ℝ) = ((-x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [← sub_div, hexp_pos, hexp_neg, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hx]
  ring

private lemma sincTail_abs_sin_ge_half {k : ℕ} {x : ℝ}
    (hx : x ∈ Icc ((k : ℝ) * Real.pi + Real.pi / 6) ((k : ℝ) * Real.pi + 5 * Real.pi / 6)) :
    1 / 2 ≤ |Real.sin x| := by
  set t : ℝ := x - (k : ℝ) * Real.pi
  have ht1 : Real.pi / 6 ≤ t := by linarith [hx.1]
  have ht2 : t ≤ 5 * Real.pi / 6 := by linarith [hx.2]
  have hx_eq : x = t + (k : ℝ) * Real.pi := by dsimp only [t]; ring
  rw [hx_eq, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    ← Real.sin_pi_div_six]
  rcases le_or_gt t (Real.pi / 2) with hleft | hright
  · have hle := Real.monotoneOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hleft⟩ ht1
    rw [abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (Real.sin_pi_div_six ▸ hle))]
    exact hle
  · have hle : Real.sin (Real.pi / 6) ≤ Real.sin t := by
      rw [← Real.sin_pi_sub t]
      exact Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
    rw [abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (Real.sin_pi_div_six ▸ hle))]
    exact hle

/-- **Counterexample to surjectivity of $\mathcal{F} : V_s \to H_s$ at $s = 1/2$**: the indicator
$g_0 = \mathbf{1}_{[-1, 1]}$ belongs to $H_{1/2}$, whereas its unique $L^2$ inverse Fourier
transform $\sin(x) / (\pi x)$ fails to lie in $V_{1/2}$. -/
theorem exists_mem_weightedL2H_not_mem_range_fourierVToH :
    ∃ g : weightedL2H (1 / 2),
      g ∉ Set.range
        (fourierVToH (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)) := by
  have hs0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hs1 : (1 / 2 : ℝ) < 1 := by norm_num
  let g : weightedL2H (1 / 2) := memLp_indicatorNegOneOne_measureH.toLp indicatorNegOneOne
  refine ⟨g, ?_⟩
  rintro ⟨v, hv⟩
  let gL2 : Lp ℂ 2 (volume : Measure ℝ) := memLp_indicatorNegOneOne_volume.toLp indicatorNegOneOne
  have hFL2 : angularFourierEquiv (toL2OfWeightedL2V hs0 v) = gL2 := by
    apply Lp.ext
    have hae_v : (fourierVToH hs0 hs1 v : ℝ → ℂ) =ᵐ[volume] (g : ℝ → ℂ) := by rw [hv]
    exact (coeFn_fourierVToH hs0 hs1 v).symm.trans
      (hae_v.trans ((ae_eq_measureH_iff.mp memLp_indicatorNegOneOne_measureH.coeFn_toLp).trans
        memLp_indicatorNegOneOne_volume.coeFn_toLp.symm))
  have hvL2 : toL2OfWeightedL2V hs0 v = angularFourierEquiv.symm gL2 := by
    apply angularFourierEquiv.injective
    rw [hFL2, ContinuousLinearEquiv.apply_symm_apply]
  have hae_v_sinc : (v : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ ((Real.sin x / (Real.pi * x) : ℝ) : ℂ) := by
    have hae_symm := coeFn_angularFourierEquiv_symm_of_integrable
      integrable_indicatorNegOneOne memLp_indicatorNegOneOne_volume
    have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [coeFn_toL2OfWeightedL2V hs0 v, hae_symm, hne0] with x hx1 hx2 hx0
    have hcoeff :
        (toL2OfWeightedL2V hs0 v : ℝ → ℂ) x = (angularFourierEquiv.symm gL2 : ℝ → ℂ) x := by
      rw [hvL2]
    rw [← hx1, hcoeff, hx2, integral_exp_mul_indicatorNegOneOne hx0]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
    field_simp [hpi, hxc]
  let H : ℝ → ℝ := fun x ↦ (Real.sin x / (Real.pi * x)) ^ 2 * (1 + x ^ 2) ^ (1 / 2 : ℝ)
  have hH_int : Integrable H volume := by
    let v0 : ℝ → ℂ := v
    have hsq_v : Integrable (fun x : ℝ ↦ ‖v0 x‖ ^ 2) (measureV (1 / 2)) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
    rw [measureV_def, integrable_withDensity_iff_integrable_smul₀'
      (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq_v
    refine hsq_v.congr ?_
    filter_upwards [hae_v_sinc] with x hx
    dsimp only [H, v0]
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hx, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, mul_comm]
  have hH_nonneg : ∀ x : ℝ, 0 ≤ H x := fun x ↦ mul_nonneg (sq_nonneg _) (by positivity)
  let J : ℕ → Set ℝ := fun k ↦
    Icc ((k : ℝ) * Real.pi + Real.pi / 6) ((k : ℝ) * Real.pi + 5 * Real.pi / 6)
  have hJ_meas : ∀ k : ℕ, MeasurableSet (J k) := fun _ ↦ measurableSet_Icc
  have hJ_disj : ∀ ⦃k m : ℕ⦄, k ≠ m → Disjoint (J k) (J m) := by
    intro k m hkm
    wlog hlt : k < m generalizing k m
    · exact (this hkm.symm (lt_of_le_of_ne (not_lt.mp hlt) hkm.symm)).symm
    rw [Set.disjoint_left]; intro x hxk hxm
    have hkm1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hpi_pos := Real.pi_pos
    nlinarith [hxk.2, hxm.1]
  let c₀ : ℝ := 1 / (6 * Real.pi ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hJ_lower : ∀ k : ℕ, c₀ * ((k + 1 : ℝ))⁻¹ ≤ ∫ x in J k, H x := by
    intro k
    have hpi_pos := Real.pi_pos
    have hle_end : (k : ℝ) * Real.pi + Real.pi / 6 ≤ (k : ℝ) * Real.pi + 5 * Real.pi / 6 := by
      linarith
    have hmono := setIntegral_mono_on
      (integrableOn_const (C := (1 / (4 * Real.pi ^ 3)) * ((k + 1 : ℝ))⁻¹)
        (hs := measure_Icc_lt_top.ne))
      (hH_int.integrableOn) (hJ_meas k)
      (f := fun _ : ℝ ↦ (1 / (4 * Real.pi ^ 3)) * ((k + 1 : ℝ))⁻¹) (g := H) fun x hx ↦ ?_
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)] at hmono
      have hlen :
          ((k : ℝ) * Real.pi + 5 * Real.pi / 6 - ((k : ℝ) * Real.pi + Real.pi / 6)) *
            ((1 / (4 * Real.pi ^ 3)) * ((k + 1 : ℝ))⁻¹) = c₀ * ((k + 1 : ℝ))⁻¹ := by
        dsimp only [c₀]; field_simp [hpi_pos.ne']; ring
      rwa [hlen] at hmono
    · dsimp only [H]
      have hx_pos : 0 < x := by have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith [hx.1]
      have hx_le : x ≤ ((k + 1 : ℝ)) * Real.pi := by nlinarith [hx.2]
      have hsin_sq : 1 / 4 ≤ (Real.sin x) ^ 2 := by
        have h1 : (1 / 2 : ℝ) ≤ |Real.sin x| := sincTail_abs_sin_ge_half hx
        nlinarith [sq_abs (Real.sin x)]
      have hweight : x ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
        have h1 : (x ^ 2) ^ (1 / 2 : ℝ) ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (sq_nonneg x) (by linarith) (by norm_num)
        rwa [← Real.sqrt_eq_rpow, Real.sqrt_sq hx_pos.le] at h1
      have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      calc
        (1 / (4 * Real.pi ^ 3)) * ((k + 1 : ℝ))⁻¹
          = (1 / 4) / (Real.pi ^ 2 * (((k + 1 : ℝ)) * Real.pi)) := by
            field_simp [hpi_pos.ne', hk1_pos.ne']
        _ ≤ (1 / 4) / (Real.pi ^ 2 * x) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hx_le (sq_nonneg _))
        _ = ((1 / 4) / (Real.pi ^ 2 * x ^ 2)) * x := by field_simp [hpi_pos.ne', hx_pos.ne']
        _ ≤ ((Real.sin x) ^ 2 / (Real.pi ^ 2 * x ^ 2)) * (1 + x ^ 2) ^ (1 / 2 : ℝ) :=
            mul_le_mul (div_le_div_of_nonneg_right hsin_sq (by positivity)) hweight hx_pos.le
              (by positivity)
        _ = (Real.sin x / (Real.pi * x)) ^ 2 * (1 + x ^ 2) ^ (1 / 2 : ℝ) := by ring
  have hsum_bound : ∀ N : ℕ, (∑ k ∈ Finset.range N, c₀ * ((k + 1 : ℝ))⁻¹) ≤ ∫ x : ℝ, H x := by
    intro N
    calc
      (∑ k ∈ Finset.range N, c₀ * ((k + 1 : ℝ))⁻¹) ≤ ∑ k ∈ Finset.range N, ∫ x in J k, H x :=
          Finset.sum_le_sum fun k _ ↦ hJ_lower k
      _ = ∫ x in ⋃ k ∈ Finset.range N, J k, H x :=
          (integral_biUnion_finset (Finset.range N) (fun k _ ↦ hJ_meas k)
            (fun k _ m _ hkm ↦ hJ_disj hkm) (fun k _ ↦ hH_int.integrableOn)).symm
      _ ≤ ∫ x : ℝ, H x := setIntegral_le_integral hH_int (ae_of_all _ hH_nonneg)
  have hsummable_c : Summable (fun k : ℕ ↦ c₀ * ((k + 1 : ℝ))⁻¹) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg hc₀_pos.le (by positivity)) hsum_bound
  have hsummable_shift : Summable (fun k : ℕ ↦ ((k + 1 : ℝ))⁻¹) := by
    simpa [hc₀_pos.ne'] using hsummable_c.mul_left c₀⁻¹
  have hsummable_nat : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hsummable_shift)
  exact Real.not_summable_natCast_inv hsummable_nat

/-! ### 4. Counterexamples to Integrability and $V_{\mathrm{Re}(s)}$-Membership of $\psi_s$ -/

/-- The printed integrand $y \mapsto y (1 + y^2)^{-(s + 1)/2}$ (evaluated at $x = 0$) from
Section 5 (Lemma 5.4, Eq. (5.4)) of `arXiv:1901.06004v1`. -/
def paperPsiIntegrand (s : ℂ) (y : ℝ) : ℂ :=
  (y : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2)

theorem paperPsiIntegrand_def (s : ℂ) (y : ℝ) :
    paperPsiIntegrand s y = (y : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2) := by rfl

private lemma norm_paperPsiIntegrand (s : ℂ) (y : ℝ) :
    ‖paperPsiIntegrand s y‖ = |y| * (1 + y ^ 2) ^ (-(s.re + 1) / 2) := by
  rw [paperPsiIntegrand_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 1 + y ^ 2)]
  congr 2
  simp [Complex.add_re, Complex.div_ofNat]

/-- **Counterexample to $L^1$ convergence of the printed $\psi_s$ integral**: for every
$s \in \mathbb{C}$ with $0 < \mathrm{Re}(s) < 1$, the function
$y \mapsto y (1 + y^2)^{-(s + 1)/2}$ decays like $y^{-\mathrm{Re}(s)}$ as $y \to +\infty$ and
therefore is not Lebesgue integrable on $\mathbb{R}$. -/
theorem not_integrable_paperPsiIntegrand {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ¬ Integrable (paperPsiIntegrand s) volume := by
  intro hint
  let c : ℝ := (2 : ℝ) ^ ((s.re + 1) / 2)
  have hdom : IntegrableOn (fun y : ℝ ↦ c * ‖paperPsiIntegrand s y‖) (Ioi 1) volume :=
    (hint.norm.integrableOn).const_mul c
  have htail : IntegrableOn (fun y : ℝ ↦ y ^ (-s.re)) (Ioi 1) volume := by
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    have hy_pos : 0 < y := zero_lt_one.trans hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _), norm_paperPsiIntegrand,
      abs_of_pos hy_pos]
    have h1y2 : 1 + y ^ 2 ≤ 2 * y ^ 2 := by nlinarith
    have hexp_neg : -(s.re + 1) / 2 ≤ 0 := by linarith
    have hrpow_ge : (2 * y ^ 2) ^ (-(s.re + 1) / 2) ≤ (1 + y ^ 2) ^ (-(s.re + 1) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1y2 hexp_neg
    rw [Real.mul_rpow two_pos.le (sq_nonneg y), ← Real.rpow_natCast y 2,
      ← Real.rpow_mul hy_pos.le] at hrpow_ge
    have hc_cancel : c * (2 : ℝ) ^ (-(s.re + 1) / 2) = 1 := by
      dsimp only [c]
      rw [← Real.rpow_add two_pos]
      have hexp0 : (s.re + 1) / 2 + -(s.re + 1) / 2 = 0 := by ring
      rw [hexp0, Real.rpow_zero]
    have hy_comb : y * y ^ ((2 : ℕ) * (-(s.re + 1) / 2)) = y ^ (-s.re) := by
      nth_rw 1 [← Real.rpow_one y]
      rw [← Real.rpow_add hy_pos]
      congr 1; norm_num; ring
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_ge hy_pos.le)
      (by positivity : 0 ≤ c)
    have hlhs_eq :
        c * (y * ((2 : ℝ) ^ (-(s.re + 1) / 2) * y ^ ((2 : ℕ) * (-(s.re + 1) / 2)))) =
          y ^ (-s.re) := by
      calc
        c * (y * ((2 : ℝ) ^ (-(s.re + 1) / 2) * y ^ ((2 : ℕ) * (-(s.re + 1) / 2))))
          = (c * (2 : ℝ) ^ (-(s.re + 1) / 2)) * (y * y ^ ((2 : ℕ) * (-(s.re + 1) / 2))) := by ring
        _ = y ^ (-s.re) := by rw [hc_cancel, hy_comb, one_mul]
    rw [hlhs_eq, Real.rpow_natCast] at hmul
    exact hmul
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (by linarith : -1 ≤ -s.re) htail

/-- **Counterexample to $V_{\mathrm{Re}(s)}$-membership of the printed $\psi_s$ integrand**: for
every $s \in \mathbb{C}$ with $0 < \mathrm{Re}(s) < 1$, the function
$y \mapsto y (1 + y^2)^{-(s + 1)/2}$ has weighted square
$\|y (1 + y^2)^{-(s + 1)/2}\|^2 (1 + y^2)^{\mathrm{Re}(s)} = y^2 / (1 + y^2) \ge 1/2$ for
$|y| \ge 1$, so it does not belong to $V_{\mathrm{Re}(s)}$. -/
theorem not_memLp_paperPsiIntegrand_measureV {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ¬ MemLp (paperPsiIntegrand s) 2 (measureV s.re) := by
  intro hmem
  have hsq : Integrable (fun y : ℝ ↦ ‖paperPsiIntegrand s y‖ ^ 2) (measureV s.re) :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  rw [measureV_def, integrable_withDensity_iff_integrable_smul₀'
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq
  have hint_w : Integrable (fun y : ℝ ↦ ‖paperPsiIntegrand s y‖ ^ 2 * (1 + y ^ 2) ^ s.re) volume :=
    hsq.congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm])
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Ioi 1) volume := by
    refine hint_w.integrableOn.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    rw [Real.norm_of_nonneg (by norm_num), norm_paperPsiIntegrand, mul_pow, sq_abs]
    have h1y_pos : 0 < 1 + y ^ 2 := by positivity
    have hrpow_sq : ((1 + y ^ 2) ^ (-(s.re + 1) / 2)) ^ 2 = (1 + y ^ 2) ^ (-s.re - 1) := by
      rw [← Real.rpow_natCast ((1 + y ^ 2) ^ _) 2, ← Real.rpow_mul h1y_pos.le]
      congr 1; norm_num; ring
    have hrpow_comb : (1 + y ^ 2) ^ (-s.re - 1) * (1 + y ^ 2) ^ s.re = (1 + y ^ 2)⁻¹ := by
      rw [← Real.rpow_add h1y_pos, ← Real.rpow_neg_one (1 + y ^ 2)]
      congr 1; ring
    rw [hrpow_sq, mul_assoc, hrpow_comb, ← div_eq_mul_inv]
    have h1y2 : 1 + y ^ 2 ≤ 2 * y ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by norm_num) h1y_pos]
    linarith
  have hfin : volume (Ioi (1 : ℝ)) < ⊤ :=
    ((integrableOn_const_iff).mp hconst).resolve_left (by norm_num)
  rw [Real.volume_Ioi] at hfin
  exact lt_irrefl ⊤ hfin

end Papers.arxiv_1901_06004

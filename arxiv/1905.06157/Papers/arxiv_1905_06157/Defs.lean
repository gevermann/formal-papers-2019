module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shehu Maitama, Weidong Zhao, "New
   Laplace-type integral transform for solving steady heat-transfer problem", arXiv:1905.06157
   (v1), https://arxiv.org/abs/1905.06157, DOI: https://doi.org/10.2298/TSCI180110160M. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# New Laplace-Type Integral Transform: Definitions, Existence, Uniqueness, and Shift Properties

Formalizes the foundational definition, existence criterion, uniqueness theorem, linearity, and
exponential shifting properties of the two-parameter Laplace-type integral transform
$\Theta[v](s, u) = u \int_0^\infty e^{-st} v(ut)\,dt = \int_0^\infty e^{-(s/u)t} v(t)\,dt$
introduced by Maitama and Zhao (`arXiv:1905.06157v1`).

## Main declarations

- `Papers.arxiv_1905_06157.ExpOrderSet`: the set $A$ of functions of exponential order on
  $(-\infty, 0]$ and $[0, \infty)$.
- `Papers.arxiv_1905_06157.NLTransformIntegrable`, `Papers.arxiv_1905_06157.nlTransform`:
  integrability guard and the two-parameter Laplace-type integral transform $\Theta[v](s, u)$.
- `Papers.arxiv_1905_06157.nlTransform_eq_scaled_integral`: equivalence between
  $\int_0^\infty e^{-(s/u)t} v(t)\,dt$ and $u \int_0^\infty e^{-st} v(ut)\,dt$ for $u > 0$.
- `Papers.arxiv_1905_06157.complexInversionIntegrand`,
  `Papers.arxiv_1905_06157.re_complexInversionIntegrand_mul_eq_bromwich`: vertical-line Bromwich
  inversion integrand and its relation to the imaginary-shifted Laplace kernel.
- `Papers.arxiv_1905_06157.causalConv`, `Papers.arxiv_1905_06157.causalConv_comm`: causal
  convolution $(v * w)(t) = \int_0^t v(\tau) w(t - \tau)\,d\tau$ and its symmetry.
- `Papers.arxiv_1905_06157.hePoly`: He's polynomials $H_n$ for the nonlinear product
  $v \partial_x v$.
- `Papers.arxiv_1905_06157.nlTransformIntegrable_of_integrableOn_expBound`,
  `Papers.arxiv_1905_06157.nlTransformIntegrable_of_mem_expOrderSet`: sufficient conditions for
  existence of the NL-TI transform.
- `Papers.arxiv_1905_06157.eqOn_Ici_of_nlTransform_eq`: uniqueness of continuous functions on
  $[0, \infty)$ having equal NL-TI transforms.
- `Papers.arxiv_1905_06157.nlTransform_linear`: linearity of the NL-TI transform.
- `Papers.arxiv_1905_06157.nlTransform_exp_mul`,
  `Papers.arxiv_1905_06157.nlTransform_sin_three_mul`,
  `Papers.arxiv_1905_06157.nlTransform_sin_three_mul_exp_neg_four`,
  `Papers.arxiv_1905_06157.nlTransform_id_mul_exp`: exponential shifting property and exact
  evaluations on $\sin(3t)$, $\sin(3t)e^{-4t}$, and $t e^{\alpha t}$ (with Laplace and Yang
  specializations).

## Source correspondence

In `main.tex` (`arXiv:1905.06157v1`):
- Definition 1.1 (eqs. 1–3, lines 176–207): `ExpOrderSet`,
  `NLTransformIntegrable`, `nlTransform`, `nlTransform_eq_scaled_integral`,
  `complexInversionIntegrand`, `re_complexInversionIntegrand_mul_eq_bromwich`.
- Theorem 1.1 (eqs. 4–7, lines 209–249):
  `nlTransformIntegrable_of_integrableOn_expBound`,
  `nlTransformIntegrable_of_mem_expOrderSet`.
- Theorem 1.2 (eqs. 8–10, lines 254–288): `eqOn_Ici_of_nlTransform_eq`.
- Theorem 1.3 (eq. 12, lines 297–302): `causalConv`,
  `causalConv_comm`.
- Property 1 (eq. 23, lines 447–458): `nlTransform_linear`.
- Property 2 (eqs. 24–31, lines 460–526): `nlTransform_exp_mul`,
  `nlTransform_sin_three_mul`, `nlTransform_sin_three_mul_exp_neg_four`,
  `nlTransform_id_mul_exp`, `nlTransform_id_mul_exp_one_right`,
  `nlTransform_id_mul_exp_one_left`.
- Example 3 (eq. 62, lines 741–749): `hePoly`, `hePoly_zero`, `hePoly_one`, `hePoly_two`.
-/

public section

namespace Papers.arxiv_1905_06157

open MeasureTheory Set Filter
open scoped Topology

/-- The set $A$ of functions $v : \mathbb{R} \to \mathbb{R}$ of exponential order on $(-\infty, 0]$
and $[0, \infty)$: there exist $C, \xi_1, \xi_2 > 0$ such that $|v(t)| < C e^{t / \xi_2}$ for all
$t \ge 0$ and $|v(t)| < C e^{|t| / \xi_1}$ for all $t \le 0$. -/
def ExpOrderSet : Set (ℝ → ℝ) :=
  {v | ∃ C > 0, ∃ ξ₁ > 0, ∃ ξ₂ > 0,
    (∀ t ≥ 0, |v t| < C * Real.exp (t / ξ₂)) ∧
    (∀ t ≤ 0, |v t| < C * Real.exp (|t| / ξ₁))}

/-- Unfolding lemma for membership in `ExpOrderSet`. -/
@[simp] lemma mem_expOrderSet_iff {v : ℝ → ℝ} :
    v ∈ ExpOrderSet ↔ ∃ C > 0, ∃ ξ₁ > 0, ∃ ξ₂ > 0,
      (∀ t ≥ 0, |v t| < C * Real.exp (t / ξ₂)) ∧
      (∀ t ≤ 0, |v t| < C * Real.exp (|t| / ξ₁)) := Iff.rfl

/-- Integrability guard for the two-parameter Laplace-type integral transform $\Theta[v](s, u)$:
the weighted integrand $t \mapsto e^{-(s/u)t} v(t)$ is Lebesgue integrable on $(0, \infty)$. -/
def NLTransformIntegrable (v : ℝ → ℝ) (s u : ℝ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ Real.exp (-(s / u) * t) * v t) (Ioi 0)

/-- Unfolding lemma for `NLTransformIntegrable`. -/
@[simp] lemma nlTransformIntegrable_iff {v : ℝ → ℝ} {s u : ℝ} :
    NLTransformIntegrable v s u ↔
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(s / u) * t) * v t) (Ioi 0) := Iff.rfl

/-- The zero function is NL-TI integrable for all $(s, u)$. -/
lemma nlTransformIntegrable_zero (s u : ℝ) : NLTransformIntegrable 0 s u := by
  simp [NLTransformIntegrable]

/-- `NLTransformIntegrable` is closed under addition. -/
lemma NLTransformIntegrable.add {v w : ℝ → ℝ} {s u : ℝ}
    (hv : NLTransformIntegrable v s u) (hw : NLTransformIntegrable w s u) :
    NLTransformIntegrable (v + w) s u := by
  rw [nlTransformIntegrable_iff] at hv hw ⊢
  exact (hv.add hw).congr_fun (fun t _ ↦ by simp [mul_add]) measurableSet_Ioi

/-- `NLTransformIntegrable` is closed under scalar multiplication. -/
lemma NLTransformIntegrable.const_mul {v : ℝ → ℝ} {s u : ℝ} (c : ℝ)
    (hv : NLTransformIntegrable v s u) :
    NLTransformIntegrable (fun t ↦ c * v t) s u := by
  rw [nlTransformIntegrable_iff] at hv ⊢
  exact IntegrableOn.congr_fun (Integrable.const_mul hv c) (fun t _ ↦ by ring) measurableSet_Ioi

/-- The two-parameter Laplace-type integral transform
$\Theta[v](s, u) = \int_{(0, \infty)} e^{-(s/u)t} v(t)\,dt = \mathcal{L}_{\mathbb{R}}[v](s/u)$
of $v : \mathbb{R} \to \mathbb{R}$ at parameters $(s, u) \in \mathbb{R}^2$. -/
noncomputable def nlTransform (v : ℝ → ℝ) (s u : ℝ) : ℝ :=
  LaplaceTransform.realLaplaceTransform v (s / u)

/-- Unfolding lemma for `nlTransform` in terms of `LaplaceTransform.realLaplaceTransform`. -/
lemma nlTransform_def (v : ℝ → ℝ) (s u : ℝ) :
    nlTransform v s u = LaplaceTransform.realLaplaceTransform v (s / u) := by
  rw [nlTransform]

/-- Integral representation $\Theta[v](s, u) = \int_{(0, \infty)} e^{-(s/u)t} v(t)\,dt$. -/
lemma nlTransform_eq_integral (v : ℝ → ℝ) (s u : ℝ) :
    nlTransform v s u = ∫ t in Ioi (0 : ℝ), Real.exp (-(s / u) * t) * v t := by
  rw [nlTransform_def, LaplaceTransform.realLaplaceTransform_def]

/-- The NL-TI transform of the zero function vanishes identically. -/
@[simp] lemma nlTransform_zero (s u : ℝ) : nlTransform 0 s u = 0 := by
  rw [nlTransform_def, LaplaceTransform.realLaplaceTransform_zero]

private lemma integral_Ioi_comp_mul_left (g : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ t in Ioi (0 : ℝ), g (u * t)) = u⁻¹ * ∫ τ in Ioi (0 : ℝ), g τ := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hind : (Ioi (0 : ℝ)).indicator (fun t ↦ g (u * t)) =
      fun t ↦ (Ioi (0 : ℝ)).indicator g (u * t) := by
    ext t
    by_cases ht : 0 < t
    · have hut : 0 < u * t := mul_pos hu ht
      simp [Set.indicator_of_mem, ht, hut]
    · have hut : ¬ (0 < u * t) := by
        rw [mul_pos_iff_of_pos_left hu]; exact ht
      simp [Set.indicator_of_notMem, ht, hut]
  rw [hind, Measure.integral_comp_mul_left (Set.indicator (Ioi (0 : ℝ)) g) u,
    abs_inv, abs_of_pos hu, smul_eq_mul]

/-- For $u > 0$, $\Theta[v](s, u)$ coincides with the scaled integral
$u \int_{(0, \infty)} e^{-st} v(ut)\,dt$. -/
theorem nlTransform_eq_scaled_integral (v : ℝ → ℝ) (s : ℝ) {u : ℝ} (hu : 0 < u) :
    nlTransform v s u = u * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * v (u * t) := by
  rw [nlTransform_eq_integral]
  have h1 : ∀ t : ℝ, Real.exp (-s * t) * v (u * t) =
      Real.exp (-(s / u) * (u * t)) * v (u * t) := fun t ↦ by
    congr 2; field_simp [hu.ne']
  simp_rw [h1]
  rw [integral_Ioi_comp_mul_left (fun τ : ℝ ↦ Real.exp (-(s / u) * τ) * v τ) hu]
  field_simp [hu.ne']

/-- Bromwich complex inversion integrand
$\frac{1}{2\pi i} \cdot \frac{1}{u} e^{\frac{(\beta + i y) t}{u}} V(\beta + i y)$
along the vertical line $\mathrm{Re}(s) = \beta$. -/
noncomputable def complexInversionIntegrand (V : ℂ → ℝ → ℂ) (u β t y : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * (1 / (u : ℂ)) *
    Complex.exp ((((β : ℂ) + Complex.I * (y : ℂ)) * (t : ℂ)) / (u : ℂ)) *
    V ((β : ℂ) + Complex.I * (y : ℂ)) u

/-- Unfolding lemma for `complexInversionIntegrand`. -/
lemma complexInversionIntegrand_def (V : ℂ → ℝ → ℂ) (u β t y : ℝ) :
    complexInversionIntegrand V u β t y =
      (1 / (2 * Real.pi * Complex.I)) * (1 / (u : ℂ)) *
        Complex.exp ((((β : ℂ) + Complex.I * (y : ℂ)) * (t : ℂ)) / (u : ℂ)) *
        V ((β : ℂ) + Complex.I * (y : ℂ)) u := by
  rw [complexInversionIntegrand]

/-- When $V(z, u) = \mathcal{L}\{v\}(z / u)$ and $u > 0$, substituting $s = (\beta + i \omega) u$
(with contour differential $ds = i u\,d\omega$) identifies the complex Bromwich integrand in
Definition 1.1, eq. (3), with $\frac{1}{2\pi}$ times `LaplaceTransform.bromwichReIntegrand`. -/
theorem re_complexInversionIntegrand_mul_eq_bromwich (v : ℝ → ℝ) {u β t : ℝ} (hu : 0 < u) (ω : ℝ) :
    ((Complex.I * (u : ℂ)) * complexInversionIntegrand
        (fun z u' ↦ LaplaceTransform.laplaceTransform v (z / (u' : ℂ))) u (β * u) t (u * ω)).re =
      (1 / (2 * Real.pi)) * LaplaceTransform.bromwichReIntegrand v β t ω := by
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hz_div : (((β * u : ℝ) : ℂ) + Complex.I * ((u * ω : ℝ) : ℂ)) / (u : ℂ) =
      (β : ℂ) + Complex.I * (ω : ℂ) := by
    push_cast; field_simp [hu_ne]
  have hexp_div :
      ((((β * u : ℝ) : ℂ) + Complex.I * ((u * ω : ℝ) : ℂ)) * (t : ℂ)) / (u : ℂ) =
        ((β * t : ℝ) : ℂ) + ((ω * t : ℝ) : ℂ) * Complex.I := by
    rw [mul_div_right_comm, hz_div]; push_cast; ring
  rw [complexInversionIntegrand_def, hz_div, hexp_div]
  have hcancel : (Complex.I * (u : ℂ)) * ((1 / (2 * (Real.pi : ℂ) * Complex.I)) * (1 / (u : ℂ)) *
      Complex.exp (((β * t : ℝ) : ℂ) + ((ω * t : ℝ) : ℂ) * Complex.I) *
      LaplaceTransform.laplaceTransform v ((β : ℂ) + Complex.I * (ω : ℂ))) =
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (Complex.exp (((β * t : ℝ) : ℂ) + ((ω * t : ℝ) : ℂ) * Complex.I) *
        LaplaceTransform.laplaceTransform v ((β : ℂ) + Complex.I * (ω : ℂ))) := by
    push_cast
    field_simp [hu_ne, Complex.I_ne_zero]
  rw [hcancel, Complex.re_ofReal_mul, Complex.exp_add_mul_I, ← Complex.ofReal_exp,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, LaplaceTransform.bromwichReIntegrand_def]
  simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Causal convolution $(v * w)(t) = \int_{(0, t)} v(\tau) w(t - \tau)\,d\tau$
for $t \in \mathbb{R}$ (vanishing for $t \le 0$). -/
noncomputable def causalConv (v w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioo (0 : ℝ) t, v τ * w (t - τ)

/-- Unfolding lemma for `causalConv`. -/
lemma causalConv_def (v w : ℝ → ℝ) (t : ℝ) :
    causalConv v w t = ∫ τ in Ioo (0 : ℝ) t, v τ * w (t - τ) := by
  rw [causalConv]

/-- Causal convolution vanishes when $t \le 0$. -/
@[simp] lemma causalConv_of_le (v w : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    causalConv v w t = 0 := by
  rw [causalConv_def, Ioo_eq_empty_of_le ht, setIntegral_empty]

/-- Commutativity of causal convolution:
$\int_{(0, t)} v(\tau) w(t - \tau)\,d\tau = \int_{(0, t)} v(t - \tau) w(\tau)\,d\tau$. -/
theorem causalConv_comm (v w : ℝ → ℝ) (t : ℝ) :
    causalConv v w t = causalConv w v t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [causalConv_of_le, ht]
  · rw [causalConv_def, causalConv_def, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      ← intervalIntegral.integral_of_le ht.le]
    have hsub : (fun τ : ℝ ↦ v τ * w (t - τ)) = fun τ : ℝ ↦ w (t - τ) * v (t - (t - τ)) := by
      ext τ; simp [mul_comm]
    rw [hsub, intervalIntegral.integral_comp_sub_left (fun τ ↦ w τ * v (t - τ)) t]
    simp only [sub_self, sub_zero]

/-- He's polynomials $H_n(x, t) = \sum_{k=0}^n v_k(x, t) \partial_x v_{n-k}(x, t)$ decomposing
the nonlinear product $v(x, t) \partial_x v(x, t)$ for a sequence of approximations
$(v_n)_{n \ge 0}$. -/
noncomputable def hePoly (v : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), v k x t * deriv (fun ξ ↦ v (n - k) ξ t) x

/-- Unfolding lemma for `hePoly`. -/
lemma hePoly_def (v : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x t : ℝ) :
    hePoly v n x t =
      ∑ k ∈ Finset.range (n + 1), v k x t * deriv (fun ξ ↦ v (n - k) ξ t) x := by
  rw [hePoly]

/-- Zeroth He's polynomial $H_0 = v_0 \partial_x v_0$. -/
@[simp] lemma hePoly_zero (v : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    hePoly v 0 x t = v 0 x t * deriv (fun ξ ↦ v 0 ξ t) x := by
  simp [hePoly_def]

/-- First He's polynomial $H_1 = v_0 \partial_x v_1 + v_1 \partial_x v_0$. -/
lemma hePoly_one (v : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    hePoly v 1 x t =
      v 0 x t * deriv (fun ξ ↦ v 1 ξ t) x + v 1 x t * deriv (fun ξ ↦ v 0 ξ t) x := by
  simp [hePoly_def, Finset.sum_range_succ]

/-- Second He's polynomial
$H_2 = v_0 \partial_x v_2 + v_1 \partial_x v_1 + v_2 \partial_x v_0$. -/
lemma hePoly_two (v : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    hePoly v 2 x t =
      v 0 x t * deriv (fun ξ ↦ v 2 ξ t) x +
      v 1 x t * deriv (fun ξ ↦ v 1 ξ t) x +
      v 2 x t * deriv (fun ξ ↦ v 0 ξ t) x := by
  simp [hePoly_def, Finset.sum_range_succ]

/-! ### Existence, Uniqueness, Linearity, and Shifting Properties -/

/-- Exact tail exponential integral $\int_{(t_0, \infty)} C e^{-\frac{s - \beta u}{u} t}\,dt =
\frac{u}{s - \beta u} C e^{-\frac{s - \beta u}{u} t_0}$ when $u > 0$ and $\beta < s / u$. -/
theorem integral_tail_exp_bound {C β s u t₀ : ℝ} (hu : 0 < u) (hβ : β < s / u) :
    (∫ t in Ioi t₀, C * Real.exp (-((s - β * u) / u) * t)) =
      (u / (s - β * u)) * C * Real.exp (-((s - β * u) / u) * t₀) := by
  have hneg : -((s - β * u) / u) < 0 := by
    have : 0 < s / u - β := sub_pos.mpr hβ
    have heq : (s - β * u) / u = s / u - β := by field_simp [hu.ne']
    linarith
  rw [integral_const_mul, integral_exp_mul_Ioi hneg t₀]
  have hsβ : s - β * u ≠ 0 := by
    have : β * u < s := (lt_div_iff₀ hu).mp hβ
    linarith
  field_simp [hu.ne', hsβ]

/-- Sufficient condition for the existence of the NL-TI transform: if $v$ is measurable,
integrable on $(0, t_0)$ (for $t_0 \ge 0$), and satisfies $|v(t)| \le C e^{\beta t}$ on
$[t_0, \infty)$, then `NLTransformIntegrable v s u` holds whenever $\beta < s / u$. -/
theorem nlTransformIntegrable_of_integrableOn_expBound {v : ℝ → ℝ} {t₀ C β s u : ℝ}
    (ht₀ : 0 ≤ t₀) (hβ : β < s / u)
    (hmeas : AEStronglyMeasurable v (volume.restrict (Ioi 0)))
    (hint₀ : IntegrableOn v (Ioo 0 t₀))
    (hbound : ∀ t ≥ t₀, |v t| ≤ C * Real.exp (β * t)) :
    NLTransformIntegrable v s u := by
  rw [nlTransformIntegrable_iff]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 t₀ ∪ Ioi t₀ := (Ioc_union_Ioi_eq_Ioi ht₀).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-(s / u) * t)) (Icc 0 t₀) := by fun_prop
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine (hint₀.norm.const_mul M).mono'
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (hmeas.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM t (Ioo_subset_Icc_self ht)) (abs_nonneg _)
  · have hneg : -(s / u - β) < 0 := by linarith
    have hdom : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(s / u - β) * t)) (Ioi t₀) :=
      (integrableOn_exp_mul_Ioi hneg t₀).const_mul C
    refine hdom.mono'
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi ht₀) le_rfl)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(s / u) * t) * |v t|
        ≤ Real.exp (-(s / u) * t) * (C * Real.exp (β * t)) :=
          mul_le_mul_of_nonneg_left (hbound t ht.le) (Real.exp_pos _).le
      _ = C * (Real.exp (-(s / u) * t) * Real.exp (β * t)) := by ring
      _ = C * Real.exp (-(s / u - β) * t) := by rw [← Real.exp_add]; ring_nf

/-- Every measurable function in `ExpOrderSet` admits a convergent NL-TI transform for
$s / u > 1 / \xi_2$. -/
theorem nlTransformIntegrable_of_mem_expOrderSet {v : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable v (volume.restrict (Ioi 0)))
    {C ξ₂ s u : ℝ} (hs : 1 / ξ₂ < s / u)
    (hv : ∀ t ≥ 0, |v t| < C * Real.exp (t / ξ₂)) :
    NLTransformIntegrable v s u := by
  refine nlTransformIntegrable_of_integrableOn_expBound (C := C) le_rfl hs hmeas ?_ ?_
  · rw [Ioo_self]; exact integrableOn_empty
  · intro t ht
    have h1 := (hv t ht).le
    have hdiv : t / ξ₂ = (1 / ξ₂) * t := by ring
    rwa [hdiv] at h1

/-- Uniqueness of the NL-TI transform: if $v, w : \mathbb{R} \to \mathbb{R}$ are continuous on
$[0, \infty)$, satisfy exponential growth bounds $|v(t)|, |w(t)| \le C e^{\beta t}$ for $t \ge 0$,
and have equal NL-TI transforms $\Theta[v](s, u) = \Theta[w](s, u)$ for all $s > \beta u$ at some
$u > 0$, then $v(t) = w(t)$ for all $t \ge 0$. -/
theorem eqOn_Ici_of_nlTransform_eq {v w : ℝ → ℝ} {C β u : ℝ}
    (hv_cont : ContinuousOn v (Ici 0)) (hw_cont : ContinuousOn w (Ici 0))
    (hu : 0 < u)
    (hv_bound : ∀ t ≥ 0, |v t| ≤ C * Real.exp (β * t))
    (hw_bound : ∀ t ≥ 0, |w t| ≤ C * Real.exp (β * t))
    (heq : ∀ s : ℝ, β * u < s → nlTransform v s u = nlTransform w s u) :
    EqOn v w (Ici 0) := by
  let σ₀ : ℝ := β + 1
  have hσ₀ : β < σ₀ := lt_add_one β
  have hv_int : IntegrableOn (fun t ↦ Real.exp (-(σ₀ * t)) * v t) (Ioi 0) := by
    have h1 := nlTransformIntegrable_of_integrableOn_expBound (u := 1) le_rfl
      (by rw [div_one]; exact hσ₀)
      ((hv_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (by rw [Ioo_self]; exact integrableOn_empty) hv_bound
    simpa [nlTransformIntegrable_iff, div_one] using h1
  have hw_int : IntegrableOn (fun t ↦ Real.exp (-(σ₀ * t)) * w t) (Ioi 0) := by
    have h1 := nlTransformIntegrable_of_integrableOn_expBound (u := 1) le_rfl
      (by rw [div_one]; exact hσ₀)
      ((hw_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (by rw [Ioo_self]; exact integrableOn_empty) hw_bound
    simpa [nlTransformIntegrable_iff, div_one] using h1
  have hlap : ∀ σ ≥ σ₀,
      ∫ t in Ioi 0, Real.exp (-(σ * t)) * v t = ∫ t in Ioi 0, Real.exp (-(σ * t)) * w t := by
    intro σ hσ
    have hβσ : β * u < σ * u := mul_lt_mul_of_pos_right (lt_of_lt_of_le hσ₀ hσ) hu
    have h := heq (σ * u) hβσ
    rw [nlTransform_eq_integral, nlTransform_eq_integral, mul_div_cancel_right₀ _ hu.ne'] at h
    simpa only [neg_mul] using h
  have heq_Ioi : EqOn v w (Ioi 0) :=
    eq_of_laplace_eq_of_continuousOn (hv_cont.mono Ioi_subset_Ici_self)
      (hw_cont.mono Ioi_subset_Ici_self) hv_int hw_int hlap
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hv0 : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (v 0)) :=
      (hv_cont.continuousWithinAt (le_refl 0)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hw0 : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 (w 0)) :=
      (hw_cont.continuousWithinAt (le_refl 0)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hw0' : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (w 0)) :=
      hw0.congr' (eventuallyEq_nhdsWithin_of_eqOn heq_Ioi.symm)
    exact tendsto_nhds_unique hv0 hw0'
  · exact heq_Ioi hpos

/-- Linearity of the NL-TI transform:
$\Theta[\alpha v + \beta w](s, u) = \alpha \Theta[v](s, u) + \beta \Theta[w](s, u)$. -/
theorem nlTransform_linear {v w : ℝ → ℝ} {s u : ℝ} (α β : ℝ)
    (hv : NLTransformIntegrable v s u) (hw : NLTransformIntegrable w s u) :
    nlTransform (fun t ↦ α * v t + β * w t) s u =
      α * nlTransform v s u + β * nlTransform w s u := by
  rw [nlTransform_eq_integral, nlTransform_eq_integral, nlTransform_eq_integral]
  have h1 : (fun t : ℝ ↦ Real.exp (-(s / u) * t) * (α * v t + β * w t)) =
      (fun t : ℝ ↦ α * (Real.exp (-(s / u) * t) * v t) +
        β * (Real.exp (-(s / u) * t) * w t)) := by
    ext t; ring
  rw [h1, integral_add (Integrable.const_mul hv α) (Integrable.const_mul hw β),
    integral_const_mul, integral_const_mul]

/-- Exponential shifting property of the NL-TI transform:
$\Theta[e^{\alpha t} v(t)](s, u) = \Theta[v](s - \alpha u, u)$ for $u \ne 0$. -/
theorem nlTransform_exp_mul (v : ℝ → ℝ) (α s : ℝ) {u : ℝ} (hu : u ≠ 0) :
    nlTransform (fun t ↦ Real.exp (α * t) * v t) s u = nlTransform v (s - α * u) u := by
  rw [nlTransform_eq_integral, nlTransform_eq_integral]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hexp : -(s / u) * t + α * t = -((s - α * u) / u) * t := by
    field_simp [hu]; ring
  calc Real.exp (-(s / u) * t) * (Real.exp (α * t) * v t)
      = (Real.exp (-(s / u) * t) * Real.exp (α * t)) * v t := by ring
    _ = Real.exp (-(s / u) * t + α * t) * v t := by rw [← Real.exp_add]
    _ = Real.exp (-((s - α * u) / u) * t) * v t := by rw [hexp]

private lemma integral_exp_neg_mul_sin_Ioi {r ω : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * Real.sin (ω * t)) = ω / (r ^ 2 + ω ^ 2) := by
  let a : ℂ := -((r : ℂ) - Complex.I * (ω : ℂ))
  have ha : a.re < 0 := by simp [a, hr]
  have hint_c : IntegrableOn (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi ha 0
  have heval := integral_exp_mul_complex_Ioi ha 0
  have him : (∫ t in Ioi (0 : ℝ), Complex.exp (a * (t : ℂ))).im =
      ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * Real.sin (ω * t) := by
    rw [← RCLike.im_eq_complex_im, ← integral_im hint_c]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hsplit : a * (t : ℂ) = ((-r * t : ℝ) : ℂ) + ((ω * t : ℝ) : ℂ) * Complex.I := by
      dsimp [a]; push_cast; ring
    rw [RCLike.im_eq_complex_im, hsplit, Complex.exp_add_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.im_ofReal_mul, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [← him, heval]
  have h0 : a * ((0 : ℝ) : ℂ) = 0 := by simp
  rw [h0, Complex.exp_zero]
  have hden_ne : ((r : ℂ) - Complex.I * (ω : ℂ)) ≠ 0 := by
    intro h0'
    have hre := congrArg Complex.re h0'
    simp at hre
    linarith
  have hnorm_ne : r ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have halg : -(1 : ℂ) / a = (((r : ℂ) + Complex.I * (ω : ℂ)) / ((r ^ 2 + ω ^ 2 : ℝ) : ℂ)) := by
    dsimp [a]
    rw [neg_div_neg_eq, div_eq_div_iff hden_ne (Complex.ofReal_ne_zero.mpr hnorm_ne)]
    push_cast
    calc (1 : ℂ) * ((r : ℂ) ^ 2 + (ω : ℂ) ^ 2)
        = (r : ℂ) ^ 2 - (Complex.I * (ω : ℂ)) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
      _ = ((r : ℂ) + Complex.I * (ω : ℂ)) * ((r : ℂ) - Complex.I * (ω : ℂ)) := by ring
  rw [halg, Complex.div_ofReal_im]
  simp

/-- NL-TI transform of $\sin(3t)$: $\Theta[\sin(3t)](s, u) = \frac{3 u^2}{s^2 + 9 u^2}$ for
$s > 0, u > 0$. -/
theorem nlTransform_sin_three_mul {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    nlTransform (fun t ↦ Real.sin (3 * t)) s u = 3 * u ^ 2 / (s ^ 2 + 9 * u ^ 2) := by
  rw [nlTransform_eq_integral, integral_exp_neg_mul_sin_Ioi (div_pos hs hu)]
  field_simp [hu.ne']
  ring

/-- NL-TI transform of $\sin(3t) e^{-4t}$:
$\Theta[\sin(3t) e^{-4t}](s, u) = \Theta[\sin(3t)](s + 4u, u) =
\frac{3 u^2}{s^2 + 8 u s + 25 u^2}$ for $s > 0, u > 0$. -/
theorem nlTransform_sin_three_mul_exp_neg_four {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    nlTransform (fun t ↦ Real.sin (3 * t) * Real.exp (-4 * t)) s u =
      3 * u ^ 2 / (s ^ 2 + 8 * u * s + 25 * u ^ 2) := by
  have hcomm : (fun t ↦ Real.sin (3 * t) * Real.exp (-4 * t)) =
      (fun t ↦ Real.exp (-4 * t) * Real.sin (3 * t)) := by ext t; ring
  rw [hcomm, nlTransform_exp_mul _ (-4) s hu.ne']
  have hsub : s - -4 * u = s + 4 * u := by ring
  rw [hsub, nlTransform_sin_three_mul (by positivity) hu]
  ring

/-- NL-TI transform of $t e^{\alpha t}$:
$\Theta[t e^{\alpha t}](s, u) = \frac{u^2}{(s - \alpha u)^2}$ for $u > 0$ and $\alpha u < s$. -/
theorem nlTransform_id_mul_exp {α s u : ℝ} (hu : 0 < u) (hα : α * u < s) :
    nlTransform (fun t ↦ t * Real.exp (α * t)) s u = u ^ 2 / (s - α * u) ^ 2 := by
  have hcomm : (fun t ↦ t * Real.exp (α * t)) = (fun t ↦ Real.exp (α * t) * t) := by ext t; ring
  rw [hcomm, nlTransform_exp_mul _ α s hu.ne', nlTransform_eq_integral]
  have hpos : 0 < (s - α * u) / u := div_pos (sub_pos.mpr hα) hu
  have h1 : (fun t : ℝ ↦ Real.exp (-((s - α * u) / u) * t) * t) =
      (fun t : ℝ ↦ Real.exp (-(((s - α * u) / u) * t)) * t ^ (1 : ℝ)) := by
    ext t; simp
  rw [h1, integral_exp_neg_mul_rpow_Ioi (by norm_num) hpos]
  have hG : Real.Gamma (1 + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hpow : ((s - α * u) / u) ^ ((1 : ℝ) + 1) = ((s - α * u) / u) ^ (2 : ℕ) := by
    norm_num
  rw [hG, hpow]
  field_simp [hu.ne', (sub_pos.mpr hα).ne']

/-- Specialization of $\Theta[t e^{\alpha t}](s, u)$ at $u = 1$ recovering the Laplace transform
$\frac{1}{(s - \alpha)^2}$. -/
theorem nlTransform_id_mul_exp_one_right {α s : ℝ} (hα : α < s) :
    nlTransform (fun t ↦ t * Real.exp (α * t)) s 1 = 1 / (s - α) ^ 2 := by
  simpa using nlTransform_id_mul_exp zero_lt_one (by simpa using hα)

/-- Specialization of $\Theta[t e^{\alpha t}](s, u)$ at $s = 1$ recovering the Yang transform
$\frac{u^2}{(1 - \alpha u)^2}$. -/
theorem nlTransform_id_mul_exp_one_left {α u : ℝ} (hu : 0 < u) (hα : α * u < 1) :
    nlTransform (fun t ↦ t * Real.exp (α * t)) 1 u = u ^ 2 / (1 - α * u) ^ 2 :=
  nlTransform_id_mul_exp hu hα

end Papers.arxiv_1905_06157

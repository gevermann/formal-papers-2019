module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hesam Mahzoon, "Coefficient and
   Fekete-Szeg\"o problem estimates for certain subclass of analytic and bi-univalent
   functions", arXiv:1905.08600, https://arxiv.org/abs/1905.08600v1. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff

import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
import PaperLib.Analysis.UnivalentFunctions.Convexity
import PaperLib.Analysis.UnivalentFunctions.Starlike
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Section 1: Analytic and Bi-Univalent Strip Subclasses and Carathéodory Fekete–Szegö Lemma

Formalizes Section 1 (Introduction and Preliminaries) of H. Mahzoon, *"Coefficient and
Fekete-Szeg\"o problem estimates for certain subclass of analytic and bi-univalent functions"*
(`arXiv:1905.08600` / `arXiv:1905.08600v1`, submitted 2019-05-21) under standard Lean axioms:

- The convex univalent strip map $\mathcal{B}_\alpha$, its strip image $\Omega_\alpha$, its Taylor
  series expansion, and the lower starlikeness-order function $\phi(\alpha)$.
- The analytic starlike strip subclass $\mathcal{M}(\alpha)$ (`IsClassM`), its univalence and
  starlikeness of order $\phi(\alpha)$, its subordination equivalence (`Lemma 1.1` / `lemKES`),
  and its bi-univalent counterpart $\mathcal{M}_\Sigma(\alpha)$ (`IsClassMSigma`) together with
  the limiting class $\mathcal{M}_\Sigma(1/2)$ (`IsClassMSigmaHalf`) and non-degenerate witnesses.
- The real-parameter Ma–Minda Fekete–Szegö lemma for $\mathcal{P}$ (`Lemma 1.2` / `lem. Fek-Sze`)
  with complete `iff` extremal characterizations (`caratheodoryBlend`,
  `isNormalizedCaratheodory_caratheodoryBlend`, and rotations of
  `Complex.cayleyCaratheodoryKernel` and `(1 + u * z ^ 2) / (1 - u * z ^ 2)`).

## Main declarations

- `Papers.arxiv_1905_08600.phi`, `Papers.arxiv_1905_08600.mathcalB`,
  `Papers.arxiv_1905_08600.Omega`, `Papers.arxiv_1905_08600.caratheodoryBlend`,
  `Papers.arxiv_1905_08600.isNormalizedCaratheodory_caratheodoryBlend`.
- `Papers.arxiv_1905_08600.IsClassM`, `Papers.arxiv_1905_08600.IsClassMSigma`,
  `Papers.arxiv_1905_08600.IsClassMSigmaHalf`.
- `Papers.arxiv_1905_08600.isClassM_iff_isSubordinate`,
  `Papers.arxiv_1905_08600.caratheodory_feketeSzego_le`,
  `Papers.arxiv_1905_08600.caratheodory_feketeSzego_eq_iff_lt_or_gt`,
  `Papers.arxiv_1905_08600.caratheodory_feketeSzego_eq_iff_Ioo`,
  `Papers.arxiv_1905_08600.caratheodory_feketeSzego_eq_iff_zero`,
  `Papers.arxiv_1905_08600.caratheodory_feketeSzego_eq_iff_one`.

## Source correspondence

In `main.tex` (`arXiv:1905.08600v1`):

- : `isClassM_iff_isSubordinate`.
-  and : `mathcalB`, `hasSum_mathcalB`, `isConvexAnalytic_mathcalB`,
  `image_mathcalB_eq_Omega`.
- : `IsClassMSigma`, `isClassMSigma_iff_exists_localInverse`,
  `isClassMSigma_div_one_sub_mul`.
- Remark on $\mathcal{M}_\Sigma(1/2)$: `IsClassMSigmaHalf`, `isClassMSigmaHalf_div_one_sub_mul`,
  `isClassMSigmaHalf_of_tendsto`.
- : `caratheodory_feketeSzego_le`,
  `isNormalizedCaratheodory_caratheodoryBlend`,
  `caratheodory_feketeSzego_eq_iff_lt_or_gt`, `caratheodory_feketeSzego_eq_iff_Ioo`,
  `caratheodory_feketeSzego_eq_iff_zero`, `caratheodory_feketeSzego_eq_iff_one`.

## Formalization Notes

See `README.md#formalization-notes` for details on real vs. complex parameter wording.
-/

@[expose] public section

open Complex Real Metric Set Filter Topology

namespace Papers.arxiv_1905_08600

/-! ### Private algebraic and analytic helpers -/

private lemma complex_exp_ofReal_mul_I_eq (α : ℝ) :
    Complex.exp ((α : ℂ) * I) = (Real.cos α : ℂ) + (Real.sin α : ℂ) * I := by
  rw [Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma complex_exp_neg_ofReal_mul_I_eq (α : ℝ) :
    Complex.exp (-(α : ℂ) * I) = (Real.cos α : ℂ) - (Real.sin α : ℂ) * I := by
  have h1 : -(α : ℂ) * I = ((-α : ℝ) : ℂ) * I := by rw [ofReal_neg]
  rw [h1, complex_exp_ofReal_mul_I_eq, Real.cos_neg, Real.sin_neg, ofReal_neg]
  ring

private lemma complex_sin_sub_exp_helper (α : ℝ) :
    Complex.exp ((α : ℂ) * I) - Complex.exp (-(α : ℂ) * I) = 2 * I * (Real.sin α : ℂ) := by
  rw [complex_exp_ofReal_mul_I_eq, complex_exp_neg_ofReal_mul_I_eq]
  ring

private lemma hasDerivAt_mathcalB_quot {z u v : ℂ} (hv_ne : 1 + z * v ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ (1 + w * u) / (1 + w * v))
      ((u - v) / (1 + z * v) ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w * u) u z := by
    simpa using ((hasDerivAt_id' z).mul_const u).const_add 1
  have h2 : HasDerivAt (fun w : ℂ ↦ 1 + w * v) v z := by
    simpa using ((hasDerivAt_id' z).mul_const v).const_add 1
  refine (h1.fun_div h2 hv_ne).congr_deriv ?_
  have hnum : u * (1 + z * v) - (1 + z * u) * v = u - v := by ring
  rw [hnum]

private lemma one_add_mul_exp_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (θ : ℝ) :
    0 < (1 + z * Complex.exp ((θ : ℂ) * I)).re := by
  apply TauCeti.re_pos_of_norm_sub_one_lt_one
  rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mem_ball_zero_iff.mp hz

private lemma one_add_mul_exp_neg_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (θ : ℝ) :
    0 < (1 + z * Complex.exp (-(θ : ℂ) * I)).re := by
  have h := one_add_mul_exp_re_pos hz (-θ)
  rwa [ofReal_neg] at h

private lemma div_one_add_mul_exp_mem_slitPlane (α : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + z * Complex.exp ((α : ℂ) * I)) / (1 + z * Complex.exp (-(α : ℂ) * I)) ∈ slitPlane :=
  TauCeti.div_mem_slitPlane_of_re_pos (one_add_mul_exp_neg_re_pos hz α)
    (one_add_mul_exp_re_pos hz α)

private lemma log_div_of_re_pos {w₁ w₂ : ℂ} (h₁ : 0 < w₁.re) (h₂ : 0 < w₂.re) :
    Complex.log (w₁ / w₂) = Complex.log w₁ - Complex.log w₂ := by
  have hw₁ : w₁ ≠ 0 := fun h ↦ by simp [h] at h₁
  have hw₂ : w₂ ≠ 0 := fun h ↦ by simp [h] at h₂
  have ha₁ : |w₁.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₁)
  have ha₂ : |w₂.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₂)
  have hlo : -Real.pi < (Complex.log w₁ - Complex.log w₂).im := by
    simp only [sub_im, Complex.log_im]; linarith [(abs_lt.mp ha₁).1, (abs_lt.mp ha₂).2]
  have hhi : (Complex.log w₁ - Complex.log w₂).im ≤ Real.pi := by
    simp only [sub_im, Complex.log_im]; linarith [(abs_lt.mp ha₁).2, (abs_lt.mp ha₂).1]
  have hexp : Complex.exp (Complex.log w₁ - Complex.log w₂) = w₁ / w₂ := by
    rw [Complex.exp_sub, Complex.exp_log hw₁, Complex.exp_log hw₂]
  rw [← hexp, Complex.log_exp hlo hhi]

private lemma hasDerivAt_mathcalB_abstract {c u v z : ℂ} (hc : c ≠ 0) (hdiff : u - v = c)
    (ha : 1 + z * u ≠ 0) (hb : 1 + z * v ≠ 0)
    (hslit : (1 + z * u) / (1 + z * v) ∈ slitPlane) :
    HasDerivAt (fun w : ℂ ↦ (1 / c) * Complex.log ((1 + w * u) / (1 + w * v)))
      (((1 + z * u) * (1 + z * v))⁻¹) z := by
  have hq := hasDerivAt_mathcalB_quot (z := z) (u := u) (v := v) hb
  have hd : HasDerivAt (fun w : ℂ ↦ (1 / c) * Complex.log ((1 + w * u) / (1 + w * v)))
      ((1 / c) * (((u - v) / (1 + z * v) ^ 2) / ((1 + z * u) / (1 + z * v)))) z :=
    (hq.clog hslit).const_mul (1 / c)
  refine hd.congr_deriv ?_
  rw [hdiff]
  field_simp [ha, hb, hc]

private lemma one_add_mul_exp_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (θ : ℝ) :
    1 + z * Complex.exp ((θ : ℂ) * I) ≠ 0 := fun h0 ↦ by
  have hre := one_add_mul_exp_re_pos hz θ
  rw [h0, zero_re] at hre
  exact lt_irrefl 0 hre

private lemma one_add_mul_exp_neg_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (θ : ℝ) :
    1 + z * Complex.exp (-(θ : ℂ) * I) ≠ 0 := fun h0 ↦ by
  have hre := one_add_mul_exp_neg_re_pos hz θ
  rw [h0, zero_re] at hre
  exact lt_irrefl 0 hre

private lemma isConvexAnalytic_mathcalB_alg {z u v a b : ℂ} (ha : a = 1 + z * u)
    (hb : b = 1 + z * v) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    1 + z * (-(u * b + a * v) / (a * b) ^ 2) / (a * b)⁻¹ = a⁻¹ + b⁻¹ - 1 := by
  have hua : z * u = a - 1 := by rw [ha]; ring
  have hvb : z * v = b - 1 := by rw [hb]; ring
  have hnum : -(z * u * b + a * (z * v)) = -(a - 1) * b - a * (b - 1) := by
    rw [hua, hvb]; ring
  field_simp [ha0, hb0]
  linear_combination hnum

private lemma hasSum_log_one_add {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ n / (n + 1 : ℂ)) * w ^ (n + 1)) (Complex.log (1 + w)) := by
  have h := (Complex.hasSum_taylorSeries_neg_log' (by simpa using hw : ‖-w‖ < 1)).neg
  rw [sub_neg_eq_add, neg_neg] at h
  refine h.congr_fun fun n ↦ ?_
  rw [neg_pow w (n + 1), pow_succ (-1 : ℂ) n]
  ring

private lemma normSq_sub_normSq_mathcalB_quot (α : ℝ) (w : ℂ) :
    normSq (Complex.exp ((α : ℂ) * I) - w * Complex.exp (-(α : ℂ) * I)) - normSq (w - 1) =
      -4 * Real.sin α * (w * Complex.exp (-(α : ℂ) * I)).im := by
  let u := Complex.exp ((α : ℂ) * I)
  let v := Complex.exp (-(α : ℂ) * I)
  have hu : u = (Real.cos α : ℂ) + (Real.sin α : ℂ) * I := complex_exp_ofReal_mul_I_eq α
  have hv : v = (Real.cos α : ℂ) - (Real.sin α : ℂ) * I := complex_exp_neg_ofReal_mul_I_eq α
  have huv_re : u.re = Real.cos α ∧ u.im = Real.sin α := by
    rw [hu]; simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    constructor <;> ring
  have hvv_re : v.re = Real.cos α ∧ v.im = -Real.sin α := by
    rw [hv]; simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    constructor <;> ring
  change normSq (u - w * v) - normSq (w - 1) = -4 * Real.sin α * (w * v).im
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, one_re, one_im, sub_zero]
  rw [huv_re.1, huv_re.2, hvv_re.1, hvv_re.2]
  have htrig : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  nlinarith [htrig]

private lemma mem_Omega_alg {w u v z : ℂ} (huv : u - w * v ≠ 0) (hv : 1 + z * v ≠ 0)
    (hz : z = (w - 1) / (u - w * v)) :
    (1 + z * u) / (1 + z * v) = w := by
  have hnum : 1 + z * u = w * (u - v) / (u - w * v) := by
    rw [hz]; field_simp [huv]; ring
  have hden : 1 + z * v = (u - v) / (u - w * v) := by
    rw [hz]; field_simp [huv]; ring
  have huv0 : u - v ≠ 0 := fun h ↦ hv (by rw [hden, h, zero_div])
  rw [hnum, hden, div_div_div_cancel_right₀ huv, mul_div_cancel_right₀ w huv0]

private lemma complex_add_norm_eq_iff {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a + b‖ = ‖a‖ + ‖b‖ ↔ (b / ‖b‖ : ℂ) = a / ‖a‖ := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have h1 : (‖a + b‖ ^ 2 : ℝ) = (‖a‖ + ‖b‖) ^ 2 ↔ (starRingEnd ℂ a * b).re = ‖a‖ * ‖b‖ := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]
    have hns : (‖a‖ + ‖b‖) ^ 2 = (a.re ^ 2 + a.im ^ 2) + (b.re ^ 2 + b.im ^ 2) +
        2 * (‖a‖ * ‖b‖) := by
      have ha2 : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; ring
      have hb2 : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; ring
      linarith [show (‖a‖ + ‖b‖) ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (‖a‖ * ‖b‖) by ring]
    constructor <;> intro h <;> linarith
  have hsq : ‖a + b‖ = ‖a‖ + ‖b‖ ↔ (starRingEnd ℂ a * b).re = ‖a‖ * ‖b‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), h1]
  rw [hsq]
  have h2 : ‖b / (‖b‖ : ℂ) - a / (‖a‖ : ℂ)‖ ^ 2 =
      2 - 2 * (starRingEnd ℂ a * b).re / (‖a‖ * ‖b‖) := by
    have hna : ‖a / (‖a‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg ha0.le, div_self ha0.ne']
    have hnb : ‖b / (‖b‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hb0.le, div_self hb0.ne']
    have hnsq_diff : ‖b / (‖b‖ : ℂ) - a / (‖a‖ : ℂ)‖ ^ 2 =
        ‖b / (‖b‖ : ℂ)‖ ^ 2 + ‖a / (‖a‖ : ℂ)‖ ^ 2 -
          2 * (starRingEnd ℂ (a / (‖a‖ : ℂ)) * (b / (‖b‖ : ℂ))).re := by
      simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]
      ring
    rw [hna, hnb] at hnsq_diff
    have hmul_eq : starRingEnd ℂ (a / (‖a‖ : ℂ)) * (b / (‖b‖ : ℂ)) =
        (starRingEnd ℂ a * b) / ((‖a‖ * ‖b‖ : ℝ) : ℂ) := by
      rw [map_div₀, Complex.conj_ofReal]; push_cast; ring
    rw [hmul_eq, div_ofReal_re] at hnsq_diff
    simp only [one_pow] at hnsq_diff
    rw [hnsq_diff]; ring
  constructor
  · intro h
    have h0 : ‖b / (‖b‖ : ℂ) - a / (‖a‖ : ℂ)‖ ^ 2 = 0 := by
      rw [h2, h, mul_div_cancel_right₀ (2 : ℝ) (mul_ne_zero ha0.ne' hb0.ne')]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · intro h
    have h0 : ‖b / (‖b‖ : ℂ) - a / (‖a‖ : ℂ)‖ ^ 2 = 0 := by rw [h, sub_self, norm_zero]; norm_num
    rw [h2] at h0
    have hdiv : (starRingEnd ℂ a * b).re / (‖a‖ * ‖b‖) = 1 := by linear_combination -h0 / 2
    exact (div_eq_one_iff_eq (mul_ne_zero ha0.ne' hb0.ne')).mp hdiv

private lemma exists_unit_sq_eq {t : ℂ} (ht : ‖t‖ = 1) : ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ 2 = t := by
  refine ⟨Complex.exp ((t.arg / 2 : ℝ) * I), ?_, ?_⟩
  · simpa using Complex.norm_exp_ofReal_mul_I (t.arg / 2)
  · rw [← Complex.exp_nat_mul, show (2 : ℕ) * (((t.arg / 2 : ℝ) : ℂ) * I) = (t.arg : ℂ) * I by
      push_cast; ring]
    simpa [ht] using Complex.norm_mul_exp_arg_mul_I t

private lemma isNormalizedCaratheodory_inv_coeff_two {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    deriv (fun z ↦ (p z)⁻¹) 0 = -deriv p 0 ∧
      iteratedDeriv 2 (fun z ↦ (p z)⁻¹) 0 / 2 =
        -(iteratedDeriv 2 p 0 / 2 - (deriv p 0) ^ 2) := by
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hprod : (fun z ↦ p z * (p z)⁻¹) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact mul_inv_cancel₀ (hp.ne_zero hz)
  have hq_diff : DifferentiableOn ℂ (fun z ↦ (p z)⁻¹) (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp.inv).1).1
  have hd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (deriv F z) z :=
    fun hF _ hz ↦ (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hd1_ev : (fun z ↦ deriv p z * (p z)⁻¹ + p z * deriv (fun w ↦ (p w)⁻¹) z) =ᶠ[𝓝 (0 : ℂ)]
      fun _ ↦ 0 := by
    filter_upwards [isOpen_ball.mem_nhds h0, hprod.eventuallyEq_nhds] with z hz heq
    exact ((hd hp_diff z hz).mul (hd hq_diff z hz)).deriv.symm.trans
      (heq.deriv_eq.trans (deriv_const z 1))
  have hq1 : deriv (fun z ↦ (p z)⁻¹) 0 = -deriv p 0 := by
    have h1 := hd1_ev.self_of_nhds
    simp only [hp0, inv_one, mul_one, one_mul] at h1
    linear_combination h1
  have hd2_ev := ((hd (hp_diff.deriv isOpen_ball) 0 h0).mul (hd hq_diff 0 h0)).add
    ((hd hp_diff 0 h0).mul (hd (hq_diff.deriv isOpen_ball) 0 h0))
  have hEq := hd2_ev.deriv.symm.trans (hd1_ev.deriv_eq.trans (deriv_const (0 : ℂ) 0))
  simp only [hp0, inv_one, mul_one, one_mul, hq1] at hEq
  refine ⟨hq1, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  linear_combination hEq / 2

/-! ### Strip map $\mathcal{B}_\alpha$, domain $\Omega_\alpha$, and starlikeness order $\phi$ -/

/-- The convex univalent map $\mathcal{B}_\alpha(z) =
\frac{1}{2 i \sin\alpha} \log\left(\frac{1 + z e^{i\alpha}}{1 + z e^{-i\alpha}}\right)$
onto the vertical strip $\Omega_\alpha$. -/
noncomputable def mathcalB (α : ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * I * (Real.sin α : ℂ))) * Complex.log ((1 + z * Complex.exp ((α : ℂ) * I)) /
    (1 + z * Complex.exp (-(α : ℂ) * I)))

/-- Definitional formula for `mathcalB`. -/
theorem mathcalB_def (α : ℝ) :
    mathcalB α = fun z ↦ (1 / (2 * I * (Real.sin α : ℂ))) *
      Complex.log ((1 + z * Complex.exp ((α : ℂ) * I)) /
        (1 + z * Complex.exp (-(α : ℂ) * I))) :=
  rfl

/-- Pointwise evaluation formula for `mathcalB`. -/
@[simp, grind =]
theorem mathcalB_apply (α : ℝ) (z : ℂ) :
    mathcalB α z = (1 / (2 * I * (Real.sin α : ℂ))) *
      Complex.log ((1 + z * Complex.exp ((α : ℂ) * I)) /
        (1 + z * Complex.exp (-(α : ℂ) * I))) :=
  rfl

/-- The strip map `mathcalB α` vanishes at the origin. -/
theorem mathcalB_zero (α : ℝ) : mathcalB α 0 = 0 := by
  simp [mathcalB_apply]

/-- Derivative of `mathcalB α` on `Metric.ball (0 : ℂ) 1` whenever `Real.sin α ≠ 0`. -/
theorem hasDerivAt_mathcalB {α : ℝ} (hsin : Real.sin α ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (mathcalB α)
      (((1 + z * Complex.exp ((α : ℂ) * I)) * (1 + z * Complex.exp (-(α : ℂ) * I)))⁻¹) z := by
  have h2I : (2 : ℂ) * I * (Real.sin α : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin)
  exact hasDerivAt_mathcalB_abstract h2I (complex_sin_sub_exp_helper α)
    (one_add_mul_exp_ne_zero hz α) (one_add_mul_exp_neg_ne_zero hz α)
    (div_one_add_mul_exp_mem_slitPlane α hz)

/-- For `Real.sin α ≠ 0`, `mathcalB α` is convex analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem isConvexAnalytic_mathcalB {α : ℝ} (hsin : Real.sin α ≠ 0) :
    IsConvexAnalytic (mathcalB α) := by
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (mathcalB α)
        (((1 + z * Complex.exp ((α : ℂ) * I)) * (1 + z * Complex.exp (-(α : ℂ) * I)))⁻¹) z :=
    fun _ hz ↦ hasDerivAt_mathcalB hsin hz
  have hnorm : IsNormalizedAnalytic (mathcalB α) := by
    refine isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt, mathcalB_zero α, ?_⟩
    simpa using (hd 0 (mem_ball_self one_pos)).deriv
  refine isConvexAnalytic_iff.mpr ⟨hnorm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [(hd z hz).deriv]
    exact inv_ne_zero (mul_ne_zero (one_add_mul_exp_ne_zero hz α)
      (one_add_mul_exp_neg_ne_zero hz α))
  · set u := Complex.exp ((α : ℂ) * I)
    set v := Complex.exp (-(α : ℂ) * I)
    have h1ev : deriv (mathcalB α) =ᶠ[𝓝 z] fun w ↦ ((1 + w * u) * (1 + w * v))⁻¹ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hd w hw).deriv
    have hu_ne : 1 + z * u ≠ 0 := one_add_mul_exp_ne_zero hz α
    have hv_ne : 1 + z * v ≠ 0 := one_add_mul_exp_neg_ne_zero hz α
    have hdu : HasDerivAt (fun w ↦ 1 + w * u) u z := by
      simpa using ((hasDerivAt_id' z).mul_const u).const_add 1
    have hdv : HasDerivAt (fun w ↦ 1 + w * v) v z := by
      simpa using ((hasDerivAt_id' z).mul_const v).const_add 1
    have hden_d : HasDerivAt (fun w ↦ (1 + w * u) * (1 + w * v))
        (u * (1 + z * v) + (1 + z * u) * v) z := hdu.mul hdv
    have hdd := (hden_d.inv (mul_ne_zero hu_ne hv_ne)).deriv
    have hd1 : deriv (mathcalB α) z = ((1 + z * u) * (1 + z * v))⁻¹ := (hd z hz).deriv
    have hd2 : deriv (deriv (mathcalB α)) z =
        -(u * (1 + z * v) + (1 + z * u) * v) / ((1 + z * u) * (1 + z * v)) ^ 2 :=
      h1ev.deriv_eq.trans hdd
    have halg : 1 + z * deriv (deriv (mathcalB α)) z / deriv (mathcalB α) z =
        (1 + z * u)⁻¹ + (1 + z * v)⁻¹ - 1 := by
      rw [hd1, hd2]
      exact isConvexAnalytic_mathcalB_alg rfl rfl hu_ne hv_ne
    rw [halg]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hru : (1 / 2 : ℝ) < ((1 + z * u)⁻¹).re := by
      rw [show (1 + z * u)⁻¹ = (1 - (-z * u))⁻¹ by ring_nf]
      refine Complex.one_half_lt_re_inv_one_sub ?_
      rw [mem_ball_zero_iff, norm_mul, norm_neg]
      dsimp only [u]; rw [Complex.norm_exp_ofReal_mul_I, mul_one]; exact hz1
    have hrv : (1 / 2 : ℝ) < ((1 + z * v)⁻¹).re := by
      have hv' : -(α : ℂ) * I = ((-α : ℝ) : ℂ) * I := by rw [ofReal_neg]
      rw [show (1 + z * v)⁻¹ = (1 - (-z * v))⁻¹ by ring_nf]
      refine Complex.one_half_lt_re_inv_one_sub ?_
      rw [mem_ball_zero_iff, norm_mul, norm_neg]
      dsimp only [v]; rw [hv', Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hz1
    simp only [sub_re, add_re, one_re]
    linarith

/-- For `Real.sin α ≠ 0`, `mathcalB α` is normalized schlicht on `Metric.ball (0 : ℂ) 1`. -/
theorem isSchlicht_mathcalB {α : ℝ} (hsin : Real.sin α ≠ 0) : IsSchlicht (mathcalB α) :=
  (isConvexAnalytic_mathcalB hsin).isSchlicht

/-- Power series expansion of `mathcalB α` on `Metric.ball (0 : ℂ) 1` when `Real.sin α ≠ 0`:
`mathcalB α z = ∑' n ≥ 1, (-1)^(n-1) * sin (n * α) / (n * sin α) * z^n`. -/
theorem hasSum_mathcalB {α : ℝ} (hsin : Real.sin α ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
      (if n = 0 then (0 : ℂ) else
        ((((-1 : ℝ) ^ (n - 1) * Real.sin (n * α) / (n * Real.sin α) : ℝ) : ℂ))) * z ^ n)
      (mathcalB α z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set u := Complex.exp ((α : ℂ) * I)
  set v := Complex.exp (-(α : ℂ) * I)
  have hzu : ‖z * u‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hz1
  have hzv : ‖z * v‖ < 1 := by
    have hv' : -(α : ℂ) * I = ((-α : ℝ) : ℂ) * I := by rw [ofReal_neg]
    rw [norm_mul]; dsimp only [v]; rw [hv', Complex.norm_exp_ofReal_mul_I, mul_one]; exact hz1
  have h1 : 0 < (1 + z * u).re := one_add_mul_exp_re_pos hz α
  have h2 : 0 < (1 + z * v).re := one_add_mul_exp_neg_re_pos hz α
  have hdiff := ((hasSum_log_one_add hzu).sub (hasSum_log_one_add hzv)).mul_left
    (1 / (2 * I * (Real.sin α : ℂ)))
  rw [← log_div_of_re_pos h1 h2] at hdiff
  rw [← mathcalB_apply α z] at hdiff
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, ite_eq_left rfl, zero_mul, sub_zero]
  refine hdiff.congr_fun fun n ↦ ?_
  rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
  have hexp_n : u ^ (n + 1) - v ^ (n + 1) =
      2 * I * (Real.sin (((n + 1 : ℕ) : ℝ) * α) : ℂ) := by
    have hu_n : u ^ (n + 1) = Complex.exp ((((n + 1 : ℕ) * α : ℝ) : ℂ) * I) := by
      dsimp [u]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hv_n : v ^ (n + 1) = Complex.exp (-((((n + 1 : ℕ) * α : ℝ) : ℂ)) * I) := by
      dsimp [v]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hu_n, hv_n, complex_sin_sub_exp_helper]
  have hsin_c : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hn1_c : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2I : (2 : ℂ) * I * (Real.sin α : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hsin_c
  set A : ℂ := (-1 : ℂ) ^ n * (Real.sin (((n + 1 : ℕ) : ℝ) * α) : ℂ) /
    (((n : ℂ) + 1) * (Real.sin α : ℂ))
  have hLHS : ((((-1 : ℝ) ^ n * Real.sin (((n + 1 : ℕ) : ℝ) * α) /
      (((n + 1 : ℕ) : ℝ) * Real.sin α) : ℝ) : ℂ)) = A := by
    dsimp [A]; push_cast; ring
  rw [hLHS, mul_pow, mul_pow]
  have hsub : ((-1 : ℂ) ^ n / ((n : ℂ) + 1) * (z ^ (n + 1) * u ^ (n + 1)) -
      (-1 : ℂ) ^ n / ((n : ℂ) + 1) * (z ^ (n + 1) * v ^ (n + 1))) =
      ((-1 : ℂ) ^ n / ((n : ℂ) + 1) * (u ^ (n + 1) - v ^ (n + 1))) * z ^ (n + 1) := by ring
  rw [hsub, hexp_n]
  dsimp [A]
  field_simp [h2I, hn1_c, hsin_c]

/-- First and second Taylor coefficients of `mathcalB α` at `0`: `A₁ = 1` and `A₂ = -cos α`. -/
theorem taylorCoeffZero_mathcalB_one_two {α : ℝ} (hsin : Real.sin α ≠ 0) :
    taylorCoeffZero (mathcalB α) 1 = 1 ∧ taylorCoeffZero (mathcalB α) 2 = -(Real.cos α : ℂ) := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦
        (if n = 0 then (0 : ℂ) else
          ((((-1 : ℝ) ^ (n - 1) * Real.sin (n * α) / (n * Real.sin α) : ℝ) : ℂ))) * z ^ n)
        (mathcalB α z) :=
    fun _ hz ↦ hasSum_mathcalB hsin hz
  constructor
  · rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum 1]
    simp only [one_ne_zero, ↓reduceIte, tsub_self, pow_zero, Nat.cast_one, one_mul]
    rw [Complex.ofReal_div, div_self (Complex.ofReal_ne_zero.mpr hsin)]
  · rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum 2]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.add_one_sub_one, pow_one, neg_mul, one_mul,
      Nat.cast_ofNat]
    have hsin2 : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := Real.sin_two_mul α
    rw [hsin2]
    have hsin_c : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
    rw [ofReal_div, ofReal_neg, ofReal_mul, ofReal_mul, ofReal_ofNat]
    field_simp [hsin_c]

/-- The vertical strip $\Omega_\alpha = \{\zeta \in \mathbb{C} :
(\alpha - \pi)/(2 \sin \alpha) < \mathrm{Re}\,\zeta < \alpha/(2 \sin \alpha)\}$. -/
noncomputable def Omega (α : ℝ) : Set ℂ :=
  {ζ : ℂ | (α - Real.pi) / (2 * Real.sin α) < ζ.re ∧ ζ.re < α / (2 * Real.sin α)}

/-- Definitional characterization of `Omega`. -/
theorem Omega_def (α : ℝ) :
    Omega α = {ζ : ℂ | (α - Real.pi) / (2 * Real.sin α) < ζ.re ∧ ζ.re < α / (2 * Real.sin α)} :=
  rfl

/-- Membership characterization of `Omega`. -/
@[simp, grind =]
theorem mem_Omega_iff {α : ℝ} {ζ : ℂ} :
    ζ ∈ Omega α ↔ (α - Real.pi) / (2 * Real.sin α) < ζ.re ∧ ζ.re < α / (2 * Real.sin α) :=
  Iff.rfl

private theorem mem_Omega_mem_image_mathcalB {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {ζ : ℂ} (hζ : ζ ∈ Omega α) : ζ ∈ mathcalB α '' Metric.ball (0 : ℂ) 1 := by
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
  rw [mem_Omega_iff] at hζ
  set θ : ℝ := 2 * Real.sin α * ζ.re
  have hθ_lo : α - Real.pi < θ := by
    dsimp [θ]; linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.sin α)).mp hζ.1]
  have hθ_hi : θ < α := by
    dsimp [θ]; linarith [(lt_div_iff₀ (by positivity : 0 < 2 * Real.sin α)).mp hζ.2]
  have hθ_abs : |θ| < Real.pi := abs_lt.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
  set s : ℂ := 2 * I * (Real.sin α : ℂ) * ζ
  set w : ℂ := Complex.exp s
  have hs_im : s.im = θ := by
    dsimp [s, θ]
    have hmul : 2 * I * (Real.sin α : ℂ) * ζ = ((2 * Real.sin α : ℝ) : ℂ) * (I * ζ) := by
      push_cast; ring
    rw [hmul, im_ofReal_mul, I_mul_im]
  have hw_im : (w * Complex.exp (-(α : ℂ) * I)).im < 0 := by
    have hsplit : w * Complex.exp (-(α : ℂ) * I) =
        Complex.exp ((s.re : ℂ)) * Complex.exp (((θ - α : ℝ) : ℂ) * I) := by
      dsimp [w]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hre : (s.re : ℂ) + (s.im : ℂ) * I = s := Complex.re_add_im s
      rw [hs_im] at hre
      conv_lhs => rw [← hre]
      push_cast
      ring
    rw [hsplit, ← Complex.ofReal_exp, im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    have hsin_neg : Real.sin (θ - α) < 0 := by
      rw [← neg_pos, ← Real.sin_neg]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin_neg
  have hdiff_pos :
      0 < normSq (Complex.exp ((α : ℂ) * I) - w * Complex.exp (-(α : ℂ) * I)) - normSq (w - 1) := by
    rw [normSq_sub_normSq_mathcalB_quot]
    nlinarith
  set u := Complex.exp ((α : ℂ) * I)
  set v := Complex.exp (-(α : ℂ) * I)
  have hns_uv_pos : 0 < normSq (u - w * v) := by linarith [normSq_nonneg (w - 1)]
  have huv : u - w * v ≠ 0 := normSq_pos.mp hns_uv_pos
  set z : ℂ := (w - 1) / (u - w * v)
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← normSq_eq_norm_sq,
      map_div₀, div_lt_one hns_uv_pos]
    linarith
  have hv_ne : 1 + z * v ≠ 0 := fun h0 ↦ by
    have hre := one_add_mul_exp_neg_re_pos hz_ball α
    change 0 < (1 + z * v).re at hre
    rw [h0, zero_re] at hre
    exact lt_irrefl 0 hre
  refine ⟨z, hz_ball, ?_⟩
  rw [mathcalB_apply]
  change (1 / (2 * I * (Real.sin α : ℂ))) * Complex.log ((1 + z * u) / (1 + z * v)) = ζ
  rw [mem_Omega_alg huv hv_ne rfl]
  have hlog : Complex.log w = s := by
    dsimp [w]
    exact Complex.log_exp (by rw [hs_im]; exact (abs_lt.mp hθ_abs).1)
      (by rw [hs_im]; exact (abs_lt.mp hθ_abs).2.le)
  rw [hlog]
  have h2I : (2 : ℂ) * I * (Real.sin α : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin_pos.ne')
  dsimp [s]
  rw [← mul_assoc, one_div, inv_mul_cancel₀ h2I, one_mul]

private theorem mem_image_mathcalB_mem_Omega {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : mathcalB α z ∈ Omega α := by
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
  set u := Complex.exp ((α : ℂ) * I)
  set v := Complex.exp (-(α : ℂ) * I)
  have h1re : 0 < (1 + z * u).re := one_add_mul_exp_re_pos hz α
  have h2re : 0 < (1 + z * v).re := one_add_mul_exp_neg_re_pos hz α
  set w := (1 + z * u) / (1 + z * v)
  have h1ne : 1 + z * u ≠ 0 := fun h0 ↦ by simp [h0] at h1re
  have h2ne : 1 + z * v ≠ 0 := fun h0 ↦ by simp [h0] at h2re
  have huv_ne : u - v ≠ 0 := by
    rw [complex_sin_sub_exp_helper]
    exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hsin_pos.ne')
  have huw_ne : u - w * v ≠ 0 := by
    have h : u - w * v = (u - v) / (1 + z * v) := by dsimp [w]; field_simp [h2ne]; ring
    rw [h]; exact div_ne_zero huv_ne h2ne
  have hz_eq : z = (w - 1) / (u - w * v) := by
    have h1 : w - 1 = z * (u - v) / (1 + z * v) := by dsimp [w]; field_simp [h2ne]; ring
    have h2 : u - w * v = (u - v) / (1 + z * v) := by dsimp [w]; field_simp [h2ne]; ring
    rw [h1, h2, div_div_div_cancel_right₀ h2ne, mul_div_cancel_right₀ _ huv_ne]
  have hdiff_pos : 0 < normSq (u - w * v) - normSq (w - 1) := by
    have hz1 : normSq z < 1 := by
      rw [normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg _)]
      exact mem_ball_zero_iff.mp hz
    have hns_pos : 0 < normSq (u - w * v) := normSq_pos.mpr huw_ne
    have hdiv : normSq (w - 1) / normSq (u - w * v) < 1 := by
      rw [← map_div₀, ← hz_eq]; exact hz1
    linarith [(div_lt_one hns_pos).mp hdiv]
  rw [normSq_sub_normSq_mathcalB_quot] at hdiff_pos
  have hw_im : (w * Complex.exp (-(α : ℂ) * I)).im < 0 := by nlinarith
  have hlog_eq : Complex.log w = Complex.log (1 + z * u) - Complex.log (1 + z * v) :=
    log_div_of_re_pos h1re h2re
  have ha₁ : |(1 + z * u).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1re)
  have ha₂ : |(1 + z * v).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2re)
  have hlog_im_abs : |(Complex.log w).im| < Real.pi := by
    rw [hlog_eq, sub_im, Complex.log_im, Complex.log_im]
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp ha₁).1, (abs_lt.mp ha₂).2],
      by linarith [(abs_lt.mp ha₁).2, (abs_lt.mp ha₂).1]⟩
  have hw_ne : w ≠ 0 := div_ne_zero h1ne h2ne
  have hw_exp : w = Complex.exp (Complex.log w) := (Complex.exp_log hw_ne).symm
  have hsin_lt : Real.sin ((Complex.log w).im - α) < 0 := by
    have hsplit : w * Complex.exp (-(α : ℂ) * I) =
        Complex.exp ((Complex.log w).re : ℂ) *
          Complex.exp ((((Complex.log w).im - α : ℝ) : ℂ) * I) := by
      conv_lhs => rw [hw_exp]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hre := Complex.re_add_im (Complex.log w)
      conv_lhs => rw [← hre]
      push_cast
      ring
    rw [hsplit, ← Complex.ofReal_exp, im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at hw_im
    nlinarith [Real.exp_pos (Complex.log w).re]
  set θ := (Complex.log w).im
  have hθ_lo : α - Real.pi < θ := by
    by_contra hle
    push Not at hle
    have hxlo : -2 * Real.pi < θ - α := by linarith [(abs_lt.mp hlog_im_abs).1, hα.2]
    have hsin_pos2 : 0 ≤ Real.sin (θ - α) := by
      have hper : Real.sin (θ - α) = Real.sin (θ - α + 2 * Real.pi) :=
        (Real.sin_add_two_pi (θ - α)).symm
      rw [hper]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith
  have hθ_hi : θ < α := by
    by_contra hle
    push Not at hle
    have hxhi : θ - α < Real.pi := by linarith [(abs_lt.mp hlog_im_abs).2, hα.1]
    have hsin_pos2 : 0 ≤ Real.sin (θ - α) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hxhi.le
    linarith
  have hre_mathcalB : (mathcalB α z).re = θ / (2 * Real.sin α) := by
    rw [mathcalB_apply]
    change ((1 / (2 * I * (Real.sin α : ℂ))) * Complex.log w).re = _
    have hinv : 1 / (2 * I * (Real.sin α : ℂ)) = (((-(2 * Real.sin α)⁻¹ : ℝ) : ℂ) * I) := by
      have hsin_c : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
      push_cast; field_simp [hsin_c]; rw [I_sq]; ring
    rw [hinv, mul_assoc, re_ofReal_mul, I_mul_re]
    dsimp [θ]; ring
  rw [mem_Omega_iff, hre_mathcalB]
  exact ⟨(div_lt_div_iff_of_pos_right (by positivity)).mpr hθ_lo,
    (div_lt_div_iff_of_pos_right (by positivity)).mpr hθ_hi⟩

/-- Image identity: for `α ∈ [π/2, π)`, `mathcalB α '' Metric.ball (0 : ℂ) 1 = Omega α`. -/
@[simp, grind =]
theorem image_mathcalB_eq_Omega {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) :
    mathcalB α '' Metric.ball (0 : ℂ) 1 = Omega α :=
  Subset.antisymm (fun _ ⟨_, hz, h⟩ ↦ h ▸ mem_image_mathcalB_mem_Omega hα hz)
    fun _ hζ ↦ mem_Omega_mem_image_mathcalB hα hζ

/-- The lower starlikeness-order function $\phi(\alpha) = 1 + \frac{\alpha - \pi}{2 \sin \alpha}$.
-/
noncomputable def phi (α : ℝ) : ℝ := 1 + (α - Real.pi) / (2 * Real.sin α)

/-- Definitional formula for `phi`. -/
theorem phi_def (α : ℝ) : phi α = 1 + (α - Real.pi) / (2 * Real.sin α) := rfl

/-- Pointwise evaluation formula for `phi`. -/
@[simp, grind =]
theorem phi_apply (α : ℝ) : phi α = 1 + (α - Real.pi) / (2 * Real.sin α) := rfl

/-- Derivative formula `phi' α = ((π - α) * cos α / sin α + 1) / (2 * sin α)`. -/
theorem hasDerivAt_phi {α : ℝ} (hsin : Real.sin α ≠ 0) :
    HasDerivAt phi (((Real.pi - α) * Real.cos α / Real.sin α + 1) / (2 * Real.sin α)) α := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - Real.pi) 1 α := by
    simpa using (hasDerivAt_id' α).sub_const Real.pi
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.sin t) (2 * Real.cos α) α :=
    (Real.hasDerivAt_sin α).const_mul 2
  refine ((h1.div h2 (mul_ne_zero two_ne_zero hsin)).const_add 1).congr_deriv ?_
  field_simp [hsin]
  ring

/-- `phi` is strictly increasing on `[π/2, π)`. -/
theorem phi_strictMonoOn : StrictMonoOn phi (Ico (Real.pi / 2) Real.pi) := by
  have hpos_num : ∀ α ∈ Ioo (Real.pi / 2) Real.pi,
      0 < Real.sin α + (Real.pi - α) * Real.cos α := by
    intro α hα
    set g : ℝ → ℝ := fun x ↦ Real.sin x - x * Real.cos x
    have hg_d : ∀ x : ℝ, HasDerivAt g (x * Real.sin x) x := fun x ↦ by
      have hd := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))
      refine hd.congr_deriv ?_; ring
    have hg_mono : StrictMonoOn g (Icc 0 (Real.pi / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
        (continuous_iff_continuousAt.mpr fun x ↦ (hg_d x).continuousAt).continuousOn
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hg_d x).deriv]
      exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos]))
    have hx : Real.pi - α ∈ Ioc 0 (Real.pi / 2) := ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hlt := hg_mono (left_mem_Icc.mpr (by linarith [Real.pi_pos])) ⟨hx.1.le, hx.2⟩ hx.1
    dsimp [g] at hlt
    simp only [Real.sin_zero, zero_mul, sub_zero] at hlt
    rw [Real.sin_pi_sub, Real.cos_pi_sub] at hlt
    linarith
  have hcont : ContinuousOn phi (Ico (Real.pi / 2) Real.pi) := fun α hα ↦ by
    have hsin : Real.sin α ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2).ne'
    exact (hasDerivAt_phi hsin).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ico (Real.pi / 2) Real.pi) hcont fun α hα ↦ ?_
  rw [interior_Ico] at hα
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
  rw [(hasDerivAt_phi hsin_pos.ne').deriv]
  have hnum := hpos_num α hα
  have hrew : ((Real.pi - α) * Real.cos α / Real.sin α + 1) / (2 * Real.sin α) =
      (Real.sin α + (Real.pi - α) * Real.cos α) / (2 * Real.sin α ^ 2) := by
    field_simp [hsin_pos.ne']
    ring
  rw [hrew]
  positivity

/-- Left-hand limit $\lim_{\alpha \to \pi^-} \phi(\alpha) = 1/2$. -/
theorem tendsto_phi_nhdsLT_pi : Tendsto phi (𝓝[<] Real.pi) (𝓝 (1 / 2)) := by
  have hsin_slope : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simp only [Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul, zero_add] at h
    exact (h.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr
      fun t ↦ by rw [div_eq_mul_inv, mul_comm]
  have hsub : Tendsto (fun α : ℝ ↦ Real.pi - α) (𝓝[<] Real.pi) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : Tendsto (fun α : ℝ ↦ Real.pi - α) (𝓝 Real.pi) (𝓝 (Real.pi - Real.pi)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at hc
      exact hc.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun α hα ↦ by
        simpa [mem_Ioi] using sub_pos.mpr (mem_Iio.mp hα)⟩
  have hcomp : Tendsto (fun α : ℝ ↦ Real.sin α / (Real.pi - α)) (𝓝[<] Real.pi) (𝓝 1) :=
    (hsin_slope.comp hsub).congr fun α ↦ by dsimp only [Function.comp_apply]; rw [Real.sin_pi_sub]
  have hphi : Tendsto (fun α : ℝ ↦ 1 - (2 * (Real.sin α / (Real.pi - α)))⁻¹)
      (𝓝[<] Real.pi) (𝓝 (1 - (2 * 1 : ℝ)⁻¹)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul hcomp).inv₀ (by norm_num))
  rw [show (1 - (2 * 1 : ℝ)⁻¹ : ℝ) = 1 / 2 by norm_num] at hphi
  refine hphi.congr' (eventually_nhdsWithin_of_forall fun α hα ↦ ?_)
  have hne : Real.pi - α ≠ 0 := (sub_pos.mpr (mem_Iio.mp hα)).ne'
  rw [phi_apply]
  field_simp [hne]
  ring

/-- On `[π/2, π)`, `1 - π/4 ≤ phi α`. -/
theorem phi_ge_one_sub_pi_div_four {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) :
    1 - Real.pi / 4 ≤ phi α := by
  have h0 : phi (Real.pi / 2) = 1 - Real.pi / 4 := by
    rw [phi_apply, Real.sin_pi_div_two]
    ring
  rw [← h0]
  exact phi_strictMonoOn.monotoneOn
    ⟨le_rfl, by linarith [Real.pi_pos]⟩ hα hα.1

/-- On `[π/2, π)`, `phi α < 1 / 2`. -/
theorem phi_lt_half {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) : phi α < 1 / 2 := by
  have h1 : ∃ β ∈ Ioo α Real.pi, phi α < phi β := by
    let β := (α + Real.pi) / 2
    have hβ : β ∈ Ioo α Real.pi := ⟨by dsimp [β]; linarith [hα.2], by dsimp [β]; linarith [hα.2]⟩
    exact ⟨β, hβ, phi_strictMonoOn hα ⟨hα.1.trans hβ.1.le, hβ.2⟩ hβ.1⟩
  obtain ⟨β, hβ, hlt⟩ := h1
  have hle : phi β ≤ 1 / 2 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_phi_nhdsLT_pi ?_
    filter_upwards [Ioo_mem_nhdsLT hβ.2] with γ hγ
    exact (phi_strictMonoOn ⟨hα.1.trans hβ.1.le, hβ.2⟩
      ⟨hα.1.trans (hβ.1.trans hγ.1).le, hγ.2⟩ hγ.1).le
  linarith

/-! ### Subclasses $\mathcal{M}(\alpha)$, $\mathcal{M}_\Sigma(\alpha)$, $\mathcal{M}_\Sigma(1/2)$ -/

/-- The class $\mathcal{M}(\alpha)$ of normalized analytic functions on `Metric.ball (0 : ℂ) 1`
satisfying $1 + \frac{\alpha - \pi}{2 \sin \alpha} < \mathrm{Re}\left(\frac{z f'(z)}{f(z)}\right)
< 1 + \frac{\alpha}{2 \sin \alpha}$. -/
def IsClassM (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z ≠ 0 → f z ≠ 0 →
        1 + (α - Real.pi) / (2 * Real.sin α) < (z * deriv f z / f z).re ∧
          (z * deriv f z / f z).re < 1 + α / (2 * Real.sin α)

/-- Definitional characterization of `IsClassM`. -/
theorem isClassM_def {α : ℝ} {f : ℂ → ℂ} :
    IsClassM α f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          z ≠ 0 → f z ≠ 0 →
            1 + (α - Real.pi) / (2 * Real.sin α) < (z * deriv f z / f z).re ∧
              (z * deriv f z / f z).re < 1 + α / (2 * Real.sin α) :=
  Iff.rfl

/-- Characterization of `IsClassM`. -/
@[simp, grind =]
theorem isClassM_iff {α : ℝ} {f : ℂ → ℂ} :
    IsClassM α f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          z ≠ 0 → f z ≠ 0 →
            1 + (α - Real.pi) / (2 * Real.sin α) < (z * deriv f z / f z).re ∧
              (z * deriv f z / f z).re < 1 + α / (2 * Real.sin α) :=
  Iff.rfl

/-- Every function in `IsClassM α` is normalized analytic. -/
theorem IsClassM.isNormalizedAnalytic {α : ℝ} {f : ℂ → ℂ} (hf : IsClassM α f) :
    IsNormalizedAnalytic f := hf.1

/-- Membership in `IsClassM α` is invariant under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsClassM.congr {α : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsClassM α f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsClassM α f₂ := by
  have hd : Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) := fun _ hz ↦
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  refine ⟨hf.1.congr heq, fun z hz hz0 hfz ↦ ?_⟩
  rw [← heq hz, ← hd hz]
  exact hf.2 z hz hz0 (by rwa [heq hz])

/-- For `α ∈ [π/2, π)`, every `f ∈ IsClassM α` is starlike of order `phi α`. -/
theorem IsClassM.isStarlikeOfOrder_phi {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {f : ℂ → ℂ} (hf : IsClassM α f) : IsStarlikeOfOrder (phi α) f := by
  have hphi_lt : phi α < 1 := (phi_lt_half hα).trans (by norm_num)
  exact hf.1.isStarlikeOfOrder_of_re_mul_deriv_div_gt hphi_lt fun z hz hz0 hfz ↦ by
    rw [phi_apply]
    exact (hf.2 z hz hz0 hfz).1

/-- For `α ∈ [π/2, π)`, every `f ∈ IsClassM α` is univalent (`Complex.IsSchlicht`). -/
theorem IsClassM.isSchlicht {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {f : ℂ → ℂ} (hf : IsClassM α f) : IsSchlicht f := by
  have hpi : 0 < 1 - Real.pi / 4 := by
    have := Real.pi_lt_four
    linarith
  have hphi_nn : 0 ≤ phi α := hpi.le.trans (phi_ge_one_sub_pi_div_four hα)
  exact (hf.isStarlikeOfOrder_phi hα).isSchlicht hphi_nn

/-- For `α ∈ [π/2, π)`, every `f ∈ IsClassM α` satisfies the two-sided strip inequality everywhere
on `Metric.ball (0 : ℂ) 1` in terms of `Complex.logDerivNormalized f`. -/
theorem IsClassM.mem_Omega_logDerivNormalized_sub_one {α : ℝ}
    (hα : α ∈ Ico (Real.pi / 2) Real.pi) {f : ℂ → ℂ} (hf : IsClassM α f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized f z - 1 ∈ Omega α := by
  have hstar := hf.isStarlikeOfOrder_phi hα
  have h1lt : 1 < 1 + α / (2 * Real.sin α) := by
    have hsin_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
    have hα_pos : 0 < α := by linarith [hα.1, Real.pi_pos]
    have : 0 < α / (2 * Real.sin α) := by positivity
    linarith
  have hlt_all := hf.1.re_logDerivNormalized_lt_of_re_mul_deriv_div_lt h1lt
    (fun w hw hw0 hfw ↦ (hf.2 w hw hw0 hfw).2) z hz
  have hgt_all := hstar.2.2 z hz
  rw [phi_apply] at hgt_all
  rw [mem_Omega_iff, sub_re, one_re]
  exact ⟨by linarith, by linarith⟩

/-- **Subordination characterization of $\mathcal{M}(\alpha)$:** for `f ∈ IsNormalizedAnalytic`
and `α ∈ [π/2, π)`, `IsClassM α f` holds if and only if
`fun z ↦ logDerivNormalized f z - 1 ≺ mathcalB α`. -/
theorem isClassM_iff_isSubordinate {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsClassM α f ↔ IsSubordinate (fun z ↦ logDerivNormalized f z - 1) (mathcalB α) := by
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
  have hB_sch : IsSchlicht (mathcalB α) := isSchlicht_mathcalB hsin_pos.ne'
  constructor
  · intro hfM
    have hstar := hfM.isStarlikeOfOrder_phi hα
    have hdne := hstar.2.1
    have hdiff : DifferentiableOn ℂ (fun z ↦ logDerivNormalized f z - 1) (Metric.ball 0 1) :=
      (differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
        hf.differentiableOn hdne).sub (differentiableOn_const 1)
    rw [hB_sch.isSubordinate_iff hdiff]
    refine ⟨by simp, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [image_mathcalB_eq_Omega hα]
    exact hfM.mem_Omega_logDerivNormalized_sub_one hα hz
  · intro hsub
    refine ⟨hf, fun z hz hz0 hfz ↦ ?_⟩
    obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hsub
    have hmem_im : logDerivNormalized f z - 1 ∈ mathcalB α '' Metric.ball (0 : ℂ) 1 :=
      ⟨ω z, hω.mapsTo hz, (heq hz).symm⟩
    rw [image_mathcalB_eq_Omega hα, mem_Omega_iff] at hmem_im
    have hlog := logDerivNormalized_eq_mul_deriv_div
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hf.map_zero hz0 hfz
    rw [hlog, sub_re, one_re] at hmem_im
    exact ⟨by linarith [hmem_im.1], by linarith [hmem_im.2]⟩

/-- Concrete non-degenerate family in `IsClassM α`: for every `α ∈ [π/2, π)` and `‖c‖ ≤ 1 / 5`,
the Möbius function `z ↦ z / (1 - c * z)` belongs to `IsClassM α`. -/
theorem isClassM_div_one_sub_mul {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {c : ℂ} (hc : ‖c‖ ≤ 1 / 5) :
    IsClassM α (fun z : ℂ ↦ z / (1 - c * z)) := by
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
  have h1c : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - c * z ≠ 0 := fun z hz ↦ by
    have hcz : ‖c * z‖ < 1 := by
      rw [norm_mul]
      have hz1 := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    exact (isUnit_one_sub_of_norm_lt_one hcz).ne_zero
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ w / (1 - c * w)) (1 / (1 - c * z) ^ 2) z := fun z hz ↦ by
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z := by
      simpa using ((hasDerivAt_id' z).const_mul c).const_sub (1 : ℂ)
    exact ((hasDerivAt_id' z).fun_div hden (h1c z hz)).congr_deriv
      (by field_simp [h1c z hz]; ring)
  refine ⟨isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt, by simp,
        by simpa using (hd 0 (mem_ball_self one_pos)).deriv⟩,
    fun z hz hz0 _ ↦ ?_⟩
  have hcz : ‖c * z‖ < 1 / 5 := by
    rw [norm_mul]
    have hz1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hnorm_diff : ‖(1 - c * z)⁻¹ - 1‖ < 1 / 4 := by
    have hrew : (1 - c * z)⁻¹ - 1 = (c * z) / (1 - c * z) := by
      field_simp [h1c z hz]; ring
    rw [hrew, norm_div]
    have hden_lo : (4 / 5 : ℝ) < ‖1 - c * z‖ := by
      have := norm_sub_norm_le (1 : ℂ) (c * z)
      rw [norm_one] at this
      linarith
    have hden_pos : (0 : ℝ) < ‖1 - c * z‖ := by linarith
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hlog_eq : z * deriv (fun w : ℂ ↦ w / (1 - c * w)) z / (z / (1 - c * z)) = (1 - c * z)⁻¹ := by
    rw [(hd z hz).deriv]
    field_simp [hz0, h1c z hz]
  rw [hlog_eq]
  have hre_bnd : |(1 - c * z)⁻¹.re - 1| < 1 / 4 := by
    have h1 := Complex.abs_re_le_norm ((1 - c * z)⁻¹ - 1)
    rw [sub_re, one_re] at h1
    linarith
  have hphi_ub : 1 + (α - Real.pi) / (2 * Real.sin α) < 1 / 2 := by
    simpa [phi_apply] using phi_lt_half hα
  have hright_lb : 1 + 1 / 4 < 1 + α / (2 * Real.sin α) := by
    have hpi2 : Real.pi / 2 ≤ α := hα.1
    have hsin1 : Real.sin α ≤ 1 := Real.sin_le_one α
    have hgt : Real.pi / 4 ≤ α / (2 * Real.sin α) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.two_le_pi]
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    linarith
  exact ⟨by linarith [(abs_lt.mp hre_bnd).1], by linarith [(abs_lt.mp hre_bnd).2]⟩

/-- The bi-univalent strip subclass $\mathcal{M}_\Sigma(\alpha)$: functions
`f ∈ Complex.IsBiUnivalent` such that both `f` and its univalent inverse `biUnivalentInv f`
belong to `IsClassM α`. -/
def IsClassMSigma (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsBiUnivalent f ∧ IsClassM α f ∧ IsClassM α (biUnivalentInv f)

/-- Definitional characterization of `IsClassMSigma`. -/
theorem isClassMSigma_def {α : ℝ} {f : ℂ → ℂ} :
    IsClassMSigma α f ↔ IsBiUnivalent f ∧ IsClassM α f ∧ IsClassM α (biUnivalentInv f) :=
  Iff.rfl

/-- Characterization of `IsClassMSigma`. -/
@[simp, grind =]
theorem isClassMSigma_iff {α : ℝ} {f : ℂ → ℂ} :
    IsClassMSigma α f ↔ IsBiUnivalent f ∧ IsClassM α f ∧ IsClassM α (biUnivalentInv f) :=
  Iff.rfl

/-- Equivalence of `IsClassMSigma` with the explicit inverse-function formulation: a function
`f` belongs to `IsClassMSigma α` if and only if `IsSchlicht f`, `IsClassM α f`, and there exists
`g ∈ IsSchlicht` which is a local inverse to `f` at `0` and belongs to `IsClassM α`. -/
theorem isClassMSigma_iff_exists_localInverse {α : ℝ} {f : ℂ → ℂ} :
    IsClassMSigma α f ↔
      IsSchlicht f ∧ IsClassM α f ∧
        ∃ g : ℂ → ℂ, IsSchlicht g ∧ IsLocalInverseAtZero f g ∧ IsClassM α g := by
  constructor
  · intro hf
    exact ⟨hf.1.isSchlicht, hf.2.1, biUnivalentInv f, hf.1.isSchlicht_biUnivalentInv,
      hf.1.isLocalInverseAtZero_biUnivalentInv, hf.2.2⟩
  · rintro ⟨hf_sch, hfM, g, hg_sch, hinv, hgM⟩
    have hbi : IsBiUnivalent f := isBiUnivalent_iff.mpr ⟨hf_sch, g, hg_sch, hinv⟩
    have heq : Set.EqOn g (biUnivalentInv f) (Metric.ball 0 1) :=
      hbi.eqOn_biUnivalentInv hg_sch.differentiableOn hinv
    exact ⟨hbi, hfM, hgM.congr heq⟩

/-- Every function in `IsClassMSigma α` is bi-univalent. -/
theorem IsClassMSigma.isBiUnivalent {α : ℝ} {f : ℂ → ℂ} (hf : IsClassMSigma α f) :
    IsBiUnivalent f := hf.1

/-- Non-degenerate Möbius witness for `IsClassMSigma α`: for every `α ∈ [π/2, π)` and `‖c‖ ≤ 1 / 5`,
`z ↦ z / (1 - c * z)` belongs to `IsClassMSigma α`. -/
theorem isClassMSigma_div_one_sub_mul {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {c : ℂ} (hc : ‖c‖ ≤ 1 / 5) :
    IsClassMSigma α (fun z : ℂ ↦ z / (1 - c * z)) := by
  have hfM : IsClassM α (fun z : ℂ ↦ z / (1 - c * z)) := isClassM_div_one_sub_mul hα hc
  have hbi : IsBiUnivalent (fun z : ℂ ↦ z / (1 - c * z)) :=
    isBiUnivalent_div_one_sub_mul (hc.trans (by norm_num))
  have hgM : IsClassM α (fun w : ℂ ↦ w / (1 + c * w)) := by
    have hneg : ‖-c‖ ≤ 1 / 5 := by simpa using hc
    exact (isClassM_div_one_sub_mul hα hneg).congr fun w _ ↦ by
      simp [sub_eq_add_neg, neg_mul]
  have hg_sch : IsSchlicht (fun w : ℂ ↦ w / (1 + c * w)) := by
    have hneg : ‖-c‖ ≤ 1 / 5 := by simpa using hc
    exact ((isClassM_div_one_sub_mul hα hneg).isSchlicht hα).congr fun w _ ↦ by
      simp [sub_eq_add_neg, neg_mul]
  exact isClassMSigma_iff_exists_localInverse.mpr
    ⟨hbi.isSchlicht, hfM, fun w ↦ w / (1 + c * w), hg_sch,
      isLocalInverseAtZero_div_one_add_mul c, hgM⟩

/-- The limiting bi-univalent starlike class $\mathcal{M}_\Sigma(1/2)$ obtained as
$\alpha \to \pi^-$: bi-univalent functions `f` such that both `f` and `biUnivalentInv f` are
starlike of order `1 / 2`. -/
def IsClassMSigmaHalf (f : ℂ → ℂ) : Prop :=
  IsBiUnivalent f ∧ IsStarlikeOfOrder (1 / 2) f ∧ IsStarlikeOfOrder (1 / 2) (biUnivalentInv f)

/-- Definitional characterization of `IsClassMSigmaHalf`. -/
theorem isClassMSigmaHalf_def {f : ℂ → ℂ} :
    IsClassMSigmaHalf f ↔
      IsBiUnivalent f ∧ IsStarlikeOfOrder (1 / 2) f ∧
        IsStarlikeOfOrder (1 / 2) (biUnivalentInv f) :=
  Iff.rfl

/-- Characterization of `IsClassMSigmaHalf`. -/
@[simp, grind =]
theorem isClassMSigmaHalf_iff {f : ℂ → ℂ} :
    IsClassMSigmaHalf f ↔
      IsBiUnivalent f ∧ IsStarlikeOfOrder (1 / 2) f ∧
        IsStarlikeOfOrder (1 / 2) (biUnivalentInv f) :=
  Iff.rfl

/-- Equivalence of `IsClassMSigmaHalf` with the explicit inverse-function formulation. -/
theorem isClassMSigmaHalf_iff_exists_localInverse {f : ℂ → ℂ} :
    IsClassMSigmaHalf f ↔
      IsSchlicht f ∧ IsStarlikeOfOrder (1 / 2) f ∧
        ∃ g : ℂ → ℂ, IsSchlicht g ∧ IsLocalInverseAtZero f g ∧ IsStarlikeOfOrder (1 / 2) g := by
  constructor
  · intro hf
    exact ⟨hf.1.isSchlicht, hf.2.1, biUnivalentInv f, hf.1.isSchlicht_biUnivalentInv,
      hf.1.isLocalInverseAtZero_biUnivalentInv, hf.2.2⟩
  · rintro ⟨hf_sch, hfS, g, hg_sch, hinv, hgS⟩
    have hbi : IsBiUnivalent f := isBiUnivalent_iff.mpr ⟨hf_sch, g, hg_sch, hinv⟩
    have heq : Set.EqOn g (biUnivalentInv f) (Metric.ball 0 1) :=
      hbi.eqOn_biUnivalentInv hg_sch.differentiableOn hinv
    exact ⟨hbi, hfS, hgS.congr heq⟩

/-- Non-degenerate Möbius witness for `IsClassMSigmaHalf`: for `‖c‖ ≤ 1 / 5`,
`z ↦ z / (1 - c * z)` belongs to `IsClassMSigmaHalf`. -/
theorem isClassMSigmaHalf_div_one_sub_mul {c : ℂ} (hc : ‖c‖ ≤ 1 / 5) :
    IsClassMSigmaHalf (fun z : ℂ ↦ z / (1 - c * z)) := by
  have h12 : ∀ {d : ℂ}, ‖d‖ ≤ 1 / 5 → IsStarlikeOfOrder (1 / 2) (fun z : ℂ ↦ z / (1 - d * z)) :=
    fun {d} hd ↦ by
      have hfM := isClassM_div_one_sub_mul ⟨le_rfl, by linarith [Real.pi_pos]⟩ hd
      refine hfM.1.isStarlikeOfOrder_of_re_mul_deriv_div_gt (by norm_num) fun z hz hz0 _ ↦ ?_
      have h1c : 1 - d * z ≠ 0 := by
        have hcz : ‖d * z‖ < 1 := by
          rw [norm_mul]; nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
        exact (isUnit_one_sub_of_norm_lt_one hcz).ne_zero
      have hden : HasDerivAt (fun w : ℂ ↦ 1 - d * w) (-d) z := by
        simpa using ((hasDerivAt_id' z).const_mul d).const_sub (1 : ℂ)
      have hder : HasDerivAt (fun w : ℂ ↦ w / (1 - d * w)) (1 / (1 - d * z) ^ 2) z := by
        refine ((hasDerivAt_id' z).fun_div hden h1c).congr_deriv ?_
        field_simp [h1c]; ring
      have hlog_eq : z * deriv (fun w : ℂ ↦ w / (1 - d * w)) z / (z / (1 - d * z)) =
          (1 - d * z)⁻¹ := by
        rw [hder.deriv]; field_simp [hz0, h1c]
      rw [hlog_eq]
      exact Complex.one_half_lt_re_inv_one_sub (by
        rw [mem_ball_zero_iff, norm_mul]
        nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz])
  have hbi : IsBiUnivalent (fun z : ℂ ↦ z / (1 - c * z)) :=
    isBiUnivalent_div_one_sub_mul (hc.trans (by norm_num))
  have hgS : IsStarlikeOfOrder (1 / 2) (fun w : ℂ ↦ w / (1 + c * w)) :=
    (h12 (by simpa using hc : ‖-c‖ ≤ 1 / 5)).congr fun w _ ↦ by
      simp [sub_eq_add_neg, neg_mul]
  exact isClassMSigmaHalf_iff_exists_localInverse.mpr
    ⟨hbi.isSchlicht, h12 hc, fun w ↦ w / (1 + c * w), hgS.isSchlicht (by norm_num),
      isLocalInverseAtZero_div_one_add_mul c, hgS⟩

/-- Limit relation: if `f ∈ IsClassMSigma α` for all `α` in a left neighborhood of `π` in
`[π/2, π)`, then `f ∈ IsClassMSigmaHalf`. -/
theorem isClassMSigmaHalf_of_tendsto {f : ℂ → ℂ}
    (hf : ∀ᶠ α in 𝓝[<] Real.pi, α ∈ Ico (Real.pi / 2) Real.pi ∧ IsClassMSigma α f) :
    IsClassMSigmaHalf f := by
  obtain ⟨α₀, hα₀, hM₀⟩ := hf.exists
  have hbi : IsBiUnivalent f := hM₀.1
  have hstar_self : IsStarlikeOfOrder (1 / 2) f := by
    refine hbi.isNormalizedAnalytic.isStarlikeOfOrder_of_re_mul_deriv_div_gt (by norm_num)
      fun z hz hz0 hfz ↦ ?_
    have hlog_ge : ∀ᶠ α in 𝓝[<] Real.pi, phi α ≤ (logDerivNormalized f z).re := by
      filter_upwards [hf] with α ⟨hα, hM⟩
      have hs := hM.2.1.isStarlikeOfOrder_phi hα
      exact (hs.2.2 z hz).le
    have hlim : 1 / 2 ≤ (logDerivNormalized f z).re :=
      le_of_tendsto_of_tendsto tendsto_phi_nhdsLT_pi tendsto_const_nhds hlog_ge
    have hneq := logDerivNormalized_eq_mul_deriv_div
      (hbi.isNormalizedAnalytic.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
      hbi.isNormalizedAnalytic.map_zero hz0 hfz
    rw [← hneq]
    exact lt_of_le_of_ne hlim fun heq ↦ by
      have hre_all : ∀ w ∈ Metric.ball (0 : ℂ) 1,
          (1 / 2 : ℝ) ≤ (logDerivNormalized f w).re := fun w hw ↦ by
        refine le_of_tendsto_of_tendsto tendsto_phi_nhdsLT_pi tendsto_const_nhds ?_
        filter_upwards [hf] with α ⟨hα, hM⟩
        exact ((hM.2.1.isStarlikeOfOrder_phi hα).2.2 w hw).le
      let F : ℂ → ℂ := fun w ↦ logDerivNormalized f w - (1 / 2 : ℂ)
      have hF : IsCaratheodoryOnDisc F := by
        rw [isCaratheodoryOnDisc_iff]
        refine ⟨(differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
            hbi.isNormalizedAnalytic.differentiableOn
            (fun _ hw ↦ hbi.isSchlicht.dslope_ne_zero hw)).sub (differentiableOn_const _),
          fun w hw ↦ ?_⟩
        simp only [F, sub_re, div_ofNat_re, one_re]
        linarith [hre_all w hw]
      rcases hF.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
      · have hz_pos := hpos z hz
        simp only [F, sub_re, div_ofNat_re, one_re] at hz_pos
        linarith
      · have h0 := congrArg Complex.re (hb 0 (mem_ball_self one_pos))
        simp [F, logDerivNormalized_zero] at h0
        norm_num at h0
  have hstar_inv : IsStarlikeOfOrder (1 / 2) (biUnivalentInv f) := by
    have hbi_inv := hbi.isBiUnivalent_biUnivalentInv
    refine hbi_inv.isNormalizedAnalytic.isStarlikeOfOrder_of_re_mul_deriv_div_gt (by norm_num)
      fun w hw hw0 hgw ↦ ?_
    have hlog_ge : ∀ᶠ α in 𝓝[<] Real.pi,
        phi α ≤ (logDerivNormalized (biUnivalentInv f) w).re := by
      filter_upwards [hf] with α ⟨hα, hM⟩
      have hs := hM.2.2.isStarlikeOfOrder_phi hα
      exact (hs.2.2 w hw).le
    have hlim : 1 / 2 ≤ (logDerivNormalized (biUnivalentInv f) w).re :=
      le_of_tendsto_of_tendsto tendsto_phi_nhdsLT_pi tendsto_const_nhds hlog_ge
    have hneq := logDerivNormalized_eq_mul_deriv_div
      (hbi_inv.isNormalizedAnalytic.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))
      hbi_inv.isNormalizedAnalytic.map_zero hw0 hgw
    rw [← hneq]
    exact lt_of_le_of_ne hlim fun heq ↦ by
      have hre_all : ∀ u ∈ Metric.ball (0 : ℂ) 1,
          (1 / 2 : ℝ) ≤ (logDerivNormalized (biUnivalentInv f) u).re := fun u hu ↦ by
        refine le_of_tendsto_of_tendsto tendsto_phi_nhdsLT_pi tendsto_const_nhds ?_
        filter_upwards [hf] with α ⟨hα, hM⟩
        exact ((hM.2.2.isStarlikeOfOrder_phi hα).2.2 u hu).le
      let F : ℂ → ℂ := fun u ↦ logDerivNormalized (biUnivalentInv f) u - (1 / 2 : ℂ)
      have hF : IsCaratheodoryOnDisc F := by
        rw [isCaratheodoryOnDisc_iff]
        refine ⟨(differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
            hbi_inv.isNormalizedAnalytic.differentiableOn
            (fun _ hu ↦ hbi_inv.isSchlicht.dslope_ne_zero hu)).sub (differentiableOn_const _),
          fun u hu ↦ ?_⟩
        simp only [F, sub_re, div_ofNat_re, one_re]
        linarith [hre_all u hu]
      rcases hF.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
      · have hw_pos := hpos w hw
        simp only [F, sub_re, div_ofNat_re, one_re] at hw_pos
        linarith
      · have h0 := congrArg Complex.re (hb 0 (mem_ball_self one_pos))
        simp [F, logDerivNormalized_zero] at h0
        norm_num at h0
  exact ⟨hbi, hstar_self, hstar_inv⟩

/-! ### Carathéodory convex-combination extremal and Ma–Minda Fekete–Szegö lemma -/

/-- The one-parameter Carathéodory convex combination
$\frac{1 + \nu}{2} \frac{1 + z}{1 - z} + \frac{1 - \nu}{2} \frac{1 - z}{1 + z}$
characterizing equality in the Ma–Minda Fekete–Szegö lemma at $\mu = 0$ and $\mu = 1$. -/
noncomputable def caratheodoryBlend (ν z : ℂ) : ℂ :=
  ((1 + ν) / 2) * ((1 + z) / (1 - z)) + ((1 - ν) / 2) * ((1 - z) / (1 + z))

/-- Definitional formula for `caratheodoryBlend`. -/
theorem caratheodoryBlend_def (ν : ℂ) :
    caratheodoryBlend ν = fun z ↦
      ((1 + ν) / 2) * ((1 + z) / (1 - z)) + ((1 - ν) / 2) * ((1 - z) / (1 + z)) :=
  rfl

/-- Pointwise evaluation formula for `caratheodoryBlend`. -/
@[simp, grind =]
theorem caratheodoryBlend_apply (ν z : ℂ) :
    caratheodoryBlend ν z =
      ((1 + ν) / 2) * ((1 + z) / (1 - z)) + ((1 - ν) / 2) * ((1 - z) / (1 + z)) :=
  rfl

private theorem caratheodoryBlend_eq_caratheodoryExtremalTwo {ν : ℝ} {u z : ℂ} (hu : ‖u‖ = 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    caratheodoryExtremalTwo ((ν : ℂ) * u) (u ^ 2) z = caratheodoryBlend (ν : ℂ) (u * z) := by
  have huz_norm : ‖u * z‖ < 1 := by
    rw [norm_mul, hu, one_mul]; exact mem_ball_zero_iff.mp hz
  have h1m : 1 - u * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one huz_norm).ne_zero
  have h1p : 1 + u * z ≠ 0 := by
    have : ‖-(u * z)‖ < 1 := by simpa using huz_norm
    simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one this).ne_zero
  have hu_conj : starRingEnd ℂ u * u = 1 := by
    rw [conj_mul', hu, ofReal_one, one_pow]
  have hconj : starRingEnd ℂ ((ν : ℂ) * u) * u ^ 2 = (ν : ℂ) * u := by
    rw [map_mul, Complex.conj_ofReal, pow_two]
    linear_combination (ν : ℂ) * u * hu_conj
  rw [caratheodoryExtremalTwo_apply, hconj]
  have hden : 1 + ((ν : ℂ) * u - (ν : ℂ) * u) * z - u ^ 2 * z ^ 2 = (1 - u * z) * (1 + u * z) := by
    ring
  have hnum : 1 + ((ν : ℂ) * u + (ν : ℂ) * u) * z + u ^ 2 * z ^ 2 =
      ((1 + (ν : ℂ)) / 2) * (1 + u * z) ^ 2 + ((1 - (ν : ℂ)) / 2) * (1 - u * z) ^ 2 := by
    ring
  rw [hnum, hden, caratheodoryBlend_apply]
  field_simp [h1m, h1p]

/-- Every rotation `z ↦ caratheodoryBlend (ν : ℂ) (u * z)` with `ν ∈ [0, 1]` and `‖u‖ ≤ 1`
belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_caratheodoryBlend {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    IsNormalizedCaratheodory (fun z ↦ caratheodoryBlend (ν : ℂ) (u * z)) := by
  suffices h1 : IsNormalizedCaratheodory (caratheodoryBlend (ν : ℂ)) from h1.comp_mul hu
  rcases hν.2.eq_or_lt with rfl | hlt
  · rw [ofReal_one]
    have heq : Set.EqOn (caratheodoryBlend 1) (caratheodoryExtremalOne 1) (Metric.ball 0 1) :=
      fun z _ ↦ by
        rw [caratheodoryBlend_apply, caratheodoryExtremalOne_apply]
        simp only [sub_self, zero_div, zero_mul, add_zero, one_mul]
        norm_num
    obtain ⟨hd, h0⟩ :=
      isNormalizedCaratheodory_iff.mp isNormalizedCaratheodory_caratheodoryExtremalOne_one
    obtain ⟨hdiff, hre⟩ := isCaratheodoryOnDisc_iff.mp hd
    exact isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
      ⟨hdiff.congr heq, fun z hz ↦ by rw [heq hz]; exact hre z hz⟩,
      (heq (mem_ball_self one_pos)).trans h0⟩
  · have hnorm_ν : ‖(ν : ℂ) * 1‖ < 1 := by
      rw [mul_one, norm_real, Real.norm_of_nonneg hν.1]; exact hlt
    have hp := isNormalizedCaratheodory_caratheodoryExtremalTwo hnorm_ν
      (by norm_num : ‖(1 : ℂ) ^ 2‖ ≤ 1)
    have heq : Set.EqOn (caratheodoryBlend (ν : ℂ))
        (caratheodoryExtremalTwo ((ν : ℂ) * 1) ((1 : ℂ) ^ 2)) (Metric.ball 0 1) :=
      fun z hz ↦ by
        simpa using (caratheodoryBlend_eq_caratheodoryExtremalTwo (u := 1) norm_one hz).symm
    obtain ⟨hd, h0⟩ := isNormalizedCaratheodory_iff.mp hp
    obtain ⟨hdiff, hre⟩ := isCaratheodoryOnDisc_iff.mp hd
    exact isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
      ⟨hdiff.congr heq, fun z hz ↦ by rw [heq hz]; exact hre z hz⟩,
      (heq (mem_ball_self one_pos)).trans h0⟩

/-- **Ma–Minda Carathéodory Fekete–Szegö inequality (real parameter `μ`)**:
for every `p ∈ Complex.IsNormalizedCaratheodory` and `μ : ℝ`,
`‖p₂ - μ * p₁²‖ ≤ -4 * μ + 2` when `μ ≤ 0`, `≤ 2` when `0 ≤ μ ≤ 1`, and `≤ 4 * μ - 2` when
`1 ≤ μ`. -/
theorem caratheodory_feketeSzego_le {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) (μ : ℝ) :
    (μ ≤ 0 → ‖iteratedDeriv 2 p 0 / 2 - (μ : ℂ) * (deriv p 0) ^ 2‖ ≤ -4 * μ + 2) ∧
    (0 ≤ μ ∧ μ ≤ 1 → ‖iteratedDeriv 2 p 0 / 2 - (μ : ℂ) * (deriv p 0) ^ 2‖ ≤ 2) ∧
    (1 ≤ μ → ‖iteratedDeriv 2 p 0 / 2 - (μ : ℂ) * (deriv p 0) ^ 2‖ ≤ 4 * μ - 2) := by
  have hmain := hp.norm_feketeSzego_le (μ : ℂ)
  have h2mu : ‖2 * (μ : ℂ) - 1‖ = |2 * μ - 1| := by
    rw [show 2 * (μ : ℂ) - 1 = ((2 * μ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
  rw [h2mu] at hmain
  refine ⟨fun hμ ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_, fun hμ ↦ ?_⟩
  · have hmax : max 1 |2 * μ - 1| = 1 - 2 * μ := by
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
    rw [hmax] at hmain; linarith
  · have hmax : max 1 |2 * μ - 1| = 1 := max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [hmax] at hmain; linarith
  · have hmax : max 1 |2 * μ - 1| = 2 * μ - 1 := by
      rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    rw [hmax] at hmain; linarith

/-- **Extremal characterization for `μ < 0` or `1 < μ`**: equality `‖p₂ - μ p₁²‖ = |4 μ - 2|`
holds if and only if `p` agrees on `Metric.ball (0 : ℂ) 1` with a rotation
`z ↦ (1 + u * z) / (1 - u * z)` (`‖u‖ = 1`). -/
theorem caratheodory_feketeSzego_eq_iff_lt_or_gt {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {μ : ℝ} (hμ : μ < 0 ∨ 1 < μ) :
    ‖iteratedDeriv 2 p 0 / 2 - (μ : ℂ) * (deriv p 0) ^ 2‖ = |4 * μ - 2| ↔
      ∃ u : ℂ, ‖u‖ = 1 ∧
        Set.EqOn p (fun z ↦ cayleyCaratheodoryKernel (u * z)) (Metric.ball 0 1) := by
  constructor
  · intro heq
    obtain ⟨t₁, t₂, ht₁_le, ht₂_le, hc1, hc2⟩ := hp.exists_coeff_one_two_repr
    have hrew : iteratedDeriv 2 p 0 / 2 - (μ : ℂ) * (deriv p 0) ^ 2 =
        ((2 - 4 * μ : ℝ) : ℂ) * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
      rw [hc1, hc2]; push_cast; ring
    have htri : |2 - 4 * μ| * ‖t₁‖ ^ 2 + 2 * (1 - ‖t₁‖ ^ 2) ≤ |4 * μ - 2| := by
      have h1 : |4 * μ - 2| = |2 - 4 * μ| := by rw [← abs_neg]; congr 1; ring
      rw [← h1]
      have h2 : 2 ≤ |2 - 4 * μ| := by
        rcases hμ with h | h
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      nlinarith [sq_nonneg ‖t₁‖, show ‖t₁‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg t₁]]
    have h1n : 0 ≤ 1 - ‖t₁‖ ^ 2 := by nlinarith [norm_nonneg t₁]
    have hbound : ‖iteratedDeriv 2 p 0 / 2 - (μ : ℂ) * (deriv p 0) ^ 2‖ ≤
        |2 - 4 * μ| * ‖t₁‖ ^ 2 + 2 * (1 - ‖t₁‖ ^ 2) := by
      rw [hrew]
      calc ‖((2 - 4 * μ : ℝ) : ℂ) * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖
          ≤ ‖((2 - 4 * μ : ℝ) : ℂ) * t₁ ^ 2‖ +
              ‖2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖ := norm_add_le _ _
        _ = |2 - 4 * μ| * ‖t₁‖ ^ 2 + 2 * (1 - ‖t₁‖ ^ 2) * ‖t₂‖ := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_real, norm_real,
              Real.norm_eq_abs, Real.norm_of_nonneg h1n, norm_pow]
        _ ≤ |2 - 4 * μ| * ‖t₁‖ ^ 2 + 2 * (1 - ‖t₁‖ ^ 2) * 1 := by
            gcongr
        _ = |2 - 4 * μ| * ‖t₁‖ ^ 2 + 2 * (1 - ‖t₁‖ ^ 2) := by ring
    have hgt2 : 2 < |2 - 4 * μ| := by
      rcases hμ with h | h
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    have habs_eq : |4 * μ - 2| = |2 - 4 * μ| := by rw [← abs_neg]; congr 1; ring
    have ht1_sq : ‖t₁‖ ^ 2 = 1 := by
      nlinarith [sq_nonneg ‖t₁‖, show ‖t₁‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg t₁]]
    have ht1_eq : ‖t₁‖ = 1 := by nlinarith [norm_nonneg t₁]
    refine ⟨t₁, ht1_eq, fun z hz ↦ ?_⟩
    dsimp only
    rw [hp.eqOn_caratheodoryExtremalOne_of_deriv_zero ht1_eq hc1 hz, caratheodoryExtremalOne_apply,
      cayleyCaratheodoryKernel_apply]
  · rintro ⟨u, hu, heq⟩
    have hev : p =ᶠ[𝓝 (0 : ℂ)] caratheodoryExtremalOne u :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun z hz ↦
        (heq hz).trans (by
          dsimp only; rw [cayleyCaratheodoryKernel_apply, caratheodoryExtremalOne_apply])
    have h1 : deriv p 0 = 2 * u := by
      rw [hev.deriv_eq, deriv_caratheodoryExtremalOne_zero]
    have h2 : iteratedDeriv 2 p 0 / 2 = 2 * u ^ 2 := by
      rw [hev.iteratedDeriv_eq 2, iteratedDeriv_two_caratheodoryExtremalOne_zero_div_two]
    rw [h1, h2, show 2 * u ^ 2 - (μ : ℂ) * (2 * u) ^ 2 = ((2 - 4 * μ : ℝ) : ℂ) * u ^ 2 by
      push_cast; ring, norm_mul, norm_pow, hu, one_pow, mul_one, norm_real, Real.norm_eq_abs,
      ← abs_neg]
    congr 1; ring

/-- **Extremal characterization for `0 < μ < 1`**: equality `‖p₂ - μ p₁²‖ = 2` holds if and
only if `p` agrees on `Metric.ball (0 : ℂ) 1` with a rotation `z ↦ (1 + u * z^2) / (1 - u * z^2)`
(`‖u‖ = 1`). -/
theorem caratheodory_feketeSzego_eq_iff_Ioo {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {μ : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1) :
    ‖iteratedDeriv 2 p 0 / 2 - (μ : ℂ) * (deriv p 0) ^ 2‖ = 2 ↔
      ∃ u : ℂ, ‖u‖ = 1 ∧
        Set.EqOn p (fun z ↦ (1 + u * z ^ 2) / (1 - u * z ^ 2)) (Metric.ball 0 1) := by
  constructor
  · intro heq
    obtain ⟨t₁, t₂, ht₁_le, ht₂_le, hc1, hc2⟩ := hp.exists_coeff_one_two_repr
    have h1n : 0 ≤ 1 - ‖t₁‖ ^ 2 := by nlinarith [norm_nonneg t₁]
    have hrew : iteratedDeriv 2 p 0 / 2 - (μ : ℂ) * (deriv p 0) ^ 2 =
        ((2 - 4 * μ : ℝ) : ℂ) * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
      rw [hc1, hc2]; push_cast; ring
    have hbound : ‖iteratedDeriv 2 p 0 / 2 - (μ : ℂ) * (deriv p 0) ^ 2‖ ≤
        |2 - 4 * μ| * ‖t₁‖ ^ 2 + 2 * (1 - ‖t₁‖ ^ 2) * ‖t₂‖ := by
      rw [hrew]
      calc ‖((2 - 4 * μ : ℝ) : ℂ) * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖
          ≤ ‖((2 - 4 * μ : ℝ) : ℂ) * t₁ ^ 2‖ +
              ‖2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖ := norm_add_le _ _
        _ = |2 - 4 * μ| * ‖t₁‖ ^ 2 + 2 * (1 - ‖t₁‖ ^ 2) * ‖t₂‖ := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_real, norm_real,
              Real.norm_eq_abs, Real.norm_of_nonneg h1n, norm_pow]
    have hlt2 : |2 - 4 * μ| < 2 := abs_lt.mpr ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
    have hle2 : |2 - 4 * μ| * ‖t₁‖ ^ 2 + 2 * (1 - ‖t₁‖ ^ 2) * ‖t₂‖ ≤
        |2 - 4 * μ| * ‖t₁‖ ^ 2 + 2 * (1 - ‖t₁‖ ^ 2) := by
      nlinarith [norm_nonneg t₂]
    have ht1_zero : ‖t₁‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖t₁‖, norm_nonneg t₁, hlt2]
    have ht1_eq0 : t₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ht1_zero)
    have ht2_eq1 : ‖t₂‖ = 1 := by
      rw [ht1_zero] at hbound
      nlinarith
    have hc1' : deriv p 0 = 2 * 0 := by rwa [ht1_eq0] at hc1
    have hc2' : iteratedDeriv 2 p 0 / 2 =
        2 * (0 : ℂ) ^ 2 + 2 * ((1 - ‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ) * t₂ := by
      simp only [ht1_eq0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        norm_zero, sub_zero, ofReal_one, mul_one, zero_add] at hc2 ⊢
      exact hc2
    have heq_p := hp.eqOn_caratheodoryExtremalTwo_of_coeff (by simp) ht2_eq1 hc1' hc2'
    refine ⟨t₂, ht2_eq1, fun z hz ↦ ?_⟩
    dsimp only
    rw [heq_p hz, caratheodoryExtremalTwo_apply]
    simp [sub_eq_add_neg]
  · rintro ⟨u, hu, heq⟩
    have hev : p =ᶠ[𝓝 (0 : ℂ)] caratheodoryExtremalTwo 0 u :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun z hz ↦
        (heq hz).trans (by simp [caratheodoryExtremalTwo_apply, sub_eq_add_neg])
    have h1 : deriv p 0 = 0 := by
      rw [hev.deriv_eq, deriv_caratheodoryExtremalTwo_zero]; simp
    have h2 : iteratedDeriv 2 p 0 / 2 = 2 * u := by
      rw [hev.iteratedDeriv_eq 2, iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two]
      simp
    rw [h1, h2]
    simp [hu]

/-- **Extremal characterization for `μ = 0`**: equality `‖p₂‖ = 2` holds if and only if
`p` agrees on `Metric.ball (0 : ℂ) 1` with a rotation of `caratheodoryBlend ν` for some
`ν ∈ [0, 1]`. -/
theorem caratheodory_feketeSzego_eq_iff_zero {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    ‖iteratedDeriv 2 p 0 / 2‖ = 2 ↔
      ∃ (ν : ℝ) (u : ℂ), ν ∈ Icc (0 : ℝ) 1 ∧ ‖u‖ = 1 ∧
        Set.EqOn p (fun z ↦ caratheodoryBlend (ν : ℂ) (u * z)) (Metric.ball 0 1) := by
  constructor
  · intro hp2
    obtain ⟨t₁, t₂, ht₁_le, ht₂_le, hc1, hc2⟩ := hp.exists_coeff_one_two_repr
    rcases ht₁_le.eq_or_lt with ht₁_eq | ht₁_lt
    · refine ⟨1, t₁, ⟨zero_le_one, le_rfl⟩, ht₁_eq, ?_⟩
      have heq := hp.eqOn_caratheodoryExtremalOne_of_deriv_zero ht₁_eq hc1
      intro z hz
      have h1m : 1 - t₁ * z ≠ 0 := by
        have hlt : ‖t₁ * z‖ < 1 := by
          rw [norm_mul, ht₁_eq, one_mul]; exact mem_ball_zero_iff.mp hz
        exact (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
      have h1p : 1 + t₁ * z ≠ 0 := by
        have hlt : ‖-(t₁ * z)‖ < 1 := by
          rw [norm_neg, norm_mul, ht₁_eq, one_mul]; exact mem_ball_zero_iff.mp hz
        simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
      dsimp only
      rw [heq hz, caratheodoryExtremalOne_apply, caratheodoryBlend_apply]
      push_cast
      field_simp [h1m, h1p]
      ring
    · have h1t₁_pos : 0 < 1 - ‖t₁‖ ^ 2 := by nlinarith [norm_nonneg t₁]
      have hnorm_le : ‖iteratedDeriv 2 p 0 / 2‖ ≤
          2 * ‖t₁‖ ^ 2 + 2 * (1 - ‖t₁‖ ^ 2) * ‖t₂‖ := by
        rw [hc2]
        calc ‖2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖
            ≤ ‖2 * t₁ ^ 2‖ + ‖2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖ := norm_add_le _ _
          _ = 2 * ‖t₁‖ ^ 2 + 2 * (1 - ‖t₁‖ ^ 2) * ‖t₂‖ := by
              rw [norm_mul, Complex.norm_ofNat, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat,
                norm_real, Real.norm_of_nonneg h1t₁_pos.le]
      have ht₂_eq : ‖t₂‖ = 1 := le_antisymm ht₂_le (by nlinarith)
      by_cases ht₁_zero : t₁ = 0
      · obtain ⟨u, hu, hu_sq⟩ := exists_unit_sq_eq ht₂_eq
        refine ⟨0, u, ⟨le_rfl, zero_le_one⟩, hu, ?_⟩
        have hc1' : deriv p 0 = 2 * 0 := by rwa [ht₁_zero] at hc1
        have hc2' : iteratedDeriv 2 p 0 / 2 =
            2 * (0 : ℂ) ^ 2 + 2 * ((1 - ‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ) * t₂ := by
          simp only [ht₁_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            norm_zero, sub_zero, ofReal_one, mul_one, zero_add] at hc2 ⊢
          exact hc2
        have heq := hp.eqOn_caratheodoryExtremalTwo_of_coeff (by simp) ht₂_eq hc1' hc2'
        intro z hz
        dsimp only
        rw [heq hz, ← caratheodoryBlend_eq_caratheodoryExtremalTwo hu hz, ofReal_zero,
          zero_mul, hu_sq]
      · have hnorm_tri : ‖t₁ ^ 2 + ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖ = 1 := by
          have hmul : (2 : ℝ) * ‖t₁ ^ 2 + ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖ = 2 := by
            have h2 : 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ =
                2 * (t₁ ^ 2 + ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂) := by ring
            rw [← Complex.norm_ofNat, ← norm_mul, ← h2]
            change ‖2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖ = ‖(2 : ℂ)‖
            rw [← hc2, hp2, Complex.norm_ofNat]
          linarith
        have hsum_norm : ‖t₁ ^ 2‖ + ‖((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖ = 1 := by
          rw [norm_pow, norm_mul, norm_real, Real.norm_of_nonneg h1t₁_pos.le, ht₂_eq, mul_one]
          ring
        have hadd_eq : ‖t₁ ^ 2 + ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖ =
            ‖t₁ ^ 2‖ + ‖((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖ := hnorm_tri.trans hsum_norm.symm
        have ha_ne : t₁ ^ 2 ≠ 0 := pow_ne_zero 2 ht₁_zero
        have hb_ne : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr h1t₁_pos.ne')
            (norm_ne_zero_iff.mp (by rw [ht₂_eq]; exact one_ne_zero))
        have hdir := (complex_add_norm_eq_iff ha_ne hb_ne).mp hadd_eq
        have hnorm_a : ‖t₁ ^ 2‖ = ‖t₁‖ ^ 2 := norm_pow t₁ 2
        have hnorm_b : ‖((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖ = 1 - ‖t₁‖ ^ 2 := by
          rw [norm_mul, norm_real, Real.norm_of_nonneg h1t₁_pos.le, ht₂_eq, mul_one]
        rw [hnorm_a, hnorm_b] at hdir
        have ht₂_eq_sq : t₂ = (t₁ / (‖t₁‖ : ℂ)) ^ 2 := by
          have h1c : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1t₁_pos.ne'
          rw [mul_div_cancel_left₀ _ h1c] at hdir
          rw [hdir, div_pow, ofReal_pow]
        set ν : ℝ := ‖t₁‖
        set u : ℂ := t₁ / (‖t₁‖ : ℂ)
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_pos_iff.mpr ht₁_zero).ne']
        have ht₁_rep : t₁ = (ν : ℂ) * u := by
          dsimp [ν, u]
          have hnc : (‖t₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr ht₁_zero).ne'
          field_simp [hnc]
        have heq := hp.eqOn_caratheodoryExtremalTwo_of_coeff ht₁_lt ht₂_eq hc1 hc2
        refine ⟨ν, u, ⟨norm_nonneg t₁, ht₁_lt.le⟩, hu_norm, fun z hz ↦ ?_⟩
        rw [heq hz, ht₁_rep, ht₂_eq_sq]
        exact caratheodoryBlend_eq_caratheodoryExtremalTwo hu_norm hz
  · rintro ⟨ν, u, hν, hu, heq⟩
    have hcoeff : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        p z = caratheodoryExtremalTwo ((ν : ℂ) * u) (u ^ 2) z :=
      fun z hz ↦ (heq hz).trans (caratheodoryBlend_eq_caratheodoryExtremalTwo hu hz).symm
    have hev : p =ᶠ[𝓝 (0 : ℂ)] caratheodoryExtremalTwo ((ν : ℂ) * u) (u ^ 2) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hcoeff
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two]
    have hu_sq_norm : ‖u ^ 2‖ = 1 := by rw [norm_pow, hu, one_pow]
    have hν_norm : ‖(ν : ℂ) * u‖ = ν := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hν.1, hu, mul_one]
    have halg : 2 * ((ν : ℂ) * u) ^ 2 + 2 * ((1 - ‖(ν : ℂ) * u‖ ^ 2 : ℝ) : ℂ) * u ^ 2 =
        2 * u ^ 2 := by
      rw [hν_norm]; push_cast; ring
    rw [halg, norm_mul, Complex.norm_ofNat, hu_sq_norm, mul_one]

/-- **Extremal characterization for `μ = 1`**: equality `‖p₂ - p₁²‖ = 2` holds if and only if
`z ↦ (p z)⁻¹` agrees on `Metric.ball (0 : ℂ) 1` with a rotation of `caratheodoryBlend ν` for some
`ν ∈ [0, 1]`. -/
theorem caratheodory_feketeSzego_eq_iff_one {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    ‖iteratedDeriv 2 p 0 / 2 - (deriv p 0) ^ 2‖ = 2 ↔
      ∃ (ν : ℝ) (u : ℂ), ν ∈ Icc (0 : ℝ) 1 ∧ ‖u‖ = 1 ∧
        Set.EqOn (fun z ↦ (p z)⁻¹) (fun z ↦ caratheodoryBlend (ν : ℂ) (u * z))
          (Metric.ball 0 1) := by
  have hinv := isNormalizedCaratheodory_inv_coeff_two hp
  have hnorm : ‖iteratedDeriv 2 p 0 / 2 - (deriv p 0) ^ 2‖ =
      ‖iteratedDeriv 2 (fun z ↦ (p z)⁻¹) 0 / 2‖ := by
    rw [hinv.2, norm_neg]
  rw [hnorm]
  exact caratheodory_feketeSzego_eq_iff_zero hp.inv

/-- Non-degenerate intended-domain witness check: `z ↦ z / (1 - (1 / 5 : ℂ) * z)` satisfies
`IsClassM (Real.pi / 2)`, `IsClassMSigma (Real.pi / 2)`, `IsClassMSigmaHalf`, and is distinct from
the identity map. -/
theorem exists_nondegenerate_isClassMSigma_witness :
    ∃ f : ℂ → ℂ, IsClassMSigma (Real.pi / 2) f ∧ IsClassMSigmaHalf f ∧ f (1 / 2) ≠ 1 / 2 := by
  refine ⟨fun z ↦ z / (1 - (1 / 5 : ℂ) * z),
    isClassMSigma_div_one_sub_mul ⟨le_rfl, by linarith [Real.pi_pos]⟩ (by norm_num),
    isClassMSigmaHalf_div_one_sub_mul (by norm_num), ?_⟩
  norm_num

end Papers.arxiv_1905_08600

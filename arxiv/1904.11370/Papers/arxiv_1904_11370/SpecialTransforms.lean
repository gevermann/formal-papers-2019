module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shehu Maitama, Weidong Zhao, "New integral
   transform: Shehu transform a generalization of Sumudu and Laplace transform for solving
   differential equations", arXiv:1904.11370 (v1), https://arxiv.org/abs/1904.11370v1, DOI:
   https://doi.org/10.28924/2291-8639-17-2019-167. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_11370.Defs
public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import PaperLib.Analysis.LaplaceTransform.AbelianTheorem
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Special-Function and Distribution Shehu Transforms

Closed-form Shehu, natural, Sumudu, and Laplace transforms for Appendix Table 1 Rows 22, 23, 24,
33, 34, and 35: the sine integral $\mathrm{Si}(\alpha t)$, cosine integral $\mathrm{Ci}(\alpha t)$,
exponential integrals $E_1(\beta t)$ and $\mathrm{Ei}(\alpha t)$, modified Bessel function
$I_0(\alpha t)$, Dirac delta measure $\delta(t - \alpha)$, and Bessel function $J_0(\alpha t)$.
All proofs use standard Lean axioms.

## Main declarations

* `Papers.arxiv_1904_11370.shehuTransform_sineIntegral`, `naturalTransform_sineIntegral`,
  `sumuduTransform_sineIntegral`, `realLaplaceTransform_sineIntegral`: Table 1 Row 22.
* `Papers.arxiv_1904_11370.shehuTransform_cosineIntegral`, `naturalTransform_cosineIntegral`,
  `sumuduTransform_cosineIntegral`, `realLaplaceTransform_cosineIntegral`: Table 1 Row 23.
* `Papers.arxiv_1904_11370.shehuTransform_expIntegralE1`, `realLaplaceTransform_expIntegralE1`,
  `shehuTransform_cauchyExpIntegral_neg`, `naturalTransform_cauchyExpIntegral_neg`,
  `sumuduTransform_cauchyExpIntegral_neg`, `realLaplaceTransform_cauchyExpIntegral_neg`,
  `shehuTransform_cauchyExpIntegral_pos`, `naturalTransform_cauchyExpIntegral_pos`,
  `sumuduTransform_cauchyExpIntegral_pos`, `realLaplaceTransform_cauchyExpIntegral_pos`:
  Table 1 Row 24.
* `Papers.arxiv_1904_11370.shehuTransform_besselI_zero`, `naturalTransform_besselI_zero`,
  `sumuduTransform_besselI_zero`, `realLaplaceTransform_besselI_zero`: Table 1 Row 33.
* `Papers.arxiv_1904_11370.shehuTransformMeasure_dirac`, `naturalTransformMeasure_dirac`,
  `sumuduTransformMeasure_dirac`, `laplaceTransformMeasure_dirac`: Table 1 Row 34.
* `Papers.arxiv_1904_11370.shehuTransform_besselJ_zero`, `naturalTransform_besselJ_zero`,
  `sumuduTransform_besselJ_zero`, `realLaplaceTransform_besselJ_zero`: Table 1 Row 35.

## Source correspondence

Formalizes Appendix Table 1 Rows 22–24 (`Template.tex` lines 1355–1357) and Rows 33–35
(`Template.tex` lines 1366–1368) of `arXiv:1904.11370v1`, repairing the Row 22 Sumudu sign,
Row 23 missing $u^2$ factor, Row 24 Sumudu sign, and Row 34 spurious factor $u$ (documented in
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_1904_11370

open Filter MeasureTheory Set Topology

/-! ### Shared real-analysis helpers -/

private lemma integrableOn_exp_neg_mul_Ioi' {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t)) (Ioi 0) := by
  simpa only [neg_mul] using integrableOn_exp_neg_mul_Ioi hp

private lemma integral_exp_neg_mul_Ioi' {p : ℝ} (hp : 0 < p) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-p * t) = p⁻¹ := by
  simpa only [neg_mul, one_div] using integral_exp_neg_mul_Ioi hp

private lemma integrableOn_mul_exp_neg_mul_Ioi {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-p * t)) (Ioi 0) := by
  have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := p) (by norm_num) hp
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  norm_num [neg_mul]

private lemma tendsto_exp_neg_mul_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ Real.exp (-p * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ -p * t) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hp)).congr fun t ↦ by
      simp only [Function.comp_apply, id_eq]; ring
  exact Real.tendsto_exp_atBot.comp h1

private lemma integrable_uncurry_of_continuousOn {a b C : ℝ} {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn (Function.uncurry F) (Ioc a b ×ˢ Ioi 0))
    (hg : IntegrableOn g (Ioi 0))
    (hbound : ∀ ξ ∈ Ioc a b, ∀ t ∈ Ioi (0 : ℝ), |F ξ t| ≤ C * g t) :
    Integrable (Function.uncurry F)
      ((volume.restrict (uIoc a b)).prod (volume.restrict (Ioi 0))) := by
  rw [uIoc_of_le hab]
  have hdom : Integrable (fun q : ℝ × ℝ ↦ C * g q.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi 0))) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mul_prod hg
  rw [Measure.prod_restrict] at hdom ⊢
  refine hdom.mono' (hcont.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with ⟨ξ, t⟩ hq
  exact hbound ξ hq.1 t hq.2

private lemma tendsto_log_add_div_atTop {c : ℝ} {seq : ℕ → ℝ} (hpos : ∀ n, 0 < seq n)
    (htop : Tendsto seq atTop atTop) :
    Tendsto (fun n : ℕ ↦ Real.log ((c + seq n) / seq n)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ ↦ c / seq n + 1) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.div_atTop htop).add tendsto_const_nhds
  have harg : Tendsto (fun n : ℕ ↦ (c + seq n) / seq n) atTop (𝓝 1) :=
    hdiv.congr fun n ↦ by field_simp [(hpos n).ne']
  simpa [Real.log_one, Function.comp_def] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp harg

private lemma integral_exp_neg_mul_cos_Ioi {p : ℝ} (hp : 0 < p) (ξ : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * Real.cos (ξ * t) = p / (p ^ 2 + ξ ^ 2) := by
  have hden : 0 < p ^ 2 + ξ ^ 2 := by positivity
  let g : ℝ → ℝ :=
    fun t ↦ Real.exp (-p * t) * (ξ * Real.sin (ξ * t) - p * Real.cos (ξ * t)) / (p ^ 2 + ξ ^ 2)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (Real.exp (-p * t) * Real.cos (ξ * t)) t := by
    intro t _
    have h1 := ((hasDerivAt_id' t).const_mul (-p)).exp
    have h2 := (((hasDerivAt_id' t).const_mul ξ).sin.const_mul ξ).sub
      (((hasDerivAt_id' t).const_mul ξ).cos.const_mul p)
    refine ((h1.mul h2).div_const (p ^ 2 + ξ ^ 2)).congr_deriv ?_
    dsimp only [Pi.sub_apply]
    field_simp [hden.ne']
    ring
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * Real.cos (ξ * t)) (Ioi 0) := by
    refine (integrableOn_exp_neg_mul_Ioi' hp).mono' (by fun_prop) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  have hlim : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (by simpa using (tendsto_exp_neg_mul_atTop hp).mul_const ((|ξ| + p) / (p ^ 2 + ξ ^ 2)))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, abs_mul, abs_of_pos (Real.exp_pos _),
      mul_div_assoc, neg_mul]
    gcongr
    have h1 : |ξ * Real.sin (ξ * t) - p * Real.cos (ξ * t)| ≤
        |ξ| * |Real.sin (ξ * t)| + p * |Real.cos (ξ * t)| := by
      have htri := abs_sub_le (ξ * Real.sin (ξ * t)) 0 (p * Real.cos (ξ * t))
      simpa only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hp] using htri
    have h2 : |ξ| * |Real.sin (ξ * t)| ≤ |ξ| :=
      mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have h3 : p * |Real.cos (ξ * t)| ≤ p :=
      mul_le_of_le_one_right hp.le (Real.abs_cos_le_one _)
    linarith
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp only [g, mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_sub,
    one_mul, neg_div, neg_neg]

private lemma integrableOn_exp_neg_mul_abs_log_Ioi {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * |Real.log t|) (Ioi 0) := by
  have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 1 ∪ Ioi 1 := fun t ht ↦
    (le_or_gt t 1).elim (fun h ↦ Or.inl ⟨ht, h⟩) Or.inr
  have hmeas : Measurable (fun t : ℝ ↦ Real.exp (-p * t) * |Real.log t|) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (continuous_abs.measurable.comp Real.measurable_log)
  refine (IntegrableOn.union ?_ ?_).mono_set hsub
  · refine ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1.norm).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
  · refine ((integrableOn_mul_exp_neg_mul_Ioi hp).mono_set (Ioi_subset_Ioi zero_le_one)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs,
      abs_of_nonneg (Real.log_nonneg ht.le), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos ht0])
      (Real.exp_nonneg _)

/-! ### Table 1 Row 22: Sine integral `Real.sineIntegral` -/

private lemma realLaplaceTransform_sineIntegral_nonneg {p α : ℝ} (hp : 0 < p) (hα : 0 ≤ α) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.sineIntegral (α * t)) p =
      p⁻¹ * Real.arctan (α / p) := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hint_si : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-p * t) * Real.sineIntegral (α * t)) (Ioi 0) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (-p * t) * Real.sineIntegral (α * t)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sineIntegral.comp (continuous_const.mul continuous_id))
    refine ((integrableOn_exp_neg_mul_Ioi' hp).mul_const (Real.pi / 2 + 2)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.abs_sineIntegral_le _) (Real.exp_nonneg _)
  have hint_sinc : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-p * t) * (α * Real.sinc (α * t))) (Ioi 0) := by
    refine ((integrableOn_exp_neg_mul_Ioi' hp).mul_const α).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.mul
          (Real.continuous_sinc.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hα (Real.abs_sinc_le_one _))
      (Real.exp_nonneg _)
  have hibp : ∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * Real.sineIntegral (α * t) =
      p⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * (α * Real.sinc (α * t)) := by
    let g : ℝ → ℝ := fun t ↦ -p⁻¹ * Real.exp (-p * t) * Real.sineIntegral (α * t)
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt g (Real.exp (-p * t) * Real.sineIntegral (α * t) -
          p⁻¹ * (Real.exp (-p * t) * (α * Real.sinc (α * t)))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ -p⁻¹ * Real.exp (-p * x)) (Real.exp (-p * t)) t :=
        (((hasDerivAt_id' t).const_mul (-p)).exp.const_mul (-p⁻¹)).congr_deriv
          (by field_simp [hp.ne'])
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.sineIntegral (α * x)) (α * Real.sinc (α * t)) t :=
        ((Real.hasDerivAt_sineIntegral (α * t)).comp t
          ((hasDerivAt_id' t).const_mul α)).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    have hlim : Tendsto g atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
        (by simpa using ((tendsto_exp_neg_mul_atTop hp).const_mul p⁻¹).mul_const (Real.pi / 2 + 2))
      simp only [g, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hp),
        abs_of_pos (Real.exp_pos _)]
      have hnn : 0 ≤ p⁻¹ * Real.exp (-p * t) := by positivity
      simpa [neg_mul] using mul_le_mul_of_nonneg_left (Real.abs_sineIntegral_le (α * t)) hnn
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (hint_si.sub (hint_sinc.const_mul p⁻¹)) hlim
    simp only [g, mul_zero, Real.sineIntegral_zero, sub_zero] at hval
    rw [integral_sub hint_si (hint_sinc.const_mul p⁻¹), integral_const_mul] at hval
    linarith
  rw [hibp]
  congr 1
  let F : ℝ → ℝ → ℝ := fun ξ t ↦ Real.exp (-p * t) * Real.cos (ξ * t)
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc 0 α)).prod (volume.restrict (Ioi 0))) := by
    refine integrable_uncurry_of_continuousOn hα (C := 1) (by fun_prop)
      (integrableOn_exp_neg_mul_Ioi' hp) fun ξ _ t _ ↦ ?_
    simp only [F, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  have hrhs : ∫ t in Ioi (0 : ℝ), (∫ ξ in (0 : ℝ)..α, F ξ t) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * (α * Real.sinc (α * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [F, intervalIntegral.integral_const_mul]
    congr 1
    have hftc : ∫ ξ in (0 : ℝ)..α, Real.cos (ξ * t) = Real.sin (α * t) / t := by
      have hd : ∀ ξ ∈ uIcc (0 : ℝ) α,
          HasDerivAt (fun x : ℝ ↦ Real.sin (x * t) / t) (Real.cos (ξ * t)) ξ := fun ξ _ ↦
        (((hasDerivAt_id' ξ).mul_const t).sin.div_const t).congr_deriv (by field_simp [ht.ne'])
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _)
    rw [hftc]
    by_cases hα0 : α = 0
    · simp [hα0]
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hα0 ht.ne')]
      field_simp [hα0, ht.ne']
  have hlhs : ∫ ξ in (0 : ℝ)..α, (∫ t in Ioi (0 : ℝ), F ξ t) = Real.arctan (α / p) := by
    simp_rw [show ∀ ξ, ∫ t in Ioi (0 : ℝ), F ξ t = p / (p ^ 2 + ξ ^ 2) from
      fun ξ ↦ integral_exp_neg_mul_cos_Ioi hp ξ]
    have hd : ∀ ξ ∈ uIcc (0 : ℝ) α,
        HasDerivAt (fun x : ℝ ↦ Real.arctan (x / p)) (p / (p ^ 2 + ξ ^ 2)) ξ := by
      intro ξ _
      have h := (Real.hasDerivAt_arctan (ξ / p)).comp ξ ((hasDerivAt_id' ξ).div_const p)
      exact h.congr_deriv (by
        have hden : 0 < p ^ 2 + ξ ^ 2 := by positivity
        field_simp [hp.ne', hden.ne'])
    have hcont : Continuous (fun ξ : ℝ ↦ p / (p ^ 2 + ξ ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_pow 2)) (fun _ ↦ by positivity)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  rw [← hrhs, ← MeasureTheory.intervalIntegral_integral_swap hF_int, hlhs]

/-- Table 1 Row 22 (Laplace column): real Laplace transform of $t \mapsto \mathrm{Si}(\alpha t)$
for $s > 0$ and $\alpha \in \mathbb{R}$. -/
theorem realLaplaceTransform_sineIntegral {s : ℝ} (hs : 0 < s) (α : ℝ) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.sineIntegral (α * t)) s =
      s⁻¹ * Real.arctan (α / s) := by
  rcases le_or_gt 0 α with hα | hα
  · exact realLaplaceTransform_sineIntegral_nonneg hs hα
  · have h := realLaplaceTransform_sineIntegral_nonneg hs (neg_nonneg.mpr hα.le)
    rw [LaplaceTransform.realLaplaceTransform_def] at h ⊢
    have hneg : (fun t : ℝ ↦ Real.exp (-s * t) * Real.sineIntegral (-α * t)) =
        fun t : ℝ ↦ -(Real.exp (-s * t) * Real.sineIntegral (α * t)) := by
      ext t
      rw [show -α * t = -(α * t) by ring, Real.sineIntegral_neg, mul_neg]
    rw [hneg, integral_neg, neg_div, Real.arctan_neg, mul_neg] at h
    linarith

/-- Table 1 Row 22 (Shehu column): Shehu transform of $t \mapsto \mathrm{Si}(\alpha t)$ for
$s > 0$, $u > 0$, and $\alpha \in \mathbb{R}$. -/
theorem shehuTransform_sineIntegral {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    shehuTransform (fun t : ℝ ↦ Real.sineIntegral (α * t)) s u =
      (u / s) * Real.arctan (α * u / s) := by
  rw [shehuTransform_def, realLaplaceTransform_sineIntegral (div_pos hs hu) α, inv_div]
  congr 2; field_simp [hs.ne', hu.ne']

/-- Table 1 Row 22 (natural column): natural transform of $t \mapsto \mathrm{Si}(\alpha t)$ for
$s > 0$, $u > 0$, and $\alpha \in \mathbb{R}$. -/
theorem naturalTransform_sineIntegral {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    naturalTransform (fun t : ℝ ↦ Real.sineIntegral (α * t)) s u =
      s⁻¹ * Real.arctan (α * u / s) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_sineIntegral hs hu α]
  field_simp [hs.ne', hu.ne']

/-- Table 1 Row 22 (Sumudu column, repaired for $\alpha < 0$): Sumudu transform of
$t \mapsto \mathrm{Si}(\alpha t)$ for $u > 0$ and $\alpha \in \mathbb{R}$. -/
theorem sumuduTransform_sineIntegral {u : ℝ} (hu : 0 < u) (α : ℝ) :
    sumuduTransform (fun t : ℝ ↦ Real.sineIntegral (α * t)) u = Real.arctan (α * u) := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_sineIntegral zero_lt_one hu α]
  simp [hu.ne']

/-! ### Table 1 Row 23: Cosine integral `Real.cosineIntegral` -/

private lemma exists_abs_cosineIntegral_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x : ℝ, 1 ≤ x → |Real.cosineIntegral x| ≤ C) ∧
      (∀ x : ℝ, 0 < x → |Real.cosineIntegral x| ≤ C + |Real.log x|) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_modifiedCosineIntegral.continuousOn (s := Icc (0 : ℝ) 1))
  let C : ℝ := max 3 (|Real.eulerMascheroniConstant| + max M 0)
  have hge1 : ∀ x : ℝ, 1 ≤ x → |Real.cosineIntegral x| ≤ C := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have h1 := Real.abs_cosineIntegral_sub_sin_div_le hx0
    have h2 : |Real.sin x / x| ≤ 1 := by
      rw [abs_div, abs_of_pos hx0]
      exact (div_le_one hx0).mpr ((Real.abs_sin_le_one x).trans hx)
    have h3 : 2 / x ^ 2 ≤ 2 := div_le_self (by norm_num) (by nlinarith)
    have htri := abs_add_le (Real.cosineIntegral x - Real.sin x / x) (Real.sin x / x)
    rw [sub_add_cancel] at htri
    exact (htri.trans (by linarith)).trans (le_max_left _ _)
  refine ⟨C, le_trans (by norm_num) (le_max_left _ _), hge1, fun x hx ↦ ?_⟩
  rcases le_or_gt 1 x with h1 | h1
  · linarith [hge1 x h1, abs_nonneg (Real.log x)]
  · rw [Real.cosineIntegral_of_pos hx]
    have hMx : |Real.modifiedCosineIntegral x| ≤ M := by
      simpa [Real.norm_eq_abs] using hM x ⟨hx.le, h1.le⟩
    linarith [abs_sub (Real.eulerMascheroniConstant + Real.log x) (Real.modifiedCosineIntegral x),
      abs_add_le Real.eulerMascheroniConstant (Real.log x), le_max_left M 0,
      le_max_right (3 : ℝ) (|Real.eulerMascheroniConstant| + max M 0)]

private lemma integrableOn_exp_neg_mul_cosineIntegral_Ioi {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * Real.cosineIntegral (c * t)) (Ioi 0) := by
  obtain ⟨C, _, _, hbound⟩ := exists_abs_cosineIntegral_bound
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-p * t) * Real.cosineIntegral (c * t)) (Ioi 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (Real.continuousOn_cosineIntegral_Ioi.comp (continuous_const.mul continuous_id).continuousOn
        fun _ ht ↦ mul_pos hc ht)
  refine (((integrableOn_exp_neg_mul_Ioi' hp).const_mul (C + |Real.log c|)).add
    (integrableOn_exp_neg_mul_abs_log_Ioi hp)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := hbound (c * t) (mul_pos hc ht)
  rw [Real.log_mul hc.ne' ht.ne'] at h1
  simp only [Pi.add_apply]
  nlinarith [abs_add_le (Real.log c) (Real.log t), Real.exp_nonneg (-p * t)]

private lemma realLaplaceTransform_cosineIntegral_pos {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.cosineIntegral (α * t)) p =
      -(2 * p)⁻¹ * Real.log ((p ^ 2 + α ^ 2) / α ^ 2) := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hdiff : ∀ β : ℝ, α ≤ β →
      (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * Real.cosineIntegral (β * t)) -
        (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * Real.cosineIntegral (α * t)) =
      (-(2 * p)⁻¹ * Real.log ((p ^ 2 + β ^ 2) / β ^ 2)) -
        (-(2 * p)⁻¹ * Real.log ((p ^ 2 + α ^ 2) / α ^ 2)) := by
    intro β hβ
    have hβ0 : 0 < β := hα.trans_le hβ
    let F : ℝ → ℝ → ℝ := fun ξ t ↦ Real.exp (-p * t) * (Real.cos (ξ * t) / ξ)
    have hF_int : Integrable (Function.uncurry F)
        ((volume.restrict (uIoc α β)).prod (volume.restrict (Ioi 0))) := by
      refine integrable_uncurry_of_continuousOn hβ (C := α⁻¹) ?_
        (integrableOn_exp_neg_mul_Ioi' hp) fun ξ hξ t _ ↦ ?_
      · refine (Real.continuous_exp.comp
          (continuous_const.mul continuous_snd)).continuousOn.mul
          ((Real.continuous_cos.comp
            (continuous_fst.mul continuous_snd)).continuousOn.div continuous_fst.continuousOn
            fun q hq ↦ (hα.trans hq.1.1).ne')
      · have hξ0 : 0 < ξ := hα.trans hξ.1
        simp only [F, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hξ0]
        have hcos : |Real.cos (ξ * t)| / ξ ≤ α⁻¹ :=
          ((div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hξ0.le).trans_eq
            (one_div ξ)).trans (inv_anti₀ hα hξ.1.le)
        rw [mul_comm α⁻¹]
        exact mul_le_mul_of_nonneg_left hcos (Real.exp_nonneg _)
    have hrhs : ∫ t in Ioi (0 : ℝ), (∫ ξ in α..β, F ξ t) =
        (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * Real.cosineIntegral (β * t)) -
          (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * Real.cosineIntegral (α * t)) := by
      rw [← integral_sub (integrableOn_exp_neg_mul_cosineIntegral_Ioi hp hβ0)
        (integrableOn_exp_neg_mul_cosineIntegral_Ioi hp hα)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      simp only [F, intervalIntegral.integral_const_mul, ← mul_sub]
      congr 1
      have hd : ∀ ξ ∈ uIcc α β,
          HasDerivAt (fun x : ℝ ↦ Real.cosineIntegral (x * t)) (Real.cos (ξ * t) / ξ) ξ := by
        intro ξ hξ
        rw [uIcc_of_le hβ] at hξ
        have hξ0 : 0 < ξ := hα.trans_le hξ.1
        exact ((Real.hasDerivAt_cosineIntegral (mul_pos hξ0 ht).ne').comp ξ
          ((hasDerivAt_id' ξ).mul_const t)).congr_deriv (by
            have ht0 : t ≠ 0 := ht.out.ne'
            rw [one_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ ht0])
      have hcont : ContinuousOn (fun ξ : ℝ ↦ Real.cos (ξ * t) / ξ) (uIcc α β) :=
        (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn.div
          continuousOn_id fun ξ hξ ↦ (hα.trans_le (uIcc_of_le hβ ▸ hξ).1).ne'
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    have hlhs : ∫ ξ in α..β, (∫ t in Ioi (0 : ℝ), F ξ t) =
        (-(2 * p)⁻¹ * Real.log ((p ^ 2 + β ^ 2) / β ^ 2)) -
          (-(2 * p)⁻¹ * Real.log ((p ^ 2 + α ^ 2) / α ^ 2)) := by
      have hinner : ∫ ξ in α..β, (∫ t in Ioi (0 : ℝ), F ξ t) =
          ∫ ξ in α..β, p / (ξ * (p ^ 2 + ξ ^ 2)) := by
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        have hξ0 : 0 < ξ := hα.trans_le (uIcc_of_le hβ ▸ hξ).1
        have heq : (fun t : ℝ ↦ F ξ t) =
            fun t : ℝ ↦ ξ⁻¹ * (Real.exp (-p * t) * Real.cos (ξ * t)) := funext fun t ↦ by
          simp only [F]; ring
        rw [heq, integral_const_mul, integral_exp_neg_mul_cos_Ioi hp ξ]
        have hden : p ^ 2 + ξ ^ 2 ≠ 0 := by positivity
        field_simp [hξ0.ne', hden]
      rw [hinner]
      let H : ℝ → ℝ := fun x ↦ -(2 * p)⁻¹ * (Real.log (p ^ 2 + x ^ 2) - 2 * Real.log x)
      have hH_eq : ∀ x : ℝ, 0 < x → H x = -(2 * p)⁻¹ * Real.log ((p ^ 2 + x ^ 2) / x ^ 2) := by
        intro x hx
        simp only [H]
        rw [Real.log_div (by positivity) (pow_ne_zero 2 hx.ne'), Real.log_pow]
        norm_num
      have hd : ∀ ξ ∈ uIcc α β, HasDerivAt H (p / (ξ * (p ^ 2 + ξ ^ 2))) ξ := by
        intro ξ hξ
        have hξ0 : 0 < ξ := hα.trans_le (uIcc_of_le hβ ▸ hξ).1
        have hnum : 0 < p ^ 2 + ξ ^ 2 := by positivity
        have h1 := ((hasDerivAt_pow 2 ξ).const_add (p ^ 2)).log hnum.ne'
        have h2 := (Real.hasDerivAt_log hξ0.ne').const_mul 2
        refine ((h1.sub h2).const_mul (-(2 * p)⁻¹)).congr_deriv ?_
        field_simp [hp.ne', hξ0.ne', hnum.ne']; ring
      have hcont : ContinuousOn (fun ξ : ℝ ↦ p / (ξ * (p ^ 2 + ξ ^ 2))) (uIcc α β) :=
        continuousOn_const.div
          (continuousOn_id.mul (continuousOn_const.add (continuous_pow 2).continuousOn))
          fun ξ hξ ↦ (mul_pos (hα.trans_le (uIcc_of_le hβ ▸ hξ).1) (by positivity)).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable,
        hH_eq β hβ0, hH_eq α hα]
    rw [← hrhs, ← MeasureTheory.intervalIntegral_integral_swap hF_int, hlhs]
  let seq : ℕ → ℝ := fun n ↦ max α 1 + (n : ℝ)
  have hseq_ge_α : ∀ n : ℕ, α ≤ seq n := fun n ↦
    (le_max_left α 1).trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hseq_ge_one : ∀ n : ℕ, 1 ≤ seq n := fun n ↦
    (le_max_right α 1).trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hseq_atTop : Tendsto seq atTop atTop :=
    tendsto_atTop_add_const_left atTop (max α 1) tendsto_natCast_atTop_atTop
  obtain ⟨C, _, hC_ge1, hC_pos⟩ := exists_abs_cosineIntegral_bound
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * Real.cosineIntegral (seq n * t))
      atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t : ℝ ↦ C * Real.exp (-p * t) + Real.exp (-p * t) * |Real.log t|)
      (fun n ↦ (integrableOn_exp_neg_mul_cosineIntegral_Ioi hp
        (zero_lt_one.trans_le (hseq_ge_one n))).aestronglyMeasurable)
      (((integrableOn_exp_neg_mul_Ioi' hp).const_mul C).add
        (integrableOn_exp_neg_mul_abs_log_Ioi hp))
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hci : |Real.cosineIntegral (seq n * t)| ≤ C + |Real.log t| := by
          rcases le_or_gt 1 (seq n * t) with h1 | h1
          · linarith [hC_ge1 (seq n * t) h1, abs_nonneg (Real.log t)]
          · have hst0 : 0 < seq n * t := mul_pos (zero_lt_one.trans_le (hseq_ge_one n)) ht
            have ht_le : t ≤ seq n * t := by nlinarith [hseq_ge_one n]
            have habs : |Real.log (seq n * t)| ≤ |Real.log t| := by
              rw [abs_of_nonpos (Real.log_nonpos hst0.le h1.le),
                abs_of_nonpos (Real.log_nonpos ht.le (ht_le.trans h1.le))]
              linarith [Real.log_le_log ht ht_le]
            linarith [hC_pos (seq n * t) hst0]
        nlinarith [Real.exp_nonneg (-p * t)])
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simpa using (Real.tendsto_cosineIntegral_atTop.comp
          (hseq_atTop.atTop_mul_const ht)).const_mul (Real.exp (-p * t)))
    simpa using h
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ -(2 * p)⁻¹ * Real.log ((p ^ 2 + (seq n) ^ 2) / (seq n) ^ 2)) atTop (𝓝 0) := by
    have hlog := tendsto_log_add_div_atTop (c := p ^ 2) (seq := fun n ↦ (seq n) ^ 2)
      (fun n ↦ sq_pos_of_pos (zero_lt_one.trans_le (hseq_ge_one n)))
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hseq_atTop)
    simpa using hlog.const_mul (-(2 * p)⁻¹)
  have hlim1 := hlim_lhs.sub_const
    (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * Real.cosineIntegral (α * t))
  rw [show (fun n : ℕ ↦
      (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * Real.cosineIntegral (seq n * t)) -
        ∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * Real.cosineIntegral (α * t)) =
      fun n : ℕ ↦ -(2 * p)⁻¹ * Real.log ((p ^ 2 + (seq n) ^ 2) / (seq n) ^ 2) -
        (-(2 * p)⁻¹ * Real.log ((p ^ 2 + α ^ 2) / α ^ 2)) from
    funext fun n ↦ hdiff (seq n) (hseq_ge_α n)] at hlim1
  linarith [tendsto_nhds_unique hlim1
    (hlim_rhs.sub_const (-(2 * p)⁻¹ * Real.log ((p ^ 2 + α ^ 2) / α ^ 2)))]

/-- Table 1 Row 23 (Laplace column): real Laplace transform of $t \mapsto \mathrm{Ci}(\alpha t)$
for $s > 0$ and $\alpha \neq 0$. -/
theorem realLaplaceTransform_cosineIntegral {s α : ℝ} (hs : 0 < s) (hα : α ≠ 0) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.cosineIntegral (α * t)) s =
      -(2 * s)⁻¹ * Real.log ((s ^ 2 + α ^ 2) / α ^ 2) := by
  rcases hα.lt_or_gt with hneg | hpos
  · have h := realLaplaceTransform_cosineIntegral_pos hs (neg_pos.mpr hneg)
    have heq : (fun t : ℝ ↦ Real.cosineIntegral (-α * t)) =
        fun t : ℝ ↦ Real.cosineIntegral (α * t) := funext fun t ↦ by
      rw [show -α * t = -(α * t) by ring, Real.cosineIntegral_neg]
    rwa [heq, neg_sq] at h
  · exact realLaplaceTransform_cosineIntegral_pos hs hpos

/-- Table 1 Row 23 (Shehu column, repaired): Shehu transform of $t \mapsto \mathrm{Ci}(\alpha t)$
for $s > 0$, $u > 0$, and $\alpha \neq 0$ (restoring the missing $u^2$ factors in the log
argument). -/
theorem shehuTransform_cosineIntegral {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    shehuTransform (fun t : ℝ ↦ Real.cosineIntegral (α * t)) s u =
      -(u / (2 * s)) * Real.log ((s ^ 2 + α ^ 2 * u ^ 2) / (α ^ 2 * u ^ 2)) := by
  rw [shehuTransform_def, realLaplaceTransform_cosineIntegral (div_pos hs hu) hα,
    show -(2 * (s / u))⁻¹ = -(u / (2 * s)) by field_simp [hs.ne', hu.ne'],
    show ((s / u) ^ 2 + α ^ 2) / α ^ 2 = (s ^ 2 + α ^ 2 * u ^ 2) / (α ^ 2 * u ^ 2) by
      field_simp [hu.ne', hα]]

/-- Table 1 Row 23 (natural column): natural transform of $t \mapsto \mathrm{Ci}(\alpha t)$ for
$s > 0$, $u > 0$, and $\alpha \neq 0$. -/
theorem naturalTransform_cosineIntegral {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    naturalTransform (fun t : ℝ ↦ Real.cosineIntegral (α * t)) s u =
      -(2 * s)⁻¹ * Real.log ((s ^ 2 + α ^ 2 * u ^ 2) / (α ^ 2 * u ^ 2)) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_cosineIntegral hs hu hα]
  field_simp [hs.ne', hu.ne']

/-- Table 1 Row 23 (Sumudu column): Sumudu transform of $t \mapsto \mathrm{Ci}(\alpha t)$ for
$u > 0$ and $\alpha \neq 0$. -/
theorem sumuduTransform_cosineIntegral {u α : ℝ} (hu : 0 < u) (hα : α ≠ 0) :
    sumuduTransform (fun t : ℝ ↦ Real.cosineIntegral (α * t)) u =
      -(2 : ℝ)⁻¹ * Real.log ((1 + α ^ 2 * u ^ 2) / (α ^ 2 * u ^ 2)) := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_cosineIntegral zero_lt_one hu hα]
  simp only [one_pow, mul_one]; field_simp [hu.ne']

/-! ### Table 1 Row 24: Exponential integrals `Real.expIntegralE1` & `Real.cauchyExpIntegral` -/

private lemma expIntegralE1_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.expIntegralE1 y ≤ Real.expIntegralE1 x := by
  rw [Real.expIntegralE1_apply, Real.expIntegralE1_apply]
  refine setIntegral_mono_set (Real.integrableOn_exp_neg_div_Ioi hx) ?_
    (Eventually.of_forall (Ioi_subset_Ioi hxy))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact div_nonneg (Real.exp_nonneg _) (hx.trans ht).le

private lemma expIntegralE1_le_abs_log_add {x : ℝ} (hx : 0 < x) :
    Real.expIntegralE1 x ≤ |Real.log x| + Real.expIntegralE1 1 := by
  rcases le_or_gt x 1 with h1 | h1
  · rw [Real.expIntegralE1_apply, Real.expIntegralE1_apply]
    have hint := Real.integrableOn_exp_neg_div_Ioi hx
    rw [(Ioc_union_Ioi_eq_Ioi h1).symm, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi h1))]
    have hinv_int : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc x 1) :=
      ((continuousOn_id (s := Icc x 1)).inv₀ fun t ht ↦
        (hx.trans_le ht.1).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hle : ∫ t in Ioc x 1, Real.exp (-t) / t ≤ ∫ t in Ioc x 1, t⁻¹ := by
      refine setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) hinv_int measurableSet_Ioc
        fun t ht ↦ ?_
      have ht0 : 0 < t := hx.trans ht.1
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr ht0.le)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0.le))
    have hlog : ∫ t in Ioc x 1, t⁻¹ = |Real.log x| := by
      rw [← intervalIntegral.integral_of_le h1, integral_inv_of_pos hx zero_lt_one,
        one_div, Real.log_inv, abs_of_nonpos (Real.log_nonpos hx.le h1)]
    linarith
  · linarith [expIntegralE1_antitone zero_lt_one h1.le, abs_nonneg (Real.log x)]

private lemma integrableOn_exp_neg_mul_expIntegralE1_Ioi {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * Real.expIntegralE1 (c * t)) (Ioi 0) := by
  have hcont_e1 : ContinuousOn Real.expIntegralE1 (Ioi 0) :=
    fun x hx ↦ (Real.hasDerivAt_expIntegralE1 hx).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-p * t) * Real.expIntegralE1 (c * t)) (Ioi 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hcont_e1.comp (continuous_const.mul continuous_id).continuousOn fun _ ht ↦ mul_pos hc ht)
  refine (((integrableOn_exp_neg_mul_Ioi' hp).const_mul (|Real.log c| + Real.expIntegralE1 1)).add
    (integrableOn_exp_neg_mul_abs_log_Ioi hp)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hct : 0 < c * t := mul_pos hc ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.expIntegralE1_pos hct)]
  have h1 := expIntegralE1_le_abs_log_add hct
  rw [Real.log_mul hc.ne' ht.ne'] at h1
  simp only [Pi.add_apply]
  nlinarith [abs_add_le (Real.log c) (Real.log t), Real.exp_nonneg (-p * t)]

/-- Real Laplace transform of the exponential integral $t \mapsto E_1(\beta t)$ for
$s > 0$ and $\beta > 0$. -/
theorem realLaplaceTransform_expIntegralE1 {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.expIntegralE1 (β * t)) s =
      s⁻¹ * Real.log ((s + β) / β) := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hdiff : ∀ γ : ℝ, β ≤ γ →
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.expIntegralE1 (β * t)) -
        (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.expIntegralE1 (γ * t)) =
      s⁻¹ * Real.log ((s + β) / β) - s⁻¹ * Real.log ((s + γ) / γ) := by
    intro γ hγ
    have hγ0 : 0 < γ := hβ.trans_le hγ
    let F : ℝ → ℝ → ℝ := fun ξ t ↦ Real.exp (-s * t) * (Real.exp (-ξ * t) / ξ)
    have hF_int : Integrable (Function.uncurry F)
        ((volume.restrict (uIoc β γ)).prod (volume.restrict (Ioi 0))) := by
      refine integrable_uncurry_of_continuousOn hγ (C := β⁻¹) ?_
        (integrableOn_exp_neg_mul_Ioi' hs) fun ξ hξ t ht ↦ ?_
      · refine (Real.continuous_exp.comp
          (continuous_const.mul continuous_snd)).continuousOn.mul
          ((Real.continuous_exp.comp
            (continuous_fst.neg.mul continuous_snd)).continuousOn.div continuous_fst.continuousOn
            fun q hq ↦ (hβ.trans hq.1.1).ne')
      · have hξ0 : 0 < ξ := hβ.trans hξ.1
        simp only [F, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hξ0]
        have hle : Real.exp (-ξ * t) / ξ ≤ β⁻¹ :=
          ((div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [ht.out]))
            hξ0.le).trans_eq (one_div ξ)).trans (inv_anti₀ hβ hξ.1.le)
        rw [mul_comm β⁻¹]
        exact mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
    have hrhs : ∫ t in Ioi (0 : ℝ), (∫ ξ in β..γ, F ξ t) =
        (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.expIntegralE1 (β * t)) -
          (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.expIntegralE1 (γ * t)) := by
      rw [← integral_sub (integrableOn_exp_neg_mul_expIntegralE1_Ioi hs hβ)
        (integrableOn_exp_neg_mul_expIntegralE1_Ioi hs hγ0)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      simp only [F, intervalIntegral.integral_const_mul, ← mul_sub]
      congr 1
      have hd : ∀ ξ ∈ uIcc β γ,
          HasDerivAt (fun x : ℝ ↦ -Real.expIntegralE1 (x * t)) (Real.exp (-ξ * t) / ξ) ξ := by
        intro ξ hξ
        have hξ0 : 0 < ξ := hβ.trans_le (uIcc_of_le hγ ▸ hξ).1
        refine (((Real.hasDerivAt_expIntegralE1 (mul_pos hξ0 ht)).comp ξ
          ((hasDerivAt_id' ξ).mul_const t)).neg).congr_deriv ?_
        rw [show -(ξ * t) = -ξ * t by ring]
        field_simp [hξ0.ne', ht.ne']
      have hcont : ContinuousOn (fun ξ : ℝ ↦ Real.exp (-ξ * t) / ξ) (uIcc β γ) :=
        (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn.div
          continuousOn_id fun ξ hξ ↦ (hβ.trans_le (uIcc_of_le hγ ▸ hξ).1).ne'
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    have hlhs : ∫ ξ in β..γ, (∫ t in Ioi (0 : ℝ), F ξ t) =
        s⁻¹ * Real.log ((s + β) / β) - s⁻¹ * Real.log ((s + γ) / γ) := by
      have hinner : ∫ ξ in β..γ, (∫ t in Ioi (0 : ℝ), F ξ t) = ∫ ξ in β..γ, (ξ * (s + ξ))⁻¹ := by
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        have hξ0 : 0 < ξ := hβ.trans_le (uIcc_of_le hγ ▸ hξ).1
        have heq : (fun t : ℝ ↦ F ξ t) = fun t : ℝ ↦ ξ⁻¹ * Real.exp (-(s + ξ) * t) :=
          funext fun t ↦ by
            simp only [F]
            rw [show -(s + ξ) * t = -s * t + -ξ * t by ring, Real.exp_add]
            ring
        rw [heq, integral_const_mul, integral_exp_neg_mul_Ioi' (add_pos hs hξ0), mul_inv]
      rw [hinner]
      let H : ℝ → ℝ := fun x ↦ s⁻¹ * (Real.log x - Real.log (s + x))
      have hH_eq : ∀ x : ℝ, 0 < x → H x = -s⁻¹ * Real.log ((s + x) / x) := fun x hx ↦ by
        simp only [H, Real.log_div (add_pos hs hx).ne' hx.ne']; ring
      have hd : ∀ ξ ∈ uIcc β γ, HasDerivAt H (ξ * (s + ξ))⁻¹ ξ := by
        intro ξ hξ
        have hξ0 : 0 < ξ := hβ.trans_le (uIcc_of_le hγ ▸ hξ).1
        have h1 := Real.hasDerivAt_log hξ0.ne'
        have h2 := ((hasDerivAt_id' ξ).const_add s).log (add_pos hs hξ0).ne'
        refine ((h1.sub h2).const_mul s⁻¹).congr_deriv ?_
        field_simp [hs.ne', hξ0.ne', (add_pos hs hξ0).ne']; ring
      have hcont : ContinuousOn (fun ξ : ℝ ↦ (ξ * (s + ξ))⁻¹) (uIcc β γ) :=
        (continuousOn_id.mul (continuousOn_const.add continuousOn_id)).inv₀
          fun ξ hξ ↦ (mul_pos (hβ.trans_le (uIcc_of_le hγ ▸ hξ).1)
            (add_pos hs (hβ.trans_le (uIcc_of_le hγ ▸ hξ).1))).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable,
        hH_eq γ hγ0, hH_eq β hβ]; ring
    rw [← hrhs, ← MeasureTheory.intervalIntegral_integral_swap hF_int, hlhs]
  let seq : ℕ → ℝ := fun n ↦ β + (n : ℝ)
  have hseq_ge : ∀ n : ℕ, β ≤ seq n := fun n ↦ le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hseq_atTop : Tendsto seq atTop atTop :=
    tendsto_atTop_add_const_left atTop β tendsto_natCast_atTop_atTop
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.expIntegralE1 (seq n * t))
      atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t : ℝ ↦ Real.exp (-s * t) * Real.expIntegralE1 (β * t))
      (fun n ↦ (integrableOn_exp_neg_mul_expIntegralE1_Ioi hs
        (hβ.trans_le (hseq_ge n))).aestronglyMeasurable)
      (integrableOn_exp_neg_mul_expIntegralE1_Ioi hs hβ)
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.expIntegralE1_pos (mul_pos (hβ.trans_le (hseq_ge n)) ht))]
        exact mul_le_mul_of_nonneg_left
          (expIntegralE1_antitone (mul_pos hβ ht) (mul_le_mul_of_nonneg_right (hseq_ge n) ht.le))
          (Real.exp_nonneg _))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have he1 : Tendsto (fun n : ℕ ↦ Real.expIntegralE1 (seq n * t)) atTop (𝓝 0) :=
          squeeze_zero (fun n ↦ (Real.expIntegralE1_pos (mul_pos (hβ.trans_le (hseq_ge n)) ht)).le)
            (fun n ↦ by
              have hpos := mul_pos (hβ.trans_le (hseq_ge n)) ht
              exact (Real.expIntegralE1_le_exp_neg_div hpos).trans
                (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos.le))
                  hpos.le))
            (tendsto_const_nhds.div_atTop (hseq_atTop.atTop_mul_const ht))
        simpa using he1.const_mul (Real.exp (-s * t)))
    simpa using h
  have hlim_rhs : Tendsto (fun n : ℕ ↦ s⁻¹ * Real.log ((s + seq n) / seq n)) atTop (𝓝 0) := by
    simpa using (tendsto_log_add_div_atTop (c := s)
      (fun n ↦ hβ.trans_le (hseq_ge n)) hseq_atTop).const_mul s⁻¹
  have hlim1 := hlim_lhs.const_sub
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.expIntegralE1 (β * t))
  rw [show (fun n : ℕ ↦
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.expIntegralE1 (β * t)) -
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.expIntegralE1 (seq n * t)) =
      fun n : ℕ ↦ s⁻¹ * Real.log ((s + β) / β) - s⁻¹ * Real.log ((s + seq n) / seq n) from
    funext fun n ↦ hdiff (seq n) (hseq_ge n)] at hlim1
  linarith [tendsto_nhds_unique hlim1 (hlim_rhs.const_sub (s⁻¹ * Real.log ((s + β) / β)))]

/-- Table 1 Row 24 ($E_1$ form): Shehu transform of $t \mapsto E_1(\beta t)$ for
$s > 0$, $u > 0$, and $\beta > 0$. -/
theorem shehuTransform_expIntegralE1 {s u β : ℝ} (hs : 0 < s) (hu : 0 < u) (hβ : 0 < β) :
    shehuTransform (fun t : ℝ ↦ Real.expIntegralE1 (β * t)) s u =
      (u / s) * Real.log ((s + β * u) / (β * u)) := by
  rw [shehuTransform_def, realLaplaceTransform_expIntegralE1 (div_pos hs hu) hβ, inv_div]
  congr 2; field_simp [hu.ne', hβ.ne']

/-- Table 1 Row 24 (Laplace column, $\alpha < 0$): real Laplace transform of
$t \mapsto \mathrm{Ei}(\alpha t)$ for $s > 0$ and $\alpha < 0$. -/
theorem realLaplaceTransform_cauchyExpIntegral_neg {s α : ℝ} (hs : 0 < s) (hα : α < 0) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.cauchyExpIntegral (α * t)) s =
      -s⁻¹ * Real.log ((α - s) / α) := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.cauchyExpIntegral (α * t) =
      -(∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.expIntegralE1 (-α * t)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Real.cauchyExpIntegral_eq_neg_expIntegralE1_neg (mul_neg_of_neg_of_pos hα ht),
      show -(α * t) = -α * t by ring, mul_neg]
  rw [hcongr, ← LaplaceTransform.realLaplaceTransform_def,
    realLaplaceTransform_expIntegralE1 hs (neg_pos.mpr hα),
    show (s + -α) / -α = (α - s) / α by field_simp [hα.ne]; ring, neg_mul]

/-- Table 1 Row 24 (Shehu column, $\alpha < 0$): Shehu transform of
$t \mapsto \mathrm{Ei}(\alpha t)$ for $s > 0$, $u > 0$, and $\alpha < 0$. -/
theorem shehuTransform_cauchyExpIntegral_neg {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α < 0) :
    shehuTransform (fun t : ℝ ↦ Real.cauchyExpIntegral (α * t)) s u =
      -(u / s) * Real.log ((α * u - s) / (α * u)) := by
  rw [shehuTransform_def, realLaplaceTransform_cauchyExpIntegral_neg (div_pos hs hu) hα, inv_div,
    show (α - s / u) / α = (α * u - s) / (α * u) by field_simp [hu.ne', hα.ne]]

/-- Table 1 Row 24 (natural column, $\alpha < 0$): natural transform of
$t \mapsto \mathrm{Ei}(\alpha t)$ for $s > 0$, $u > 0$, and $\alpha < 0$. -/
theorem naturalTransform_cauchyExpIntegral_neg {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α < 0) :
    naturalTransform (fun t : ℝ ↦ Real.cauchyExpIntegral (α * t)) s u =
      -s⁻¹ * Real.log ((α * u - s) / (α * u)) := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_cauchyExpIntegral_neg hs hu hα]
  field_simp [hs.ne', hu.ne']

/-- Table 1 Row 24 (Sumudu column, repaired sign, $\alpha < 0$): Sumudu transform of
$t \mapsto \mathrm{Ei}(\alpha t)$ for $u > 0$ and $\alpha < 0$. -/
theorem sumuduTransform_cauchyExpIntegral_neg {u α : ℝ} (hu : 0 < u) (hα : α < 0) :
    sumuduTransform (fun t : ℝ ↦ Real.cauchyExpIntegral (α * t)) u =
      -Real.log ((α * u - 1) / (α * u)) := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform,
    shehuTransform_cauchyExpIntegral_neg zero_lt_one hu hα]
  simp [hu.ne']

private lemma exp_sub_exp_neg_div_le {ξ t : ℝ} (hξ : 0 < ξ) (ht : 0 < t) :
    0 ≤ (Real.exp (ξ * t) - Real.exp (-ξ * t)) / ξ ∧
      (Real.exp (ξ * t) - Real.exp (-ξ * t)) / ξ ≤ 2 * t * Real.exp (ξ * t) := by
  have h1 : 1 - 2 * ξ * t ≤ Real.exp (-2 * ξ * t) := by linarith [Real.add_one_le_exp (-2 * ξ * t)]
  have h2 : (1 - 2 * ξ * t) * Real.exp (ξ * t) ≤ Real.exp (-ξ * t) := by
    calc (1 - 2 * ξ * t) * Real.exp (ξ * t) ≤ Real.exp (-2 * ξ * t) * Real.exp (ξ * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = Real.exp (-ξ * t) := by rw [← Real.exp_add]; congr 1; ring
  constructor
  · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) hξ.le
  · rw [div_le_iff₀ hξ]; linarith

/-- Table 1 Row 24 (Laplace column, $\alpha > 0$): real Laplace transform of
$t \mapsto \mathrm{Ei}(\alpha t)$ for $0 < \alpha < s$. -/
theorem realLaplaceTransform_cauchyExpIntegral_pos {s α : ℝ} (hα : 0 < α) (hαs : α < s) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.cauchyExpIntegral (α * t)) s =
      -s⁻¹ * Real.log ((s - α) / α) := by
  have hs : 0 < s := hα.trans hαs
  have hgap : 0 < s - α := sub_pos.mpr hαs
  have hint_rep : ∀ t : ℝ, 0 < t →
      Real.cauchyExpIntegral (α * t) + Real.expIntegralE1 (α * t) =
        ∫ ξ in (0 : ℝ)..α, (Real.exp (ξ * t) - Real.exp (-ξ * t)) / ξ := by
    intro t ht
    let g : ℝ → ℝ := fun ξ ↦ Real.expIntegralSeries (ξ * t) - Real.expIntegralSeries (-ξ * t)
    have hg_cont : ContinuousOn g (Icc 0 α) :=
      ((Real.differentiable_expIntegralSeries.continuous.comp
        (continuous_id.mul continuous_const)).sub
        (Real.differentiable_expIntegralSeries.continuous.comp
          (continuous_id.neg.mul continuous_const))).continuousOn
    have hg_deriv : ∀ ξ ∈ Ioo 0 α, HasDerivAt g ((Real.exp (ξ * t) - Real.exp (-ξ * t)) / ξ) ξ := by
      intro ξ hξ
      have h1 := ((Real.differentiable_expIntegralSeries (ξ * t)).hasDerivAt.comp ξ
        ((hasDerivAt_id' ξ).mul_const t))
      have h2 := ((Real.differentiable_expIntegralSeries (-ξ * t)).hasDerivAt.comp ξ
        ((hasDerivAt_id' ξ).neg.mul_const t))
      refine (h1.sub h2).congr_deriv ?_
      have hm1 := Real.mul_deriv_expIntegralSeries (ξ * t)
      have hm2 := Real.mul_deriv_expIntegralSeries (-ξ * t)
      have hξt : ξ * t ≠ 0 := (mul_pos hξ.1 ht).ne'
      have hnegξt : -ξ * t ≠ 0 := by rw [neg_mul]; exact neg_ne_zero.mpr hξt
      have hd1 : deriv Real.expIntegralSeries (ξ * t) = (Real.exp (ξ * t) - 1) / (ξ * t) :=
        eq_div_of_mul_eq hξt (by linarith)
      have hd2 : deriv Real.expIntegralSeries (-ξ * t) = (Real.exp (-ξ * t) - 1) / (-ξ * t) :=
        eq_div_of_mul_eq hnegξt (by linarith)
      rw [hd1, hd2]
      field_simp [hξ.1.ne', ht.ne']; ring
    have hf_int : IntegrableOn
        (fun ξ : ℝ ↦ (Real.exp (ξ * t) - Real.exp (-ξ * t)) / ξ) (Ioc 0 α) := by
      have hcont : ContinuousOn (fun ξ : ℝ ↦ (Real.exp (ξ * t) - Real.exp (-ξ * t)) / ξ)
          (Ioc 0 α) :=
        ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub
          (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).continuousOn.div
          continuousOn_id fun ξ hξ ↦ hξ.1.ne'
      refine (integrableOn_const (C := 2 * t * Real.exp (α * t))
        (hs := measure_Ioc_lt_top.ne)).mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      have hb := exp_sub_exp_neg_div_le hξ.1 ht
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hξ.2 ht.le)) (by positivity))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hα.le hg_cont hg_deriv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hα.le).mpr hf_int)
    rw [hftc]
    simp only [g, zero_mul, neg_zero, Real.expIntegralSeries_zero, sub_self, sub_zero,
      Real.cauchyExpIntegral_of_ne_zero (mul_pos hα ht).ne',
      Real.expIntegralE1_eq_series (mul_pos hα ht), abs_of_pos (mul_pos hα ht),
      show -(α * t) = -α * t by ring]
    ring
  let F : ℝ → ℝ → ℝ := fun ξ t ↦ Real.exp (-s * t) * ((Real.exp (ξ * t) - Real.exp (-ξ * t)) / ξ)
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc 0 α)).prod (volume.restrict (Ioi 0))) := by
    refine integrable_uncurry_of_continuousOn hα.le (C := 2) ?_
      (integrableOn_mul_exp_neg_mul_Ioi hgap) fun ξ hξ t ht ↦ ?_
    · refine (Real.continuous_exp.comp
        (continuous_const.mul continuous_snd)).continuousOn.mul
        (((Real.continuous_exp.comp (continuous_fst.mul continuous_snd)).sub
          (Real.continuous_exp.comp (continuous_fst.neg.mul continuous_snd))).continuousOn.div
          continuous_fst.continuousOn fun q hq ↦ hq.1.1.ne')
    · have ht0 : 0 < t := ht
      have hb := exp_sub_exp_neg_div_le hξ.1 ht0
      simp only [F, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hb.1]
      calc Real.exp (-s * t) * ((Real.exp (ξ * t) - Real.exp (-ξ * t)) / ξ)
          ≤ Real.exp (-s * t) * (2 * t * Real.exp (α * t)) :=
            mul_le_mul_of_nonneg_left (hb.2.trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hξ.2 ht0.le)) (by positivity)))
              (Real.exp_nonneg _)
        _ = 2 * (t * Real.exp (-(s - α) * t)) := by
            rw [show -(s - α) * t = -s * t + α * t by ring, Real.exp_add]; ring
  have hsum_eq : ∫ t in Ioi (0 : ℝ),
      Real.exp (-s * t) * (Real.cauchyExpIntegral (α * t) + Real.expIntegralE1 (α * t)) =
      s⁻¹ * Real.log ((s + α) / (s - α)) := by
    have hrhs : ∫ t in Ioi (0 : ℝ), (∫ ξ in (0 : ℝ)..α, F ξ t) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
          (Real.cauchyExpIntegral (α * t) + Real.expIntegralE1 (α * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      simp only [F, intervalIntegral.integral_const_mul, hint_rep t ht]
    rw [← hrhs, ← MeasureTheory.intervalIntegral_integral_swap hF_int,
      intervalIntegral.integral_of_le hα.le]
    have hinner : ∫ ξ in Ioc 0 α, (∫ t in Ioi (0 : ℝ), F ξ t) =
        ∫ ξ in Ioc 0 α, s⁻¹ * ((s - ξ)⁻¹ + (s + ξ)⁻¹) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
      have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s - ξ) * t)) (Ioi 0) :=
        integrableOn_exp_neg_mul_Ioi' (by linarith [hξ.2])
      have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s + ξ) * t)) (Ioi 0) :=
        integrableOn_exp_neg_mul_Ioi' (add_pos hs hξ.1)
      have heq : (fun t : ℝ ↦ F ξ t) =
          fun t : ℝ ↦ ξ⁻¹ * (Real.exp (-(s - ξ) * t) - Real.exp (-(s + ξ) * t)) :=
        funext fun t ↦ by
          simp only [F, show -(s - ξ) * t = -s * t + ξ * t by ring,
            show -(s + ξ) * t = -s * t + -ξ * t by ring, Real.exp_add]
          ring
      rw [heq, integral_const_mul, integral_sub h1 h2,
        integral_exp_neg_mul_Ioi' (by linarith [hξ.2]),
        integral_exp_neg_mul_Ioi' (add_pos hs hξ.1)]
      have hsub : s - ξ ≠ 0 := by linarith [hξ.2]
      have hadd : s + ξ ≠ 0 := (add_pos hs hξ.1).ne'
      field_simp [hs.ne', hξ.1.ne', hsub, hadd]; ring
    rw [hinner, ← intervalIntegral.integral_of_le hα.le]
    let H : ℝ → ℝ := fun x ↦ s⁻¹ * (Real.log (s + x) - Real.log (s - x))
    have hd : ∀ ξ ∈ uIcc (0 : ℝ) α, HasDerivAt H (s⁻¹ * ((s - ξ)⁻¹ + (s + ξ)⁻¹)) ξ := by
      intro ξ hξ
      rw [uIcc_of_le hα.le] at hξ
      have hsub : s - ξ ≠ 0 := by linarith [hξ.2]
      have hadd : s + ξ ≠ 0 := by linarith [hξ.1]
      have h1 := ((hasDerivAt_id' ξ).const_add s).log hadd
      have h2 := ((hasDerivAt_id' ξ).const_sub s).log hsub
      refine ((h1.sub h2).const_mul s⁻¹).congr_deriv ?_
      field_simp [hs.ne', hsub, hadd]; ring
    have hcont : ContinuousOn (fun ξ : ℝ ↦ s⁻¹ * ((s - ξ)⁻¹ + (s + ξ)⁻¹)) (uIcc 0 α) :=
      continuousOn_const.mul
        (((continuousOn_const.sub continuousOn_id).inv₀ fun ξ hξ ↦ by
            simp only [Pi.sub_apply, id_eq]; linarith [(uIcc_of_le hα.le ▸ hξ).2]).add
          ((continuousOn_const.add continuousOn_id).inv₀ fun ξ hξ ↦ by
            simp only [Pi.add_apply, id_eq]; linarith [(uIcc_of_le hα.le ▸ hξ).1]))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    simp only [H, add_zero, sub_zero, sub_self, mul_zero,
      Real.log_div (add_pos hs hα).ne' hgap.ne']
  have hadd_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) *
        (Real.cauchyExpIntegral (α * t) + Real.expIntegralE1 (α * t))) (Ioi 0) := by
    refine IntegrableOn.congr_fun hF_int.integral_prod_right (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [Function.uncurry, F, uIoc_of_le hα.le, ← intervalIntegral.integral_of_le hα.le,
      intervalIntegral.integral_const_mul, hint_rep t ht]
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hsplit : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.cauchyExpIntegral (α * t) =
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
        (Real.cauchyExpIntegral (α * t) + Real.expIntegralE1 (α * t))) -
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.expIntegralE1 (α * t)) := by
    rw [← integral_sub hadd_int (integrableOn_exp_neg_mul_expIntegralE1_Ioi hs hα)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hsplit, hsum_eq, ← LaplaceTransform.realLaplaceTransform_def,
    realLaplaceTransform_expIntegralE1 hs hα,
    Real.log_div (add_pos hs hα).ne' hgap.ne', Real.log_div (add_pos hs hα).ne' hα.ne',
    Real.log_div hgap.ne' hα.ne']
  ring

/-- Table 1 Row 24 (Shehu column, $\alpha > 0$): Shehu transform of
$t \mapsto \mathrm{Ei}(\alpha t)$ for $u > 0$, $\alpha > 0$, and $\alpha u < s$. -/
theorem shehuTransform_cauchyExpIntegral_pos {s u α : ℝ} (hu : 0 < u) (hα : 0 < α)
    (hαus : α * u < s) :
    shehuTransform (fun t : ℝ ↦ Real.cauchyExpIntegral (α * t)) s u =
      -(u / s) * Real.log ((s - α * u) / (α * u)) := by
  rw [shehuTransform_def, realLaplaceTransform_cauchyExpIntegral_pos hα ((lt_div_iff₀ hu).mpr hαus),
    inv_div, show (s / u - α) / α = (s - α * u) / (α * u) by field_simp [hu.ne', hα.ne']]

/-- Table 1 Row 24 (natural column, $\alpha > 0$): natural transform of
$t \mapsto \mathrm{Ei}(\alpha t)$ for $u > 0$, $\alpha > 0$, and $\alpha u < s$. -/
theorem naturalTransform_cauchyExpIntegral_pos {s u α : ℝ} (hu : 0 < u) (hα : 0 < α)
    (hαus : α * u < s) :
    naturalTransform (fun t : ℝ ↦ Real.cauchyExpIntegral (α * t)) s u =
      -s⁻¹ * Real.log ((s - α * u) / (α * u)) := by
  have hs : 0 < s := (mul_pos hα hu).trans hαus
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_cauchyExpIntegral_pos hu hα hαus]
  field_simp [hs.ne', hu.ne']

/-- Table 1 Row 24 (Sumudu column, $\alpha > 0$): Sumudu transform of
$t \mapsto \mathrm{Ei}(\alpha t)$ for $u > 0$, $\alpha > 0$, and $\alpha u < 1$. -/
theorem sumuduTransform_cauchyExpIntegral_pos {u α : ℝ} (hu : 0 < u) (hα : 0 < α)
    (hαu : α * u < 1) :
    sumuduTransform (fun t : ℝ ↦ Real.cauchyExpIntegral (α * t)) u =
      -Real.log ((1 - α * u) / (α * u)) := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_cauchyExpIntegral_pos hu hα hαu]
  simp [hu.ne']

/-! ### Table 1 Row 33: Modified Bessel function `Real.besselI 0` -/

private lemma tendsto_tan_nhdsLT_pi_div_two : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := by
  have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    simpa [Real.sin_pi_div_two] using
      (Real.continuous_sin.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
  have hcos : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [Real.cos_pi_div_two] using
        (Real.continuous_cos.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with x hx
          exact Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hx.1, hx.2⟩)
  exact (Filter.Tendsto.pos_mul_atTop zero_lt_one hsin
    (tendsto_inv_nhdsGT_zero.comp hcos)).congr fun x ↦ by
      dsimp only [Function.comp_apply]
      rw [← div_eq_mul_inv, Real.tan_eq_sin_div_cos]

private lemma integral_inv_sub_mul_cos_zero_pi {p α : ℝ} (hα : |α| < p) :
    ∫ θ in (0 : ℝ)..Real.pi, (p - α * Real.cos θ)⁻¹ = Real.pi / √(p ^ 2 - α ^ 2) := by
  have hp_sub : 0 < p - α := by linarith [(abs_lt.mp hα).2]
  have hp_add : 0 < p + α := by linarith [(abs_lt.mp hα).1]
  have hdiff : 0 < p ^ 2 - α ^ 2 := by nlinarith
  let D : ℝ := √(p ^ 2 - α ^ 2)
  let c : ℝ := √((p + α) / (p - α))
  have hD : 0 < D := Real.sqrt_pos.mpr hdiff
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hp_add hp_sub)
  have hden_pos : ∀ θ : ℝ, 0 < p - α * Real.cos θ := fun θ ↦ by
    have h1 : |α * Real.cos θ| ≤ |α| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
    linarith [le_abs_self (α * Real.cos θ)]
  have hcont : Continuous (fun θ : ℝ ↦ (p - α * Real.cos θ)⁻¹) :=
    (continuous_const.sub (continuous_const.mul Real.continuous_cos)).inv₀ fun θ ↦ (hden_pos θ).ne'
  have hftc : ∀ b ∈ Ioo (0 : ℝ) Real.pi,
      ∫ θ in (0 : ℝ)..b, (p - α * Real.cos θ)⁻¹ = (2 / D) * Real.arctan (c * Real.tan (b / 2)) := by
    intro b hb
    have hd : ∀ θ ∈ uIcc (0 : ℝ) b,
        HasDerivAt (fun x : ℝ ↦ (2 / D) * Real.arctan (c * Real.tan (x / 2)))
          (p - α * Real.cos θ)⁻¹ θ := by
      intro θ hθ
      rw [uIcc_of_le hb.1.le] at hθ
      have hcos_pos : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], by linarith [hb.2, hθ.2]⟩
      have htan := ((Real.hasDerivAt_tan hcos_pos.ne').comp θ
        ((hasDerivAt_id θ).div_const 2)).const_mul c
      refine (((Real.hasDerivAt_arctan _).comp θ htan).const_mul (2 / D)).congr_deriv ?_
      have hcD : c / D = (p - α)⁻¹ := by
        have hD_eq : D = √(p - α) * √(p + α) := by
          simp only [D, show p ^ 2 - α ^ 2 = (p - α) * (p + α) by ring, Real.sqrt_mul hp_sub.le]
        rw [show c = √(p + α) / √(p - α) from Real.sqrt_div hp_add.le _, hD_eq]
        field_simp [(Real.sqrt_pos.mpr hp_sub).ne', (Real.sqrt_pos.mpr hp_add).ne']
        rw [Real.sq_sqrt hp_sub.le]
      have hdbl : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
        simpa [show 2 * (θ / 2) = θ by ring] using (Real.cos_two_mul' (θ / 2)).symm
      have hdenom : (1 + (c * Real.tan (θ / 2)) ^ 2) * Real.cos (θ / 2) ^ 2 =
          (p - α * Real.cos θ) / (p - α) := by
        rw [mul_pow, Real.sq_sqrt (div_pos hp_add hp_sub).le, Real.tan_eq_sin_div_cos, div_pow]
        field_simp [hcos_pos.ne', hp_sub.ne']
        nlinarith [Real.cos_sq_add_sin_sq (θ / 2), hdbl]
      have h1pos : 0 < 1 + (c * Real.tan (θ / 2)) ^ 2 := by positivity
      calc 2 / D * (1 / (1 + (c * Real.tan (θ / 2)) ^ 2) *
              (c * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2))))
          = (c / D) * ((1 + (c * Real.tan (θ / 2)) ^ 2) * Real.cos (θ / 2) ^ 2)⁻¹ := by
            field_simp [hD.ne', h1pos.ne', hcos_pos.ne']
        _ = (p - α)⁻¹ * ((p - α * Real.cos θ) / (p - α))⁻¹ := by rw [hcD, hdenom]
        _ = (p - α * Real.cos θ)⁻¹ := by field_simp [hp_sub.ne', (hden_pos θ).ne']
    simpa [Real.tan_zero, Real.arctan_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  have hlim_lhs : Tendsto (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..b, (p - α * Real.cos θ)⁻¹)
      (𝓝[<] Real.pi) (𝓝 (∫ θ in (0 : ℝ)..Real.pi, (p - α * Real.cos θ)⁻¹)) :=
    ((intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0).tendsto
      Real.pi).mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun b : ℝ ↦ (2 / D) * Real.arctan (c * Real.tan (b / 2)))
      (𝓝[<] Real.pi) (𝓝 (Real.pi / D)) := by
    have hhalf : Tendsto (fun b : ℝ ↦ b / 2) (𝓝[<] Real.pi) (𝓝[<] (Real.pi / 2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.div_const 2).tendsto Real.pi).mono_left nhdsWithin_le_nhds)
        (by
          filter_upwards [self_mem_nhdsWithin] with b hb
          exact div_lt_div_of_pos_right hb two_pos)
    have harctan := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_tan_nhdsLT_pi_div_two.comp hhalf).const_mul_atTop hc)
    simpa [show 2 / D * (Real.pi / 2) = Real.pi / D by ring] using harctan.const_mul (2 / D)
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with b hb; exact (hftc b hb).symm))

/-- Table 1 Row 33 (Laplace column): real Laplace transform of $t \mapsto I_0(\alpha t)$ for
$|\alpha| < s$. -/
theorem realLaplaceTransform_besselI_zero {s α : ℝ} (hαs : |α| < s) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.besselI 0 (α * t)) s =
      (√(s ^ 2 - α ^ 2))⁻¹ := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hbessel : ∀ t : ℝ, Real.besselI 0 (α * t) =
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, Real.exp (α * t * Real.cos θ) := fun t ↦ by
    have h := Real.integral_exp_mul_cos_mul_cos (α * t) 0
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  have hrew : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.besselI 0 (α * t) =
      (2 * Real.pi)⁻¹ * ∫ t in Ioi (0 : ℝ), ∫ θ in -Real.pi..Real.pi,
        Real.exp (-s * t) * Real.exp (α * t * Real.cos θ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hbessel t, ← mul_assoc, mul_comm (Real.exp (-s * t)), mul_assoc,
      ← intervalIntegral.integral_const_mul]
  rw [hrew]
  let F : ℝ → ℝ → ℝ := fun θ t ↦ Real.exp (-s * t) * Real.exp (α * t * Real.cos θ)
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc (-Real.pi) Real.pi)).prod (volume.restrict (Ioi 0))) := by
    refine integrable_uncurry_of_continuousOn (by linarith [Real.pi_pos]) (C := 1) (by fun_prop)
      (integrableOn_exp_neg_mul_Ioi' (sub_pos.mpr hαs)) fun θ _ t ht ↦ ?_
    simp only [F, ← Real.exp_add, abs_of_pos (Real.exp_pos _), one_mul]
    have hcos : α * Real.cos θ ≤ |α| := by
      have h1 : |α * Real.cos θ| ≤ |α| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
      exact (le_abs_self _).trans h1
    exact Real.exp_le_exp.mpr (by nlinarith [ht.out])
  rw [← MeasureTheory.intervalIntegral_integral_swap hF_int]
  have hpos_den : ∀ θ : ℝ, 0 < s - α * Real.cos θ := fun θ ↦ by
    have h1 : |α * Real.cos θ| ≤ |α| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
    linarith [le_abs_self (α * Real.cos θ)]
  have hinner : ∫ θ in -Real.pi..Real.pi, (∫ t in Ioi (0 : ℝ), F θ t) =
      ∫ θ in -Real.pi..Real.pi, (s - α * Real.cos θ)⁻¹ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [show (fun t : ℝ ↦ F θ t) = fun t : ℝ ↦ Real.exp (-(s - α * Real.cos θ) * t) from
      funext fun t ↦ by simp only [F, ← Real.exp_add]; congr 1; ring]
    exact integral_exp_neg_mul_Ioi' (hpos_den θ)
  have hcont : Continuous (fun θ : ℝ ↦ (s - α * Real.cos θ)⁻¹) :=
    (continuous_const.sub (continuous_const.mul Real.continuous_cos)).inv₀ fun θ ↦ (hpos_den θ).ne'
  have heven : ∫ θ in -Real.pi..Real.pi, (s - α * Real.cos θ)⁻¹ =
      2 * ∫ θ in (0 : ℝ)..Real.pi, (s - α * Real.cos θ)⁻¹ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi)]
    have hneg := intervalIntegral.integral_comp_neg (f := fun θ : ℝ ↦ (s - α * Real.cos θ)⁻¹)
      (a := -Real.pi) (b := 0)
    simp only [Real.cos_neg, neg_zero, neg_neg] at hneg
    linarith
  rw [hinner, heven, integral_inv_sub_mul_cos_zero_pi hαs]
  field_simp [Real.pi_pos.ne']

/-- Table 1 Row 33 (Shehu column): Shehu transform of $t \mapsto I_0(\alpha t)$ for
$u > 0$ and $|\alpha| u < s$. -/
theorem shehuTransform_besselI_zero {s u α : ℝ} (hu : 0 < u) (hαus : |α| * u < s) :
    shehuTransform (fun t : ℝ ↦ Real.besselI 0 (α * t)) s u = u / √(s ^ 2 - α ^ 2 * u ^ 2) := by
  rw [shehuTransform_def, realLaplaceTransform_besselI_zero ((lt_div_iff₀ hu).mpr hαus)]
  have hdiff : 0 < s ^ 2 - α ^ 2 * u ^ 2 := by
    have h0 : 0 ≤ |α| * u := mul_nonneg (abs_nonneg α) hu.le
    have h1 : (|α| * u) ^ 2 < s ^ 2 := by nlinarith
    rw [mul_pow, sq_abs] at h1; linarith
  rw [show √((s / u) ^ 2 - α ^ 2) = √(s ^ 2 - α ^ 2 * u ^ 2) / u by
    rw [show (s / u) ^ 2 - α ^ 2 = (s ^ 2 - α ^ 2 * u ^ 2) / u ^ 2 by field_simp [hu.ne'],
      Real.sqrt_div hdiff.le, Real.sqrt_sq hu.le], inv_div]

/-- Table 1 Row 33 (natural column): natural transform of $t \mapsto I_0(\alpha t)$ for
$u > 0$ and $|\alpha| u < s$. -/
theorem naturalTransform_besselI_zero {s u α : ℝ} (hu : 0 < u) (hαus : |α| * u < s) :
    naturalTransform (fun t : ℝ ↦ Real.besselI 0 (α * t)) s u = (√(s ^ 2 - α ^ 2 * u ^ 2))⁻¹ := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_besselI_zero hu hαus]
  field_simp [hu.ne']

/-- Table 1 Row 33 (Sumudu column): Sumudu transform of $t \mapsto I_0(\alpha t)$ for
$u > 0$ and $|\alpha| u < 1$. -/
theorem sumuduTransform_besselI_zero {u α : ℝ} (hu : 0 < u) (hαu : |α| * u < 1) :
    sumuduTransform (fun t : ℝ ↦ Real.besselI 0 (α * t)) u = (√(1 - α ^ 2 * u ^ 2))⁻¹ := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_besselI_zero hu hαu]
  simp only [one_pow]; field_simp [hu.ne']

/-! ### Table 1 Row 34: Dirac delta measure `Measure.dirac α` -/

/-- Table 1 Row 34 (Shehu column, repaired): Shehu transform of the shifted Dirac measure
$\delta(t - \alpha)$ for $\alpha \ge 0$ (without the spurious factor $u$). -/
theorem shehuTransformMeasure_dirac {α : ℝ} (hα : 0 ≤ α) (s u : ℝ) :
    shehuTransformMeasure (Measure.dirac α) s u = Real.exp (-α * s / u) := by
  rw [shehuTransformMeasure_def, MeasureTheory.restrict_dirac,
    ite_eq_left_iff.mpr (fun h ↦ absurd (show α ∈ Ici (0 : ℝ) from hα) h), integral_dirac]
  congr 1; ring

/-- Table 1 Row 34 (natural column): natural transform of the shifted Dirac measure
$\delta(t - \alpha)$ for $\alpha \ge 0$. -/
theorem naturalTransformMeasure_dirac {α : ℝ} (hα : 0 ≤ α) (s u : ℝ) :
    naturalTransformMeasure (Measure.dirac α) s u = u⁻¹ * Real.exp (-α * s / u) := by
  rw [naturalTransformMeasure_def, shehuTransformMeasure_dirac hα s u]

/-- Table 1 Row 34 (Sumudu column): Sumudu transform of the shifted Dirac measure
$\delta(t - \alpha)$ for $\alpha \ge 0$. -/
theorem sumuduTransformMeasure_dirac {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    sumuduTransformMeasure (Measure.dirac α) u = u⁻¹ * Real.exp (-α / u) := by
  rw [sumuduTransformMeasure_def, shehuTransformMeasure_dirac hα 1 u, mul_one]

/-- Table 1 Row 34 (Laplace column): unilateral Laplace transform of the shifted Dirac measure
$\delta(t - \alpha)$ for $\alpha \ge 0$. -/
theorem laplaceTransformMeasure_dirac {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    laplaceTransformMeasure (Measure.dirac α) s = Real.exp (-α * s) := by
  rw [laplaceTransformMeasure_def, shehuTransformMeasure_dirac hα s 1, div_one]

/-! ### Table 1 Row 35: Bessel function of the first kind `Real.besselJ 0` -/

private lemma integral_div_sq_add_mul_cos_sq_zero_pi_div_two {p : ℝ} (hp : 0 < p) (α : ℝ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), p / (p ^ 2 + α ^ 2 * Real.cos θ ^ 2) =
      (Real.pi / 2) / √(p ^ 2 + α ^ 2) := by
  let D : ℝ := √(p ^ 2 + α ^ 2)
  have hD : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hD_sq : D ^ 2 = p ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
  have hcont : Continuous (fun θ : ℝ ↦ p / (p ^ 2 + α ^ 2 * Real.cos θ ^ 2)) :=
    continuous_const.div
      (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2)))
      (fun _ ↦ by positivity)
  have hftc : ∀ b ∈ Ioo (0 : ℝ) (Real.pi / 2),
      ∫ θ in (0 : ℝ)..b, p / (p ^ 2 + α ^ 2 * Real.cos θ ^ 2) =
        D⁻¹ * Real.arctan ((p / D) * Real.tan b) := by
    intro b hb
    have hd : ∀ θ ∈ uIcc (0 : ℝ) b,
        HasDerivAt (fun x : ℝ ↦ D⁻¹ * Real.arctan ((p / D) * Real.tan x))
          (p / (p ^ 2 + α ^ 2 * Real.cos θ ^ 2)) θ := by
      intro θ hθ
      rw [uIcc_of_le hb.1.le] at hθ
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
        ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans_le hθ.1, hθ.2.trans_lt hb.2⟩
      refine (((Real.hasDerivAt_arctan _).comp θ
        ((Real.hasDerivAt_tan hcos_pos.ne').const_mul (p / D))).const_mul D⁻¹).congr_deriv ?_
      have hden1 : 0 < p ^ 2 + α ^ 2 * Real.cos θ ^ 2 := by positivity
      have hden2 : 0 < 1 + ((p / D) * Real.tan θ) ^ 2 := by positivity
      rw [mul_pow, div_pow, hD_sq, Real.tan_eq_sin_div_cos, div_pow]
      field_simp [hD.ne', hcos_pos.ne', hden1.ne', hden2.ne']
      rw [hD_sq, show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.cos_sq_add_sin_sq θ]]
      ring
    simpa [Real.tan_zero, Real.arctan_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  have hlim_lhs : Tendsto (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..b, p / (p ^ 2 + α ^ 2 * Real.cos θ ^ 2))
      (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2), p / (p ^ 2 + α ^ 2 * Real.cos θ ^ 2))) :=
    ((intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0).tendsto
      (Real.pi / 2)).mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun b : ℝ ↦ D⁻¹ * Real.arctan ((p / D) * Real.tan b))
      (𝓝[<] (Real.pi / 2)) (𝓝 ((Real.pi / 2) / D)) := by
    have harctan := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_tan_nhdsLT_pi_div_two.const_mul_atTop (div_pos hp hD))
    simpa [div_eq_inv_mul] using harctan.const_mul D⁻¹
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with b hb; exact (hftc b hb).symm))

/-- Table 1 Row 35 (Laplace column): real Laplace transform of $t \mapsto J_0(\alpha t)$ for
$s > 0$ and $\alpha \in \mathbb{R}$. -/
theorem realLaplaceTransform_besselJ_zero {s : ℝ} (hs : 0 < s) (α : ℝ) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.besselJ 0 (α * t)) s =
      (√(s ^ 2 + α ^ 2))⁻¹ := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hbessel : ∀ t : ℝ, Real.besselJ 0 (α * t) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (α * t * Real.cos θ) := fun t ↦ by
    have h := congrArg Complex.re (Real.integral_exp_I_mul_cos_sub (α * t) 0)
    have hcont : Continuous
        (fun θ : ℝ ↦ Complex.exp (Complex.I * ((α * t : ℝ) : ℂ) * (Real.cos (θ - 0) : ℂ))) := by
      fun_prop
    have hre := Complex.reCLM.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    simp only [Complex.reCLM_apply] at hre
    rw [← hre] at h
    have hcos_eq : (fun θ : ℝ ↦
        (Complex.exp (Complex.I * ((α * t : ℝ) : ℂ) * (Real.cos (θ - 0) : ℂ))).re) =
        fun θ : ℝ ↦ Real.cos (α * t * Real.cos θ) := funext fun θ ↦ by
      rw [show Complex.I * ((α * t : ℝ) : ℂ) * (Real.cos (θ - 0) : ℂ) =
          (((α * t * Real.cos θ : ℝ) : ℂ) * Complex.I) by
        simp only [sub_zero, Complex.ofReal_mul]; ring, Complex.exp_ofReal_mul_I_re]
    rw [hcos_eq, show (2 * (Real.pi : ℂ) * (Real.besselJ 0 (α * t) : ℂ)).re =
      2 * Real.pi * Real.besselJ 0 (α * t) by norm_cast] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  have hrew : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.besselJ 0 (α * t) =
      (2 * Real.pi)⁻¹ * ∫ t in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-s * t) * Real.cos (α * t * Real.cos θ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hbessel t, ← mul_assoc, mul_comm (Real.exp (-s * t)), mul_assoc,
      ← intervalIntegral.integral_const_mul]
  rw [hrew]
  let F : ℝ → ℝ → ℝ := fun θ t ↦ Real.exp (-s * t) * Real.cos (α * t * Real.cos θ)
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc 0 (2 * Real.pi))).prod (volume.restrict (Ioi 0))) := by
    refine integrable_uncurry_of_continuousOn (by positivity) (C := 1) (by fun_prop)
      (integrableOn_exp_neg_mul_Ioi' hs) fun θ _ t _ ↦ ?_
    simp only [F, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  rw [← MeasureTheory.intervalIntegral_integral_swap hF_int]
  let g : ℝ → ℝ := fun θ ↦ s / (s ^ 2 + α ^ 2 * Real.cos θ ^ 2)
  have hinner : ∫ θ in (0 : ℝ)..(2 * Real.pi), (∫ t in Ioi (0 : ℝ), F θ t) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [show (fun t : ℝ ↦ F θ t) = fun t : ℝ ↦ Real.exp (-s * t) * Real.cos ((α * Real.cos θ) * t)
        from funext fun t ↦ by simp only [F]; ring_nf,
      integral_exp_neg_mul_cos_Ioi hs (α * Real.cos θ)]
    simp only [g, mul_pow]
  have hg_cont : Continuous g :=
    continuous_const.div
      (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2)))
      (fun _ ↦ by positivity)
  have hhalf : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 Real.pi) (hg_cont.intervalIntegrable Real.pi (2 * Real.pi))]
    have h := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)
    rw [show (fun θ : ℝ ↦ g (θ + Real.pi)) = g from funext fun θ ↦ by simp [g, Real.cos_add_pi],
      zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at h
    linarith
  have hquarter : ∫ θ in (0 : ℝ)..Real.pi, g θ = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (Real.pi / 2))
      (hg_cont.intervalIntegrable (Real.pi / 2) Real.pi)]
    have h := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
    rw [show (fun θ : ℝ ↦ g (Real.pi - θ)) = g from funext fun θ ↦ by simp [g, Real.cos_pi_sub],
      sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
    linarith
  rw [hinner, hhalf, hquarter, integral_div_sq_add_mul_cos_sq_zero_pi_div_two hs α]
  field_simp [Real.pi_pos.ne']

/-- Table 1 Row 35 (Shehu column): Shehu transform of $t \mapsto J_0(\alpha t)$ for
$s > 0$, $u > 0$, and $\alpha \in \mathbb{R}$. -/
theorem shehuTransform_besselJ_zero {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    shehuTransform (fun t : ℝ ↦ Real.besselJ 0 (α * t)) s u = u / √(s ^ 2 + α ^ 2 * u ^ 2) := by
  rw [shehuTransform_def, realLaplaceTransform_besselJ_zero (div_pos hs hu) α,
    show √((s / u) ^ 2 + α ^ 2) = √(s ^ 2 + α ^ 2 * u ^ 2) / u by
      rw [show (s / u) ^ 2 + α ^ 2 = (s ^ 2 + α ^ 2 * u ^ 2) / u ^ 2 by field_simp [hu.ne'],
        Real.sqrt_div (by positivity), Real.sqrt_sq hu.le], inv_div]

/-- Table 1 Row 35 (natural column): natural transform of $t \mapsto J_0(\alpha t)$ for
$s > 0$, $u > 0$, and $\alpha \in \mathbb{R}$. -/
theorem naturalTransform_besselJ_zero {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    naturalTransform (fun t : ℝ ↦ Real.besselJ 0 (α * t)) s u = (√(s ^ 2 + α ^ 2 * u ^ 2))⁻¹ := by
  rw [naturalTransform_eq_inv_mul_shehuTransform, shehuTransform_besselJ_zero hs hu α]
  field_simp [hu.ne']

/-- Table 1 Row 35 (Sumudu column): Sumudu transform of $t \mapsto J_0(\alpha t)$ for
$u > 0$ and $\alpha \in \mathbb{R}$. -/
theorem sumuduTransform_besselJ_zero {u : ℝ} (hu : 0 < u) (α : ℝ) :
    sumuduTransform (fun t : ℝ ↦ Real.besselJ 0 (α * t)) u = (√(1 + α ^ 2 * u ^ 2))⁻¹ := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform, shehuTransform_besselJ_zero zero_lt_one hu α]
  simp only [one_pow]; field_simp [hu.ne']

end Papers.arxiv_1904_11370

end

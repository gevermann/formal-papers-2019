module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Danumjaya, K. Balaje, "Discontinuous
   Galerkin Finite Element Methods for 1D Rosenau Equation", arXiv:1911.12795v1,
   https://arxiv.org/abs/1911.12795v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.BrokenSobolev

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Time-Derivative Calculus and Sobolev Trajectory Bounds in `IntervalHs`

This module develops Bochner-calculus and `IntervalHs a b s` time-regularity estimates shared by
the semidiscrete (`Theorem 3.2`) and fully discrete (`Lemma 4.1`, `Theorem 4.2`) error analyses of
Danumjaya and Balaje (`arXiv:1911.12795v1`, Sections 3.2 and 4.2):

1. **Banach-space FTC from everywhere derivatives**: for `F : ℝ → E` into a complete normed space
   with `HasDerivAt F (F' τ) τ` on `[a, b]` and `‖F' τ‖ ≤ g τ` for an `IntervalIntegrable` scalar
   `g`, `F'` is automatically `IntervalIntegrable` and `∫ τ in a..b, F' τ = F b - F a` without
   separate measurability assumptions on `F'`.
2. **Monotone Slobodeckij cutoff approximation**: mapping `IntervalHs a b s` linearly into
   `Lp ℝ 2 ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)))` by cutting off the
   diagonal `{|x - y| < 1 / (m + 1)}`, whose `L²` norm squared increases monotonically to
   `slobodeckijEnergy1D (Int.fract s) a b`.
3. **Difference-quotient & 1D Sobolev embedding `W^{1,2}(0, T; H^s(a, b)) ↪ C([0, T]; H^s(a, b))`**:
   - `intervalHsNormSq_add_le`: `‖u + v‖_{H^s}² ≤ 2 ‖u‖_{H^s}² + 2 ‖v‖_{H^s}²`,
   - `intervalHs_diff_normSq_le`: `‖u(t) - u(r)‖_{H^s}² ≤ (t - r) ∫_r^t ‖u_t(τ)‖_{H^s}² dτ`,
   - `intervalHsNormSq_eval_le_integral`:
     `‖u(t)‖_{H^s}² ≤ (2 / T + 2 * T) ∫_0^T (‖u(τ)‖_{H^s}² + ‖u_t(τ)‖_{H^s}²) dτ`.
4. **Backward Euler remainder identity and `H^s` truncation bound (Lemma 4.1)**:
   - `sub_smul_sub_eq_integral_mul`: `Δt • (u'(d) - Δt⁻¹ • (u d - u c)) = ∫_c^d (s - c) • u''(s)`,
   - `backwardEuler_truncation_normSq_le` and `backwardEuler_truncation_intervalHs_le`.

## Main declarations

* `intervalIntegrable_of_hasDerivAt_bound`, `norm_sub_sq_le_of_hasDerivAt`
* `intervalHsNormSq_add_le`, `intervalHs_diff_normSq_le`, `intervalHsNormSq_eval_le_integral`
* `sub_smul_sub_eq_integral_mul`, `backwardEuler_truncation_normSq_le`
* `backwardEuler_truncation_intervalHs_le`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`):
  - Theorem 3.2 (lines 624–725): `intervalHs_diff_normSq_le`, `intervalHsNormSq_eval_le_integral`.
  - Lemma 4.1 (lines 839–852): `sub_smul_sub_eq_integral_mul`,
    `backwardEuler_truncation_normSq_le`, `backwardEuler_truncation_intervalHs_le`.

-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Set
open scoped ENNReal NNReal Topology

/-! ### 1. Banach-Space FTC and Cauchy--Schwarz Integral Bounds -/

/-- If `F : ℝ → E` (with `CompleteSpace E`) satisfies `HasDerivAt F (F' τ) τ` on `[a, b]` (`a ≤ b`)
and `‖F' τ‖ ≤ g τ` on `[a, b]` for an `IntervalIntegrable` scalar `g`, then `F'` is automatically
`IntervalIntegrable` on `a..b` and `∫ τ in a..b, F' τ = F b - F a`. -/
theorem intervalIntegrable_of_hasDerivAt_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {F F' : ℝ → E}
    (hderiv : ∀ τ ∈ Icc a b, HasDerivAt F (F' τ) τ) {g : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume a b) (hg_bd : ∀ τ ∈ Icc a b, ‖F' τ‖ ≤ g τ) :
    IntervalIntegrable F' volume a b ∧ ∫ τ in a..b, F' τ = F b - F a := by
  have hcont : ContinuousOn F (Icc a b) :=
    fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt
  let F_ext : ℝ → E := fun τ ↦ F (projIcc a b hab τ)
  have hF_ext_cont : Continuous F_ext :=
    (continuousOn_iff_continuous_domRestrict.mp hcont).comp continuous_projIcc
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let G : ℕ → ℝ → E := fun n τ ↦ ((n : ℝ) + 1) • (F_ext (τ + δ n) - F_ext τ)
  have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (G n) (volume.restrict (Ioc a b)) := fun n ↦
    ((hF_ext_cont.comp (continuous_id.add continuous_const)).sub
      hF_ext_cont).const_smul ((n : ℝ) + 1) |>.aestronglyMeasurable
  have hae_lim : ∀ᵐ τ ∂volume.restrict (Ioc a b),
      Tendsto (fun n ↦ G n τ) atTop (𝓝 (F' τ)) := by
    have hae_Ioo : ∀ᵐ τ ∂volume.restrict (Ioc a b), τ ∈ Ioo a b := by
      have heq : (Ioc a b : Set ℝ) =ᵐ[volume] Ioo a b := Ioo_ae_eq_Ioc.symm
      have hmem : ∀ᵐ τ ∂volume.restrict (Ioo a b), τ ∈ Ioo a b :=
        ae_restrict_mem measurableSet_Ioo
      rwa [← Measure.restrict_congr_set heq] at hmem
    filter_upwards [hae_Ioo] with τ hτ
    have hτ_cc : τ ∈ Icc a b := Ioo_subset_Icc_self hτ
    have hslope := hasDerivAt_iff_tendsto_slope.mp (hderiv τ hτ_cc)
    have hδ_lim : Tendsto (fun n : ℕ ↦ τ + δ n) atTop (𝓝[≠] τ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto δ atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add h0
      · exact Eventually.of_forall fun n ↦
          ne_of_gt (lt_add_of_pos_right τ (by dsimp [δ]; positivity))
    have hcomp := hslope.comp hδ_lim
    have hev : ∀ᶠ n : ℕ in atTop, τ + δ n ∈ Icc a b := by
      have hlt : ∀ᶠ n : ℕ in atTop, δ n < b - τ :=
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually
          (eventually_lt_nhds (sub_pos.mpr hτ.2))
      filter_upwards [hlt] with n hn
      exact ⟨by linarith [hτ.1, show (0 : ℝ) < δ n from by dsimp [δ]; positivity], by linarith⟩
    refine hcomp.congr' ?_
    filter_upwards [hev] with n hn
    have hn' : τ + ((n : ℝ) + 1)⁻¹ ∈ Icc a b := by simpa [δ, one_div] using hn
    dsimp only [Function.comp_apply, G, F_ext, δ]
    rw [slope_def_module, add_sub_cancel_left, one_div, inv_inv,
      projIcc_of_mem hab hn', projIcc_of_mem hab hτ_cc]
  have hF'_meas : AEStronglyMeasurable F' (volume.restrict (Ioc a b)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hG_meas hae_lim
  have hg_ioc : IntegrableOn g (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg_int
  have hF'_int : IntervalIntegrable F' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine hg_ioc.mono' hF'_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hg_bd τ (Ioc_subset_Icc_self hτ)
  exact ⟨hF'_int, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
    (fun τ hτ ↦ hderiv τ (Ioo_subset_Icc_self hτ)) hF'_int⟩

private lemma intervalIntegral_sqrt_sq_le {c d : ℝ} (hcd : c ≤ d) {h : ℝ → ℝ}
    (hh_nn : ∀ τ ∈ Icc c d, 0 ≤ h τ) (hh_int : IntervalIntegrable h volume c d) :
    (∫ τ in c..d, Real.sqrt (h τ)) ^ 2 ≤ (d - c) * ∫ τ in c..d, h τ := by
  have hh_ioc0 : IntegrableOn h (Ioc c d) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mp hh_int
  have hsqrt_meas : AEStronglyMeasurable (fun τ ↦ Real.sqrt (max 0 (h τ)))
      (volume.restrict (Ioc c d)) :=
    (Real.continuous_sqrt.comp (continuous_const.max continuous_id)).comp_aestronglyMeasurable
      hh_ioc0.aestronglyMeasurable
  have hmem : MemLp (fun τ ↦ Real.sqrt (max 0 (h τ))) 2 (volume.restrict (Ioc c d)) := by
    have hh_ioc : IntegrableOn (fun τ ↦ max 0 (h τ)) (Ioc c d) volume :=
      hh_ioc0.norm.mono' ((continuous_const.max continuous_id).comp_aestronglyMeasurable
        hh_ioc0.aestronglyMeasurable) (ae_of_all _ fun τ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), Real.norm_eq_abs]
          exact max_le (abs_nonneg _) (le_abs_self _))
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num)
      ENNReal.ofNat_ne_top hsqrt_meas]
    have hfin := hh_ioc.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    refine lt_of_le_of_lt (lintegral_mono fun τ ↦ ?_) hfin
    rw [ENNReal.toReal_ofNat]
    have hnn : 0 ≤ max 0 (h τ) := le_max_left _ _
    rw [show ‖Real.sqrt (max 0 (h τ))‖ₑ ^ (2 : ℝ) = ‖Real.sqrt (max 0 (h τ))‖ₑ ^ 2 by norm_cast,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hnn,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
  let gLp : Lp ℝ 2 (volume.restrict (Ioc c d)) :=
    hmem.toLp (fun τ ↦ Real.sqrt (max 0 (h τ)))
  have hfin : IsFiniteMeasure (volume.restrict (Ioc c d)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hcs := Lp.integral_norm_le_mul_norm gLp
  have hvol : ((volume.restrict (Ioc c d)) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      Real.sqrt (d - c) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofNat,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd),
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hae_g : (gLp : ℝ → ℝ) =ᵐ[volume.restrict (Ioc c d)] fun τ ↦ Real.sqrt (h τ) := by
    filter_upwards [hmem.coeFn_toLp, ae_restrict_mem measurableSet_Ioc] with τ hτ hmemI
    rw [hτ, max_eq_right (hh_nn τ (Ioc_subset_Icc_self hmemI))]
  have hL : ∫ τ in Ioc c d, ‖gLp τ‖ = ∫ τ in c..d, Real.sqrt (h τ) := by
    rw [intervalIntegral.integral_of_le hcd]
    refine integral_congr_ae (hae_g.mono fun τ hτ ↦ ?_)
    dsimp only
    rw [hτ, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hR : ‖gLp‖ = Real.sqrt (∫ τ in c..d, h τ) := by
    rw [← Real.sqrt_sq (norm_nonneg gLp), ← Lp.integral_norm_sq_eq_norm_sq gLp,
      intervalIntegral.integral_of_le hcd]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae_g, ae_restrict_mem measurableSet_Ioc] with τ hτ hmemI
    rw [hτ, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hh_nn τ (Ioc_subset_Icc_self hmemI))]
  rw [hL, hvol, hR] at hcs
  have hnn : 0 ≤ ∫ τ in c..d, Real.sqrt (h τ) :=
    intervalIntegral.integral_nonneg hcd fun _ _ ↦ Real.sqrt_nonneg _
  have hsq := pow_le_pow_left₀ hnn hcs 2
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hcd),
    Real.sq_sqrt (intervalIntegral.integral_nonneg hcd fun τ hτ ↦ hh_nn τ hτ)] at hsq
  exact hsq

/-- Integral Cauchy--Schwarz bound in a complete normed space: for `r ≤ t` in `[a, b]`, if
`HasDerivAt F (F' τ) τ` on `[a, b]` and `‖F' τ‖ ^ 2 ≤ h_sq τ` on `[a, b]` for an
`IntervalIntegrable` nonnegative `h_sq`, then `‖F t - F r‖ ^ 2 ≤ (t - r) * ∫ τ in r..t, h_sq τ`. -/
theorem norm_sub_sq_le_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} {F F' : ℝ → E}
    (hderiv : ∀ τ ∈ Icc a b, HasDerivAt F (F' τ) τ) {h_sq : ℝ → ℝ}
    (h_sq_nn : ∀ τ ∈ Icc a b, 0 ≤ h_sq τ) (h_sq_bd : ∀ τ ∈ Icc a b, ‖F' τ‖ ^ 2 ≤ h_sq τ)
    (h_sq_int : IntervalIntegrable h_sq volume a b)
    {r t : ℝ} (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    ‖F t - F r‖ ^ 2 ≤ (t - r) * ∫ τ in r..t, h_sq τ := by
  have hsub : Icc r t ⊆ Icc a b := fun τ hτ ↦ ⟨hr.1.trans hτ.1, hτ.2.trans ht.2⟩
  have h_sq_sub : IntervalIntegrable h_sq volume r t :=
    h_sq_int.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hr)) (mem_uIcc.mpr (Or.inl ht)))
  let g : ℝ → ℝ := fun τ ↦ 1 + ‖h_sq τ‖
  have hg_int : IntervalIntegrable g volume r t := intervalIntegrable_const.add h_sq_sub.norm
  have hg_bd : ∀ τ ∈ Icc r t, ‖F' τ‖ ≤ g τ := fun τ hτ ↦ by
    have h2 : ‖F' τ‖ ≤ 1 + ‖F' τ‖ ^ 2 := by nlinarith [sq_nonneg (‖F' τ‖ - 1 / 2)]
    have h3 : ‖F' τ‖ ^ 2 ≤ |h_sq τ| := (h_sq_bd τ (hsub hτ)).trans (le_abs_self _)
    dsimp [g]; linarith
  obtain ⟨hF'_int, hF'_ftc⟩ :=
    intervalIntegrable_of_hasDerivAt_bound hrt (fun τ hτ ↦ hderiv τ (hsub hτ)) hg_int hg_bd
  have hnorm_le : ‖F t - F r‖ ≤ ∫ τ in r..t, Real.sqrt (h_sq τ) := by
    rw [← hF'_ftc]
    have h1 := intervalIntegral.norm_integral_le_integral_norm hrt (f := F') (μ := volume)
    have hsqrt_int : IntervalIntegrable (fun τ ↦ Real.sqrt (h_sq τ)) volume r t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrt]
      have h_sq_ioc : IntegrableOn h_sq (Ioc r t) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hrt).mp h_sq_sub
      have hsq_g : IntegrableOn (fun τ ↦ Real.sqrt (max 0 (h_sq τ))) (Ioc r t) volume := by
        have hsqrt_cont : Continuous (fun y : ℝ ↦ Real.sqrt (max 0 y)) :=
          Real.continuous_sqrt.comp (continuous_const.max continuous_id)
        refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrt).mp hg_int).mono'
          (hsqrt_cont.comp_aestronglyMeasurable h_sq_ioc.aestronglyMeasurable) ?_
        filter_upwards with τ
        have hnn : 0 ≤ max 0 (h_sq τ) := le_max_left _ _
        have h1' : Real.sqrt (max 0 (h_sq τ)) ≤ 1 + max 0 (h_sq τ) := by
          nlinarith [Real.sq_sqrt hnn, sq_nonneg (Real.sqrt (max 0 (h_sq τ)) - 1 / 2)]
        have h2' : max 0 (h_sq τ) ≤ |h_sq τ| := max_le (abs_nonneg _) (le_abs_self _)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        dsimp [g]; linarith
      refine hsq_g.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioc
      dsimp only; rw [max_eq_right (h_sq_nn τ (hsub (Ioc_subset_Icc_self hτ)))]
    refine h1.trans (intervalIntegral.integral_mono_on hrt hF'_int.norm hsqrt_int fun τ hτ ↦ ?_)
    have hsq := Real.sqrt_le_sqrt (h_sq_bd τ (hsub hτ))
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsq
  have hcs := intervalIntegral_sqrt_sq_le hrt (fun τ hτ ↦ h_sq_nn τ (hsub hτ)) h_sq_sub
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

/-! ### 2. Monotone Slobodeckij Cutoff Operator and `IntervalHs` Trajectory Difference Bound -/

private noncomputable def slobodeckijCutoffWeight (σ : ℝ) (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  if 1 / ((m : ℝ) + 1) ≤ |p.1 - p.2| then |p.1 - p.2| ^ (-(1 / 2 + σ)) else 0

private lemma measurable_slobodeckijCutoffWeight (σ : ℝ) (m : ℕ) :
    Measurable (slobodeckijCutoffWeight σ m) := by
  refine Measurable.ite (measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))) ?_ measurable_const
  exact (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const _

private lemma abs_slobodeckijCutoffWeight_le {σ : ℝ} (hσ : 0 ≤ σ) (m : ℕ) (p : ℝ × ℝ) :
    |slobodeckijCutoffWeight σ m p| ≤ ((m : ℝ) + 1) ^ (1 / 2 + σ) := by
  dsimp [slobodeckijCutoffWeight]
  split_ifs with h
  · have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hr_pos : 0 < |p.1 - p.2| := hm_pos.trans_le h
    have hpow_pos : 0 ≤ |p.1 - p.2| ^ (-(1 / 2 + σ)) := Real.rpow_nonneg hr_pos.le _
    rw [abs_of_nonneg hpow_pos]
    have hle := Real.rpow_le_rpow_of_nonpos hm_pos h (by linarith : -(1 / 2 + σ) ≤ 0)
    have hid : (1 / ((m : ℝ) + 1)) ^ (-(1 / 2 + σ)) = ((m : ℝ) + 1) ^ (1 / 2 + σ) := by
      rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
    exact hle.trans_eq hid
  · rw [abs_zero]; positivity

private lemma memLp_slobodeckijCutoffFun {a b σ : ℝ} (hσ : 0 ≤ σ) (m : ℕ)
    (v : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    MemLp (fun p : ℝ × ℝ ↦ (v p.1 - v p.2) * slobodeckijCutoffWeight σ m p) 2
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) ∧
    ∫⁻ p : ℝ × ℝ, ‖(v p.1 - v p.2) * slobodeckijCutoffWeight σ m p‖ₑ ^ (2 : ℝ)
      ∂((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) ≤
      ENNReal.ofReal (4 * (((m : ℝ) + 1) ^ (1 / 2 + σ)) ^ 2 * max 0 (b - a) * ‖v‖ ^ 2) := by
  let μ := volume.restrict (Ioo a b)
  let μ2 := μ.prod μ
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hv_ae : AEStronglyMeasurable v μ := Lp.aestronglyMeasurable v
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (v p.1 - v p.2) * slobodeckijCutoffWeight σ m p) μ2 :=
    ((hv_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hv_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul
      (measurable_slobodeckijCutoffWeight σ m).aestronglyMeasurable
  set M := ((m : ℝ) + 1) ^ (1 / 2 + σ)
  have hv_int_sq : ∫⁻ t, ‖v t‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (‖v‖ ^ 2) := by
    have hint : Integrable (fun t ↦ ‖v t‖ ^ 2) μ :=
      (Lp.memLp v).integrable_sq.congr (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])
    rw [← Lp.integral_norm_sq_eq_norm_sq v,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun t ↦ ?_
    rw [show ‖v t‖ₑ ^ (2 : ℝ) = ‖v t‖ₑ ^ 2 by norm_cast, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), Real.norm_eq_abs, sq_abs]
  have hpt : ∀ p : ℝ × ℝ,
      ‖(v p.1 - v p.2) * slobodeckijCutoffWeight σ m p‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * M ^ 2) * (‖v p.1‖ₑ ^ (2 : ℝ) + ‖v p.2‖ₑ ^ (2 : ℝ)) := fun p ↦ by
    have h1 : ((v p.1 - v p.2) * slobodeckijCutoffWeight σ m p) ^ 2 ≤
        2 * M ^ 2 * (|v p.1| ^ 2 + |v p.2| ^ 2) := by
      have hw := abs_slobodeckijCutoffWeight_le hσ m p
      have hw2 : (slobodeckijCutoffWeight σ m p) ^ 2 ≤ M ^ 2 := by
        nlinarith [abs_le.mp hw, sq_abs (slobodeckijCutoffWeight σ m p)]
      have hv2 : (v p.1 - v p.2) ^ 2 ≤ 2 * (|v p.1| ^ 2 + |v p.2| ^ 2) := by
        simp only [sq_abs]; nlinarith [sq_nonneg (v p.1 + v p.2)]
      calc ((v p.1 - v p.2) * slobodeckijCutoffWeight σ m p) ^ 2
          = (v p.1 - v p.2) ^ 2 * (slobodeckijCutoffWeight σ m p) ^ 2 := by ring
        _ ≤ (2 * (|v p.1| ^ 2 + |v p.2| ^ 2)) * M ^ 2 :=
            mul_le_mul hv2 hw2 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have he := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow (abs_nonneg _),
      ← Real.eNorm_eq_ofReal_abs, ← Real.eNorm_eq_ofReal_abs] at he
    have hl : ‖(v p.1 - v p.2) * slobodeckijCutoffWeight σ m p‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (((v p.1 - v p.2) * slobodeckijCutoffWeight σ m p) ^ 2) := by
      rw [show ‖(v p.1 - v p.2) * slobodeckijCutoffWeight σ m p‖ₑ ^ (2 : ℝ) =
          ‖(v p.1 - v p.2) * slobodeckijCutoffWeight σ m p‖ₑ ^ 2 by norm_cast,
        Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hr1 : (‖v p.1‖ₑ ^ 2 : ℝ≥0∞) = ‖v p.1‖ₑ ^ (2 : ℝ) := by norm_cast
    have hr2 : (‖v p.2‖ₑ ^ 2 : ℝ≥0∞) = ‖v p.2‖ₑ ^ (2 : ℝ) := by norm_cast
    rw [hl, ← hr1, ← hr2]
    exact he
  have hm1 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖v p.1‖ₑ ^ (2 : ℝ)) μ2 :=
    (hv_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).eNorm.pow_const _
  have hm2 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖v p.2‖ₑ ^ (2 : ℝ)) μ2 :=
    (hv_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).eNorm.pow_const _
  have hvol_eq : ENNReal.ofReal (b - a) = ENNReal.ofReal (max 0 (b - a)) := by
    rcases le_total 0 (b - a) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  have hint1 : ∫⁻ p : ℝ × ℝ, ‖v p.1‖ₑ ^ (2 : ℝ) ∂μ2 =
      ENNReal.ofReal (max 0 (b - a) * ‖v‖ ^ 2) := by
    rw [lintegral_prod _ hm1]
    simp_rw [lintegral_const]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, hvol_eq,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hv_int_sq, mul_comm,
      ← ENNReal.ofReal_mul (le_max_left 0 (b - a))]
  have hint2 : ∫⁻ p : ℝ × ℝ, ‖v p.2‖ₑ ^ (2 : ℝ) ∂μ2 =
      ENNReal.ofReal (max 0 (b - a) * ‖v‖ ^ 2) := by
    rw [lintegral_prod _ hm2]
    dsimp only
    simp_rw [hv_int_sq]
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, hvol_eq, mul_comm,
      ← ENNReal.ofReal_mul (le_max_left 0 (b - a))]
  have hbound : ∫⁻ p : ℝ × ℝ, ‖(v p.1 - v p.2) * slobodeckijCutoffWeight σ m p‖ₑ ^ (2 : ℝ) ∂μ2 ≤
      ENNReal.ofReal (4 * M ^ 2 * max 0 (b - a) * ‖v‖ ^ 2) := by
    refine (lintegral_mono hpt).trans ?_
    exact (calc
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (2 * M ^ 2) * (‖v p.1‖ₑ ^ (2 : ℝ) + ‖v p.2‖ₑ ^ (2 : ℝ)) ∂μ2
        = ENNReal.ofReal (2 * M ^ 2) * (2 * ENNReal.ofReal (max 0 (b - a) * ‖v‖ ^ 2)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hm1, hint1,
              hint2, ← two_mul]
      _ = ENNReal.ofReal (2 * M ^ 2) *
            (ENNReal.ofReal 2 * ENNReal.ofReal (max 0 (b - a) * ‖v‖ ^ 2)) := by
            congr 2; norm_num
      _ = ENNReal.ofReal (4 * M ^ 2 * max 0 (b - a) * ‖v‖ ^ 2) := by
            rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring).le
  have hmem : MemLp (fun p : ℝ × ℝ ↦ (v p.1 - v p.2) * slobodeckijCutoffWeight σ m p) 2 μ2 := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
      hmeas, ENNReal.toReal_ofNat]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  exact ⟨hmem, hbound⟩

private noncomputable def slobodeckijCutoffCLM (a b σ : ℝ) (hσ : 0 ≤ σ) (m : ℕ) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ]
      Lp ℝ 2 ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) :=
  let μ := volume.restrict (Ioo a b)
  let μ2 := μ.prod μ
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ2 :=
    { toFun := fun v ↦
        (memLp_slobodeckijCutoffFun hσ m v).1.toLp
          (fun p : ℝ × ℝ ↦ (v p.1 - v p.2) * slobodeckijCutoffWeight σ m p)
      map_add' := fun v w ↦ by
        apply Lp.ext
        have h1 := (memLp_slobodeckijCutoffFun hσ m (v + w)).1.coeFn_toLp
        have h2 := (memLp_slobodeckijCutoffFun hσ m v).1.coeFn_toLp
        have h3 := (memLp_slobodeckijCutoffFun hσ m w).1.coeFn_toLp
        have hsum := Lp.coeFn_add
          ((memLp_slobodeckijCutoffFun hσ m v).1.toLp _)
          ((memLp_slobodeckijCutoffFun hσ m w).1.toLp _)
        have hvw1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually
          (Lp.coeFn_add v w)
        have hvw2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually
          (Lp.coeFn_add v w)
        filter_upwards [h1, h2, h3, hsum, hvw1, hvw2] with p hp1 hp2 hp3 hps hpv1 hpv2
        rw [hp1, hps, Pi.add_apply, hp2, hp3, hpv1, hpv2, Pi.add_apply, Pi.add_apply]
        ring
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply]
        apply Lp.ext
        have h1 := (memLp_slobodeckijCutoffFun hσ m (c • v)).1.coeFn_toLp
        have h2 := (memLp_slobodeckijCutoffFun hσ m v).1.coeFn_toLp
        have hsm := Lp.coeFn_smul c ((memLp_slobodeckijCutoffFun hσ m v).1.toLp _)
        have hcv1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually
          (Lp.coeFn_smul c v)
        have hcv2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually
          (Lp.coeFn_smul c v)
        filter_upwards [h1, h2, hsm, hcv1, hcv2] with p hp1 hp2 hps hpc1 hpc2
        rw [hp1, hps, Pi.smul_apply, smul_eq_mul, hp2, hpc1, hpc2, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
        ring }
  L.mkContinuous (Real.sqrt (4 * (((m : ℝ) + 1) ^ (1 / 2 + σ)) ^ 2 * max 0 (b - a))) fun v ↦ by
    have hbd := (memLp_slobodeckijCutoffFun hσ m v).2
    have hmem := (memLp_slobodeckijCutoffFun hσ m v).1
    have hle_norm : ‖L v‖ ^ 2 ≤
        4 * (((m : ℝ) + 1) ^ (1 / 2 + σ)) ^ 2 * max 0 (b - a) * ‖v‖ ^ 2 := by
      have hfin : IsFiniteMeasure μ2 := by
        have : IsFiniteMeasure μ :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        infer_instance
      have hint_eq : ENNReal.ofReal (‖L v‖ ^ 2) =
          ∫⁻ p : ℝ × ℝ, ‖(v p.1 - v p.2) * slobodeckijCutoffWeight σ m p‖ₑ ^ (2 : ℝ) ∂μ2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq (L v),
          ofReal_integral_eq_lintegral_ofReal
            ((Lp.memLp (L v)).integrable_sq.congr (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs]))
            (ae_of_all _ fun _ ↦ sq_nonneg _)]
        refine lintegral_congr_ae ?_
        filter_upwards [hmem.coeFn_toLp] with p hp
        change ENNReal.ofReal (‖(hmem.toLp _) p‖ ^ 2) = _
        rw [hp, show ‖(v p.1 - v p.2) * slobodeckijCutoffWeight σ m p‖ₑ ^ (2 : ℝ) =
            ‖(v p.1 - v p.2) * slobodeckijCutoffWeight σ m p‖ₑ ^ 2 by norm_cast,
          Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), Real.norm_eq_abs,
          sq_abs]
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), hint_eq]
      exact hbd
    have hrt := Real.sqrt_le_sqrt hle_norm
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _)] at hrt
    exact hrt

private lemma slobodeckijEnergy1D_eq_iSup_cutoff {a b σ : ℝ} (hσ : 0 ≤ σ)
    (v : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    FiniteElement.slobodeckijEnergy1D σ a b v =
      ⨆ m : ℕ, ENNReal.ofReal (‖slobodeckijCutoffCLM a b σ hσ m v‖ ^ 2) := by
  let μ := volume.restrict (Ioo a b)
  let μ2 := μ.prod μ
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ‖v p.1 - v p.2‖ₑ ^ 2 / ENNReal.ofReal (|p.1 - p.2| ^ (1 + 2 * σ))
  let S : ℕ → Set (ℝ × ℝ) := fun m ↦ {p : ℝ × ℝ | 1 / ((m : ℝ) + 1) ≤ |p.1 - p.2|}
  have hS_meas : ∀ m : ℕ, MeasurableSet (S m) := fun _ ↦ measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
  have hv_ae : AEMeasurable v μ := (Lp.aestronglyMeasurable v).aemeasurable
  have hK_ae : AEMeasurable K μ2 :=
    ((hv_ae.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))).sub
      (hv_ae.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)))).eNorm.pow_const 2 |>.div
      (((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const
        _).ennreal_ofReal.aemeasurable)
  have hterm : ∀ m : ℕ, ENNReal.ofReal (‖slobodeckijCutoffCLM a b σ hσ m v‖ ^ 2) =
      ∫⁻ p : ℝ × ℝ, (S m).indicator K p ∂μ2 := fun m ↦ by
    have hmem := (memLp_slobodeckijCutoffFun hσ m v).1
    rw [← Lp.integral_norm_sq_eq_norm_sq (slobodeckijCutoffCLM a b σ hσ m v),
      ofReal_integral_eq_lintegral_ofReal
        ((Lp.memLp (slobodeckijCutoffCLM a b σ hσ m v)).integrable_sq.congr
          (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs]))
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with p hp
    change ENNReal.ofReal (‖(hmem.toLp _) p‖ ^ 2) = (S m).indicator K p
    rw [hp]
    by_cases h : p ∈ S m
    · rw [Set.indicator_of_mem h]
      dsimp only [K, slobodeckijCutoffWeight]
      have h' : 1 / ((m : ℝ) + 1) ≤ |p.1 - p.2| := h
      simp only [h', ↓reduceIte]
      have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hr_pos : 0 < |p.1 - p.2| := hm_pos.trans_le h
      have hsq : ((v p.1 - v p.2) * |p.1 - p.2| ^ (-(1 / 2 + σ))) ^ 2 =
          |v p.1 - v p.2| ^ 2 * (|p.1 - p.2| ^ (1 + 2 * σ))⁻¹ := by
        have hpow : (|p.1 - p.2| ^ (-(1 / 2 + σ))) ^ 2 = (|p.1 - p.2| ^ (1 + 2 * σ))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, ← Real.rpow_neg hr_pos.le]
          congr 1; ring
        rw [mul_pow, sq_abs, hpow]
      rw [Real.norm_eq_abs, sq_abs, hsq,
        ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr_pos _),
        mul_comm (ENNReal.ofReal (|v p.1 - v p.2| ^ 2)), ← ENNReal.div_eq_inv_mul,
        ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
    · rw [Set.indicator_of_notMem h]
      dsimp only [slobodeckijCutoffWeight]
      have h' : ¬ 1 / ((m : ℝ) + 1) ≤ |p.1 - p.2| := h
      simp only [h', ↓reduceIte, mul_zero, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
  have hmono : Monotone (fun m (p : ℝ × ℝ) ↦ (S m).indicator K p) := fun m n hmn p ↦ by
    by_cases hm : p ∈ S m
    · have hn : p ∈ S n := by
        dsimp [S] at hm ⊢
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        exact h1.trans hm
      dsimp only; rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
    · dsimp only; rw [Set.indicator_of_notMem hm]; positivity
  have hsup_pt : ∀ p : ℝ × ℝ, (⨆ m : ℕ, (S m).indicator K p) = K p := fun p ↦ by
    by_cases hne : p.1 = p.2
    · have hK0 : K p = 0 := by simp [K, hne]
      rw [hK0]
      refine le_antisymm (iSup_le fun m ↦ ?_) (by positivity)
      have hnot : p ∉ S m := by
        dsimp [S]; rw [hne, sub_self, abs_zero]; push Not; positivity
      rw [Set.indicator_of_notMem hnot]
    · have hr_pos : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr_pos
      have hp : p ∈ S m := by dsimp [S]; exact hm.le
      refine le_antisymm (iSup_le fun n ↦ Set.indicator_le_self _ _ _) ?_
      exact (Set.indicator_of_mem (s := S m) (f := K) hp).symm.trans_le
        (le_iSup (fun n ↦ (S n).indicator K p) m)
  simp_rw [hterm]
  rw [← lintegral_iSup' (fun m ↦ hK_ae.indicator (hS_meas m))
    (ae_of_all _ fun p ↦ fun _ _ hmn ↦ hmono hmn p)]
  simp_rw [hsup_pt]
  exact (lintegral_prod K hK_ae).symm

/-- Quadratic triangle inequality for `intervalHsNormSq`. -/
theorem intervalHsNormSq_add_le {a b s : ℝ} (u v : IntervalHs a b s) :
    intervalHsNormSq (u + v) ≤ 2 * intervalHsNormSq u + 2 * intervalHsNormSq v := by
  rw [intervalHsNormSq_def, intervalHsNormSq_def, intervalHsNormSq_def]
  have hwkp : ‖(u + v).1‖ ^ 2 ≤ 2 * ‖u.1‖ ^ 2 + 2 * ‖v.1‖ ^ 2 := by
    rw [AddMemClass.coe_add]
    have h1 : ‖u.1 + v.1‖ ≤ ‖u.1‖ + ‖v.1‖ := norm_add_le _ _
    nlinarith [norm_nonneg (u.1 + v.1), norm_nonneg u.1, norm_nonneg v.1,
      sq_nonneg (‖u.1‖ - ‖v.1‖)]
  by_cases h0 : Int.fract s = 0
  · simp only [h0, ↓reduceIte, add_zero]; linarith
  · simp only [h0, ↓reduceIte]
    have hu_fin : FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
        (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1) < ⊤ :=
      (mem_intervalHsSubmodule_iff.mp u.2).resolve_left h0
    have hv_fin : FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
        (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ v.1) < ⊤ :=
      (mem_intervalHsSubmodule_iff.mp v.2).resolve_left h0
    have hsl : FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
        (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u + v).1) ≤
        2 * FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1) +
        2 * FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ v.1) := by
      rw [AddMemClass.coe_add, map_add,
        slobodeckijEnergy1D_eq_iSup_cutoff (Int.fract_nonneg s)]
      refine iSup_le fun m ↦ ?_
      set Tm := slobodeckijCutoffCLM a b (Int.fract s) (Int.fract_nonneg s) m
      have htri : ‖Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1 +
          wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ v.1)‖ ^ 2 ≤
          2 * ‖Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)‖ ^ 2 +
          2 * ‖Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ v.1)‖ ^ 2 := by
        rw [map_add]
        have h1 := norm_add_le (Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1))
          (Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ v.1))
        nlinarith [norm_nonneg (Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1) +
            Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ v.1)),
          norm_nonneg (Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)),
          norm_nonneg (Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ v.1)),
          sq_nonneg (‖Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)‖ -
            ‖Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ v.1)‖)]
      have hof := ENNReal.ofReal_le_ofReal htri
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at hof
      have hu_le : ENNReal.ofReal (‖Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)‖ ^ 2) ≤
          FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
            (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1) := by
        rw [slobodeckijEnergy1D_eq_iSup_cutoff (Int.fract_nonneg s)]
        exact le_iSup (fun n ↦ ENNReal.ofReal
          (‖slobodeckijCutoffCLM a b (Int.fract s) (Int.fract_nonneg s) n
            (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)‖ ^ 2)) m
      have hv_le : ENNReal.ofReal (‖Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ v.1)‖ ^ 2) ≤
          FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
            (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ v.1) := by
        rw [slobodeckijEnergy1D_eq_iSup_cutoff (Int.fract_nonneg s)]
        exact le_iSup (fun n ↦ ENNReal.ofReal
          (‖slobodeckijCutoffCLM a b (Int.fract s) (Int.fract_nonneg s) n
            (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ v.1)‖ ^ 2)) m
      exact hof.trans (by gcongr)
    have hto : (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
        (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u + v).1)).toReal ≤
        2 * (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)).toReal +
        2 * (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ v.1)).toReal := by
      have hne1 : 2 * FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofNat_ne_top hu_fin.ne
      have hne2 : 2 * FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ v.1) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofNat_ne_top hv_fin.ne
      have hle_to := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hsl
      rwa [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofNat] at hle_to
    linarith

/-- Evenness of `intervalHsNormSq` under negation: `intervalHsNormSq (-u) = intervalHsNormSq u`. -/
@[simp] theorem intervalHsNormSq_neg {a b s : ℝ} (u : IntervalHs a b s) :
    intervalHsNormSq (-u) = intervalHsNormSq u := by
  rw [intervalHsNormSq_def, intervalHsNormSq_def, NegMemClass.coe_neg, norm_neg]
  congr 1
  by_cases h0 : Int.fract s = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [map_neg,
      slobodeckijEnergy1D_eq_iSup_cutoff (Int.fract_nonneg s),
      slobodeckijEnergy1D_eq_iSup_cutoff (Int.fract_nonneg s)]
    congr 1
    exact iSup_congr fun m ↦ by rw [map_neg, norm_neg]

private lemma intervalIntegral_sum_range {n : ℕ} {f : ℕ → ℝ → ℝ} {c d : ℝ}
    (hf : ∀ j ∈ Finset.range n, IntervalIntegrable (f j) volume c d) :
    ∑ j ∈ Finset.range n, ∫ τ in c..d, f j τ =
      ∫ τ in c..d, ∑ j ∈ Finset.range n, f j τ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih fun j hj ↦ hf j (Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))]
    have hsum_int : IntervalIntegrable (fun τ ↦ ∑ j ∈ Finset.range m, f j τ) volume c d := by
      have hpi : (fun τ ↦ ∑ j ∈ Finset.range m, f j τ) = ∑ j ∈ Finset.range m, f j :=
        funext fun _ ↦ (Finset.sum_apply ..).symm
      rw [hpi]
      exact IntervalIntegrable.sum (Finset.range m) fun j hj ↦
        hf j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have hm_int : IntervalIntegrable (f m) volume c d :=
      hf m (Finset.mem_range.mpr (Nat.lt_succ_self m))
    rw [← intervalIntegral.integral_add hsum_int hm_int]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [Finset.sum_range_succ]

/-- Difference bound in `IntervalHs`: if `u, u_t : ℝ → IntervalHs a b s` satisfy
`Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ)) (𝓝[≠] τ) (𝓝 0)` on
`[0, T]` and `τ ↦ intervalHsNormSq (u_t τ)` is `IntervalIntegrable` on `0..T`, then for
`0 ≤ r ≤ t ≤ T`:
`intervalHsNormSq (u t - u r) ≤ (t - r) * ∫ τ in r..t, intervalHsNormSq (u_t τ)`. -/
theorem intervalHs_diff_normSq_le {a b s T : ℝ} {u u_t : ℝ → IntervalHs a b s}
    (hudiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ)) (𝓝[≠] τ) (𝓝 0))
    (hut_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_t τ)) volume 0 T)
    {r t : ℝ} (hr : r ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hrt : r ≤ t) :
    intervalHsNormSq (u t - u r) ≤ (t - r) * ∫ τ in r..t, intervalHsNormSq (u_t τ) := by
  have hT_nn : 0 ≤ T := hr.1.trans hr.2
  have hwkp_le_hs : ∀ w : IntervalHs a b s, ‖w.1‖ ^ 2 ≤ intervalHsNormSq w := fun w ↦ by
    rw [intervalHsNormSq_def]
    have hnn : 0 ≤ if Int.fract s = 0 then (0 : ℝ)
        else (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ w.1)).toReal := by
      split_ifs <;> positivity
    linarith
  have hderiv_j : ∀ (j : ℕ) (hj : j ≤ ⌊s⌋₊) (τ : ℝ), τ ∈ Icc 0 T →
      HasDerivAt (fun q ↦ wkpIntervalDeriv a b ⌊s⌋₊ j (u q).1)
        (wkpIntervalDeriv a b ⌊s⌋₊ j (u_t τ).1) τ := fun j hj τ hτ ↦ by
    rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
    have h0_lim : Tendsto (fun q ↦ Real.sqrt
        (intervalHsNormSq ((q - τ)⁻¹ • (u q - u τ) - u_t τ))) (𝓝[≠] τ) (𝓝 0) := by
      have h0 : Real.sqrt 0 = 0 := Real.sqrt_zero
      rw [← h0]; exact (Real.continuous_sqrt.tendsto _).comp (hudiff τ hτ)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) h0_lim
    rw [slope_def_module]
    have hlin : (q - τ)⁻¹ • (wkpIntervalDeriv a b ⌊s⌋₊ j (u q).1 -
          wkpIntervalDeriv a b ⌊s⌋₊ j (u τ).1) -
          wkpIntervalDeriv a b ⌊s⌋₊ j (u_t τ).1 =
        wkpIntervalDeriv a b ⌊s⌋₊ j ((q - τ)⁻¹ • (u q - u τ) - u_t τ).1 := by
      rw [Submodule.coe_sub, SetLike.val_smul, Submodule.coe_sub, map_sub, map_smul, map_sub]
    rw [hlin]
    have hj_le_wkp : ‖wkpIntervalDeriv a b ⌊s⌋₊ j ((q - τ)⁻¹ • (u q - u τ) - u_t τ).1‖ ^ 2 ≤
        ‖((q - τ)⁻¹ • (u q - u τ) - u_t τ).1‖ ^ 2 := by
      rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv]
      exact Finset.single_le_sum (f := fun l ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ l _‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hsq_le := Real.sqrt_le_sqrt (hj_le_wkp.trans (hwkp_le_hs _))
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsq_le
  have hj_int_sq : ∀ (j : ℕ) (hj : j ≤ ⌊s⌋₊),
      IntervalIntegrable (fun τ ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_t τ).1‖ ^ 2) volume 0 T :=
    fun j hj ↦ by
      let g : ℝ → ℝ := fun τ ↦ 1 + intervalHsNormSq (u_t τ)
      have hg_int : IntervalIntegrable g volume 0 T := intervalIntegrable_const.add hut_int
      have hg_bd : ∀ τ ∈ Icc 0 T, ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_t τ).1‖ ≤ g τ := fun τ _ ↦ by
        have h1 : ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_t τ).1‖ ^ 2 ≤ ‖(u_t τ).1‖ ^ 2 := by
          rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv]
          exact Finset.single_le_sum (f := fun l ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ l _‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
        have h2 := h1.trans (hwkp_le_hs (u_t τ))
        nlinarith [norm_nonneg (wkpIntervalDeriv a b ⌊s⌋₊ j (u_t τ).1),
          sq_nonneg (‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_t τ).1‖ - 1 / 2)]
      obtain ⟨hF'_int, _⟩ :=
        intervalIntegrable_of_hasDerivAt_bound hT_nn (hderiv_j j hj) hg_int hg_bd
      have hmeas_sq : AEStronglyMeasurable
          (fun τ ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_t τ).1‖ ^ 2) (volume.restrict (Ioc 0 T)) :=
        hF'_int.1.aestronglyMeasurable.norm.pow 2
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_nn]
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_nn).mp hut_int).mono'
        hmeas_sq ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_t τ).1‖ ^ 2 ≤ ‖(u_t τ).1‖ ^ 2 := by
        rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv]
        exact Finset.single_le_sum (f := fun l ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ l _‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      exact h1.trans (hwkp_le_hs (u_t τ))
  have hj_diff_bd : ∀ j ∈ Finset.range (⌊s⌋₊ + 1),
      ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u t - u r).1‖ ^ 2 ≤
        (t - r) * ∫ τ in r..t, ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_t τ).1‖ ^ 2 := fun j hj ↦ by
    have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hbd := norm_sub_sq_le_of_hasDerivAt (hderiv_j j hj_le)
      (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ le_rfl) (hj_int_sq j hj_le) hr ht hrt
    rwa [Submodule.coe_sub, map_sub]
  have hwkp_diff : ‖(u t - u r).1‖ ^ 2 ≤ (t - r) * ∫ τ in r..t, ‖(u_t τ).1‖ ^ 2 := by
    calc ‖(u t - u r).1‖ ^ 2
        = ∑ j ∈ Finset.range (⌊s⌋₊ + 1), ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u t - u r).1‖ ^ 2 :=
            norm_sq_wkp_eq_sum_wkpIntervalDeriv a b ⌊s⌋₊ (u t - u r).1
      _ ≤ ∑ j ∈ Finset.range (⌊s⌋₊ + 1),
            (t - r) * ∫ τ in r..t, ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_t τ).1‖ ^ 2 :=
            Finset.sum_le_sum hj_diff_bd
      _ = (t - r) * ∑ j ∈ Finset.range (⌊s⌋₊ + 1),
            ∫ τ in r..t, ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_t τ).1‖ ^ 2 :=
            (Finset.mul_sum ..).symm
      _ = (t - r) * ∫ τ in r..t, ∑ j ∈ Finset.range (⌊s⌋₊ + 1),
            ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_t τ).1‖ ^ 2 := by
            congr 1
            exact intervalIntegral_sum_range fun j hj ↦
              (hj_int_sq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mono_set
                (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hr)) (mem_uIcc.mpr (Or.inl ht)))
      _ = (t - r) * ∫ τ in r..t, ‖(u_t τ).1‖ ^ 2 := by
            congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
            exact (norm_sq_wkp_eq_sum_wkpIntervalDeriv a b ⌊s⌋₊ (u_t τ).1).symm
  have hwkp_int : IntervalIntegrable (fun τ ↦ ‖(u_t τ).1‖ ^ 2) volume 0 T := by
    have hsum : (fun τ ↦ ‖(u_t τ).1‖ ^ 2) =
        ∑ j ∈ Finset.range (⌊s⌋₊ + 1), fun τ ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_t τ).1‖ ^ 2 := by
      ext τ
      rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv a b ⌊s⌋₊ (u_t τ).1, Finset.sum_apply]
    rw [hsum]
    exact IntervalIntegrable.sum (Finset.range (⌊s⌋₊ + 1)) fun j hj ↦
      hj_int_sq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  by_cases h0 : Int.fract s = 0
  · rw [intervalHsNormSq_def]
    simp only [h0, ↓reduceIte, add_zero]
    have heq_int : ∫ τ in r..t, intervalHsNormSq (u_t τ) = ∫ τ in r..t, ‖(u_t τ).1‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [intervalHsNormSq_def]
      simp only [h0, ↓reduceIte, add_zero]
    rwa [heq_int]
  · let slob : ℝ → ℝ := fun τ ↦
      (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
        (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_t τ).1)).toReal
    have hslob_eq : ∀ τ, slob τ = intervalHsNormSq (u_t τ) - ‖(u_t τ).1‖ ^ 2 := fun τ ↦ by
      rw [intervalHsNormSq_def]
      simp only [h0, ↓reduceIte]
      dsimp [slob]; ring
    have hslob_int : IntervalIntegrable slob volume 0 T := by
      have heq : slob = fun τ ↦ intervalHsNormSq (u_t τ) - ‖(u_t τ).1‖ ^ 2 :=
        funext hslob_eq
      rw [heq]; exact hut_int.sub hwkp_int
    have hm_bd : ∀ m : ℕ, ‖slobodeckijCutoffCLM a b (Int.fract s) (Int.fract_nonneg s) m
        (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u t - u r).1)‖ ^ 2 ≤
        (t - r) * ∫ τ in r..t, slob τ := fun m ↦ by
      let Tm := slobodeckijCutoffCLM a b (Int.fract s) (Int.fract_nonneg s) m
      have hG_deriv : ∀ τ ∈ Icc 0 T,
          HasDerivAt (fun q ↦ Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u q).1))
            (Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_t τ).1)) τ := fun τ hτ ↦
        Tm.hasFDerivAt.comp_hasDerivAt τ (hderiv_j ⌊s⌋₊ le_rfl τ hτ)
      have hG_bd : ∀ τ ∈ Icc 0 T,
          ‖Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_t τ).1)‖ ^ 2 ≤ slob τ := fun τ _ ↦ by
        have hsup := slobodeckijEnergy1D_eq_iSup_cutoff (Int.fract_nonneg s)
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_t τ).1)
        have hfin : FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
            (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_t τ).1) < ⊤ :=
          (mem_intervalHsSubmodule_iff.mp (u_t τ).2).resolve_left h0
        have hle_e : ENNReal.ofReal
            (‖Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_t τ).1)‖ ^ 2) ≤
            FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
              (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_t τ).1) := by
          rw [hsup]
          exact le_iSup (fun n ↦ ENNReal.ofReal
            (‖slobodeckijCutoffCLM a b (Int.fract s) (Int.fract_nonneg s) n
              (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_t τ).1)‖ ^ 2)) m
        have hto := ENNReal.toReal_mono hfin.ne hle_e
        rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at hto
      have hres := norm_sub_sq_le_of_hasDerivAt hG_deriv
        (fun _ _ ↦ ENNReal.toReal_nonneg) hG_bd hslob_int hr ht hrt
      have hlin_coe : Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u t - u r).1) =
          Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u t).1) -
            Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u r).1) := by
        rw [Submodule.coe_sub, map_sub, map_sub]
      rwa [hlin_coe]
    have hslob_diff : (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
        (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u t - u r).1)).toReal ≤
        (t - r) * ∫ τ in r..t, slob τ := by
      have hB_nn : 0 ≤ (t - r) * ∫ τ in r..t, slob τ :=
        mul_nonneg (sub_nonneg.mpr hrt)
          (intervalIntegral.integral_nonneg hrt fun _ _ ↦ ENNReal.toReal_nonneg)
      have hsup_le : FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u t - u r).1) ≤
          ENNReal.ofReal ((t - r) * ∫ τ in r..t, slob τ) := by
        rw [slobodeckijEnergy1D_eq_iSup_cutoff (Int.fract_nonneg s)]
        exact iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (hm_bd m)
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le
      rwa [ENNReal.toReal_ofReal hB_nn] at hto
    have hsum_int : ((t - r) * ∫ τ in r..t, ‖(u_t τ).1‖ ^ 2) + (t - r) * ∫ τ in r..t, slob τ =
        (t - r) * ∫ τ in r..t, intervalHsNormSq (u_t τ) := by
      rw [← mul_add, ← intervalIntegral.integral_add
        (hwkp_int.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hr))
          (mem_uIcc.mpr (Or.inl ht))))
        (hslob_int.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hr))
          (mem_uIcc.mpr (Or.inl ht))))]
      congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [hslob_eq τ]; ring
    rw [intervalHsNormSq_def]
    simp only [h0, ↓reduceIte]
    linarith

/-! ### 3. 1D Sobolev Pointwise Evaluation Bound in `H^s` -/

/-- One-dimensional Sobolev trajectory pointwise bound: for `0 < T`, if `u, u_t` satisfy
time-differentiability in `IntervalHs` on `[0, T]` and both `intervalHsNormSq (u ·)` and
`intervalHsNormSq (u_t ·)` are `IntervalIntegrable` on `0..T`, then for every `t ∈ [0, T]`:
`intervalHsNormSq (u t) ≤ (2 / T + 2 * T) *`
`∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))`. -/
theorem intervalHsNormSq_eval_le_integral {a b s T : ℝ} (hT : 0 < T)
    {u u_t : ℝ → IntervalHs a b s}
    (hudiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ)) (𝓝[≠] τ) (𝓝 0))
    (hu_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u τ)) volume 0 T)
    (hut_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_t τ)) volume 0 T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    intervalHsNormSq (u t) ≤
      (2 / T + 2 * T) *
        ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) := by
  have hdiff_all : ∀ τ ∈ Icc 0 T,
      intervalHsNormSq (u t - u τ) ≤ T * ∫ q in (0 : ℝ)..T, intervalHsNormSq (u_t q) :=
    fun τ hτ ↦ by
      have hint_nn : 0 ≤ ∫ q in (0 : ℝ)..T, intervalHsNormSq (u_t q) :=
        intervalIntegral.integral_nonneg hT.le fun _ _ ↦ intervalHsNormSq_nonneg _
      rcases le_total τ t with hτt | htτ
      · have hd := intervalHs_diff_normSq_le hudiff hut_int hτ ht hτt
        have hlen : t - τ ≤ T := by linarith [ht.2, hτ.1]
        have hint_sub : ∫ q in τ..t, intervalHsNormSq (u_t q) ≤
            ∫ q in (0 : ℝ)..T, intervalHsNormSq (u_t q) :=
          intervalIntegral.integral_mono_interval hτ.1 hτt ht.2
            (ae_of_all _ fun _ ↦ intervalHsNormSq_nonneg _) hut_int
        exact hd.trans ((mul_le_mul_of_nonneg_left hint_sub (sub_nonneg.mpr hτt)).trans
          (mul_le_mul_of_nonneg_right hlen hint_nn))
      · have hd := intervalHs_diff_normSq_le hudiff hut_int ht hτ htτ
        have hneg_eq : intervalHsNormSq (u t - u τ) = intervalHsNormSq (u τ - u t) := by
          rw [← intervalHsNormSq_neg (u τ - u t), neg_sub]
        have hlen : τ - t ≤ T := by linarith [hτ.2, ht.1]
        have hint_sub : ∫ q in t..τ, intervalHsNormSq (u_t q) ≤
            ∫ q in (0 : ℝ)..T, intervalHsNormSq (u_t q) :=
          intervalIntegral.integral_mono_interval ht.1 htτ hτ.2
            (ae_of_all _ fun _ ↦ intervalHsNormSq_nonneg _) hut_int
        rw [hneg_eq]
        exact hd.trans ((mul_le_mul_of_nonneg_left hint_sub (sub_nonneg.mpr htτ)).trans
          (mul_le_mul_of_nonneg_right hlen hint_nn))
  have hpt : ∀ τ ∈ Icc 0 T, intervalHsNormSq (u t) ≤
      2 * intervalHsNormSq (u τ) + 2 * T * ∫ q in (0 : ℝ)..T, intervalHsNormSq (u_t q) :=
    fun τ hτ ↦ by
      have heq : u t = u τ + (u t - u τ) := by abel
      have h1 : intervalHsNormSq (u t) ≤
          2 * intervalHsNormSq (u τ) + 2 * intervalHsNormSq (u t - u τ) := by
        conv_lhs => rw [heq]
        exact intervalHsNormSq_add_le (u τ) (u t - u τ)
      linarith [hdiff_all τ hτ]
  have hint_mono : ∫ _τ in (0 : ℝ)..T, intervalHsNormSq (u t) ≤
      ∫ τ in (0 : ℝ)..T,
        (2 * intervalHsNormSq (u τ) + 2 * T * ∫ q in (0 : ℝ)..T, intervalHsNormSq (u_t q)) :=
    intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
      ((hu_int.const_mul 2).add intervalIntegrable_const) fun τ hτ ↦ hpt τ hτ
  have hL : ∫ _τ in (0 : ℝ)..T, intervalHsNormSq (u t) = T * intervalHsNormSq (u t) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hR : ∫ τ in (0 : ℝ)..T,
      (2 * intervalHsNormSq (u τ) + 2 * T * ∫ q in (0 : ℝ)..T, intervalHsNormSq (u_t q)) =
      2 * (∫ τ in (0 : ℝ)..T, intervalHsNormSq (u τ)) +
        2 * T ^ 2 * ∫ q in (0 : ℝ)..T, intervalHsNormSq (u_t q) := by
    rw [intervalIntegral.integral_add (hu_int.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [hL, hR] at hint_mono
  have hdiv := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hT.le)
  have hL_eq : T⁻¹ * (T * intervalHsNormSq (u t)) = intervalHsNormSq (u t) := by
    field_simp [hT.ne']
  have hR_eq : T⁻¹ * (2 * (∫ τ in (0 : ℝ)..T, intervalHsNormSq (u τ)) +
      2 * T ^ 2 * ∫ q in (0 : ℝ)..T, intervalHsNormSq (u_t q)) =
      (2 / T) * (∫ τ in (0 : ℝ)..T, intervalHsNormSq (u τ)) +
        (2 * T) * ∫ q in (0 : ℝ)..T, intervalHsNormSq (u_t q) := by
    field_simp [hT.ne']
  rw [hL_eq, hR_eq] at hdiv
  have h_iu_nn : 0 ≤ ∫ τ in (0 : ℝ)..T, intervalHsNormSq (u τ) :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ intervalHsNormSq_nonneg _
  have h_iut_nn : 0 ≤ ∫ q in (0 : ℝ)..T, intervalHsNormSq (u_t q) :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ intervalHsNormSq_nonneg _
  have hadd_int : ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) =
      (∫ τ in (0 : ℝ)..T, intervalHsNormSq (u τ)) +
        ∫ q in (0 : ℝ)..T, intervalHsNormSq (u_t q) :=
    intervalIntegral.integral_add hu_int hut_int
  rw [hadd_int]
  nlinarith [mul_nonneg (show 0 ≤ 2 / T by positivity) h_iut_nn,
    mul_nonneg (show 0 ≤ 2 * T by positivity) h_iu_nn]

/-! ### 4. Backward Euler Remainder Identity and `H^s` Truncation Bound (Lemma 4.1) -/

/-- Banach-space backward Euler Taylor remainder identity (Lemma 4.1):
for `c < d` and `u, u', u'' : ℝ → E` with `HasDerivAt u (u' s) s`, `HasDerivAt u' (u'' s) s`
on `[c, d]` and `IntervalIntegrable u'' volume c d`:
`(d - c) • (u' d - (d - c)⁻¹ • (u d - u c)) = ∫ s in c..d, (s - c) • u'' s`. -/
theorem sub_smul_sub_eq_integral_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {c d : ℝ} (hcd : c < d) {u u' u'' : ℝ → E}
    (hu' : ∀ s ∈ Icc c d, HasDerivAt u (u' s) s)
    (hu'' : ∀ s ∈ Icc c d, HasDerivAt u' (u'' s) s)
    (hu''_int : IntervalIntegrable u'' volume c d) :
    (d - c) • (u' d - (d - c)⁻¹ • (u d - u c)) = ∫ s in c..d, (s - c) • u'' s := by
  let Φ : ℝ → E := fun s ↦ (s - c) • u' s - u s
  have hΦ_cont : ContinuousOn Φ (Icc c d) := fun s hs ↦
    (((continuousAt_id.sub continuousAt_const).smul (hu'' s hs).continuousAt).sub
      (hu' s hs).continuousAt).continuousWithinAt
  have hΦ_deriv : ∀ s ∈ Ioo c d, HasDerivAt Φ ((s - c) • u'' s) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ r - c) 1 s := (hasDerivAt_id s).sub_const c
    have hsm := hlin.smul (hu'' s (Ioo_subset_Icc_self hs))
    have hsub := hsm.sub (hu' s (Ioo_subset_Icc_self hs))
    convert hsub using 1
    rw [one_smul]; abel
  have hsm_int : IntervalIntegrable (fun s ↦ (s - c) • u'' s) volume c d :=
    hu''_int.continuousOn_smul (continuousOn_id.sub continuousOn_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd.le hΦ_cont hΦ_deriv
    hsm_int
  rw [hftc]
  dsimp [Φ]
  rw [sub_self, zero_smul, zero_sub, sub_neg_eq_add, smul_sub, smul_smul,
    mul_inv_cancel₀ (sub_pos.mpr hcd).ne', one_smul]
  abel

/-- Banach-space backward Euler truncation bound:
`‖u' d - (d - c)⁻¹ • (u d - u c)‖ ^ 2 ≤ (d - c) * ∫ s in c..d, h_sq s`. -/
theorem backwardEuler_truncation_normSq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {c d : ℝ} (hcd : c < d) {u u' u'' : ℝ → E}
    (hu' : ∀ s ∈ Icc c d, HasDerivAt u (u' s) s)
    (hu'' : ∀ s ∈ Icc c d, HasDerivAt u' (u'' s) s)
    {h_sq : ℝ → ℝ} (hh_nn : ∀ s ∈ Icc c d, 0 ≤ h_sq s)
    (hh_bd : ∀ s ∈ Icc c d, ‖u'' s‖ ^ 2 ≤ h_sq s)
    (hh_int : IntervalIntegrable h_sq volume c d) :
    ‖u' d - (d - c)⁻¹ • (u d - u c)‖ ^ 2 ≤ (d - c) * ∫ s in c..d, h_sq s := by
  have hdc : 0 < d - c := sub_pos.mpr hcd
  let g : ℝ → ℝ := fun s ↦ 1 + ‖h_sq s‖
  have hg_int : IntervalIntegrable g volume c d := intervalIntegrable_const.add hh_int.norm
  have hg_bd : ∀ s ∈ Icc c d, ‖u'' s‖ ≤ g s := fun s hs ↦ by
    have h1 : ‖u'' s‖ ≤ 1 + ‖u'' s‖ ^ 2 := by nlinarith [sq_nonneg (‖u'' s‖ - 1 / 2)]
    have h2 : ‖u'' s‖ ^ 2 ≤ |h_sq s| := (hh_bd s hs).trans (le_abs_self _)
    dsimp [g]; linarith
  obtain ⟨hu''_int, _⟩ := intervalIntegrable_of_hasDerivAt_bound hcd.le hu'' hg_int hg_bd
  have hid := sub_smul_sub_eq_integral_mul hcd hu' hu'' hu''_int
  have hsqrt_int : IntervalIntegrable (fun s ↦ Real.sqrt (h_sq s)) volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le]
    have hh_ioc : IntegrableOn h_sq (Ioc c d) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mp hh_int
    have h1 : IntegrableOn (fun s ↦ Real.sqrt (max 0 (h_sq s))) (Ioc c d) volume := by
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mp hg_int).mono'
        ((Real.continuous_sqrt.comp (continuous_const.max continuous_id)).comp_aestronglyMeasurable
          hh_ioc.aestronglyMeasurable) ?_
      filter_upwards with s
      have hsq_nn : 0 ≤ max 0 (h_sq s) := le_max_left _ _
      have h1' : Real.sqrt (max 0 (h_sq s)) ≤ 1 + max 0 (h_sq s) := by
        nlinarith [Real.sq_sqrt hsq_nn, sq_nonneg (Real.sqrt (max 0 (h_sq s)) - 1 / 2)]
      have h2' : max 0 (h_sq s) ≤ |h_sq s| := max_le (abs_nonneg _) (le_abs_self _)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      dsimp [g]; linarith
    refine h1.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    dsimp only; rw [max_eq_right (hh_nn s (Ioc_subset_Icc_self hs))]
  have hsm_norm : (d - c) * ‖u' d - (d - c)⁻¹ • (u d - u c)‖ ≤
      (d - c) * ∫ s in c..d, Real.sqrt (h_sq s) := by
    have h1 : ‖(d - c) • (u' d - (d - c)⁻¹ • (u d - u c))‖ =
        (d - c) * ‖u' d - (d - c)⁻¹ • (u d - u c)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hdc.le]
    rw [← h1, hid]
    refine (intervalIntegral.norm_integral_le_integral_norm hcd.le).trans ?_
    have hsm_int : IntervalIntegrable (fun s ↦ ‖(s - c) • u'' s‖) volume c d :=
      (hu''_int.continuousOn_smul (continuousOn_id.sub continuousOn_const)).norm
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hcd.le hsm_int (hsqrt_int.const_mul _)
      fun s hs ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.1)]
    have hrt : ‖u'' s‖ ≤ Real.sqrt (h_sq s) := by
      have hsq := Real.sqrt_le_sqrt (hh_bd s hs)
      rwa [Real.sqrt_sq (norm_nonneg _)] at hsq
    exact mul_le_mul (by linarith [hs.2]) hrt (norm_nonneg _) hdc.le
  have hle_rt : ‖u' d - (d - c)⁻¹ • (u d - u c)‖ ≤ ∫ s in c..d, Real.sqrt (h_sq s) :=
    le_of_mul_le_mul_left hsm_norm hdc
  exact (pow_le_pow_left₀ (norm_nonneg _) hle_rt 2).trans
    (intervalIntegral_sqrt_sq_le hcd.le hh_nn hh_int)

/-- **`IntervalHs` backward Euler truncation bound (Lemma 4.1)**:
for `c < d` in `[0, T]` and `H^s`-twice-differentiable `u, u_t, u_tt : ℝ → IntervalHs a b s` with
`intervalHsNormSq (u_tt ·)` `IntervalIntegrable` on `0..T`:
`intervalHsNormSq (u_t d - (d - c)⁻¹ • (u d - u c)) ≤`
`(d - c) * ∫ τ in c..d, intervalHsNormSq (u_tt τ)`. -/
theorem backwardEuler_truncation_intervalHs_le {a b s T : ℝ}
    {u u_t u_tt : ℝ → IntervalHs a b s}
    (hudiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ)) (𝓝[≠] τ) (𝓝 0))
    (hutdiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u_t r - u_t τ) - u_tt τ)) (𝓝[≠] τ) (𝓝 0))
    (hutt_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_tt τ)) volume 0 T)
    {c d : ℝ} (hc : c ∈ Icc 0 T) (hd : d ∈ Icc 0 T) (hcd : c < d) :
    intervalHsNormSq (u_t d - (d - c)⁻¹ • (u d - u c)) ≤
      (d - c) * ∫ τ in c..d, intervalHsNormSq (u_tt τ) := by
  have hsub : Icc c d ⊆ Icc 0 T := fun τ hτ ↦ ⟨hc.1.trans hτ.1, hτ.2.trans hd.2⟩
  have hutt_sub : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_tt τ)) volume c d :=
    hutt_int.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hc)) (mem_uIcc.mpr (Or.inl hd)))
  have hwkp_le_hs : ∀ w : IntervalHs a b s, ‖w.1‖ ^ 2 ≤ intervalHsNormSq w := fun w ↦ by
    rw [intervalHsNormSq_def]
    have hnn : 0 ≤ if Int.fract s = 0 then (0 : ℝ)
        else (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ w.1)).toReal := by
      split_ifs <;> positivity
    linarith
  have hderiv_12 : ∀ (j : ℕ) (hj : j ≤ ⌊s⌋₊) {v v_t : ℝ → IntervalHs a b s},
      (∀ τ ∈ Icc 0 T,
        Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (v r - v τ) - v_t τ)) (𝓝[≠] τ) (𝓝 0)) →
      ∀ τ ∈ Icc 0 T,
        HasDerivAt (fun q ↦ wkpIntervalDeriv a b ⌊s⌋₊ j (v q).1)
          (wkpIntervalDeriv a b ⌊s⌋₊ j (v_t τ).1) τ := by
    intro j hj v v_t hv τ hτ
    rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
    have h0_lim : Tendsto (fun q ↦ Real.sqrt
        (intervalHsNormSq ((q - τ)⁻¹ • (v q - v τ) - v_t τ))) (𝓝[≠] τ) (𝓝 0) := by
      have h0 : Real.sqrt 0 = 0 := Real.sqrt_zero
      rw [← h0]; exact (Real.continuous_sqrt.tendsto _).comp (hv τ hτ)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) h0_lim
    rw [slope_def_module]
    have hlin : (q - τ)⁻¹ • (wkpIntervalDeriv a b ⌊s⌋₊ j (v q).1 -
          wkpIntervalDeriv a b ⌊s⌋₊ j (v τ).1) -
          wkpIntervalDeriv a b ⌊s⌋₊ j (v_t τ).1 =
        wkpIntervalDeriv a b ⌊s⌋₊ j ((q - τ)⁻¹ • (v q - v τ) - v_t τ).1 := by
      rw [Submodule.coe_sub, SetLike.val_smul, Submodule.coe_sub, map_sub, map_smul, map_sub]
    rw [hlin]
    have hj_le_wkp : ‖wkpIntervalDeriv a b ⌊s⌋₊ j ((q - τ)⁻¹ • (v q - v τ) - v_t τ).1‖ ^ 2 ≤
        ‖((q - τ)⁻¹ • (v q - v τ) - v_t τ).1‖ ^ 2 := by
      rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv]
      exact Finset.single_le_sum (f := fun l ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ l _‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hsq_le := Real.sqrt_le_sqrt (hj_le_wkp.trans (hwkp_le_hs _))
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsq_le
  have hj_int_sq : ∀ (j : ℕ) (hj : j ≤ ⌊s⌋₊),
      IntervalIntegrable (fun τ ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_tt τ).1‖ ^ 2) volume c d :=
    fun j hj ↦ by
      let g : ℝ → ℝ := fun τ ↦ 1 + intervalHsNormSq (u_tt τ)
      have hg_int : IntervalIntegrable g volume c d := intervalIntegrable_const.add hutt_sub
      have hg_bd : ∀ τ ∈ Icc c d, ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_tt τ).1‖ ≤ g τ := fun τ _ ↦ by
        have h1 : ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_tt τ).1‖ ^ 2 ≤ ‖(u_tt τ).1‖ ^ 2 := by
          rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv]
          exact Finset.single_le_sum (f := fun l ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ l _‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
        have h2 := h1.trans (hwkp_le_hs (u_tt τ))
        nlinarith [norm_nonneg (wkpIntervalDeriv a b ⌊s⌋₊ j (u_tt τ).1),
          sq_nonneg (‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_tt τ).1‖ - 1 / 2)]
      obtain ⟨hF'_int, _⟩ := intervalIntegrable_of_hasDerivAt_bound hcd.le
        (fun τ hτ ↦ hderiv_12 j hj hutdiff τ (hsub hτ)) hg_int hg_bd
      have hmeas_sq : AEStronglyMeasurable
          (fun τ ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_tt τ).1‖ ^ 2) (volume.restrict (Ioc c d)) :=
        hF'_int.1.aestronglyMeasurable.norm.pow 2
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le]
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mp hutt_sub).mono'
        hmeas_sq ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_tt τ).1‖ ^ 2 ≤ ‖(u_tt τ).1‖ ^ 2 := by
        rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv]
        exact Finset.single_le_sum (f := fun l ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ l _‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      exact h1.trans (hwkp_le_hs (u_tt τ))
  have hj_trunc : ∀ j ∈ Finset.range (⌊s⌋₊ + 1),
      ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_t d - (d - c)⁻¹ • (u d - u c)).1‖ ^ 2 ≤
        (d - c) * ∫ τ in c..d, ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_tt τ).1‖ ^ 2 := fun j hj ↦ by
    have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hbd := backwardEuler_truncation_normSq_le hcd
      (fun τ hτ ↦ hderiv_12 j hj_le hudiff τ (hsub hτ))
      (fun τ hτ ↦ hderiv_12 j hj_le hutdiff τ (hsub hτ))
      (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ le_rfl) (hj_int_sq j hj_le)
    have hlin_coe : wkpIntervalDeriv a b ⌊s⌋₊ j (u_t d - (d - c)⁻¹ • (u d - u c)).1 =
        wkpIntervalDeriv a b ⌊s⌋₊ j (u_t d).1 -
          (d - c)⁻¹ • (wkpIntervalDeriv a b ⌊s⌋₊ j (u d).1 -
            wkpIntervalDeriv a b ⌊s⌋₊ j (u c).1) := by
      rw [Submodule.coe_sub, SetLike.val_smul, Submodule.coe_sub, map_sub, map_smul, map_sub]
    rwa [hlin_coe]
  have hwkp_trunc : ‖(u_t d - (d - c)⁻¹ • (u d - u c)).1‖ ^ 2 ≤
      (d - c) * ∫ τ in c..d, ‖(u_tt τ).1‖ ^ 2 := by
    calc ‖(u_t d - (d - c)⁻¹ • (u d - u c)).1‖ ^ 2
        = ∑ j ∈ Finset.range (⌊s⌋₊ + 1),
            ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_t d - (d - c)⁻¹ • (u d - u c)).1‖ ^ 2 :=
            norm_sq_wkp_eq_sum_wkpIntervalDeriv a b ⌊s⌋₊ _
      _ ≤ ∑ j ∈ Finset.range (⌊s⌋₊ + 1),
            (d - c) * ∫ τ in c..d, ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_tt τ).1‖ ^ 2 :=
            Finset.sum_le_sum hj_trunc
      _ = (d - c) * ∑ j ∈ Finset.range (⌊s⌋₊ + 1),
            ∫ τ in c..d, ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_tt τ).1‖ ^ 2 :=
            (Finset.mul_sum ..).symm
      _ = (d - c) * ∫ τ in c..d, ∑ j ∈ Finset.range (⌊s⌋₊ + 1),
            ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_tt τ).1‖ ^ 2 := by
            congr 1
            exact intervalIntegral_sum_range fun j hj ↦
              hj_int_sq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = (d - c) * ∫ τ in c..d, ‖(u_tt τ).1‖ ^ 2 := by
            congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
            exact (norm_sq_wkp_eq_sum_wkpIntervalDeriv a b ⌊s⌋₊ (u_tt τ).1).symm
  have hwkp_int : IntervalIntegrable (fun τ ↦ ‖(u_tt τ).1‖ ^ 2) volume c d := by
    have hsum : (fun τ ↦ ‖(u_tt τ).1‖ ^ 2) =
        ∑ j ∈ Finset.range (⌊s⌋₊ + 1), fun τ ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ j (u_tt τ).1‖ ^ 2 := by
      ext τ
      rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv a b ⌊s⌋₊ (u_tt τ).1, Finset.sum_apply]
    rw [hsum]
    exact IntervalIntegrable.sum (Finset.range (⌊s⌋₊ + 1)) fun j hj ↦
      hj_int_sq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  by_cases h0 : Int.fract s = 0
  · rw [intervalHsNormSq_def]
    simp only [h0, ↓reduceIte, add_zero]
    have heq_int : ∫ τ in c..d, intervalHsNormSq (u_tt τ) = ∫ τ in c..d, ‖(u_tt τ).1‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [intervalHsNormSq_def]
      simp only [h0, ↓reduceIte, add_zero]
    rwa [heq_int]
  · let slob : ℝ → ℝ := fun τ ↦
      (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
        (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_tt τ).1)).toReal
    have hslob_eq : ∀ τ, slob τ = intervalHsNormSq (u_tt τ) - ‖(u_tt τ).1‖ ^ 2 := fun τ ↦ by
      rw [intervalHsNormSq_def]
      simp only [h0, ↓reduceIte]
      dsimp [slob]; ring
    have hslob_int : IntervalIntegrable slob volume c d := by
      have heq : slob = fun τ ↦ intervalHsNormSq (u_tt τ) - ‖(u_tt τ).1‖ ^ 2 :=
        funext hslob_eq
      rw [heq]; exact hutt_sub.sub hwkp_int
    have hm_bd : ∀ m : ℕ, ‖slobodeckijCutoffCLM a b (Int.fract s) (Int.fract_nonneg s) m
        (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_t d - (d - c)⁻¹ • (u d - u c)).1)‖ ^ 2 ≤
        (d - c) * ∫ τ in c..d, slob τ := fun m ↦ by
      let Tm := slobodeckijCutoffCLM a b (Int.fract s) (Int.fract_nonneg s) m
      have hG1 : ∀ τ ∈ Icc c d,
          HasDerivAt (fun q ↦ Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u q).1))
            (Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_t τ).1)) τ := fun τ hτ ↦
        Tm.hasFDerivAt.comp_hasDerivAt τ (hderiv_12 ⌊s⌋₊ le_rfl hudiff τ (hsub hτ))
      have hG2 : ∀ τ ∈ Icc c d,
          HasDerivAt (fun q ↦ Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_t q).1))
            (Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_tt τ).1)) τ := fun τ hτ ↦
        Tm.hasFDerivAt.comp_hasDerivAt τ (hderiv_12 ⌊s⌋₊ le_rfl hutdiff τ (hsub hτ))
      have hG_bd : ∀ τ ∈ Icc c d,
          ‖Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_tt τ).1)‖ ^ 2 ≤ slob τ := fun τ _ ↦ by
        have hsup := slobodeckijEnergy1D_eq_iSup_cutoff (Int.fract_nonneg s)
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_tt τ).1)
        have hfin : FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
            (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_tt τ).1) < ⊤ :=
          (mem_intervalHsSubmodule_iff.mp (u_tt τ).2).resolve_left h0
        have hle_e : ENNReal.ofReal
            (‖Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_tt τ).1)‖ ^ 2) ≤
            FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
              (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_tt τ).1) := by
          rw [hsup]
          exact le_iSup (fun n ↦ ENNReal.ofReal
            (‖slobodeckijCutoffCLM a b (Int.fract s) (Int.fract_nonneg s) n
              (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_tt τ).1)‖ ^ 2)) m
        have hto := ENNReal.toReal_mono hfin.ne hle_e
        rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at hto
      have hres := backwardEuler_truncation_normSq_le hcd hG1 hG2
        (fun _ _ ↦ ENNReal.toReal_nonneg) hG_bd hslob_int
      have hlin_coe : Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_t d - (d - c)⁻¹ • (u d - u c)).1) =
          Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_t d).1) -
            (d - c)⁻¹ • (Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u d).1) -
              Tm (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u c).1)) := by
        rw [Submodule.coe_sub, SetLike.val_smul, Submodule.coe_sub, map_sub, map_smul, map_sub,
          map_sub, map_smul, map_sub]
      rwa [hlin_coe]
    have hslob_trunc : (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
        (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_t d - (d - c)⁻¹ • (u d - u c)).1)).toReal ≤
        (d - c) * ∫ τ in c..d, slob τ := by
      have hB_nn : 0 ≤ (d - c) * ∫ τ in c..d, slob τ :=
        mul_nonneg (sub_pos.mpr hcd).le
          (intervalIntegral.integral_nonneg hcd.le fun _ _ ↦ ENNReal.toReal_nonneg)
      have hsup_le : FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u_t d - (d - c)⁻¹ • (u d - u c)).1) ≤
          ENNReal.ofReal ((d - c) * ∫ τ in c..d, slob τ) := by
        rw [slobodeckijEnergy1D_eq_iSup_cutoff (Int.fract_nonneg s)]
        exact iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (hm_bd m)
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le
      rwa [ENNReal.toReal_ofReal hB_nn] at hto
    have hsum_int : ((d - c) * ∫ τ in c..d, ‖(u_tt τ).1‖ ^ 2) + (d - c) * ∫ τ in c..d, slob τ =
        (d - c) * ∫ τ in c..d, intervalHsNormSq (u_tt τ) := by
      rw [← mul_add, ← intervalIntegral.integral_add hwkp_int hslob_int]
      congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [hslob_eq τ]; ring
    rw [intervalHsNormSq_def]
    simp only [h0, ↓reduceIte]
    linarith

end Papers.arxiv_1911_12795

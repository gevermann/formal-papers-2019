module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanan A. Wahash, Mohammed S. Abdo, Satish
   K. Panchal, Sandeep P. Bhairat, "Existence of solution for Hilfer fractional differential
   problem with nonlocal boundary condition", arXiv:1909.13679 (v1),
   https://arxiv.org/abs/1909.13679v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1909_13679.HolderFunctions

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Marchaud Fractional Derivative of Order $1 / 6$ on $1 / 3$-Hölder Functions

Establishes differentiability of $I_{0^+}^{5/6}\varphi$ on $(0, 2)$ with derivative given by the
Marchaud fractional derivative `marchaudDerivOneSixth φ`, together with continuity on $[0, 1]$
when $\varphi(0) = 0$ and weighted continuity $D_{0^+}^{1/6}\varphi \in C_{1/2}([0, 1]; \mathbb{R})$
for the Section 4 nonlocal boundary value example (, eq. (4.1)).
-/

public section

namespace Papers.arxiv_1909_13679

open MeasureTheory Filter Set
open scoped Topology Interval

/-- Marchaud form of the left-sided Riemann–Liouville fractional derivative of order $1 / 6$:
$(D_{0^+}^{1/6} \varphi)(t) = \Gamma(5/6)^{-1} \bigl(t^{-1/6} \varphi(t) - \frac{1}{6} \int_0^t
(t - s)^{-7/6} (\varphi(s) - \varphi(t))\,\mathrm{d}s\bigr)$. -/
noncomputable def marchaudDerivOneSixth (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma ((5 : ℝ) / 6))⁻¹ *
    (t ^ (-(1 / 6 : ℝ)) * φ t -
      (1 / 6 : ℝ) * ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t))

/-- Definitional unfolding of `marchaudDerivOneSixth`. -/
lemma marchaudDerivOneSixth_def (φ : ℝ → ℝ) (t : ℝ) :
    marchaudDerivOneSixth φ t =
      (Real.Gamma ((5 : ℝ) / 6))⁻¹ *
        (t ^ (-(1 / 6 : ℝ)) * φ t -
          (1 / 6 : ℝ) * ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t)) := by
  rw [marchaudDerivOneSixth]

/-- Evaluation of `marchaudDerivOneSixth` at $t = 0$. -/
@[simp]
lemma marchaudDerivOneSixth_zero (φ : ℝ → ℝ) : marchaudDerivOneSixth φ 0 = 0 := by
  rw [marchaudDerivOneSixth_def, Real.zero_rpow (by norm_num), zero_mul, Ioo_self,
    setIntegral_empty, mul_zero, sub_self, mul_zero]

private lemma rpow_neg_one_sixth_sub_le_right {t₀ t s : ℝ} (hs : s < t₀) (ht : t₀ < t) :
    |(t - s) ^ (-(1 / 6 : ℝ)) - (t₀ - s) ^ (-(1 / 6 : ℝ))| ≤
      (1 / 6 : ℝ) * (t₀ - s) ^ (-(7 / 6 : ℝ)) * (t - t₀) := by
  have hconv : Convex ℝ (Icc t₀ t) := convex_Icc t₀ t
  have hderiv : ∀ u ∈ Icc t₀ t,
      HasDerivWithinAt (fun x : ℝ ↦ (x - s) ^ (-(1 / 6 : ℝ)))
        (1 * (-(1 / 6 : ℝ)) * (u - s) ^ (-(1 / 6 : ℝ) - 1)) (Icc t₀ t) u := by
    intro u hu
    have hus : u - s ≠ 0 := (sub_pos.mpr (hs.trans_le hu.1)).ne'
    exact (((hasDerivAt_id' u).sub_const s).rpow_const (Or.inl hus)).hasDerivWithinAt
  have hbnd : ∀ u ∈ Icc t₀ t,
      ‖1 * (-(1 / 6 : ℝ)) * (u - s) ^ (-(1 / 6 : ℝ) - 1)‖ ≤
        (1 / 6 : ℝ) * (t₀ - s) ^ (-(7 / 6 : ℝ)) := by
    intro u hu
    rw [Real.norm_eq_abs, one_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
      abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr (hs.trans_le hu.1)).le _),
      show -(1 / 6 : ℝ) - 1 = -(7 / 6 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs) (sub_le_sub_right hu.1 s) (by norm_num))
      (by norm_num)
  have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbnd
    (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
  simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht)] using hmvt

private lemma rpow_neg_one_sixth_sub_le_left {t₀ t s : ℝ} (hs : s < t) (ht : t < t₀) :
    |(t - s) ^ (-(1 / 6 : ℝ)) - (t₀ - s) ^ (-(1 / 6 : ℝ))| ≤
      (1 / 6 : ℝ) * (t - s) ^ (-(7 / 6 : ℝ)) * (t₀ - t) := by
  have hconv : Convex ℝ (Icc t t₀) := convex_Icc t t₀
  have hderiv : ∀ u ∈ Icc t t₀,
      HasDerivWithinAt (fun x : ℝ ↦ (x - s) ^ (-(1 / 6 : ℝ)))
        (1 * (-(1 / 6 : ℝ)) * (u - s) ^ (-(1 / 6 : ℝ) - 1)) (Icc t t₀) u := by
    intro u hu
    have hus : u - s ≠ 0 := (sub_pos.mpr (hs.trans_le hu.1)).ne'
    exact (((hasDerivAt_id' u).sub_const s).rpow_const (Or.inl hus)).hasDerivWithinAt
  have hbnd : ∀ u ∈ Icc t t₀,
      ‖1 * (-(1 / 6 : ℝ)) * (u - s) ^ (-(1 / 6 : ℝ) - 1)‖ ≤
        (1 / 6 : ℝ) * (t - s) ^ (-(7 / 6 : ℝ)) := by
    intro u hu
    rw [Real.norm_eq_abs, one_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
      abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr (hs.trans_le hu.1)).le _),
      show -(1 / 6 : ℝ) - 1 = -(7 / 6 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs) (sub_le_sub_right hu.1 s) (by norm_num))
      (by norm_num)
  have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbnd
    (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
  rw [abs_sub_comm]
  simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht)] using hmvt

private lemma integrableOn_holder_marchaud_kernel {φ : ℝ → ℝ} {C t : ℝ}
    (hφ : IsHolderOn (1 / 3) C 0 2 φ) (ht₀ : 0 ≤ t) (ht₂ : t ≤ 2) :
    IntegrableOn (fun s ↦ (t - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t)) (Ioo 0 t) ∧
    IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t)) (Ioo 0 t) := by
  have hbnd_int : IntegrableOn (fun s ↦ (t - s) ^ (-(5 / 6 : ℝ))) (Ioo 0 t) := by
    have hi : IntervalIntegrable (fun s ↦ (t - s) ^ (-(5 / 6 : ℝ))) volume 0 t := by
      simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := t - 0) (by norm_num)).comp_sub_left t |>.symm
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀).mp hi |>.mono_set
      Ioo_subset_Ioc_self
  have hbnd_int2 : IntegrableOn (fun s ↦ (t - s) ^ ((1 : ℝ) / 6)) (Ioo 0 t) := by
    have hi : IntervalIntegrable (fun s ↦ (t - s) ^ ((1 : ℝ) / 6)) volume 0 t := by
      simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := t - 0) (by norm_num)).comp_sub_left t |>.symm
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀).mp hi |>.mono_set
      Ioo_subset_Ioc_self
  have hφ_cont : ContinuousOn φ (Icc 0 2) := continuousOn_of_isHolderOn (by norm_num) hφ
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioo 0 t)) :=
    (hφ_cont.mono (Icc_subset_Icc_right ht₂)).aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hker1_meas : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-(7 / 6 : ℝ)))
      (volume.restrict (Ioo 0 t)) :=
    ((continuousOn_const.sub continuousOn_id).rpow_const fun s (hs : s ∈ Ioo 0 t) ↦
      Or.inl (sub_pos.mpr hs.2).ne').aestronglyMeasurable measurableSet_Ioo
  have hker2_meas : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)))
      (volume.restrict (Ioo 0 t)) :=
    ((continuousOn_const.sub continuousOn_id).rpow_const fun s (hs : s ∈ Ioo 0 t) ↦
      Or.inl (sub_pos.mpr hs.2).ne').aestronglyMeasurable measurableSet_Ioo
  refine ⟨(hbnd_int.const_mul C).mono'
      (hker1_meas.mul (hφ_meas.sub aestronglyMeasurable_const)) ?_,
    (hbnd_int2.const_mul C).mono'
      (hker2_meas.mul (hφ_meas.sub aestronglyMeasurable_const)) ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)]
    have hdiff := hφ.2 t ⟨ht₀, ht₂⟩ s ⟨hs.1.le, hs.2.le.trans ht₂⟩
    rw [abs_sub_comm s t, abs_of_pos (sub_pos.mpr hs.2)] at hdiff
    calc (t - s) ^ (-(7 / 6 : ℝ)) * |φ s - φ t|
        ≤ (t - s) ^ (-(7 / 6 : ℝ)) * (C * (t - s) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      _ = C * ((t - s) ^ (-(7 / 6 : ℝ)) * (t - s) ^ ((1 : ℝ) / 3)) := by ring
      _ = C * (t - s) ^ (-(5 / 6 : ℝ)) := by
          rw [← Real.rpow_add (sub_pos.mpr hs.2),
            show -(7 / 6 : ℝ) + 1 / 3 = -(5 / 6 : ℝ) by norm_num]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)]
    have hdiff := hφ.2 t ⟨ht₀, ht₂⟩ s ⟨hs.1.le, hs.2.le.trans ht₂⟩
    rw [abs_sub_comm s t, abs_of_pos (sub_pos.mpr hs.2)] at hdiff
    calc (t - s) ^ (-(1 / 6 : ℝ)) * |φ s - φ t|
        ≤ (t - s) ^ (-(1 / 6 : ℝ)) * (C * (t - s) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      _ = C * ((t - s) ^ (-(1 / 6 : ℝ)) * (t - s) ^ ((1 : ℝ) / 3)) := by ring
      _ = C * (t - s) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_add (sub_pos.mpr hs.2),
            show -(1 / 6 : ℝ) + 1 / 3 = 1 / 6 by norm_num]

private lemma integral_Ioo_sub_rpow_neg_one_sixth {u v : ℝ} (huv : u ≤ v) :
    (∫ s in Ioo u v, (v - s) ^ (-(1 / 6 : ℝ))) = (6 / 5 : ℝ) * (v - u) ^ ((5 : ℝ) / 6) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ (-(1 / 6 : ℝ))) v,
    sub_self, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
    show -(1 / 6 : ℝ) + 1 = 5 / 6 by norm_num]
  ring

private lemma integrableOn_holder_marchaud_kernel_sub_right
    {C t₀ t : ℝ} {φ : ℝ → ℝ}
    (hφ : IsHolderOn (1 / 3) C 0 2 φ) (h0t : 0 ≤ t) (ht2 : t ≤ 2) :
    IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) (Ioo 0 t) := by
  have heq : (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) =
      fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t) +
        (t - s) ^ (-(1 / 6 : ℝ)) * (φ t - φ t₀) := by funext s; ring
  have hc : IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (φ t - φ t₀)) (Ioo 0 t) := by
    have hi : IntervalIntegrable (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ))) volume 0 t := by
      simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := t - 0) (by norm_num)).comp_sub_left t |>.symm
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0t).mp hi |>.mono_set
      Ioo_subset_Ioc_self).mul_const (φ t - φ t₀)
  rw [heq]
  exact (integrableOn_holder_marchaud_kernel hφ h0t ht2).2.add hc

private lemma tendsto_holder_kernel_sub_right {C t₀ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsHolderOn (1 / 3) C 0 2 φ) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 2) :
    Tendsto (fun t : ℝ ↦ (t - t₀)⁻¹ *
      ((∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) -
        ∫ s in Ioo (0 : ℝ) t₀, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)))
      (𝓝[>] t₀)
      (𝓝 (-(1 / 6 : ℝ) * ∫ s in Ioo (0 : ℝ) t₀, (t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀))) := by
  have hC_nn := hφ.1
  have hker0 : IntegrableOn (fun s ↦ (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) (Ioo 0 t₀) :=
    (integrableOn_holder_marchaud_kernel hφ ht₀.1.le ht₀.2.le).2
  have hker_of_gt : ∀ {t : ℝ}, t₀ < t → t < 2 →
      IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) (Ioo 0 t) :=
    fun ht1 ht2 ↦ integrableOn_holder_marchaud_kernel_sub_right hφ (ht₀.1.trans ht1).le ht2.le
  have hdom_int : IntegrableOn (fun s ↦ (C / 6) * (t₀ - s) ^ (-(5 / 6 : ℝ))) (Ioo 0 t₀) := by
    have hi : IntervalIntegrable (fun s ↦ (t₀ - s) ^ (-(5 / 6 : ℝ))) volume 0 t₀ := by
      simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := t₀ - 0) (by norm_num)).comp_sub_left t₀ |>.symm
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.1.le).mp hi |>.mono_set
      Ioo_subset_Ioc_self).const_mul (C / 6)
  have h1 : Tendsto (fun t : ℝ ↦
      ∫ s in Ioo (0 : ℝ) t₀,
        (((t - s) ^ (-(1 / 6 : ℝ)) - (t₀ - s) ^ (-(1 / 6 : ℝ))) / (t - t₀)) * (φ s - φ t₀))
      (𝓝[>] t₀)
      (𝓝 (∫ s in Ioo (0 : ℝ) t₀, -(1 / 6 : ℝ) * ((t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ (C / 6) * (t₀ - s) ^ (-(5 / 6 : ℝ))) ?_ ?_ hdom_int ?_
    · filter_upwards [Ioo_mem_nhdsGT ht₀.2] with t ht
      have hker := hker_of_gt ht.1 ht.2
      exact (((hker.mono_set (Ioo_subset_Ioo_right ht.1.le)).sub hker0).div_const (t - t₀)).congr
        (Eventually.of_forall fun s ↦ by simp only [Pi.sub_apply]; ring)
        |>.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT ht₀.2] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (sub_pos.mpr ht.1)]
      have ht₀s_pos : 0 < t₀ - s := sub_pos.mpr hs.2
      have htt₀_pos : 0 < t - t₀ := sub_pos.mpr ht.1
      have hdiff := hφ.2 t₀ ⟨ht₀.1.le, ht₀.2.le⟩ s ⟨hs.1.le, hs.2.le.trans ht₀.2.le⟩
      rw [abs_sub_comm s t₀, abs_of_pos ht₀s_pos] at hdiff
      calc |(t - s) ^ (-(1 / 6 : ℝ)) - (t₀ - s) ^ (-(1 / 6 : ℝ))| / (t - t₀) * |φ s - φ t₀|
          ≤ ((1 / 6 : ℝ) * (t₀ - s) ^ (-(7 / 6 : ℝ)) * (t - t₀)) / (t - t₀) *
              (C * (t₀ - s) ^ ((1 : ℝ) / 3)) :=
            mul_le_mul
              (div_le_div_of_nonneg_right (rpow_neg_one_sixth_sub_le_right hs.2 ht.1)
                htt₀_pos.le)
              hdiff (abs_nonneg _) (by positivity)
        _ = (C / 6) * ((t₀ - s) ^ (-(7 / 6 : ℝ)) * (t₀ - s) ^ ((1 : ℝ) / 3)) := by
            have ht0 : t - t₀ ≠ 0 := htt₀_pos.ne'
            field_simp [ht0]
        _ = (C / 6) * (t₀ - s) ^ (-(5 / 6 : ℝ)) := by
            rw [← Real.rpow_add ht₀s_pos,
              show -(7 / 6 : ℝ) + 1 / 3 = -(5 / 6 : ℝ) by norm_num]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hd : HasDerivAt (fun x : ℝ ↦ (x - s) ^ (-(1 / 6 : ℝ)))
          (1 * (-(1 / 6 : ℝ)) * (t₀ - s) ^ (-(1 / 6 : ℝ) - 1)) t₀ :=
        ((hasDerivAt_id' t₀).sub_const s).rpow_const (Or.inl (sub_pos.mpr hs.2).ne')
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono t₀ (s := Ioi t₀) (t := {t₀}ᶜ) fun _ hx ↦ ne_of_gt hx)
      have hsl' : Tendsto (fun t : ℝ ↦
          ((t - s) ^ (-(1 / 6 : ℝ)) - (t₀ - s) ^ (-(1 / 6 : ℝ))) / (t - t₀))
          (𝓝[>] t₀) (𝓝 (-(1 / 6 : ℝ) * (t₀ - s) ^ (-(7 / 6 : ℝ)))) := by
        convert hsl.congr' ?_ using 2
        · rw [one_mul]; congr 2; norm_num
        · filter_upwards [self_mem_nhdsWithin] with t _
          simp only [slope_def_field, div_eq_inv_mul]
      simpa only [mul_assoc] using hsl'.mul_const (φ s - φ t₀)
  have h2 : Tendsto (fun t : ℝ ↦
      (t - t₀)⁻¹ * ∫ s in Ioo t₀ t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀))
      (𝓝[>] t₀) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h0 : (6 / 5 : ℝ) * C * (t₀ - t₀) ^ ((1 : ℝ) / 6) = 0 := by simp
      rw [← h0]
      exact tendsto_const_nhds.mul (((continuous_id.sub continuous_const).rpow_const
        fun _ ↦ Or.inr (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    filter_upwards [Ioo_mem_nhdsGT ht₀.2] with t ht
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sub_pos.mpr ht.1))]
    have hker_t := hker_of_gt ht.1 ht.2
    have hker_dom : IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (C * (t - t₀) ^ ((1 : ℝ) / 3)))
        (Ioo t₀ t) := by
      have hi : IntervalIntegrable (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ))) volume t₀ t := by
        simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
          (a := 0) (b := t - t₀) (by norm_num)).comp_sub_left t |>.symm
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hi |>.mono_set
        Ioo_subset_Ioc_self).mul_const _
    have hint_le : ‖∫ s in Ioo t₀ t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)‖ ≤
        (6 / 5 : ℝ) * C * (t - t₀) ^ ((7 : ℝ) / 6) := by
      refine (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on_ae (hker_t.mono_set (Ioo_subset_Ioo_left ht₀.1.le)).norm
          hker_dom measurableSet_Ioo ?_).trans ?_)
      · refine Eventually.of_forall fun s hs ↦ ?_
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)]
        have hdiff := hφ.2 t₀ ⟨ht₀.1.le, ht₀.2.le⟩ s
          ⟨ht₀.1.le.trans hs.1.le, hs.2.le.trans ht.2.le⟩
        rw [abs_of_pos (sub_pos.mpr hs.1)] at hdiff
        exact mul_le_mul_of_nonneg_left (hdiff.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_pos.mpr hs.1).le (sub_le_sub_right hs.2.le t₀) (by norm_num))
          hφ.1)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      · rw [integral_mul_const, integral_Ioo_sub_rpow_neg_one_sixth ht.1.le]
        exact (calc (6 / 5 : ℝ) * (t - t₀) ^ ((5 : ℝ) / 6) * (C * (t - t₀) ^ ((1 : ℝ) / 3))
            = (6 / 5 : ℝ) * C * ((t - t₀) ^ ((5 : ℝ) / 6) * (t - t₀) ^ ((1 : ℝ) / 3)) := by ring
          _ = (6 / 5 : ℝ) * C * (t - t₀) ^ ((7 : ℝ) / 6) := by
              rw [← Real.rpow_add (sub_pos.mpr ht.1),
                show (5 : ℝ) / 6 + 1 / 3 = 7 / 6 by norm_num]).le
    calc (t - t₀)⁻¹ * ‖∫ s in Ioo t₀ t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)‖
        ≤ (t - t₀)⁻¹ * ((6 / 5 : ℝ) * C * (t - t₀) ^ ((7 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (sub_pos.mpr ht.1).le)
      _ = (6 / 5 : ℝ) * C * ((t - t₀) ^ (-(1 : ℝ)) * (t - t₀) ^ ((7 : ℝ) / 6)) := by
          rw [← Real.rpow_neg_one]; ring
      _ = (6 / 5 : ℝ) * C * (t - t₀) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_add (sub_pos.mpr ht.1), show -(1 : ℝ) + 7 / 6 = 1 / 6 by norm_num]
  have hsum := h1.add h2
  rw [integral_const_mul, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht₀.2] with t ht
  have hker_t := hker_of_gt ht.1 ht.2
  have hdisj : Disjoint (Ioo (0 : ℝ) t₀) (Ico t₀ t) :=
    disjoint_iff_forall_ne.mpr fun x hx y hy hxy ↦ by linarith [hx.2, hy.1]
  have hsplit : (∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) =
      (∫ s in Ioo (0 : ℝ) t₀, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) +
        ∫ s in Ioo t₀ t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀) := by
    rw [← Set.Ioo_union_Ico_eq_Ioo ht₀.1 ht.1.le,
      setIntegral_union hdisj measurableSet_Ico
        (hker_t.mono_set (Ioo_subset_Ioo_right ht.1.le))
        (hker_t.mono_set (Ico_subset_Ioo_left ht₀.1))]
    congr 1
    exact (setIntegral_congr_set Ioo_ae_eq_Ico).symm
  have hmul_rhs : (t - t₀)⁻¹ *
      ∫ s in Ioo (0 : ℝ) t₀,
        ((t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀) - (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) =
      ∫ s in Ioo (0 : ℝ) t₀,
        (t - t₀)⁻¹ * ((t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀) -
          (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) :=
    (integral_const_mul _ _).symm
  rw [hsplit, add_sub_right_comm, mul_add, ← integral_sub
    (hker_t.mono_set (Ioo_subset_Ioo_right ht.1.le)) hker0, hmul_rhs]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [div_eq_inv_mul]
  ring

private lemma holder_kernel_mid_bound {C t₀ δ ε t : ℝ} {φ : ℝ → ℝ}
    (hφ : IsHolderOn (1 / 3) C 0 2 φ) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 2)
    (hδ_rpow : C * δ ^ ((1 : ℝ) / 6) ≤ ε / 16)
    (hε : 0 < ε) (ha₀_pos : 0 < t₀ - δ)
    (ht : t ∈ Ioo (t₀ - δ / 2) t₀) :
    ‖(t - t₀)⁻¹ *
      ((∫ s in Ioo (t₀ - δ) t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) -
        ∫ s in Ioo (t₀ - δ) t, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀))‖ ≤
      (29 / 5 : ℝ) * C * (t₀ - t) ^ ((1 : ℝ) / 6) + ε / 8 := by
  have hC_nn := hφ.1
  set a₀ := t₀ - δ
  have ha₀_lt_t : a₀ < t := by dsimp [a₀]; linarith [ht.1, ht.2]
  have ht_pos : 0 < t := ha₀_pos.trans ha₀_lt_t
  have ht_lt2 : t < 2 := ht.2.trans ht₀.2
  have hker_t : IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) (Ioo 0 t) :=
    integrableOn_holder_marchaud_kernel_sub_right hφ ht_pos.le ht_lt2.le
  have hker_t0 := (integrableOn_holder_marchaud_kernel hφ ht₀.1.le ht₀.2.le).2
  set b₁ := 2 * t - t₀
  have ha₀_lt_b₁ : a₀ < b₁ := by dsimp [a₀, b₁]; linarith [ht.1, ht.2]
  have hb₁_lt_t : b₁ < t := by dsimp [b₁]; linarith [ht.2]
  have hb₁_pos : 0 < b₁ := ha₀_pos.trans ha₀_lt_b₁
  have hdisj_b₁ : Disjoint (Ioo a₀ b₁) (Ico b₁ t) :=
    disjoint_iff_forall_ne.mpr fun x hx y hy hxy ↦ by linarith [hx.2, hy.1]
  have hsplit_t_b₁ : (∫ s in Ioo a₀ t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) =
      (∫ s in Ioo a₀ b₁, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) +
        ∫ s in Ioo b₁ t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀) := by
    rw [← Set.Ioo_union_Ico_eq_Ioo ha₀_lt_b₁ hb₁_lt_t.le,
      setIntegral_union hdisj_b₁ measurableSet_Ico
        (hker_t.mono_set (Ioo_subset_Ioo ha₀_pos.le hb₁_lt_t.le))
        (hker_t.mono_set (Ico_subset_Ioo_left hb₁_pos))]
    congr 1
    exact (setIntegral_congr_set Ioo_ae_eq_Ico).symm
  have hsplit_t0_b₁ : (∫ s in Ioo a₀ t, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) =
      (∫ s in Ioo a₀ b₁, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) +
        ∫ s in Ioo b₁ t, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀) := by
    rw [← Set.Ioo_union_Ico_eq_Ioo ha₀_lt_b₁ hb₁_lt_t.le,
      setIntegral_union hdisj_b₁ measurableSet_Ico
        (hker_t0.mono_set (Ioo_subset_Ioo ha₀_pos.le (hb₁_lt_t.trans ht.2).le))
        (hker_t0.mono_set (Ico_subset_Ioo hb₁_pos ht.2.le))]
    congr 1
    exact (setIntegral_congr_set Ioo_ae_eq_Ico).symm
  have hpart_left : ‖(t - t₀)⁻¹ *
      ((∫ s in Ioo a₀ b₁, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) -
        ∫ s in Ioo a₀ b₁, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀))‖ ≤
      C * (t₀ - t) ^ ((1 : ℝ) / 6) + ε / 8 := by
    rw [← integral_sub (hker_t.mono_set (Ioo_subset_Ioo ha₀_pos.le hb₁_lt_t.le))
      (hker_t0.mono_set (Ioo_subset_Ioo ha₀_pos.le (hb₁_lt_t.trans ht.2).le)),
      ← integral_const_mul]
    have hcont_dom : ContinuousOn
        (fun s : ℝ ↦ (1 / 6 : ℝ) * (t - s) ^ (-(7 / 6 : ℝ)) *
          (C * (t₀ - t) ^ ((1 : ℝ) / 3) + C * (t - s) ^ ((1 : ℝ) / 3)))
        (Icc a₀ b₁) := by
      have hpos_sub : ∀ s ∈ Icc a₀ b₁, t - s ≠ 0 := fun s hs ↦ by linarith [hs.2, hb₁_lt_t]
      refine ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun s hs ↦ Or.inl (hpos_sub s hs))).mul (continuousOn_const.add
          (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
            fun s hs ↦ Or.inl (hpos_sub s hs)))))
    have hdom_mid : IntegrableOn
        (fun s ↦ (1 / 6 : ℝ) * (t - s) ^ (-(7 / 6 : ℝ)) *
          (C * (t₀ - t) ^ ((1 : ℝ) / 3) + C * (t - s) ^ ((1 : ℝ) / 3)))
        (Ioo a₀ b₁) :=
      hcont_dom.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on_ae
      (((hker_t.mono_set (Ioo_subset_Ioo ha₀_pos.le hb₁_lt_t.le)).sub
        (hker_t0.mono_set (Ioo_subset_Ioo ha₀_pos.le (hb₁_lt_t.trans ht.2).le))).const_mul _).norm
      hdom_mid measurableSet_Ioo ?_).trans ?_)
    · refine Eventually.of_forall fun s hs ↦ ?_
      simp only [Pi.sub_apply]
      have hs_lt_t : s < t := hs.2.trans hb₁_lt_t
      have heq : (t - t₀)⁻¹ *
          ((t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀) - (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) =
          (((t - s) ^ (-(1 / 6 : ℝ)) - (t₀ - s) ^ (-(1 / 6 : ℝ))) / (t - t₀)) * (φ s - φ t₀) := by
        rw [div_eq_inv_mul]; ring
      rw [heq, Real.norm_eq_abs, abs_mul, abs_div, abs_sub_comm t t₀,
        abs_of_pos (sub_pos.mpr ht.2)]
      have hdiff := hφ.2 t₀ ⟨ht₀.1.le, ht₀.2.le⟩ s
        ⟨(ha₀_pos.trans hs.1).le, (hs_lt_t.trans ht.2).le.trans ht₀.2.le⟩
      rw [abs_sub_comm s t₀, abs_of_pos (sub_pos.mpr (hs_lt_t.trans ht.2))] at hdiff
      have hsub13 : (t₀ - s) ^ ((1 : ℝ) / 3) ≤
          (t₀ - t) ^ ((1 : ℝ) / 3) + (t - s) ^ ((1 : ℝ) / 3) := by
        have hpos1 : 0 ≤ t₀ - t := (sub_pos.mpr ht.2).le
        have hpos2 : 0 ≤ t - s := (sub_pos.mpr hs_lt_t).le
        refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
        rw [← Real.rpow_natCast ((t₀ - s) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by linarith),
          show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
        have hc1 : ((t₀ - t) ^ ((1 : ℝ) / 3)) ^ 3 = t₀ - t := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos1,
            show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
        have hc2 : ((t - s) ^ ((1 : ℝ) / 3)) ^ 3 = t - s := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos2,
            show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
        have hx1 : 0 ≤ 3 * ((t₀ - t) ^ ((1 : ℝ) / 3)) ^ 2 * (t - s) ^ ((1 : ℝ) / 3) := by
          positivity
        have hx2 : 0 ≤ 3 * (t₀ - t) ^ ((1 : ℝ) / 3) * ((t - s) ^ ((1 : ℝ) / 3)) ^ 2 := by
          positivity
        calc t₀ - s = (t₀ - t) + (t - s) := by ring
          _ ≤ ((t₀ - t) ^ ((1 : ℝ) / 3)) ^ 3 +
                3 * ((t₀ - t) ^ ((1 : ℝ) / 3)) ^ 2 * (t - s) ^ ((1 : ℝ) / 3) +
                3 * (t₀ - t) ^ ((1 : ℝ) / 3) * ((t - s) ^ ((1 : ℝ) / 3)) ^ 2 +
                ((t - s) ^ ((1 : ℝ) / 3)) ^ 3 := by linarith
          _ = ((t₀ - t) ^ ((1 : ℝ) / 3) + (t - s) ^ ((1 : ℝ) / 3)) ^ 3 := by ring
      have hts_pos : 0 < t - s := sub_pos.mpr hs_lt_t
      have ht₀t_pos : 0 < t₀ - t := sub_pos.mpr ht.2
      calc |(t - s) ^ (-(1 / 6 : ℝ)) - (t₀ - s) ^ (-(1 / 6 : ℝ))| / (t₀ - t) * |φ s - φ t₀|
          ≤ ((1 / 6 : ℝ) * (t - s) ^ (-(7 / 6 : ℝ)) * (t₀ - t)) / (t₀ - t) *
              (C * ((t₀ - t) ^ ((1 : ℝ) / 3) + (t - s) ^ ((1 : ℝ) / 3))) :=
            mul_le_mul
              (div_le_div_of_nonneg_right (rpow_neg_one_sixth_sub_le_left hs_lt_t ht.2)
                ht₀t_pos.le)
              (hdiff.trans (mul_le_mul_of_nonneg_left hsub13 hC_nn))
              (abs_nonneg _) (by positivity)
        _ = (1 / 6 : ℝ) * (t - s) ^ (-(7 / 6 : ℝ)) *
              (C * (t₀ - t) ^ ((1 : ℝ) / 3) + C * (t - s) ^ ((1 : ℝ) / 3)) := by
            have ht0 : t₀ - t ≠ 0 := ht₀t_pos.ne'
            field_simp [ht0]
    · have hi1 : IntervalIntegrable (fun s ↦ (t - s) ^ (-(7 / 6 : ℝ))) volume a₀ b₁ :=
        ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ by
          rw [uIcc_of_le ha₀_lt_b₁.le] at hs
          exact Or.inl (by
            dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2, hb₁_lt_t])).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s ↦ (t - s) ^ (-(5 / 6 : ℝ))) volume a₀ b₁ :=
        ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ by
          rw [uIcc_of_le ha₀_lt_b₁.le] at hs
          exact Or.inl (by
            dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2, hb₁_lt_t])).intervalIntegrable
      have hcongr : (∫ s in Ioo a₀ b₁, (1 / 6 : ℝ) * (t - s) ^ (-(7 / 6 : ℝ)) *
          (C * (t₀ - t) ^ ((1 : ℝ) / 3) + C * (t - s) ^ ((1 : ℝ) / 3))) =
          ∫ s in Ioo a₀ b₁,
            ((1 / 6 : ℝ) * C * (t₀ - t) ^ ((1 : ℝ) / 3) * (t - s) ^ (-(7 / 6 : ℝ)) +
              (1 / 6 : ℝ) * C * (t - s) ^ (-(5 / 6 : ℝ))) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hs_lt_t : s < t := hs.2.trans hb₁_lt_t
        calc (1 / 6 : ℝ) * (t - s) ^ (-(7 / 6 : ℝ)) *
              (C * (t₀ - t) ^ ((1 : ℝ) / 3) + C * (t - s) ^ ((1 : ℝ) / 3))
            = (1 / 6 : ℝ) * C * (t₀ - t) ^ ((1 : ℝ) / 3) * (t - s) ^ (-(7 / 6 : ℝ)) +
                (1 / 6 : ℝ) * C * ((t - s) ^ (-(7 / 6 : ℝ)) * (t - s) ^ ((1 : ℝ) / 3)) := by
              ring
          _ = _ := by
              rw [← Real.rpow_add (sub_pos.mpr hs_lt_t),
                show -(7 / 6 : ℝ) + 1 / 3 = -(5 / 6 : ℝ) by norm_num]
      have h0_not_mem : (0 : ℝ) ∉ uIcc (t - b₁) (t - a₀) := by
        rw [uIcc_of_le (by linarith [ha₀_lt_b₁])]
        rintro ⟨h1, _⟩; linarith [hb₁_lt_t]
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha₀_lt_b₁.le,
        intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ (-(7 / 6 : ℝ))) t,
        intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ (-(5 / 6 : ℝ))) t,
        integral_rpow (Or.inr ⟨by norm_num, h0_not_mem⟩),
        integral_rpow (Or.inr ⟨by norm_num, h0_not_mem⟩),
        show -(7 / 6 : ℝ) + 1 = -(1 / 6 : ℝ) by norm_num,
        show -(5 / 6 : ℝ) + 1 = 1 / 6 by norm_num]
      have htb₁ : t - b₁ = t₀ - t := by dsimp [b₁]; ring
      have hpow_pos : (t - a₀) ^ ((1 : ℝ) / 6) ≤ δ ^ ((1 : ℝ) / 6) :=
        Real.rpow_le_rpow (sub_pos.mpr ha₀_lt_t).le (by dsimp [a₀]; linarith [ht.2]) (by norm_num)
      have hnn1 : 0 ≤ C * (t₀ - t) ^ ((1 : ℝ) / 3) * (t - a₀) ^ (-(1 / 6 : ℝ)) :=
        mul_nonneg (mul_nonneg hC_nn (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))
          (Real.rpow_nonneg (sub_pos.mpr ha₀_lt_t).le _)
      have hnn2 : 0 ≤ C * (t - b₁) ^ ((1 : ℝ) / 6) :=
        mul_nonneg hC_nn (Real.rpow_nonneg (sub_pos.mpr hb₁_lt_t).le _)
      have htermA : (1 / 6 : ℝ) * C * (t₀ - t) ^ ((1 : ℝ) / 3) *
          (((t - a₀) ^ (-(1 / 6 : ℝ)) - (t - b₁) ^ (-(1 / 6 : ℝ))) / -(1 / 6 : ℝ)) ≤
          C * (t₀ - t) ^ ((1 : ℝ) / 6) := by
        calc (1 / 6 : ℝ) * C * (t₀ - t) ^ ((1 : ℝ) / 3) *
              (((t - a₀) ^ (-(1 / 6 : ℝ)) - (t - b₁) ^ (-(1 / 6 : ℝ))) / -(1 / 6 : ℝ))
            = C * (t₀ - t) ^ ((1 : ℝ) / 3) * (t - b₁) ^ (-(1 / 6 : ℝ)) -
                C * (t₀ - t) ^ ((1 : ℝ) / 3) * (t - a₀) ^ (-(1 / 6 : ℝ)) := by ring
          _ ≤ C * (t₀ - t) ^ ((1 : ℝ) / 3) * (t - b₁) ^ (-(1 / 6 : ℝ)) := by linarith
          _ = C * ((t₀ - t) ^ ((1 : ℝ) / 3) * (t₀ - t) ^ (-(1 / 6 : ℝ))) := by rw [htb₁]; ring
          _ = C * (t₀ - t) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_add (sub_pos.mpr ht.2),
                show (1 : ℝ) / 3 + -(1 / 6 : ℝ) = 1 / 6 by norm_num]
      have htermB : (1 / 6 : ℝ) * C *
          (((t - a₀) ^ ((1 : ℝ) / 6) - (t - b₁) ^ ((1 : ℝ) / 6)) / (1 / 6 : ℝ)) ≤ ε / 8 := by
        calc (1 / 6 : ℝ) * C *
              (((t - a₀) ^ ((1 : ℝ) / 6) - (t - b₁) ^ ((1 : ℝ) / 6)) / (1 / 6 : ℝ))
            = C * (t - a₀) ^ ((1 : ℝ) / 6) - C * (t - b₁) ^ ((1 : ℝ) / 6) := by ring
          _ ≤ C * (t - a₀) ^ ((1 : ℝ) / 6) := by linarith
          _ ≤ C * δ ^ ((1 : ℝ) / 6) := mul_le_mul_of_nonneg_left hpow_pos hC_nn
          _ ≤ ε / 16 := hδ_rpow
          _ ≤ ε / 8 := by linarith
      linarith
  have hpart_right : ‖(t - t₀)⁻¹ *
      ((∫ s in Ioo b₁ t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) -
        ∫ s in Ioo b₁ t, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀))‖ ≤
      (24 / 5 : ℝ) * C * (t₀ - t) ^ ((1 : ℝ) / 6) := by
    rw [← integral_sub (hker_t.mono_set (Ioo_subset_Ioo_left hb₁_pos.le))
      (hker_t0.mono_set (Ioo_subset_Ioo hb₁_pos.le ht.2.le)),
      norm_mul, Real.norm_eq_abs, abs_inv, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
    have hdom_r : IntegrableOn
        (fun s ↦ 4 * C * (t₀ - t) ^ ((1 : ℝ) / 3) * (t - s) ^ (-(1 / 6 : ℝ))) (Ioo b₁ t) := by
      have hi : IntervalIntegrable (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ))) volume b₁ t := by
        simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
          (a := 0) (b := t - b₁) (by norm_num)).comp_sub_left t |>.symm
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb₁_lt_t.le).mp hi |>.mono_set
        Ioo_subset_Ioc_self).const_mul _
    have hint_r : ‖∫ s in Ioo b₁ t,
        ((t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀) -
          (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀))‖ ≤
        (24 / 5 : ℝ) * C * (t₀ - t) ^ ((7 : ℝ) / 6) := by
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on_ae
        ((hker_t.mono_set (Ioo_subset_Ioo_left hb₁_pos.le)).sub
          (hker_t0.mono_set (Ioo_subset_Ioo hb₁_pos.le ht.2.le))).norm
        hdom_r measurableSet_Ioo ?_).trans ?_)
      · refine Eventually.of_forall fun s hs ↦ ?_
        simp only [Pi.sub_apply]
        have hs_lt_t₀ : s < t₀ := hs.2.trans ht.2
        have hdiff := hφ.2 t₀ ⟨ht₀.1.le, ht₀.2.le⟩ s
          ⟨(hb₁_pos.trans hs.1).le, hs_lt_t₀.le.trans ht₀.2.le⟩
        rw [abs_sub_comm s t₀, abs_of_pos (sub_pos.mpr hs_lt_t₀)] at hdiff
        have ht₀s_le : (t₀ - s) ^ ((1 : ℝ) / 3) ≤ 2 * (t₀ - t) ^ ((1 : ℝ) / 3) := by
          calc (t₀ - s) ^ ((1 : ℝ) / 3) ≤ (2 * (t₀ - t)) ^ ((1 : ℝ) / 3) :=
                Real.rpow_le_rpow (sub_pos.mpr hs_lt_t₀).le (by dsimp [b₁] at hs; linarith [hs.1])
                  (by norm_num)
            _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * (t₀ - t) ^ ((1 : ℝ) / 3) :=
                Real.mul_rpow (by norm_num) (sub_pos.mpr ht.2).le
            _ ≤ 2 * (t₀ - t) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right
                ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (by norm_num : (1 : ℝ) / 3 ≤ 1)).trans_eq (Real.rpow_one 2))
                (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
        have hker_le : (t₀ - s) ^ (-(1 / 6 : ℝ)) ≤ (t - s) ^ (-(1 / 6 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2) (by linarith [ht.2]) (by norm_num)
        calc ‖(t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀) -
                (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)‖
            ≤ |(t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)| +
                |(t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)| := abs_sub _ _
          _ = ((t - s) ^ (-(1 / 6 : ℝ)) + (t₀ - s) ^ (-(1 / 6 : ℝ))) * |φ s - φ t₀| := by
              rw [abs_mul, abs_mul,
                abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _),
                abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs_lt_t₀).le _)]
              ring
          _ ≤ (2 * (t - s) ^ (-(1 / 6 : ℝ))) * (C * (2 * (t₀ - t) ^ ((1 : ℝ) / 3))) :=
              mul_le_mul (by linarith) (hdiff.trans (mul_le_mul_of_nonneg_left ht₀s_le hC_nn))
                (abs_nonneg _)
                (mul_nonneg (by norm_num) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
          _ = 4 * C * (t₀ - t) ^ ((1 : ℝ) / 3) * (t - s) ^ (-(1 / 6 : ℝ)) := by ring
      · rw [integral_const_mul, integral_Ioo_sub_rpow_neg_one_sixth hb₁_lt_t.le,
          show t - b₁ = t₀ - t by dsimp [b₁]; ring]
        calc 4 * C * (t₀ - t) ^ ((1 : ℝ) / 3) * ((6 / 5 : ℝ) * (t₀ - t) ^ ((5 : ℝ) / 6))
            = (24 / 5 : ℝ) * C * ((t₀ - t) ^ ((1 : ℝ) / 3) * (t₀ - t) ^ ((5 : ℝ) / 6)) := by ring
          _ = (24 / 5 : ℝ) * C * (t₀ - t) ^ ((7 : ℝ) / 6) := by
              rw [← Real.rpow_add (sub_pos.mpr ht.2),
                show (1 : ℝ) / 3 + 5 / 6 = 7 / 6 by norm_num]
          _ ≤ (24 / 5 : ℝ) * C * (t₀ - t) ^ ((7 : ℝ) / 6) := le_rfl
    calc (t₀ - t)⁻¹ * ‖∫ s in Ioo b₁ t,
          ((t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀) -
            (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀))‖
        ≤ (t₀ - t)⁻¹ * ((24 / 5 : ℝ) * C * (t₀ - t) ^ ((7 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left hint_r (inv_nonneg.mpr (sub_pos.mpr ht.2).le)
      _ = (24 / 5 : ℝ) * C * ((t₀ - t) ^ (-(1 : ℝ)) * (t₀ - t) ^ ((7 : ℝ) / 6)) := by
          rw [← Real.rpow_neg_one]; ring
      _ = (24 / 5 : ℝ) * C * (t₀ - t) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_add (sub_pos.mpr ht.2), show -(1 : ℝ) + 7 / 6 = 1 / 6 by norm_num]
  rw [hsplit_t_b₁, hsplit_t0_b₁]
  have halg_b₁ : (t - t₀)⁻¹ *
      (((∫ s in Ioo a₀ b₁, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) +
          ∫ s in Ioo b₁ t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) -
        ((∫ s in Ioo a₀ b₁, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) +
          ∫ s in Ioo b₁ t, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀))) =
      (t - t₀)⁻¹ * ((∫ s in Ioo a₀ b₁, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) -
        ∫ s in Ioo a₀ b₁, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) +
      (t - t₀)⁻¹ * ((∫ s in Ioo b₁ t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) -
        ∫ s in Ioo b₁ t, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) := by ring
  rw [halg_b₁]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (C * (t₀ - t) ^ ((1 : ℝ) / 6) + ε / 8) +
          (24 / 5 : ℝ) * C * (t₀ - t) ^ ((1 : ℝ) / 6) := add_le_add hpart_left hpart_right
    _ = (29 / 5 : ℝ) * C * (t₀ - t) ^ ((1 : ℝ) / 6) + ε / 8 := by ring

private lemma tendsto_holder_kernel_sub_left {C t₀ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsHolderOn (1 / 3) C 0 2 φ) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 2) :
    Tendsto (fun t : ℝ ↦ (t - t₀)⁻¹ *
      ((∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) -
        ∫ s in Ioo (0 : ℝ) t₀, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)))
      (𝓝[<] t₀)
      (𝓝 (-(1 / 6 : ℝ) * ∫ s in Ioo (0 : ℝ) t₀, (t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀))) := by
  have hC_nn := hφ.1
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C₁ : ℝ := C + 1
  have hC₁ : 0 < C₁ := by linarith
  set δ : ℝ := min (t₀ / 2) ((ε / (16 * C₁)) ^ (6 : ℝ))
  have hδ_pos : 0 < δ := lt_min (by linarith [ht₀.1])
    (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
  have hδ_rpow : C * δ ^ ((1 : ℝ) / 6) ≤ ε / 16 := by
    have h1 : δ ^ ((1 : ℝ) / 6) ≤ ε / (16 * C₁) := by
      calc δ ^ ((1 : ℝ) / 6) ≤ ((ε / (16 * C₁)) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) :=
            Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) (by norm_num)
        _ = ε / (16 * C₁) := by
            rw [← Real.rpow_mul (div_pos hε (by positivity)).le]
            norm_num
    calc C * δ ^ ((1 : ℝ) / 6) ≤ C₁ * (ε / (16 * C₁)) :=
          mul_le_mul (by linarith) h1 (Real.rpow_nonneg hδ_pos.le _) hC₁.le
      _ = ε / 16 := by field_simp [hC₁.ne']
  set a₀ : ℝ := t₀ - δ
  have ha₀_pos : 0 < a₀ := by
    dsimp [a₀]; linarith [ht₀.1, min_le_left (t₀ / 2) ((ε / (16 * C₁)) ^ (6 : ℝ))]
  have ha₀_lt : a₀ < t₀ := by dsimp [a₀]; linarith
  have hker_t0 := (integrableOn_holder_marchaud_kernel hφ ht₀.1.le ht₀.2.le).2
  have hker1_t0 := (integrableOn_holder_marchaud_kernel hφ ht₀.1.le ht₀.2.le).1
  have hdom_a0 : IntegrableOn
      (fun s ↦ (1 / 6 : ℝ) * (δ / 2) ^ (-(7 / 6 : ℝ)) * (C * (t₀ - s) ^ ((1 : ℝ) / 3)))
      (Ioo 0 a₀) := by
    have hcont : ContinuousOn
        (fun s ↦ (1 / 6 : ℝ) * (δ / 2) ^ (-(7 / 6 : ℝ)) * (C * (t₀ - s) ^ ((1 : ℝ) / 3)))
        (Icc 0 a₀) :=
      continuousOn_const.mul (continuousOn_const.mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num)))
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h1 : Tendsto (fun t : ℝ ↦
      ∫ s in Ioo (0 : ℝ) a₀,
        (((t - s) ^ (-(1 / 6 : ℝ)) - (t₀ - s) ^ (-(1 / 6 : ℝ))) / (t - t₀)) * (φ s - φ t₀))
      (𝓝[<] t₀)
      (𝓝 (∫ s in Ioo (0 : ℝ) a₀, -(1 / 6 : ℝ) * ((t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ (1 / 6 : ℝ) * (δ / 2) ^ (-(7 / 6 : ℝ)) * (C * (t₀ - s) ^ ((1 : ℝ) / 3)))
      ?_ ?_ hdom_a0 ?_
    · filter_upwards [Ioo_mem_nhdsLT (show t₀ - δ / 2 < t₀ by linarith)] with t ht
      have ht_pos : 0 < t := by dsimp [a₀] at ha₀_pos; linarith [ht.1]
      have ht_lt2 : t < 2 := ht.2.trans ht₀.2
      have hker_t := integrableOn_holder_marchaud_kernel_sub_right (t₀ := t₀) hφ ht_pos.le ht_lt2.le
      exact (((hker_t.mono_set (Ioo_subset_Ioo_right (by dsimp [a₀]; linarith [ht.1]))).sub
        (hker_t0.mono_set (Ioo_subset_Ioo_right ha₀_lt.le))).div_const (t - t₀)).congr
        (Eventually.of_forall fun s ↦ by simp only [Pi.sub_apply]; ring)
        |>.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT (show t₀ - δ / 2 < t₀ by linarith)] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_sub_comm t t₀, abs_of_pos (sub_pos.mpr ht.2)]
      have hts_ge : δ / 2 ≤ t - s := by dsimp [a₀] at hs; linarith [hs.2, ht.1]
      have hts_pos : 0 < t - s := by dsimp [a₀] at hs; linarith [hs.2, ht.1]
      have hs_lt_t : s < t := sub_pos.mp hts_pos
      have ht₀t_pos : 0 < t₀ - t := sub_pos.mpr ht.2
      have hdiff := hφ.2 t₀ ⟨ht₀.1.le, ht₀.2.le⟩ s ⟨hs.1.le, (hs.2.trans ha₀_lt).le.trans ht₀.2.le⟩
      rw [abs_sub_comm s t₀, abs_of_pos (sub_pos.mpr (hs.2.trans ha₀_lt))] at hdiff
      have hpow_le : (t - s) ^ (-(7 / 6 : ℝ)) ≤ (δ / 2) ^ (-(7 / 6 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hts_ge (by norm_num)
      calc |(t - s) ^ (-(1 / 6 : ℝ)) - (t₀ - s) ^ (-(1 / 6 : ℝ))| / (t₀ - t) * |φ s - φ t₀|
          ≤ ((1 / 6 : ℝ) * (t - s) ^ (-(7 / 6 : ℝ)) * (t₀ - t)) / (t₀ - t) *
              (C * (t₀ - s) ^ ((1 : ℝ) / 3)) :=
            mul_le_mul
              (div_le_div_of_nonneg_right
                (rpow_neg_one_sixth_sub_le_left hs_lt_t ht.2)
                ht₀t_pos.le)
              hdiff (abs_nonneg _) (by positivity)
        _ = (1 / 6 : ℝ) * (t - s) ^ (-(7 / 6 : ℝ)) * (C * (t₀ - s) ^ ((1 : ℝ) / 3)) := by
            have ht0 : t₀ - t ≠ 0 := ht₀t_pos.ne'
            field_simp [ht0]
        _ ≤ (1 / 6 : ℝ) * (δ / 2) ^ (-(7 / 6 : ℝ)) * (C * (t₀ - s) ^ ((1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
              (mul_nonneg hC_nn (Real.rpow_nonneg (sub_pos.mpr (hs.2.trans ha₀_lt)).le _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hd : HasDerivAt (fun x : ℝ ↦ (x - s) ^ (-(1 / 6 : ℝ)))
          (1 * (-(1 / 6 : ℝ)) * (t₀ - s) ^ (-(1 / 6 : ℝ) - 1)) t₀ :=
        ((hasDerivAt_id' t₀).sub_const s).rpow_const (Or.inl (sub_pos.mpr (hs.2.trans ha₀_lt)).ne')
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono t₀ (s := Iio t₀) (t := {t₀}ᶜ) fun _ hx ↦ ne_of_lt hx)
      have hsl' : Tendsto (fun t : ℝ ↦
          ((t - s) ^ (-(1 / 6 : ℝ)) - (t₀ - s) ^ (-(1 / 6 : ℝ))) / (t - t₀))
          (𝓝[<] t₀) (𝓝 (-(1 / 6 : ℝ) * (t₀ - s) ^ (-(7 / 6 : ℝ)))) := by
        convert hsl.congr' ?_ using 2
        · rw [one_mul]; congr 2; norm_num
        · filter_upwards [self_mem_nhdsWithin] with t _
          simp only [slope_def_field, div_eq_inv_mul]
      simpa only [mul_assoc] using hsl'.mul_const (φ s - φ t₀)
  have h1_ball := Metric.tendsto_nhds.mp h1 (ε / 4) (by positivity)
  have htail_t0 : ‖-(1 / 6 : ℝ) * ∫ s in Ioo a₀ t₀, (t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀)‖ ≤
      ε / 8 := by
    rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    have hdom : IntegrableOn (fun s ↦ C * (t₀ - s) ^ (-(5 / 6 : ℝ))) (Ioo a₀ t₀) := by
      have hi : IntervalIntegrable (fun s ↦ (t₀ - s) ^ (-(5 / 6 : ℝ))) volume a₀ t₀ := by
        simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
          (a := 0) (b := t₀ - a₀) (by norm_num)).comp_sub_left t₀ |>.symm
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha₀_lt.le).mp hi |>.mono_set
        Ioo_subset_Ioc_self).const_mul C
    have hint_le : ‖∫ s in Ioo a₀ t₀, (t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀)‖ ≤
        6 * C * δ ^ ((1 : ℝ) / 6) := by
      refine (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on_ae (hker1_t0.mono_set (Ioo_subset_Ioo_left ha₀_pos.le)).norm
          hdom measurableSet_Ioo ?_).trans ?_)
      · refine Eventually.of_forall fun s hs ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)]
        have hdiff := hφ.2 t₀ ⟨ht₀.1.le, ht₀.2.le⟩ s
          ⟨(ha₀_pos.trans hs.1).le, hs.2.le.trans ht₀.2.le⟩
        rw [abs_sub_comm s t₀, abs_of_pos (sub_pos.mpr hs.2)] at hdiff
        calc (t₀ - s) ^ (-(7 / 6 : ℝ)) * |φ s - φ t₀|
            ≤ (t₀ - s) ^ (-(7 / 6 : ℝ)) * (C * (t₀ - s) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
          _ = C * ((t₀ - s) ^ (-(7 / 6 : ℝ)) * (t₀ - s) ^ ((1 : ℝ) / 3)) := by ring
          _ = C * (t₀ - s) ^ (-(5 / 6 : ℝ)) := by
              rw [← Real.rpow_add (sub_pos.mpr hs.2),
                show -(7 / 6 : ℝ) + 1 / 3 = -(5 / 6 : ℝ) by norm_num]
      · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ha₀_lt.le,
          intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ (-(5 / 6 : ℝ))) t₀,
          sub_self, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
          show -(5 / 6 : ℝ) + 1 = 1 / 6 by norm_num, show t₀ - a₀ = δ by dsimp [a₀]; ring]
        ring_nf; exact le_rfl
    calc (1 / 6 : ℝ) * ‖∫ s in Ioo a₀ t₀, (t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀)‖
        ≤ (1 / 6 : ℝ) * (6 * C * δ ^ ((1 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left hint_le (by norm_num)
      _ = C * δ ^ ((1 : ℝ) / 6) := by ring
      _ ≤ ε / 16 := hδ_rpow
      _ ≤ ε / 8 := by linarith
  have h2_lim : Tendsto (fun t : ℝ ↦
      (t - t₀)⁻¹ * ∫ s in Ioo t t₀, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀))
      (𝓝[<] t₀) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h0 : (6 / 5 : ℝ) * C * (t₀ - t₀) ^ ((1 : ℝ) / 6) = 0 := by simp
      rw [← h0]
      exact tendsto_const_nhds.mul (((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    filter_upwards [Ioo_mem_nhdsLT ht₀.1] with t ht
    rw [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
    have hdom : IntegrableOn (fun s ↦ (t₀ - s) ^ (-(1 / 6 : ℝ)) * (C * (t₀ - t) ^ ((1 : ℝ) / 3)))
        (Ioo t t₀) := by
      have hi : IntervalIntegrable (fun s ↦ (t₀ - s) ^ (-(1 / 6 : ℝ))) volume t t₀ := by
        simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
          (a := 0) (b := t₀ - t) (by norm_num)).comp_sub_left t₀ |>.symm
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2.le).mp hi |>.mono_set
        Ioo_subset_Ioc_self).mul_const _
    have hint_le : ‖∫ s in Ioo t t₀, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)‖ ≤
        (6 / 5 : ℝ) * C * (t₀ - t) ^ ((7 : ℝ) / 6) := by
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on_ae
        (hker_t0.mono_set (Ioo_subset_Ioo_left ht.1.le)).norm hdom measurableSet_Ioo ?_).trans ?_)
      · refine Eventually.of_forall fun s hs ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)]
        have hdiff := hφ.2 t₀ ⟨ht₀.1.le, ht₀.2.le⟩ s
          ⟨(ht.1.trans hs.1).le, hs.2.le.trans ht₀.2.le⟩
        rw [abs_sub_comm s t₀, abs_of_pos (sub_pos.mpr hs.2)] at hdiff
        exact mul_le_mul_of_nonneg_left (hdiff.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_pos.mpr hs.2).le (sub_le_sub_left hs.1.le t₀) (by norm_num))
          hφ.1)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      · rw [integral_mul_const, integral_Ioo_sub_rpow_neg_one_sixth ht.2.le]
        exact (calc (6 / 5 : ℝ) * (t₀ - t) ^ ((5 : ℝ) / 6) * (C * (t₀ - t) ^ ((1 : ℝ) / 3))
            = (6 / 5 : ℝ) * C * ((t₀ - t) ^ ((5 : ℝ) / 6) * (t₀ - t) ^ ((1 : ℝ) / 3)) := by ring
          _ = (6 / 5 : ℝ) * C * (t₀ - t) ^ ((7 : ℝ) / 6) := by
              rw [← Real.rpow_add (sub_pos.mpr ht.2),
                show (5 : ℝ) / 6 + 1 / 3 = 7 / 6 by norm_num]).le
    calc (t₀ - t)⁻¹ * ‖∫ s in Ioo t t₀, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)‖
        ≤ (t₀ - t)⁻¹ * ((6 / 5 : ℝ) * C * (t₀ - t) ^ ((7 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (sub_pos.mpr ht.2).le)
      _ = (6 / 5 : ℝ) * C * ((t₀ - t) ^ (-(1 : ℝ)) * (t₀ - t) ^ ((7 : ℝ) / 6)) := by
          rw [← Real.rpow_neg_one]; ring
      _ = (6 / 5 : ℝ) * C * (t₀ - t) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_add (sub_pos.mpr ht.2), show -(1 : ℝ) + 7 / 6 = 1 / 6 by norm_num]
  have h2_ball := Metric.tendsto_nhds.mp h2_lim (ε / 4) (by positivity)
  have h3_lim : Tendsto (fun t : ℝ ↦ (29 / 5 : ℝ) * C * (t₀ - t) ^ ((1 : ℝ) / 6))
      (𝓝[<] t₀) (𝓝 0) := by
    have h0 : (29 / 5 : ℝ) * C * (t₀ - t₀) ^ ((1 : ℝ) / 6) = 0 := by simp
    rw [← h0]
    exact tendsto_const_nhds.mul (((continuous_const.sub continuous_id).rpow_const
      fun _ ↦ Or.inr (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have h3_ball := Metric.tendsto_nhds.mp h3_lim (ε / 4) (by positivity)
  filter_upwards [Ioo_mem_nhdsLT (show t₀ - δ / 2 < t₀ by linarith),
    h1_ball, h2_ball, h3_ball] with t ht hb1 hb2 hb3
  have ha₀_lt_t : a₀ < t := by dsimp [a₀]; linarith [ht.1]
  have ht_pos : 0 < t := ha₀_pos.trans ha₀_lt_t
  have ht_lt2 : t < 2 := ht.2.trans ht₀.2
  have hker_t : IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) (Ioo 0 t) := by
    have heq : (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) =
        fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t) +
          (t - s) ^ (-(1 / 6 : ℝ)) * (φ t - φ t₀) := by
      funext s; ring
    have hc : IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (φ t - φ t₀)) (Ioo 0 t) := by
      have hi : IntervalIntegrable (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ))) volume 0 t := by
        simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
          (a := 0) (b := t - 0) (by norm_num)).comp_sub_left t |>.symm
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp hi |>.mono_set
        Ioo_subset_Ioc_self).mul_const (φ t - φ t₀)
    rw [heq]
    exact (integrableOn_holder_marchaud_kernel hφ ht_pos.le ht_lt2.le).2.add hc
  have hdisj1 : Disjoint (Ioo (0 : ℝ) a₀) (Ico a₀ t₀) :=
    disjoint_iff_forall_ne.mpr fun x hx y hy hxy ↦ by linarith [hx.2, hy.1]
  have hdisj2 : Disjoint (Ioo a₀ t) (Ico t t₀) :=
    disjoint_iff_forall_ne.mpr fun x hx y hy hxy ↦ by linarith [hx.2, hy.1]
  have hdisj3 : Disjoint (Ioo (0 : ℝ) a₀) (Ico a₀ t) :=
    disjoint_iff_forall_ne.mpr fun x hx y hy hxy ↦ by linarith [hx.2, hy.1]
  have hsplit_t0_a0 : (∫ s in Ioo (0 : ℝ) t₀, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) =
      (∫ s in Ioo (0 : ℝ) a₀, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) +
        ∫ s in Ioo a₀ t₀, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀) := by
    rw [← Set.Ioo_union_Ico_eq_Ioo ha₀_pos ha₀_lt.le,
      setIntegral_union hdisj1 measurableSet_Ico
        (hker_t0.mono_set (Ioo_subset_Ioo_right ha₀_lt.le))
        (hker_t0.mono_set (Ico_subset_Ioo_left ha₀_pos))]
    congr 1
    exact (setIntegral_congr_set Ioo_ae_eq_Ico).symm
  have hsplit_t0_mid : (∫ s in Ioo a₀ t₀, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) =
      (∫ s in Ioo a₀ t, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) +
        ∫ s in Ioo t t₀, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀) := by
    rw [← Set.Ioo_union_Ico_eq_Ioo ha₀_lt_t ht.2.le,
      setIntegral_union hdisj2 measurableSet_Ico
        (hker_t0.mono_set (Ioo_subset_Ioo ha₀_pos.le ht.2.le))
        (hker_t0.mono_set (Ico_subset_Ioo_left ht_pos))]
    congr 1
    exact (setIntegral_congr_set Ioo_ae_eq_Ico).symm
  have hsplit_t : (∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) =
      (∫ s in Ioo (0 : ℝ) a₀, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) +
        ∫ s in Ioo a₀ t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀) := by
    rw [← Set.Ioo_union_Ico_eq_Ioo ha₀_pos ha₀_lt_t.le,
      setIntegral_union hdisj3 measurableSet_Ico
        (hker_t.mono_set (Ioo_subset_Ioo_right ha₀_lt_t.le))
        (hker_t.mono_set (Ico_subset_Ioo_left ha₀_pos))]
    congr 1
    exact (setIntegral_congr_set Ioo_ae_eq_Ico).symm
  have hsplit_lim : (-(1 / 6 : ℝ) * ∫ s in Ioo (0 : ℝ) t₀,
      (t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀)) =
      (∫ s in Ioo (0 : ℝ) a₀, -(1 / 6 : ℝ) * ((t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀))) +
        (-(1 / 6 : ℝ) * ∫ s in Ioo a₀ t₀, (t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀)) := by
    rw [← Set.Ioo_union_Ico_eq_Ioo ha₀_pos ha₀_lt.le,
      setIntegral_union hdisj1 measurableSet_Ico
        (hker1_t0.mono_set (Ioo_subset_Ioo_right ha₀_lt.le))
        (hker1_t0.mono_set (Ico_subset_Ioo_left ha₀_pos)),
      integral_const_mul, mul_add]
    congr 2
    exact (setIntegral_congr_set Ioo_ae_eq_Ico).symm
  have hmid_bound : ‖(t - t₀)⁻¹ *
      ((∫ s in Ioo a₀ t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) -
        ∫ s in Ioo a₀ t, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀))‖ ≤
      (29 / 5 : ℝ) * C * (t₀ - t) ^ ((1 : ℝ) / 6) + ε / 8 :=
    holder_kernel_mid_bound hφ ht₀ hδ_rpow hε ha₀_pos ht
  have h1_eq : (t - t₀)⁻¹ *
      ((∫ s in Ioo (0 : ℝ) a₀, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) -
        ∫ s in Ioo (0 : ℝ) a₀, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) =
      ∫ s in Ioo (0 : ℝ) a₀,
        (((t - s) ^ (-(1 / 6 : ℝ)) - (t₀ - s) ^ (-(1 / 6 : ℝ))) / (t - t₀)) * (φ s - φ t₀) := by
    rw [← integral_sub (hker_t.mono_set (Ioo_subset_Ioo_right ha₀_lt_t.le))
      (hker_t0.mono_set (Ioo_subset_Ioo_right ha₀_lt.le)), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [div_eq_inv_mul]; ring
  have hb3_nn : 0 ≤ (29 / 5 : ℝ) * C * (t₀ - t) ^ ((1 : ℝ) / 6) :=
    mul_nonneg (mul_nonneg (by norm_num) hC_nn) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
  rw [Real.dist_eq] at hb1 hb2 hb3 ⊢
  rw [sub_zero] at hb2
  rw [sub_zero, abs_of_nonneg hb3_nn] at hb3
  rw [hsplit_t, hsplit_t0_a0, hsplit_t0_mid, hsplit_lim]
  set T1 := (∫ s in Ioo (0 : ℝ) a₀,
      (((t - s) ^ (-(1 / 6 : ℝ)) - (t₀ - s) ^ (-(1 / 6 : ℝ))) / (t - t₀)) * (φ s - φ t₀)) -
    ∫ s in Ioo (0 : ℝ) a₀, -(1 / 6 : ℝ) * ((t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀))
  set T2 := (t - t₀)⁻¹ *
    ((∫ s in Ioo a₀ t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) -
      ∫ s in Ioo a₀ t, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀))
  set T3 := (t - t₀)⁻¹ * ∫ s in Ioo t t₀, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)
  set T4 := -(1 / 6 : ℝ) * ∫ s in Ioo a₀ t₀, (t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀)
  have hdecomp :
      (t - t₀)⁻¹ *
          ((∫ s in Ioo (0 : ℝ) a₀, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) +
              (∫ s in Ioo a₀ t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) -
            ((∫ s in Ioo (0 : ℝ) a₀, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) +
              ((∫ s in Ioo a₀ t, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) +
                ∫ s in Ioo t t₀, (t₀ - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)))) -
        ((∫ s in Ioo (0 : ℝ) a₀, -(1 / 6 : ℝ) * ((t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀))) +
          (-(1 / 6 : ℝ) * ∫ s in Ioo a₀ t₀, (t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀))) =
      T1 + T2 - T3 - T4 := by
    dsimp only [T1, T2, T3, T4]; rw [← h1_eq]; ring
  rw [hdecomp]
  rw [Real.norm_eq_abs] at hmid_bound htail_t0
  calc |T1 + T2 - T3 - T4|
      ≤ |T1 + T2 - T3| + |T4| := abs_sub _ _
    _ ≤ (|T1 + T2| + |T3|) + |T4| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ ((|T1| + |T2|) + |T3|) + |T4| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ < ε / 4 + (ε / 4 + ε / 8) + ε / 4 + ε / 8 := by linarith
    _ = ε := by ring

/-- Differentiability of $I_{0^+}^{5/6}\varphi$ on $(0, 2)$ for any $1/3$-Hölder function on
$[0, 2]$, with derivative given by `marchaudDerivOneSixth`. -/
lemma hasDerivAt_riemannLiouvilleIntegral_five_sixths {C t₀ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsHolderOn (1 / 3) C 0 2 φ) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt (riemannLiouvilleIntegral ((5 : ℝ) / 6) 0 φ)
      (marchaudDerivOneSixth φ t₀) t₀ := by
  let J : ℝ → ℝ := fun t ↦ ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)
  have hJ_slope : Tendsto (slope J t₀) (𝓝[≠] t₀)
      (𝓝 (-(1 / 6 : ℝ) * ∫ s in Ioo (0 : ℝ) t₀, (t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀))) := by
    rw [← Set.Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
    refine ⟨?_, ?_⟩
    · refine (tendsto_holder_kernel_sub_left hφ ht₀).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < t₀)
      simp only [slope_def_field, J, div_eq_inv_mul]
    · refine (tendsto_holder_kernel_sub_right hφ ht₀).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ < t)
      simp only [slope_def_field, J, div_eq_inv_mul]
  have hJ_deriv : HasDerivAt J
      (-(1 / 6 : ℝ) * ∫ s in Ioo (0 : ℝ) t₀, (t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀)) t₀ :=
    hasDerivAt_iff_tendsto_slope.mpr hJ_slope
  have hpow_deriv : HasDerivAt (fun t : ℝ ↦ (6 / 5 : ℝ) * t ^ ((5 : ℝ) / 6) * φ t₀)
      (t₀ ^ (-(1 / 6 : ℝ)) * φ t₀) t₀ := by
    have h1 := (((hasDerivAt_id' t₀).rpow_const
      (p := (5 : ℝ) / 6) (Or.inl ht₀.1.ne')).const_mul ((6 / 5 : ℝ))).mul_const (φ t₀)
    convert h1 using 1
    rw [one_mul, show (5 : ℝ) / 6 - 1 = -(1 / 6 : ℝ) by norm_num]
    ring
  have hsum_deriv : HasDerivAt (fun t : ℝ ↦ J t + (6 / 5 : ℝ) * t ^ ((5 : ℝ) / 6) * φ t₀)
      (t₀ ^ (-(1 / 6 : ℝ)) * φ t₀ -
        (1 / 6 : ℝ) * ∫ s in Ioo (0 : ℝ) t₀, (t₀ - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t₀)) t₀ := by
    convert hJ_deriv.add hpow_deriv using 1
    ring
  have hev : riemannLiouvilleIntegral ((5 : ℝ) / 6) 0 φ =ᶠ[𝓝 t₀]
      fun t : ℝ ↦ (Real.Gamma ((5 : ℝ) / 6))⁻¹ *
        (J t + (6 / 5 : ℝ) * t ^ ((5 : ℝ) / 6) * φ t₀) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    rw [riemannLiouvilleIntegral_def]
    simp only [smul_eq_mul]
    have hrew : (∫ s in Ioo (0 : ℝ) t, (t - s) ^ ((5 : ℝ) / 6 - 1) /
        Real.Gamma ((5 : ℝ) / 6) * φ s) =
        (Real.Gamma ((5 : ℝ) / 6))⁻¹ *
          ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(1 / 6 : ℝ)) * φ s := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [div_eq_mul_inv, show (5 : ℝ) / 6 - 1 = -(1 / 6 : ℝ) by norm_num]
      ring
    rw [hrew]
    congr 1
    have hker_c : IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * φ t₀) (Ioo 0 t) := by
      have hi : IntervalIntegrable (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ))) volume 0 t := by
        simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
          (a := 0) (b := t - 0) (by norm_num)).comp_sub_left t |>.symm
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hi |>.mono_set
        Ioo_subset_Ioc_self).mul_const (φ t₀)
    have hker_t : IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) (Ioo 0 t) := by
      have heq : (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t₀)) =
          fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (φ s - φ t) +
            (t - s) ^ (-(1 / 6 : ℝ)) * (φ t - φ t₀) := by
        funext s; ring
      have hc : IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ)) * (φ t - φ t₀)) (Ioo 0 t) := by
        have hi : IntervalIntegrable (fun s ↦ (t - s) ^ (-(1 / 6 : ℝ))) volume 0 t := by
          simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
            (a := 0) (b := t - 0) (by norm_num)).comp_sub_left t |>.symm
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hi |>.mono_set
          Ioo_subset_Ioc_self).mul_const (φ t - φ t₀)
      rw [heq]
      exact (integrableOn_holder_marchaud_kernel hφ ht.1.le ht.2.le).2.add hc
    have hadd_int : (∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(1 / 6 : ℝ)) * φ s) =
        J t + ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(1 / 6 : ℝ)) * φ t₀ := by
      dsimp only [J]
      rw [← integral_add hker_t hker_c]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      ring
    rw [hadd_int, integral_mul_const, integral_Ioo_sub_rpow_neg_one_sixth ht.1.le, sub_zero]
  rw [hev.hasDerivAt_iff]
  simpa only [marchaudDerivOneSixth_def] using hsum_deriv.const_mul (Real.Gamma ((5 : ℝ) / 6))⁻¹

private lemma marchaud_integral_rescale {φ : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t)) =
      t ^ (-(1 / 6 : ℝ)) * ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (-(7 / 6 : ℝ)) * (φ (t * u) - φ t) := by
  have h01 : (∫ s in (0 : ℝ)..t, (t - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t)) =
      ∫ s in (t * 0)..(t * 1), (t - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t) := by simp
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun s ↦ (t - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t)) ht.ne' (a := (0 : ℝ)) (b := (1 : ℝ))
  have hsc : (∫ s in (t * 0)..(t * 1), (t - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t)) =
      t * ∫ u in (0 : ℝ)..(1 : ℝ), (t - t * u) ^ (-(7 / 6 : ℝ)) * (φ (t * u) - φ t) := by
    rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have hlhs : (∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t)) =
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t) := by
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  have hrhs : (∫ u in (0 : ℝ)..(1 : ℝ), (t - t * u) ^ (-(7 / 6 : ℝ)) * (φ (t * u) - φ t)) =
      ∫ u in Ioo (0 : ℝ) 1, (t - t * u) ^ (-(7 / 6 : ℝ)) * (φ (t * u) - φ t) := by
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  have hmul_rhs : t * ∫ u in Ioo (0 : ℝ) 1, (t - t * u) ^ (-(7 / 6 : ℝ)) * (φ (t * u) - φ t) =
      ∫ u in Ioo (0 : ℝ) 1, t * ((t - t * u) ^ (-(7 / 6 : ℝ)) * (φ (t * u) - φ t)) :=
    (integral_const_mul _ _).symm
  rw [hlhs, h01, hsc, hrhs, hmul_rhs, ← integral_const_mul (t ^ (-(1 / 6 : ℝ)))]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hfac : t - t * u = t * (1 - u) := by ring
  rw [hfac, Real.mul_rpow ht.le (sub_nonneg.mpr hu.2.le)]
  calc t * ((t ^ (-(7 / 6 : ℝ)) * (1 - u) ^ (-(7 / 6 : ℝ))) * (φ (t * u) - φ t))
      = (t * t ^ (-(7 / 6 : ℝ))) * ((1 - u) ^ (-(7 / 6 : ℝ)) * (φ (t * u) - φ t)) := by ring
    _ = t ^ (-(1 / 6 : ℝ)) * ((1 - u) ^ (-(7 / 6 : ℝ)) * (φ (t * u) - φ t)) := by
        conv_lhs => lhs; lhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht, show (1 : ℝ) + -(7 / 6 : ℝ) = -(1 / 6 : ℝ) by norm_num]

/-- Continuity of `marchaudDerivOneSixth φ` on $[0, 1]$ when $\varphi$ is $1/3$-Hölder on $[0, 2]$
and $\varphi(0) = 0$. -/
lemma continuousOn_marchaudDerivOneSixth {C : ℝ} {φ : ℝ → ℝ}
    (hφ : IsHolderOn (1 / 3) C 0 2 φ) (hφ0 : φ 0 = 0) :
    ContinuousOn (marchaudDerivOneSixth φ) (Icc (0 : ℝ) 1) := by
  have hφ_cont : ContinuousOn φ (Icc 0 2) := continuousOn_of_isHolderOn (by norm_num) hφ
  have hG : 0 < Real.Gamma ((5 : ℝ) / 6) := Real.Gamma_pos_of_pos (by norm_num)
  intro t₀ ht₀
  rcases ht₀.1.eq_or_lt with rfl | ht₀_pos
  · rw [ContinuousWithinAt, marchaudDerivOneSixth_zero]
    have hlim_g : Tendsto (fun t : ℝ ↦ (Real.Gamma ((5 : ℝ) / 6))⁻¹ * (2 * C * t ^ ((1 : ℝ) / 6)))
        (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 0) := by
      have h0 : (Real.Gamma ((5 : ℝ) / 6))⁻¹ * (2 * C * (0 : ℝ) ^ ((1 : ℝ) / 6)) = 0 := by simp
      have htend : Tendsto (fun t : ℝ ↦ (Real.Gamma ((5 : ℝ) / 6))⁻¹ * (2 * C * t ^ ((1 : ℝ) / 6)))
          (𝓝[Icc (0 : ℝ) 1] 0)
          (𝓝 ((Real.Gamma ((5 : ℝ) / 6))⁻¹ * (2 * C * (0 : ℝ) ^ ((1 : ℝ) / 6)))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.mul
          (((Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto).mono_left
            nhdsWithin_le_nhds))
      rwa [h0] at htend
    refine squeeze_zero_norm' ?_ hlim_g
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Icc (0 : ℝ) 1)
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp
    · rw [marchaudDerivOneSixth_def, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG),
        Real.norm_eq_abs]
      have hterm1 : |t ^ (-(1 / 6 : ℝ)) * φ t| ≤ C * t ^ ((1 : ℝ) / 6) := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1 _)]
        calc t ^ (-(1 / 6 : ℝ)) * |φ t|
            ≤ t ^ (-(1 / 6 : ℝ)) * (C * t ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left
                (abs_le_of_isHolderOn_zero (by norm_num) hφ hφ0 ⟨ht.1, ht.2.trans (by norm_num)⟩)
                (Real.rpow_nonneg ht.1 _)
          _ = C * (t ^ (-(1 / 6 : ℝ)) * t ^ ((1 : ℝ) / 3)) := by ring
          _ = C * t ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_add ht_pos, show -(1 / 6 : ℝ) + 1 / 3 = 1 / 6 by norm_num]
      have hdom : IntegrableOn (fun s ↦ C * (t - s) ^ (-(5 / 6 : ℝ))) (Ioo 0 t) := by
        have hi : IntervalIntegrable (fun s ↦ (t - s) ^ (-(5 / 6 : ℝ))) volume 0 t := by
          simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
            (a := 0) (b := t - 0) (by norm_num)).comp_sub_left t |>.symm
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hi |>.mono_set
          Ioo_subset_Ioc_self).const_mul C
      have hterm2 : |∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t)| ≤
          6 * C * t ^ ((1 : ℝ) / 6) := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on_ae
          (integrableOn_holder_marchaud_kernel hφ ht.1 (ht.2.trans (by norm_num))).1.norm
          hdom measurableSet_Ioo ?_).trans ?_)
        · refine Eventually.of_forall fun s hs ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)]
          have hdiff := hφ.2 t ⟨ht.1, ht.2.trans (by norm_num)⟩ s
            ⟨hs.1.le, hs.2.le.trans (ht.2.trans (by norm_num))⟩
          rw [abs_sub_comm s t, abs_of_pos (sub_pos.mpr hs.2)] at hdiff
          calc (t - s) ^ (-(7 / 6 : ℝ)) * |φ s - φ t|
              ≤ (t - s) ^ (-(7 / 6 : ℝ)) * (C * (t - s) ^ ((1 : ℝ) / 3)) :=
                mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
            _ = C * ((t - s) ^ (-(7 / 6 : ℝ)) * (t - s) ^ ((1 : ℝ) / 3)) := by ring
            _ = C * (t - s) ^ (-(5 / 6 : ℝ)) := by
                rw [← Real.rpow_add (sub_pos.mpr hs.2),
                  show -(7 / 6 : ℝ) + 1 / 3 = -(5 / 6 : ℝ) by norm_num]
        · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le ht.1,
            intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ (-(5 / 6 : ℝ))) t,
            sub_self, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
            show -(5 / 6 : ℝ) + 1 = 1 / 6 by norm_num]
          ring_nf; exact le_rfl
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hG.le)
      calc |t ^ (-(1 / 6 : ℝ)) * φ t -
            (1 / 6 : ℝ) * ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t)|
          ≤ |t ^ (-(1 / 6 : ℝ)) * φ t| +
              |(1 / 6 : ℝ) * ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t)| :=
            abs_sub _ _
        _ = |t ^ (-(1 / 6 : ℝ)) * φ t| +
              (1 / 6 : ℝ) * |∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(7 / 6 : ℝ)) * (φ s - φ t)| := by
            rw [abs_mul (1 / 6 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
        _ ≤ C * t ^ ((1 : ℝ) / 6) + (1 / 6 : ℝ) * (6 * C * t ^ ((1 : ℝ) / 6)) :=
            add_le_add hterm1 (mul_le_mul_of_nonneg_left hterm2 (by norm_num))
        _ = 2 * C * t ^ ((1 : ℝ) / 6) := by ring
  · have ht₀_ioo : t₀ ∈ Ioo (0 : ℝ) 2 := ⟨ht₀_pos, ht₀.2.trans_lt (by norm_num)⟩
    have hdom_u : IntegrableOn (fun u ↦ 2 * C * (1 - u) ^ (-(5 / 6 : ℝ))) (Ioo 0 1) := by
      have hi : IntervalIntegrable (fun u ↦ (1 - u) ^ (-(5 / 6 : ℝ))) volume 0 1 := by
        simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
          (a := 0) (b := 1 - 0) (by norm_num)).comp_sub_left 1 |>.symm
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi |>.mono_set
        Ioo_subset_Ioc_self).const_mul (2 * C)
    have hint_cont : ContinuousAt
        (fun t : ℝ ↦ ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (-(7 / 6 : ℝ)) * (φ (t * u) - φ t)) t₀ := by
      refine continuousAt_of_dominated (bound := fun u ↦ 2 * C * (1 - u) ^ (-(5 / 6 : ℝ))) ?_ ?_
        hdom_u ?_
      · filter_upwards [isOpen_Ioo.mem_nhds ht₀_ioo] with t ht
        have h1 : ContinuousOn (fun u : ℝ ↦ φ (t * u) - φ t) (Icc (0 : ℝ) 1) :=
          (hφ_cont.comp (continuous_const.mul continuous_id).continuousOn
            fun u (hu : u ∈ Icc (0 : ℝ) 1) ↦
              ⟨mul_nonneg ht.1.le hu.1, by
                dsimp only [Pi.mul_apply, id_eq]; nlinarith [ht.1.le, ht.2, hu.1, hu.2]⟩).sub
            continuousOn_const
        have h2 : AEStronglyMeasurable (fun u : ℝ ↦ (1 - u) ^ (-(7 / 6 : ℝ)))
            (volume.restrict (Ioo 0 1)) :=
          ((continuousOn_const.sub continuousOn_id).rpow_const fun u (hu : u ∈ Ioo 0 1) ↦
            Or.inl (sub_pos.mpr hu.2).ne').aestronglyMeasurable measurableSet_Ioo
        exact h2.mul ((h1.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
      · filter_upwards [isOpen_Ioo.mem_nhds ht₀_ioo] with t ht
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)]
        have hdiff := hφ.2 t ⟨ht.1.le, ht.2.le⟩ (t * u)
          ⟨mul_nonneg ht.1.le hu.1.le, by nlinarith [ht.1.le, ht.2, hu.1.le, hu.2]⟩
        have hsub_eq : |t * u - t| = t * (1 - u) := by
          rw [show t * u - t = -(t * (1 - u)) by ring, abs_neg,
            abs_of_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr hu.2.le))]
        rw [hsub_eq] at hdiff
        have ht13 : t ^ ((1 : ℝ) / 3) ≤ 2 :=
          (Real.rpow_le_rpow ht.1.le ht.2.le (by norm_num)).trans
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by norm_num : (1 : ℝ) / 3 ≤ 1)).trans_eq (Real.rpow_one 2))
        calc (1 - u) ^ (-(7 / 6 : ℝ)) * |φ (t * u) - φ t|
            ≤ (1 - u) ^ (-(7 / 6 : ℝ)) * (C * (t * (1 - u)) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
          _ = C * t ^ ((1 : ℝ) / 3) * ((1 - u) ^ (-(7 / 6 : ℝ)) * (1 - u) ^ ((1 : ℝ) / 3)) := by
              rw [Real.mul_rpow ht.1.le (sub_nonneg.mpr hu.2.le)]; ring
          _ = C * t ^ ((1 : ℝ) / 3) * (1 - u) ^ (-(5 / 6 : ℝ)) := by
              rw [← Real.rpow_add (sub_pos.mpr hu.2),
                show -(7 / 6 : ℝ) + 1 / 3 = -(5 / 6 : ℝ) by norm_num]
          _ ≤ 2 * C * (1 - u) ^ (-(5 / 6 : ℝ)) :=
              mul_le_mul_of_nonneg_right (by nlinarith [hφ.1])
                (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hc1 : ContinuousAt (fun t : ℝ ↦ φ (t * u)) t₀ :=
          ContinuousAt.comp (g := φ) (f := fun t : ℝ ↦ t * u)
            (hφ_cont.continuousAt (Icc_mem_nhds (mul_pos ht₀_pos hu.1)
              (by nlinarith [ht₀_ioo.2, hu.1.le, hu.2])))
            (continuousAt_id.mul continuousAt_const)
        have hc2 : ContinuousAt φ t₀ :=
          hφ_cont.continuousAt (Icc_mem_nhds ht₀_pos ht₀_ioo.2)
        exact continuousAt_const.mul (hc1.sub hc2)
    have hcont_at : ContinuousAt (marchaudDerivOneSixth φ) t₀ := by
      have hev : marchaudDerivOneSixth φ =ᶠ[𝓝 t₀] fun t : ℝ ↦
          (Real.Gamma ((5 : ℝ) / 6))⁻¹ *
            (t ^ (-(1 / 6 : ℝ)) * φ t -
              (1 / 6 : ℝ) * (t ^ (-(1 / 6 : ℝ)) *
                ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (-(7 / 6 : ℝ)) * (φ (t * u) - φ t))) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht₀_ioo] with t ht
        rw [marchaudDerivOneSixth_def, marchaud_integral_rescale ht.1]
      rw [continuousAt_congr hev]
      have hrpow_cont : ContinuousAt (fun t : ℝ ↦ t ^ (-(1 / 6 : ℝ))) t₀ :=
        Real.continuousAt_rpow_const _ _ (Or.inl ht₀_pos.ne')
      have hφ_at : ContinuousAt φ t₀ := hφ_cont.continuousAt (Icc_mem_nhds ht₀_pos ht₀_ioo.2)
      exact continuousAt_const.mul
        ((hrpow_cont.mul hφ_at).sub (continuousAt_const.mul (hrpow_cont.mul hint_cont)))
    exact hcont_at.continuousWithinAt

/-- Weighted continuity $D_{0^+}^{1/6}\varphi \in C_{1/2}([0, 1]; \mathbb{R})$ for any
$1/3$-Hölder function $\varphi$ on $[0, 2]$ with $\varphi(0) = 0$. -/
lemma memWeightedContinuousOn_riemannLiouvilleDeriv_one_sixth {C : ℝ} {φ : ℝ → ℝ}
    (hφ : IsHolderOn (1 / 3) C 0 2 φ) (hφ0 : φ 0 = 0) :
    MemWeightedContinuousOn ((1 : ℝ) / 2) 0 1
      (riemannLiouvilleDerivGeneral ((1 : ℝ) / 6) 0 φ) := by
  have hm_cont : ContinuousOn (marchaudDerivOneSixth φ) (Icc (0 : ℝ) 1) :=
    continuousOn_marchaudDerivOneSixth hφ hφ0
  refine ⟨fun t ↦ (t - 0) ^ ((1 : ℝ) / 2) * marchaudDerivOneSixth φ t, ?_, fun t ht ↦ ?_⟩
  · exact ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦
      Or.inr (by norm_num)).mul hm_cont
  · have ht_ioo : t ∈ Ioo (0 : ℝ) 2 := ⟨ht.1, ht.2.trans_lt (by norm_num)⟩
    have hd : deriv (riemannLiouvilleIntegral ((5 : ℝ) / 6) 0 φ) t =
        marchaudDerivOneSixth φ t :=
      (hasDerivAt_riemannLiouvilleIntegral_five_sixths hφ ht_ioo).deriv
    rw [riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one (by norm_num) (by norm_num),
      riemannLiouvilleDeriv_def, show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, hd, smul_eq_mul]

end Papers.arxiv_1909_13679

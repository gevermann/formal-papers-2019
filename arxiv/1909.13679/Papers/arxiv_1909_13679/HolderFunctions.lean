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

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.HilferDerivative

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Hölder Continuity on Closed Intervals (Section 4)

Develops quantitative $\theta$-Hölder continuity `IsHolderOn` on closed intervals $[a, b]$ and
establishes $1/3$-Hölder regularity for $t \mapsto t^{1/2}$ and the Riemann–Liouville fractional
integral $I_{0^+}^{1/3}\varphi$ of bounded continuous functions on $[0, 1]$, supporting the
Section 4 nonlocal boundary value example (, eq. (4.1)).
-/

public section

namespace Papers.arxiv_1909_13679

open MeasureTheory Filter Set
open scoped Topology Interval

/-- Quantitative $\theta$-Hölder continuity with constant $C \ge 0$ on $[a, b]$. -/
@[expose] def IsHolderOn (θ C a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 ≤ C ∧ ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, |φ t₂ - φ t₁| ≤ C * |t₂ - t₁| ^ θ

/-- Constant functions are $\theta$-Hölder with constant $0$. -/
lemma isHolderOn_const (θ a b c : ℝ) : IsHolderOn θ 0 a b (fun _ ↦ c) :=
  ⟨le_rfl, fun _ _ _ _ ↦ by simp⟩

/-- Sum of two $\theta$-Hölder functions on $[a, b]$. -/
lemma isHolderOn_add {θ C₁ C₂ a b : ℝ} {f g : ℝ → ℝ}
    (hf : IsHolderOn θ C₁ a b f) (hg : IsHolderOn θ C₂ a b g) :
    IsHolderOn θ (C₁ + C₂) a b (fun t ↦ f t + g t) := by
  refine ⟨add_nonneg hf.1 hg.1, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  calc |(f t₂ + g t₂) - (f t₁ + g t₁)|
      = |(f t₂ - f t₁) + (g t₂ - g t₁)| := by ring_nf
    _ ≤ |f t₂ - f t₁| + |g t₂ - g t₁| := abs_add_le _ _
    _ ≤ C₁ * |t₂ - t₁| ^ θ + C₂ * |t₂ - t₁| ^ θ :=
        add_le_add (hf.2 t₁ ht₁ t₂ ht₂) (hg.2 t₁ ht₁ t₂ ht₂)
    _ = (C₁ + C₂) * |t₂ - t₁| ^ θ := by ring

/-- Product of two bounded $\theta$-Hölder functions on $[a, b]$. -/
lemma isHolderOn_mul {θ C₁ C₂ M₁ M₂ a b : ℝ} {f g : ℝ → ℝ}
    (hf : IsHolderOn θ C₁ a b f) (hg : IsHolderOn θ C₂ a b g)
    (hM₁ : 0 ≤ M₁) (hf_bdd : ∀ t ∈ Icc a b, |f t| ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hg_bdd : ∀ t ∈ Icc a b, |g t| ≤ M₂) :
    IsHolderOn θ (M₁ * C₂ + M₂ * C₁) a b (fun t ↦ f t * g t) := by
  refine ⟨add_nonneg (mul_nonneg hM₁ hg.1) (mul_nonneg hM₂ hf.1), fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hid : f t₂ * g t₂ - f t₁ * g t₁ = f t₂ * (g t₂ - g t₁) + g t₁ * (f t₂ - f t₁) := by ring
  calc |f t₂ * g t₂ - f t₁ * g t₁|
      ≤ |f t₂ * (g t₂ - g t₁)| + |g t₁ * (f t₂ - f t₁)| := hid ▸ abs_add_le _ _
    _ = |f t₂| * |g t₂ - g t₁| + |g t₁| * |f t₂ - f t₁| := by rw [abs_mul, abs_mul]
    _ ≤ M₁ * (C₂ * |t₂ - t₁| ^ θ) + M₂ * (C₁ * |t₂ - t₁| ^ θ) :=
        add_le_add
          (mul_le_mul (hf_bdd t₂ ht₂) (hg.2 t₁ ht₁ t₂ ht₂) (abs_nonneg _) hM₁)
          (mul_le_mul (hg_bdd t₁ ht₁) (hf.2 t₁ ht₁ t₂ ht₂) (abs_nonneg _) hM₂)
    _ = (M₁ * C₂ + M₂ * C₁) * |t₂ - t₁| ^ θ := by ring

/-- Continuity on $[a, b]$ deduced from `IsHolderOn θ C a b φ` for $\theta > 0$. -/
lemma continuousOn_of_isHolderOn {θ C a b : ℝ} {φ : ℝ → ℝ}
    (hθ : 0 < θ) (hφ : IsHolderOn θ C a b φ) : ContinuousOn φ (Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  rcases eq_or_lt_of_le hφ.1 with hC0 | hC_pos
  · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
    rw [Real.dist_eq]
    have hle := hφ.2 x hx y hy
    rw [← hC0, zero_mul] at hle
    linarith [abs_nonneg (φ y - φ x)]
  · refine ⟨(ε / C) ^ (1 / θ), Real.rpow_pos_of_pos (div_pos hε hC_pos) _, fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    have hle := hφ.2 x hx y hy
    have hr : |y - x| ^ θ < ε / C := by
      calc |y - x| ^ θ < ((ε / C) ^ (1 / θ)) ^ θ := Real.rpow_lt_rpow (abs_nonneg _) hxy hθ
        _ = ε / C := by
            rw [← Real.rpow_mul (div_pos hε hC_pos).le, one_div_mul_cancel hθ.ne', Real.rpow_one]
    calc |φ y - φ x| ≤ C * |y - x| ^ θ := hle
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hr hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Pointwise bound $|\varphi(t)| \le C t^\theta$ on $[0, b]$ when $\varphi(0) = 0$. -/
lemma abs_le_of_isHolderOn_zero {θ C b : ℝ} {φ : ℝ → ℝ}
    (hb : 0 ≤ b) (hφ : IsHolderOn θ C 0 b φ) (hφ0 : φ 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 b) :
    |φ t| ≤ C * t ^ θ := by
  have h := hφ.2 0 ⟨le_rfl, hb⟩ t ht
  rw [hφ0, sub_zero, sub_zero, abs_of_nonneg ht.1] at h
  exact h

/-- Elementary $1/3$-Hölder increment bound for $t \mapsto t^{1/2}$ on $[0, 1]$. -/
lemma rpow_half_sub_le_rpow_one_third {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) :
    t₂ ^ ((1 : ℝ) / 2) - t₁ ^ ((1 : ℝ) / 2) ≤ (t₂ - t₁) ^ ((1 : ℝ) / 3) := by
  have ht₂₀ : 0 ≤ t₂ := ht₁.trans ht₁₂
  have h12 : t₂ ^ ((1 : ℝ) / 2) ≤ t₁ ^ ((1 : ℝ) / 2) + (t₂ - t₁) ^ ((1 : ℝ) / 2) := by
    refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
    rw [← Real.rpow_natCast (t₂ ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul ht₂₀,
      show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hsq1 : (t₁ ^ ((1 : ℝ) / 2)) ^ 2 = t₁ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht₁,
        show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hsq2 : ((t₂ - t₁) ^ ((1 : ℝ) / 2)) ^ 2 = t₂ - t₁ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr ht₁₂),
        show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hcross : 0 ≤ 2 * t₁ ^ ((1 : ℝ) / 2) * (t₂ - t₁) ^ ((1 : ℝ) / 2) := by positivity
    calc t₂ = t₁ + (t₂ - t₁) := by ring
      _ ≤ (t₁ ^ ((1 : ℝ) / 2)) ^ 2 + 2 * t₁ ^ ((1 : ℝ) / 2) * (t₂ - t₁) ^ ((1 : ℝ) / 2) +
            ((t₂ - t₁) ^ ((1 : ℝ) / 2)) ^ 2 := by linarith
      _ = (t₁ ^ ((1 : ℝ) / 2) + (t₂ - t₁) ^ ((1 : ℝ) / 2)) ^ 2 := by ring
  rcases ht₁₂.eq_or_lt with rfl | hlt
  · simp
  · have h23 : (t₂ - t₁) ^ ((1 : ℝ) / 2) ≤ (t₂ - t₁) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hlt) (by linarith) (by norm_num)
    linarith

/-- $t \mapsto t^{1/2}$ is $1/3$-Hölder with constant $1$ on $[0, 1]$. -/
lemma isHolderOn_rpow_half : IsHolderOn (1 / 3) 1 0 1 (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) := by
  refine ⟨zero_le_one, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  rw [one_mul]
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ht₁.1 h12 (by norm_num))),
      abs_of_nonneg (sub_nonneg.mpr h12)]
    exact rpow_half_sub_le_rpow_one_third ht₁.1 h12 ht₂.2
  · rw [abs_sub_comm, abs_sub_comm t₂ t₁,
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ht₂.1 h21 (by norm_num))),
      abs_of_nonneg (sub_nonneg.mpr h21)]
    exact rpow_half_sub_le_rpow_one_third ht₂.1 h21 ht₁.2

/-- The Riemann–Liouville fractional integral $I_{0^+}^{1/3}\varphi$ of a bounded continuous
function on $[0, 1]$ is $1/3$-Hölder on $[0, 1]$. -/
lemma isHolderOn_riemannLiouvilleIntegral_one_third {φ : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1))
    (hφ_bdd : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M) :
    IsHolderOn (1 / 3) (6 * M / Real.Gamma ((1 : ℝ) / 3)) 0 1
      (riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ) := by
  have hG : 0 < Real.Gamma ((1 : ℝ) / 3) := Real.Gamma_pos_of_pos (by norm_num)
  refine ⟨by positivity, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  suffices hmono : ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
      |riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ v -
        riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ u| ≤
        (6 * M / Real.Gamma ((1 : ℝ) / 3)) * (v - u) ^ ((1 : ℝ) / 3) by
    rcases le_total t₁ t₂ with h12 | h21
    · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
      exact hmono t₁ t₂ ht₁ ht₂ h12
    · rw [abs_sub_comm, abs_sub_comm t₂ t₁, abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hmono t₂ t₁ ht₂ ht₁ h21
  intro u v hu hv huv
  rcases huv.eq_or_lt with rfl | huv_lt
  · simp
  rw [riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral φ hv.1,
    riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral φ hu.1]
  simp only [smul_eq_mul]
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hG)]
  have hφ_mem : MemWeightedContinuousOn 0 0 1 φ :=
    MemWeightedContinuousOn.of_continuousOn le_rfl hφ_cont
  have hiv : IntervalIntegrable (fun s ↦ (v - s) ^ ((1 : ℝ) / 3 - 1) * φ s) volume 0 v := by
    simpa [smul_eq_mul] using
      intervalIntegrable_rpow_smul_of_memWeightedContinuousOn (by norm_num : (0 : ℝ) < 1 / 3)
        zero_lt_one hφ_mem hv
  have hiu : IntervalIntegrable (fun s ↦ (u - s) ^ ((1 : ℝ) / 3 - 1) * φ s) volume 0 u := by
    simpa [smul_eq_mul] using
      intervalIntegrable_rpow_smul_of_memWeightedContinuousOn (by norm_num : (0 : ℝ) < 1 / 3)
        zero_lt_one hφ_mem hu
  have huv_cc : u ∈ Icc (0 : ℝ) v := ⟨hu.1, huv⟩
  have hsplit : (∫ s in (0 : ℝ)..v, (v - s) ^ ((1 : ℝ) / 3 - 1) * φ s) =
      (∫ s in (0 : ℝ)..u, (v - s) ^ ((1 : ℝ) / 3 - 1) * φ s) +
        ∫ s in u..v, (v - s) ^ ((1 : ℝ) / 3 - 1) * φ s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hiv.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hv.1]; exact huv_cc)))
      (hiv.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hv.1]; exact huv_cc)))).symm
  rw [hsplit, add_sub_right_comm, ← intervalIntegral.integral_sub
    (hiv.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hv.1]; exact huv_cc))) hiu]
  have h1 : |∫ s in (0 : ℝ)..u,
      ((v - s) ^ ((1 : ℝ) / 3 - 1) * φ s - (u - s) ^ ((1 : ℝ) / 3 - 1) * φ s)| ≤
      3 * M * (v - u) ^ ((1 : ℝ) / 3) := by
    rw [intervalIntegral.integral_of_le hu.1]
    have hker_int : IntervalIntegrable
        (fun s ↦ ((u - s) ^ ((1 : ℝ) / 3 - 1) - (v - s) ^ ((1 : ℝ) / 3 - 1)) * M) volume 0 u := by
      refine (IntervalIntegrable.sub ?_ ?_).mul_const M
      · simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
          (a := 0) (b := u - 0) (by norm_num)).comp_sub_left u |>.symm
      · exact ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ by
          rw [uIcc_of_le hu.1] at hs
          exact Or.inl (sub_pos.mpr (hs.2.trans_lt huv_lt)).ne').intervalIntegrable
    have hiv_sub : IntervalIntegrable
        (fun s ↦ (v - s) ^ ((1 : ℝ) / 3 - 1) * φ s - (u - s) ^ ((1 : ℝ) / 3 - 1) * φ s)
        volume 0 u :=
      (hiv.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hv.1]; exact huv_cc))).sub hiu
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mp hiv_sub).norm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mp hker_int)
      measurableSet_Ioc ?_).trans ?_)
    · filter_upwards [Ioo_ae_eq_Ioc] with s hs hm
      have hioo := hs.mpr hm
      have hle : (v - s) ^ ((1 : ℝ) / 3 - 1) ≤ (u - s) ^ ((1 : ℝ) / 3 - 1) :=
        Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hioo.2) (sub_le_sub_right huv_lt.le s)
          (by norm_num)
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact mul_le_mul_of_nonneg_left (hφ_bdd s ⟨hioo.1.le, hioo.2.le.trans hu.2⟩)
        (sub_nonneg.mpr hle)
    · have hiu0 : IntervalIntegrable (fun s ↦ (u - s) ^ ((1 : ℝ) / 3 - 1)) volume 0 u := by
        simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
          (a := 0) (b := u - 0) (by norm_num)).comp_sub_left u |>.symm
      have hiv0 : IntervalIntegrable (fun s ↦ (v - s) ^ ((1 : ℝ) / 3 - 1)) volume 0 u :=
        ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ by
          rw [uIcc_of_le hu.1] at hs
          exact Or.inl (sub_pos.mpr (hs.2.trans_lt huv_lt)).ne').intervalIntegrable
      rw [← intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub hiu0 hiv0]
      have hi_u : (∫ s in (0 : ℝ)..u, (u - s) ^ ((1 : ℝ) / 3 - 1)) = 3 * u ^ ((1 : ℝ) / 3) := by
        rw [intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ ((1 : ℝ) / 3 - 1)) u,
          sub_self, sub_zero, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num),
          sub_zero, show (1 : ℝ) / 3 - 1 + 1 = 1 / 3 by norm_num]
        ring
      have hi_v : (∫ s in (0 : ℝ)..u, (v - s) ^ ((1 : ℝ) / 3 - 1)) =
          3 * v ^ ((1 : ℝ) / 3) - 3 * (v - u) ^ ((1 : ℝ) / 3) := by
        rw [intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ ((1 : ℝ) / 3 - 1)) v,
          sub_zero, integral_rpow (Or.inl (by norm_num)),
          show (1 : ℝ) / 3 - 1 + 1 = 1 / 3 by norm_num]
        ring
      rw [hi_u, hi_v]
      have hu_le_v : u ^ ((1 : ℝ) / 3) ≤ v ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow hu.1 huv_lt.le (by norm_num)
      nlinarith
  have h2 : |∫ s in u..v, (v - s) ^ ((1 : ℝ) / 3 - 1) * φ s| ≤
      3 * M * (v - u) ^ ((1 : ℝ) / 3) := by
    rw [intervalIntegral.integral_of_le huv_lt.le]
    have hker_int : IntervalIntegrable (fun s ↦ (v - s) ^ ((1 : ℝ) / 3 - 1) * M) volume u v := by
      refine IntervalIntegrable.mul_const ?_ M
      simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := v - u) (by norm_num)).comp_sub_left v |>.symm
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv_lt.le).mp
        (hiv.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hv.1]; exact huv_cc)))).norm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv_lt.le).mp hker_int)
      measurableSet_Ioc ?_).trans ?_)
    · filter_upwards [Ioo_ae_eq_Ioc] with s hs hm
      have hioo := hs.mpr hm
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hioo.2).le _)]
      exact mul_le_mul_of_nonneg_left (hφ_bdd s ⟨hu.1.trans hioo.1.le, hioo.2.le.trans hv.2⟩)
        (Real.rpow_nonneg (sub_pos.mpr hioo.2).le _)
    · rw [← intervalIntegral.integral_of_le huv_lt.le, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ ((1 : ℝ) / 3 - 1)) v,
        sub_self, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
        show (1 : ℝ) / 3 - 1 + 1 = 1 / 3 by norm_num]
      nlinarith
  calc (Real.Gamma ((1 : ℝ) / 3))⁻¹ *
        |(∫ s in (0 : ℝ)..u,
            ((v - s) ^ ((1 : ℝ) / 3 - 1) * φ s - (u - s) ^ ((1 : ℝ) / 3 - 1) * φ s)) +
          ∫ s in u..v, (v - s) ^ ((1 : ℝ) / 3 - 1) * φ s|
      ≤ (Real.Gamma ((1 : ℝ) / 3))⁻¹ *
          (|∫ s in (0 : ℝ)..u,
              ((v - s) ^ ((1 : ℝ) / 3 - 1) * φ s - (u - s) ^ ((1 : ℝ) / 3 - 1) * φ s)| +
            |∫ s in u..v, (v - s) ^ ((1 : ℝ) / 3 - 1) * φ s|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (inv_nonneg.mpr hG.le)
    _ ≤ (Real.Gamma ((1 : ℝ) / 3))⁻¹ *
          (3 * M * (v - u) ^ ((1 : ℝ) / 3) + 3 * M * (v - u) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (inv_nonneg.mpr hG.le)
    _ = (6 * M / Real.Gamma ((1 : ℝ) / 3)) * (v - u) ^ ((1 : ℝ) / 3) := by
        rw [div_eq_mul_inv]; ring

end Papers.arxiv_1909_13679

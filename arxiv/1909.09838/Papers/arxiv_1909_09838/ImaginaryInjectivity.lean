module

public import Papers.arxiv_1909_09838.WellPosedness

/-!
# Coupled Wave System with Localized Kelvin–Voigt Damping: Imaginary-Axis Injectivity

Proves injectivity of `i μ I - A` on `D(A)` for all `μ : ℝ` when `c > 0` and `d > 0` from Fathi
Hassine and Nadia Souayeh, *Stability for coupled waves with locally disturbed Kelvin-Voigt
damping* (`arXiv:1909.09838v1`, `main.tex`, Section 3, Step 1 of Theorem 3.1):

* `coupledWaveOp_sub_imag_injective`: if `(i μ I - A) U = 0` for `U ∈ D(A)`, energy dissipation
  on `(0, 1)` forces `u² = 0` on `(0, 1)`, hence `u¹ = v¹ = u² = v² = 0` on `(0, 1)`; interface
  continuity at `0` yields `u¹(0⁻) = v¹(0⁻) = u¹_x(0⁻) = v¹_x(0⁻) = 0`; and energy uniqueness for
  the undamped 4-component first-order ODE system on `(-1, 0)` forces `U = 0`.
* Shared `L²(-1, 1; ℂ)` primitive and norm helpers (`lp_integrableOn_omegaFull'`,
  `lp_intervalIntegrable_omegaFull'`, `isInH1Interval_primitive_omegaFull'`,
  `lp_norm_intervalIntegral_le'`, `lp_norm_le_of_ae_bound_omegaFull'`).

## Source correspondence

* `arXiv:1909.09838v1` (`main.tex`):
  - Section 3, Theorem 3.1, Step 1 (`main.tex:375–435`):
    `coupledWaveOp_sub_imag_injective`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_09838

open Filter _root_.MeasureTheory Set TopologicalSpace intervalIntegral TauCeti Sobolev
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Subinterval zero-extension and ODE energy uniqueness on `(-1, 0)` -/

section SubintervalHelpers

private lemma w12_eq_zero_of_grad_right_zero_and_right_zero
    (u : W12Complex volume omegaFull)
    (hg : lpRestrictRightL (W12Complex.grad u) = 0)
    (hu1 : W12Complex.intervalRepresentative (a := -1) (b := 1) (by norm_num) u
      ⟨1, right_mem_Icc.2 (by norm_num)⟩ = 0) :
    (W12Complex.value u : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] 0 := by
  let uR : W12Complex volume omegaRight :=
    W12Complex.restrictIntervalL (a := -1) (b := 1) (c := 0) (d := 1)
      (by norm_num) le_rfl u
  have hgR : W12Complex.grad uR = 0 := by
    apply Lp.ext
    filter_upwards [W12Complex.grad_restrictIntervalL_ae (a := -1) (b := 1) (c := 0) (d := 1)
        (by norm_num) le_rfl u,
      lpRestrictRightL_apply_ae (W12Complex.grad u),
      hg ▸ Lp.coeFn_zero ℂ 2 (volume.restrict (omegaRight : Set ℝ)),
      Lp.coeFn_zero ℂ 2 (volume.restrict (omegaRight : Set ℝ))] with x h1 h2 h3 hz
    rw [h1, ← h2, h3, hz]
  have huR1 : W12Complex.intervalRepresentative (a := 0) (b := 1) zero_lt_one uR
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := by
    rw [W12Complex.intervalRepresentative_restrictIntervalL (a := -1) (b := 1)
      (c := 0) (d := 1) (by norm_num) (by norm_num) zero_lt_one le_rfl u
      ⟨1, right_mem_Icc.2 zero_le_one⟩]
    exact hu1
  have huR_zero : ∀ t : Icc (0 : ℝ) 1,
      W12Complex.intervalRepresentative (a := 0) (b := 1) zero_lt_one uR t = 0 := by
    intro t
    have hp := W12Complex.norm_intervalRepresentative_apply_le_of_right_eq_zero
      (a := 0) (b := 1) zero_lt_one huR1 t
    rw [hgR, norm_zero, mul_zero, norm_le_zero_iff] at hp
    exact hp
  filter_upwards [W12Complex.value_restrictIntervalL_ae (a := -1) (b := 1) (c := 0) (d := 1)
      (by norm_num) le_rfl u,
    W12Complex.value_ae_eq_intervalRepresentative (a := 0) (b := 1) zero_lt_one uR] with x h1 h2
  rw [← h1, h2, huR_zero _, Pi.zero_apply]

private lemma intervalRepresentative_zero_of_ae_zero_right
    (u : W12Complex volume omegaFull)
    (h0 : (W12Complex.value u : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] 0) :
    W12Complex.intervalRepresentative (a := -1) (b := 1) (by norm_num) u
      ⟨0, ⟨by norm_num, by norm_num⟩⟩ = 0 := by
  let uR : W12Complex volume omegaRight :=
    W12Complex.restrictIntervalL (a := -1) (b := 1) (c := 0) (d := 1)
      (by norm_num) le_rfl u
  have huR : uR = 0 := by
    apply W12Complex.ext_value
    rw [← W12Complex.valueL_apply (u := 0), map_zero]
    apply Lp.ext
    filter_upwards [W12Complex.value_restrictIntervalL_ae (a := -1) (b := 1) (c := 0) (d := 1)
        (by norm_num) le_rfl u,
      h0, Lp.coeFn_zero ℂ 2 (volume.restrict (omegaRight : Set ℝ))] with x h1 h2 h3
    rw [h1, h2, h3]
  have hrep : W12Complex.intervalRepresentative (a := 0) (b := 1) zero_lt_one uR
      ⟨0, left_mem_Icc.2 zero_le_one⟩ =
      W12Complex.intervalRepresentative (a := -1) (b := 1) (by norm_num) u
        ⟨0, ⟨by norm_num, by norm_num⟩⟩ :=
    W12Complex.intervalRepresentative_restrictIntervalL (a := -1) (b := 1)
      (c := 0) (d := 1) (by norm_num) (by norm_num) zero_lt_one le_rfl u
      ⟨0, left_mem_Icc.2 zero_le_one⟩
  rw [huR, ← W12Complex.intervalRepresentativeL_apply, map_zero] at hrep
  exact hrep.symm

private lemma lp_eq_zero_of_ae_left_and_right
    (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)))
    (hL : (f : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] 0)
    (hR : (f : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] 0) : f = 0 := by
  apply Lp.ext
  have hmeas : MeasurableSet (Ioo (-1 : ℝ) 1) := measurableSet_Ioo
  change ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 1),
    (f : ℝ → ℂ) x = ((0 : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) : ℝ → ℂ) x
  rw [ae_restrict_iff' hmeas]
  have hL' := (ae_restrict_iff' measurableSet_Ioo).mp hL
  have hR' := (ae_restrict_iff' measurableSet_Ioo).mp hR
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
  filter_upwards [hL', hR', hne0,
    (ae_restrict_iff' measurableSet_Ioo).mp
      (Lp.coeFn_zero ℂ 2 (volume.restrict (omegaFull : Set ℝ)))] with x hxL hxR hx0 hz hxI
  rw [hz hxI, Pi.zero_apply]
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · exact hxL ⟨hxI.1, hlt⟩
  · exact (hx0 rfl).elim
  · exact hxR ⟨hgt, hxI.2⟩

private lemma isInH1Interval_subinterval {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    {f : ℝ → ℂ} (hf : IsInH1Interval a b f) : IsInH1Interval c d f := by
  rw [isInH1Interval_iff]
  refine ⟨hf.continuousOn.mono (Icc_subset_Icc hac hdb), deriv f,
    hf.hasWeakLineDerivOn_deriv.mono (Ioo_subset_Ioo hac hdb),
    hf.memLp_deriv.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hac hdb) le_rfl)⟩

private lemma intervalIntegrable_deriv_mul_star_add {x b : ℝ} (hxb : x ≤ b)
    {f : ℝ → ℂ} (hf : IsInH1Interval x b f) :
    IntervalIntegrable (fun t ↦ deriv f t * star (f t) + f t * star (deriv f t))
      volume x b := by
  have hc : ContinuousOn (fun t ↦ star (f t)) (uIcc x b) := by
    rw [uIcc_of_le hxb]; exact Complex.continuous_conj.comp_continuousOn hf.continuousOn
  have hc' : ContinuousOn f (uIcc x b) := by rw [uIcc_of_le hxb]; exact hf.continuousOn
  have hi1 : IntervalIntegrable (fun t ↦ deriv f t * star (f t)) volume x b :=
    (hf.intervalIntegrable_deriv hxb).mul_continuousOn hc
  have hi2 : IntervalIntegrable (fun t ↦ f t * star (deriv f t)) volume x b :=
    ⟨⟨(Complex.continuous_conj.comp_aestronglyMeasurable hi1.1.1).congr
        (Eventually.of_forall fun t ↦ by simp [mul_comm]),
      hi1.1.2.congr' (Eventually.of_forall fun t ↦ by simp [mul_comm])⟩,
     ⟨(Complex.continuous_conj.comp_aestronglyMeasurable hi1.2.1).congr
        (Eventually.of_forall fun t ↦ by simp [mul_comm]),
      hi1.2.2.congr' (Eventually.of_forall fun t ↦ by simp [mul_comm])⟩⟩
  exact hi1.add hi2

private lemma norm_sq_eq_neg_re_integral_of_right_zero {x b : ℝ} (hxb : x ≤ b)
    {f : ℝ → ℂ} (hf : IsInH1Interval x b f) (hfb : f b = 0) :
    (‖f x‖ ^ 2 : ℝ) =
      -(∫ t in x..b, (deriv f t * star (f t) + f t * star (deriv f t))).re := by
  have hibp := integral_deriv_mul_star_add_mul_deriv_star hxb hf hf
  have hc : ContinuousOn (fun t ↦ star (f t)) (uIcc x b) := by
    rw [uIcc_of_le hxb]; exact Complex.continuous_conj.comp_continuousOn hf.continuousOn
  have hc' : ContinuousOn f (uIcc x b) := by rw [uIcc_of_le hxb]; exact hf.continuousOn
  have hi1 : IntervalIntegrable (fun t ↦ deriv f t * star (f t)) volume x b :=
    (hf.intervalIntegrable_deriv hxb).mul_continuousOn hc
  have hi2 : IntervalIntegrable (fun t ↦ f t * star (deriv f t)) volume x b :=
    ⟨⟨(Complex.continuous_conj.comp_aestronglyMeasurable hi1.1.1).congr
        (Eventually.of_forall fun t ↦ by simp [mul_comm]),
      hi1.1.2.congr' (Eventually.of_forall fun t ↦ by simp [mul_comm])⟩,
     ⟨(Complex.continuous_conj.comp_aestronglyMeasurable hi1.2.1).congr
        (Eventually.of_forall fun t ↦ by simp [mul_comm]),
      hi1.2.2.congr' (Eventually.of_forall fun t ↦ by simp [mul_comm])⟩⟩
  rw [intervalIntegral.integral_add hi1 hi2]
  have hre := congrArg Complex.re hibp
  rw [hfb, zero_mul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    zero_sub, Complex.neg_re, Complex.ofReal_re] at hre
  simp only [Complex.star_def]
  linarith

private lemma quad_form_bound {a b c d e f K M : ℝ} (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ M)
    (he_bd : e ≤ K * (a + b)) (hf_bd : f ≤ K * (a + b)) :
    2 * (c * a) + 2 * (d * b) + 2 * (e * c) + 2 * (f * d) ≤ (2 * K + 3) * M := by
  have h1 : 2 * (c * a) ≤ c ^ 2 + a ^ 2 := by nlinarith [sq_nonneg (c - a)]
  have h2 : 2 * (d * b) ≤ d ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (d - b)]
  have h3 : 2 * (a * c) ≤ a ^ 2 + c ^ 2 := by nlinarith [sq_nonneg (a - c)]
  have h4 : 2 * (b * c) ≤ b ^ 2 + c ^ 2 := by nlinarith [sq_nonneg (b - c)]
  have h5 : 2 * (a * d) ≤ a ^ 2 + d ^ 2 := by nlinarith [sq_nonneg (a - d)]
  have h6 : 2 * (b * d) ≤ b ^ 2 + d ^ 2 := by nlinarith [sq_nonneg (b - d)]
  have h7 : 2 * (e * c) ≤ K * (2 * M) := by
    have hm : 2 * (e * c) ≤ K * (2 * (a * c) + 2 * (b * c)) := by nlinarith
    nlinarith
  have h8 : 2 * (f * d) ≤ K * (2 * M) := by
    have hm : 2 * (f * d) ≤ K * (2 * (a * d) + 2 * (b * d)) := by nlinarith
    nlinarith
  nlinarith

private lemma integral_re_neg_le_of_ae_le {x b M : ℝ} (hxb : x ≤ b)
    {G : ℝ → ℂ} (hG_int : IntervalIntegrable G volume x b)
    (hG_ae : ∀ᵐ t ∂volume.restrict (Ioc x b), ‖G t‖ ≤ M) :
    -(∫ t in x..b, G t).re ≤ (b - x) * M := by
  calc -(∫ t in x..b, G t).re
      ≤ ‖∫ t in x..b, G t‖ := by
          rw [← Complex.neg_re]
          exact (Complex.re_le_norm _).trans (by rw [norm_neg])
    _ ≤ ∫ t in x..b, ‖G t‖ := intervalIntegral.norm_integral_le_integral_norm hxb
    _ ≤ ∫ _t in x..b, M := by
          rw [intervalIntegral.integral_of_le hxb, intervalIntegral.integral_of_le hxb]
          exact integral_mono_ae hG_int.norm.1 (integrableOn_const (by simp)) hG_ae
    _ = (b - x) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]

private lemma left_ode_energy_step_zero
    {u1 v1 du1 dv1 : ℝ → ℂ}
    (hu1 : IsInH1Interval (-1) 0 u1) (hv1 : IsInH1Interval (-1) 0 v1)
    (hdu1 : IsInH1Interval (-1) 0 du1) (hdv1 : IsInH1Interval (-1) 0 dv1)
    (hdu1_eq : deriv u1 =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)] du1)
    (hdv1_eq : deriv v1 =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)] dv1)
    {K : ℝ} (hK : 0 ≤ K)
    (hddu1 : ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 0),
      ‖deriv du1 x‖ ≤ K * (‖u1 x‖ + ‖v1 x‖))
    (hddv1 : ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 0),
      ‖deriv dv1 x‖ ≤ K * (‖u1 x‖ + ‖v1 x‖))
    {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 0)
    (hlen : b - a ≤ 1 / (2 * (2 * K + 3)))
    (hz : u1 b = 0 ∧ v1 b = 0 ∧ du1 b = 0 ∧ dv1 b = 0) :
    ∀ x ∈ Icc a b, u1 x = 0 ∧ v1 x = 0 ∧ du1 x = 0 ∧ dv1 x = 0 := by
  let E : ℝ → ℝ := fun x ↦
    ‖u1 x‖ ^ 2 + ‖v1 x‖ ^ 2 + ‖du1 x‖ ^ 2 + ‖dv1 x‖ ^ 2
  have hE_cont : ContinuousOn E (Icc a b) := by
    have hsub : Icc a b ⊆ Icc (-1 : ℝ) 0 := Icc_subset_Icc ha hb
    have h1 := ((hu1.continuousOn.mono hsub).norm).mul ((hu1.continuousOn.mono hsub).norm)
    have h2 := ((hv1.continuousOn.mono hsub).norm).mul ((hv1.continuousOn.mono hsub).norm)
    have h3 := ((hdu1.continuousOn.mono hsub).norm).mul ((hdu1.continuousOn.mono hsub).norm)
    have h4 := ((hdv1.continuousOn.mono hsub).norm).mul ((hdv1.continuousOn.mono hsub).norm)
    exact ((h1.add h2).add (h3.add h4)).congr fun x _ ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]; dsimp only [E]; ring
  obtain ⟨xm, hxm_mem, hxm_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 hab) hE_cont
  set M : ℝ := E xm
  have hE_le_M : ∀ x ∈ Icc a b, E x ≤ M := fun x hx ↦ hxm_max hx
  have hM_le : M ≤ (1 / 2 : ℝ) * M := by
    have hstep (x : ℝ) (hx : x ∈ Icc a b) : E x ≤ (1 / 2 : ℝ) * M := by
      have ha_sub : -1 ≤ x := ha.trans hx.1
      have hxb : x ≤ b := hx.2
      have hdiff1 := norm_sq_eq_neg_re_integral_of_right_zero hxb
        (isInH1Interval_subinterval ha_sub hb hu1) hz.1
      have hdiff2 := norm_sq_eq_neg_re_integral_of_right_zero hxb
        (isInH1Interval_subinterval ha_sub hb hv1) hz.2.1
      have hdiff3 := norm_sq_eq_neg_re_integral_of_right_zero hxb
        (isInH1Interval_subinterval ha_sub hb hdu1) hz.2.2.1
      have hdiff4 := norm_sq_eq_neg_re_integral_of_right_zero hxb
        (isInH1Interval_subinterval ha_sub hb hdv1) hz.2.2.2
      let G : ℝ → ℂ := fun t ↦
        (deriv u1 t * star (u1 t) + u1 t * star (deriv u1 t)) +
        (deriv v1 t * star (v1 t) + v1 t * star (deriv v1 t)) +
        (deriv du1 t * star (du1 t) + du1 t * star (deriv du1 t)) +
        (deriv dv1 t * star (dv1 t) + dv1 t * star (deriv dv1 t))
      have hG_int : IntervalIntegrable G volume x b :=
        (((intervalIntegrable_deriv_mul_star_add hxb (isInH1Interval_subinterval ha_sub hb hu1)).add
            (intervalIntegrable_deriv_mul_star_add hxb
              (isInH1Interval_subinterval ha_sub hb hv1))).add
          (intervalIntegrable_deriv_mul_star_add hxb
            (isInH1Interval_subinterval ha_sub hb hdu1))).add
          (intervalIntegrable_deriv_mul_star_add hxb (isInH1Interval_subinterval ha_sub hb hdv1))
      have hEx_eq : E x = -(∫ t in x..b, G t).re := by
        dsimp only [E, G]
        rw [hdiff1, hdiff2, hdiff3, hdiff4,
          intervalIntegral.integral_add
            (((intervalIntegrable_deriv_mul_star_add hxb
                (isInH1Interval_subinterval ha_sub hb hu1)).add
              (intervalIntegrable_deriv_mul_star_add hxb
                (isInH1Interval_subinterval ha_sub hb hv1))).add
              (intervalIntegrable_deriv_mul_star_add hxb
                (isInH1Interval_subinterval ha_sub hb hdu1)))
            (intervalIntegrable_deriv_mul_star_add hxb
              (isInH1Interval_subinterval ha_sub hb hdv1)),
          intervalIntegral.integral_add
            ((intervalIntegrable_deriv_mul_star_add hxb
              (isInH1Interval_subinterval ha_sub hb hu1)).add
              (intervalIntegrable_deriv_mul_star_add hxb
                (isInH1Interval_subinterval ha_sub hb hv1)))
            (intervalIntegrable_deriv_mul_star_add hxb
              (isInH1Interval_subinterval ha_sub hb hdu1)),
          intervalIntegral.integral_add
            (intervalIntegrable_deriv_mul_star_add hxb
              (isInH1Interval_subinterval ha_sub hb hu1))
            (intervalIntegrable_deriv_mul_star_add hxb
              (isInH1Interval_subinterval ha_sub hb hv1))]
        simp only [Complex.add_re]
        ring
      have hG_ae : ∀ᵐ t ∂volume.restrict (Ioc x b), ‖G t‖ ≤ (2 * K + 3) * M := by
        have hmono : ae (volume.restrict (Ioc x b)) ≤ ae (volume.restrict (Ioo (-1 : ℝ) 0)) := by
          rw [← restrict_Ioo_eq_restrict_Ioc]
          exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo ha_sub hb) le_rfl)
        filter_upwards [hdu1_eq.filter_mono hmono, hdv1_eq.filter_mono hmono,
          hddu1.filter_mono hmono, hddv1.filter_mono hmono,
          ae_restrict_mem measurableSet_Ioc] with t h1 h2 h3 h4 htI
        have ht_ab : t ∈ Icc a b := ⟨hx.1.trans htI.1.le, htI.2⟩
        have hEt : E t ≤ M := hE_le_M t ht_ab
        have hpair (z w : ℂ) : ‖z * star w + w * star z‖ ≤ 2 * (‖z‖ * ‖w‖) := by
          calc ‖z * star w + w * star z‖ ≤ ‖z * star w‖ + ‖w * star z‖ := norm_add_le _ _
            _ = 2 * (‖z‖ * ‖w‖) := by simp [mul_comm]; ring
        have hG_bd : ‖G t‖ ≤ 2 * (‖deriv u1 t‖ * ‖u1 t‖) + 2 * (‖deriv v1 t‖ * ‖v1 t‖) +
            2 * (‖deriv du1 t‖ * ‖du1 t‖) + 2 * (‖deriv dv1 t‖ * ‖dv1 t‖) := by
          dsimp only [G]
          exact (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add (hpair _ _) (hpair _ _))) (hpair _ _)))
            (hpair _ _))
        rw [h1, h2] at hG_bd
        exact hG_bd.trans (quad_form_bound hK (norm_nonneg _) (norm_nonneg _) hEt h3 h4)
      have hbd1 := integral_re_neg_le_of_ae_le hxb hG_int hG_ae
      rw [← hEx_eq] at hbd1
      calc E x ≤ (b - x) * ((2 * K + 3) * M) := hbd1
        _ ≤ (b - a) * ((2 * K + 3) * M) :=
            mul_le_mul_of_nonneg_right (by linarith [hx.1]) (by positivity)
        _ ≤ (1 / (2 * (2 * K + 3))) * ((2 * K + 3) * M) :=
            mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = (1 / 2 : ℝ) * M := by field_simp [show 2 * K + 3 ≠ 0 by linarith]
    exact hstep xm hxm_mem
  have hM_nn : 0 ≤ M := by dsimp only [M, E]; positivity
  have hM_zero : M = 0 := by linarith
  intro x hx
  have hEx0 : E x = 0 :=
    le_antisymm ((hE_le_M x hx).trans hM_zero.le) (by dsimp [E]; positivity)
  have h1 : ‖u1 x‖ ^ 2 = 0 := by
    dsimp [E] at hEx0
    nlinarith [sq_nonneg ‖v1 x‖, sq_nonneg ‖du1 x‖, sq_nonneg ‖dv1 x‖]
  have h2 : ‖v1 x‖ ^ 2 = 0 := by
    dsimp [E] at hEx0
    nlinarith [sq_nonneg ‖u1 x‖, sq_nonneg ‖du1 x‖, sq_nonneg ‖dv1 x‖]
  have h3 : ‖du1 x‖ ^ 2 = 0 := by
    dsimp [E] at hEx0
    nlinarith [sq_nonneg ‖u1 x‖, sq_nonneg ‖v1 x‖, sq_nonneg ‖dv1 x‖]
  have h4 : ‖dv1 x‖ ^ 2 = 0 := by
    dsimp [E] at hEx0
    nlinarith [sq_nonneg ‖u1 x‖, sq_nonneg ‖v1 x‖, sq_nonneg ‖du1 x‖]
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2),
    norm_eq_zero.mp (sq_eq_zero_iff.mp h3), norm_eq_zero.mp (sq_eq_zero_iff.mp h4)⟩

private lemma left_ode_zero_of_zero_at_zero
    {u1 v1 du1 dv1 : ℝ → ℂ}
    (hu1 : IsInH1Interval (-1) 0 u1) (hv1 : IsInH1Interval (-1) 0 v1)
    (hdu1 : IsInH1Interval (-1) 0 du1) (hdv1 : IsInH1Interval (-1) 0 dv1)
    (hdu1_eq : deriv u1 =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)] du1)
    (hdv1_eq : deriv v1 =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)] dv1)
    {K : ℝ} (hK : 0 ≤ K)
    (hddu1 : ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 0),
      ‖deriv du1 x‖ ≤ K * (‖u1 x‖ + ‖v1 x‖))
    (hddv1 : ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 0),
      ‖deriv dv1 x‖ ≤ K * (‖u1 x‖ + ‖v1 x‖))
    (hz0 : u1 0 = 0 ∧ v1 0 = 0 ∧ du1 0 = 0 ∧ dv1 0 = 0) :
    ∀ x ∈ Icc (-1 : ℝ) 0, u1 x = 0 ∧ v1 x = 0 := by
  let N : ℕ := ⌈2 * (2 * K + 3)⌉₊ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hstep_len : 1 / (N : ℝ) ≤ 1 / (2 * (2 * K + 3)) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hceil : 2 * (2 * K + 3) ≤ (⌈2 * (2 * K + 3)⌉₊ : ℝ) := Nat.le_ceil _
    have hN_cast : (N : ℝ) = (⌈2 * (2 * K + 3)⌉₊ : ℝ) + 1 := by simp [N]
    linarith
  have hgrid : ∀ k : ℕ, k ≤ N →
      ∀ x ∈ Icc (-(k : ℝ) / (N : ℝ)) 0,
        u1 x = 0 ∧ v1 x = 0 ∧ du1 x = 0 ∧ dv1 x = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      simp only [Nat.cast_zero, neg_zero, zero_div, Icc_self, mem_singleton_iff] at hx
      rwa [hx]
    | succ m ih =>
      intro hm x hx
      have hm_le : m ≤ N := Nat.le_of_succ_le hm
      set b : ℝ := -(m : ℝ) / (N : ℝ)
      set a : ℝ := -((m + 1 : ℕ) : ℝ) / (N : ℝ)
      have hb_zero := ih hm_le b
        (left_mem_Icc.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m))
          hN_pos.le))
      by_cases hxb : b ≤ x
      · exact ih hm_le x ⟨hxb, hx.2⟩
      · push Not at hxb
        have ha_ge : -1 ≤ a := by
          dsimp only [a]
          rw [neg_div, neg_le_neg_iff, div_le_one hN_pos]
          exact Nat.cast_le.mpr hm
        have hab : a ≤ b := by
          dsimp only [a, b]
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
        have hb_le : b ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) hN_pos.le
        have hlen : b - a ≤ 1 / (2 * (2 * K + 3)) := by
          have hba : b - a = 1 / (N : ℝ) := by
            dsimp only [a, b]; push_cast; ring
          rw [hba]; exact hstep_len
        exact left_ode_energy_step_zero hu1 hv1 hdu1 hdv1 hdu1_eq hdv1_eq hK hddu1 hddv1
          ha_ge hab hb_le hlen hb_zero x ⟨hx.1, hxb.le⟩
  intro x hx
  have hN_res := hgrid N le_rfl x (by
    have hdiv : -(N : ℝ) / (N : ℝ) = -1 := by field_simp [hN_pos.ne']
    rwa [hdiv])
  exact ⟨hN_res.1, hN_res.2.1⟩

end SubintervalHelpers

/-! ### 2. Injectivity of `i μ I - A` along the imaginary axis -/

section ImaginaryInjectivity

private lemma left_rep_at_zero (w : W12Complex volume omegaFull) :
    W12Complex.intervalRepresentative (a := (-1 : ℝ)) (b := (0 : ℝ)) (by norm_num)
      (W12Complex.restrictIntervalL (a := (-1 : ℝ)) (b := (1 : ℝ)) (c := (-1 : ℝ)) (d := (0 : ℝ))
        le_rfl (by norm_num) w) ⟨0, right_mem_Icc.2 (by norm_num)⟩ =
    W12Complex.intervalRepresentative (a := (-1 : ℝ)) (b := (1 : ℝ)) (by norm_num) w
      ⟨0, ⟨by norm_num, by norm_num⟩⟩ :=
  W12Complex.intervalRepresentative_restrictIntervalL (a := (-1 : ℝ)) (b := (1 : ℝ))
    (c := (-1 : ℝ)) (d := (0 : ℝ)) (by norm_num) le_rfl (by norm_num) (by norm_num) w
    ⟨0, right_mem_Icc.2 (by norm_num)⟩

private lemma w12_zero_of_value_eq_zero (w : w12ZeroSubmodule volume omegaFull)
    (hw : W12Complex.value w.1 = 0) : w = 0 := by
  apply Subtype.ext; apply W12Complex.ext_value
  rw [hw]; exact (map_zero (W12Complex.valueL (mu := volume) (Omega := omegaFull))).symm

private lemma imag_kernel_right_zero {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d) {μ : ℝ}
    (hμ : μ ≠ 0) {U : (coupledWaveOp c hc d).domain}
    (hU : (Complex.I * (μ : ℂ)) • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U = 0) :
    (W12Complex.value (U : CoupledWaveSpace c hc).u1.1 : ℝ → ℂ) =ᵐ[
      volume.restrict (omegaRight : Set ℝ)] 0 ∧
    (W12Complex.value (U : CoupledWaveSpace c hc).v1.1 : ℝ → ℂ) =ᵐ[
      volume.restrict (omegaRight : Set ℝ)] 0 ∧
    W12Complex.intervalRepresentative (a := -1) (b := 1) (by norm_num)
      (U : CoupledWaveSpace c hc).u1.1 ⟨0, ⟨by norm_num, by norm_num⟩⟩ = 0 ∧
    W12Complex.intervalRepresentative (a := -1) (b := 1) (by norm_num)
      (U : CoupledWaveSpace c hc).v1.1 ⟨0, ⟨by norm_num, by norm_num⟩⟩ = 0 ∧
    W12Complex.intervalRepresentative (a := -1) (b := 1) (by norm_num)
      (domStressSum U) ⟨0, ⟨by norm_num, by norm_num⟩⟩ = 0 ∧
    W12Complex.intervalRepresentative (a := -1) (b := 1) (by norm_num)
      (W22Complex.derivW12L (-1) 1 (domV1W22 U)) ⟨0, ⟨by norm_num, by norm_num⟩⟩ = 0 := by
  set lam : ℂ := Complex.I * (μ : ℂ)
  have hlam_ne : lam ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hμ)
  have hu1_eq : (U : CoupledWaveSpace c hc).u2 =
      lam • W12Complex.value (U : CoupledWaveSpace c hc).u1.1 := by
    have h := congrArg CoupledWaveSpace.u1 hU
    rw [u1_sub, u1_smul, coupledWaveOp_apply_u1] at h
    have h' := sub_eq_zero.mp h
    rw [← value_domU2W12 U, ← h', Submodule.coe_smul_of_tower, ← W12Complex.valueL_apply,
      map_smul, W12Complex.valueL_apply]
  have hv1_eq : (U : CoupledWaveSpace c hc).v2 =
      lam • W12Complex.value (U : CoupledWaveSpace c hc).v1.1 := by
    have h := congrArg CoupledWaveSpace.v1 hU
    rw [v1_sub, v1_smul, coupledWaveOp_apply_v1] at h
    have h' := sub_eq_zero.mp h
    rw [← value_domV2W12 U, ← h', Submodule.coe_smul_of_tower, ← W12Complex.valueL_apply,
      map_smul, W12Complex.valueL_apply]
  have hu2_eq : W12Complex.grad (domStressSum U) =
      lam • (U : CoupledWaveSpace c hc).u2 + (U : CoupledWaveSpace c hc).v2 := by
    have h := congrArg CoupledWaveSpace.u2 hU
    rw [u2_sub, u2_smul, coupledWaveOp_apply_u2] at h
    exact eq_add_of_sub_eq (sub_eq_zero.mp h).symm
  have hdiss : d * ‖lpRestrictRightL (W12Complex.grad (domU2W12 U).1)‖ ^ 2 = 0 := by
    have h0 : (⟪lam • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U,
        (U : CoupledWaveSpace c hc)⟫_ℂ).re = 0 := by
      rw [hU, inner_zero_left, Complex.zero_re]
    rw [inner_sub_left, inner_smul_left, Complex.sub_re] at h0
    have hlam_re : (starRingEnd ℂ lam * ⟪(U : CoupledWaveSpace c hc),
        (U : CoupledWaveSpace c hc)⟫_ℂ).re = 0 := by
      have him : (⟪(U : CoupledWaveSpace c hc), (U : CoupledWaveSpace c hc)⟫_ℂ).im = 0 := by
        simpa using inner_self_im (𝕜 := ℂ) (U : CoupledWaveSpace c hc)
      rw [Complex.mul_re, him]
      simp [lam]
    rw [hlam_re, zero_sub, re_inner_coupledWaveOp_self c hc d U] at h0
    linarith
  have hgrad_u2_right : lpRestrictRightL (W12Complex.grad (domU2W12 U).1) = 0 := by
    have hsq : ‖lpRestrictRightL (W12Complex.grad (domU2W12 U).1)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hdiss).resolve_left hd.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hu2_right_zero :
      (W12Complex.value (domU2W12 U).1 : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] 0 := by
    apply w12_eq_zero_of_grad_right_zero_and_right_zero _ hgrad_u2_right
    exact congrArg Prod.snd
      ((W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL (a := -1) (b := 1)
        (by norm_num) _).1 (domU2W12_mem_w12ZeroSubmodule U))
  have hmonoR : ae (volume.restrict (omegaRight : Set ℝ)) ≤
      ae (volume.restrict (omegaFull : Set ℝ)) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl)
  have hu1_right_zero :
      (W12Complex.value (U : CoupledWaveSpace c hc).u1.1 : ℝ → ℂ) =ᵐ[
        volume.restrict (omegaRight : Set ℝ)] 0 := by
    have hae3 := Lp.coeFn_smul lam (W12Complex.value (U : CoupledWaveSpace c hc).u1.1)
    filter_upwards [hu2_right_zero,
      (hu1_eq ▸ hae3).filter_mono hmonoR] with x h1 h4
    rw [value_domU2W12 U] at h1
    rw [h1, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h4
    exact (mul_eq_zero.mp h4.symm).resolve_left hlam_ne
  have grad_ae_zero_right :
      ∀ (w : W12Complex volume omegaFull),
        (W12Complex.value w : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] 0 →
        (W12Complex.grad w : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] 0 := by
    intro w hw
    have hwR : W12Complex.restrictIntervalL (a := -1) (b := 1) (c := 0) (d := 1)
        (by norm_num) le_rfl w = 0 := by
      apply W12Complex.ext_value
      rw [← W12Complex.valueL_apply (u := 0), map_zero]
      apply Lp.ext
      filter_upwards [W12Complex.value_restrictIntervalL_ae (a := -1) (b := 1) (c := 0) (d := 1)
          (by norm_num) le_rfl w, hw,
        Lp.coeFn_zero ℂ 2 (volume.restrict (omegaRight : Set ℝ))] with x h1 h2 h3
      rw [h1, h2, h3]
    have hg0 : (W12Complex.grad (W12Complex.restrictIntervalL (a := -1) (b := 1) (c := 0) (d := 1)
        (by norm_num) le_rfl w) : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] 0 := by
      rw [hwR, ← W12Complex.gradL_apply, map_zero]
      exact Lp.coeFn_zero ℂ 2 (volume.restrict (omegaRight : Set ℝ))
    filter_upwards [W12Complex.grad_restrictIntervalL_ae (a := -1) (b := 1) (c := 0) (d := 1)
        (by norm_num) le_rfl w, hg0] with x h1 h2
    rw [← h1, h2]
  have hgrad_u1_right :
      (W12Complex.grad (U : CoupledWaveSpace c hc).u1.1 : ℝ → ℂ) =ᵐ[
        volume.restrict (omegaRight : Set ℝ)] 0 :=
    grad_ae_zero_right _ hu1_right_zero
  have hstress_right_zero :
      (W12Complex.value (domStressSum U) : ℝ → ℂ) =ᵐ[
        volume.restrict (omegaRight : Set ℝ)] 0 := by
    filter_upwards [(Lp.coeFn_add (W12Complex.grad (U : CoupledWaveSpace c hc).u1.1)
        (dampingMulL d (W12Complex.grad (domU2W12 U).1))).filter_mono hmonoR,
      hgrad_u1_right,
      dampingMulL_apply_ae_right d (W12Complex.grad (domU2W12 U).1),
      lpRestrictRightL_apply_ae (W12Complex.grad (domU2W12 U).1),
      hgrad_u2_right ▸ Lp.coeFn_zero ℂ 2 (volume.restrict (omegaRight : Set ℝ))]
      with x hadd hg1 hdm hr1 hr2
    rw [value_domStressSum U, hadd, Pi.add_apply, hg1, hdm, ← hr1, hr2]
    simp
  have hgrad_stress_right :
      (W12Complex.grad (domStressSum U) : ℝ → ℂ) =ᵐ[
        volume.restrict (omegaRight : Set ℝ)] 0 :=
    grad_ae_zero_right _ hstress_right_zero
  have hv2_right_zero :
      ((U : CoupledWaveSpace c hc).v2 : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] 0 := by
    have hu2_val_right :
        ((U : CoupledWaveSpace c hc).u2 : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] 0 := by
      rwa [← value_domU2W12 U]
    filter_upwards [(hu2_eq ▸ Lp.coeFn_add (lam • (U : CoupledWaveSpace c hc).u2)
        (U : CoupledWaveSpace c hc).v2).filter_mono hmonoR,
      (Lp.coeFn_smul lam (U : CoupledWaveSpace c hc).u2).filter_mono hmonoR,
      hgrad_stress_right, hu2_val_right]
      with x hadd hsm hgs hu2z
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hu2z, Pi.zero_apply, smul_zero, zero_add] at hgs
    exact hgs
  have hv1_right_zero :
      (W12Complex.value (U : CoupledWaveSpace c hc).v1.1 : ℝ → ℂ) =ᵐ[
        volume.restrict (omegaRight : Set ℝ)] 0 := by
    filter_upwards [hv2_right_zero,
      (hv1_eq ▸ Lp.coeFn_smul lam
        (W12Complex.value (U : CoupledWaveSpace c hc).v1.1)).filter_mono hmonoR]
      with x hv2z hsm
    rw [hv2z, Pi.smul_apply, smul_eq_mul] at hsm
    exact (mul_eq_zero.mp hsm.symm).resolve_left hlam_ne
  have hgrad_v1_right :
      (W12Complex.grad (U : CoupledWaveSpace c hc).v1.1 : ℝ → ℂ) =ᵐ[
        volume.restrict (omegaRight : Set ℝ)] 0 :=
    grad_ae_zero_right _ hv1_right_zero
  refine ⟨hu1_right_zero, hv1_right_zero,
    intervalRepresentative_zero_of_ae_zero_right _ hu1_right_zero,
    intervalRepresentative_zero_of_ae_zero_right _ hv1_right_zero,
    intervalRepresentative_zero_of_ae_zero_right _ hstress_right_zero, ?_⟩
  apply intervalRepresentative_zero_of_ae_zero_right
  filter_upwards [hgrad_v1_right] with x h2
  rw [W22Complex.value_derivW12L, lowerOrder_domV1W22 U]; exact h2

/-- **Injectivity on the imaginary axis** (`Section 3, Step 1`): for `c > 0`, `d > 0`, and every
`μ : ℝ`, `ker (i μ I - coupledWaveOp c hc d) = {0}`. -/
theorem coupledWaveOp_sub_imag_injective {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d) (μ : ℝ) :
    Function.Injective (fun U : (coupledWaveOp c hc d).domain ↦
      (Complex.I * (μ : ℂ)) • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U) := by
  let L : (coupledWaveOp c hc d).domain →ₗ[ℂ] CoupledWaveSpace c hc :=
    (Complex.I * (μ : ℂ)) • (coupledWaveOp c hc d).domain.subtype - (coupledWaveOp c hc d).toFun
  change Function.Injective L
  rw [injective_iff_map_eq_zero]
  intro U hU
  change (Complex.I * (μ : ℂ)) • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U = 0 at hU
  by_cases hμ : μ = 0
  · subst hμ
    simp only [Complex.ofReal_zero, mul_zero, zero_smul, zero_sub, neg_eq_zero] at hU
    have h0 := zero_mem_resolventSet_coupledWaveOp hc d
    have hres := LinearPMap.resolvent_smul_sub_apply h0 U
    rw [zero_smul, zero_sub, hU, neg_zero, map_zero] at hres
    exact Subtype.ext hres.symm
  · obtain ⟨hu1_right_zero, hv1_right_zero, hu1_at_0, hv1_at_0, hstress_at_0, hdv1_at_0⟩ :=
      imag_kernel_right_zero hc hd hμ hU
    set lam : ℂ := Complex.I * (μ : ℂ)
    have hu1_eq : (U : CoupledWaveSpace c hc).u2 =
        lam • W12Complex.value (U : CoupledWaveSpace c hc).u1.1 := by
      have h := congrArg CoupledWaveSpace.u1 hU
      rw [u1_sub, u1_smul, coupledWaveOp_apply_u1] at h
      have h' := sub_eq_zero.mp h
      rw [← value_domU2W12 U, ← h', Submodule.coe_smul_of_tower, ← W12Complex.valueL_apply,
        map_smul, W12Complex.valueL_apply]
    have hv1_eq : (U : CoupledWaveSpace c hc).v2 =
        lam • W12Complex.value (U : CoupledWaveSpace c hc).v1.1 := by
      have h := congrArg CoupledWaveSpace.v1 hU
      rw [v1_sub, v1_smul, coupledWaveOp_apply_v1] at h
      have h' := sub_eq_zero.mp h
      rw [← value_domV2W12 U, ← h', Submodule.coe_smul_of_tower, ← W12Complex.valueL_apply,
        map_smul, W12Complex.valueL_apply]
    have hu2_eq : W12Complex.grad (domStressSum U) =
        lam • (U : CoupledWaveSpace c hc).u2 + (U : CoupledWaveSpace c hc).v2 := by
      have h := congrArg CoupledWaveSpace.u2 hU
      rw [u2_sub, u2_smul, coupledWaveOp_apply_u2] at h
      exact eq_add_of_sub_eq (sub_eq_zero.mp h).symm
    have hv2_eq : (c : ℂ) • W22Complex.secondDeriv (domV1W22 U) =
        lam • (U : CoupledWaveSpace c hc).v2 - (U : CoupledWaveSpace c hc).u2 := by
      have h := congrArg CoupledWaveSpace.v2 hU
      rw [v2_sub, v2_smul, coupledWaveOp_apply_v2] at h
      exact eq_sub_of_add_eq (sub_eq_zero.mp h).symm
    let u1L_w : W12Complex volume omegaLeft :=
      W12Complex.restrictIntervalL (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num)
        (U : CoupledWaveSpace c hc).u1.1
    let v1L_w : W12Complex volume omegaLeft :=
      W12Complex.restrictIntervalL (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num)
        (U : CoupledWaveSpace c hc).v1.1
    let du1L_w : W12Complex volume omegaLeft :=
      W12Complex.restrictIntervalL (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num)
        (domStressSum U)
    let dv1L_w : W12Complex volume omegaLeft :=
      W12Complex.restrictIntervalL (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num)
        (W22Complex.derivW12L (-1) 1 (domV1W22 U))
    let u1f : ℝ → ℂ := fun x ↦ W12Complex.intervalRepresentative (a := -1) (b := 0) (by norm_num)
      u1L_w (projIcc (-1) 0 (by norm_num) x)
    let v1f : ℝ → ℂ := fun x ↦ W12Complex.intervalRepresentative (a := -1) (b := 0) (by norm_num)
      v1L_w (projIcc (-1) 0 (by norm_num) x)
    let du1f : ℝ → ℂ := fun x ↦ W12Complex.intervalRepresentative (a := -1) (b := 0) (by norm_num)
      du1L_w (projIcc (-1) 0 (by norm_num) x)
    let dv1f : ℝ → ℂ := fun x ↦ W12Complex.intervalRepresentative (a := -1) (b := 0) (by norm_num)
      dv1L_w (projIcc (-1) 0 (by norm_num) x)
    have hmonoL : ae (volume.restrict (omegaLeft : Set ℝ)) ≤
        ae (volume.restrict (omegaFull : Set ℝ)) :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right (by norm_num)) le_rfl)
    have hdu1f_eq : deriv u1f =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)] du1f := by
      filter_upwards [W12Complex.grad_ae_eq_deriv_intervalRepresentative (a := -1) (b := 0)
          (by norm_num) u1L_w,
        W12Complex.grad_restrictIntervalL_ae (a := -1) (b := 1) (c := -1) (d := 0)
          le_rfl (by norm_num) (U : CoupledWaveSpace c hc).u1.1,
        (Lp.coeFn_add (W12Complex.grad (U : CoupledWaveSpace c hc).u1.1)
          (dampingMulL d (W12Complex.grad (domU2W12 U).1))).filter_mono hmonoL,
        dampingMulL_apply_ae_left d (W12Complex.grad (domU2W12 U).1),
        W12Complex.value_restrictIntervalL_ae (a := -1) (b := 1) (c := -1) (d := 0)
          le_rfl (by norm_num) (domStressSum U),
        W12Complex.value_ae_eq_intervalRepresentative (a := -1) (b := 0) (by norm_num) du1L_w]
        with x h1 h2 h3 h4 h5 h6
      dsimp only [du1f]
      rw [← h1, h2, ← h6, h5, value_domStressSum U, h3, Pi.add_apply, h4, Pi.zero_apply, add_zero]
    have hdv1f_eq : deriv v1f =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)] dv1f := by
      filter_upwards [W12Complex.grad_ae_eq_deriv_intervalRepresentative (a := -1) (b := 0)
          (by norm_num) v1L_w,
        W12Complex.grad_restrictIntervalL_ae (a := -1) (b := 1) (c := -1) (d := 0)
          le_rfl (by norm_num) (U : CoupledWaveSpace c hc).v1.1,
        W12Complex.value_restrictIntervalL_ae (a := -1) (b := 1) (c := -1) (d := 0)
          le_rfl (by norm_num) (W22Complex.derivW12L (-1) 1 (domV1W22 U)),
        W12Complex.value_ae_eq_intervalRepresentative (a := -1) (b := 0) (by norm_num) dv1L_w]
        with x h1 h2 h3 h4
      dsimp only [dv1f]
      rw [← h1, h2, ← h4, h3, W22Complex.value_derivW12L, lowerOrder_domV1W22 U]
    let K : ℝ := ‖lam ^ 2‖ + ‖lam‖ + ‖lam‖ / c + ‖lam ^ 2‖ / c
    have hddu1f : ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 0),
        ‖deriv du1f x‖ ≤ K * (‖u1f x‖ + ‖v1f x‖) := by
      filter_upwards [W12Complex.grad_ae_eq_deriv_intervalRepresentative (a := -1) (b := 0)
          (by norm_num) du1L_w,
        W12Complex.grad_restrictIntervalL_ae (a := -1) (b := 1) (c := -1) (d := 0)
          le_rfl (by norm_num) (domStressSum U),
        (hu2_eq ▸ Lp.coeFn_add (lam • (U : CoupledWaveSpace c hc).u2)
          (U : CoupledWaveSpace c hc).v2).filter_mono hmonoL,
        (Lp.coeFn_smul lam (U : CoupledWaveSpace c hc).u2).filter_mono hmonoL,
        (hu1_eq ▸ Lp.coeFn_smul lam
          (W12Complex.value (U : CoupledWaveSpace c hc).u1.1)).filter_mono hmonoL,
        (hv1_eq ▸ Lp.coeFn_smul lam
          (W12Complex.value (U : CoupledWaveSpace c hc).v1.1)).filter_mono hmonoL,
        W12Complex.value_restrictIntervalL_ae (a := -1) (b := 1) (c := -1) (d := 0)
          le_rfl (by norm_num) (U : CoupledWaveSpace c hc).u1.1,
        W12Complex.value_restrictIntervalL_ae (a := -1) (b := 1) (c := -1) (d := 0)
          le_rfl (by norm_num) (U : CoupledWaveSpace c hc).v1.1,
        W12Complex.value_ae_eq_intervalRepresentative (a := -1) (b := 0) (by norm_num) u1L_w,
        W12Complex.value_ae_eq_intervalRepresentative (a := -1) (b := 0) (by norm_num) v1L_w]
        with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      rw [← h1, h2, h3, Pi.add_apply, h4, Pi.smul_apply, h5, h6, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, ← h7, ← h8, h9, h10]
      have hmul : lam * (lam * u1f x) + lam * v1f x = lam ^ 2 * u1f x + lam * v1f x := by ring
      rw [hmul]
      calc ‖lam ^ 2 * u1f x + lam * v1f x‖
          ≤ ‖lam ^ 2‖ * ‖u1f x‖ + ‖lam‖ * ‖v1f x‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le (norm_mul _ _).le)
        _ ≤ K * (‖u1f x‖ + ‖v1f x‖) := by
            dsimp only [K]
            nlinarith [norm_nonneg (u1f x), norm_nonneg (v1f x), norm_nonneg lam,
              norm_nonneg (lam ^ 2), div_nonneg (norm_nonneg lam) hc.le,
              div_nonneg (norm_nonneg (lam ^ 2)) hc.le]
    have hddv1f : ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 0),
        ‖deriv dv1f x‖ ≤ K * (‖u1f x‖ + ‖v1f x‖) := by
      have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      filter_upwards [W12Complex.grad_ae_eq_deriv_intervalRepresentative (a := -1) (b := 0)
          (by norm_num) dv1L_w,
        W12Complex.grad_restrictIntervalL_ae (a := -1) (b := 1) (c := -1) (d := 0)
          le_rfl (by norm_num) (W22Complex.derivW12L (-1) 1 (domV1W22 U)),
        (Lp.coeFn_smul (c : ℂ) (W22Complex.secondDeriv (domV1W22 U))).filter_mono hmonoL,
        (hv2_eq ▸ Lp.coeFn_sub (lam • (U : CoupledWaveSpace c hc).v2)
          (U : CoupledWaveSpace c hc).u2).filter_mono hmonoL,
        (Lp.coeFn_smul lam (U : CoupledWaveSpace c hc).v2).filter_mono hmonoL,
        (hu1_eq ▸ Lp.coeFn_smul lam
          (W12Complex.value (U : CoupledWaveSpace c hc).u1.1)).filter_mono hmonoL,
        (hv1_eq ▸ Lp.coeFn_smul lam
          (W12Complex.value (U : CoupledWaveSpace c hc).v1.1)).filter_mono hmonoL,
        W12Complex.value_restrictIntervalL_ae (a := -1) (b := 1) (c := -1) (d := 0)
          le_rfl (by norm_num) (U : CoupledWaveSpace c hc).u1.1,
        W12Complex.value_restrictIntervalL_ae (a := -1) (b := 1) (c := -1) (d := 0)
          le_rfl (by norm_num) (U : CoupledWaveSpace c hc).v1.1,
        W12Complex.value_ae_eq_intervalRepresentative (a := -1) (b := 0) (by norm_num) u1L_w,
        W12Complex.value_ae_eq_intervalRepresentative (a := -1) (b := 0) (by norm_num) v1L_w]
        with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      rw [← h1, h2, W22Complex.grad_derivW12L (-1) 1 (domV1W22 U)]
      have hsec : W22Complex.secondDeriv (domV1W22 U) x =
          (lam ^ 2 * v1f x - lam * u1f x) / (c : ℂ) := by
        apply mul_left_cancel₀ hc_ne
        rw [mul_div_cancel₀ _ hc_ne, ← smul_eq_mul, ← Pi.smul_apply, ← h3, h4,
          Pi.sub_apply, h5, Pi.smul_apply, h6, h7, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, ← h8, ← h9, h10, h11]
        ring
      rw [hsec, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
      calc ‖lam ^ 2 * v1f x - lam * u1f x‖ / c
          ≤ (‖lam ^ 2‖ * ‖v1f x‖ + ‖lam‖ * ‖u1f x‖) / c :=
            div_le_div_of_nonneg_right
              ((norm_sub_le _ _).trans (add_le_add (norm_mul _ _).le (norm_mul _ _).le)) hc.le
        _ ≤ K * (‖u1f x‖ + ‖v1f x‖) := by
            dsimp only [K]
            rw [add_div, mul_div_right_comm, mul_div_right_comm]
            nlinarith [norm_nonneg (u1f x), norm_nonneg (v1f x), norm_nonneg lam,
              norm_nonneg (lam ^ 2), div_nonneg (norm_nonneg lam) hc.le,
              div_nonneg (norm_nonneg (lam ^ 2)) hc.le]
    have hz0 : u1f 0 = 0 ∧ v1f 0 = 0 ∧ du1f 0 = 0 ∧ dv1f 0 = 0 := by
      have hp0 : projIcc (-1 : ℝ) 0 (by norm_num) 0 = ⟨0, right_mem_Icc.2 (by norm_num)⟩ :=
        projIcc_right (by norm_num)
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (congrArg (W12Complex.intervalRepresentative (a := -1) (b := 0)
          (by norm_num) u1L_w) hp0).trans
          ((left_rep_at_zero (U : CoupledWaveSpace c hc).u1.1).trans hu1_at_0)
      · exact (congrArg (W12Complex.intervalRepresentative (a := -1) (b := 0)
          (by norm_num) v1L_w) hp0).trans
          ((left_rep_at_zero (U : CoupledWaveSpace c hc).v1.1).trans hv1_at_0)
      · exact (congrArg (W12Complex.intervalRepresentative (a := -1) (b := 0)
          (by norm_num) du1L_w) hp0).trans
          ((left_rep_at_zero (domStressSum U)).trans hstress_at_0)
      · exact (congrArg (W12Complex.intervalRepresentative (a := -1) (b := 0)
          (by norm_num) dv1L_w) hp0).trans
          ((left_rep_at_zero (W22Complex.derivW12L (-1) 1 (domV1W22 U))).trans hdv1_at_0)
    have hK_nonneg : 0 ≤ K := by dsimp only [K]; positivity
    have hleft_zero := left_ode_zero_of_zero_at_zero
      (W12Complex.isInH1Interval_intervalRepresentative (a := -1) (b := 0) (by norm_num) u1L_w)
      (W12Complex.isInH1Interval_intervalRepresentative (a := -1) (b := 0) (by norm_num) v1L_w)
      (W12Complex.isInH1Interval_intervalRepresentative (a := -1) (b := 0) (by norm_num) du1L_w)
      (W12Complex.isInH1Interval_intervalRepresentative (a := -1) (b := 0) (by norm_num) dv1L_w)
      hdu1f_eq hdv1f_eq hK_nonneg hddu1f hddv1f hz0
    have hu1_left_zero :
        (W12Complex.value (U : CoupledWaveSpace c hc).u1.1 : ℝ → ℂ) =ᵐ[
          volume.restrict (omegaLeft : Set ℝ)] 0 := by
      filter_upwards [W12Complex.value_restrictIntervalL_ae (a := -1) (b := 1) (c := -1) (d := 0)
          le_rfl (by norm_num) (U : CoupledWaveSpace c hc).u1.1,
        W12Complex.value_ae_eq_intervalRepresentative (a := -1) (b := 0) (by norm_num) u1L_w,
        ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
      rw [← h1, h2, Pi.zero_apply]
      exact (hleft_zero x (Ioo_subset_Icc_self hx)).1
    have hv1_left_zero :
        (W12Complex.value (U : CoupledWaveSpace c hc).v1.1 : ℝ → ℂ) =ᵐ[
          volume.restrict (omegaLeft : Set ℝ)] 0 := by
      filter_upwards [W12Complex.value_restrictIntervalL_ae (a := -1) (b := 1) (c := -1) (d := 0)
          le_rfl (by norm_num) (U : CoupledWaveSpace c hc).v1.1,
        W12Complex.value_ae_eq_intervalRepresentative (a := -1) (b := 0) (by norm_num) v1L_w,
        ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
      rw [← h1, h2, Pi.zero_apply]
      exact (hleft_zero x (Ioo_subset_Icc_self hx)).2
    have hu1_v0 : W12Complex.value (U : CoupledWaveSpace c hc).u1.1 = 0 :=
      lp_eq_zero_of_ae_left_and_right _ hu1_left_zero hu1_right_zero
    have hv1_v0 : W12Complex.value (U : CoupledWaveSpace c hc).v1.1 = 0 :=
      lp_eq_zero_of_ae_left_and_right _ hv1_left_zero hv1_right_zero
    have hu1_full_zero : (U : CoupledWaveSpace c hc).u1 = 0 :=
      w12_zero_of_value_eq_zero (U : CoupledWaveSpace c hc).u1 hu1_v0
    have hv1_full_zero : (U : CoupledWaveSpace c hc).v1 = 0 :=
      w12_zero_of_value_eq_zero (U : CoupledWaveSpace c hc).v1 hv1_v0
    have hu2_full_zero : (U : CoupledWaveSpace c hc).u2 = 0 :=
      hu1_eq.trans ((congrArg (lam • ·) hu1_v0).trans (smul_zero lam))
    have hv2_full_zero : (U : CoupledWaveSpace c hc).v2 = 0 :=
      hv1_eq.trans ((congrArg (lam • ·) hv1_v0).trans (smul_zero lam))
    exact Subtype.ext (CoupledWaveSpace.ext hu1_full_zero hv1_full_zero
      hu2_full_zero hv2_full_zero)

end ImaginaryInjectivity

end Papers.arxiv_1909_09838

end

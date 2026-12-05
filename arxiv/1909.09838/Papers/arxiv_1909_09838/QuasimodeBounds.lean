module

public import Papers.arxiv_1909_09838.QuasimodeConstruction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Coupled Wave System with Localized Kelvin–Voigt Damping: Quasimode Bounds

Proves the high-frequency quasimode energy lower bound and resolvent-residual upper bound
(`quasimode_bounds`) for the quasimode family `U_n ∈ coupledWaveDomain c hc d` constructed in
`Papers.arxiv_1909_09838.QuasimodeConstruction` (Section 4, `main.tex:549–1022` of Fathi Hassine
and Nadia Souayeh, *Stability for coupled waves with locally disturbed Kelvin-Voigt damping*,
`arXiv:1909.09838v1`).

## Main declarations

* `quasimode_bounds`: for `c > 1` and `d > 0`, there exist `C_low > 0`, `C_res > 0`, and
  `N₀ : ℕ` such that for all `n ≥ N₀`, the quasimode `U` built from `quasimodeData` satisfies
  `C_low * |sin θ_n| * (k_n^2 * √k_n) - C_res * k_n^2 ≤ ‖U‖` and
  `‖(i ω_n I - A) U‖ ≤ C_res * (|sin θ_n| * (k_n * √k_n) + k_n)`.

## Source correspondence

* `arXiv:1909.09838v1` (`main.tex`):
  - Section 4, Theorem 4.1 (`main.tex:549–1022`): `quasimode_bounds`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_09838

open Filter _root_.MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped ENNReal NNReal InnerProductSpace Topology

section QuasimodeEstimates

private lemma integral_cos_modeWaveNum_sq (n : ℕ) :
    ∫ x in (-1 : ℝ)..0, Real.cos (modeWaveNum n * (x + 1)) ^ 2 = 1 / 2 := by
  have hk := modeWaveNum_pos n
  have hcongr : ∫ x in (-1 : ℝ)..0, Real.cos (modeWaveNum n * (x + 1)) ^ 2 =
      ∫ x in (-1 : ℝ)..0, (1 / 2 + Real.cos (2 * modeWaveNum n * (x + 1)) / 2) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show 2 * modeWaveNum n * (x + 1) = 2 * (modeWaveNum n * (x + 1)) by ring,
      Real.cos_two_mul]; ring
  have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 0,
      HasDerivAt (fun t ↦ t / 2 + Real.sin (2 * modeWaveNum n * (t + 1)) / (4 * modeWaveNum n))
        (1 / 2 + Real.cos (2 * modeWaveNum n * (x + 1)) / 2) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * modeWaveNum n * (t + 1)) (2 * modeWaveNum n) x := by
      simpa using ((hasDerivAt_id x).add_const 1).const_mul (2 * modeWaveNum n)
    have hs := (Real.hasDerivAt_sin _).comp x hlin
    exact (((hasDerivAt_id x).div_const 2).add (hs.div_const (4 * modeWaveNum n))).congr_deriv (by
      field_simp [hk.ne']; ring)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦
      1 / 2 + Real.cos (2 * modeWaveNum n * (x + 1)) / 2).intervalIntegrable (-1) 0)]
  have hsin2 : Real.sin (2 * modeWaveNum n) = 0 := by
    rw [modeWaveNum_def, show 2 * (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) =
      ((4 * (n + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  simp [hsin2]; norm_num

private lemma quasimode_freq_basics {c : ℝ} (hc : 1 < c) (n : ℕ) :
    0 < Real.sqrt c ∧ 0 < modeWaveNum n ∧ 2 * Real.pi ≤ modeWaveNum n ∧
      (1 : ℝ) ≤ modeWaveNum n ∧ (1 : ℝ) ≤ modeWaveNum n ^ 2 ∧
      0 < omegaSeq c n ∧ 0 < thetaSeq c n := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hk := modeWaveNum_pos n
  have hk_ge := modeWaveNum_ge n
  have hm1 : (1 : ℝ) ≤ modeWaveNum n := by linarith [Real.two_le_pi]
  exact ⟨Real.sqrt_pos.mpr hc0, hk, hk_ge, hm1, by nlinarith,
    omegaSeq_pos hc n, thetaSeq_pos hc n⟩

private lemma quasimode_norm_lower_bound {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ)
    (hsmall : fastWaveNum c n - modeWaveNum n ≤ 1 / 2)
    (U : (coupledWaveOp c (zero_lt_one.trans hc) d).domain)
    (hdv1L : W12Complex.grad (U : CoupledWaveSpace c (zero_lt_one.trans hc)).v1.1
      =ᵐ[volume.restrict (omegaLeft : Set ℝ)] (quasimodeData hc hd n hsmall).dv1L)
    {C_B_low C_B2 C_ck C_cth C_low C_res : ℝ}
    (hC_ck_nn : 0 ≤ C_ck) (hC_cth_nn : 0 ≤ C_cth)
    (hC_low_eq : C_low = (Real.sqrt c / 4) * C_B_low * C_ck)
    (hC_res_ge : (Real.sqrt c / 4) * C_B2 * C_ck + Real.sqrt c * C_cth ≤ C_res)
    (hB_lo : C_B_low * |Real.sin (thetaSeq c n)| * Real.sqrt (modeWaveNum n) - C_B2 ≤
      ‖qmModeB c d n‖)
    (hck_ge : C_ck * modeWaveNum n ^ 2 ≤
      omegaSeq c n * modeWaveNum n / (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2))
    (hcth_le : omegaSeq c n * thetaSeq c n / (c * (omegaSeq c n ^ 2 - modeWaveNum n ^ 2)) ≤
      C_cth) :
    C_low * |Real.sin (thetaSeq c n)| * (modeWaveNum n ^ 2 * Real.sqrt (modeWaveNum n)) -
      C_res * modeWaveNum n ^ 2 ≤ ‖(U : CoupledWaveSpace c (zero_lt_one.trans hc))‖ := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  obtain ⟨hsc, hk, hk_ge, hm1, hk_sq1, hω, hth⟩ := quasimode_freq_basics hc n
  have ⟨hω_low, _⟩ := omegaSeq_sq_bounds hc n
  set ck_r : ℝ := omegaSeq c n * modeWaveNum n / (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2)
  set cth_r : ℝ := omegaSeq c n * thetaSeq c n / (c * (omegaSeq c n ^ 2 - modeWaveNum n ^ 2))
  set sTh : ℝ := |Real.sin (thetaSeq c n)|
  have hgk_norm : ‖qmGammaK c n‖ * modeWaveNum n = ck_r := by
    dsimp only [ck_r]; rw [qmGammaK_def]
    have heq : ((omegaSeq c n : ℂ) ^ 2) - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2 =
        ((omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hω.le, Real.norm_of_nonneg (by linarith)]
    ring
  have hpt : ∀ x : ℝ,
      (1 / 4 : ℝ) * (‖qmModeB c d n‖ * ck_r) ^ 2 * Real.cos (modeWaveNum n * (x + 1)) ^ 2 -
        C_cth ^ 2 ≤ ‖(quasimodeData hc hd n hsmall).dv1L x‖ ^ 2 := by
    intro x
    rw [quasimodeData_dv1L_def]
    set A : ℂ := qmModeB c d n * qmGammaK c n * (modeWaveNum n : ℂ) *
      (Real.cos (modeWaveNum n * (x + 1)) : ℂ)
    set E : ℂ := qmGammaTheta c n * (thetaSeq c n : ℂ) *
      (Real.cos (thetaSeq c n * (x + 1)) : ℂ)
    have hA_norm : ‖A‖ = ‖qmModeB c d n‖ * ck_r * |Real.cos (modeWaveNum n * (x + 1))| := by
      dsimp only [A]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hk.le, Real.norm_eq_abs, ← hgk_norm]; ring
    have hE_norm : ‖E‖ ≤ C_cth := by
      dsimp only [E]
      have hgth_th : ‖qmGammaTheta c n‖ * thetaSeq c n = cth_r := by
        dsimp only [cth_r]; rw [qmGammaTheta_def]
        have heq : ((omegaSeq c n : ℂ) ^ 2) - (c : ℂ) * (thetaSeq c n : ℂ) ^ 2 =
            ((-c * (omegaSeq c n ^ 2 - modeWaveNum n ^ 2) : ℝ) : ℂ) := by
          push_cast; exact_mod_cast omegaSeq_sub_c_thetaSeq_sq hc n
        rw [heq, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hω.le, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos hc0, abs_of_pos (by nlinarith)]
        ring
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hth.le,
        Real.norm_eq_abs, hgth_th]
      calc cth_r * |Real.cos (thetaSeq c n * (x + 1))| ≤ C_cth * 1 :=
            mul_le_mul hcth_le (Real.abs_cos_le_one _) (abs_nonneg _) hC_cth_nn
        _ = C_cth := mul_one _
    have htri : ‖A‖ - C_cth ≤ ‖E + A‖ := by
      have h1 := norm_sub_norm_le A (-E)
      rw [sub_neg_eq_add, add_comm, norm_neg] at h1; linarith
    have hsq1 : (1 / 2 : ℝ) * ‖A‖ ^ 2 - C_cth ^ 2 ≤ (‖A‖ - C_cth) ^ 2 := by
      nlinarith [sq_nonneg (‖A‖ - 2 * C_cth)]
    have hsq_ea : (1 / 2 : ℝ) * ‖A‖ ^ 2 - C_cth ^ 2 ≤ ‖E + A‖ ^ 2 := by
      by_cases hnn : 0 ≤ ‖A‖ - C_cth
      · exact hsq1.trans (pow_le_pow_left₀ hnn htri 2)
      · push Not at hnn
        have ha_le : ‖A‖ ≤ C_cth := by linarith
        have ha_sq : ‖A‖ ^ 2 ≤ C_cth ^ 2 := pow_le_pow_left₀ (norm_nonneg A) ha_le 2
        have hneg : (1 / 2 : ℝ) * ‖A‖ ^ 2 - C_cth ^ 2 ≤ 0 := by
          nlinarith [sq_nonneg ‖A‖, sq_nonneg C_cth]
        exact hneg.trans (sq_nonneg _)
    have hq : (1 / 4 : ℝ) * (‖qmModeB c d n‖ * ck_r) ^ 2 *
        Real.cos (modeWaveNum n * (x + 1)) ^ 2 ≤ (1 / 2 : ℝ) * ‖A‖ ^ 2 := by
      have hA_sq : ‖A‖ ^ 2 =
          (‖qmModeB c d n‖ * ck_r) ^ 2 * Real.cos (modeWaveNum n * (x + 1)) ^ 2 := by
        rw [hA_norm, mul_pow, sq_abs]
      rw [hA_sq]
      linarith [sq_nonneg (‖qmModeB c d n‖ * ck_r * Real.cos (modeWaveNum n * (x + 1)))]
    linarith
  have hint_ge : (1 / 8 : ℝ) * (‖qmModeB c d n‖ * ck_r) ^ 2 - C_cth ^ 2 ≤
      ∫ x in (-1 : ℝ)..0, ‖(quasimodeData hc hd n hsmall).dv1L x‖ ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on (by norm_num)
      (((Real.continuous_cos.comp (continuous_const.mul
        (continuous_id.add continuous_const))).pow 2).const_mul _ |>.sub continuous_const
        |>.intervalIntegrable (μ := volume) (-1) 0)
      ((continuous_norm.comp (continuous_iff_continuousAt.mpr fun x ↦
        ((quasimodeData hc hd n hsmall).hdv1L x).continuousAt)).pow 2
        |>.intervalIntegrable (μ := volume) (-1) 0)
      fun x _ ↦ hpt x
    dsimp only [Function.comp_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.add_apply,
      id_eq] at h1
    have hf_int : IntervalIntegrable
        (fun u : ℝ ↦ (1 / 4 : ℝ) * (‖qmModeB c d n‖ * ck_r) ^ 2 *
          Real.cos (modeWaveNum n * (u + 1)) ^ 2) volume (-1) 0 :=
      (by fun_prop : Continuous fun u : ℝ ↦
        (1 / 4 : ℝ) * (‖qmModeB c d n‖ * ck_r) ^ 2 * Real.cos (modeWaveNum n * (u + 1)) ^ 2)
        |>.intervalIntegrable (-1) 0
    rw [intervalIntegral.integral_sub hf_int intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_cos_modeWaveNum_sq n,
      intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hnorm_U_ge : (Real.sqrt c / 4) * (‖qmModeB c d n‖ * ck_r) - Real.sqrt c * C_cth ≤
      ‖(U : CoupledWaveSpace c hc0)‖ := by
    by_cases hnn : 0 ≤ (Real.sqrt c / 4) * (‖qmModeB c d n‖ * ck_r) - Real.sqrt c * C_cth
    · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [norm_sq_eq]
      have hg_ge := lp_norm_sq_restrict_ge (quasimodeData hc hd n hsmall).dv1L hdv1L
      have h1 : ((Real.sqrt c / 4) * (‖qmModeB c d n‖ * ck_r) - Real.sqrt c * C_cth) ^ 2 ≤
          c * ((1 / 8 : ℝ) * (‖qmModeB c d n‖ * ck_r) ^ 2 - C_cth ^ 2) := by
        have hsc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0.le
        have hck_nn : 0 ≤ ck_r := by
          dsimp only [ck_r]; have : 0 < omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2 := by linarith
          positivity
        have hsum_nn : 0 ≤ (Real.sqrt c / 4) * (‖qmModeB c d n‖ * ck_r) + 3 * Real.sqrt c * C_cth :=
          by positivity
        have hprod_nn := mul_nonneg hnn hsum_nn
        have hY_nn : 0 ≤ (Real.sqrt c * C_cth) ^ 2 := sq_nonneg _
        nlinarith
      have h2 : c * ((1 / 8 : ℝ) * (‖qmModeB c d n‖ * ck_r) ^ 2 - C_cth ^ 2) ≤
          c * ‖W12Complex.grad (U : CoupledWaveSpace c hc0).v1.1‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hint_ge.trans hg_ge) hc0.le
      have h_other : 0 ≤ ‖W12Complex.grad (U : CoupledWaveSpace c hc0).u1.1‖ ^ 2 +
          ‖(U : CoupledWaveSpace c hc0).u2‖ ^ 2 + ‖(U : CoupledWaveSpace c hc0).v2‖ ^ 2 :=
        add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
      linarith
    · push Not at hnn; exact hnn.le.trans (norm_nonneg _)
  have hck_prod : (C_B_low * sTh * Real.sqrt (modeWaveNum n) - C_B2) *
      (C_ck * modeWaveNum n ^ 2) ≤ ‖qmModeB c d n‖ * ck_r := by
    by_cases hnn : 0 ≤ C_B_low * sTh * Real.sqrt (modeWaveNum n) - C_B2
    · exact mul_le_mul hB_lo hck_ge (by positivity) (norm_nonneg _)
    · push Not at hnn
      exact (mul_nonpos_of_nonpos_of_nonneg hnn.le (by positivity)).trans
        (mul_nonneg (norm_nonneg _) (by
          dsimp only [ck_r]; have : 0 < omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2 := by linarith
          positivity))
  calc C_low * sTh * (modeWaveNum n ^ 2 * Real.sqrt (modeWaveNum n)) - C_res * modeWaveNum n ^ 2
      ≤ (Real.sqrt c / 4) * ((C_B_low * sTh * Real.sqrt (modeWaveNum n) - C_B2) *
          (C_ck * modeWaveNum n ^ 2)) - Real.sqrt c * C_cth := by
        rw [hC_low_eq]
        have h1 : Real.sqrt c * C_cth ≤ Real.sqrt c * C_cth * modeWaveNum n ^ 2 :=
          le_mul_of_one_le_right (mul_nonneg hsc.le hC_cth_nn) hk_sq1
        have h2 : ((Real.sqrt c / 4) * C_B2 * C_ck + Real.sqrt c * C_cth) * modeWaveNum n ^ 2 ≤
            C_res * modeWaveNum n ^ 2 :=
          mul_le_mul_of_nonneg_right hC_res_ge (sq_nonneg _)
        linarith
    _ ≤ (Real.sqrt c / 4) * (‖qmModeB c d n‖ * ck_r) - Real.sqrt c * C_cth := by gcongr
    _ ≤ ‖(U : CoupledWaveSpace c hc0)‖ := hnorm_U_ge

private lemma quasimode_modeB_bounds {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ)
    {C_omega C_th C_1d C_v0 C_corr c_1e C_blc C_br C_B1 C_B2 C_den_hi C_B_low : ℝ}
    (hC_omega_nn : 0 ≤ C_omega) (hC_th_nn : 0 ≤ C_th) (hC_1d_nn : 0 ≤ C_1d)
    (hC_v0_nn : 0 ≤ C_v0) (hC_corr_nn : 0 ≤ C_corr) (hc1e_pos : 0 < c_1e)
    (hC_blc_nn : 0 ≤ C_blc) (hC_br_nn : 0 ≤ C_br)
    (hC_B1_eq : C_B1 = 2 * C_1d * C_blc * C_br)
    (hC_B2_eq : C_B2 = (1 + C_1d * C_corr * C_v0) * C_th)
    (hC_den_hi_eq : C_den_hi = 1 + 2 * C_1d * C_corr * C_omega)
    (hC_B_low_eq : C_B_low =
      (d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e) / C_den_hi)
    (hth_le : thetaSeq c n ≤ C_th * modeWaveNum n)
    (hgth_bd : ‖qmGammaTheta c n‖ ≤ C_v0 / modeWaveNum n)
    (hgk_bd : ‖qmGammaK c n‖ ≤ (C_omega / (1 / 2)) * modeWaveNum n)
    (hcorr_bd : ‖qmFastCorr c d n‖ ≤ C_corr / modeWaveNum n ^ 2)
    (hblc_hi : ‖qmBlCoeff c d n‖ ≤ C_blc * |Real.sin (thetaSeq c n)|)
    (hblc_lo : (1 / 4 : ℝ) * |Real.sin (thetaSeq c n)| ≤ ‖qmBlCoeff c d n‖)
    (h1d_hi : ‖(1 : ℂ) + (Complex.I * (omegaSeq c n : ℂ)) * (d : ℂ)‖ ≤ C_1d * modeWaveNum n)
    (h1d_lo : d * Real.sqrt c * modeWaveNum n ≤
      ‖(1 : ℂ) + (Complex.I * (omegaSeq c n : ℂ)) * (d : ℂ)‖)
    (hdbl0_hi : ‖dBlReflExp c d n 0‖ ≤ 2 * C_br * Real.sqrt (modeWaveNum n))
    (hdbl0_lo : Real.sqrt (Real.sqrt c / d) * c_1e * Real.sqrt (modeWaveNum n) ≤
      ‖dBlReflExp c d n 0‖) :
    ‖qmModeB c d n‖ ≤ C_B1 * |Real.sin (thetaSeq c n)| * Real.sqrt (modeWaveNum n) + C_B2 ∧
      C_B_low * |Real.sin (thetaSeq c n)| * Real.sqrt (modeWaveNum n) - C_B2 ≤ ‖qmModeB c d n‖ := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  obtain ⟨hsc, hk, hk_ge, hm1, hk_sq1, hω, hth⟩ := quasimode_freq_basics hc n
  have ⟨hω_low, _⟩ := omegaSeq_sq_bounds hc n
  set sTh : ℝ := |Real.sin (thetaSeq c n)|
  have hsTh_nn : 0 ≤ sTh := abs_nonneg _
  have hC_B2_nn : 0 ≤ C_B2 := by rw [hC_B2_eq]; positivity
  have hC_den_hi_ge1 : 1 ≤ C_den_hi := by
    rw [hC_den_hi_eq]; linarith [show 0 ≤ 2 * C_1d * C_corr * C_omega by positivity]
  have hC_den_hi_pos : 0 < C_den_hi := by linarith
  set lam1d : ℂ := 1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)
  have hden1_lo : 1 ≤ ‖1 - lam1d * (qmFastCorr c d n * qmGammaK c n)‖ := by
    have h1 : 1 - lam1d * (qmFastCorr c d n * qmGammaK c n) =
        1 + (c : ℂ) / ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2) -
          Complex.I * ((c : ℂ) / ((d : ℂ) * (omegaSeq c n : ℂ) *
            ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2))) := by
      have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
      have hω_ne : (omegaSeq c n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
      have hsub_ne : ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2) ≠ 0 := by
        have hcast : ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2) =
            ((omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2 : ℝ) : ℂ) := by
          simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
        rw [hcast]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      dsimp only [lam1d]; rw [qmFastCorr_def, qmGammaK_def]
      have hi2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
      field_simp [hd_ne, hω_ne, hsub_ne]
      linear_combination -(c : ℂ) * (omegaSeq c n : ℂ) * (d : ℂ) * hi2
    have hre : (1 - lam1d * (qmFastCorr c d n * qmGammaK c n)).re =
        1 + c / (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2) := by
      rw [h1]
      have hc1' : (c : ℂ) / ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2) =
          ((c / (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2) : ℝ) : ℂ) := by push_cast; rfl
      have hc2' : (c : ℂ) / ((d : ℂ) * (omegaSeq c n : ℂ) *
          ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2)) =
          ((c / (d * omegaSeq c n * (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hc1', hc2']
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hpos : 0 < c / (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2) := div_pos hc0 (by linarith)
    calc (1 : ℝ) ≤ (1 - lam1d * (qmFastCorr c d n * qmGammaK c n)).re := by linarith
      _ ≤ ‖1 - lam1d * (qmFastCorr c d n * qmGammaK c n)‖ := Complex.re_le_norm _
  have hden1_hi : ‖1 - lam1d * (qmFastCorr c d n * qmGammaK c n)‖ ≤ C_den_hi := by
    rw [hC_den_hi_eq]
    have hprod : ‖lam1d * (qmFastCorr c d n * qmGammaK c n)‖ ≤ 2 * C_1d * C_corr * C_omega := by
      rw [norm_mul, norm_mul]
      calc ‖lam1d‖ * (‖qmFastCorr c d n‖ * ‖qmGammaK c n‖)
          ≤ (C_1d * modeWaveNum n) *
              ((C_corr / modeWaveNum n ^ 2) * ((C_omega / (1 / 2)) * modeWaveNum n)) := by
            gcongr
        _ = 2 * C_1d * C_corr * C_omega := by field_simp [hk.ne']
    calc ‖1 - lam1d * (qmFastCorr c d n * qmGammaK c n)‖
        ≤ ‖(1 : ℂ)‖ + ‖lam1d * (qmFastCorr c d n * qmGammaK c n)‖ := norm_sub_le _ _
      _ ≤ 1 + 2 * C_1d * C_corr * C_omega := by rw [norm_one]; linarith
  have h2nd_bd : ‖(lam1d * (qmFastCorr c d n * qmGammaTheta c n) - 1) *
      ((thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n) : ℂ))‖ ≤ C_B2 * modeWaveNum n := by
    rw [hC_B2_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hth.le, Real.norm_eq_abs]
    have hfac : ‖lam1d * (qmFastCorr c d n * qmGammaTheta c n) - 1‖ ≤
        1 + C_1d * C_corr * C_v0 := by
      calc _ ≤ ‖lam1d * (qmFastCorr c d n * qmGammaTheta c n)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ (C_1d * modeWaveNum n) *
              ((C_corr / modeWaveNum n ^ 2) * (C_v0 / modeWaveNum n)) + 1 := by
            rw [norm_mul, norm_mul, norm_one]; gcongr
        _ = 1 + (C_1d * C_corr * C_v0) / modeWaveNum n ^ 2 := by field_simp [hk.ne']; ring
        _ ≤ 1 + C_1d * C_corr * C_v0 := by gcongr; exact div_le_self (by positivity) hk_sq1
    calc _ ≤ (1 + C_1d * C_corr * C_v0) * ((C_th * modeWaveNum n) * 1) := by
          gcongr; exact Real.abs_cos_le_one _
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · rw [hC_B1_eq, qmModeB_def, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
    have hnum_hi : ‖lam1d * (qmBlCoeff c d n * dBlReflExp c d n 0) +
        (lam1d * (qmFastCorr c d n * qmGammaTheta c n) - 1) *
          ((thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n) : ℂ))‖ ≤
        2 * C_1d * C_blc * C_br * sTh * Real.sqrt (modeWaveNum n) * modeWaveNum n +
          C_B2 * modeWaveNum n := by
      have ht1 : ‖lam1d * (qmBlCoeff c d n * dBlReflExp c d n 0)‖ ≤
          2 * C_1d * C_blc * C_br * sTh * Real.sqrt (modeWaveNum n) * modeWaveNum n := by
        rw [norm_mul, norm_mul]
        calc ‖lam1d‖ * (‖qmBlCoeff c d n‖ * ‖dBlReflExp c d n 0‖)
            ≤ (C_1d * modeWaveNum n) *
                ((C_blc * sTh) * (2 * C_br * Real.sqrt (modeWaveNum n))) := by gcongr
          _ = _ := by ring
      exact (norm_add_le _ _).trans (add_le_add ht1 h2nd_bd)
    calc _ ≤ (2 * C_1d * C_blc * C_br * sTh * Real.sqrt (modeWaveNum n) * modeWaveNum n +
            C_B2 * modeWaveNum n) / (modeWaveNum n * 1) :=
          div_le_div₀ (by positivity) hnum_hi (by positivity)
            (mul_le_mul_of_nonneg_left hden1_lo hk.le)
      _ = _ := by field_simp [hk.ne']
  · rw [hC_B_low_eq, qmModeB_def, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
    have ht1_lo : d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e *
        sTh * Real.sqrt (modeWaveNum n) * modeWaveNum n ≤
        ‖lam1d * (qmBlCoeff c d n * dBlReflExp c d n 0)‖ := by
      rw [norm_mul, norm_mul]
      calc d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e *
            sTh * Real.sqrt (modeWaveNum n) * modeWaveNum n
          = (d * Real.sqrt c * modeWaveNum n) *
              (((1 / 4 : ℝ) * sTh) *
                (Real.sqrt (Real.sqrt c / d) * c_1e * Real.sqrt (modeWaveNum n))) := by ring
        _ ≤ ‖lam1d‖ * (‖qmBlCoeff c d n‖ * ‖dBlReflExp c d n 0‖) := by gcongr
    have hnum_lo : d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e *
        sTh * Real.sqrt (modeWaveNum n) * modeWaveNum n - C_B2 * modeWaveNum n ≤
        ‖lam1d * (qmBlCoeff c d n * dBlReflExp c d n 0) +
          (lam1d * (qmFastCorr c d n * qmGammaTheta c n) - 1) *
            ((thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n) : ℂ))‖ := by
      have hsub := norm_sub_norm_le (lam1d * (qmBlCoeff c d n * dBlReflExp c d n 0))
        (-((lam1d * (qmFastCorr c d n * qmGammaTheta c n) - 1) *
          ((thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n) : ℂ))))
      rw [sub_neg_eq_add, norm_neg] at hsub
      linarith
    by_cases hnn : 0 ≤ d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e *
        sTh * Real.sqrt (modeWaveNum n) * modeWaveNum n - C_B2 * modeWaveNum n
    · calc
        ((d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e) / C_den_hi) *
            sTh * Real.sqrt (modeWaveNum n) - C_B2
          = (d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e *
              sTh * Real.sqrt (modeWaveNum n) * modeWaveNum n - C_B2 * modeWaveNum n) /
              (modeWaveNum n * C_den_hi) +
            C_B2 * (1 / C_den_hi - 1) := by
          field_simp [hk.ne', hC_den_hi_pos.ne']; ring
        _ ≤ (d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e *
              sTh * Real.sqrt (modeWaveNum n) * modeWaveNum n - C_B2 * modeWaveNum n) /
              (modeWaveNum n * C_den_hi) := by
            have : 1 / C_den_hi ≤ 1 := div_le_one_of_le₀ hC_den_hi_ge1 hC_den_hi_pos.le
            nlinarith
        _ ≤ ‖(1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) *
              (qmBlCoeff c d n * dBlReflExp c d n 0) +
            ((1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) *
              (qmFastCorr c d n * qmGammaTheta c n) - 1) *
              ((thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n) : ℂ))‖ /
            (modeWaveNum n * ‖1 - (1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) *
              (qmFastCorr c d n * qmGammaK c n)‖) := by
            have hden_pos : 0 < modeWaveNum n * ‖1 - lam1d * (qmFastCorr c d n * qmGammaK c n)‖ :=
              mul_pos hk (lt_of_lt_of_le zero_lt_one hden1_lo)
            have hden_le : modeWaveNum n * ‖1 - lam1d * (qmFastCorr c d n * qmGammaK c n)‖ ≤
                modeWaveNum n * C_den_hi :=
              mul_le_mul_of_nonneg_left hden1_hi hk.le
            dsimp only [lam1d] at hnum_lo hden_pos hden_le
            gcongr
    · push Not at hnn
      have hneg : ((d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e) / C_den_hi) *
          sTh * Real.sqrt (modeWaveNum n) - C_B2 ≤ 0 := by
        have h1 : (d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e *
            sTh * Real.sqrt (modeWaveNum n) - C_B2) < 0 := by
          have : (d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e *
              sTh * Real.sqrt (modeWaveNum n) - C_B2) * modeWaveNum n < 0 := by
            linarith [show (d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e *
              sTh * Real.sqrt (modeWaveNum n) - C_B2) * modeWaveNum n =
              d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e *
              sTh * Real.sqrt (modeWaveNum n) * modeWaveNum n - C_B2 * modeWaveNum n by ring]
          exact neg_of_mul_neg_left this hk.le
        have h2 : ((d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e) / C_den_hi) *
            sTh * Real.sqrt (modeWaveNum n) ≤
            d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e *
            sTh * Real.sqrt (modeWaveNum n) := by
          have hdiv : (d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e) / C_den_hi ≤
              d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e :=
            div_le_self (by positivity) hC_den_hi_ge1
          gcongr
        linarith
      exact hneg.trans (div_nonneg (norm_nonneg _) (mul_nonneg hk.le (norm_nonneg _)))

private lemma quasimode_v1R_bounds {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ)
    (hsmall : fastWaveNum c n - modeWaveNum n ≤ 1 / 2)
    {C_omega C_cth C_v0 C_B1 C_B2 C_dv1 C_dv2 C_vsin1 C_vsin2
      C_venv1 C_venv2 C_env1 C_env2 C_vres1 C_vres2 : ℝ}
    (hC_omega_nn : 0 ≤ C_omega) (hC_cth_nn : 0 ≤ C_cth) (hC_v0_nn : 0 ≤ C_v0)
    (hC_B1_nn : 0 ≤ C_B1) (hC_B2_nn : 0 ≤ C_B2)
    (hC_dv1_eq : C_dv1 = C_B1 * (C_omega / (1 / 2)))
    (hC_dv2_eq : C_dv2 = C_cth + C_B2 * (C_omega / (1 / 2)))
    (hC_vsin1_eq : C_vsin1 = 2 * C_dv1) (hC_vsin2_eq : C_vsin2 = 2 * C_dv2)
    (hC_venv1_eq : C_venv1 = C_v0 + C_vsin1 / (2 * (c - 1)))
    (hC_venv2_eq : C_venv2 = C_vsin2 / (2 * (c - 1)))
    (hC_env1_eq : C_env1 = 4 * C_venv1) (hC_env2_eq : C_env2 = 4 * C_venv2)
    (hC_vres1_eq : C_vres1 = 6 * c * (C_omega / Real.sqrt c + 1) * C_env1)
    (hC_vres2_eq : C_vres2 = 6 * c * (C_omega / Real.sqrt c + 1) * C_env2)
    (hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (fastWaveNum c n))
    (hsin_fast_le : |Real.sin (fastWaveNum c n)| ≤ 1 / (2 * (c - 1) * modeWaveNum n))
    (hκ_ge : modeWaveNum n ≤ fastWaveNum c n)
    (hκ_le : fastWaveNum c n ≤ (C_omega / Real.sqrt c) * modeWaveNum n)
    (hcth_le : omegaSeq c n * thetaSeq c n / (c * (omegaSeq c n ^ 2 - modeWaveNum n ^ 2)) ≤ C_cth)
    (hgk_bd : ‖qmGammaK c n‖ ≤ (C_omega / (1 / 2)) * modeWaveNum n)
    (hv0_bd : ‖qmV0 c n‖ ≤ (C_v0 / modeWaveNum n) * |Real.sin (thetaSeq c n)|)
    (hB_hi : ‖qmModeB c d n‖ ≤
      C_B1 * |Real.sin (thetaSeq c n)| * Real.sqrt (modeWaveNum n) + C_B2) :
    (∀ x ∈ Icc (0 : ℝ) 1, ‖(quasimodeData hc hd n hsmall).v1R x‖ ≤
      (C_vsin1 + C_env1) * |Real.sin (thetaSeq c n)| * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
        (C_vsin2 + C_env2) * modeWaveNum n) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ‖(omegaSeq c n : ℂ) ^ 2 * (quasimodeData hc hd n hsmall).v1R x +
        (c : ℂ) * (quasimodeData hc hd n hsmall).ddv1R x‖ ≤
      C_vres1 * |Real.sin (thetaSeq c n)| * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
        C_vres2 * modeWaveNum n) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  obtain ⟨hsc, hk, hk_ge, hm1, hk_sq1, hω, hth⟩ := quasimode_freq_basics hc n
  have hrt_k1 : (1 : ℝ) ≤ Real.sqrt (modeWaveNum n) := Real.one_le_sqrt.mpr hm1
  have hκ := fastWaveNum_pos hc n
  have ⟨hω_low, _⟩ := omegaSeq_sq_bounds hc n
  set sTh : ℝ := |Real.sin (thetaSeq c n)|
  have hsTh_nn : 0 ≤ sTh := abs_nonneg _
  set cth_r : ℝ := omegaSeq c n * thetaSeq c n / (c * (omegaSeq c n ^ 2 - modeWaveNum n ^ 2))
  have hC_dv1_nn : 0 ≤ C_dv1 := by rw [hC_dv1_eq]; positivity
  have hC_dv2_nn : 0 ≤ C_dv2 := by rw [hC_dv2_eq]; positivity
  have hC_vsin1_nn : 0 ≤ C_vsin1 := by rw [hC_vsin1_eq]; positivity
  have hC_vsin2_nn : 0 ≤ C_vsin2 := by rw [hC_vsin2_eq]; positivity
  have hC_venv1_nn : 0 ≤ C_venv1 := by rw [hC_venv1_eq]; positivity
  have hC_venv2_nn : 0 ≤ C_venv2 := by rw [hC_venv2_eq]; positivity
  have hdv0_bd : ‖qmDv0 c d n‖ ≤
      C_dv1 * sTh * (modeWaveNum n ^ 2 * Real.sqrt (modeWaveNum n)) +
        C_dv2 * modeWaveNum n ^ 2 := by
    rw [hC_dv1_eq, hC_dv2_eq, qmDv0_def]
    have ht1 : ‖qmGammaTheta c n * (thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n) : ℂ)‖ ≤
        C_cth * modeWaveNum n ^ 2 := by
      have hgth_th : ‖qmGammaTheta c n‖ * thetaSeq c n = cth_r := by
        dsimp only [cth_r]; rw [qmGammaTheta_def]
        have heq : ((omegaSeq c n : ℂ) ^ 2) - (c : ℂ) * (thetaSeq c n : ℂ) ^ 2 =
            ((-c * (omegaSeq c n ^ 2 - modeWaveNum n ^ 2) : ℝ) : ℂ) := by
          exact_mod_cast omegaSeq_sub_c_thetaSeq_sq hc n
        rw [heq, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hω.le, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos hc0, abs_of_pos (by
            have : 0 < (c - 1) * modeWaveNum n ^ 2 := by positivity
            linarith [show (c - 1) * modeWaveNum n ^ 2 =
              c * modeWaveNum n ^ 2 - modeWaveNum n ^ 2 by ring])]
        ring
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hth.le,
        Real.norm_eq_abs, hgth_th]
      calc cth_r * |Real.cos (thetaSeq c n)| ≤ C_cth * 1 :=
            mul_le_mul hcth_le (Real.abs_cos_le_one _) (abs_nonneg _) hC_cth_nn
        _ ≤ C_cth * modeWaveNum n ^ 2 := mul_le_mul_of_nonneg_left hk_sq1 hC_cth_nn
    have ht2 : ‖qmModeB c d n * qmGammaK c n * (modeWaveNum n : ℂ)‖ ≤
        (C_B1 * sTh * Real.sqrt (modeWaveNum n) + C_B2) *
          ((C_omega / (1 / 2)) * modeWaveNum n ^ 2) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
      calc ‖qmModeB c d n‖ * ‖qmGammaK c n‖ * modeWaveNum n
          ≤ (C_B1 * sTh * Real.sqrt (modeWaveNum n) + C_B2) *
              ((C_omega / (1 / 2)) * modeWaveNum n) * modeWaveNum n := by gcongr
        _ = _ := by ring
    calc _ ≤ _ + _ := norm_add_le _ _
      _ ≤ _ := add_le_add ht1 ht2
      _ = _ := by ring
  have hvsin_bd : ‖qmVSinAmp c d n‖ ≤
      C_vsin1 * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + C_vsin2 * modeWaveNum n := by
    rw [hC_vsin1_eq, hC_vsin2_eq, qmVSinAmp_def]
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hκ.le,
      Real.norm_of_nonneg (by linarith)]
    calc ‖qmDv0 c d n‖ / (fastWaveNum c n * Real.cos (fastWaveNum c n))
        ≤ (C_dv1 * sTh * (modeWaveNum n ^ 2 * Real.sqrt (modeWaveNum n)) +
            C_dv2 * modeWaveNum n ^ 2) / (modeWaveNum n * (1 / 2)) :=
          div_le_div₀ (by positivity) hdv0_bd (by positivity) (by gcongr)
      _ = _ := by field_simp [hk.ne']
  have hvenv_bd : ‖qmVEnvAmp c d n‖ ≤ C_venv1 * sTh * Real.sqrt (modeWaveNum n) + C_venv2 := by
    rw [hC_venv1_eq, hC_venv2_eq, qmVEnvAmp_def]
    have h1 : ‖qmVSinAmp c d n * (Real.sin (fastWaveNum c n) : ℂ)‖ ≤
        (C_vsin1 / (2 * (c - 1))) * sTh * Real.sqrt (modeWaveNum n) + C_vsin2 / (2 * (c - 1)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖qmVSinAmp c d n‖ * |Real.sin (fastWaveNum c n)|
          ≤ (C_vsin1 * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
              C_vsin2 * modeWaveNum n) *
              (1 / (2 * (c - 1) * modeWaveNum n)) :=
            mul_le_mul hvsin_bd hsin_fast_le (abs_nonneg _) (by positivity)
        _ = _ := by field_simp [hc1.ne', hk.ne']
    have hv0' : ‖qmV0 c n‖ ≤ C_v0 * sTh * Real.sqrt (modeWaveNum n) := by
      calc ‖qmV0 c n‖ ≤ (C_v0 / modeWaveNum n) * sTh := hv0_bd
        _ ≤ C_v0 * sTh := by gcongr; exact div_le_self hC_v0_nn hm1
        _ ≤ (C_v0 * sTh) * Real.sqrt (modeWaveNum n) :=
            le_mul_of_one_le_right (by positivity) hrt_k1
        _ = _ := by ring
    calc _ ≤ ‖qmV0 c n‖ + ‖qmVSinAmp c d n * (Real.sin (fastWaveNum c n) : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hv0' h1
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [hC_env1_eq, hC_env2_eq, quasimodeData_v1R_def]
    have hsin_t : ‖qmVSinAmp c d n * (Real.sin (fastWaveNum c n * (x - 1)) : ℂ)‖ ≤
        C_vsin1 * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + C_vsin2 * modeWaveNum n := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (norm_nonneg _)).trans
        (by linarith)
    have henv_t : ‖oscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x‖ ≤
        4 * C_venv1 * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
          4 * C_venv2 * modeWaveNum n := by
      have h1 := norm_oscEnvelope_le (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) hx.1 hx.2
      have h2 : ‖qmVEnvSin c d n‖ ≤ 3 * ‖qmVEnvAmp c d n‖ := by
        rw [qmVEnvSin_def]
        rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hκ.le]
        exact div_le_self (by positivity) (hm1.trans hκ_ge)
      have h12 : ‖oscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x‖ ≤
          4 * ‖qmVEnvAmp c d n‖ := by
        calc ‖oscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x‖
            ≤ ‖qmVEnvAmp c d n‖ + ‖qmVEnvSin c d n‖ := h1
          _ ≤ ‖qmVEnvAmp c d n‖ + 3 * ‖qmVEnvAmp c d n‖ := add_le_add le_rfl h2
          _ = 4 * ‖qmVEnvAmp c d n‖ := by ring
      have h12' : 4 * ‖qmVEnvAmp c d n‖ ≤
          4 * (C_venv1 * sTh * Real.sqrt (modeWaveNum n) + C_venv2) :=
        mul_le_mul_of_nonneg_left hvenv_bd zero_le_four
      have h12'' : 4 * (C_venv1 * sTh * Real.sqrt (modeWaveNum n) + C_venv2) ≤
          4 * (C_venv1 * sTh * Real.sqrt (modeWaveNum n) + C_venv2) * modeWaveNum n :=
        le_mul_of_one_le_right (le_trans (mul_nonneg zero_le_four (norm_nonneg _)) h12') hm1
      exact (h12.trans (h12'.trans h12'')).trans_eq (by ring)
    calc _ ≤ _ + _ := norm_add_le _ _
      _ ≤ _ := add_le_add hsin_t henv_t
      _ = _ := by ring
  · intro x hx
    rw [hC_vres1_eq, hC_vres2_eq, hC_env1_eq, hC_env2_eq,
      quasimodeData_v1R_def, quasimodeData_ddv1R_def]
    have hcancel : (omegaSeq c n : ℂ) ^ 2 *
          (qmVSinAmp c d n * (Real.sin (fastWaveNum c n * (x - 1)) : ℂ) +
            oscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x) +
        (c : ℂ) * (-qmVSinAmp c d n * ((fastWaveNum c n : ℂ) ^ 2) *
          (Real.sin (fastWaveNum c n * (x - 1)) : ℂ) +
          ddOscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x) =
        (omegaSeq c n : ℂ) ^ 2 *
          oscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x +
        (c : ℂ) * ddOscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x := by
      have hck := c_mul_fastWaveNum_sq hc n
      linear_combination -(qmVSinAmp c d n * (Real.sin (fastWaveNum c n * (x - 1)) : ℂ)) * hck
    rw [hcancel]
    have h1 := norm_oscEnvelope_wave_res_le hc n (qmVEnvAmp c d n) (qmVEnvSin c d n) hx.1 hx.2
    have h2 : ‖qmVEnvSin c d n‖ ≤ 3 * ‖qmVEnvAmp c d n‖ := by
      rw [qmVEnvSin_def]
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hκ.le]
      exact div_le_self (by positivity) (hm1.trans hκ_ge)
    have hκ1 : fastWaveNum c n + 1 ≤ (C_omega / Real.sqrt c + 1) * modeWaveNum n := by linarith
    calc _ ≤ 6 * c * ((C_omega / Real.sqrt c + 1) * modeWaveNum n) *
          (4 * (C_venv1 * sTh * Real.sqrt (modeWaveNum n) + C_venv2)) := by
          have : ‖qmVEnvAmp c d n‖ + ‖qmVEnvSin c d n‖ ≤
              4 * (C_venv1 * sTh * Real.sqrt (modeWaveNum n) + C_venv2) := by linarith
          exact h1.trans (mul_le_mul (by gcongr) this (by positivity) (by positivity))
      _ = _ := by ring

private lemma add_sq_le_two (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]
private lemma add3_sq_le_three (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
private lemma cauchy2_sq_le (a b x y : ℝ) :
    (a * x + b * y) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (a * y - b * x)]
private lemma sum_mul_sq_le {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * B) ^ 2 + (b * B) ^ 2 ≤ ((a + b) * B) ^ 2 := by
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg B)]

private lemma quasimode_u2_sq_bound {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ)
    (hsmall : fastWaveNum c n - modeWaveNum n ≤ 1 / 2)
    (u2 : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)))
    (hu2L : (u2 : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] fun x ↦
      (Complex.I * (omegaSeq c n : ℂ)) ^ 2 * (quasimodeData hc hd n hsmall).u1L x -
        (quasimodeData hc hd n hsmall).ddu1L x +
        (Complex.I * (omegaSeq c n : ℂ)) * (quasimodeData hc hd n hsmall).v1L x)
    (hu2R : (u2 : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] fun x ↦
      (Complex.I * (omegaSeq c n : ℂ)) ^ 2 * (quasimodeData hc hd n hsmall).u1R x -
        (1 + (Complex.I * (omegaSeq c n : ℂ)) * (d : ℂ)) *
          (quasimodeData hc hd n hsmall).ddu1R x +
        (Complex.I * (omegaSeq c n : ℂ)) * (quasimodeData hc hd n hsmall).v1R x)
    {C_omega C_1d C_blc C_vsin1 C_vsin2 C_env1 C_env2
      C_vres1 C_vres2 C_exp C_u2_bl C_u2_c1 C_u2_c2 C_res_u2 : ℝ}
    (hC_omega_nn : 0 ≤ C_omega) (hC_1d_nn : 0 ≤ C_1d) (hC_blc_nn : 0 ≤ C_blc)
    (hC_vsin1_nn : 0 ≤ C_vsin1) (hC_vsin2_nn : 0 ≤ C_vsin2)
    (hC_env1_nn : 0 ≤ C_env1) (hC_env2_nn : 0 ≤ C_env2)
    (hC_vres1_nn : 0 ≤ C_vres1) (hC_vres2_nn : 0 ≤ C_vres2) (hC_exp_nn : 0 ≤ C_exp)
    (hC_u2_bl_eq : C_u2_bl = (C_omega / d) * C_blc)
    (hC_u2_c1_eq : C_u2_c1 = ((c - 1) / d) * (C_vsin1 + C_env1) + (C_1d / (d * c)) * C_vres1)
    (hC_u2_c2_eq : C_u2_c2 = ((c - 1) / d) * (C_vsin2 + C_env2) + (C_1d / (d * c)) * C_vres2)
    (hC_res_u2_eq : C_res_u2 = Real.sqrt (2 * C_u2_bl ^ 2 * C_exp + 2 * (C_u2_c1 + C_u2_c2) ^ 2))
    (hω_le : omegaSeq c n ≤ C_omega * modeWaveNum n)
    (h1d_hi : ‖(1 : ℂ) + (Complex.I * (omegaSeq c n : ℂ)) * (d : ℂ)‖ ≤ C_1d * modeWaveNum n)
    (hblc_hi : ‖qmBlCoeff c d n‖ ≤ C_blc * |Real.sin (thetaSeq c n)|)
    (hv1R_bd : ∀ x ∈ Icc (0 : ℝ) 1, ‖(quasimodeData hc hd n hsmall).v1R x‖ ≤
      (C_vsin1 + C_env1) * |Real.sin (thetaSeq c n)| * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
        (C_vsin2 + C_env2) * modeWaveNum n)
    (hv1R_res_bd : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖(omegaSeq c n : ℂ) ^ 2 * (quasimodeData hc hd n hsmall).v1R x +
        (c : ℂ) * (quasimodeData hc hd n hsmall).ddv1R x‖ ≤
      C_vres1 * |Real.sin (thetaSeq c n)| * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
        C_vres2 * modeWaveNum n)
    (hexp_int_bd : ∫ x in (0 : ℝ)..1, ‖blReflExp c d n x‖ ^ 2 ≤
      C_exp / Real.sqrt (modeWaveNum n)) :
    ‖u2‖ ^ 2 ≤
      C_res_u2 ^ 2 * (|Real.sin (thetaSeq c n)| *
        (modeWaveNum n * Real.sqrt (modeWaveNum n)) + modeWaveNum n) ^ 2 := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  have hk := modeWaveNum_pos n
  have hk_ge := modeWaveNum_ge n
  have hm1 : (1 : ℝ) ≤ modeWaveNum n := by linarith [Real.two_le_pi]
  have hrt_k1 : (1 : ℝ) ≤ Real.sqrt (modeWaveNum n) := Real.one_le_sqrt.mpr hm1
  have hω := omegaSeq_pos hc n
  have ⟨hω_low, _⟩ := omegaSeq_sq_bounds hc n
  set sTh : ℝ := |Real.sin (thetaSeq c n)|
  set B_res : ℝ := sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + modeWaveNum n
  have hBres_pos : 0 < B_res := by dsimp only [B_res]; positivity
  have hC_u2_bl_nn : 0 ≤ C_u2_bl := by rw [hC_u2_bl_eq]; positivity
  have hC_u2_c1_nn : 0 ≤ C_u2_c1 := by rw [hC_u2_c1_eq]; positivity
  have hC_u2_c2_nn : 0 ≤ C_u2_c2 := by rw [hC_u2_c2_eq]; positivity
  set f_u2R : ℝ → ℂ := fun x ↦
    (Complex.I * (omegaSeq c n : ℂ)) ^ 2 * (quasimodeData hc hd n hsmall).u1R x -
      (1 + (Complex.I * (omegaSeq c n : ℂ)) * (d : ℂ)) *
        (quasimodeData hc hd n hsmall).ddu1R x +
      (Complex.I * (omegaSeq c n : ℂ)) * (quasimodeData hc hd n hsmall).v1R x
  have haeL : (u2 : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] 0 := by
    filter_upwards [hu2L] with x hx
    rw [hx, (quasimode_left_exact hc hd n hsmall x).1, Pi.zero_apply]
  rw [lp_norm_sq_eq_add_intervals u2 0 f_u2R haeL hu2R]
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, intervalIntegral.integral_zero, zero_add]
  have hpt_u2 : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖f_u2R x‖ ^ 2 ≤
        2 * C_u2_bl ^ 2 * sTh ^ 2 * modeWaveNum n ^ 2 * ‖blReflExp c d n x‖ ^ 2 +
        2 * (C_u2_c1 + C_u2_c2) ^ 2 * B_res ^ 2 := by
    intro x hx
    have hdecomp : f_u2R x =
        (-blRate c d n ^ 2 * qmBlCoeff c d n) * blReflExp c d n x +
        (((c : ℂ) - 1) / (d : ℂ)) * (quasimodeData hc hd n hsmall).v1R x +
        ((1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) /
          ((d : ℂ) * (omegaSeq c n : ℂ) ^ 2)) *
          ((omegaSeq c n : ℂ) ^ 2 * (quasimodeData hc hd n hsmall).v1R x +
            (c : ℂ) * (quasimodeData hc hd n hsmall).ddv1R x) := by
      have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
      have hω_ne : (omegaSeq c n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
      have hblc := blRate_cancel hc hd n
      dsimp only [f_u2R]
      rw [quasimodeData_u1R_def, quasimodeData_ddu1R_def, ddBlReflExp_def, qmFastCorr_def]
      have hi2 : (Complex.I * (omegaSeq c n : ℂ)) ^ 2 = -(omegaSeq c n : ℂ) ^ 2 := by
        rw [mul_pow, Complex.I_sq]; ring
      rw [hi2, quasimodeData_v1R_def, quasimodeData_ddv1R_def]
      have h1 : -(omegaSeq c n : ℂ) ^ 2 * (qmBlCoeff c d n * blReflExp c d n x) -
          (1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) *
            (qmBlCoeff c d n * (blRate c d n ^ 2 * blReflExp c d n x)) =
          (-blRate c d n ^ 2 * qmBlCoeff c d n) * blReflExp c d n x := by
        linear_combination -(qmBlCoeff c d n * blReflExp c d n x) * hblc
      set V : ℂ := qmVSinAmp c d n * (Real.sin (fastWaveNum c n * (x - 1)) : ℂ) +
        oscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x
      set ddV : ℂ := -qmVSinAmp c d n * ((fastWaveNum c n : ℂ) ^ 2) *
        (Real.sin (fastWaveNum c n * (x - 1)) : ℂ) +
        ddOscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x
      have h2 : -(omegaSeq c n : ℂ) ^ 2 * (-((c : ℂ) / ((d : ℂ) * (omegaSeq c n : ℂ) ^ 2)) * V) -
          (1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) *
            (-((c : ℂ) / ((d : ℂ) * (omegaSeq c n : ℂ) ^ 2)) * ddV) +
          (Complex.I * (omegaSeq c n : ℂ)) * V =
          (((c : ℂ) - 1) / (d : ℂ)) * V +
          ((1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) /
            ((d : ℂ) * (omegaSeq c n : ℂ) ^ 2)) *
              ((omegaSeq c n : ℂ) ^ 2 * V + (c : ℂ) * ddV) := by
        field_simp [hd_ne, hω_ne]; ring
      linear_combination h1 + h2
    have ht1 : ‖(-blRate c d n ^ 2 * qmBlCoeff c d n) * blReflExp c d n x‖ ≤
        C_u2_bl * sTh * modeWaveNum n * ‖blReflExp c d n x‖ := by
      rw [hC_u2_bl_eq, norm_mul, norm_mul, norm_neg, norm_pow, norm_blRate_sq hc hd n]
      calc (omegaSeq c n / d) * ‖qmBlCoeff c d n‖ * ‖blReflExp c d n x‖
          ≤ ((C_omega * modeWaveNum n) / d) * (C_blc * sTh) * ‖blReflExp c d n x‖ := by gcongr
        _ = _ := by ring
    have ht2 : ‖(((c : ℂ) - 1) / (d : ℂ)) * (quasimodeData hc hd n hsmall).v1R x +
        ((1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) /
          ((d : ℂ) * (omegaSeq c n : ℂ) ^ 2)) *
          ((omegaSeq c n : ℂ) ^ 2 * (quasimodeData hc hd n hsmall).v1R x +
            (c : ℂ) * (quasimodeData hc hd n hsmall).ddv1R x)‖ ≤
        (C_u2_c1 + C_u2_c2) * B_res := by
      rw [hC_u2_c1_eq, hC_u2_c2_eq]; dsimp only [B_res]
      have ta : ‖(((c : ℂ) - 1) / (d : ℂ)) * (quasimodeData hc hd n hsmall).v1R x‖ ≤
          ((c - 1) / d) * ((C_vsin1 + C_env1) * sTh *
            (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
            (C_vsin2 + C_env2) * modeWaveNum n) := by
        rw [norm_mul, norm_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hc1.le, Real.norm_of_nonneg hd.le]
        exact mul_le_mul_of_nonneg_left (hv1R_bd x hx) (by positivity)
      have tb : ‖((1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) /
            ((d : ℂ) * (omegaSeq c n : ℂ) ^ 2)) *
            ((omegaSeq c n : ℂ) ^ 2 * (quasimodeData hc hd n hsmall).v1R x +
              (c : ℂ) * (quasimodeData hc hd n hsmall).ddv1R x)‖ ≤
          (C_1d / (d * c)) * (C_vres1 * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
            C_vres2 * modeWaveNum n) := by
        rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hd.le, Real.norm_of_nonneg hω.le]
        have hden : d * (c * modeWaveNum n ^ 2) ≤ d * omegaSeq c n ^ 2 := by
          have : c * modeWaveNum n ^ 2 ≤ omegaSeq c n ^ 2 := by linarith
          gcongr
        have hfrac : ‖1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)‖ /
            (d * omegaSeq c n ^ 2) ≤ C_1d / (d * c) := by
          calc _ ≤ (C_1d * modeWaveNum n) / (d * (c * modeWaveNum n ^ 2)) :=
                div_le_div₀ (by positivity) h1d_hi (by positivity) hden
            _ = (C_1d / (d * c)) / modeWaveNum n := by field_simp [hd.ne', hc0.ne', hk.ne']
            _ ≤ C_1d / (d * c) := div_le_self (by positivity) hm1
        exact mul_le_mul hfrac (hv1R_res_bd x hx) (norm_nonneg _) (by positivity)
      have hA1 : (C_vsin1 + C_env1) * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
          (C_vsin2 + C_env2) * modeWaveNum n ≤
          ((C_vsin1 + C_env1) + (C_vsin2 + C_env2)) *
            (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + modeWaveNum n) := by
        have : 0 ≤ (C_vsin1 + C_env1) * modeWaveNum n +
            (C_vsin2 + C_env2) * (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n))) := by
          positivity
        linarith [show ((C_vsin1 + C_env1) + (C_vsin2 + C_env2)) *
            (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + modeWaveNum n) =
          ((C_vsin1 + C_env1) * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
            (C_vsin2 + C_env2) * modeWaveNum n) +
          ((C_vsin1 + C_env1) * modeWaveNum n +
            (C_vsin2 + C_env2) * (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)))) by ring]
      have hA2 : C_vres1 * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
          C_vres2 * modeWaveNum n ≤
          (C_vres1 + C_vres2) *
            (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + modeWaveNum n) := by
        have : 0 ≤ C_vres1 * modeWaveNum n +
            C_vres2 * (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n))) := by positivity
        linarith [show (C_vres1 + C_vres2) *
            (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + modeWaveNum n) =
          (C_vres1 * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
            C_vres2 * modeWaveNum n) +
          (C_vres1 * modeWaveNum n +
            C_vres2 * (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)))) by ring]
      calc _ ≤ _ + _ := norm_add_le _ _
        _ ≤ _ := add_le_add ta tb
        _ ≤ ((c - 1) / d) * (((C_vsin1 + C_env1) + (C_vsin2 + C_env2)) *
              (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + modeWaveNum n)) +
            (C_1d / (d * c)) * ((C_vres1 + C_vres2) *
              (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + modeWaveNum n)) := by
            gcongr
        _ = _ := by ring
    have htot : ‖f_u2R x‖ ≤
        C_u2_bl * sTh * modeWaveNum n * ‖blReflExp c d n x‖ + (C_u2_c1 + C_u2_c2) * B_res := by
      rw [hdecomp]
      calc _ ≤ ‖(-blRate c d n ^ 2 * qmBlCoeff c d n) * blReflExp c d n x‖ +
            ‖(((c : ℂ) - 1) / (d : ℂ)) * (quasimodeData hc hd n hsmall).v1R x +
              ((1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) /
                ((d : ℂ) * (omegaSeq c n : ℂ) ^ 2)) *
                ((omegaSeq c n : ℂ) ^ 2 * (quasimodeData hc hd n hsmall).v1R x +
                  (c : ℂ) * (quasimodeData hc hd n hsmall).ddv1R x)‖ := by
            rw [add_assoc]; exact norm_add_le _ _
        _ ≤ _ := add_le_add ht1 ht2
    have hpow2 : ‖f_u2R x‖ ^ 2 ≤
        (C_u2_bl * sTh * modeWaveNum n * ‖blReflExp c d n x‖ +
          (C_u2_c1 + C_u2_c2) * B_res) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htot 2
    have h3 := add_sq_le_two (C_u2_bl * sTh * modeWaveNum n * ‖blReflExp c d n x‖)
      ((C_u2_c1 + C_u2_c2) * B_res)
    have h3a : 2 * (C_u2_bl * sTh * modeWaveNum n * ‖blReflExp c d n x‖) ^ 2 =
        2 * C_u2_bl ^ 2 * sTh ^ 2 * modeWaveNum n ^ 2 * ‖blReflExp c d n x‖ ^ 2 := by
      simp only [mul_pow]; ring
    have h3b : 2 * ((C_u2_c1 + C_u2_c2) * B_res) ^ 2 =
        2 * (C_u2_c1 + C_u2_c2) ^ 2 * B_res ^ 2 := by
      simp only [mul_pow]; ring
    rw [h3a, h3b] at h3
    exact hpow2.trans h3
  have hcont_exp : Continuous fun x : ℝ ↦ ‖blReflExp c d n x‖ ^ 2 :=
    (continuous_norm.comp (by rw [blReflExp_def]; fun_prop)).pow 2
  have hint_u2 := intervalIntegral.integral_mono_on zero_le_one
    ((continuous_norm.comp (by
      dsimp only [f_u2R]
      simp only [quasimodeData_u1R_def, quasimodeData_ddu1R_def, quasimodeData_v1R_def,
        blReflExp_def, ddBlReflExp_def, oscEnvelope_def, ddOscEnvelope_def]
      fun_prop)).pow 2 |>.intervalIntegrable (μ := volume) 0 1)
    (((hcont_exp.const_mul (2 * C_u2_bl ^ 2 * sTh ^ 2 * modeWaveNum n ^ 2)).add
      (continuous_const : Continuous fun _ : ℝ ↦ _)).intervalIntegrable (μ := volume) 0 1)
    hpt_u2
  simp only [Pi.add_apply, Function.comp_apply, Pi.pow_apply] at hint_u2
  rw [intervalIntegral.integral_add
      ((hcont_exp.const_mul (2 * C_u2_bl ^ 2 * sTh ^ 2 * modeWaveNum n ^ 2)).intervalIntegrable 0 1)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint_u2
  have hbl_term : (2 * C_u2_bl ^ 2 * sTh ^ 2 * modeWaveNum n ^ 2) *
      (C_exp / Real.sqrt (modeWaveNum n)) ≤ 2 * C_u2_bl ^ 2 * C_exp * B_res ^ 2 := by
    have h1 : sTh ^ 2 * modeWaveNum n ^ 2 ≤ B_res ^ 2 := by
      have hmul_le : sTh * modeWaveNum n ≤ B_res := by
        dsimp only [B_res]
        have hm_rt : modeWaveNum n ≤ modeWaveNum n * Real.sqrt (modeWaveNum n) :=
          le_mul_of_one_le_right hk.le hrt_k1
        exact (mul_le_mul_of_nonneg_left hm_rt (abs_nonneg _)).trans
          (le_add_of_nonneg_right hk.le)
      have hpow := pow_le_pow_left₀ (by positivity) hmul_le 2
      rwa [mul_pow] at hpow
    calc _ = (2 * C_u2_bl ^ 2 * C_exp) * (sTh ^ 2 * modeWaveNum n ^ 2) /
            Real.sqrt (modeWaveNum n) := by ring
      _ ≤ (2 * C_u2_bl ^ 2 * C_exp) * (sTh ^ 2 * modeWaveNum n ^ 2) :=
          div_le_self (by positivity) hrt_k1
      _ ≤ (2 * C_u2_bl ^ 2 * C_exp) * B_res ^ 2 := by gcongr
  have hsq_c : Real.sqrt (2 * C_u2_bl ^ 2 * C_exp + 2 * (C_u2_c1 + C_u2_c2) ^ 2) ^ 2 =
      2 * C_u2_bl ^ 2 * C_exp + 2 * (C_u2_c1 + C_u2_c2) ^ 2 := Real.sq_sqrt (by positivity)
  rw [hC_res_u2_eq, hsq_c]
  have hint_exp : (2 * C_u2_bl ^ 2 * sTh ^ 2 * modeWaveNum n ^ 2) *
      (∫ x in (0 : ℝ)..1, ‖blReflExp c d n x‖ ^ 2) ≤
      (2 * C_u2_bl ^ 2 * sTh ^ 2 * modeWaveNum n ^ 2) * (C_exp / Real.sqrt (modeWaveNum n)) :=
    mul_le_mul_of_nonneg_left hexp_int_bd (by positivity)
  linarith

private lemma quasimode_v2_sq_bound {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ)
    (hsmall : fastWaveNum c n - modeWaveNum n ≤ 1 / 2)
    (v2 : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)))
    (hv2L : (v2 : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] fun x ↦
      (Complex.I * (omegaSeq c n : ℂ)) ^ 2 * (quasimodeData hc hd n hsmall).v1L x -
        (c : ℂ) * (quasimodeData hc hd n hsmall).ddv1L x -
        (Complex.I * (omegaSeq c n : ℂ)) * (quasimodeData hc hd n hsmall).u1L x)
    (hv2R : (v2 : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] fun x ↦
      (Complex.I * (omegaSeq c n : ℂ)) ^ 2 * (quasimodeData hc hd n hsmall).v1R x -
        (c : ℂ) * (quasimodeData hc hd n hsmall).ddv1R x -
        (Complex.I * (omegaSeq c n : ℂ)) * (quasimodeData hc hd n hsmall).u1R x)
    {C_omega C_corr C_blc C_vsin1 C_vsin2 C_env1 C_env2
      C_vres1 C_vres2 C_exp C_v2_bl C_v2_c1 C_v2_c2 C_res_v2 : ℝ}
    (hC_omega_nn : 0 ≤ C_omega) (hC_corr_nn : 0 ≤ C_corr) (hC_blc_nn : 0 ≤ C_blc)
    (hC_vsin1_nn : 0 ≤ C_vsin1) (hC_vsin2_nn : 0 ≤ C_vsin2)
    (hC_env1_nn : 0 ≤ C_env1) (hC_env2_nn : 0 ≤ C_env2) (hC_exp_nn : 0 ≤ C_exp)
    (hC_v2_bl_eq : C_v2_bl = C_omega * C_blc)
    (hC_v2_c1_eq : C_v2_c1 = C_omega * C_corr * (C_vsin1 + C_env1))
    (hC_v2_c2_eq : C_v2_c2 = C_omega * C_corr * (C_vsin2 + C_env2))
    (hC_res_v2_eq : C_res_v2 = Real.sqrt (3 * C_vres1 ^ 2 + 3 * C_vres2 ^ 2 +
      3 * C_v2_bl ^ 2 * C_exp + 3 * (C_v2_c1 + C_v2_c2) ^ 2))
    (hω_le : omegaSeq c n ≤ C_omega * modeWaveNum n)
    (hcorr_bd : ‖qmFastCorr c d n‖ ≤ C_corr / modeWaveNum n ^ 2)
    (hblc_hi : ‖qmBlCoeff c d n‖ ≤ C_blc * |Real.sin (thetaSeq c n)|)
    (hv1R_bd : ∀ x ∈ Icc (0 : ℝ) 1, ‖(quasimodeData hc hd n hsmall).v1R x‖ ≤
      (C_vsin1 + C_env1) * |Real.sin (thetaSeq c n)| * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
        (C_vsin2 + C_env2) * modeWaveNum n)
    (hv1R_res_bd : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖(omegaSeq c n : ℂ) ^ 2 * (quasimodeData hc hd n hsmall).v1R x +
        (c : ℂ) * (quasimodeData hc hd n hsmall).ddv1R x‖ ≤
      C_vres1 * |Real.sin (thetaSeq c n)| * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
        C_vres2 * modeWaveNum n)
    (hexp_int_bd : ∫ x in (0 : ℝ)..1, ‖blReflExp c d n x‖ ^ 2 ≤
      C_exp / Real.sqrt (modeWaveNum n)) :
    ‖v2‖ ^ 2 ≤
      C_res_v2 ^ 2 * (|Real.sin (thetaSeq c n)| *
        (modeWaveNum n * Real.sqrt (modeWaveNum n)) + modeWaveNum n) ^ 2 := by
  have hk := modeWaveNum_pos n
  have hk_ge := modeWaveNum_ge n
  have hm1 : (1 : ℝ) ≤ modeWaveNum n := by linarith [Real.two_le_pi]
  have hrt_k1 : (1 : ℝ) ≤ Real.sqrt (modeWaveNum n) := Real.one_le_sqrt.mpr hm1
  have hω := omegaSeq_pos hc n
  set sTh : ℝ := |Real.sin (thetaSeq c n)|
  set B_res : ℝ := sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + modeWaveNum n
  have hBres_pos : 0 < B_res := by dsimp only [B_res]; positivity
  have hC_v2_bl_nn : 0 ≤ C_v2_bl := by rw [hC_v2_bl_eq]; positivity
  have hC_v2_c1_nn : 0 ≤ C_v2_c1 := by rw [hC_v2_c1_eq]; positivity
  have hC_v2_c2_nn : 0 ≤ C_v2_c2 := by rw [hC_v2_c2_eq]; positivity
  set f_v2R : ℝ → ℂ := fun x ↦
    (Complex.I * (omegaSeq c n : ℂ)) ^ 2 * (quasimodeData hc hd n hsmall).v1R x -
      (c : ℂ) * (quasimodeData hc hd n hsmall).ddv1R x -
      (Complex.I * (omegaSeq c n : ℂ)) * (quasimodeData hc hd n hsmall).u1R x
  have haeL : (v2 : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] 0 := by
    filter_upwards [hv2L] with x hx
    rw [hx, (quasimode_left_exact hc hd n hsmall x).2, Pi.zero_apply]
  rw [lp_norm_sq_eq_add_intervals v2 0 f_v2R haeL hv2R]
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, intervalIntegral.integral_zero, zero_add]
  have hpt_v2 : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖f_v2R x‖ ^ 2 ≤
        (3 * C_vres1 ^ 2 + 3 * C_vres2 ^ 2 + 3 * (C_v2_c1 + C_v2_c2) ^ 2) * B_res ^ 2 +
        3 * C_v2_bl ^ 2 * sTh ^ 2 * modeWaveNum n ^ 2 * ‖blReflExp c d n x‖ ^ 2 := by
    intro x hx
    have hdecomp : f_v2R x =
        -((omegaSeq c n : ℂ) ^ 2 * (quasimodeData hc hd n hsmall).v1R x +
          (c : ℂ) * (quasimodeData hc hd n hsmall).ddv1R x) +
        (-(Complex.I * (omegaSeq c n : ℂ)) * (qmBlCoeff c d n * blReflExp c d n x)) +
        (-(Complex.I * (omegaSeq c n : ℂ)) * qmFastCorr c d n *
          (quasimodeData hc hd n hsmall).v1R x) := by
      dsimp only [f_v2R]
      rw [quasimodeData_v1R_def, quasimodeData_ddv1R_def, quasimodeData_u1R_def]
      have hi2 : (Complex.I * (omegaSeq c n : ℂ)) ^ 2 = -(omegaSeq c n : ℂ) ^ 2 := by
        rw [mul_pow, Complex.I_sq]; ring
      rw [hi2]; ring
    have ht1 : ‖-((omegaSeq c n : ℂ) ^ 2 * (quasimodeData hc hd n hsmall).v1R x +
        (c : ℂ) * (quasimodeData hc hd n hsmall).ddv1R x)‖ ≤
        C_vres1 * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
          C_vres2 * modeWaveNum n := by
      rw [norm_neg]; exact hv1R_res_bd x hx
    have ht2 : ‖-(Complex.I * (omegaSeq c n : ℂ)) * (qmBlCoeff c d n * blReflExp c d n x)‖ ≤
        C_v2_bl * sTh * modeWaveNum n * ‖blReflExp c d n x‖ := by
      rw [hC_v2_bl_eq, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hω.le, norm_mul]
      calc omegaSeq c n * (‖qmBlCoeff c d n‖ * ‖blReflExp c d n x‖)
          ≤ (C_omega * modeWaveNum n) * ((C_blc * sTh) * ‖blReflExp c d n x‖) := by gcongr
        _ = _ := by ring
    have ht3 : ‖-(Complex.I * (omegaSeq c n : ℂ)) * qmFastCorr c d n *
        (quasimodeData hc hd n hsmall).v1R x‖ ≤ (C_v2_c1 + C_v2_c2) * B_res := by
      rw [hC_v2_c1_eq, hC_v2_c2_eq]; dsimp only [B_res]
      rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hω.le]
      have hfac : omegaSeq c n * ‖qmFastCorr c d n‖ ≤ C_omega * C_corr := by
        calc omegaSeq c n * ‖qmFastCorr c d n‖
            ≤ (C_omega * modeWaveNum n) * (C_corr / modeWaveNum n ^ 2) := by gcongr
          _ = (C_omega * C_corr) / modeWaveNum n := by field_simp [hk.ne']
          _ ≤ C_omega * C_corr := div_le_self (by positivity) hm1
      have hA1 : (C_vsin1 + C_env1) * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
          (C_vsin2 + C_env2) * modeWaveNum n ≤
          ((C_vsin1 + C_env1) + (C_vsin2 + C_env2)) *
            (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + modeWaveNum n) := by
        have : 0 ≤ (C_vsin1 + C_env1) * modeWaveNum n +
            (C_vsin2 + C_env2) * (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n))) := by
          positivity
        linarith [show ((C_vsin1 + C_env1) + (C_vsin2 + C_env2)) *
            (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + modeWaveNum n) =
          ((C_vsin1 + C_env1) * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
            (C_vsin2 + C_env2) * modeWaveNum n) +
          ((C_vsin1 + C_env1) * modeWaveNum n +
            (C_vsin2 + C_env2) * (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)))) by ring]
      calc omegaSeq c n * ‖qmFastCorr c d n‖ * ‖(quasimodeData hc hd n hsmall).v1R x‖
          ≤ (C_omega * C_corr) *
              ((C_vsin1 + C_env1) * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
                (C_vsin2 + C_env2) * modeWaveNum n) :=
            mul_le_mul hfac (hv1R_bd x hx) (norm_nonneg _) (by positivity)
        _ ≤ (C_omega * C_corr) * (((C_vsin1 + C_env1) + (C_vsin2 + C_env2)) *
              (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + modeWaveNum n)) := by
            gcongr
        _ = _ := by ring
    have htot : ‖f_v2R x‖ ≤
        (C_vres1 * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + C_vres2 * modeWaveNum n) +
        (C_v2_c1 + C_v2_c2) * B_res +
        C_v2_bl * sTh * modeWaveNum n * ‖blReflExp c d n x‖ := by
      rw [hdecomp]
      have h1 := ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add ht1 ht2) ht3)
      linarith
    have hpow2 := pow_le_pow_left₀ (norm_nonneg _) htot 2
    have h3 := add3_sq_le_three
      (C_vres1 * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + C_vres2 * modeWaveNum n)
      ((C_v2_c1 + C_v2_c2) * B_res)
      (C_v2_bl * sTh * modeWaveNum n * ‖blReflExp c d n x‖)
    have hv_sq : (C_vres1 * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
        C_vres2 * modeWaveNum n) ^ 2 ≤ (C_vres1 ^ 2 + C_vres2 ^ 2) * B_res ^ 2 := by
      have hcs : (C_vres1 * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
          C_vres2 * modeWaveNum n) ^ 2 ≤
          (C_vres1 ^ 2 + C_vres2 ^ 2) *
            ((sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n))) ^ 2 + modeWaveNum n ^ 2) := by
        simpa only [mul_assoc] using cauchy2_sq_le C_vres1 C_vres2
          (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n))) (modeWaveNum n)
      have hsq_sum : (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n))) ^ 2 + modeWaveNum n ^ 2 ≤
          B_res ^ 2 := by
        dsimp only [B_res]
        have hcross : 0 ≤ 2 * (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n))) * modeWaveNum n :=
          by positivity
        linarith [show (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + modeWaveNum n) ^ 2 =
          (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n))) ^ 2 + modeWaveNum n ^ 2 +
            2 * (sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n))) * modeWaveNum n by ring]
      exact hcs.trans (mul_le_mul_of_nonneg_left hsq_sum (by positivity))
    have hv_sq3 : 3 * (C_vres1 * sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
        C_vres2 * modeWaveNum n) ^ 2 ≤ (3 * C_vres1 ^ 2 + 3 * C_vres2 ^ 2) * B_res ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hv_sq (show (0 : ℝ) ≤ 3 by norm_num)]
    have h3b : 3 * ((C_v2_c1 + C_v2_c2) * B_res) ^ 2 =
        3 * (C_v2_c1 + C_v2_c2) ^ 2 * B_res ^ 2 := by simp only [mul_pow]; ring
    have h3c : 3 * (C_v2_bl * sTh * modeWaveNum n * ‖blReflExp c d n x‖) ^ 2 =
        3 * C_v2_bl ^ 2 * sTh ^ 2 * modeWaveNum n ^ 2 * ‖blReflExp c d n x‖ ^ 2 := by
      simp only [mul_pow]; ring
    rw [h3b, h3c] at h3
    linarith [hpow2.trans h3]
  have hcont_exp : Continuous fun x : ℝ ↦ ‖blReflExp c d n x‖ ^ 2 :=
    (continuous_norm.comp (by rw [blReflExp_def]; fun_prop)).pow 2
  have hint_v2 := intervalIntegral.integral_mono_on zero_le_one
    ((continuous_norm.comp (by
      dsimp only [f_v2R]
      simp only [quasimodeData_v1R_def, quasimodeData_ddv1R_def, quasimodeData_u1R_def,
        blReflExp_def, oscEnvelope_def, ddOscEnvelope_def]
      fun_prop)).pow 2 |>.intervalIntegrable (μ := volume) 0 1)
    (((continuous_const : Continuous fun _ : ℝ ↦ _).add
      (hcont_exp.const_mul (3 * C_v2_bl ^ 2 * sTh ^ 2 * modeWaveNum n ^ 2))).intervalIntegrable
      (μ := volume) 0 1)
    hpt_v2; simp only [Pi.add_apply, Function.comp_apply, Pi.pow_apply] at hint_v2
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hcont_exp.const_mul
        (3 * C_v2_bl ^ 2 * sTh ^ 2 * modeWaveNum n ^ 2)).intervalIntegrable 0 1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hint_v2
  have hbl_term : (3 * C_v2_bl ^ 2 * sTh ^ 2 * modeWaveNum n ^ 2) *
      (C_exp / Real.sqrt (modeWaveNum n)) ≤ 3 * C_v2_bl ^ 2 * C_exp * B_res ^ 2 := by
    have h1 : sTh ^ 2 * modeWaveNum n ^ 2 ≤ B_res ^ 2 := by
      have hmul_le : sTh * modeWaveNum n ≤ B_res := by
        dsimp only [B_res]
        have hm_rt : modeWaveNum n ≤ modeWaveNum n * Real.sqrt (modeWaveNum n) :=
          le_mul_of_one_le_right hk.le hrt_k1
        exact (mul_le_mul_of_nonneg_left hm_rt (abs_nonneg _)).trans
          (le_add_of_nonneg_right hk.le)
      have hpow := pow_le_pow_left₀ (by positivity) hmul_le 2
      rwa [mul_pow] at hpow
    calc _ = (3 * C_v2_bl ^ 2 * C_exp) * (sTh ^ 2 * modeWaveNum n ^ 2) /
            Real.sqrt (modeWaveNum n) := by ring
      _ ≤ (3 * C_v2_bl ^ 2 * C_exp) * (sTh ^ 2 * modeWaveNum n ^ 2) :=
          div_le_self (by positivity) hrt_k1
      _ ≤ (3 * C_v2_bl ^ 2 * C_exp) * B_res ^ 2 := by gcongr
  rw [hC_res_v2_eq, Real.sq_sqrt (by positivity)]
  have hint_exp : (3 * C_v2_bl ^ 2 * sTh ^ 2 * modeWaveNum n ^ 2) *
      (∫ x in (0 : ℝ)..1, ‖blReflExp c d n x‖ ^ 2) ≤
      (3 * C_v2_bl ^ 2 * sTh ^ 2 * modeWaveNum n ^ 2) * (C_exp / Real.sqrt (modeWaveNum n)) :=
    mul_le_mul_of_nonneg_left hexp_int_bd (by positivity)
  linarith

/-- High-frequency quasimode lower and upper bounds: for `c > 1` and `d > 0`, there exist
constants `C_low > 0`, `C_res > 0`, and `N₀ : ℕ` such that for all `n ≥ N₀`, the quasimode `U`
built from `quasimodeData` satisfies
`C_low * |sin θ_n| * (k_n^2 * √k_n) - C_res * k_n^2 ≤ ‖U‖` and
`‖(i ω_n I - A) U‖ ≤ C_res * (|sin θ_n| * (k_n * √k_n) + k_n)`. -/
lemma quasimode_bounds {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) :
    ∃ (C_low C_res : ℝ) (N₀ : ℕ), 0 < C_low ∧ 0 < C_res ∧
      ∀ {n : ℕ}, N₀ ≤ n →
        ∃ U : (coupledWaveOp c (zero_lt_one.trans hc) d).domain,
          C_low * |Real.sin (thetaSeq c n)| *
              (modeWaveNum n ^ 2 * Real.sqrt (modeWaveNum n)) -
            C_res * modeWaveNum n ^ 2 ≤ ‖(U : CoupledWaveSpace c (zero_lt_one.trans hc))‖ ∧
          ‖(Complex.I * (omegaSeq c n : ℂ)) •
              (U : CoupledWaveSpace c (zero_lt_one.trans hc)) -
              coupledWaveOp c (zero_lt_one.trans hc) d U‖ ≤
            C_res * (|Real.sin (thetaSeq c n)| *
              (modeWaveNum n * Real.sqrt (modeWaveNum n)) +
              modeWaveNum n) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  set C_omega : ℝ := Real.sqrt (c + c / (c - 1))
  set C_th : ℝ := Real.sqrt c + (c + 1) / (2 * Real.sqrt c * (c - 1) * (2 * Real.pi))
  set C_cth : ℝ := (C_omega * C_th) / (c * (c - 1))
  set C_ck : ℝ := Real.sqrt c / (c / (c - 1))
  set C_br : ℝ := Real.sqrt (C_omega / d)
  set C_1d : ℝ := 1 + C_omega * d
  set C_v0 : ℝ := C_omega / (c * (c - 1))
  set C_corr : ℝ := c / (d * c)
  set C_u0bl : ℝ := 1 + C_corr * C_v0
  set c_1e : ℝ := 1 - Real.exp (-2 * Real.sqrt (Real.sqrt c * (2 * Real.pi) / (2 * d)))
  have hc1e_pos : 0 < c_1e := by
    dsimp only [c_1e]
    have hrad : 0 < Real.sqrt (Real.sqrt c * (2 * Real.pi) / (2 * d)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hneg : -2 * Real.sqrt (Real.sqrt c * (2 * Real.pi) / (2 * d)) < 0 := by linarith
    linarith [Real.exp_lt_one_iff.mpr hneg]
  set C_blc : ℝ := C_u0bl / c_1e
  set C_2nd : ℝ := 1 + C_1d * C_corr * C_v0
  set C_B1 : ℝ := 2 * C_1d * C_blc * C_br
  set C_B2 : ℝ := C_2nd * C_th
  set C_den_hi : ℝ := 1 + 2 * C_1d * C_corr * C_omega
  set C_B_low : ℝ := (d * Real.sqrt c * (1 / 4) * Real.sqrt (Real.sqrt c / d) * c_1e) / C_den_hi
  set C_low : ℝ := (Real.sqrt c / 4) * C_B_low * C_ck
  set C_U_sub : ℝ := (Real.sqrt c / 4) * C_B2 * C_ck + Real.sqrt c * C_cth
  set C_dv1 : ℝ := C_B1 * (C_omega / (1 / 2))
  set C_dv2 : ℝ := C_cth + C_B2 * (C_omega / (1 / 2))
  set C_vsin1 : ℝ := 2 * C_dv1
  set C_vsin2 : ℝ := 2 * C_dv2
  set C_venv1 : ℝ := C_v0 + C_vsin1 / (2 * (c - 1))
  set C_venv2 : ℝ := C_vsin2 / (2 * (c - 1))
  set C_env1 : ℝ := 4 * C_venv1
  set C_env2 : ℝ := 4 * C_venv2
  set C_vres1 : ℝ := 6 * c * (C_omega / Real.sqrt c + 1) * C_env1
  set C_vres2 : ℝ := 6 * c * (C_omega / Real.sqrt c + 1) * C_env2
  set C_exp : ℝ := 2 / Real.sqrt (Real.sqrt c / (2 * d))
  set C_u2_bl : ℝ := (C_omega / d) * C_blc
  set C_u2_c1 : ℝ := ((c - 1) / d) * (C_vsin1 + C_env1) + (C_1d / (d * c)) * C_vres1
  set C_u2_c2 : ℝ := ((c - 1) / d) * (C_vsin2 + C_env2) + (C_1d / (d * c)) * C_vres2
  set C_v2_bl : ℝ := C_omega * C_blc
  set C_v2_c1 : ℝ := C_omega * C_corr * (C_vsin1 + C_env1)
  set C_v2_c2 : ℝ := C_omega * C_corr * (C_vsin2 + C_env2)
  set C_res_u2 : ℝ := Real.sqrt (2 * C_u2_bl ^ 2 * C_exp + 2 * (C_u2_c1 + C_u2_c2) ^ 2)
  set C_res_v2 : ℝ := Real.sqrt (3 * C_vres1 ^ 2 + 3 * C_vres2 ^ 2 +
    3 * C_v2_bl ^ 2 * C_exp + 3 * (C_v2_c1 + C_v2_c2) ^ 2)
  have hC_U_sub_nn : 0 ≤ C_U_sub := by dsimp only [C_U_sub, C_B2, C_2nd]; positivity
  have hC_res_u2_nn : 0 ≤ C_res_u2 := Real.sqrt_nonneg _
  have hC_res_v2_nn : 0 ≤ C_res_v2 := Real.sqrt_nonneg _
  obtain ⟨C_res, hC_res_pos, hC_res_U, hC_res_sum⟩ :
      ∃ R : ℝ, 0 < R ∧ C_U_sub ≤ R ∧ C_res_u2 + C_res_v2 ≤ R :=
    ⟨C_U_sub + C_res_u2 + C_res_v2 + 1, by positivity, by linarith, by linarith⟩
  let N₀ : ℕ := Nat.ceil (1 / (4 * (c - 1))) + Nat.ceil (2 * C_corr * C_v0) + 2
  refine ⟨C_low, C_res, N₀, by positivity, hC_res_pos, fun {n} hn ↦ ?_⟩
  have hk := modeWaveNum_pos n
  have hk_ge := modeWaveNum_ge n
  have hm1 : (1 : ℝ) ≤ modeWaveNum n := by linarith [Real.two_le_pi]
  have hk_sq1 : (1 : ℝ) ≤ modeWaveNum n ^ 2 := by nlinarith
  have hrt_k1 : (1 : ℝ) ≤ Real.sqrt (modeWaveNum n) := Real.one_le_sqrt.mpr hm1
  have hrt_le_k : Real.sqrt (modeWaveNum n) ≤ modeWaveNum n :=
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) hrt_k1).trans_eq (Real.mul_self_sqrt hk.le)
  have hN1 : 1 / (4 * (c - 1)) ≤ ((n + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by
      have h1 : (Nat.ceil (1 / (4 * (c - 1))) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega :
        Nat.ceil (1 / (4 * (c - 1))) ≤ n)
      push_cast; linarith)
  have hN2 : 2 * C_corr * C_v0 ≤ ((n + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by
      have h1 : (Nat.ceil (2 * C_corr * C_v0) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega :
        Nat.ceil (2 * C_corr * C_v0) ≤ n)
      push_cast; linarith)
  have hk_c1 : 1 ≤ (c - 1) * modeWaveNum n := by
    have hpi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have h4 : 1 ≤ 4 * (c - 1) * ((n + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at hN1; linarith
    rw [modeWaveNum_def]
    nlinarith
  have hsmall : fastWaveNum c n - modeWaveNum n ≤ 1 / 2 := by
    have h2 := (fastWaveNum_sub_modeWaveNum_bounds hc n).2
    have hden : 2 ≤ 2 * (c - 1) * modeWaveNum n := by linarith
    exact h2.trans (div_le_div_of_nonneg_left zero_le_one zero_lt_two hden)
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (fastWaveNum c n) :=
    cos_fastWaveNum_ge_half_of_le hc hsmall
  have hsin_fast_le : |Real.sin (fastWaveNum c n)| ≤ 1 / (2 * (c - 1) * modeWaveNum n) := by
    have ⟨hsub_pos, hsub_le⟩ := fastWaveNum_sub_modeWaveNum_bounds hc n
    have hsin_eq : Real.sin (fastWaveNum c n) = Real.sin (fastWaveNum c n - modeWaveNum n) := by
      have hsplit : fastWaveNum c n =
          (fastWaveNum c n - modeWaveNum n) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        rw [modeWaveNum_def]; ring
      conv_lhs => rw [hsplit, Real.sin_add_nat_mul_two_pi]
    rw [hsin_eq]
    exact (Real.abs_sin_le_abs).trans (by rwa [abs_of_pos hsub_pos])
  have hω := omegaSeq_pos hc n
  have hth := thetaSeq_pos hc n
  have hκ := fastWaveNum_pos hc n
  have ⟨hω_low, hω_high⟩ := omegaSeq_sq_bounds hc n
  have ⟨hth_sub_low, hth_sub_high⟩ := thetaSeq_sub_sqrt_mul_bounds hc n
  have hth_le : thetaSeq c n ≤ C_th * modeWaveNum n := by
    dsimp only [C_th]
    have h1 : (c + 1) / (2 * Real.sqrt c * (c - 1) * modeWaveNum n) ≤
        ((c + 1) / (2 * Real.sqrt c * (c - 1) * (2 * Real.pi))) * modeWaveNum n := by
      calc (c + 1) / (2 * Real.sqrt c * (c - 1) * modeWaveNum n)
          ≤ (c + 1) / (2 * Real.sqrt c * (c - 1) * (2 * Real.pi)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        _ ≤ ((c + 1) / (2 * Real.sqrt c * (c - 1) * (2 * Real.pi))) * modeWaveNum n :=
            le_mul_of_one_le_right (by positivity) hm1
    linarith
  have hω_ge : Real.sqrt c * modeWaveNum n ≤ omegaSeq c n := by
    have h1 : (Real.sqrt c * modeWaveNum n) ^ 2 ≤ omegaSeq c n ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc0.le]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero hω.le h1
  have hω_le : omegaSeq c n ≤ C_omega * modeWaveNum n := by
    have h1 : omegaSeq c n ^ 2 ≤ (C_omega * modeWaveNum n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [show 0 ≤ c / (c - 1) by positivity]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
  have hκ_ge : modeWaveNum n ≤ fastWaveNum c n := by
    rw [fastWaveNum_def, le_div_iff₀ hsc]; linarith
  have hκ_le : fastWaveNum c n ≤ (C_omega / Real.sqrt c) * modeWaveNum n := by
    rw [fastWaveNum_def]
    calc omegaSeq c n / Real.sqrt c ≤ (C_omega * modeWaveNum n) / Real.sqrt c :=
          div_le_div_of_nonneg_right hω_le hsc.le
      _ = (C_omega / Real.sqrt c) * modeWaveNum n := by ring
  set ck_r : ℝ := omegaSeq c n * modeWaveNum n / (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2)
  set cth_r : ℝ := omegaSeq c n * thetaSeq c n / (c * (omegaSeq c n ^ 2 - modeWaveNum n ^ 2))
  have hck_ge : C_ck * modeWaveNum n ^ 2 ≤ ck_r := by
    dsimp only [ck_r, C_ck]
    calc Real.sqrt c / (c / (c - 1)) * modeWaveNum n ^ 2
        = (Real.sqrt c * modeWaveNum n * modeWaveNum n) / (c / (c - 1)) := by ring
      _ ≤ omegaSeq c n * modeWaveNum n / (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2) :=
          div_le_div₀ (by positivity) (by gcongr) (by linarith) (by linarith)
  have hcth_le : cth_r ≤ C_cth := by
    dsimp only [cth_r, C_cth]
    have hden_ge : c * ((c - 1) * modeWaveNum n ^ 2) ≤
        c * (omegaSeq c n ^ 2 - modeWaveNum n ^ 2) := by
      have : (c - 1) * modeWaveNum n ^ 2 ≤ omegaSeq c n ^ 2 - modeWaveNum n ^ 2 := by linarith
      gcongr
    calc omegaSeq c n * thetaSeq c n / (c * (omegaSeq c n ^ 2 - modeWaveNum n ^ 2))
        ≤ ((C_omega * modeWaveNum n) * (C_th * modeWaveNum n)) /
            (c * ((c - 1) * modeWaveNum n ^ 2)) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
      _ = (C_omega * C_th) / (c * (c - 1)) := by field_simp [hc0.ne', hc1.ne', hk.ne']
  set sTh : ℝ := |Real.sin (thetaSeq c n)|
  have hsTh_le1 : sTh ≤ 1 := Real.abs_sin_le_one _
  have hgth_bd : ‖qmGammaTheta c n‖ ≤ C_v0 / modeWaveNum n := by
    dsimp only [C_v0]; rw [qmGammaTheta_def]
    have hden_ge : c * ((c - 1) * modeWaveNum n ^ 2) ≤
        ‖((omegaSeq c n : ℂ) ^ 2) - (c : ℂ) * (thetaSeq c n : ℂ) ^ 2‖ := by
      have heq : ((omegaSeq c n : ℂ) ^ 2) - (c : ℂ) * (thetaSeq c n : ℂ) ^ 2 =
          ((-c * (omegaSeq c n ^ 2 - modeWaveNum n ^ 2) : ℝ) : ℂ) := by
        push_cast; exact_mod_cast omegaSeq_sub_c_thetaSeq_sq hc n
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hc0,
        abs_of_pos (by
          have : 0 < (c - 1) * modeWaveNum n ^ 2 := by positivity
          linarith [show (c - 1) * modeWaveNum n ^ 2 =
            c * modeWaveNum n ^ 2 - modeWaveNum n ^ 2 by ring])]
      have : (c - 1) * modeWaveNum n ^ 2 ≤ omegaSeq c n ^ 2 - modeWaveNum n ^ 2 := by linarith
      gcongr
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hω.le]
    calc omegaSeq c n / ‖((omegaSeq c n : ℂ) ^ 2) - (c : ℂ) * (thetaSeq c n : ℂ) ^ 2‖
        ≤ (C_omega * modeWaveNum n) / (c * ((c - 1) * modeWaveNum n ^ 2)) :=
          div_le_div₀ (by positivity) hω_le (by positivity) hden_ge
      _ = (C_omega / (c * (c - 1))) / modeWaveNum n := by field_simp [hc0.ne', hc1.ne', hk.ne']
  have hgk_bd : ‖qmGammaK c n‖ ≤ (C_omega / (1 / 2)) * modeWaveNum n := by
    rw [qmGammaK_def]
    have heq : ((omegaSeq c n : ℂ) ^ 2) - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2 =
        ((omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hω.le, Real.norm_of_nonneg (by linarith)]
    calc omegaSeq c n / (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2)
        ≤ (C_omega * modeWaveNum n) / (1 / 2) :=
          div_le_div₀ (by positivity) hω_le (by positivity) (by linarith)
      _ = (C_omega / (1 / 2)) * modeWaveNum n := by ring
  have hv0_bd : ‖qmV0 c n‖ ≤ (C_v0 / modeWaveNum n) * sTh := by
    dsimp only [sTh]; rw [qmV0_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hgth_bd (abs_nonneg _)
  have hcorr_bd : ‖qmFastCorr c d n‖ ≤ C_corr / modeWaveNum n ^ 2 := by
    dsimp only [C_corr]; rw [qmFastCorr_def]
    rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hc0.le, Real.norm_of_nonneg hd.le,
      Real.norm_of_nonneg hω.le]
    have hden : d * (c * modeWaveNum n ^ 2) ≤ d * omegaSeq c n ^ 2 := by
      have : c * modeWaveNum n ^ 2 ≤ omegaSeq c n ^ 2 := by linarith
      gcongr
    calc c / (d * omegaSeq c n ^ 2) ≤ c / (d * (c * modeWaveNum n ^ 2)) :=
          div_le_div_of_nonneg_left hc0.le (by positivity) hden
      _ = (c / (d * c)) / modeWaveNum n ^ 2 := by field_simp [hc0.ne', hd.ne', hk.ne']
  have hC_corr_nn : 0 ≤ C_corr := by dsimp only [C_corr]; positivity
  have hC_v0_nn : 0 ≤ C_v0 := by dsimp only [C_v0]; positivity
  have hsTh_nn : 0 ≤ sTh := abs_nonneg _
  have hu0bl_hi : ‖qmU0Bl c d n‖ ≤ C_u0bl * sTh := by
    dsimp only [C_u0bl]; rw [qmU0Bl_def]
    have h1 : ‖qmFastCorr c d n * qmV0 c n‖ ≤ C_corr * C_v0 * sTh := by
      rw [norm_mul]
      calc ‖qmFastCorr c d n‖ * ‖qmV0 c n‖
          ≤ (C_corr / modeWaveNum n ^ 2) * ((C_v0 / modeWaveNum n) * sTh) :=
            mul_le_mul hcorr_bd hv0_bd (norm_nonneg _) (div_nonneg hC_corr_nn (sq_nonneg _))
        _ ≤ C_corr * (C_v0 * sTh) :=
            mul_le_mul (div_le_self hC_corr_nn hk_sq1)
              (mul_le_mul_of_nonneg_right (div_le_self hC_v0_nn hm1) hsTh_nn)
              (mul_nonneg (div_nonneg hC_v0_nn hk.le) hsTh_nn) hC_corr_nn
        _ = _ := by ring
    calc ‖qmU0 c n - qmFastCorr c d n * qmV0 c n‖
        ≤ ‖qmU0 c n‖ + ‖qmFastCorr c d n * qmV0 c n‖ := norm_sub_le _ _
      _ ≤ sTh + C_corr * C_v0 * sTh := by
          gcongr; dsimp only [sTh]; rw [qmU0_def, Complex.norm_real, Real.norm_eq_abs]
      _ = _ := by ring
  have hu0bl_lo : (1 / 2 : ℝ) * sTh ≤ ‖qmU0Bl c d n‖ := by
    have hsmall_c : C_corr * C_v0 ≤ (1 / 2 : ℝ) * modeWaveNum n := by
      have hn_le_k : ((n + 1 : ℕ) : ℝ) ≤ modeWaveNum n := by
        rw [modeWaveNum_def]
        have hn_pos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        calc ((n + 1 : ℕ) : ℝ) = 1 * ((n + 1 : ℕ) : ℝ) := (one_mul _).symm
          _ ≤ (2 * Real.pi) * ((n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hpi1 hn_pos
      linarith
    have hsub_le : ‖qmFastCorr c d n * qmV0 c n‖ ≤ (1 / 2 : ℝ) * sTh := by
      rw [norm_mul]
      have h1 : (C_corr / modeWaveNum n ^ 2) * (C_v0 / modeWaveNum n) ≤
          C_corr * C_v0 / modeWaveNum n := by
        rw [div_mul_div_comm]
        exact div_le_div_of_nonneg_left (by positivity) hk
          ((le_mul_of_one_le_right hk.le hk_sq1).trans_eq (by ring))
      have h2 : C_corr * C_v0 / modeWaveNum n ≤ 1 / 2 := by
        rw [div_le_iff₀ hk]; linarith
      calc ‖qmFastCorr c d n‖ * ‖qmV0 c n‖
          ≤ ((C_corr / modeWaveNum n ^ 2) * (C_v0 / modeWaveNum n)) * sTh := by
            calc _ ≤ (C_corr / modeWaveNum n ^ 2) * ((C_v0 / modeWaveNum n) * sTh) :=
                  mul_le_mul hcorr_bd hv0_bd (norm_nonneg _) (by positivity)
              _ = _ := by ring
        _ ≤ (1 / 2 : ℝ) * sTh := mul_le_mul_of_nonneg_right (h1.trans h2) hsTh_nn
    have htri := norm_sub_norm_le (qmU0 c n) (qmFastCorr c d n * qmV0 c n)
    have hu0_eq : ‖qmU0 c n‖ = sTh := by
      dsimp only [sTh]; rw [qmU0_def, Complex.norm_real, Real.norm_eq_abs]
    rw [qmU0Bl_def]; linarith
  have hbl0_lo : c_1e ≤ ‖blReflExp c d n 0‖ := by
    rw [blReflExp_zero]; dsimp only [c_1e]
    have hexp_le : ‖Complex.exp (2 * blRate c d n)‖ ≤
        Real.exp (-2 * Real.sqrt (Real.sqrt c * (2 * Real.pi) / (2 * d))) := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hre : (2 * blRate c d n).re = -2 * Real.sqrt (omegaSeq c n / (2 * d)) := by
        rw [blRate_def]; simp
      rw [hre]
      have hge_om : Real.sqrt c * (2 * Real.pi) ≤ omegaSeq c n :=
        le_trans (mul_le_mul_of_nonneg_left (modeWaveNum_ge n) hsc.le) hω_ge
      have hsq_le : Real.sqrt (Real.sqrt c * (2 * Real.pi) / (2 * d)) ≤
          Real.sqrt (omegaSeq c n / (2 * d)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hge_om (by positivity))
      linarith
    have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp (2 * blRate c d n))
    rw [norm_one] at htri; linarith
  have hbl0_hi : ‖blReflExp c d n 0‖ ≤ 2 :=
    (norm_blReflExp_le hc hd n zero_le_one).trans (by simp)
  have hblc_hi : ‖qmBlCoeff c d n‖ ≤ C_blc * sTh := by
    dsimp only [C_blc]; rw [qmBlCoeff_def, norm_div]
    calc ‖qmU0Bl c d n‖ / ‖blReflExp c d n 0‖ ≤ (C_u0bl * sTh) / c_1e :=
          div_le_div₀ (by positivity) hu0bl_hi hc1e_pos hbl0_lo
      _ = (C_u0bl / c_1e) * sTh := by ring
  have hblc_lo : (1 / 4 : ℝ) * sTh ≤ ‖qmBlCoeff c d n‖ := by
    rw [qmBlCoeff_def, norm_div]
    calc (1 / 4 : ℝ) * sTh = ((1 / 2 : ℝ) * sTh) / 2 := by ring
      _ ≤ ‖qmU0Bl c d n‖ / ‖blReflExp c d n 0‖ :=
          div_le_div₀ (by positivity) hu0bl_lo (by linarith) hbl0_hi
  have hbr_norm : ‖blRate c d n‖ = Real.sqrt (omegaSeq c n / d) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_blRate_sq hc hd n]
  have hbr_hi : ‖blRate c d n‖ ≤ C_br * Real.sqrt (modeWaveNum n) := by
    dsimp only [C_br]; rw [hbr_norm]
    calc Real.sqrt (omegaSeq c n / d) ≤ Real.sqrt ((C_omega * modeWaveNum n) / d) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hω_le hd.le)
      _ = Real.sqrt (C_omega / d) * Real.sqrt (modeWaveNum n) := by
          rw [mul_div_right_comm, Real.sqrt_mul (by positivity)]
  have hbr_lo : Real.sqrt (Real.sqrt c / d) * Real.sqrt (modeWaveNum n) ≤ ‖blRate c d n‖ := by
    rw [hbr_norm, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by
      calc Real.sqrt c / d * modeWaveNum n = (Real.sqrt c * modeWaveNum n) / d := by ring
        _ ≤ omegaSeq c n / d := div_le_div_of_nonneg_right hω_ge hd.le)
  have h1d_hi : ‖(1 : ℂ) + (Complex.I * (omegaSeq c n : ℂ)) * (d : ℂ)‖ ≤ C_1d * modeWaveNum n := by
    dsimp only [C_1d]
    calc ‖(1 : ℂ) + (Complex.I * (omegaSeq c n : ℂ)) * (d : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖(Complex.I * (omegaSeq c n : ℂ)) * (d : ℂ)‖ := norm_add_le _ _
      _ = 1 + omegaSeq c n * d := by
          rw [norm_one, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_of_nonneg hω.le, Real.norm_of_nonneg hd.le]
      _ ≤ 1 * modeWaveNum n + (C_omega * modeWaveNum n) * d := by
          rw [one_mul]; exact add_le_add hm1 (mul_le_mul_of_nonneg_right hω_le hd.le)
      _ = (1 + C_omega * d) * modeWaveNum n := by ring
  have h1d_lo : d * Real.sqrt c * modeWaveNum n ≤
      ‖(1 : ℂ) + (Complex.I * (omegaSeq c n : ℂ)) * (d : ℂ)‖ := by
    have h1 : d * Real.sqrt c * modeWaveNum n ≤
        ‖(Complex.I * (omegaSeq c n : ℂ)) * (d : ℂ)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hω.le, Real.norm_of_nonneg hd.le]
      calc d * Real.sqrt c * modeWaveNum n = (Real.sqrt c * modeWaveNum n) * d := by ring
        _ ≤ omegaSeq c n * d := mul_le_mul_of_nonneg_right hω_ge hd.le
    have h2 : ‖(Complex.I * (omegaSeq c n : ℂ)) * (d : ℂ)‖ ≤
        ‖(1 : ℂ) + (Complex.I * (omegaSeq c n : ℂ)) * (d : ℂ)‖ := by
      have him : ((1 : ℂ) + (Complex.I * (omegaSeq c n : ℂ)) * (d : ℂ)).im =
          omegaSeq c n * d := by simp
      have hnorm_im : ‖(Complex.I * (omegaSeq c n : ℂ)) * (d : ℂ)‖ = omegaSeq c n * d := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hω.le, Real.norm_of_nonneg hd.le]
      rw [hnorm_im, ← him]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    linarith
  have hdbl0_hi : ‖dBlReflExp c d n 0‖ ≤ 2 * C_br * Real.sqrt (modeWaveNum n) := by
    rw [dBlReflExp_zero, norm_mul]
    have hexp_le1 : ‖Complex.exp (2 * blRate c d n)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (2 * blRate c d n).re = -2 * Real.sqrt (omegaSeq c n / (2 * d)) := by
        rw [blRate_def]; simp
      rw [hre]
      have : 0 ≤ Real.sqrt (omegaSeq c n / (2 * d)) := Real.sqrt_nonneg _
      linarith
    have h2 : ‖(1 : ℂ) + Complex.exp (2 * blRate c d n)‖ ≤ 2 := by
      calc _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (2 * blRate c d n)‖ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add (by simp) hexp_le1
        _ = 2 := by norm_num
    calc ‖blRate c d n‖ * ‖(1 : ℂ) + Complex.exp (2 * blRate c d n)‖
        ≤ (C_br * Real.sqrt (modeWaveNum n)) * 2 :=
          mul_le_mul hbr_hi h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hdbl0_lo : Real.sqrt (Real.sqrt c / d) * c_1e * Real.sqrt (modeWaveNum n) ≤
      ‖dBlReflExp c d n 0‖ := by
    rw [dBlReflExp_zero, norm_mul]
    have h2 : c_1e ≤ ‖(1 : ℂ) + Complex.exp (2 * blRate c d n)‖ := by
      have hexp_le : ‖Complex.exp (2 * blRate c d n)‖ ≤ 1 - c_1e := by
        dsimp only [c_1e]
        rw [Complex.norm_exp, sub_sub_cancel, Real.exp_le_exp]
        have hre : (2 * blRate c d n).re = -2 * Real.sqrt (omegaSeq c n / (2 * d)) := by
          rw [blRate_def]; simp
        rw [hre]
        have hge_om : Real.sqrt c * (2 * Real.pi) ≤ omegaSeq c n :=
          le_trans (mul_le_mul_of_nonneg_left (modeWaveNum_ge n) hsc.le) hω_ge
        have hsq_le : Real.sqrt (Real.sqrt c * (2 * Real.pi) / (2 * d)) ≤
            Real.sqrt (omegaSeq c n / (2 * d)) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hge_om (by positivity))
        linarith
      have htri2 := norm_sub_norm_le (1 : ℂ) (-Complex.exp (2 * blRate c d n))
      rw [sub_neg_eq_add, norm_neg, norm_one] at htri2
      linarith
    calc Real.sqrt (Real.sqrt c / d) * c_1e * Real.sqrt (modeWaveNum n)
        = (Real.sqrt (Real.sqrt c / d) * Real.sqrt (modeWaveNum n)) * c_1e := by ring
      _ ≤ ‖blRate c d n‖ * ‖(1 : ℂ) + Complex.exp (2 * blRate c d n)‖ :=
          mul_le_mul hbr_lo h2 hc1e_pos.le (norm_nonneg _)
  have ⟨hC_omega_nn, hC_th_nn, hC_1d_nn, hC_blc_nn, hC_br_nn, hC_cth_nn⟩ :
      0 ≤ C_omega ∧ 0 ≤ C_th ∧ 0 ≤ C_1d ∧ 0 ≤ C_blc ∧ 0 ≤ C_br ∧ 0 ≤ C_cth := by
    dsimp only [C_omega, C_th, C_1d, C_blc, C_u0bl, C_br, C_cth]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  have ⟨hC_B1_nn, hC_B2_nn, hC_vsin1_nn, hC_vsin2_nn, hC_env1_nn, hC_env2_nn⟩ :
      0 ≤ C_B1 ∧ 0 ≤ C_B2 ∧ 0 ≤ C_vsin1 ∧ 0 ≤ C_vsin2 ∧ 0 ≤ C_env1 ∧ 0 ≤ C_env2 := by
    dsimp only [C_B1, C_B2, C_2nd, C_vsin1, C_dv1, C_vsin2, C_dv2,
      C_env1, C_venv1, C_env2, C_venv2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  have ⟨hC_vres1_nn, hC_vres2_nn, hC_exp_nn, hC_ck_nn⟩ :
      0 ≤ C_vres1 ∧ 0 ≤ C_vres2 ∧ 0 ≤ C_exp ∧ 0 ≤ C_ck := by
    dsimp only [C_vres1, C_vres2, C_exp, C_ck]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  obtain ⟨hB_hi, hB_lo⟩ := quasimode_modeB_bounds hc hd n
    hC_omega_nn hC_th_nn hC_1d_nn hC_v0_nn hC_corr_nn hc1e_pos hC_blc_nn hC_br_nn
    rfl rfl rfl rfl
    hth_le hgth_bd hgk_bd hcorr_bd hblc_hi hblc_lo h1d_hi h1d_lo hdbl0_hi hdbl0_lo
  obtain ⟨hv1R_bd, hv1R_res_bd⟩ := quasimode_v1R_bounds hc hd n hsmall
    hC_omega_nn hC_cth_nn hC_v0_nn hC_B1_nn hC_B2_nn
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hcos_ge hsin_fast_le hκ_ge hκ_le hcth_le hgk_bd hv0_bd hB_hi
  have hexp_int_bd : ∫ x in (0 : ℝ)..1, ‖blReflExp c d n x‖ ^ 2 ≤
      C_exp / Real.sqrt (modeWaveNum n) := by
    have h1 := integral_norm_blExp_sq_le hc hd n
    have h2 : Real.sqrt (Real.sqrt c / (2 * d)) * Real.sqrt (modeWaveNum n) ≤
        Real.sqrt (omegaSeq c n / (2 * d)) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by
        calc Real.sqrt c / (2 * d) * modeWaveNum n
            = (Real.sqrt c * modeWaveNum n) / (2 * d) := by ring
          _ ≤ omegaSeq c n / (2 * d) := div_le_div_of_nonneg_right hω_ge (by positivity))
    have hmono : ∫ x in (0 : ℝ)..1, ‖blReflExp c d n x‖ ^ 2 ≤
        4 * ∫ x in (0 : ℝ)..1, ‖Complex.exp (blRate c d n * (x : ℂ))‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_norm.comp (by rw [blReflExp_def]; fun_prop)).pow 2 |>.intervalIntegrable 0 1)
        (((continuous_norm.comp (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).pow 2).const_mul 4
          |>.intervalIntegrable 0 1)
        fun x hx ↦ (pow_le_pow_left₀ (norm_nonneg _) (norm_blReflExp_le hc hd n hx.2) 2).trans_eq
          (by ring)
    calc _ ≤ 4 * (1 / (2 * Real.sqrt (omegaSeq c n / (2 * d)))) :=
          hmono.trans (mul_le_mul_of_nonneg_left h1 zero_le_four)
      _ ≤ 4 * (1 / (2 * (Real.sqrt (Real.sqrt c / (2 * d)) * Real.sqrt (modeWaveNum n)))) := by
          gcongr
      _ = C_exp / Real.sqrt (modeWaveNum n) := by dsimp only [C_exp]; ring
  set B_res : ℝ := sTh * (modeWaveNum n * Real.sqrt (modeWaveNum n)) + modeWaveNum n
  have hBres_pos : 0 < B_res := by dsimp only [B_res]; positivity
  obtain ⟨U, hdv1L, hu1_0, hv1_0, hu2L, hu2R, hv2L, hv2R⟩ :=
    mkQuasimodeDomain hc0 (Complex.I * (omegaSeq c n : ℂ)) (quasimodeData hc hd n hsmall)
      (quasimodeData_stress_match hc hd n hsmall)
  refine ⟨U, quasimode_norm_lower_bound hc hd n hsmall U hdv1L hC_ck_nn hC_cth_nn rfl
    hC_res_U hB_lo hck_ge hcth_le, ?_⟩
  obtain ⟨R_U, hRU_eq⟩ : ∃ R_U : CoupledWaveSpace c hc0,
      R_U = (Complex.I * (omegaSeq c n : ℂ)) • (U : CoupledWaveSpace c hc0) -
        coupledWaveOp c hc0 d U := ⟨_, rfl⟩
  rw [← hRU_eq] at hu1_0 hv1_0 hu2L hu2R hv2L hv2R ⊢
  have hu2_sq_bd := quasimode_u2_sq_bound hc hd n hsmall R_U.u2 hu2L hu2R
    hC_omega_nn hC_1d_nn hC_blc_nn hC_vsin1_nn hC_vsin2_nn
    hC_env1_nn hC_env2_nn hC_vres1_nn hC_vres2_nn hC_exp_nn
    rfl rfl rfl rfl hω_le h1d_hi hblc_hi hv1R_bd hv1R_res_bd hexp_int_bd
  have hv2_sq_bd := quasimode_v2_sq_bound hc hd n hsmall R_U.v2 hv2L hv2R
    hC_omega_nn hC_corr_nn hC_blc_nn hC_vsin1_nn hC_vsin2_nn
    hC_env1_nn hC_env2_nn hC_exp_nn
    rfl rfl rfl rfl hω_le hcorr_bd hblc_hi hv1R_bd hv1R_res_bd hexp_int_bd
  have hu2_bd : ‖R_U.u2‖ ≤ C_res_u2 * B_res := le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg hC_res_u2_nn hBres_pos.le) (hu2_sq_bd.trans_eq (mul_pow C_res_u2 B_res 2).symm)
  have hv2_bd : ‖R_U.v2‖ ≤ C_res_v2 * B_res := le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg hC_res_v2_nn hBres_pos.le) (hv2_sq_bd.trans_eq (mul_pow C_res_v2 B_res 2).symm)
  have hRU_sq : ‖R_U‖ ^ 2 ≤ (C_res * B_res) ^ 2 := by
    rw [norm_sq_eq]
    have h1 : W12Complex.grad R_U.u1.1 = 0 := by
      rw [← W12Complex.gradL_apply, hu1_0, ZeroMemClass.coe_zero, map_zero]
    have h2 : W12Complex.grad R_U.v1.1 = 0 := by
      rw [← W12Complex.gradL_apply, hv1_0, ZeroMemClass.coe_zero, map_zero]
    rw [h1, h2, norm_zero]
    have hC_sub : (C_res_u2 + C_res_v2) ^ 2 ≤ C_res ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hC_res_u2_nn hC_res_v2_nn) hC_res_sum 2
    have h1' : ‖R_U.u2‖ ^ 2 + ‖R_U.v2‖ ^ 2 ≤
        (C_res_u2 * B_res) ^ 2 + (C_res_v2 * B_res) ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu2_bd 2)
        (pow_le_pow_left₀ (norm_nonneg _) hv2_bd 2)
    have h2' := sum_mul_sq_le (B := B_res) hC_res_u2_nn hC_res_v2_nn
    have h3' : ((C_res_u2 + C_res_v2) * B_res) ^ 2 ≤ (C_res * B_res) ^ 2 := by
      rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_right hC_sub (sq_nonneg _)
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC_res_pos.le hBres_pos.le) hRU_sq

end QuasimodeEstimates

end Papers.arxiv_1909_09838

end

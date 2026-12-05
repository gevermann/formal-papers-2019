module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomonori Fukushima, Ryo Ikehata, Hironori
   Michihisa, "Thresholds for low regularity solutions to wave equations with structural
   damping", arXiv:1907.09299, https://arxiv.org/abs/1907.09299, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124669. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_09299.GaussianMoments
public import Papers.arxiv_1907_09299.HighFreqProfiles

import Mathlib.MeasureTheory.Integral.Gamma
import Papers.arxiv_1907_09299.AppendixSymmetry
import Papers.arxiv_1907_09299.HighFreqAsymptotics

/-!
# Odd-Gaussian Counterexamples to Unnormalized Lower-Bound Constants

Three-dimensional odd coordinate-Gaussian counterexamples refuting the literal
$(2\pi)^{-n/2}$-omitted explicit second-order lower-bound constant $C_3$ in Theorem 4.5 and
Theorem 6.3 of `main.tex` (`arXiv:1907.09299v1`)
under all standing Sobolev and weighted-$L^1$ hypotheses and standard Lean axioms, even on data
for which every subtracted low-frequency profile vanishes identically.

## Main declarations

* `Papers.arxiv_1907_09299.exists_counterexample_unnormalized_lowFreq_second_lower`:
  three-dimensional odd-Gaussian genuine mild-solution counterexample refuting the unnormalized
  explicit low-frequency lower-bound constant on $\overline{B}(0, 1)$ for all $t \ge 1$.
* `Papers.arxiv_1907_09299.exists_counterexample_unnormalized_highFreqSub_second_lower`:
  three-dimensional odd-Gaussian genuine mild-solution counterexample refuting the unnormalized
  explicit global lower-bound constant after subtracting the leading high-frequency profile $C^0$.

## Source correspondence

* `main.tex` (`arXiv:1907.09299v1`):
  * Unnormalized explicit lower-bound constant of Theorem 4.5 (lines 780–855):
    `exists_counterexample_unnormalized_lowFreq_second_lower`.
  * Unnormalized explicit lower-bound constant of Theorem 6.3 (lines 2337–2397):
    `exists_counterexample_unnormalized_highFreqSub_second_lower`.

## Formalization notes

In Theorem 4.5 and Theorem 6.3, omitting $(2\pi)^{-n/2}$ in the first
moment $m[u_0]^1$ inflates the explicit lower-bound constant $C_n^{1/2}$ by $(2\pi)^{n/2}$. For
$n = 3$ and $(u_0, u_1) = (x_0 e^{-\|x\|^2/2}, 0)$, all subtracted low-frequency terms vanish
identically ($\int u_0 = 0$, $u_1 = 0$), yet the true asymptotic $L^2$ norm is smaller than the
unnormalized lower bound by the factor $(2\pi)^{3/2} > 6^{3/2}$.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_1907_09299

section UnnormalizedLowerCounterexamples

private lemma three_lt_pi : (3 : ℝ) < Real.pi := by
  have h := Real.sin_lt (show 0 < Real.pi / 6 by positivity)
  rw [Real.sin_pi_div_six] at h
  linarith

private lemma integral_Ioo_r4_exp_neg_r4_ge :
    (4 / 45 : ℝ) ≤ ∫ r in Set.Ioo (0 : ℝ) 1, r ^ 4 * Real.exp (-r ^ 4) := by
  have hcont1 : Continuous (fun r : ℝ ↦ r ^ 4 * (1 - r ^ 4)) := by fun_prop
  have hcont2 : Continuous (fun r : ℝ ↦ r ^ 4 * Real.exp (-r ^ 4)) := by fun_prop
  have hmono : ∫ r in Set.Ioo (0 : ℝ) 1, r ^ 4 * (1 - r ^ 4) ≤
      ∫ r in Set.Ioo (0 : ℝ) 1, r ^ 4 * Real.exp (-r ^ 4) :=
    setIntegral_mono_on
      (hcont1.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hcont2.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo fun r hr ↦ mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (-r ^ 4)]) (pow_nonneg hr.1.le 4)
  have heval : ∫ r in Set.Ioo (0 : ℝ) 1, r ^ 4 * (1 - r ^ 4) = 4 / 45 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      show (fun r : ℝ ↦ r ^ 4 * (1 - r ^ 4)) = fun r ↦ r ^ 4 - r ^ 8 from funext fun r ↦ by ring,
      intervalIntegral.integral_sub ((continuous_pow 4).intervalIntegrable 0 1)
        ((continuous_pow 8).intervalIntegrable 0 1), integral_pow, integral_pow]
    norm_num
  linarith

private lemma poly_mul_r_le_three_exp {r : ℝ} (hr : 0 ≤ r) :
    (1 + r ^ 4 / 2) ^ 2 * r ≤ 3 * Real.exp (r ^ 4 / 2) := by
  set u : ℝ := r ^ 4 / 2
  have hr_le : r ≤ (3 + 2 * u) / 4 := by
    have h4 : 0 ≤ (r - 1) ^ 2 * (r ^ 2 + 2 * r + 3) := by positivity
    dsimp only [u]
    nlinarith [show r ^ 4 - 4 * r + 3 = (r - 1) ^ 2 * (r ^ 2 + 2 * r + 3) by ring]
  have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ u by positivity) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
  norm_num at hexp
  have hpoly : (1 + u) ^ 2 * ((3 + 2 * u) / 4) ≤
      3 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) := by
    nlinarith [sq_nonneg (u ^ 2 - 1)]
  calc (1 + r ^ 4 / 2) ^ 2 * r
      ≤ (1 + u) ^ 2 * ((3 + 2 * u) / 4) := by gcongr
    _ ≤ 3 * Real.exp u := by linarith

private lemma integral_Ioi_poly_r4_exp_le :
    ∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 4 / 2) ^ 2 * r ^ 4 * Real.exp (-r ^ 4) ≤ 3 / 2 := by
  have hint_dom : IntegrableOn (fun r : ℝ ↦ 3 * (r ^ 3 * Real.exp (-(1 / 2) * r ^ 4)))
      (Set.Ioi 0) volume :=
    IntegrableOn.congr_fun
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (s := 3) (p := 4) (b := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)).const_mul 3)
      (fun r _ ↦ by rw [Real.rpow_ofNat, Real.rpow_ofNat]) measurableSet_Ioi
  have hpt : ∀ r ∈ Set.Ioi (0 : ℝ), (1 + r ^ 4 / 2) ^ 2 * r ^ 4 * Real.exp (-r ^ 4) ≤
      3 * (r ^ 3 * Real.exp (-(1 / 2) * r ^ 4)) := fun r (hr : 0 < r) ↦ by
    have h1 := poly_mul_r_le_three_exp hr.le
    have hexp : Real.exp (r ^ 4 / 2) * Real.exp (-r ^ 4) = Real.exp (-(1 / 2) * r ^ 4) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (1 + r ^ 4 / 2) ^ 2 * r ^ 4 * Real.exp (-r ^ 4)
        = ((1 + r ^ 4 / 2) ^ 2 * r) * (r ^ 3 * Real.exp (-r ^ 4)) := by ring
      _ ≤ (3 * Real.exp (r ^ 4 / 2)) * (r ^ 3 * Real.exp (-r ^ 4)) := by gcongr
      _ = 3 * (r ^ 3 * Real.exp (-(1 / 2) * r ^ 4)) := by rw [← hexp]; ring
  have hint_lhs : IntegrableOn (fun r : ℝ ↦ (1 + r ^ 4 / 2) ^ 2 * r ^ 4 * Real.exp (-r ^ 4))
      (Set.Ioi 0) volume :=
    hint_dom.mono' (by fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt r hr)
  have heval : ∫ r in Set.Ioi (0 : ℝ), r ^ 3 * Real.exp (-(1 / 2) * r ^ 4) = 1 / 2 := by
    have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := 4) (q := 3) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [Real.rpow_ofNat] at hgam
    rw [show -((3 : ℝ) + 1) / 4 = -1 by norm_num, Real.rpow_neg_one,
      show ((3 : ℝ) + 1) / 4 = 1 by norm_num, Real.Gamma_one] at hgam
    rw [hgam]
    norm_num
  have hmono := setIntegral_mono_on hint_lhs hint_dom measurableSet_Ioi hpt
  rw [integral_const_mul, heval] at hmono
  linarith

private lemma oddGaussian3_ball_sq_bound {t : ℝ} (ht : 1 ≤ t) :
    let u₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := coordGaussianLp 3 0
    ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ 0 t)) ξ‖ ^ 2 ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ * (1 / 2)) *
        t ^ (-(5 / 4 : ℝ)) := by
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
  let u₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := coordGaussianLp 3 0
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hF1 : (⇑(bochnerPlancherelReal 3
      (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))) :
      EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero ℂ 2 volume
  have hsol_ae : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ 0 t)) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ ↦ (waveKernel₀ t ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ) ^ 2 *
        (ξ 0 ^ 2 * Real.exp (-‖ξ‖ ^ 2)) := by
    filter_upwards [bochnerPlancherelReal_mildWaveSol_ae u₀ 0 ht_pos.le,
      coeFn_bochnerPlancherelReal_coordGaussianLp 3 0, hF1] with ξ hs h0 h1
    rw [hs, waveFourierSol_eq_add, h1, Pi.zero_apply, mul_zero, add_zero, h0, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs,
      show -((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2 = ((-(‖ξ‖ ^ 2) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal, mul_pow, mul_pow, sq_abs, sq_abs, ← Real.exp_nat_mul]
    ring_nf
  let G : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun ξ ↦ ξ 0 ^ 2 * ((1 + t * ‖ξ‖ ^ 4 / 2) ^ 2 * Real.exp (-t * ‖ξ‖ ^ 4))
  let G_rad : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun ξ ↦ ‖ξ‖ ^ 2 * ((1 + t * ‖ξ‖ ^ 4 / 2) ^ 2 * Real.exp (-t * ‖ξ‖ ^ 4))
  have hG_cont : Continuous G := by dsimp only [G]; fun_prop
  have hpt : ∀ ξ ∈ B, (waveKernel₀ t ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ) ^ 2 *
      (ξ 0 ^ 2 * Real.exp (-‖ξ‖ ^ 2)) ≤ G ξ := fun ξ hξ ↦ by
    have hξ8 : ‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2 := by
      have h6 : ‖ξ‖ ^ 6 ≤ 1 := pow_le_one₀ (norm_nonneg ξ) (mem_closedBall_zero_iff.1 hξ)
      nlinarith [sq_nonneg ‖ξ‖, show ‖ξ‖ ^ 8 = ‖ξ‖ ^ 2 * ‖ξ‖ ^ 6 by ring]
    have hcomb : |waveKernel₀ t ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ| ≤
        (1 + t * ‖ξ‖ ^ 4 / 2) * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (show 0 ≤ ‖ξ‖ ^ 4 / 2 by positivity)]
      linarith [abs_waveKernel₀_le_exp_of_le t hξ8,
        mul_le_mul_of_nonneg_left (abs_waveKernel₁_le_t_mul_exp_of_le ht_pos.le hξ8)
          (show 0 ≤ ‖ξ‖ ^ 4 / 2 by positivity)]
    have hsq : (waveKernel₀ t ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ) ^ 2 ≤
        (1 + t * ‖ξ‖ ^ 4 / 2) ^ 2 * Real.exp (-t * ‖ξ‖ ^ 4) := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hcomb 2).trans_eq (by
        rw [mul_pow, ← Real.exp_nat_mul]
        ring_nf)
    have hexp1 : Real.exp (-‖ξ‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖ξ‖])
    exact (mul_le_mul hsq (mul_le_mul_of_nonneg_left hexp1 (sq_nonneg _)) (by positivity)
      (by positivity)).trans_eq (by dsimp only [G]; ring)
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin 3))
      (by simp only [finrank_euclideanSpace, Fintype.card_fin]; decide)
  have hGrad_int : Integrable G_rad volume := by
    refine (integrable_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin 3))
      (f := fun r : ℝ ↦ r ^ 2 * ((1 + t * r ^ 4 / 2) ^ 2 * Real.exp (-t * r ^ 4))) volume).2 ?_
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 4) (p := 4) (b := t)
      (by norm_num) (by norm_num) ht_pos
    have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 8) (p := 4) (b := t)
      (by norm_num) (by norm_num) ht_pos
    have h3 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 12) (p := 4) (b := t)
      (by norm_num) (by norm_num) ht_pos
    exact IntegrableOn.congr_fun
      ((h1.add (h2.const_mul t)).add (h3.const_mul (t ^ 2 / 4)))
      (fun r _ ↦ by simp only [Pi.add_apply, Real.rpow_ofNat]; ring) measurableSet_Ioi
  have hGrad_abs_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ‖ξ‖ ^ 2 * |(1 + t * ‖ξ‖ ^ 4 / 2) ^ 2 * Real.exp (-t * ‖ξ‖ ^ 4)|) := by fun_prop
  have hiso : ∫ ξ in B, G ξ = (3 : ℝ)⁻¹ * ∫ ξ in B, G_rad ξ := by
    have h := integral_closedBall_sq_coord_radial_eq (n := 3) (by decide) 0
      (fun r ↦ (1 + t * r ^ 4 / 2) ^ 2 * Real.exp (-t * r ^ 4))
      (hGrad_abs_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1))
    simpa only [Nat.cast_ofNat] using h
  have hunit_rad : ∫ η : EuclideanSpace ℝ (Fin 3),
        ‖η‖ ^ 2 * ((1 + ‖η‖ ^ 4 / 2) ^ 2 * Real.exp (-‖η‖ ^ 4)) =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
        ∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 4 / 2) ^ 2 * r ^ 4 * Real.exp (-r ^ 4) := by
    have h := integral_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin 3))
      (f := fun r : ℝ ↦ r ^ 2 * ((1 + r ^ 4 / 2) ^ 2 * Real.exp (-r ^ 4))) volume
    rw [nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ← Measure.toSphere_real_apply_univ] at h
    simp only [finrank_euclideanSpace_fin, smul_eq_mul] at h
    exact h.trans (congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring))
  have hfull_scale : ∫ ξ : EuclideanSpace ℝ (Fin 3), G_rad ξ = t ^ (-(5 / 4 : ℝ)) *
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
        ∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 4 / 2) ^ 2 * r ^ 4 * Real.exp (-r ^ 4)) := by
    let R : ℝ := t ^ (-(1 / 4 : ℝ))
    have hR_pos : 0 < R := Real.rpow_pos_of_pos ht_pos _
    have hR4 : t * R ^ 4 = 1 := by
      rw [← Real.rpow_natCast R 4, ← Real.rpow_mul ht_pos.le,
        show -(1 / 4 : ℝ) * (4 : ℕ) = -1 by norm_num, Real.rpow_neg_one, mul_inv_cancel₀ ht_pos.ne']
    have hcomp := congrArg (R ^ 3 * ·) (Measure.integral_comp_smul_of_nonneg volume G_rad R
      (hR := hR_pos.le))
    rw [finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 3 hR_pos.ne'), one_mul] at hcomp
    have hsc : ∀ η : EuclideanSpace ℝ (Fin 3), G_rad (R • η) =
        R ^ 2 * (‖η‖ ^ 2 * ((1 + ‖η‖ ^ 4 / 2) ^ 2 * Real.exp (-‖η‖ ^ 4))) := fun η ↦ by
      dsimp only [G_rad]
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le, mul_pow, mul_pow,
        show t * (R ^ 4 * ‖η‖ ^ 4) = (t * R ^ 4) * ‖η‖ ^ 4 by ring,
        show -t * (R ^ 4 * ‖η‖ ^ 4) = -(t * R ^ 4) * ‖η‖ ^ 4 by ring,
        hR4, one_mul, neg_one_mul]
      ring
    have hR5 : R ^ 3 * R ^ 2 = t ^ (-(5 / 4 : ℝ)) := by
      rw [← pow_add, ← Real.rpow_natCast R 5, ← Real.rpow_mul ht_pos.le]
      norm_num
    rw [← hcomp]
    simp_rw [hsc]
    rw [integral_const_mul, ← mul_assoc, hR5, hunit_rad]
  have hsol_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ 0 t)) ξ‖ ^ 2) B volume :=
    ((Lp.memLp (bochnerPlancherelReal 3 (mildWaveSol u₀ 0 t))).integrable_norm_pow
      two_ne_zero).integrableOn
  calc ∫ ξ in B, ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ 0 t)) ξ‖ ^ 2
      ≤ ∫ ξ in B, G ξ := by
        rw [setIntegral_congr_ae measurableSet_closedBall (hsol_ae.mono fun ξ hξ _ ↦ hξ)]
        exact setIntegral_mono_on
          ((integrableOn_congr_fun_ae (ae_restrict_of_ae hsol_ae)).1 hsol_int)
          (hG_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1))
          measurableSet_closedBall hpt
    _ = (3 : ℝ)⁻¹ * ∫ ξ in B, G_rad ξ := hiso
    _ ≤ (3 : ℝ)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin 3), G_rad ξ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hGrad_int (.of_forall fun _ ↦ by dsimp only [G_rad]; positivity))
          (by norm_num)
    _ ≤ (3 : ℝ)⁻¹ * (t ^ (-(5 / 4 : ℝ)) *
          ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ * (3 / 2))) := by
        rw [hfull_scale]
        gcongr
        exact integral_Ioi_poly_r4_exp_le
    _ = ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ * (1 / 2)) *
          t ^ (-(5 / 4 : ℝ)) := by ring

private lemma unnormalized_c3_sq_gt_three_quarters_sphere :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ * (3 / 4) <
      ((1 / (8 * (3 : ℝ))) *
          ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖η‖ ^ 2 * Real.exp (-‖η‖ ^ 4)) *
        ((2 * Real.pi) ^ ((3 : ℝ) / 2)) ^ 2 := by
  have hω : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ :=
    toSphere_real_univ_pos (by decide)
  have hrad : ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖η‖ ^ 2 * Real.exp (-‖η‖ ^ 4) =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
        ∫ r in Set.Ioo (0 : ℝ) 1, r ^ 4 * Real.exp (-r ^ 4) := by
    have h := setIntegral_closedBall_radial (n := 3) (by decide) 1
      (fun r : ℝ ↦ r ^ 2 * Real.exp (-r ^ 4))
    exact h.trans (congrArg _ (setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by ring))
  have hpi3 : (216 : ℝ) < ((2 * Real.pi) ^ ((3 : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show ((3 : ℝ) / 2) * (2 : ℕ) = 3 by norm_num, Real.rpow_ofNat]
    have h6 : (6 : ℝ) < 2 * Real.pi := by linarith [three_lt_pi]
    nlinarith [sq_nonneg (2 * Real.pi)]
  rw [hrad]
  have hlb : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ * (4 / 45) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
        ∫ r in Set.Ioo (0 : ℝ) 1, r ^ 4 * Real.exp (-r ^ 4) := by
    gcongr
    exact integral_Ioo_r4_exp_neg_r4_ge
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hlb (by norm_num : (0 : ℝ) ≤ 1 / (8 * 3)))
    hpi3.le (by norm_num) (by positivity)
  nlinarith

/-- Counterexample to the unnormalized explicit second-order lower-bound constant on
$\overline{B}(0, 1) \subset \mathbb{R}^3$: for $(u_0, u_1) = (x_0 e^{-\|x\|^2/2}, 0)$, every
subtracted low-frequency profile vanishes identically ($\int u_0 = 0$, $u_1 = 0$), yet for all
$t \ge 1$ the $L^2(\overline{B}(0, 1))$ norm is strictly smaller than the unnormalized explicit
lower bound $(C_3 \sum_j (\int x_j u_0)^2)^{1/2} t^{-5/8}$. -/
theorem exists_counterexample_unnormalized_lowFreq_second_lower :
    ∃ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
      MemSobolevPaper 3 1 u₀ ∧ MemL1Weighted 3 1 (⇑u₀) ∧ MemL1Weighted 3 2 (⇑u₁) ∧
        IsDampedWaveSolution 3 u₀ u₁ u ∧ (∫ x, u₀ x = 0) ∧ (u₁ = 0) ∧
        ∀ t ≥ (1 : ℝ),
          Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖(bochnerPlancherelReal 3 (u t)) ξ‖ ^ 2) <
          Real.sqrt (((1 / (8 * (3 : ℝ))) *
              ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
                ‖η‖ ^ 2 * Real.exp (-‖η‖ ^ 4)) *
            ∑ j : Fin 3, (∫ x, x j * u₀ x) ^ 2) * t ^ (-(3 : ℝ) / 8 - 1 / 4) := by
  let u₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := coordGaussianLp 3 0
  refine ⟨u₀, 0, mildWaveSol u₀ 0, memSobolevPaper_coordGaussianLp 3 0 zero_le_one,
    memL1Weighted_coordGaussianLp 3 0 1,
    (memL1Weighted_zero 3 2).congr_ae (Lp.coeFn_zero ℝ 2 volume).symm,
    isDampedWaveSolution_mildWaveSol (memSobolevPaper_coordGaussianLp 3 0 zero_le_one),
    integral_coordGaussianLp_eq_zero 3 0, rfl, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hsum : ∑ j : Fin 3, (∫ x, x j * u₀ x) ^ 2 = ((2 * Real.pi) ^ ((3 : ℝ) / 2)) ^ 2 := by
    rw [Fin.sum_univ_three]
    simp [u₀, integral_coord_mul_coordGaussianLp]
  rw [hsum]
  have hω : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ :=
    toSphere_real_univ_pos (by decide)
  have hsq_lt : ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ 0 t)) ξ‖ ^ 2 <
      (((1 / (8 * (3 : ℝ))) *
          ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖η‖ ^ 2 * Real.exp (-‖η‖ ^ 4)) *
        ((2 * Real.pi) ^ ((3 : ℝ) / 2)) ^ 2) * t ^ (-(5 / 4 : ℝ)) :=
    (oddGaussian3_ball_sq_bound ht).trans_lt (mul_lt_mul_of_pos_right
      (lt_trans (by linarith) unnormalized_c3_sq_gt_three_quarters_sphere)
      (Real.rpow_pos_of_pos ht_pos _))
  refine (Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) hsq_lt).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (t ^ (-(5 / 4 : ℝ))),
    ← Real.rpow_mul ht_pos.le]
  congr 2
  ring

private lemma norm_sub_sq_le_nine_eighths (z w : ℂ) :
    ‖z - w‖ ^ 2 ≤ (9 / 8 : ℝ) * ‖z‖ ^ 2 + 9 * ‖w‖ ^ 2 := by
  have h1 : ‖z - w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z w) 2
  nlinarith [sq_nonneg (‖z‖ - 8 * ‖w‖)]

private lemma norm_sub_sq_le_two (z w : ℂ) :
    ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h1 : ‖z - w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z w) 2
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

private lemma full_sub_C0_sq_le_nine_eighths_ball_add
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (hu₀ : MemSobolevPaper 3 1 u₀) (hu₁ : MemSobolevPaper 3 0 u₁) :
    ∃ K : ℝ, ∀ t ≥ (1 : ℝ),
      ∫ ξ : EuclideanSpace ℝ (Fin 3),
          ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ -
            highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
              (⇑(bochnerPlancherelReal 3 u₁)) t ξ‖ ^ 2 ≤
        (9 / 8 : ℝ) * (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ‖ ^ 2) +
        K * t ^ (-2 : ℝ) := by
  have hM_meas : MeasurableSet {ξ : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt 2} :=
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  have hS_meas : MeasurableSet {ξ : EuclideanSpace ℝ (Fin 3) | Real.sqrt 2 ≤ ‖ξ‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hsol : IsDampedWaveSolution 3 u₀ u₁ (mildWaveSol u₀ u₁) :=
    isDampedWaveSolution_mildWaveSol hu₀
  obtain ⟨C_tail, hC_tail_pos, hC_tail⟩ := l2_closedBall_sqrt_two_highFreqProfileC_le 3 0
  obtain ⟨C_mid, hC_mid_pos, hC_mid⟩ := l2_midShell_mildSol_le 3
  obtain ⟨C_hf, hC_hf_pos, hC_hf⟩ :=
    l2_highFreq_mildSol_sub_highFreqProfileC_le 3 (l := 0) le_rfl 0
  refine ⟨352 * (C_tail * (‖u₀‖ + ‖u₁‖)) ^ 2 + 64 * (C_mid * (‖u₀‖ + ‖u₁‖)) ^ 2 +
    (C_hf * (sobolevNorm 3 (0 + 1) u₀ + sobolevNorm 3 0 u₁)) ^ 2, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hf_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ -
        highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
          (⇑(bochnerPlancherelReal 3 u₁)) t ξ‖ ^ 2) volume :=
    ((Lp.memLp (bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t))).sub
      (memLp_highFreqProfileC_zero u₀ u₁ ht_pos.le)).integrable_norm_pow two_ne_zero
  obtain ⟨hC_int, hC_bd⟩ := hC_tail u₀ u₁ t ht
  obtain ⟨hM_int, hM_bd⟩ := hC_mid u₀ u₁ (mildWaveSol u₀ u₁) hu₀ hsol t ht_pos.le
  obtain ⟨_, hS_bd⟩ := hC_hf u₀ u₁ (mildWaveSol u₀ u₁)
    (by simpa only [zero_add] using hu₀) hu₁ hsol t ht_pos.le
  have hexp_quarter : Real.exp (-t / 4) ≤ 32 * t ^ (-2 : ℝ) := by
    have h := rpow_mul_exp_neg_le_factorial (m := 2) zero_le_two (s := t / 4) (by positivity)
    rw [show Nat.ceil (2 : ℝ) = 2 by norm_num, Real.div_rpow ht_pos.le (by norm_num),
      Real.rpow_two, Real.rpow_two] at h
    have h2 : t ^ 2 * Real.exp (-t / 4) ≤ 32 := by
      rw [show -t / 4 = -(t / 4) by ring]; norm_num at h; linarith
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos ht_pos)]
    linarith
  have hB₂_sq : ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2),
      ‖highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
        (⇑(bochnerPlancherelReal 3 u₁)) t ξ‖ ^ 2 ≤
      (C_tail * (‖u₀‖ + ‖u₁‖)) ^ 2 * (32 * t ^ (-2 : ℝ)) := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hC_bd 2
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow, ← Real.exp_nat_mul,
      show (2 : ℕ) * (-t / 8) = -t / 4 by push_cast; ring] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left hexp_quarter (sq_nonneg _))
  have hM_u_sq : ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt 2},
      ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ‖ ^ 2 ≤
      (C_mid * (‖u₀‖ + ‖u₁‖)) ^ 2 * (32 * t ^ (-2 : ℝ)) := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM_bd 2
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow, ← Real.exp_nat_mul] at hsq
    have hexp_le : Real.exp ((2 : ℕ) * (-t / 4)) ≤ 32 * t ^ (-2 : ℝ) :=
      (Real.exp_le_exp.2 (by push_cast; linarith)).trans hexp_quarter
    exact hsq.trans (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _))
  have hS_sq : ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | Real.sqrt 2 ≤ ‖ξ‖},
      ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ -
        highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
          (⇑(bochnerPlancherelReal 3 u₁)) t ξ‖ ^ 2 ≤
      (C_hf * (sobolevNorm 3 (0 + 1) u₀ + sobolevNorm 3 0 u₁)) ^ 2 * t ^ (-2 : ℝ) := by
    rw [show -(0 + 3 * ((0 : ℕ) : ℝ) + 4) / 2 = (-2 : ℝ) by norm_num] at hS_bd
    have h1t : (1 + t) ^ (-2 : ℝ) ≤ t ^ (-1 : ℝ) :=
      (Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le ht (by norm_num))
    have hK_nn : 0 ≤ C_hf * (sobolevNorm 3 (0 + 1) u₀ + sobolevNorm 3 0 u₁) :=
      mul_nonneg hC_hf_pos.le
        (add_nonneg (sobolevNorm_nonneg 3 (0 + 1) u₀) (sobolevNorm_nonneg 3 0 u₁))
    have hbd' := hS_bd.trans (mul_le_mul_of_nonneg_left h1t hK_nn)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbd' 2
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow,
      ← Real.rpow_natCast (t ^ (-1 : ℝ)) 2, ← Real.rpow_mul ht_pos.le,
      show (-1 : ℝ) * (2 : ℕ) = (-2 : ℝ) by norm_num] at hsq
    exact hsq
  have hB_sub_B₂ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆
      Metric.closedBall 0 (Real.sqrt 2) :=
    Metric.closedBall_subset_closedBall (by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num)
  have hM_sub_B₂ : {ξ : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt 2} ⊆
      Metric.closedBall 0 (Real.sqrt 2) := fun _ hξ ↦ mem_closedBall_zero_iff.2 hξ.2
  have hB_le : ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ -
        highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
          (⇑(bochnerPlancherelReal 3 u₁)) t ξ‖ ^ 2 ≤
      (9 / 8 : ℝ) * (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ‖ ^ 2) +
      9 * ((C_tail * (‖u₀‖ + ‖u₁‖)) ^ 2 * (32 * t ^ (-2 : ℝ))) := by
    have hu_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ‖ ^ 2)
        (Metric.closedBall 0 1) volume :=
      ((Lp.memLp _).integrable_norm_pow two_ne_zero).integrableOn
    have hC_B_int := hC_int.mono_set hB_sub_B₂
    have hmono : ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ -
          highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
            (⇑(bochnerPlancherelReal 3 u₁)) t ξ‖ ^ 2 ≤
        (9 / 8 : ℝ) * (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ‖ ^ 2) +
        9 * ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
            (⇑(bochnerPlancherelReal 3 u₁)) t ξ‖ ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hu_int.const_mul _) (hC_B_int.const_mul _)]
      exact setIntegral_mono_on hf_int.integrableOn
        ((hu_int.const_mul _).add (hC_B_int.const_mul _)) measurableSet_closedBall
        fun ξ _ ↦ norm_sub_sq_le_nine_eighths _ _
    have hC_B_le := (setIntegral_mono_set hC_int (.of_forall fun _ ↦ sq_nonneg _)
      hB_sub_B₂.eventuallySubset).trans hB₂_sq
    exact hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hC_B_le (by norm_num)))
  have hM_le : ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt 2},
      ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ -
        highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
          (⇑(bochnerPlancherelReal 3 u₁)) t ξ‖ ^ 2 ≤
      2 * ((C_mid * (‖u₀‖ + ‖u₁‖)) ^ 2 * (32 * t ^ (-2 : ℝ))) +
      2 * ((C_tail * (‖u₀‖ + ‖u₁‖)) ^ 2 * (32 * t ^ (-2 : ℝ))) := by
    have hC_M_int := hC_int.mono_set hM_sub_B₂
    have hmono : ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt 2},
        ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ -
          highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
            (⇑(bochnerPlancherelReal 3 u₁)) t ξ‖ ^ 2 ≤
        2 * (∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt 2},
          ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ‖ ^ 2) +
        2 * ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt 2},
          ‖highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
            (⇑(bochnerPlancherelReal 3 u₁)) t ξ‖ ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hM_int.const_mul _) (hC_M_int.const_mul _)]
      exact setIntegral_mono_on hf_int.integrableOn
        ((hM_int.const_mul _).add (hC_M_int.const_mul _)) hM_meas
        fun ξ _ ↦ norm_sub_sq_le_two _ _
    have hC_M_le := (setIntegral_mono_set hC_int (.of_forall fun _ ↦ sq_nonneg _)
      hM_sub_B₂.eventuallySubset).trans hB₂_sq
    exact hmono.trans (add_le_add (mul_le_mul_of_nonneg_left hM_u_sq zero_le_two)
      (mul_le_mul_of_nonneg_left hC_M_le zero_le_two))
  have hcover : ∫ ξ : EuclideanSpace ℝ (Fin 3),
      ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ -
        highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
          (⇑(bochnerPlancherelReal 3 u₁)) t ξ‖ ^ 2 ≤
      (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ -
          highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
            (⇑(bochnerPlancherelReal 3 u₁)) t ξ‖ ^ 2) +
      (∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt 2},
        ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ -
          highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
            (⇑(bochnerPlancherelReal 3 u₁)) t ξ‖ ^ 2) +
      (∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | Real.sqrt 2 ≤ ‖ξ‖},
        ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) ξ -
          highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
            (⇑(bochnerPlancherelReal 3 u₁)) t ξ‖ ^ 2) := by
    have hiB := (integrable_indicator_iff
      (measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := 1))).2
      hf_int.integrableOn
    have hiM := (integrable_indicator_iff hM_meas).2 hf_int.integrableOn
    have hiS := (integrable_indicator_iff hS_meas).2 hf_int.integrableOn
    have hmono := integral_mono hf_int ((hiB.add hiM).add hiS) fun ξ ↦ by
      have hBM := Set.indicator_nonneg (s := {η | 1 ≤ ‖η‖ ∧ ‖η‖ ≤ Real.sqrt 2})
        (fun η _ ↦ sq_nonneg ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) η -
          highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
            (⇑(bochnerPlancherelReal 3 u₁)) t η‖) ξ
      have hBS := Set.indicator_nonneg (s := {η | Real.sqrt 2 ≤ ‖η‖})
        (fun η _ ↦ sq_nonneg ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) η -
          highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
            (⇑(bochnerPlancherelReal 3 u₁)) t η‖) ξ
      have hBB := Set.indicator_nonneg (s := Metric.closedBall 0 1)
        (fun η _ ↦ sq_nonneg ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ u₁ t)) η -
          highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
            (⇑(bochnerPlancherelReal 3 u₁)) t η‖) ξ
      simp only [Pi.add_apply]
      by_cases h1 : ‖ξ‖ ≤ 1
      · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 h1)]; linarith
      · by_cases h2 : ‖ξ‖ ≤ Real.sqrt 2
        · rw [Set.indicator_of_mem (show ξ ∈ {η | 1 ≤ ‖η‖ ∧ ‖η‖ ≤ Real.sqrt 2} from
            ⟨(not_le.1 h1).le, h2⟩)]; linarith
        · rw [Set.indicator_of_mem (show ξ ∈ {η | Real.sqrt 2 ≤ ‖η‖} from (not_le.1 h2).le)]
          linarith
    rwa [integral_add' (hiB.add hiM) hiS, integral_add' hiB hiM,
      integral_indicator (measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := 1)),
      integral_indicator hM_meas, integral_indicator hS_meas] at hmono
  exact (hcover.trans (add_le_add (add_le_add hB_le hM_le) hS_sq)).trans_eq (by ring)

private lemma oddGaussian3_full_sub_C0_sq_bound :
    let u₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := coordGaussianLp 3 0
    ∀ᶠ t : ℝ in atTop,
      ∫ ξ : EuclideanSpace ℝ (Fin 3),
          ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ 0 t)) ξ -
            highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
              (⇑(bochnerPlancherelReal 3 0)) t ξ‖ ^ 2 ≤
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ * (3 / 4)) *
          t ^ (-(5 / 4 : ℝ)) := by
  obtain ⟨K, hK⟩ := full_sub_C0_sq_le_nine_eighths_ball_add (coordGaussianLp 3 0) 0
    (memSobolevPaper_coordGaussianLp 3 0 zero_le_one) (memSobolevPaper_zero 3 0)
  have hω : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ :=
    toSphere_real_univ_pos (by decide)
  have hlim : Tendsto (fun t : ℝ ↦ K * t ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul K
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hlim.eventually (Iic_mem_nhds (by positivity :
      (0 : ℝ) < (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
        (3 / 16)))] with t ht hK_small
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hK_mul : K * t ^ (-2 : ℝ) ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ * (3 / 16)) *
        t ^ (-(5 / 4 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hK_small (Real.rpow_nonneg ht_pos.le (-(5 / 4 : ℝ)))
    rwa [mul_assoc, ← Real.rpow_add ht_pos,
      show -(3 / 4 : ℝ) + -(5 / 4 : ℝ) = -2 by norm_num] at hmul
  exact ((hK t ht).trans (add_le_add
    (mul_le_mul_of_nonneg_left (oddGaussian3_ball_sq_bound ht) (by norm_num)) hK_mul)).trans_eq
    (by ring)

/-- Counterexample to the unnormalized explicit second-order lower-bound constant with subtracted
high-frequency profile $C^0$ on $\mathbb{R}^3$: for $(u_0, u_1) = (x_0 e^{-\|x\|^2/2}, 0)$ (where
$(3 - 14) / 12 \le 0$ and all subtracted low-frequency terms vanish identically), the global
$L^2(\mathbb{R}^3)$ norm of $\widehat{u}(t) - C^0(t)$ is eventually strictly smaller than
$(C_3 \sum_j (\int x_j u_0)^2)^{1/2} t^{-5/8}$. -/
theorem exists_counterexample_unnormalized_highFreqSub_second_lower :
    ((3 : ℝ) - 14) / 12 ≤ (0 : ℕ) ∧
      ∃ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
        MemSobolevPaper 3 1 u₀ ∧ MemL1Weighted 3 1 (⇑u₀) ∧ MemL1Weighted 3 2 (⇑u₁) ∧
          IsDampedWaveSolution 3 u₀ u₁ u ∧ (∫ x, u₀ x = 0) ∧ (u₁ = 0) ∧
          ∀ᶠ t : ℝ in atTop,
            Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 3),
              ‖(bochnerPlancherelReal 3 (u t)) ξ -
                highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
                  (⇑(bochnerPlancherelReal 3 u₁)) t ξ‖ ^ 2) <
            Real.sqrt (((1 / (8 * (3 : ℝ))) *
                ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
                  ‖η‖ ^ 2 * Real.exp (-‖η‖ ^ 4)) *
              ∑ j : Fin 3, (∫ x, x j * u₀ x) ^ 2) * t ^ (-(3 : ℝ) / 8 - 1 / 4) := by
  let u₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := coordGaussianLp 3 0
  refine ⟨by norm_num, u₀, 0, mildWaveSol u₀ 0, memSobolevPaper_coordGaussianLp 3 0 zero_le_one,
    memL1Weighted_coordGaussianLp 3 0 1,
    (memL1Weighted_zero 3 2).congr_ae (Lp.coeFn_zero ℝ 2 volume).symm,
    isDampedWaveSolution_mildWaveSol (memSobolevPaper_coordGaussianLp 3 0 zero_le_one),
    integral_coordGaussianLp_eq_zero 3 0, rfl, ?_⟩
  have hsum : ∑ j : Fin 3, (∫ x, x j * u₀ x) ^ 2 = ((2 * Real.pi) ^ ((3 : ℝ) / 2)) ^ 2 := by
    rw [Fin.sum_univ_three]
    simp [u₀, integral_coord_mul_coordGaussianLp]
  simp_rw [hsum]
  filter_upwards [eventually_gt_atTop (0 : ℝ), oddGaussian3_full_sub_C0_sq_bound] with t ht_pos hsq
  have hsq_lt : ∫ ξ : EuclideanSpace ℝ (Fin 3),
      ‖(bochnerPlancherelReal 3 (mildWaveSol u₀ 0 t)) ξ -
        highFreqProfileC 0 (⇑(bochnerPlancherelReal 3 u₀))
          (⇑(bochnerPlancherelReal 3 0)) t ξ‖ ^ 2 <
      (((1 / (8 * (3 : ℝ))) *
          ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖η‖ ^ 2 * Real.exp (-‖η‖ ^ 4)) *
        ((2 * Real.pi) ^ ((3 : ℝ) / 2)) ^ 2) * t ^ (-(5 / 4 : ℝ)) :=
    hsq.trans_lt (mul_lt_mul_of_pos_right unnormalized_c3_sq_gt_three_quarters_sphere
      (Real.rpow_pos_of_pos ht_pos _))
  refine (Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) hsq_lt).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (t ^ (-(5 / 4 : ℝ))),
    ← Real.rpow_mul ht_pos.le]
  congr 2
  ring

end UnnormalizedLowerCounterexamples

end Papers.arxiv_1907_09299

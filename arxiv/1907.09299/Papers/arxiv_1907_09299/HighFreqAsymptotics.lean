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

public import Papers.arxiv_1907_09299.HighFreqProfiles
public import Papers.arxiv_1907_09299.MildSolution

import Papers.arxiv_1907_09299.AppendixBounds
import Papers.arxiv_1907_09299.MildSolutionUniqueness

/-!
# High-Frequency Asymptotic Expansions and Bridge Estimates

Bundled $L^2(\mathbb{R}^n; \mathbb{C})$ high-frequency profiles, arbitrary-order high-frequency
asymptotic expansions on $\{\|\xi\| \ge \sqrt{2}\}$, pairwise distinctness of the profile
hierarchy, and low/intermediate-frequency bridge bounds from Sections 4–6 of
`main.tex` (`arXiv:1907.09299`).

## Main declarations

* `Papers.arxiv_1907_09299.memLp_highFreqProfileC_of_pos`,
  `Papers.arxiv_1907_09299.memLp_highFreqProfileC_zero`,
  `Papers.arxiv_1907_09299.highFreqProfileCLp`,
  `Papers.arxiv_1907_09299.coeFn_highFreqProfileCLp_of_pos`,
  `Papers.arxiv_1907_09299.coeFn_highFreqProfileCLp_zero`: $L^2$ membership and bundled profile.
* `Papers.arxiv_1907_09299.l2_highFreq_mildSol_sub_highFreqProfileC_le`,
  `Papers.arxiv_1907_09299.l2_highFreq_mildSol_sub_exp_zero_le`: arbitrary-order high-frequency
  expansion and $l = k = 0$ specialization.
* `Papers.arxiv_1907_09299.exists_highFreqProfileCLp_ne_of_ne`,
  `Papers.arxiv_1907_09299.exists_highFreqProfileC_ne_of_ne`: distinctness of $C^k$ for $k \ne j$.
* `Papers.arxiv_1907_09299.l2_closedBall_sqrt_two_highFreqProfileC_le`,
  `Papers.arxiv_1907_09299.norm_highFreqProfileCLp_zero_le`,
  `Papers.arxiv_1907_09299.l2_midShell_mildSol_le`: bridge estimates on
  $\overline{B}(0,\sqrt{2})$, global $L^2$ decay of $C^0$, and intermediate-shell decay on
  $\{1 \le \|\xi\| \le \sqrt{2}\}$.

## Source correspondence

* `main.tex` (`arXiv:1907.09299v1`):
  * Section 4, Theorem 4.6 (Eq. (4.6)) and Section 5 (lines 1869–1965):
    `l2_highFreq_mildSol_sub_highFreqProfileC_le`.
  * Section 4, Remark 4.2(1)–(2) (lines 898–937): `l2_highFreq_mildSol_sub_exp_zero_le`,
    `exists_highFreqProfileCLp_ne_of_ne`, `exists_highFreqProfileC_ne_of_ne`.
  * Section 5 (lines 1970–1999) and Section 6 (lines 2232–2253): `highFreqProfileCLp` (bundling
    $C^k$ in $L^2(\mathbb{R}^n; \mathbb{C})$ for $t > 0$, where full-space $L^2$ norms are used,
    and at $t = 0, k = 0$), `l2_closedBall_sqrt_two_highFreqProfileC_le`,
    `norm_highFreqProfileCLp_zero_le`, `l2_midShell_mildSol_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_1907_09299

/-! ### 1. Square-Integrability and Bundled $L^2$ High-Frequency Profiles -/

section BundledProfile

private lemma norm_sq_eq_integral_norm_sq_l2 {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) u, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  exact integral_congr_ae (.of_forall fun x ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm)

private lemma sobolevNorm_sq_eq_integral {n : ℕ} (p : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    sobolevNorm n p f ^ 2 = ∫ ξ : EuclideanSpace ℝ (Fin n),
      (1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2 := by
  rw [sobolevNorm_def]
  exact Real.sq_sqrt (integral_nonneg fun ξ ↦
    mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg ξ) _)) (sq_nonneg _))

private lemma l2_set_bound_of_ae_two_weights {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {S : Set E} (hS : MeasurableSet S) {F G : E → ℂ} (hF : AEStronglyMeasurable F μ)
    (hae : F =ᵐ[μ.restrict S] G) {w₀ w₁ : E → ℝ}
    (hw₀_int : Integrable (fun ξ ↦ w₀ ξ ^ 2) μ) (hw₁_int : Integrable (fun ξ ↦ w₁ ξ ^ 2) μ)
    {A : ℝ} (hA : 0 ≤ A) (hpt : ∀ ξ ∈ S, ‖G ξ‖ ≤ A * (w₀ ξ + w₁ ξ)) :
    IntegrableOn (fun ξ ↦ ‖F ξ‖ ^ 2) S μ ∧ Real.sqrt (∫ ξ in S, ‖F ξ‖ ^ 2 ∂μ) ≤
      Real.sqrt 2 * A * (Real.sqrt (∫ ξ, w₀ ξ ^ 2 ∂μ) + Real.sqrt (∫ ξ, w₁ ξ ^ 2 ∂μ)) := by
  let g : E → ℝ := fun ξ ↦ 2 * A ^ 2 * (w₀ ξ ^ 2 + w₁ ξ ^ 2)
  have hg_int : Integrable g μ := ((hw₀_int.add hw₁_int).const_mul (2 * A ^ 2)).congr
    (.of_forall fun ξ ↦ by dsimp only [g, Pi.add_apply])
  have hae_sq : (fun ξ ↦ ‖F ξ‖ ^ 2) =ᵐ[μ.restrict S] fun ξ ↦ ‖G ξ‖ ^ 2 :=
    hae.mono fun ξ hξ ↦ by dsimp only; rw [hξ]
  have hpt_sq : ∀ ξ ∈ S, ‖G ξ‖ ^ 2 ≤ g ξ := fun ξ hξ ↦
    (pow_le_pow_left₀ (norm_nonneg _) (hpt ξ hξ) 2).trans
      (by dsimp only [g]; nlinarith [sq_nonneg (w₀ ξ - w₁ ξ), sq_nonneg A])
  have hint_G : IntegrableOn (fun ξ ↦ ‖G ξ‖ ^ 2) S μ :=
    hg_int.integrableOn.mono' ((hF.norm.pow 2).restrict.congr hae_sq)
      ((ae_restrict_mem hS).mono fun ξ hξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_sq ξ hξ)
  refine ⟨(integrableOn_congr_fun_ae hae_sq).2 hint_G, ?_⟩
  set I₀ := ∫ ξ, w₀ ξ ^ 2 ∂μ; set I₁ := ∫ ξ, w₁ ξ ^ 2 ∂μ
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : (∫ ξ in S, ‖F ξ‖ ^ 2 ∂μ) ≤
      (Real.sqrt 2 * A * (Real.sqrt I₀ + Real.sqrt I₁)) ^ 2 := by
    calc ∫ ξ in S, ‖F ξ‖ ^ 2 ∂μ
        ≤ ∫ ξ in S, g ξ ∂μ := (integral_congr_ae hae_sq).trans_le
            (setIntegral_mono_on hint_G hg_int.integrableOn hS hpt_sq)
      _ ≤ ∫ ξ, g ξ ∂μ := setIntegral_le_integral hg_int
          (.of_forall fun ξ ↦ by dsimp only [g]; positivity)
      _ = 2 * A ^ 2 * (Real.sqrt I₀ ^ 2 + Real.sqrt I₁ ^ 2) := by
          change ∫ ξ, 2 * A ^ 2 * (w₀ ξ ^ 2 + w₁ ξ ^ 2) ∂μ = _
          rw [integral_const_mul, integral_add hw₀_int hw₁_int, Real.sq_sqrt hI₀, Real.sq_sqrt hI₁]
      _ ≤ 2 * A ^ 2 * (Real.sqrt I₀ + Real.sqrt I₁) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_nonneg I₀, Real.sqrt_nonneg I₁])
            (by positivity)
      _ = (Real.sqrt 2 * A * (Real.sqrt I₀ + Real.sqrt I₁)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (mul_nonneg
    (Real.sqrt_nonneg 2) hA) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))

private lemma measurable_highFreqTerm₀ {n : ℕ} (j : ℕ) (t : ℝ) :
    Measurable (highFreqTerm₀ (n := n) j t) := by
  obtain ⟨c, hc⟩ := highFreqTerm₀_eq_leading_add (n := n) j
  rw [show highFreqTerm₀ (n := n) j t = fun ξ : EuclideanSpace ℝ (Fin n) ↦
      if ξ = 0 then (0 : ℝ) else (1 / 2) * Real.exp (-(t / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * j))⁻¹ *
        ((j.factorial : ℝ)⁻¹ * (-(t / ‖ξ‖ ^ 2)) ^ j +
          ∑ p ∈ Finset.range j, c p * (t / ‖ξ‖ ^ 2) ^ p) from
    funext fun ξ ↦ by split_ifs with hξ; exacts [hξ ▸ highFreqTerm₀_zero_freq j t, hc t hξ]]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

private lemma measurable_highFreqTerm₁ {n : ℕ} (j : ℕ) (t : ℝ) :
    Measurable (highFreqTerm₁ (n := n) j t) := by
  obtain ⟨c, hc⟩ := highFreqTerm₁_eq_leading_add (n := n) j
  rw [show highFreqTerm₁ (n := n) j t = fun ξ : EuclideanSpace ℝ (Fin n) ↦
      if ξ = 0 then (0 : ℝ) else Real.exp (-(t / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * j + 4))⁻¹ *
        ((j.factorial : ℝ)⁻¹ * (-(t / ‖ξ‖ ^ 2)) ^ j +
          ∑ p ∈ Finset.range j, c p * (t / ‖ξ‖ ^ 2) ^ p) from
    funext fun ξ ↦ by split_ifs with hξ; exacts [hξ ▸ highFreqTerm₁_zero_freq j t, hc t hξ]]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

private lemma aestronglyMeasurable_highFreqProfileC {n : ℕ} (k : ℕ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    AEStronglyMeasurable
      (highFreqProfileC k (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t)
      volume := by
  have heq : highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
      (⇑(bochnerPlancherelReal n u₁)) t =
      (∑ p ∈ Finset.range (k / 2 + 1), fun ξ ↦
        ((highFreqTerm₀ p t ξ + (‖ξ‖ ^ 4 / 2) * highFreqTerm₁ p t ξ : ℝ) : ℂ) *
          (bochnerPlancherelReal n u₀) ξ) +
      (∑ p ∈ Finset.range ((k + 1) / 2), fun ξ ↦
        (highFreqTerm₁ p t ξ : ℂ) * (bochnerPlancherelReal n u₁) ξ) := by
    ext ξ; simp only [Pi.add_apply, Finset.sum_apply, highFreqProfileC_eq_sum]
  rw [heq]
  refine (Finset.aestronglyMeasurable_sum _ fun p _ ↦ ?_).add
    (Finset.aestronglyMeasurable_sum _ fun p _ ↦ ?_)
  · exact (Complex.continuous_ofReal.measurable.comp ((measurable_highFreqTerm₀ p t).add
      (((continuous_norm.pow 4).div_const 2).measurable.mul
        (measurable_highFreqTerm₁ p t)))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (bochnerPlancherelReal n u₀))
  · exact (Complex.continuous_ofReal.measurable.comp
      (measurable_highFreqTerm₁ p t)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (bochnerPlancherelReal n u₁))

private lemma norm_highFreqProfileC_le_double_sum (n k : ℕ) :
    ∃ C > 0, ∀ (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) {t : ℝ}, 0 ≤ t →
      ∀ {ξ : EuclideanSpace ℝ (Fin n)}, ξ ≠ 0 →
        ‖highFreqProfileC k u₀hat u₁hat t ξ‖ ≤
          C * (∑ d ∈ Finset.range (3 * k + 3), ∑ q ∈ Finset.range (k + 1),
            (‖ξ‖ ^ (2 * d))⁻¹ * (t / ‖ξ‖ ^ 2) ^ q * Real.exp (-(t / ‖ξ‖ ^ 2))) *
            (‖u₀hat ξ‖ + ‖u₁hat ξ‖) := by
  choose C₀ hC₀ hbd₀ using fun p ↦ abs_iteratedDeriv_highFreqAux₀_le (n := n) p
  choose C₁ hC₁ hbd₁ using fun p ↦ abs_iteratedDeriv_highFreqAux₁_le (n := n) p
  let S₀ : ℝ := ∑ p ∈ Finset.range (k / 2 + 1), (C₀ p + C₁ p)
  let S₁ : ℝ := ∑ p ∈ Finset.range ((k + 1) / 2), C₁ p
  have hS₀ : 0 ≤ S₀ := Finset.sum_nonneg fun p _ ↦ add_nonneg (hC₀ p).le (hC₁ p).le
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun p _ ↦ (hC₁ p).le
  let C : ℝ := 1 + S₀ + S₁
  refine ⟨C, by linarith, fun u₀hat u₁hat {t} ht {ξ} hξ ↦ ?_⟩
  let f : ℕ → ℕ → ℝ := fun d q ↦
    (‖ξ‖ ^ (2 * d))⁻¹ * (t / ‖ξ‖ ^ 2) ^ q * Real.exp (-(t / ‖ξ‖ ^ 2))
  have hf_nn : ∀ d q, 0 ≤ f d q := fun d q ↦ mul_nonneg (mul_nonneg
    (inv_nonneg.2 (pow_nonneg (norm_nonneg ξ) _))
    (pow_nonneg (div_nonneg ht (sq_nonneg ‖ξ‖)) q)) (Real.exp_pos _).le
  let W : ℝ := ∑ d ∈ Finset.range (3 * k + 3), ∑ q ∈ Finset.range (k + 1), f d q
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun q _ ↦ hf_nn d q
  have hsingle (d p : ℕ) (hd : d < 3 * k + 3) (hp : p ≤ k) :
      (‖ξ‖ ^ (2 * d))⁻¹ * Real.exp (-(t / ‖ξ‖ ^ 2)) *
        (∑ q ∈ Finset.range (p + 1), (t / ‖ξ‖ ^ 2) ^ q) ≤ W := by
    rw [show (‖ξ‖ ^ (2 * d))⁻¹ * Real.exp (-(t / ‖ξ‖ ^ 2)) *
        (∑ q ∈ Finset.range (p + 1), (t / ‖ξ‖ ^ 2) ^ q) = ∑ q ∈ Finset.range (p + 1), f d q by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by dsimp only [f]; ring]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hp))
      fun q _ _ ↦ hf_nn d q).trans (Finset.single_le_sum
      (f := fun d' ↦ ∑ q ∈ Finset.range (k + 1), f d' q)
      (fun d' _ ↦ Finset.sum_nonneg fun q _ ↦ hf_nn d' q) (Finset.mem_range.2 hd))
  have hfac1 : ∀ p : ℕ, (p.factorial : ℝ)⁻¹ ≤ 1 := fun p ↦
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos p)
  have hr4 : ‖ξ‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_pos_iff.2 hξ).ne'
  have hp0 : ∀ p ∈ Finset.range (k / 2 + 1),
      |highFreqTerm₀ p t ξ + (‖ξ‖ ^ 4 / 2) * highFreqTerm₁ p t ξ| ≤ (C₀ p + C₁ p) * W := by
    intro p hp; have hp_le : p ≤ k / 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
    have ht0 : |highFreqTerm₀ p t ξ| ≤ C₀ p * W := by
      rw [highFreqTerm₀_def, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
        abs_of_nonneg (inv_nonneg.2 (pow_nonneg (norm_nonneg ξ) _)),
        show 6 * p = 2 * (3 * p) by ring]
      calc (p.factorial : ℝ)⁻¹ * |iteratedDeriv p (highFreqAux₀ t ξ) 0| * (‖ξ‖ ^ (2 * (3 * p)))⁻¹
          ≤ 1 * (C₀ p * Real.exp (-(t / ‖ξ‖ ^ 2)) *
              ∑ q ∈ Finset.range (p + 1), (t / ‖ξ‖ ^ 2) ^ q) * (‖ξ‖ ^ (2 * (3 * p)))⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hfac1 p) (hbd₀ p ht ξ ⟨le_rfl, by norm_num⟩)
              (abs_nonneg _) zero_le_one) (by positivity)
        _ = C₀ p * ((‖ξ‖ ^ (2 * (3 * p)))⁻¹ * Real.exp (-(t / ‖ξ‖ ^ 2)) *
              ∑ q ∈ Finset.range (p + 1), (t / ‖ξ‖ ^ 2) ^ q) := by ring
        _ ≤ C₀ p * W :=
            mul_le_mul_of_nonneg_left (hsingle (3 * p) p (by omega) (by omega)) (hC₀ p).le
    have ht1 : |(‖ξ‖ ^ 4 / 2) * highFreqTerm₁ p t ξ| ≤ C₁ p * W := by
      rw [highFreqTerm₁_def, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (show 0 ≤ ‖ξ‖ ^ 4 / 2 by positivity),
        abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
        abs_of_nonneg (inv_nonneg.2 (pow_nonneg (norm_nonneg ξ) _)),
        show 6 * p = 2 * (3 * p) by ring]
      have hc : (‖ξ‖ ^ 4 / 2) * (C₁ p / ‖ξ‖ ^ 4) = C₁ p / 2 := by field_simp [hr4]
      calc (‖ξ‖ ^ 4 / 2) * ((p.factorial : ℝ)⁻¹ *
              |iteratedDeriv p (highFreqAux₁ t ξ) 0| * (‖ξ‖ ^ (2 * (3 * p)))⁻¹)
          ≤ (‖ξ‖ ^ 4 / 2) * (1 * ((C₁ p / ‖ξ‖ ^ 4) * Real.exp (-(t / ‖ξ‖ ^ 2)) *
              ∑ q ∈ Finset.range (p + 1), (t / ‖ξ‖ ^ 2) ^ q) * (‖ξ‖ ^ (2 * (3 * p)))⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul (hfac1 p)
              (hbd₁ p ht ξ ⟨le_rfl, by norm_num⟩) (abs_nonneg _) zero_le_one) (by positivity))
              (by positivity)
        _ = (C₁ p / 2) * ((‖ξ‖ ^ (2 * (3 * p)))⁻¹ * Real.exp (-(t / ‖ξ‖ ^ 2)) *
              ∑ q ∈ Finset.range (p + 1), (t / ‖ξ‖ ^ 2) ^ q) := by
            rw [show (‖ξ‖ ^ 4 / 2) * (1 * ((C₁ p / ‖ξ‖ ^ 4) * Real.exp (-(t / ‖ξ‖ ^ 2)) *
                ∑ q ∈ Finset.range (p + 1), (t / ‖ξ‖ ^ 2) ^ q) * (‖ξ‖ ^ (2 * (3 * p)))⁻¹) =
              ((‖ξ‖ ^ 4 / 2) * (C₁ p / ‖ξ‖ ^ 4)) * ((‖ξ‖ ^ (2 * (3 * p)))⁻¹ *
                Real.exp (-(t / ‖ξ‖ ^ 2)) * ∑ q ∈ Finset.range (p + 1), (t / ‖ξ‖ ^ 2) ^ q) by
                ring, hc]
        _ ≤ C₁ p * W := mul_le_mul (by linarith [hC₁ p])
            (hsingle (3 * p) p (by omega) (by omega)) (by positivity) (hC₁ p).le
    exact (abs_add_le _ _).trans ((add_le_add ht0 ht1).trans_eq (by ring))
  have hp1 : ∀ p ∈ Finset.range ((k + 1) / 2), |highFreqTerm₁ p t ξ| ≤ C₁ p * W := fun p hp ↦ by
    have hp_lt : p < (k + 1) / 2 := Finset.mem_range.1 hp
    rw [highFreqTerm₁_def, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
      abs_of_nonneg (inv_nonneg.2 (pow_nonneg (norm_nonneg ξ) _))]
    have hp_eq : (‖ξ‖ ^ 4)⁻¹ * (‖ξ‖ ^ (6 * p))⁻¹ = (‖ξ‖ ^ (2 * (3 * p + 2)))⁻¹ := by
      rw [← mul_inv, ← pow_add, show 4 + 6 * p = 2 * (3 * p + 2) by ring]
    calc (p.factorial : ℝ)⁻¹ * |iteratedDeriv p (highFreqAux₁ t ξ) 0| * (‖ξ‖ ^ (6 * p))⁻¹
        ≤ 1 * ((C₁ p / ‖ξ‖ ^ 4) * Real.exp (-(t / ‖ξ‖ ^ 2)) *
            ∑ q ∈ Finset.range (p + 1), (t / ‖ξ‖ ^ 2) ^ q) * (‖ξ‖ ^ (6 * p))⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hfac1 p) (hbd₁ p ht ξ ⟨le_rfl, by norm_num⟩)
            (abs_nonneg _) zero_le_one) (by positivity)
      _ = C₁ p * ((‖ξ‖ ^ (2 * (3 * p + 2)))⁻¹ * Real.exp (-(t / ‖ξ‖ ^ 2)) *
            ∑ q ∈ Finset.range (p + 1), (t / ‖ξ‖ ^ 2) ^ q) := by
          rw [div_eq_mul_inv (C₁ p), show 1 * ((C₁ p * (‖ξ‖ ^ 4)⁻¹) * Real.exp (-(t / ‖ξ‖ ^ 2)) *
              ∑ q ∈ Finset.range (p + 1), (t / ‖ξ‖ ^ 2) ^ q) * (‖ξ‖ ^ (6 * p))⁻¹ =
            C₁ p * (((‖ξ‖ ^ 4)⁻¹ * (‖ξ‖ ^ (6 * p))⁻¹) * Real.exp (-(t / ‖ξ‖ ^ 2)) *
              ∑ q ∈ Finset.range (p + 1), (t / ‖ξ‖ ^ 2) ^ q) by ring, hp_eq]
      _ ≤ C₁ p * W :=
          mul_le_mul_of_nonneg_left (hsingle (3 * p + 2) p (by omega) (by omega)) (hC₁ p).le
  have hc_sum {s : Finset ℕ} (g c : ℕ → ℝ) (z : ℂ) (hg : ∀ p ∈ s, |g p| ≤ c p * W)
      (hc_le : ∑ p ∈ s, c p ≤ C) : ‖∑ p ∈ s, (g p : ℂ) * z‖ ≤ C * W * ‖z‖ := by
    rw [← Finset.sum_mul, norm_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum hg)).trans ((Finset.sum_mul s c W).symm.trans_le
        (mul_le_mul_of_nonneg_right hc_le hW_nn))) (norm_nonneg z)
  rw [highFreqProfileC_eq_sum]
  exact ((norm_add_le _ _).trans (add_le_add
    (hc_sum _ _ _ hp0 (by linarith)) (hc_sum _ _ _ hp1 (by linarith)))).trans_eq (by ring)

/-- For every $k \in \mathbb{N}$, initial data $u_0, u_1 \in L^2(\mathbb{R}^n)$, and strict
positive time $t > 0$, the high-frequency asymptotic profile $C^k(t, \cdot)$ belongs to
$L^2(\mathbb{R}^n; \mathbb{C})$. -/
theorem memLp_highFreqProfileC_of_pos {n : ℕ} (k : ℕ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 < t) :
    MemLp (highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
      (⇑(bochnerPlancherelReal n u₁)) t) 2 volume := by
  obtain ⟨C, hC, hbd⟩ := norm_highFreqProfileC_le_double_sum n k
  let K : ℝ := C * ∑ d ∈ Finset.range (3 * k + 3), ∑ q ∈ Finset.range (k + 1),
    (t⁻¹) ^ d * ((d + q).factorial : ℝ)
  refine (((Lp.memLp (bochnerPlancherelReal n u₀)).norm.add
    (Lp.memLp (bochnerPlancherelReal n u₁)).norm).const_mul K).mono'
    (aestronglyMeasurable_highFreqProfileC k u₀ u₁ t) (.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ = 0
  · subst hξ; simp only [highFreqProfileC_eq_sum, highFreqTerm₀_zero_freq,
      highFreqTerm₁_zero_freq, mul_zero, add_zero, Complex.ofReal_zero, zero_mul,
      Finset.sum_const_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hC.le (Finset.sum_nonneg fun d _ ↦
      Finset.sum_nonneg fun q _ ↦ by positivity)) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  · refine (hbd _ _ ht.le hξ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun q _ ↦ ?_)
        hC.le) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    set s : ℝ := t / ‖ξ‖ ^ 2
    have hξ2 : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hξ)
    have hinv : (‖ξ‖ ^ (2 * d))⁻¹ = (t⁻¹) ^ d * s ^ d := by
      have h1 : (‖ξ‖ ^ 2)⁻¹ = t⁻¹ * s := by dsimp only [s]; field_simp [ht.ne', hξ2.ne']
      rw [pow_mul, ← inv_pow, h1, mul_pow]
    have hfac := rpow_mul_exp_neg_le_factorial (m := ((d + q : ℕ) : ℝ)) (Nat.cast_nonneg _)
      (show 0 ≤ s from div_nonneg ht.le hξ2.le)
    rw [Real.rpow_natCast, Nat.ceil_natCast] at hfac
    rw [hinv, show (t⁻¹) ^ d * s ^ d * s ^ q * Real.exp (-s) =
      (t⁻¹) ^ d * (s ^ (d + q) * Real.exp (-s)) by rw [pow_add]; ring]
    exact mul_le_mul_of_nonneg_left hfac (pow_nonneg (inv_nonneg.2 ht.le) d)

/-- At leading order $k = 0$, the high-frequency profile $C^0(t, \cdot)$ belongs to
$L^2(\mathbb{R}^n; \mathbb{C})$ for all $t \ge 0$ (including $t = 0$). -/
theorem memLp_highFreqProfileC_zero {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (highFreqProfileC 0 (⇑(bochnerPlancherelReal n u₀))
      (⇑(bochnerPlancherelReal n u₁)) t) 2 volume := by
  refine (Lp.memLp (bochnerPlancherelReal n u₀)).norm.mono'
    (aestronglyMeasurable_highFreqProfileC 0 u₀ u₁ t) (.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ = 0
  · subst hξ; simp [highFreqProfileC_zero_deg, highFreqProfileD_def]
  · rw [highFreqProfileC_zero_eq _ _ t hξ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg ht (sq_nonneg ‖ξ‖))))

/-- Bundled $L^2(\mathbb{R}^n; \mathbb{C})$ representative of the $k$-th high-frequency asymptotic
profile $C^k(t, \cdot)$, equal almost everywhere to `highFreqProfileC k` for $t > 0$ (and at
$t = 0$ when $k = 0$), and $0$ otherwise. -/
def highFreqProfileCLp {n : ℕ} (k : ℕ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  if ht : 0 < t then
    (memLp_highFreqProfileC_of_pos k u₀ u₁ ht).toLp
      (highFreqProfileC k (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t)
  else if hk : t = 0 ∧ k = 0 then
    (memLp_highFreqProfileC_zero u₀ u₁ hk.1.ge).toLp
      (highFreqProfileC 0 (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t)
  else 0

/-- Definitional unfolding of `highFreqProfileCLp`. -/
theorem highFreqProfileCLp_def {n : ℕ} (k : ℕ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    highFreqProfileCLp k u₀ u₁ t =
      if ht : 0 < t then
        (memLp_highFreqProfileC_of_pos k u₀ u₁ ht).toLp
          (highFreqProfileC k (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t)
      else if hk : t = 0 ∧ k = 0 then
        (memLp_highFreqProfileC_zero u₀ u₁ hk.1.ge).toLp
          (highFreqProfileC 0 (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t)
      else 0 := by rfl

/-- Almost-everywhere agreement of `highFreqProfileCLp` with `highFreqProfileC` for $t > 0$. -/
theorem coeFn_highFreqProfileCLp_of_pos {n : ℕ} (k : ℕ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 < t) :
    (⇑(highFreqProfileCLp k u₀ u₁ t) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      highFreqProfileC k (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t := by
  rw [highFreqProfileCLp_def]; split_ifs
  exact (memLp_highFreqProfileC_of_pos k u₀ u₁ ht).coeFn_toLp

/-- Almost-everywhere evaluation of the leading high-frequency profile `highFreqProfileCLp 0` as
$\xi \mapsto e^{-t/\|\xi\|^2} \widehat{u_0}(\xi)$ for $n \ge 1$ and $t \ge 0$. -/
theorem coeFn_highFreqProfileCLp_zero {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    (⇑(highFreqProfileCLp 0 u₀ u₁ t) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (Real.exp (-(t / ‖ξ‖ ^ 2)) : ℂ) * (bochnerPlancherelReal n u₀) ξ := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin n))
      (by simp only [finrank_euclideanSpace, Fintype.card_fin]; exact hn)
  have hae_ne : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  have hae_C0 : (⇑(highFreqProfileCLp 0 u₀ u₁ t) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      highFreqProfileC 0 (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [highFreqProfileCLp_def]; split_ifs with h0 h0k
      · exact absurd h0 (lt_irrefl 0)
      · exact (memLp_highFreqProfileC_zero u₀ u₁ le_rfl).coeFn_toLp
      · exact absurd ⟨rfl, rfl⟩ h0k
    · exact coeFn_highFreqProfileCLp_of_pos 0 u₀ u₁ ht_pos
  filter_upwards [hae_C0, hae_ne] with ξ h1 hξ
  rw [h1, highFreqProfileC_zero_eq _ _ t hξ]

end BundledProfile

/-! ### 2. High-Frequency Asymptotic Expansion on $\{\|\xi\| \ge \sqrt{2}\}$ -/

section HighFreqExpansion

private lemma highFreq_geom_props {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt 2 ≤ ‖ξ‖) :
    1 ≤ ‖ξ‖ ∧ ξ ≠ 0 ∧ 4 ≤ ‖ξ‖ ^ 4 ∧ 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8 ∧
      1 ≤ Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) ∧
      ‖ξ‖ ^ 4 / Real.sqrt 2 ≤ Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) := by
  have h1 : 1 ≤ ‖ξ‖ := (Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 2)).trans hξ
  have hr2 : 2 ≤ ‖ξ‖ ^ 2 :=
    (Real.sq_sqrt zero_le_two).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg 2) hξ 2)
  have hr4 : 4 ≤ ‖ξ‖ ^ 4 := by
    nlinarith [sq_nonneg (‖ξ‖ ^ 2), show (‖ξ‖ ^ 2) ^ 2 = ‖ξ‖ ^ 4 by ring]
  have hr6 : 8 ≤ ‖ξ‖ ^ 6 := by nlinarith [sq_nonneg (‖ξ‖ ^ 2),
    show (‖ξ‖ ^ 2) ^ 3 = ‖ξ‖ ^ 6 by ring, pow_le_pow_left₀ zero_le_two hr2 3]
  have hdiscr : 8 ≤ ‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2 := by
    nlinarith [show ‖ξ‖ ^ 8 = ‖ξ‖ ^ 2 * ‖ξ‖ ^ 6 by ring]
  refine ⟨h1, norm_pos_iff.1 (by linarith), hr4, by linarith, Real.one_le_sqrt.2 (by linarith), ?_⟩
  rw [div_le_iff₀ (Real.sqrt_pos.2 zero_lt_two),
    ← Real.sqrt_sq (pow_nonneg (norm_nonneg ξ) 4), ← Real.sqrt_mul (by linarith)]
  exact Real.sqrt_le_sqrt (by nlinarith [show (‖ξ‖ ^ 4) ^ 2 = ‖ξ‖ ^ 8 by ring,
    show ‖ξ‖ ^ 8 = ‖ξ‖ ^ 2 * ‖ξ‖ ^ 6 by ring])

private lemma exp_neg_two_mul_le_one_add_rpow {m : ℝ} (hm : 0 ≤ m) :
    ∃ C > 0, ∀ t ≥ (0 : ℝ), Real.exp (-2 * t) ≤ C * (1 + t) ^ (-m) := by
  set C : ℝ := Real.exp 1 * ((Nat.ceil m).factorial : ℝ)
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have h1t : 0 < 1 + t := by linarith
  have hexp : Real.exp (-2 * t) ≤ Real.exp 1 * Real.exp (-(1 + t)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hmul : (1 + t) ^ m * Real.exp (-2 * t) ≤ C :=
    ((mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg h1t.le m)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_le_factorial hm h1t.le) (Real.exp_pos 1).le)
  calc Real.exp (-2 * t) = ((1 + t) ^ m * Real.exp (-2 * t)) * (1 + t) ^ (-m) := by
        rw [mul_right_comm, ← Real.rpow_add h1t, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ C * (1 + t) ^ (-m) := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg h1t.le _)

private lemma highFreq_rem_term_le (n d₀ d N : ℕ) {q m : ℝ} (hm : 0 ≤ m)
    (hd : d₀ ≤ d) (hmeq : q + (d₀ : ℝ) = m) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ {ξ : EuclideanSpace ℝ (Fin n)}, 1 ≤ ‖ξ‖ →
      (‖ξ‖ ^ d)⁻¹ * Real.exp (-(t / ‖ξ‖ ^ 2)) * (∑ p ∈ Finset.range N, (t / ‖ξ‖ ^ 2) ^ p) ≤
        C * (1 + t) ^ (-m / 2) * Real.sqrt (1 + ‖ξ‖ ^ (2 * q)) := by
  let Cs : ℝ := 1 + ∑ p ∈ Finset.range N, (2 : ℝ) ^ p * (p.factorial : ℝ)
  have hCs : 0 < Cs := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun p _ ↦ by positivity)
  obtain ⟨Cr, hCr, hrpow⟩ := rpow_neg_mul_exp_neg_div_sq_le n (m := m) (c := 1 / 2) hm (by norm_num)
  refine ⟨Cs * Cr, mul_pos hCs hCr, fun {t} ht {ξ} h1 ↦ ?_⟩
  have hr_pos : 0 < ‖ξ‖ := zero_lt_one.trans_le h1
  set s : ℝ := t / ‖ξ‖ ^ 2
  have hs : 0 ≤ s := div_nonneg ht (sq_nonneg ‖ξ‖)
  have hsum : Real.exp (-s) * ∑ p ∈ Finset.range N, s ^ p ≤ Cs * Real.exp (-(1 / 2 : ℝ) * s) := by
    have hterm : ∀ p ∈ Finset.range N,
        s ^ p * Real.exp (-(s / 2)) ≤ (2 : ℝ) ^ p * (p.factorial : ℝ) := fun p _ ↦ by
      have hfac := rpow_mul_exp_neg_le_factorial (m := (p : ℝ)) (Nat.cast_nonneg _)
        (div_nonneg hs zero_le_two)
      rw [Real.rpow_natCast, Nat.ceil_natCast] at hfac
      exact (by rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ two_ne_zero] :
        s ^ p * Real.exp (-(s / 2)) = (2 : ℝ) ^ p * ((s / 2) ^ p * Real.exp (-(s / 2)))).trans_le
        (mul_le_mul_of_nonneg_left hfac (by positivity))
    calc Real.exp (-s) * ∑ p ∈ Finset.range N, s ^ p
        = Real.exp (-(1 / 2 : ℝ) * s) * ∑ p ∈ Finset.range N, s ^ p * Real.exp (-(s / 2)) := by
          rw [show Real.exp (-s) = Real.exp (-(1 / 2 : ℝ) * s) * Real.exp (-(s / 2)) by
            rw [← Real.exp_add]; congr 1; ring, mul_assoc, Finset.mul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ ≤ Real.exp (-(1 / 2 : ℝ) * s) * ∑ p ∈ Finset.range N, (2 : ℝ) ^ p * (p.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Real.exp_pos _).le
      _ ≤ Cs * Real.exp (-(1 / 2 : ℝ) * s) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le
  have hinv_deg : (‖ξ‖ ^ d)⁻¹ ≤ (‖ξ‖ ^ d₀)⁻¹ :=
    inv_anti₀ (pow_pos hr_pos d₀) (pow_le_pow_right₀ h1 hd)
  have hsqrt : ‖ξ‖ ^ q ≤ Real.sqrt (1 + ‖ξ‖ ^ (2 * q)) := by
    rw [Real.le_sqrt (Real.rpow_nonneg hr_pos.le q)
      (add_nonneg zero_le_one (Real.rpow_nonneg hr_pos.le (2 * q))),
      ← Real.rpow_natCast (‖ξ‖ ^ q) 2, ← Real.rpow_mul hr_pos.le,
      show q * ((2 : ℕ) : ℝ) = 2 * q by push_cast; ring]
    linarith
  have hsob_w : (‖ξ‖ ^ d₀)⁻¹ ≤ ‖ξ‖ ^ (-m) * Real.sqrt (1 + ‖ξ‖ ^ (2 * q)) := by
    rw [← Real.rpow_natCast ‖ξ‖ d₀, ← Real.rpow_neg hr_pos.le,
      show -(d₀ : ℝ) = -m + q by linarith, Real.rpow_add hr_pos]
    exact mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hr_pos.le _)
  calc (‖ξ‖ ^ d)⁻¹ * Real.exp (-s) * ∑ p ∈ Finset.range N, s ^ p
      = (‖ξ‖ ^ d)⁻¹ * (Real.exp (-s) * ∑ p ∈ Finset.range N, s ^ p) := by ring
    _ ≤ (‖ξ‖ ^ d₀)⁻¹ * (Cs * Real.exp (-(1 / 2 : ℝ) * s)) :=
        mul_le_mul hinv_deg hsum (by positivity) (inv_nonneg.2 (pow_nonneg hr_pos.le _))
    _ ≤ (‖ξ‖ ^ (-m) * Real.sqrt (1 + ‖ξ‖ ^ (2 * q))) *
          (Cs * Real.exp (-(1 / 2 : ℝ) * t / ‖ξ‖ ^ 2)) := by
        dsimp only [s]; rw [show -(1 / 2 : ℝ) * (t / ‖ξ‖ ^ 2) = -(1 / 2 : ℝ) * t / ‖ξ‖ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hsob_w (by positivity)
    _ = Cs * (‖ξ‖ ^ (-m) * Real.exp (-(1 / 2 : ℝ) * t / ‖ξ‖ ^ 2)) *
          Real.sqrt (1 + ‖ξ‖ ^ (2 * q)) := by ring
    _ ≤ (Cs * Cr) * (1 + t) ^ (-m / 2) * Real.sqrt (1 + ‖ξ‖ ^ (2 * q)) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrpow t ht ξ h1) hCs.le)
          (Real.sqrt_nonneg _)).trans_eq (by ring)

private lemma abs_highFreqRem₀_le (n : ℕ) {l : ℝ} (hl : 0 ≤ l) (k : ℕ) :
    ∃ K₀ > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ {ξ : EuclideanSpace ℝ (Fin n)}, Real.sqrt 2 ≤ ‖ξ‖ →
      |(waveKernel₀ t ξ - ∑ p ∈ Finset.range (k / 2 + 1), highFreqTerm₀ p t ξ) +
          (‖ξ‖ ^ 4 / 2) *
            (waveKernel₁ t ξ - ∑ p ∈ Finset.range (k / 2 + 1), highFreqTerm₁ p t ξ)| ≤
        K₀ * (1 + t) ^ (-(l + 3 * (k : ℝ) + 4) / 2) *
          Real.sqrt (1 + ‖ξ‖ ^ (2 * (l + 1))) := by
  let j₀ : ℕ := k / 2; let m : ℝ := l + 3 * (k : ℝ) + 4
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  obtain ⟨C₀, hC₀, hbd₀⟩ := abs_waveKernel₀_sub_sum_highFreqTerm₀_le (n := n) j₀
  obtain ⟨C₁, hC₁, hbd₁⟩ := abs_waveKernel₁_sub_sum_highFreqTerm₁_le (n := n) j₀
  obtain ⟨Ct, hCt, hterm⟩ := highFreq_rem_term_le n (3 * k + 3) (6 * (j₀ + 1)) (j₀ + 2)
    (q := l + 1) hm (by dsimp only [j₀]; omega) (by dsimp only [m]; push_cast; ring)
  obtain ⟨Ce, hCe, hexp⟩ := exp_neg_two_mul_le_one_add_rpow (m := m / 2) (by positivity)
  refine ⟨(C₀ + C₁ / 2) * Ct + (3 / 2) * Ce, by positivity, fun {t} ht {ξ} hξ ↦ ?_⟩
  obtain ⟨h1, hξ0, hr4, _, _, hsqrt_lo⟩ := highFreq_geom_props hξ
  have hr4_ne : ‖ξ‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_pos_iff.2 hξ0).ne'
  have hroot₂ : Real.exp (dampedCharRoot₂ ξ * t) ≤ Real.exp (-2 * t) :=
    Real.exp_le_exp.2 (by nlinarith [dampedCharRoot₂_le_neg_half_mul_pow_four ξ])
  have hpos_sq : 0 < Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) :=
    lt_of_lt_of_le (by positivity : 0 < ‖ξ‖ ^ 4 / Real.sqrt 2) hsqrt_lo
  have hrat : (‖ξ‖ ^ 4 / 2) * (Real.exp (dampedCharRoot₂ ξ * t) /
      Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)) ≤ Real.exp (-2 * t) := by
    have h1' : (‖ξ‖ ^ 4 / 2) / Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) ≤ 1 := by
      rw [div_le_one hpos_sq]
      exact (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 zero_lt_two)
        (Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩)).trans hsqrt_lo
    exact ((by ring : (‖ξ‖ ^ 4 / 2) * (Real.exp (dampedCharRoot₂ ξ * t) /
      Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)) =
      ((‖ξ‖ ^ 4 / 2) / Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)) *
        Real.exp (dampedCharRoot₂ ξ * t)).trans_le
      (mul_le_mul h1' hroot₂ (Real.exp_pos _).le zero_le_one)).trans_eq (one_mul _)
  have hp1 : |(‖ξ‖ ^ 4 / 2) * (waveKernel₁ t ξ - ∑ p ∈ Finset.range (j₀ + 1), highFreqTerm₁ p t ξ)|
      ≤ (C₁ / 2) * ((‖ξ‖ ^ (6 * (j₀ + 1)))⁻¹ * Real.exp (-(t / ‖ξ‖ ^ 2)) *
          ∑ p ∈ Finset.range (j₀ + 2), (t / ‖ξ‖ ^ 2) ^ p) + Real.exp (-2 * t) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ ‖ξ‖ ^ 4 / 2 by positivity)]
    have hc : (‖ξ‖ ^ 4 / 2) * (C₁ / ‖ξ‖ ^ 4) = C₁ / 2 := by field_simp [hr4_ne]
    refine ((mul_le_mul_of_nonneg_left (hbd₁ ht hξ) (by positivity)).trans_eq ?_).trans
      (add_le_add le_rfl hrat)
    rw [mul_add, show (‖ξ‖ ^ 4 / 2) * ((C₁ / ‖ξ‖ ^ 4) * Real.exp (-(t / ‖ξ‖ ^ 2)) *
        (‖ξ‖ ^ (6 * (j₀ + 1)))⁻¹ * ∑ p ∈ Finset.range (j₀ + 2), (t / ‖ξ‖ ^ 2) ^ p) =
        ((‖ξ‖ ^ 4 / 2) * (C₁ / ‖ξ‖ ^ 4)) * ((‖ξ‖ ^ (6 * (j₀ + 1)))⁻¹ *
          Real.exp (-(t / ‖ξ‖ ^ 2)) * ∑ p ∈ Finset.range (j₀ + 2), (t / ‖ξ‖ ^ 2) ^ p) by ring, hc]
  have htail : Real.exp (-2 * t) ≤
      Ce * (1 + t) ^ (-m / 2) * Real.sqrt (1 + ‖ξ‖ ^ (2 * (l + 1))) := by
    have h1' := hexp t ht; rw [show -(m / 2) = -m / 2 by ring] at h1'
    exact h1'.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_sqrt.2 (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg ξ) _))))
  have hp0 : |waveKernel₀ t ξ - ∑ p ∈ Finset.range (j₀ + 1), highFreqTerm₀ p t ξ| ≤
      C₀ * ((‖ξ‖ ^ (6 * (j₀ + 1)))⁻¹ * Real.exp (-(t / ‖ξ‖ ^ 2)) *
        ∑ p ∈ Finset.range (j₀ + 2), (t / ‖ξ‖ ^ 2) ^ p) + (1 / 2) * Real.exp (-2 * t) := by
    linarith [hbd₀ ht hξ, hroot₂]
  change _ ≤ _ * (1 + t) ^ (-m / 2) * _
  refine (abs_add_le _ _).trans ?_
  have hmain := mul_le_mul_of_nonneg_left (hterm ht h1) (by positivity : 0 ≤ C₀ + C₁ / 2)
  linarith [hp0, hp1, hmain, htail]

private lemma abs_highFreqRem₁_le (n : ℕ) {l : ℝ} (hl : 0 ≤ l) (k : ℕ) :
    ∃ K₁ > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ {ξ : EuclideanSpace ℝ (Fin n)}, Real.sqrt 2 ≤ ‖ξ‖ →
      |waveKernel₁ t ξ - ∑ p ∈ Finset.range ((k + 1) / 2), highFreqTerm₁ p t ξ| ≤
        K₁ * (1 + t) ^ (-(l + 3 * (k : ℝ) + 4) / 2) * Real.sqrt (1 + ‖ξ‖ ^ (2 * l)) := by
  let m : ℝ := l + 3 * (k : ℝ) + 4
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨Ct, hCt, hterm⟩ := highFreq_rem_term_le n 4 4 1 (q := l) hm le_rfl
      (by dsimp only [m]; push_cast; ring)
    refine ⟨Real.sqrt 2 * Ct, by positivity, fun {t} ht {ξ} hξ ↦ ?_⟩
    obtain ⟨h1, hξ0, _, hgt, _, hsqrt_lo⟩ := highFreq_geom_props hξ
    simp only [Nat.zero_add, Nat.reduceDiv, Finset.range_zero, Finset.sum_empty, sub_zero]
    rw [abs_of_nonneg (waveKernel₁_nonneg_of_gt ht hgt)]
    have hd1 := mul_le_mul_of_nonneg_right (dampedCharRoot₁_le_neg_inv_sq hξ0 hgt.le) ht
    have hexp1 : Real.exp (dampedCharRoot₁ ξ * t) ≤ Real.exp (-(t / ‖ξ‖ ^ 2)) :=
      Real.exp_le_exp.2 (by rw [neg_mul, inv_mul_eq_div] at hd1; exact hd1)
    have hr4_ne : ‖ξ‖ ^ 4 ≠ 0 := (pow_pos (zero_lt_one.trans_le h1) 4).ne'
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
    have hk1 : waveKernel₁ t ξ ≤ Real.sqrt 2 * ((‖ξ‖ ^ 4)⁻¹ * Real.exp (-(t / ‖ξ‖ ^ 2)) *
        ∑ p ∈ Finset.range 1, (t / ‖ξ‖ ^ 2) ^ p) := by
      rw [Finset.sum_range_one, pow_zero, mul_one]
      exact (waveKernel₁_le_exp_root₁_div_sqrt_of_gt t hgt).trans
        ((div_le_div₀ (Real.exp_pos _).le hexp1 (by positivity) hsqrt_lo).trans_eq
          (by field_simp [hsq2_ne, hr4_ne]))
    refine (hk1.trans (mul_le_mul_of_nonneg_left (hterm ht h1)
      (Real.sqrt_nonneg 2))).trans_eq ?_
    dsimp only [m]; ring
  · let j₁ : ℕ := (k - 1) / 2
    have hj₁_eq : (k + 1) / 2 = j₁ + 1 := by dsimp only [j₁]; omega
    obtain ⟨C₁, hC₁, hbd₁⟩ := abs_waveKernel₁_sub_sum_highFreqTerm₁_le (n := n) j₁
    obtain ⟨Ct, hCt, hterm⟩ := highFreq_rem_term_le n (3 * k + 4) (4 + 6 * (j₁ + 1)) (j₁ + 2)
      (q := l) hm (by dsimp only [j₁]; omega) (by dsimp only [m]; push_cast; ring)
    obtain ⟨Ce, hCe, hexp⟩ := exp_neg_two_mul_le_one_add_rpow (m := m / 2) (by positivity)
    refine ⟨C₁ * Ct + Ce, by positivity, fun {t} ht {ξ} hξ ↦ ?_⟩
    obtain ⟨h1, _, hr4, _, hsqrt1, _⟩ := highFreq_geom_props hξ
    rw [hj₁_eq]
    have hmain : (C₁ / ‖ξ‖ ^ 4) * Real.exp (-(t / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * (j₁ + 1)))⁻¹ *
        ∑ p ∈ Finset.range (j₁ + 2), (t / ‖ξ‖ ^ 2) ^ p ≤
        C₁ * Ct * (1 + t) ^ (-m / 2) * Real.sqrt (1 + ‖ξ‖ ^ (2 * l)) := by
      rw [show (C₁ / ‖ξ‖ ^ 4) * Real.exp (-(t / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * (j₁ + 1)))⁻¹ *
          ∑ p ∈ Finset.range (j₁ + 2), (t / ‖ξ‖ ^ 2) ^ p =
        C₁ * ((‖ξ‖ ^ (4 + 6 * (j₁ + 1)))⁻¹ * Real.exp (-(t / ‖ξ‖ ^ 2)) *
          ∑ p ∈ Finset.range (j₁ + 2), (t / ‖ξ‖ ^ 2) ^ p) by
        rw [div_eq_mul_inv, pow_add, mul_inv]; ring]
      exact (mul_le_mul_of_nonneg_left (hterm ht h1) hC₁.le).trans_eq (by ring)
    have htail : Real.exp (dampedCharRoot₂ ξ * t) / Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) ≤
        Ce * (1 + t) ^ (-m / 2) * Real.sqrt (1 + ‖ξ‖ ^ (2 * l)) := by
      have hroot₂ : Real.exp (dampedCharRoot₂ ξ * t) ≤ Real.exp (-2 * t) :=
        Real.exp_le_exp.2 (by nlinarith [dampedCharRoot₂_le_neg_half_mul_pow_four ξ])
      have h1' := ((div_le_div₀ (Real.exp_pos _).le hroot₂ zero_lt_one hsqrt1).trans_eq
        (div_one _)).trans (hexp t ht)
      rw [show -(m / 2) = -m / 2 by ring] at h1'
      exact h1'.trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_sqrt.2 (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg ξ) _))))
    change _ ≤ _ * (1 + t) ^ (-m / 2) * _
    linarith [hbd₁ ht hξ, hmain, htail]

/-- High-frequency $L^2(\{\|\xi\| \ge \sqrt{2}\})$ asymptotic expansion of arbitrary order $k$
for genuine mild solutions of $u_{tt} - \Delta u + \Delta^2 u_t = 0$ with initial data
$(u_0, u_1) \in H^{l+1}(\mathbb{R}^n) \times H^l(\mathbb{R}^n)$ ($l \ge 0$), establishing decay
rate $(1 + t)^{-(l + 3k + 4)/2}$ for all $t \ge 0$. -/
theorem l2_highFreq_mildSol_sub_highFreqProfileC_le (n : ℕ) {l : ℝ} (hl : 0 ≤ l) (k : ℕ) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
      IsDampedWaveSolution n u₀ u₁ u → ∀ t ≥ 0,
      IntegrableOn (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) {ξ | Real.sqrt 2 ≤ ‖ξ‖} volume ∧
      Real.sqrt (∫ ξ in {ξ | Real.sqrt 2 ≤ ‖ξ‖}, ‖(bochnerPlancherelReal n (u t)) ξ -
        highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
        C * (sobolevNorm n (l + 1) u₀ + sobolevNorm n l u₁) *
          (1 + t) ^ (-(l + 3 * (k : ℝ) + 4) / 2) := by
  let E := EuclideanSpace ℝ (Fin n); let S : Set E := {ξ | Real.sqrt 2 ≤ ‖ξ‖}
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  obtain ⟨K₀, hK₀, hrem₀⟩ := abs_highFreqRem₀_le n hl k
  obtain ⟨K₁, hK₁, hrem₁⟩ := abs_highFreqRem₁_le n hl k
  let K : ℝ := max K₀ K₁; have hK_pos : 0 < K := lt_max_of_lt_left hK₀
  refine ⟨Real.sqrt 2 * K, by positivity, fun u₀ u₁ u hu₀ hu₁ hu t ht ↦ ?_⟩
  have hae := bochnerPlancherelReal_ae_of_isDampedWaveSolution
    ((sobolevNorm_mono zero_le_one (by linarith) hu₀).1) hu ht
  let u₀hat : E → ℂ := ⇑(bochnerPlancherelReal n u₀)
  let u₁hat : E → ℂ := ⇑(bochnerPlancherelReal n u₁)
  let δ : ℝ := (1 + t) ^ (-(l + 3 * (k : ℝ) + 4) / 2)
  have hδ_nn : 0 ≤ δ := Real.rpow_nonneg (by linarith) _
  let w₀ : E → ℝ := fun ξ ↦ Real.sqrt (1 + ‖ξ‖ ^ (2 * (l + 1))) * ‖u₀hat ξ‖
  let w₁ : E → ℝ := fun ξ ↦ Real.sqrt (1 + ‖ξ‖ ^ (2 * l)) * ‖u₁hat ξ‖
  have hw₀_sq : (fun ξ ↦ w₀ ξ ^ 2) = fun ξ ↦ (1 + ‖ξ‖ ^ (2 * (l + 1))) * ‖u₀hat ξ‖ ^ 2 := by
    ext ξ; dsimp only [w₀]
    rw [mul_pow, Real.sq_sqrt (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg ξ) _))]
  have hw₁_sq : (fun ξ ↦ w₁ ξ ^ 2) = fun ξ ↦ (1 + ‖ξ‖ ^ (2 * l)) * ‖u₁hat ξ‖ ^ 2 := by
    ext ξ; dsimp only [w₁]
    rw [mul_pow, Real.sq_sqrt (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg ξ) _))]
  have hpt : ∀ ξ ∈ S,
      ‖waveFourierSol u₀hat u₁hat t ξ - highFreqProfileC k u₀hat u₁hat t ξ‖ ≤
        (K * δ) * (w₀ ξ + w₁ ξ) := fun ξ hξ ↦ by
    have hdiff : waveFourierSol u₀hat u₁hat t ξ - highFreqProfileC k u₀hat u₁hat t ξ =
        (((waveKernel₀ t ξ - ∑ p ∈ Finset.range (k / 2 + 1), highFreqTerm₀ p t ξ) +
          (‖ξ‖ ^ 4 / 2) * (waveKernel₁ t ξ -
            ∑ p ∈ Finset.range (k / 2 + 1), highFreqTerm₁ p t ξ) : ℝ) : ℂ) * u₀hat ξ +
        ((waveKernel₁ t ξ -
          ∑ p ∈ Finset.range ((k + 1) / 2), highFreqTerm₁ p t ξ : ℝ) : ℂ) * u₁hat ξ := by
      rw [waveFourierSol_eq_add, highFreqProfileC_eq_sum, ← Finset.sum_mul, ← Finset.sum_mul,
        ← Complex.ofReal_sum, ← Complex.ofReal_sum, add_sub_add_comm, ← sub_mul, ← sub_mul,
        ← Complex.ofReal_sub, ← Complex.ofReal_sub]
      congr 1; congr 1; apply congrArg ((↑) : ℝ → ℂ)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hA := (hrem₀ ht hξ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K₀ K₁) hδ_nn) (Real.sqrt_nonneg _))
    have hB := (hrem₁ ht hξ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right K₀ K₁) hδ_nn) (Real.sqrt_nonneg _))
    rw [hdiff]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]; dsimp only [w₀, w₁]
    linarith [mul_le_mul_of_nonneg_right hA (norm_nonneg (u₀hat ξ)),
      mul_le_mul_of_nonneg_right hB (norm_nonneg (u₁hat ξ))]
  obtain ⟨hint, hbd⟩ := l2_set_bound_of_ae_two_weights hS
    ((Lp.aestronglyMeasurable (bochnerPlancherelReal n (u t))).sub
      (aestronglyMeasurable_highFreqProfileC k u₀ u₁ t))
    (ae_restrict_of_ae (hae.mono fun ξ hξ ↦ by rw [Pi.sub_apply, hξ]))
    (by rw [hw₀_sq]; exact (memSobolevPaper_def n (l + 1) u₀).1 hu₀)
    (by rw [hw₁_sq]; exact (memSobolevPaper_def n l u₁).1 hu₁) (by positivity) hpt
  refine ⟨hint, hbd.trans_eq ?_⟩
  rw [hw₀_sq, hw₁_sq, ← sobolevNorm_def n (l + 1) u₀, ← sobolevNorm_def n l u₁]; ring

/-- Leading-order high-frequency $L^2(\{\|\xi\| \ge \sqrt{2}\})$ approximation for energy mild
solutions with initial data $(u_0, u_1) \in H^1(\mathbb{R}^n) \times L^2(\mathbb{R}^n)$,
pulling out the regularity-loss profile $e^{-t/\|\xi\|^2} \widehat{u_0}(\xi)$ with remainder
decay $(1 + t)^{-2}$ for all $t \ge 0$. -/
theorem l2_highFreq_mildSol_sub_exp_zero_le (n : ℕ) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemSobolevPaper n 1 u₀ → IsDampedWaveSolution n u₀ u₁ u → ∀ t ≥ 0,
      IntegrableOn (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        (Real.exp (-(t / ‖ξ‖ ^ 2)) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2)
        {ξ | Real.sqrt 2 ≤ ‖ξ‖} volume ∧
      Real.sqrt (∫ ξ in {ξ | Real.sqrt 2 ≤ ‖ξ‖}, ‖(bochnerPlancherelReal n (u t)) ξ -
        (Real.exp (-(t / ‖ξ‖ ^ 2)) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2) ≤
        C * (sobolevNorm n 1 u₀ + ‖u₁‖) * (1 + t) ^ (-2 : ℝ) := by
  obtain ⟨C₀, hC₀, hthm⟩ := l2_highFreq_mildSol_sub_highFreqProfileC_le n (l := 0) le_rfl 0
  refine ⟨C₀ * Real.sqrt 2, by positivity, fun u₀ u₁ u hu₀ hu t ht ↦ ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | Real.sqrt 2 ≤ ‖ξ‖}
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  obtain ⟨hint, hbd⟩ := hthm u₀ u₁ u (by simpa only [zero_add] using hu₀)
    ((memSobolevPaper_zero_iff n u₁).2 trivial) hu t ht
  have heq : EqOn
      (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ - highFreqProfileC 0
        (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2)
      (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        (Real.exp (-(t / ‖ξ‖ ^ 2)) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2) S :=
    fun ξ hξ ↦ by dsimp only; rw [highFreqProfileC_zero_eq _ _ t (highFreq_geom_props hξ).2.1]
  refine ⟨(integrableOn_congr_fun heq hS).1 hint, ?_⟩
  rw [← setIntegral_congr_fun hS heq]
  rw [zero_add, sobolevNorm_zero_order,
    show (-(0 + 3 * ((0 : ℕ) : ℝ) + 4) / 2 : ℝ) = -2 by norm_num] at hbd
  refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _))
  have hs : sobolevNorm n 1 u₀ ≤ Real.sqrt 2 * sobolevNorm n 1 u₀ :=
    le_mul_of_one_le_left (sobolevNorm_nonneg n 1 u₀) (Real.le_sqrt_of_sq_le (by norm_num))
  linarith [mul_le_mul_of_nonneg_left hs hC₀.le]

end HighFreqExpansion

/-! ### 3. Pairwise Distinctness of High-Frequency Asymptotic Profiles -/

section ProfileDistinctness

private lemma bochnerPlancherelReal_gaussianLp_ae (n : ℕ) :
    (⇑(bochnerPlancherelReal n (gaussianLp n)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2) := by
  have hg_int : Integrable (⇑(gaussianLp n)) volume :=
    ((memL1Weighted_gaussian n 0).integrable le_rfl).congr (coeFn_gaussianLp n).symm
  have hcongr : (fun x ↦ ((gaussianLp n) x : ℂ)) =ᵐ[volume]
      fun x ↦ (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ) :=
    (coeFn_gaussianLp n).mono fun x hx ↦ by dsimp only; rw [hx]
  refine (coeFn_bochnerPlancherelReal_of_integrable hg_int).trans (.of_forall fun ξ ↦ ?_)
  rw [bochnerFourier_eq_smul_fourier, Real.fourier_congr_ae hcongr,
    ← bochnerFourier_eq_smul_fourier, bochnerFourier_gaussian]

private lemma pow_mul_inv_pow_eq {r : ℝ} (hr : r ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    r ^ b * (r ^ a)⁻¹ = r ^ (b - a) := by
  conv_lhs => rw [← Nat.sub_add_cancel hab, pow_add, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero a hr), mul_one]

private lemma exists_ball_zero_sum_leading_ne_zero (n : ℕ) {m j : ℕ} (hjm : j ≤ m) (d₀ : ℕ)
    (c : ℕ → ℕ → ℝ) :
    ∃ r > (0 : ℝ), ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ξ ≠ 0 →
      ∑ i ∈ Finset.Ico j (m + 1), Real.exp (-(1 / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * i + d₀))⁻¹ *
        ((i.factorial : ℝ)⁻¹ * (-(1 / ‖ξ‖ ^ 2)) ^ i +
          ∑ p ∈ Finset.range i, c i p * (1 / ‖ξ‖ ^ 2) ^ p) ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let G : E → ℝ := fun ξ ↦ ∑ i ∈ Finset.Ico j (m + 1),
    ((i.factorial : ℝ)⁻¹ * (-1 : ℝ) ^ i * ‖ξ‖ ^ (8 * m - 8 * i) +
      ∑ p ∈ Finset.range i, c i p * ‖ξ‖ ^ (8 * m - (6 * i + 2 * p)))
  have hG_cont : Continuous G := continuous_finsetSum _ fun i _ ↦
    ((continuous_const.mul (continuous_norm.pow _)).add
      (continuous_finsetSum _ fun p _ ↦ continuous_const.mul (continuous_norm.pow _)))
  have hG0 : G 0 ≠ 0 := by
    have hsplit : Finset.Ico j (m + 1) = insert m (Finset.Ico j m) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    dsimp only [G]
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), norm_zero,
      Nat.sub_self, pow_zero, mul_one,
      Finset.sum_eq_zero fun p hp ↦ by
        rw [zero_pow (by have := Finset.mem_range.1 hp; omega), mul_zero],
      add_zero, Finset.sum_eq_zero fun i hi ↦ by
        have hi_lt := (Finset.mem_Ico.1 hi).2
        rw [zero_pow (by omega), mul_zero, zero_add, Finset.sum_eq_zero fun p hp ↦ by
          rw [zero_pow (by have := Finset.mem_range.1 hp; omega), mul_zero]],
      add_zero]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)))
      (pow_ne_zero m (by norm_num))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.1
    (hG_cont.continuousAt.eventually_ne hG0)
  refine ⟨r, hr_pos, fun ξ hξ_mem hξ_ne hsum0 ↦ hr_ball ξ hξ_mem ?_⟩
  have hr0 : ‖ξ‖ ≠ 0 := (norm_pos_iff.2 hξ_ne).ne'
  have hscale : ‖ξ‖ ^ (8 * m + d₀) * (∑ i ∈ Finset.Ico j (m + 1),
      Real.exp (-(1 / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * i + d₀))⁻¹ *
        ((i.factorial : ℝ)⁻¹ * (-(1 / ‖ξ‖ ^ 2)) ^ i +
          ∑ p ∈ Finset.range i, c i p * (1 / ‖ξ‖ ^ 2) ^ p)) =
      Real.exp (-(1 / ‖ξ‖ ^ 2)) * G ξ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hi).2
    have hlead : ‖ξ‖ ^ (8 * m + d₀) * ((‖ξ‖ ^ (6 * i + d₀))⁻¹ * (-(1 / ‖ξ‖ ^ 2)) ^ i) =
        (-1 : ℝ) ^ i * ‖ξ‖ ^ (8 * m - 8 * i) := by
      have h1 : (-(1 / ‖ξ‖ ^ 2)) ^ i = (-1 : ℝ) ^ i * (‖ξ‖ ^ (2 * i))⁻¹ := by
        rw [one_div, neg_eq_neg_one_mul, mul_pow, inv_pow, ← pow_mul]
      have h2 : (‖ξ‖ ^ (6 * i + d₀))⁻¹ * (‖ξ‖ ^ (2 * i))⁻¹ = (‖ξ‖ ^ (8 * i + d₀))⁻¹ := by
        rw [← mul_inv, ← pow_add, show 6 * i + d₀ + 2 * i = 8 * i + d₀ by omega]
      calc ‖ξ‖ ^ (8 * m + d₀) * ((‖ξ‖ ^ (6 * i + d₀))⁻¹ * (-(1 / ‖ξ‖ ^ 2)) ^ i)
          = (-1 : ℝ) ^ i * (‖ξ‖ ^ (8 * m + d₀) *
              ((‖ξ‖ ^ (6 * i + d₀))⁻¹ * (‖ξ‖ ^ (2 * i))⁻¹)) := by rw [h1]; ring
        _ = (-1 : ℝ) ^ i * ‖ξ‖ ^ (8 * m - 8 * i) := by
            rw [h2, pow_mul_inv_pow_eq hr0 (by omega),
              show 8 * m + d₀ - (8 * i + d₀) = 8 * m - 8 * i by omega]
    have hsub : ‖ξ‖ ^ (8 * m + d₀) * ((‖ξ‖ ^ (6 * i + d₀))⁻¹ *
        ∑ p ∈ Finset.range i, c i p * (1 / ‖ξ‖ ^ 2) ^ p) =
        ∑ p ∈ Finset.range i, c i p * ‖ξ‖ ^ (8 * m - (6 * i + 2 * p)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_lt : p < i := Finset.mem_range.1 hp
      have h1 : (‖ξ‖ ^ (6 * i + d₀))⁻¹ * (1 / ‖ξ‖ ^ 2) ^ p = (‖ξ‖ ^ (6 * i + 2 * p + d₀))⁻¹ := by
        rw [one_div, inv_pow, ← pow_mul, ← mul_inv, ← pow_add]; congr 2; omega
      calc ‖ξ‖ ^ (8 * m + d₀) * ((‖ξ‖ ^ (6 * i + d₀))⁻¹ * (c i p * (1 / ‖ξ‖ ^ 2) ^ p))
          = c i p * (‖ξ‖ ^ (8 * m + d₀) * ((‖ξ‖ ^ (6 * i + d₀))⁻¹ * (1 / ‖ξ‖ ^ 2) ^ p)) := by ring
        _ = c i p * ‖ξ‖ ^ (8 * m - (6 * i + 2 * p)) := by
            rw [h1, pow_mul_inv_pow_eq hr0 (by omega),
              show 8 * m + d₀ - (6 * i + 2 * p + d₀) = 8 * m - (6 * i + 2 * p) by omega]
    calc ‖ξ‖ ^ (8 * m + d₀) * (Real.exp (-(1 / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * i + d₀))⁻¹ *
          ((i.factorial : ℝ)⁻¹ * (-(1 / ‖ξ‖ ^ 2)) ^ i +
            ∑ p ∈ Finset.range i, c i p * (1 / ‖ξ‖ ^ 2) ^ p))
        = Real.exp (-(1 / ‖ξ‖ ^ 2)) * ((i.factorial : ℝ)⁻¹ *
            (‖ξ‖ ^ (8 * m + d₀) * ((‖ξ‖ ^ (6 * i + d₀))⁻¹ * (-(1 / ‖ξ‖ ^ 2)) ^ i)) +
            ‖ξ‖ ^ (8 * m + d₀) * ((‖ξ‖ ^ (6 * i + d₀))⁻¹ *
              ∑ p ∈ Finset.range i, c i p * (1 / ‖ξ‖ ^ 2) ^ p)) := by ring
      _ = _ := by rw [hlead, hsub]; ring
  rw [hsum0, mul_zero] at hscale
  exact (mul_eq_zero.1 hscale.symm).resolve_left (Real.exp_pos _).ne'

private lemma exists_highFreqProfileCLp_ne_of_lt {n : ℕ} (hn : 1 ≤ n) {j k : ℕ} (hjk : j < k) :
    ∃ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ),
      0 < t ∧ highFreqProfileCLp k u₀ u₁ t ≠ highFreqProfileCLp j u₀ u₁ t := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin n))
      (by simp only [finrank_euclideanSpace, Fintype.card_fin]; exact hn)
  let E := EuclideanSpace ℝ (Fin n)
  have hae_ne : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
  have hae_z : (⇑(bochnerPlancherelReal n (0 : Lp ℝ 2 volume)) : E → ℂ) =ᵐ[volume] 0 := by
    rw [map_zero]; exact Lp.coeFn_zero ℂ 2 volume
  have hexists_ball {r : ℝ} (hr : 0 < r) {P : E → Prop} (hP : ∀ᵐ ξ ∂volume, P ξ) :
      ∃ ξ ∈ Metric.ball (0 : E) r, P ξ := by
    by_contra hnone; push Not at hnone
    exact (Metric.measure_ball_pos volume (0 : E) hr).ne'
      (measure_mono_null (t := {ξ | ¬ P ξ}) (fun ξ hξ hPξ ↦ hnone ξ hξ hPξ) (ae_iff.1 hP))
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · choose c hc using fun i ↦ highFreqProfileD_even_eq_leading_add (n := n) i
    let j₀ : ℕ := j / 2 + 1; have hj₀_le : j₀ ≤ m := by dsimp only [j₀]; omega
    obtain ⟨r, hr, hball⟩ := exists_ball_zero_sum_leading_ne_zero n hj₀_le 0 c
    refine ⟨gaussianLp n, 0, 1, zero_lt_one, fun heq ↦ ?_⟩
    have hae_eq : (⇑(highFreqProfileCLp (2 * m) (gaussianLp n) 0 1) : E → ℂ) =ᵐ[volume]
        ⇑(highFreqProfileCLp j (gaussianLp n) 0 1) :=
      .of_forall (congrFun (congrArg (fun g : Lp ℂ 2 volume ↦ (⇑g : E → ℂ)) heq))
    have hae_all : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 ∧
        highFreqProfileC (2 * m) (⇑(bochnerPlancherelReal n (gaussianLp n)))
          (⇑(bochnerPlancherelReal n 0)) 1 ξ =
        highFreqProfileC j (⇑(bochnerPlancherelReal n (gaussianLp n)))
          (⇑(bochnerPlancherelReal n 0)) 1 ξ ∧
        (bochnerPlancherelReal n (gaussianLp n)) ξ = Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2) ∧
        (bochnerPlancherelReal n 0) ξ = 0 := by
      filter_upwards [hae_ne, coeFn_highFreqProfileCLp_of_pos (2 * m) (gaussianLp n) 0 zero_lt_one,
        coeFn_highFreqProfileCLp_of_pos j (gaussianLp n) 0 zero_lt_one, hae_eq,
        bochnerPlancherelReal_gaussianLp_ae n, hae_z] with ξ hne h1 h2 h12 hg hz
      exact ⟨hne, h1.symm.trans (h12.trans h2), hg, hz⟩
    obtain ⟨ξ, hξ_mem, hξ_ne, hC_eq, hg_ξ, hz_ξ⟩ := hexists_ball hr hae_all
    have hdiff := sub_eq_zero.2 hC_eq
    rw [highFreqProfileC_eq_sum, highFreqProfileC_eq_sum, hz_ξ] at hdiff
    simp only [ mul_zero, Finset.sum_const_zero, add_zero,
      show (2 * m) / 2 + 1 = m + 1 by omega, show j / 2 + 1 = j₀ from rfl, hg_ξ] at hdiff
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul,
      ← Finset.sum_Ico_eq_sub _ (Nat.le_succ_of_le hj₀_le), ← Complex.ofReal_sum] at hdiff
    have hsum_eq : (∑ i ∈ Finset.Ico j₀ (m + 1),
        (highFreqTerm₀ i 1 ξ + (‖ξ‖ ^ 4 / 2) * highFreqTerm₁ i 1 ξ)) =
        ∑ i ∈ Finset.Ico j₀ (m + 1), Real.exp (-(1 / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * i + 0))⁻¹ *
          ((i.factorial : ℝ)⁻¹ * (-(1 / ‖ξ‖ ^ 2)) ^ i +
            ∑ p ∈ Finset.range i, c i p * (1 / ‖ξ‖ ^ 2) ^ p) :=
      Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_injective
        (by simpa only [highFreqProfileD_even, mul_one, add_zero] using
          hc i (fun _ ↦ 1) (fun _ ↦ 0) 1 hξ_ne)
    rw [hsum_eq] at hdiff
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hball ξ hξ_mem hξ_ne))
      (Complex.exp_ne_zero _) hdiff
  · choose c hc using fun i ↦ highFreqProfileD_odd_eq_leading_add (n := n) i
    let j₁ : ℕ := (j + 1) / 2; have hj₁_le : j₁ ≤ m := by dsimp only [j₁]; omega
    obtain ⟨r, hr, hball⟩ := exists_ball_zero_sum_leading_ne_zero n hj₁_le 4 c
    refine ⟨0, gaussianLp n, 1, zero_lt_one, fun heq ↦ ?_⟩
    have hae_eq : (⇑(highFreqProfileCLp (2 * m + 1) 0 (gaussianLp n) 1) : E → ℂ) =ᵐ[volume]
        ⇑(highFreqProfileCLp j 0 (gaussianLp n) 1) :=
      .of_forall (congrFun (congrArg (fun g : Lp ℂ 2 volume ↦ (⇑g : E → ℂ)) heq))
    have hae_all : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 ∧
        highFreqProfileC (2 * m + 1) (⇑(bochnerPlancherelReal n 0))
          (⇑(bochnerPlancherelReal n (gaussianLp n))) 1 ξ =
        highFreqProfileC j (⇑(bochnerPlancherelReal n 0))
          (⇑(bochnerPlancherelReal n (gaussianLp n))) 1 ξ ∧
        (bochnerPlancherelReal n (gaussianLp n)) ξ = Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2) ∧
        (bochnerPlancherelReal n 0) ξ = 0 := by
      filter_upwards [hae_ne,
        coeFn_highFreqProfileCLp_of_pos (2 * m + 1) 0 (gaussianLp n) zero_lt_one,
        coeFn_highFreqProfileCLp_of_pos j 0 (gaussianLp n) zero_lt_one, hae_eq,
        bochnerPlancherelReal_gaussianLp_ae n, hae_z] with ξ hne h1 h2 h12 hg hz
      exact ⟨hne, h1.symm.trans (h12.trans h2), hg, hz⟩
    obtain ⟨ξ, hξ_mem, hξ_ne, hC_eq, hg_ξ, hz_ξ⟩ := hexists_ball hr hae_all
    have hdiff := sub_eq_zero.2 hC_eq
    rw [highFreqProfileC_eq_sum, highFreqProfileC_eq_sum, hz_ξ] at hdiff
    simp only [mul_zero, Finset.sum_const_zero, zero_add,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (j + 1) / 2 = j₁ from rfl, hg_ξ] at hdiff
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul,
      ← Finset.sum_Ico_eq_sub _ (Nat.le_succ_of_le hj₁_le), ← Complex.ofReal_sum] at hdiff
    have hsum_eq : (∑ i ∈ Finset.Ico j₁ (m + 1), highFreqTerm₁ i 1 ξ) =
        ∑ i ∈ Finset.Ico j₁ (m + 1), Real.exp (-(1 / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * i + 4))⁻¹ *
          ((i.factorial : ℝ)⁻¹ * (-(1 / ‖ξ‖ ^ 2)) ^ i +
            ∑ p ∈ Finset.range i, c i p * (1 / ‖ξ‖ ^ 2) ^ p) :=
      Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_injective
        (by simpa only [highFreqProfileD_odd, mul_one] using hc i (fun _ ↦ 0) (fun _ ↦ 1) 1 hξ_ne)
    rw [hsum_eq] at hdiff
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hball ξ hξ_mem hξ_ne))
      (Complex.exp_ne_zero _) hdiff

/-- Pairwise distinctness of the bundled $L^2(\mathbb{R}^n; \mathbb{C})$ high-frequency profiles
`highFreqProfileCLp`: for $n \ge 1$ and $k \ne j$, there exist $L^2$ initial data $(u_0, u_1)$ and
$t > 0$ such that $C^k(t, \cdot) \ne C^j(t, \cdot)$ in $L^2(\mathbb{R}^n; \mathbb{C})$. -/
theorem exists_highFreqProfileCLp_ne_of_ne {n : ℕ} (hn : 1 ≤ n) {k j : ℕ} (hkj : k ≠ j) :
    ∃ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ),
      0 < t ∧ highFreqProfileCLp k u₀ u₁ t ≠ highFreqProfileCLp j u₀ u₁ t := by
  rcases lt_or_gt_of_ne hkj with hlt | hgt
  · obtain ⟨u₀, u₁, t, ht, hne⟩ := exists_highFreqProfileCLp_ne_of_lt hn hlt
    exact ⟨u₀, u₁, t, ht, hne.symm⟩
  · exact exists_highFreqProfileCLp_ne_of_lt hn hgt

/-- Pointwise off-origin distinctness of the high-frequency asymptotic profiles `highFreqProfileC`
for $k \ne j$ and $n \ge 1$: there exist $L^2$ initial data $(u_0, u_1)$, $t > 0$, and $\xi \ne 0$
such that $C^k(t, \xi) \ne C^j(t, \xi)$. -/
theorem exists_highFreqProfileC_ne_of_ne {k j : ℕ} (hkj : k ≠ j) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ)
      (ξ : EuclideanSpace ℝ (Fin n)), 0 < t ∧ ξ ≠ 0 ∧
      highFreqProfileC k (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t ξ ≠
      highFreqProfileC j (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t ξ := by
  obtain ⟨u₀, u₁, t, ht, hne_lp⟩ := exists_highFreqProfileCLp_ne_of_ne hn hkj
  by_contra hall; push Not at hall
  refine hne_lp (Lp.ext_iff.2 ?_)
  filter_upwards [coeFn_highFreqProfileCLp_of_pos k u₀ u₁ ht,
    coeFn_highFreqProfileCLp_of_pos j u₀ u₁ ht] with ξ hk hj
  rw [hk, hj]
  by_cases hξ : ξ = 0
  · subst hξ; simp [highFreqProfileC_eq_sum]
  · exact hall u₀ u₁ t ξ ht hξ

end ProfileDistinctness

/-! ### 4. Bridge Estimates for Global Thresholds and Intermediate Frequencies -/

section BridgeEstimates

/-- Exponential tail bound on $\overline{B}(0, \sqrt{2})$ for the $k$-th high-frequency profile
$C^k(t, \cdot)$: for all $t \ge 1$ and $u_0, u_1 \in L^2(\mathbb{R}^n)$,
$\|C^k(t, \cdot)\|_{L^2(\overline{B}(0, \sqrt{2}))} \le C (\|u_0\|_{L^2} + \|u_1\|_{L^2})
e^{-t/8}$. -/
theorem l2_closedBall_sqrt_two_highFreqProfileC_le (n k : ℕ) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))), ∀ t ≥ 1,
      IntegrableOn (fun ξ ↦ ‖highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
        (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2)
        (Metric.closedBall 0 (Real.sqrt 2)) volume ∧
      Real.sqrt (∫ ξ in Metric.closedBall 0 (Real.sqrt 2),
        ‖highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
        C * (‖u₀‖ + ‖u₁‖) * Real.exp (-t / 8) := by
  let E := EuclideanSpace ℝ (Fin n); let B : Set E := Metric.closedBall 0 (Real.sqrt 2)
  obtain ⟨C₀, hC₀, hbd⟩ := norm_highFreqProfileC_le_double_sum n k
  let S : ℝ := 1 + ∑ d ∈ Finset.range (3 * k + 3), ∑ q ∈ Finset.range (k + 1),
    (2 : ℝ) ^ (d + q) * ((d + q).factorial : ℝ)
  have hS_pos : 0 < S := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun q _ ↦ by positivity)
  let M : ℝ := C₀ * S; have hM_pos : 0 < M := mul_pos hC₀ hS_pos
  refine ⟨Real.sqrt 2 * M, by positivity, fun u₀ u₁ t ht ↦ ?_⟩
  let u₀hat : E → ℂ := ⇑(bochnerPlancherelReal n u₀)
  let u₁hat : E → ℂ := ⇑(bochnerPlancherelReal n u₁)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hpt : ∀ ξ ∈ B, ‖highFreqProfileC k u₀hat u₁hat t ξ‖ ≤
      (M * Real.exp (-t / 8)) * (‖u₀hat ξ‖ + ‖u₁hat ξ‖) := fun ξ hξ_ball ↦ by
    by_cases hξ : ξ = 0
    · subst hξ; simp only [highFreqProfileC_eq_sum, highFreqTerm₀_zero_freq,
        highFreqTerm₁_zero_freq, mul_zero, add_zero, Complex.ofReal_zero, zero_mul,
        Finset.sum_const_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hM_pos.le (Real.exp_pos _).le)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    · have hterm : ∀ d ∈ Finset.range (3 * k + 3), ∀ q ∈ Finset.range (k + 1),
          (‖ξ‖ ^ (2 * d))⁻¹ * (t / ‖ξ‖ ^ 2) ^ q * Real.exp (-(t / ‖ξ‖ ^ 2)) ≤
            ((2 : ℝ) ^ (d + q) * ((d + q).factorial : ℝ)) * Real.exp (-t / 8) := by
        intro d _ q _; set s : ℝ := t / ‖ξ‖ ^ 2
        have hξ2_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hξ)
        have hξ2_le : ‖ξ‖ ^ 2 ≤ 2 :=
          (pow_le_pow_left₀ (norm_nonneg ξ) (mem_closedBall_zero_iff.1 hξ_ball) 2).trans_eq
            (Real.sq_sqrt zero_le_two)
        have hs_nn : 0 ≤ s := div_nonneg ht_pos.le hξ2_pos.le
        have hinv_le : (‖ξ‖ ^ (2 * d))⁻¹ ≤ s ^ d := by
          rw [pow_mul, ← inv_pow]; refine pow_le_pow_left₀ (inv_nonneg.2 hξ2_pos.le) ?_ d
          rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right ht hξ2_pos.le
        have hfac := rpow_mul_exp_neg_le_factorial (m := ((d + q : ℕ) : ℝ)) (Nat.cast_nonneg _)
          (div_nonneg hs_nn zero_le_two)
        rw [Real.rpow_natCast, Nat.ceil_natCast] at hfac
        have hexp_half : Real.exp (-(s / 2)) ≤ Real.exp (-t / 8) := Real.exp_le_exp.2 (by
          have h4 : t / 4 ≤ s / 2 := by
            dsimp only [s]; rw [div_div, le_div_iff₀ (mul_pos hξ2_pos zero_lt_two)]
            linarith [mul_le_mul_of_nonneg_left hξ2_le ht_pos.le]
          linarith)
        calc (‖ξ‖ ^ (2 * d))⁻¹ * s ^ q * Real.exp (-s)
            ≤ s ^ d * s ^ q * (Real.exp (-(s / 2)) * Real.exp (-(s / 2))) := by
              rw [← Real.exp_add, show -(s / 2) + -(s / 2) = -s by ring]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hinv_le (pow_nonneg hs_nn q)) (Real.exp_pos _).le
          _ = ((2 : ℝ) ^ (d + q) * ((s / 2) ^ (d + q) * Real.exp (-(s / 2)))) *
                Real.exp (-(s / 2)) := by
              rw [← pow_add, show ((2 : ℝ) ^ (d + q) * ((s / 2) ^ (d + q) * Real.exp (-(s / 2)))) =
                ((2 : ℝ) * (s / 2)) ^ (d + q) * Real.exp (-(s / 2)) by rw [mul_pow]; ring,
                mul_div_cancel₀ _ two_ne_zero]; ring
          _ ≤ ((2 : ℝ) ^ (d + q) * ((d + q).factorial : ℝ)) * Real.exp (-t / 8) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hfac (by positivity)) hexp_half
                (Real.exp_pos _).le (by positivity)
      have hsum_le : (∑ d ∈ Finset.range (3 * k + 3), ∑ q ∈ Finset.range (k + 1),
          (‖ξ‖ ^ (2 * d))⁻¹ * (t / ‖ξ‖ ^ 2) ^ q * Real.exp (-(t / ‖ξ‖ ^ 2))) ≤
          S * Real.exp (-t / 8) := by
        refine (Finset.sum_le_sum fun d hd ↦ Finset.sum_le_sum (hterm d hd)).trans ?_
        simp_rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le
      exact (hbd u₀hat u₁hat ht_pos.le hξ).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_le hC₀.le)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by dsimp only [M]; ring))
  obtain ⟨hint, hres⟩ := l2_set_bound_of_ae_two_weights measurableSet_closedBall
    (aestronglyMeasurable_highFreqProfileC k u₀ u₁ t) Filter.EventuallyEq.rfl
    ((Lp.memLp (bochnerPlancherelReal n u₀)).integrable_norm_pow two_ne_zero)
    ((Lp.memLp (bochnerPlancherelReal n u₁)).integrable_norm_pow two_ne_zero)
    (mul_nonneg hM_pos.le (Real.exp_pos _).le) hpt
  refine ⟨hint, hres.trans_eq ?_⟩
  rw [← norm_sq_eq_integral_bochnerPlancherelReal n u₀,
    ← norm_sq_eq_integral_bochnerPlancherelReal n u₁,
    Real.sqrt_sq (norm_nonneg u₀), Real.sqrt_sq (norm_nonneg u₁)]; ring

/-- Global $L^2(\mathbb{R}^n; \mathbb{C})$ polynomial decay bound for the leading high-frequency
profile $C^0(t, \cdot)$ when $u_0 \in H^{l+1}(\mathbb{R}^n)$ ($l \ge 0$):
$\|C^0(t, \cdot)\|_{L^2(\mathbb{R}^n)} \le C \|u_0\|_{H^{l+1}} t^{-(l+1)/2}$ for all $t > 0$. -/
theorem norm_highFreqProfileCLp_zero_le (n : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemSobolevPaper n (l + 1) u₀ → ∀ t > 0,
      ‖highFreqProfileCLp 0 u₀ u₁ t‖ ≤ C * sobolevNorm n (l + 1) u₀ * t ^ (-(l + 1) / 2) := by
  let C : ℝ := ((Nat.ceil ((l + 1) / 2)).factorial : ℝ)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun u₀ u₁ hu₀ t ht ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin n)
  have hsq_eq : ‖highFreqProfileCLp 0 u₀ u₁ t‖ ^ 2 = ∫ ξ : E,
      ‖highFreqProfileC 0 (⇑(bochnerPlancherelReal n u₀))
        (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2 :=
    (norm_sq_eq_integral_norm_sq_l2 _).trans (integral_congr_ae
      ((coeFn_highFreqProfileCLp_of_pos 0 u₀ u₁ ht).mono fun ξ hξ ↦ by dsimp only; rw [hξ]))
  have hpt : ∀ ξ : E,
      ‖highFreqProfileC 0 (⇑(bochnerPlancherelReal n u₀))
        (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2 ≤
      (C * t ^ (-(l + 1) / 2)) ^ 2 *
        ((1 + ‖ξ‖ ^ (2 * (l + 1))) * ‖(bochnerPlancherelReal n u₀) ξ‖ ^ 2) := fun ξ ↦ by
    by_cases hξ : ξ = 0
    · subst hξ
      suffices 0 ≤ (C * t ^ (-(l + 1) / 2)) ^ 2 *
          ((1 + ‖(0 : E)‖ ^ (2 * (l + 1))) * ‖(bochnerPlancherelReal n u₀) 0‖ ^ 2) by
        simpa [highFreqProfileC_zero_deg, highFreqProfileD_def] using this
      positivity
    · rw [highFreqProfileC_zero_eq _ _ t hξ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      have hfac := rpow_mul_exp_neg_le_factorial (m := (l + 1) / 2) (by linarith)
        (div_nonneg ht.le (sq_nonneg ‖ξ‖))
      rw [Real.div_rpow ht.le (sq_nonneg ‖ξ‖), div_eq_mul_inv, ← Real.rpow_natCast ‖ξ‖ 2,
        ← Real.rpow_mul hξ_pos.le, ← Real.rpow_neg hξ_pos.le,
        show -(((2 : ℕ) : ℝ) * ((l + 1) / 2)) = -(l + 1) by push_cast; ring, mul_assoc] at hfac
      have hexp_bd : ‖ξ‖ ^ (-(l + 1)) * Real.exp (-(t / ‖ξ‖ ^ 2)) ≤ C * t ^ (-(l + 1) / 2) := by
        rw [Real.rpow_natCast] at hfac
        exact ((le_div_iff₀' (Real.rpow_pos_of_pos ht _)).2 hfac).trans_eq
          (by rw [div_eq_mul_inv, ← Real.rpow_neg ht.le]; congr 2; ring)
      have hsqrt : ‖ξ‖ ^ (l + 1) ≤ Real.sqrt (1 + ‖ξ‖ ^ (2 * (l + 1))) := by
        rw [Real.le_sqrt (Real.rpow_nonneg hξ_pos.le _)
          (add_nonneg zero_le_one (Real.rpow_nonneg hξ_pos.le _)),
          ← Real.rpow_natCast (‖ξ‖ ^ (l + 1)) 2, ← Real.rpow_mul hξ_pos.le,
          show (l + 1) * ((2 : ℕ) : ℝ) = 2 * (l + 1) by push_cast; ring]
        linarith
      have hexp_w : Real.exp (-(t / ‖ξ‖ ^ 2)) ≤
          (C * t ^ (-(l + 1) / 2)) * Real.sqrt (1 + ‖ξ‖ ^ (2 * (l + 1))) := by
        rw [show Real.exp (-(t / ‖ξ‖ ^ 2)) =
          (‖ξ‖ ^ (-(l + 1)) * Real.exp (-(t / ‖ξ‖ ^ 2))) * ‖ξ‖ ^ (l + 1) by
          rw [mul_right_comm, ← Real.rpow_add hξ_pos, neg_add_cancel, Real.rpow_zero, one_mul]]
        exact mul_le_mul hexp_bd hsqrt (Real.rpow_nonneg hξ_pos.le _)
          (mul_nonneg hC_pos.le (Real.rpow_nonneg ht.le _))
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hexp_w 2)
        (sq_nonneg _)).trans_eq (by
          rw [mul_pow, Real.sq_sqrt (add_nonneg zero_le_one (Real.rpow_nonneg hξ_pos.le _))]; ring)
  have hsq_le : ‖highFreqProfileCLp 0 u₀ u₁ t‖ ^ 2 ≤
      (C * sobolevNorm n (l + 1) u₀ * t ^ (-(l + 1) / 2)) ^ 2 := by
    rw [hsq_eq]
    refine (integral_mono ((memLp_highFreqProfileC_of_pos 0 u₀ u₁ ht).integrable_norm_pow
      two_ne_zero) (((memSobolevPaper_def n (l + 1) u₀).1 hu₀).const_mul _) hpt).trans_eq ?_
    rw [integral_const_mul, ← sobolevNorm_sq_eq_integral]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
    (mul_nonneg hC_pos.le (sobolevNorm_nonneg n (l + 1) u₀))
    (Real.rpow_nonneg ht.le _))).1 hsq_le

/-- Intermediate-frequency $L^2(\{1 \le \|\xi\| \le \sqrt{2}\})$ exponential decay estimate for
genuine mild solutions with $u_0 \in H^1(\mathbb{R}^n)$ and $u_1 \in L^2(\mathbb{R}^n)$:
$\|\widehat{u(t)}\|_{L^2(1 \le \|\xi\| \le \sqrt{2})} \le C (\|u_0\|_{L^2} + \|u_1\|_{L^2})
e^{-t/4}$ for all $t \ge 0$. -/
theorem l2_midShell_mildSol_le (n : ℕ) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemSobolevPaper n 1 u₀ → IsDampedWaveSolution n u₀ u₁ u → ∀ t ≥ 0,
      IntegrableOn (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2)
        {ξ | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt 2} volume ∧
      Real.sqrt (∫ ξ in {ξ | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt 2},
        ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) ≤
        C * (‖u₀‖ + ‖u₁‖) * Real.exp (-t / 4) := by
  let E := EuclideanSpace ℝ (Fin n); let M : Set E := {ξ | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt 2}
  have hM : MeasurableSet M := ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)).measurableSet
  refine ⟨9 * Real.sqrt 2, by positivity, fun u₀ u₁ u hu₀ hu t ht ↦ ?_⟩
  have hae := bochnerPlancherelReal_ae_of_isDampedWaveSolution hu₀ hu ht
  let u₀hat : E → ℂ := ⇑(bochnerPlancherelReal n u₀)
  let u₁hat : E → ℂ := ⇑(bochnerPlancherelReal n u₁)
  have ht_exp : t * Real.exp (-t / 2) ≤ 4 * Real.exp (-t / 4) := by
    have hfac := rpow_mul_exp_neg_le_factorial (m := (1 : ℝ)) zero_le_one
      (div_nonneg ht (by norm_num : (0 : ℝ) ≤ 4))
    rw [Real.rpow_one, Nat.ceil_one, Nat.factorial_one, Nat.cast_one] at hfac
    have hexp_eq : Real.exp (-t / 2) = Real.exp (-(t / 4)) * Real.exp (-t / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    exact (by rw [hexp_eq]; ring : t * Real.exp (-t / 2) =
      4 * ((t / 4) * Real.exp (-(t / 4))) * Real.exp (-t / 4)).trans_le
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by norm_num))
        (Real.exp_pos _).le).trans_eq (by ring))
  have hexp_le : Real.exp (-t / 2) ≤ Real.exp (-t / 4) := Real.exp_le_exp.2 (by linarith)
  have hpt : ∀ ξ ∈ M, ‖waveFourierSol u₀hat u₁hat t ξ‖ ≤
      (9 * Real.exp (-t / 4)) * (‖u₀hat ξ‖ + ‖u₁hat ξ‖) := fun ξ ⟨h1, h2⟩ ↦ by
    have hr2 : ‖ξ‖ ^ 2 ≤ 2 :=
      (pow_le_pow_left₀ (norm_nonneg ξ) h2 2).trans_eq (Real.sq_sqrt zero_le_two)
    have hr4 : ‖ξ‖ ^ 4 / 2 ≤ 2 := by
      nlinarith [sq_nonneg (‖ξ‖ ^ 2), show (‖ξ‖ ^ 2) ^ 2 = ‖ξ‖ ^ 4 by ring]
    have hc0 : |waveKernel₀ t ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ| ≤ 9 * Real.exp (-t / 4) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (show 0 ≤ ‖ξ‖ ^ 4 / 2 by positivity)]
      linarith [abs_waveKernel₀_le_exp_mid ht h1 h2,
        mul_le_mul hr4 (abs_waveKernel₁_le_exp_mid ht h1 h2) (abs_nonneg _) (by positivity)]
    have hc1 : |waveKernel₁ t ξ| ≤ 9 * Real.exp (-t / 4) :=
      (abs_waveKernel₁_le_exp_mid ht h1 h2).trans
        (ht_exp.trans (by linarith [Real.exp_pos (-t / 4)]))
    rw [waveFourierSol_eq_add]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right hc0 (norm_nonneg (u₀hat ξ)),
      mul_le_mul_of_nonneg_right hc1 (norm_nonneg (u₁hat ξ))]
  obtain ⟨hint, hres⟩ := l2_set_bound_of_ae_two_weights hM
    (Lp.aestronglyMeasurable (bochnerPlancherelReal n (u t))) (ae_restrict_of_ae hae)
    ((Lp.memLp (bochnerPlancherelReal n u₀)).integrable_norm_pow two_ne_zero)
    ((Lp.memLp (bochnerPlancherelReal n u₁)).integrable_norm_pow two_ne_zero) (by positivity) hpt
  refine ⟨hint, hres.trans_eq ?_⟩
  rw [← norm_sq_eq_integral_bochnerPlancherelReal n u₀,
    ← norm_sq_eq_integral_bochnerPlancherelReal n u₁,
    Real.sqrt_sq (norm_nonneg u₀), Real.sqrt_sq (norm_nonneg u₁)]; ring

end BridgeEstimates

end Papers.arxiv_1907_09299

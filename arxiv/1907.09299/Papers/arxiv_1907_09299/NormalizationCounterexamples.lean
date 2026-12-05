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
public import Papers.arxiv_1907_09299.LowFreqProfiles

import Papers.arxiv_1907_09299.AppendixOscillatory
import Papers.arxiv_1907_09299.LowFreqAsymptotics
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fourier Normalization Counterexamples for Kernel Limits and Upper Bounds

Multidimensional Gaussian counterexamples refuting the literal $(2\pi)^{-n/2}$-omitted
low-frequency kernel limits, kernel upper bounds, and genuine mild-solution low-frequency and
global $L^2$ upper bounds of `main.tex` (`arXiv:1907.09299`)
under all standing Sobolev and weighted-$L^1$ hypotheses and standard Lean axioms.

## Main declarations

* `not_tendsto_waveKernel₀_sub_lowFreqProfileARaw₀`,
  `not_tendsto_waveKernel₁_sub_lowFreqProfileARaw₁`,
  `exists_counterexample_unnormalized_waveKernel₀_upper`,
  `exists_counterexample_unnormalized_waveKernel₁_upper`: Gaussian counterexamples to the
  unnormalized low-frequency kernel asymptotic limits and upper bounds in every dimension $n \ge 1$.
* `exists_counterexample_unnormalized_lowFreq_first_upper`,
  `exists_counterexample_unnormalized_lowFreq_second_upper`,
  `exists_counterexample_unnormalized_global_critical_upper`,
  `exists_counterexample_unnormalized_global_supercritical_upper`,
  `exists_counterexample_unnormalized_highFreqSub_first_upper`,
  `exists_counterexample_unnormalized_highFreqSub_second_upper`: genuine mild-solution
  counterexamples to the unnormalized low-frequency and global $L^2$ upper bounds.
* `not_exists_taylor_highFreqTerm₁_uncorrected`: counterexample to the uncorrected $E_1$
  high-frequency Taylor remainder identity with empty $\sum_{p=1}^0$ and flipped $e^{\lambda_2 t}$
  sign.

## Source correspondence & formalization notes

* `main.tex` (`arXiv:1907.09299v1`): unnormalized Eq. (4.1)–(4.2)
  of Theorem 4.1, Eq. (4.4)–(4.5) of Theorem 4.2, upper bounds of Theorems 4.4 and 4.5,
  Theorem 4.7 parts (ii)–(iii), Section 5 high-frequency $E_1$ Taylor identity (lines 1880, 1885),
  and Theorems 6.2–6.3 (lines 2309–2397).
* Formalization note: (1) Section 2, Item 4 (line 194) defines the unitary Fourier transform with
  prefactor $(2\pi)^{-n/2}$, whereas Section 3 (line 393) omits $(2\pi)^{-n/2}$ in $m[f]^k(\xi)$;
  each literal unnormalized upper bound or limit above is refuted below on genuine data. (2) Source
  lines 1880 and 1885 omit $p = 0$ and write $+ e^{\lambda_2 t}/\sqrt{|\xi|^8 - 4|\xi|^2}$ instead
  of $- e^{\lambda_2 t}/\sqrt{|\xi|^8 - 4|\xi|^2}$, refuted below at $j = 0$, $t = 1/100$,
  $\|\xi\| = 2$.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Pointwise Real

namespace Papers.arxiv_1907_09299

/-! ### 1. Unnormalized Low-Frequency Kernel Limit and Upper-Bound Counterexamples -/

section RawKernelCounterexamples

private lemma integral_gaussian_fun_eq (n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-(‖x‖ ^ 2) / 2) =
      (2 * Real.pi) ^ ((n : ℝ) / 2) :=
  (integral_congr_ae (coeFn_gaussianLp n)).symm.trans (integral_gaussianLp n)

private lemma momentPolyRaw_one_gaussian_eq_zero (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    momentPolyRaw n 1 (fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)) ξ = 0 := by
  rw [momentPolyRaw_one_deg (memL1Weighted_gaussian n 1) ξ]
  have h0 : ∀ j : Fin n,
      ∫ x : EuclideanSpace ℝ (Fin n), x j * Real.exp (-(‖x‖ ^ 2) / 2) = 0 := fun j ↦ by
    have hcongr : (fun x : EuclideanSpace ℝ (Fin n) ↦ x j * (gaussianLp n) x) =ᵐ[volume]
        fun x ↦ x j * Real.exp (-(‖x‖ ^ 2) / 2) :=
      (coeFn_gaussianLp n).mono fun x hx ↦ by dsimp only; rw [hx]
    exact (integral_congr_ae hcongr).symm.trans (integral_coord_mul_gaussianLp_eq_zero n j)
  simp [h0]

private lemma lowFreqProfileARaw₀_one_gaussian_eq (n : ℕ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqProfileARaw₀ 1 (fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)) t ξ =
      lowFreqProfileARaw₀ 0 (fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)) t ξ := by
  rw [lowFreqProfileARaw₀_succ, lowFreqProfileBRaw₀_def]; simp [momentPolyRaw_one_gaussian_eq_zero]

private lemma lowFreqProfileARaw₁_one_gaussian_eq (n : ℕ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqProfileARaw₁ 1 (fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)) t ξ =
      lowFreqProfileARaw₁ 0 (fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)) t ξ := by
  rw [lowFreqProfileARaw₁_succ, lowFreqProfileBRaw₁_def]; simp [momentPolyRaw_one_gaussian_eq_zero]

private lemma lowFreqProfileA₀_zero_gaussian_eq (n : ℕ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqProfileA₀ 0 (fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)) t ξ = (lowFreqTerm₀ 0 t ξ : ℂ) := by
  rw [lowFreqProfileA₀_zero_deg, lowFreqProfileB₀_zero_eq, integral_gaussian_fun_eq,
    ← Real.rpow_add (by positivity : 0 < 2 * Real.pi),
    show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one, lowFreqTerm₀_zero]

private lemma lowFreqProfileA₁_one_gaussian_eq (n : ℕ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqProfileA₁ 1 (fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)) t ξ = (lowFreqTerm₁ 0 t ξ : ℂ) := by
  rw [lowFreqProfileA₁_eq_smul_raw (memL1Weighted_gaussian n ((1 : ℕ) : ℝ)),
    lowFreqProfileARaw₁_one_gaussian_eq,
    ← lowFreqProfileA₁_eq_smul_raw (memL1Weighted_gaussian n ((0 : ℕ) : ℝ)),
    lowFreqProfileA₁_zero_deg, lowFreqProfileB₁_zero_eq, integral_gaussian_fun_eq,
    ← Real.rpow_add (by positivity : 0 < 2 * Real.pi),
    show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one, lowFreqTerm₁_zero]

private lemma gamma_one_cond {n : ℕ} (hn : 1 ≤ n) :
    (n = 1 ∧ (1 / 2 : ℝ) < 1) ∨ (n = 2 ∧ (0 : ℝ) < 1) ∨ (3 ≤ n ∧ (0 : ℝ) ≤ 1) := by
  rcases eq_or_ne n 1 with rfl | _; · exact Or.inl ⟨rfl, by norm_num⟩
  rcases eq_or_ne n 2 with rfl | _; · exact Or.inr (Or.inl ⟨rfl, by norm_num⟩)
  exact Or.inr (Or.inr ⟨by omega, zero_le_one⟩)

private lemma two_pi_rpow_half_sub_one_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (2 * Real.pi) ^ ((n : ℝ) / 2) - 1 := by
  have h1 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * Real.pi) ^ ((n : ℝ) / 2) :=
    (Real.rpow_le_rpow (by norm_num) (by linarith [Real.two_le_pi]) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi])
        (by linarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.2 hn]))
  rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] at h1
  linarith

private lemma memLp_closedBall_of_continuous {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    ((hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1))

private lemma l2_reverse_triangle {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (volume.restrict s)) (hg : MemLp g 2 (volume.restrict s)) :
    Real.sqrt (∫ ξ in s, ‖g ξ‖ ^ 2) - Real.sqrt (∫ ξ in s, ‖f ξ‖ ^ 2) ≤
      Real.sqrt (∫ ξ in s, ‖f ξ - g ξ‖ ^ 2) := by
  have hnorm : ∀ {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : MemLp h 2 (volume.restrict s)),
      ‖hh.toLp h‖ = Real.sqrt (∫ ξ in s, ‖h ξ‖ ^ 2) := fun hh ↦ by
    rw [← MemLp.norm_toLp_sq hh, Real.sqrt_sq (norm_nonneg _)]
  have hsub : hf.toLp f - hg.toLp g = (hf.sub hg).toLp (f - g) := by
    ext1
    filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp,
      (hf.sub hg).coeFn_toLp] with ξ h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
  rw [show (∫ ξ in s, ‖f ξ - g ξ‖ ^ 2) = ∫ ξ in s, ‖(f - g) ξ‖ ^ 2 from rfl,
    ← hnorm hf, ← hnorm hg, ← hnorm (hf.sub hg), ← hsub, norm_sub_rev]
  exact norm_sub_norm_le (hg.toLp g) (hf.toLp f)

private lemma eventually_l2_closedBall_exp_cos_ge {n : ℕ} (hn : 1 ≤ n) :
    ∃ c > 0, ∀ᶠ t : ℝ in atTop, c * t ^ (-(n : ℝ) / 8) ≤
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        (Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖)) ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let B : Set E := Metric.closedBall 0 1
  have hI_pos : 0 < ∫ η in B, Real.exp (-‖η‖ ^ 4) := by
    refine lt_of_lt_of_le (mul_pos (Real.exp_pos (-1)) (ENNReal.toReal_pos
      (measure_closedBall_pos volume (0 : E) one_pos).ne' measure_closedBall_lt_top.ne)) ?_
    rw [mul_comm, ← Measure.real_def, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
      ((by fun_prop : Continuous fun η : E ↦ Real.exp (-‖η‖ ^ 4)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)) measurableSet_closedBall fun η hη ↦ Real.exp_le_exp.2 (by
        linarith [pow_le_one₀ (norm_nonneg η) (mem_closedBall_zero_iff.1 hη) (n := 4)])
  refine ⟨Real.sqrt ((1 / 4 : ℝ) * ∫ η in B, Real.exp (-‖η‖ ^ 4)),
    Real.sqrt_pos.2 (by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)
    ).eventually (eventually_integral_closedBall_radial_mul_cos_sq_ge hn (fun r ↦ Real.exp (-r ^ 4))
      hI_pos)] with t ht1 hcos
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  let R : ℝ := t ^ (-(1 / 4 : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos ht_pos _
  have hR4 : t * R ^ 4 = 1 := by
    rw [← Real.rpow_natCast R 4, ← Real.rpow_mul ht_pos.le,
      show -(1 / 4 : ℝ) * (4 : ℕ) = -1 by norm_num, Real.rpow_neg_one, mul_inv_cancel₀ ht_pos.ne']
  have hR_sub : R • B ⊆ B := by
    rintro _ ⟨η, hη, rfl⟩; rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR_pos.le]
    exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num))
      (mem_closedBall_zero_iff.1 hη) (norm_nonneg η) zero_le_one).trans_eq (one_mul 1)
  let fₜ : E → ℝ := fun ξ ↦ (Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖)) ^ 2
  have hcomp := congrArg (R ^ n * ·) (Measure.setIntegral_comp_smul_of_pos volume fₜ B hR_pos)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n hR_pos.ne'), one_mul] at hcomp
  have hRn : R ^ n = t ^ (-(n : ℝ) / 4) := by
    rw [← Real.rpow_natCast R n, ← Real.rpow_mul ht_pos.le]; congr 1; ring
  have hsq : ((1 / 4 : ℝ) * ∫ η in B, Real.exp (-‖η‖ ^ 4)) * t ^ (-(n : ℝ) / 4) ≤
      ∫ ξ in B, fₜ ξ := by
    refine (mul_le_mul_of_nonneg_right hcos (Real.rpow_nonneg ht_pos.le _)).trans ?_
    rw [mul_comm, ← hRn, setIntegral_congr_fun measurableSet_closedBall fun η _ ↦ ?_]
    · exact hcomp.trans_le (setIntegral_mono_set
        ((by dsimp only [fₜ]; fun_prop : Continuous fₜ).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)) (.of_forall fun _ ↦ sq_nonneg _) hR_sub.eventuallySubset)
    · have htR : t * R = t ^ (3 / 4 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht_pos]; norm_num
      dsimp only [fₜ]; symm
      rw [mul_pow, ← Real.exp_nat_mul, norm_smul, Real.norm_of_nonneg hR_pos.le, mul_pow,
        show (2 : ℕ) * (-(1 / 2) * t * (R ^ 4 * ‖η‖ ^ 4)) = -(t * R ^ 4) * ‖η‖ ^ 4 by
          push_cast; ring, hR4, neg_one_mul, ← mul_assoc t R ‖η‖, htR]
  refine (Real.sqrt_le_sqrt hsq).trans_eq' ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (t ^ _), ← Real.rpow_mul ht_pos.le]
  congr 2; ring

private lemma eventually_l2_closedBall_waveKernel₀_gaussian_sub_raw_ge {n : ℕ} (hn : 1 ≤ n) :
    ∃ c > 0, ∀ᶠ t : ℝ in atTop, c * t ^ (-(n : ℝ) / 8) ≤
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(waveKernel₀ t ξ : ℂ) * bochnerFourier (fun x : EuclideanSpace ℝ (Fin n) ↦
            (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)) ξ -
          lowFreqProfileARaw₀ 0 (fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)) t ξ‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let B : Set E := Metric.closedBall 0 1
  let u₀ : E → ℝ := fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)
  obtain ⟨c₀, hc₀_pos, hcos⟩ := eventually_l2_closedBall_exp_cos_ge hn
  have hlim := tendsto_l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀ hn le_rfl
    (memL1Weighted_gaussian n 0)
  simp only [Nat.floor_zero, zero_div, add_zero] at hlim
  refine ⟨c₀ / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hcos,
    hlim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < c₀ / 2))] with t ht1 hlb herr
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  let f : E → ℂ := fun ξ ↦ (waveKernel₀ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ -
    lowFreqProfileA₀ 0 u₀ t ξ
  let g : E → ℂ := fun ξ ↦ ((((2 * Real.pi) ^ ((n : ℝ) / 2) - 1) * lowFreqTerm₀ 0 t ξ : ℝ) : ℂ)
  have hdiff_eq : ∀ ξ : E, (waveKernel₀ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ -
      lowFreqProfileARaw₀ 0 u₀ t ξ = f ξ - g ξ := fun ξ ↦ by
    dsimp only [f, g, u₀]; rw [lowFreqProfileA₀_zero_gaussian_eq, lowFreqProfileARaw₀_zero_deg,
      lowFreqProfileBRaw₀_zero_eq, integral_gaussian_fun_eq, lowFreqTerm₀_zero]; push_cast; ring
  have hf_cont : Continuous f := by
    rw [show f = fun ξ : E ↦ (waveKernel₀ t ξ : ℂ) *
        Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2) - (lowFreqTerm₀ 0 t ξ : ℂ) from
      funext fun ξ ↦ by
        dsimp only [f, u₀]; rw [bochnerFourier_gaussian n, lowFreqProfileA₀_zero_gaussian_eq]]
    simp_rw [lowFreqTerm₀_zero]
    exact ((Complex.continuous_ofReal.comp
      (continuous_waveKernel₀.comp (continuous_const.prodMk continuous_id))).mul
      (by fun_prop)).sub (by fun_prop)
  have hg_cont : Continuous g := by dsimp only [g]; simp_rw [lowFreqTerm₀_zero]; fun_prop
  have hrev := l2_reverse_triangle (memLp_closedBall_of_continuous hf_cont)
    (memLp_closedBall_of_continuous hg_cont)
  have hf_ub : Real.sqrt (∫ ξ in B, ‖f ξ‖ ^ 2) ≤ (c₀ / 2) * t ^ (-(n : ℝ) / 8) := by
    have hmul := mul_le_mul_of_nonneg_left herr (Real.rpow_nonneg ht_pos.le (-(n : ℝ) / 8))
    rwa [← mul_assoc, ← Real.rpow_add ht_pos, show -(n : ℝ) / 8 + (n : ℝ) / 8 = 0 by ring,
      Real.rpow_zero, one_mul, mul_comm (t ^ (-(n : ℝ) / 8))] at hmul
  have hg_lb : c₀ * t ^ (-(n : ℝ) / 8) ≤ Real.sqrt (∫ ξ in B, ‖g ξ‖ ^ 2) := by
    refine hlb.trans (Real.sqrt_le_sqrt (setIntegral_mono_on
      ((by fun_prop : Continuous fun ξ : E ↦
        (Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖)) ^ 2
        ).continuousOn.integrableOn_compact (isCompact_closedBall 0 1))
      ((hg_cont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1))
      measurableSet_closedBall fun ξ _ ↦ ?_))
    dsimp only [g]; rw [Complex.norm_real, Real.norm_eq_abs, lowFreqTerm₀_zero, sq_abs,
      mul_pow ((2 * Real.pi) ^ ((n : ℝ) / 2) - 1)]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (two_pi_rpow_half_sub_one_ge hn))
  have hint_eq : (∫ ξ in B, ‖(waveKernel₀ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ -
        lowFreqProfileARaw₀ 0 u₀ t ξ‖ ^ 2) = ∫ ξ in B, ‖f ξ - g ξ‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_closedBall fun ξ _ ↦ by rw [hdiff_eq ξ]
  dsimp only [E, B, u₀] at hrev hf_ub hg_lb hint_eq; rw [hint_eq]; linarith

private lemma not_tendsto_zero_of_eventually_ge {n : ℕ} {c : ℝ} (hc : 0 < c) {F : ℝ → ℝ}
    (hlb : ∀ᶠ t : ℝ in atTop, c * t ^ (-(n : ℝ) / 8) ≤ F t) :
    ¬ Tendsto (fun t : ℝ ↦ t ^ ((n : ℝ) / 8) * F t) atTop (𝓝 0) := fun htend ↦ by
  have hev : ∀ᶠ t : ℝ in atTop, False := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlb, htend.eventually (Iio_mem_nhds hc)]
      with t ht h1 h2
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le ((n : ℝ) / 8))
    rw [← mul_assoc, mul_comm (t ^ ((n : ℝ) / 8)) c, mul_assoc, ← Real.rpow_add ht,
      show (n : ℝ) / 8 + -(n : ℝ) / 8 = 0 by ring, Real.rpow_zero, mul_one] at hmul
    linarith
  exact hev.exists.choose_spec

/-- Refutation of the unnormalized low-frequency $E_0$-profile limit on the Gaussian
$u_0(x) = e^{-\|x\|^2/2} \in L^{1,0}(\mathbb{R}^n)$ ($n \ge 1$). -/
theorem not_tendsto_waveKernel₀_sub_lowFreqProfileARaw₀ {n : ℕ} (hn : 1 ≤ n) :
    let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)
    MemL1Weighted n 0 u₀ ∧
      ¬ Tendsto (fun t : ℝ ↦ t ^ ((n : ℝ) / 8) *
          Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖(waveKernel₀ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ -
              lowFreqProfileARaw₀ 0 u₀ t ξ‖ ^ 2))
        atTop (𝓝 0) := by
  obtain ⟨c, hc_pos, hlb⟩ := eventually_l2_closedBall_waveKernel₀_gaussian_sub_raw_ge hn
  exact ⟨memL1Weighted_gaussian n 0, not_tendsto_zero_of_eventually_ge hc_pos hlb⟩

/-- Refutation of the unnormalized low-frequency $E_0$-profile upper bound at $\gamma = 1$ in
every dimension $n \ge 1$. -/
theorem exists_counterexample_unnormalized_waveKernel₀_upper {n : ℕ} (hn : 1 ≤ n) :
    ∃ u₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      MemL1Weighted n 1 u₀ ∧
        ¬ ∃ C > 0, ∀ t ≥ (0 : ℝ),
          Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖(waveKernel₀ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ -
              lowFreqProfileARaw₀ ⌊(1 : ℝ)⌋₊ u₀ t ξ‖ ^ 2) ≤
            C * l1WeightedNorm n 1 u₀ * (1 + t) ^ (-(n : ℝ) / 8 - (1 : ℝ) / 4) := by
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)
  refine ⟨u₀, memL1Weighted_gaussian n 1, fun ⟨C, hC_pos, hbd⟩ ↦ ?_⟩
  obtain ⟨c, hc_pos, hlb⟩ := eventually_l2_closedBall_waveKernel₀_gaussian_sub_raw_ge hn
  refine not_tendsto_zero_of_eventually_ge hc_pos hlb ?_
  have htend : Tendsto (fun t : ℝ ↦ C * l1WeightedNorm n 1 u₀ * t ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num)).const_mul _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact mul_nonneg (Real.rpow_nonneg ht _) (Real.sqrt_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hub := hbd t ht.le; dsimp only [u₀] at hub
  rw [Nat.floor_one] at hub; simp_rw [lowFreqProfileARaw₀_one_gaussian_eq] at hub
  have h1t : (1 + t) ^ (-(n : ℝ) / 8 - (1 : ℝ) / 4) ≤ t ^ (-(n : ℝ) / 8 - (1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine (mul_le_mul_of_nonneg_left (hub.trans (mul_le_mul_of_nonneg_left h1t
    (mul_nonneg hC_pos.le (l1WeightedNorm_nonneg n 1 u₀))))
    (Real.rpow_nonneg ht.le ((n : ℝ) / 8))).trans_eq ?_
  rw [mul_left_comm (t ^ ((n : ℝ) / 8)), ← Real.rpow_add ht]; congr 2; ring

private lemma rpow_le_lowFreqRate (n : ℕ) {t : ℝ} (ht : Real.exp 1 ≤ t) :
    t ^ (if n = 1 then (1 / 2 : ℝ) else if n = 2 then 0 else -(n : ℝ) / 8 + 1 / 4) ≤
      if n = 1 then Real.sqrt t else if n = 2 then Real.sqrt (Real.log t)
      else t ^ (-(n : ℝ) / 8 + 1 / 4) := by
  rcases eq_or_ne n 1 with rfl | hn1; · simp [Real.sqrt_eq_rpow]
  rcases eq_or_ne n 2 with rfl | hn2
  · simp only [hn1, ↓reduceIte, Real.rpow_zero]
    exact Real.one_le_sqrt.2 ((Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) ht))
  · simp [hn1, hn2]

private lemma eventually_l2_closedBall_waveKernel₁_gaussian_sub_raw_ge {n : ℕ} (hn : 1 ≤ n) :
    ∃ c > 0, ∀ᶠ t : ℝ in atTop,
      c * (if n = 1 then Real.sqrt t else if n = 2 then Real.sqrt (Real.log t)
            else t ^ (-(n : ℝ) / 8 + 1 / 4)) ≤
        Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖(waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x : EuclideanSpace ℝ (Fin n) ↦
              (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)) ξ -
            lowFreqProfileARaw₁ 0 (fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)) t ξ‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let B : Set E := Metric.closedBall 0 1
  let u₁ : E → ℝ := fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)
  let rate : ℝ → ℝ := fun t ↦ if n = 1 then Real.sqrt t else if n = 2 then Real.sqrt (Real.log t)
    else t ^ (-(n : ℝ) / 8 + 1 / 4)
  have hosc_lb : ∃ c₀ > 0, ∀ᶠ t : ℝ in atTop, c₀ * rate t ≤ Real.sqrt (∫ ξ in B,
      Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2)) := by
    rcases eq_or_ne n 1 with rfl | hn1
    · obtain ⟨C₁, hC₁, _, _, _, hev, _⟩ :=
        exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_fin_one
      exact ⟨_, Real.sqrt_pos.2 hC₁, hev.mono fun t ⟨h, _⟩ ↦ by
        simpa [rate, Real.sqrt_mul hC₁.le] using Real.sqrt_le_sqrt h⟩
    rcases eq_or_ne n 2 with rfl | hn2
    · obtain ⟨C₁, hC₁, _, _, _, hev, _⟩ :=
        exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_fin_two
      exact ⟨_, Real.sqrt_pos.2 hC₁, hev.mono fun t ⟨h, _⟩ ↦ by
        simpa [rate, Real.sqrt_mul hC₁.le] using Real.sqrt_le_sqrt h⟩
    obtain ⟨C₁, hC₁, _, _, _, hev, _⟩ :=
      exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_of_three_le n (by omega)
    refine ⟨_, Real.sqrt_pos.2 hC₁, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with t ht ⟨h, _⟩
    have hrt := Real.sqrt_le_sqrt h
    rw [Real.sqrt_mul hC₁.le, Real.sqrt_eq_rpow (t ^ _), ← Real.rpow_mul ht.le,
      show (-(n : ℝ) / 4 + 1 / 2) * (1 / 2) = -(n : ℝ) / 8 + 1 / 4 by ring] at hrt
    simpa [rate, hn1, hn2] using hrt
  obtain ⟨c₀, hc₀_pos, hosc⟩ := hosc_lb
  obtain ⟨C₁, hC₁_pos, hE₁⟩ := l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁_le hn
    (gamma_one_cond hn)
  set K : ℝ := C₁ * l1WeightedNorm n 1 u₁
  have hK_nn : 0 ≤ K := mul_nonneg hC₁_pos.le (l1WeightedNorm_nonneg n 1 u₁)
  set α : ℝ := if n = 1 then (1 / 2 : ℝ) else if n = 2 then 0 else -(n : ℝ) / 8 + 1 / 4
  have hα : -(n : ℝ) / 8 < α := by
    dsimp only [α]; split_ifs <;> linarith [(Nat.cast_pos (α := ℝ)).2 hn]
  have herr_o : ∀ᶠ t : ℝ in atTop, K * (1 + t) ^ (-(n : ℝ) / 8) ≤ (c₀ / 2) * rate t := by
    have htend : Tendsto (fun t : ℝ ↦ K * t ^ (-(α - -(n : ℝ) / 8))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by linarith)).const_mul K
    filter_upwards [eventually_ge_atTop (Real.exp 1),
      htend.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < c₀ / 2))] with t ht hle
    have ht_pos : 0 < t := (Real.exp_pos 1).trans_le ht
    have h1t : (1 + t) ^ (-(n : ℝ) / 8) ≤ t ^ (-(n : ℝ) / 8) :=
      Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hsplit : K * t ^ (-(n : ℝ) / 8) = (K * t ^ (-(α - -(n : ℝ) / 8))) * t ^ α := by
      symm; rw [mul_assoc, ← Real.rpow_add ht_pos]; congr 2; ring
    exact (mul_le_mul_of_nonneg_left h1t hK_nn).trans (hsplit.trans_le
      (mul_le_mul hle (rpow_le_lowFreqRate n ht) (Real.rpow_nonneg ht_pos.le _) (by positivity)))
  refine ⟨c₀ / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hosc, herr_o] with t ht1 hlb herr
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  let f : E → ℂ := fun ξ ↦ (waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₁ x : ℂ)) ξ -
    lowFreqProfileA₁ 1 u₁ t ξ
  let g : E → ℂ := fun ξ ↦ ((((2 * Real.pi) ^ ((n : ℝ) / 2) - 1) * lowFreqTerm₁ 0 t ξ : ℝ) : ℂ)
  have hdiff_eq : ∀ ξ : E, (waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₁ x : ℂ)) ξ -
      lowFreqProfileARaw₁ 0 u₁ t ξ = f ξ - g ξ := fun ξ ↦ by
    dsimp only [f, g, u₁]; rw [lowFreqProfileA₁_one_gaussian_eq, lowFreqProfileARaw₁_zero_deg,
      lowFreqProfileBRaw₁_zero_eq, integral_gaussian_fun_eq, lowFreqTerm₁_zero]; push_cast; ring
  have hf_meas : Measurable f := by
    rw [show f = fun ξ : E ↦ (waveKernel₁ t ξ : ℂ) *
        Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2) - (lowFreqTerm₁ 0 t ξ : ℂ) from
      funext fun ξ ↦ by
        dsimp only [f, u₁]; rw [bochnerFourier_gaussian n, lowFreqProfileA₁_one_gaussian_eq]]
    simp_rw [lowFreqTerm₁_zero]
    exact ((Complex.continuous_ofReal.measurable.comp
      (continuous_waveKernel₁.comp (continuous_const.prodMk continuous_id)).measurable).mul
      (by fun_prop)).sub (by fun_prop)
  have hg_meas : Measurable g := by dsimp only [g]; simp_rw [lowFreqTerm₁_zero]; fun_prop
  obtain ⟨hf_int, hf_ub⟩ := hE₁ u₁ (memL1Weighted_gaussian n 1) t ht_pos.le
  simp only [Nat.floor_one, show -(n : ℝ) / 8 + 1 / 4 - 1 / 4 = -(n : ℝ) / 8 by ring]
    at hf_int hf_ub
  have hg_sq : ∀ ξ : E, ‖g ξ‖ ^ 2 = ((2 * Real.pi) ^ ((n : ℝ) / 2) - 1) ^ 2 *
      (Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2)) := fun ξ ↦ by
    dsimp only [g]; rw [Complex.norm_real, Real.norm_eq_abs, lowFreqTerm₁_zero, sq_abs, mul_pow,
      mul_pow, ← Real.exp_nat_mul, div_pow]; ring_nf
  have hg_int : IntegrableOn (fun ξ ↦ ‖g ξ‖ ^ 2) B volume :=
    ((integrableOn_closedBall_exp_mul_sin_sq_div_norm_sq n ht_pos.le 1).const_mul _).congr
      (.of_forall fun ξ ↦ (hg_sq ξ).symm)
  have hrev := l2_reverse_triangle
    ((memLp_two_iff_integrable_sq_norm hf_meas.aestronglyMeasurable).2 hf_int)
    ((memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable).2 hg_int)
  have hg_lb : c₀ * rate t ≤ Real.sqrt (∫ ξ in B, ‖g ξ‖ ^ 2) := by
    refine hlb.trans (Real.sqrt_le_sqrt ?_); simp_rw [hg_sq, integral_const_mul]
    exact le_mul_of_one_le_left (integral_nonneg fun _ ↦
      mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg _) (sq_nonneg _)))
      (one_le_pow₀ (two_pi_rpow_half_sub_one_ge hn))
  have hint_eq : (∫ ξ in B, ‖(waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₁ x : ℂ)) ξ -
        lowFreqProfileARaw₁ 0 u₁ t ξ‖ ^ 2) = ∫ ξ in B, ‖f ξ - g ξ‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_closedBall fun ξ _ ↦ by rw [hdiff_eq ξ]
  dsimp only [E, B, K, f, u₁, rate] at hrev hf_ub hg_lb herr hint_eq; rw [hint_eq]; linarith

private lemma not_eventually_le_pow_of_rate {n : ℕ} {β : ℝ}
    (hβ : β < if n = 1 then 1 / 2 else if n = 2 then 0 else -(n : ℝ) / 8 + 1 / 4) {F : ℝ → ℝ}
    (hF : ∃ c > 0, ∀ᶠ t : ℝ in atTop,
      c * (if n = 1 then Real.sqrt t else if n = 2 then Real.sqrt (Real.log t)
            else t ^ (-(n : ℝ) / 8 + 1 / 4)) ≤ F t) :
    ¬ ∃ C > 0, ∀ᶠ t : ℝ in atTop, F t ≤ C * t ^ β := by
  rintro ⟨C, hC_pos, hC⟩; obtain ⟨c, hc_pos, hlb⟩ := hF
  set α : ℝ := if n = 1 then (1 / 2 : ℝ) else if n = 2 then 0 else -(n : ℝ) / 8 + 1 / 4
  have htend : Tendsto (fun t : ℝ ↦ (C / c) * t ^ (-(α - β))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by linarith)).const_mul (C / c)
  have hev : ∀ᶠ t : ℝ in atTop, False := by
    filter_upwards [eventually_ge_atTop (Real.exp 1), hlb, hC,
      htend.eventually (Iio_mem_nhds one_pos)] with t ht h1 h2 h3
    have ht_pos : 0 < t := (Real.exp_pos 1).trans_le ht
    have hα_le : c * t ^ α ≤ F t :=
      (mul_le_mul_of_nonneg_left (rpow_le_lowFreqRate n ht) hc_pos.le).trans h1
    have hdiv : (1 : ℝ) ≤ (C / c) * t ^ (-(α - β)) := by
      rw [neg_sub, Real.rpow_sub ht_pos, div_mul_div_comm,
        one_le_div (mul_pos hc_pos (Real.rpow_pos_of_pos ht_pos _))]
      exact hα_le.trans h2
    linarith
  exact hev.exists.choose_spec

private lemma neg_eighth_lt_lowFreqRate {n : ℕ} (hn : 1 ≤ n) :
    -(n : ℝ) / 8 < if n = 1 then 1 / 2 else if n = 2 then 0 else -(n : ℝ) / 8 + 1 / 4 := by
  split_ifs <;> linarith [(Nat.cast_pos (α := ℝ)).2 hn]

private lemma neg_eighth_sub_quarter_lt_lowFreqRate {n : ℕ} (hn : 1 ≤ n) :
    -(n : ℝ) / 8 - 1 / 4 <
      if n = 1 then 1 / 2 else if n = 2 then 0 else -(n : ℝ) / 8 + 1 / 4 := by
  linarith [neg_eighth_lt_lowFreqRate hn]

/-- Refutation of the unnormalized low-frequency $E_1$-profile limit at $\gamma = 1$ in every
dimension $n \ge 1$. -/
theorem not_tendsto_waveKernel₁_sub_lowFreqProfileARaw₁ {n : ℕ} (hn : 1 ≤ n) :
    let u₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)
    ((n = 1 ∧ (1 / 2 : ℝ) < 1) ∨ (n = 2 ∧ (0 : ℝ) < 1) ∨ (3 ≤ n ∧ (0 : ℝ) ≤ 1)) ∧
      MemL1Weighted n 1 u₁ ∧
      ¬ Tendsto (fun t : ℝ ↦ t ^ ((n : ℝ) / 8 - 1 / 4 + (1 : ℝ) / 4) *
          Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖(waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₁ x : ℂ)) ξ -
              lowFreqProfileARaw₁ ⌊(1 : ℝ)⌋₊ u₁ t ξ‖ ^ 2))
        atTop (𝓝 0) := by
  refine ⟨gamma_one_cond hn, memL1Weighted_gaussian n 1, fun htend ↦ ?_⟩
  obtain ⟨c, hc_pos, hlb⟩ := eventually_l2_closedBall_waveKernel₁_gaussian_sub_raw_ge hn
  refine not_eventually_le_pow_of_rate (neg_eighth_lt_lowFreqRate hn) ⟨c, hc_pos, hlb⟩
    ⟨1, one_pos, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), htend.eventually (Iio_mem_nhds one_pos)]
    with t ht hlt
  rw [Nat.floor_one, show (n : ℝ) / 8 - 1 / 4 + (1 : ℝ) / 4 = (n : ℝ) / 8 by ring] at hlt
  simp_rw [lowFreqProfileARaw₁_one_gaussian_eq] at hlt; rw [one_mul]
  have hmul := mul_le_mul_of_nonneg_left hlt.le (Real.rpow_nonneg ht.le (-(n : ℝ) / 8))
  rwa [← mul_assoc, ← Real.rpow_add ht, show -(n : ℝ) / 8 + (n : ℝ) / 8 = 0 by ring,
    Real.rpow_zero, one_mul, mul_one] at hmul

/-- Refutation of the unnormalized low-frequency $E_1$-profile upper bound at $\gamma = 1$ in
every dimension $n \ge 1$. -/
theorem exists_counterexample_unnormalized_waveKernel₁_upper {n : ℕ} (hn : 1 ≤ n) :
    ((n = 1 ∧ (1 / 2 : ℝ) < 1) ∨ (n = 2 ∧ (0 : ℝ) < 1) ∨ (3 ≤ n ∧ (0 : ℝ) ≤ 1)) ∧
      ∃ u₁ : EuclideanSpace ℝ (Fin n) → ℝ,
        MemL1Weighted n 1 u₁ ∧
          ¬ ∃ C > 0, ∀ t ≥ (0 : ℝ),
            Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
              ‖(waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₁ x : ℂ)) ξ -
                lowFreqProfileARaw₁ ⌊(1 : ℝ)⌋₊ u₁ t ξ‖ ^ 2) ≤
              C * l1WeightedNorm n 1 u₁ *
                (1 + t) ^ (-(n : ℝ) / 8 + 1 / 4 - (1 : ℝ) / 4) := by
  let u₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)
  refine ⟨gamma_one_cond hn, u₁, memL1Weighted_gaussian n 1, fun ⟨C, hC_pos, hbd⟩ ↦ ?_⟩
  obtain ⟨c, hc_pos, hlb⟩ := eventually_l2_closedBall_waveKernel₁_gaussian_sub_raw_ge hn
  refine not_eventually_le_pow_of_rate (neg_eighth_lt_lowFreqRate hn) ⟨c, hc_pos, hlb⟩
    ⟨C * l1WeightedNorm n 1 u₁ + 1, by
      linarith [mul_nonneg hC_pos.le (l1WeightedNorm_nonneg n 1 u₁)], ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hub := hbd t ht.le; dsimp only [u₁] at hub
  rw [Nat.floor_one, show -(n : ℝ) / 8 + 1 / 4 - (1 : ℝ) / 4 = -(n : ℝ) / 8 by ring] at hub
  simp_rw [lowFreqProfileARaw₁_one_gaussian_eq] at hub
  have h1t : (1 + t) ^ (-(n : ℝ) / 8) ≤ t ^ (-(n : ℝ) / 8) :=
    Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact hub.trans ((mul_le_mul_of_nonneg_left h1t
    (mul_nonneg hC_pos.le (l1WeightedNorm_nonneg n 1 u₁))).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.le _)))

end RawKernelCounterexamples

/-! ### 2. Mild-Solution Counterexamples to Unnormalized Upper Bounds -/

section UnnormalizedUpperCounterexamples

private lemma memL1Weighted_lp_zero (n : ℕ) (γ : ℝ) :
    MemL1Weighted n γ (⇑(0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) :=
  (memL1Weighted_zero n γ).congr_ae (Lp.coeFn_zero ℝ 2 volume).symm

private lemma memL1Weighted_gaussianLp (n : ℕ) (γ : ℝ) :
    MemL1Weighted n γ (⇑(gaussianLp n)) :=
  (memL1Weighted_gaussian n γ).congr_ae (coeFn_gaussianLp n).symm

private lemma l2_ball_zero_gaussian_mildWaveSol_eq (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(bochnerPlancherelReal n (mildWaveSol 0 (gaussianLp n) t)) ξ -
          ((∫ x, (gaussianLp n) x : ℝ) : ℂ) *
            ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ)‖ ^ 2 =
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x : EuclideanSpace ℝ (Fin n) ↦
            (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)) ξ -
          lowFreqProfileARaw₁ 0 (fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2)) t ξ‖ ^ 2 := by
  have hcongr : (fun x : EuclideanSpace ℝ (Fin n) ↦ ((gaussianLp n) x : ℂ)) =ᵐ[volume]
      fun x ↦ (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ) :=
    (coeFn_gaussianLp n).mono fun x hx ↦ by dsimp only; rw [hx]
  have hF1 : (⇑(bochnerPlancherelReal n (gaussianLp n)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      bochnerFourier (fun x : EuclideanSpace ℝ (Fin n) ↦ (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)) :=
    (coeFn_bochnerPlancherelReal_of_memL1Weighted le_rfl (memL1Weighted_gaussianLp n 0)).trans
      (.of_forall fun ξ ↦ by
        rw [bochnerFourier_eq_smul_fourier, bochnerFourier_eq_smul_fourier,
          Real.fourier_congr_ae hcongr])
  have hF0 : (⇑(bochnerPlancherelReal n (0 : Lp ℝ 2 (volume :
      Measure (EuclideanSpace ℝ (Fin n))))) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 0 := by
    rw [map_zero]; exact Lp.coeFn_zero ℂ 2 volume
  refine setIntegral_congr_ae measurableSet_closedBall ?_
  filter_upwards [bochnerPlancherelReal_mildWaveSol_ae (0 : Lp ℝ 2 volume) (gaussianLp n) ht,
    hF0, hF1] with ξ hsol h0 h1 _
  rw [hsol, waveFourierSol_eq_add, h0, Pi.zero_apply, mul_zero, zero_add, h1, integral_gaussianLp,
    lowFreqProfileARaw₁_zero_deg, lowFreqProfileBRaw₁_zero_eq, integral_gaussian_fun_eq]
  congr 2; push_cast; ring

private lemma not_exists_ball_zero_gaussian_le {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hβ : β < if n = 1 then 1 / 2 else if n = 2 then 0 else -(n : ℝ) / 8 + 1 / 4) :
    ¬ ∃ C > 0, ∀ᶠ t : ℝ in atTop,
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(bochnerPlancherelReal n (mildWaveSol 0 (gaussianLp n) t)) ξ -
          ((∫ x, (gaussianLp n) x : ℝ) : ℂ) *
            ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ)‖ ^ 2) ≤
        C * t ^ β := by
  obtain ⟨c, hc_pos, hlb⟩ := eventually_l2_closedBall_waveKernel₁_gaussian_sub_raw_ge hn
  refine not_eventually_le_pow_of_rate hβ ⟨c, hc_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), hlb] with t ht h1
  rwa [l2_ball_zero_gaussian_mildWaveSol_eq n ht]

private lemma not_exists_full_zero_gaussian_sub_le {n : ℕ} (hn : 1 ≤ n)
    {H : ℝ → EuclideanSpace ℝ (Fin n) → ℂ} (hH : ∀ t : ℝ, H t =ᵐ[volume] 0) {β : ℝ}
    (hβ : β < if n = 1 then 1 / 2 else if n = 2 then 0 else -(n : ℝ) / 8 + 1 / 4) :
    ¬ ∃ C > 0, ∀ᶠ t : ℝ in atTop,
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin n),
        ‖(bochnerPlancherelReal n (mildWaveSol 0 (gaussianLp n) t)) ξ -
          ((∫ x, (gaussianLp n) x : ℝ) : ℂ) *
            ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) -
          H t ξ‖ ^ 2) ≤
        C * t ^ β := by
  obtain ⟨c, hc_pos, hlb⟩ := eventually_l2_closedBall_waveKernel₁_gaussian_sub_raw_ge hn
  refine not_eventually_le_pow_of_rate hβ ⟨c, hc_pos, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlb] with t ht h1
  let E := EuclideanSpace ℝ (Fin n)
  let f : E → ℂ := ⇑(bochnerPlancherelReal n (mildWaveSol 0 (gaussianLp n) t))
  let g : E → ℂ := fun ξ ↦ ((∫ x, (gaussianLp n) x : ℝ) : ℂ) *
    ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ)
  have hf_int : Integrable (fun ξ : E ↦ ‖f ξ‖ ^ 2) volume :=
    (Lp.memLp (bochnerPlancherelReal n (mildWaveSol 0 (gaussianLp n) t))).integrable_norm_pow
      two_ne_zero
  have hg_int : Integrable (fun ξ : E ↦ ‖g ξ‖ ^ 2) volume :=
    ((integrable_exp_mul_sin_sq_div_norm_sq n ht).const_mul ((∫ x, (gaussianLp n) x) ^ 2)).congr
      (.of_forall fun ξ ↦ by
        dsimp only [g]
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, sq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul, div_pow]; ring_nf)
  have hsub_int : Integrable (fun ξ : E ↦ ‖f ξ - g ξ‖ ^ 2) volume :=
    ((hf_int.add hg_int).const_mul 2).mono'
      (((Lp.aestronglyMeasurable _).sub (by fun_prop)).norm.pow 2) (.of_forall fun ξ ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f ξ) (g ξ)) 2,
          sq_nonneg (‖f ξ‖ - ‖g ξ‖)])
  have heq : (∫ ξ : E, ‖f ξ - g ξ - H t ξ‖ ^ 2) = ∫ ξ : E, ‖f ξ - g ξ‖ ^ 2 :=
    integral_congr_ae ((hH t).mono fun ξ hξ ↦ by
      dsimp only at hξ ⊢; rw [hξ, Pi.zero_apply, sub_zero])
  exact (h1.trans_eq (congrArg Real.sqrt (l2_ball_zero_gaussian_mildWaveSol_eq n ht.le).symm)).trans
    ((Real.sqrt_le_sqrt (setIntegral_le_integral hsub_int
      (.of_forall fun _ ↦ sq_nonneg _))).trans_eq (congrArg Real.sqrt heq.symm))

private lemma highFreqProfileC_zero_zero_ae (n : ℕ)
    (u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ) :
    highFreqProfileC 0 (⇑(bochnerPlancherelReal n (0 : Lp ℝ 2 volume))) u₁hat t =ᵐ[volume] 0 := by
  rw [map_zero]
  filter_upwards [Lp.coeFn_zero ℂ 2 volume] with ξ hξ
  rw [highFreqProfileC_zero_deg, highFreqProfileD_even 0, hξ, Pi.zero_apply, mul_zero]

private lemma integral_lp_zero_eq (n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin n),
      (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) x = 0 := by
  rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 volume)]; simp

/-- Counterexample to the unnormalized first-order low-frequency upper bound in every dimension
$n \ge 1$. -/
theorem exists_counterexample_unnormalized_lowFreq_first_upper {n : ℕ} (hn : 1 ≤ n) :
    ∃ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemSobolevPaper n 1 u₀ ∧ MemL1Weighted n 0 (⇑u₀) ∧ MemL1Weighted n 1 (⇑u₁) ∧
        IsDampedWaveSolution n u₀ u₁ u ∧
        ¬ ∃ C > 0, ∀ᶠ t : ℝ in atTop,
          Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖(bochnerPlancherelReal n (u t)) ξ -
              ((∫ x, u₁ x : ℝ) : ℂ) *
                ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ)‖ ^ 2) ≤
            C * t ^ (-(n : ℝ) / 8) :=
  ⟨0, gaussianLp n, mildWaveSol 0 (gaussianLp n), memSobolevPaper_zero n 1,
    memL1Weighted_lp_zero n 0, memL1Weighted_gaussianLp n 1,
    isDampedWaveSolution_mildWaveSol (memSobolevPaper_zero n 1),
    not_exists_ball_zero_gaussian_le hn (neg_eighth_lt_lowFreqRate hn)⟩

/-- Counterexample to the unnormalized second-order low-frequency upper bound in every dimension
$n \ge 1$. -/
theorem exists_counterexample_unnormalized_lowFreq_second_upper {n : ℕ} (hn : 1 ≤ n) :
    ∃ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemSobolevPaper n 1 u₀ ∧ MemL1Weighted n 1 (⇑u₀) ∧ MemL1Weighted n 2 (⇑u₁) ∧
        IsDampedWaveSolution n u₀ u₁ u ∧
        ¬ ∃ C > 0, ∀ᶠ t : ℝ in atTop,
          Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖(bochnerPlancherelReal n (u t)) ξ -
              ((∫ x, u₁ x : ℝ) : ℂ) *
                ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) +
              Complex.I * ∑ j : Fin n, ((∫ x, x j * u₁ x : ℝ) : ℂ) *
                ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) * ξ j : ℝ) : ℂ) -
              ((∫ x, u₀ x : ℝ) : ℂ) *
                ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) : ℝ) : ℂ)‖ ^ 2) ≤
            C * t ^ (-(n : ℝ) / 8 - 1 / 4) := by
  refine ⟨0, gaussianLp n, mildWaveSol 0 (gaussianLp n), memSobolevPaper_zero n 1,
    memL1Weighted_lp_zero n 1, memL1Weighted_gaussianLp n 2,
    isDampedWaveSolution_mildWaveSol (memSobolevPaper_zero n 1), ?_⟩
  simp_rw [integral_coord_mul_gaussianLp_eq_zero, integral_lp_zero_eq n, Complex.ofReal_zero,
    zero_mul, Finset.sum_const_zero, mul_zero, add_zero, sub_zero]
  exact not_exists_ball_zero_gaussian_le hn (neg_eighth_sub_quarter_lt_lowFreqRate hn)

/-- Counterexample to the unnormalized critical-regularity global $L^2(\mathbb{R}^n)$ upper bound
at $l = n / 4 - 3 / 2$ ($n \ge 6$). -/
theorem exists_counterexample_unnormalized_global_critical_upper {n : ℕ} (hn : 6 ≤ n) :
    let l : ℝ := (n : ℝ) / 4 - 3 / 2
    0 ≤ l ∧
      ∃ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n (l + 1) u₀ ∧ MemSobolevPaper n l u₁ ∧
          MemL1Weighted n 0 (⇑u₀) ∧ MemL1Weighted n 1 (⇑u₁) ∧
          IsDampedWaveSolution n u₀ u₁ u ∧
          ¬ ∃ C > 0, ∀ᶠ t : ℝ in atTop,
            Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin n),
              ‖(bochnerPlancherelReal n (u t)) ξ -
                ((∫ x, u₁ x : ℝ) : ℂ) *
                  ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) -
                (Real.exp (-(t / ‖ξ‖ ^ 2)) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2) ≤
              C * t ^ (-(n : ℝ) / 8) := by
  have hl : 0 ≤ (n : ℝ) / 4 - 3 / 2 := by linarith [show (6 : ℝ) ≤ n from by exact_mod_cast hn]
  refine ⟨hl, 0, gaussianLp n, mildWaveSol 0 (gaussianLp n), memSobolevPaper_zero n _,
    memSobolevPaper_gaussian n hl, memL1Weighted_lp_zero n 0, memL1Weighted_gaussianLp n 1,
    isDampedWaveSolution_mildWaveSol (memSobolevPaper_zero n 1), ?_⟩
  refine not_exists_full_zero_gaussian_sub_le (by omega)
    (fun t ↦ by
      rw [map_zero]; filter_upwards [Lp.coeFn_zero ℂ 2 volume] with ξ hξ
      rw [hξ, Pi.zero_apply, mul_zero])
    (neg_eighth_lt_lowFreqRate (by omega))

/-- Counterexample to the unnormalized supercritical-regularity global $L^2(\mathbb{R}^n)$ upper
bound for $n / 4 - 3 / 2 < l$. -/
theorem exists_counterexample_unnormalized_global_supercritical_upper {n : ℕ} (hn : 1 ≤ n)
    {l : ℝ} (hl : 0 ≤ l) (hreg : (n : ℝ) / 4 - 3 / 2 < l) :
    ∃ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemSobolevPaper n (l + 1) u₀ ∧ MemSobolevPaper n l u₁ ∧
        MemL1Weighted n 0 (⇑u₀) ∧ MemL1Weighted n 1 (⇑u₁) ∧
        IsDampedWaveSolution n u₀ u₁ u ∧
        ¬ ∃ C > 0, ∀ᶠ t : ℝ in atTop,
          Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin n),
            ‖(bochnerPlancherelReal n (u t)) ξ -
              ((∫ x, u₁ x : ℝ) : ℂ) *
                ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ)‖ ^ 2) ≤
            C * t ^ (max (-(l + 1) / 2) (-(n : ℝ) / 8)) := by
  refine ⟨0, gaussianLp n, mildWaveSol 0 (gaussianLp n), memSobolevPaper_zero n _,
    memSobolevPaper_gaussian n hl, memL1Weighted_lp_zero n 0, memL1Weighted_gaussianLp n 1,
    isDampedWaveSolution_mildWaveSol (memSobolevPaper_zero n 1), ?_⟩
  have h0 := not_exists_full_zero_gaussian_sub_le (H := 0)
    (β := max (-(l + 1) / 2) (-(n : ℝ) / 8)) hn (fun _ ↦ Filter.EventuallyEq.rfl)
    (max_lt (by split_ifs <;> linarith) (neg_eighth_lt_lowFreqRate hn))
  simpa only [Pi.zero_apply, sub_zero] using h0

/-- Counterexample to the unnormalized first-order global upper bound with subtracted
high-frequency profile $C^0$ ($3 \le n \le 16$). -/
theorem exists_counterexample_unnormalized_highFreqSub_first_upper {n : ℕ} (hn3 : 3 ≤ n)
    (hn16 : n ≤ 16) :
    ((n : ℝ) - 16) / 12 ≤ (0 : ℕ) ∧
      ∃ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n 1 u₀ ∧ MemL1Weighted n 0 (⇑u₀) ∧ MemL1Weighted n 1 (⇑u₁) ∧
          IsDampedWaveSolution n u₀ u₁ u ∧
          ¬ ∃ C > 0, ∀ᶠ t : ℝ in atTop,
            Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin n),
              ‖(bochnerPlancherelReal n (u t)) ξ -
                ((∫ x, u₁ x : ℝ) : ℂ) *
                  ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) -
                highFreqProfileC 0 (⇑(bochnerPlancherelReal n u₀))
                  (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
              C * t ^ (-(n : ℝ) / 8) :=
  ⟨by push_cast; linarith [show (n : ℝ) ≤ 16 from Nat.cast_le.2 hn16],
    0, gaussianLp n, mildWaveSol 0 (gaussianLp n), memSobolevPaper_zero n 1,
    memL1Weighted_lp_zero n 0, memL1Weighted_gaussianLp n 1,
    isDampedWaveSolution_mildWaveSol (memSobolevPaper_zero n 1),
    not_exists_full_zero_gaussian_sub_le (by omega) (highFreqProfileC_zero_zero_ae n _)
      (neg_eighth_lt_lowFreqRate (by omega))⟩

/-- Counterexample to the unnormalized second-order global upper bound with subtracted
high-frequency profile $C^0$ ($3 \le n \le 14$). -/
theorem exists_counterexample_unnormalized_highFreqSub_second_upper {n : ℕ} (hn3 : 3 ≤ n)
    (hn14 : n ≤ 14) :
    ((n : ℝ) - 14) / 12 ≤ (0 : ℕ) ∧
      ∃ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n 1 u₀ ∧ MemL1Weighted n 1 (⇑u₀) ∧ MemL1Weighted n 2 (⇑u₁) ∧
          IsDampedWaveSolution n u₀ u₁ u ∧
          ¬ ∃ C > 0, ∀ᶠ t : ℝ in atTop,
            Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin n),
              ‖(bochnerPlancherelReal n (u t)) ξ -
                ((∫ x, u₁ x : ℝ) : ℂ) *
                  ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) +
                Complex.I * ∑ j : Fin n, ((∫ x, x j * u₁ x : ℝ) : ℂ) *
                  ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) * ξ j : ℝ) :
                    ℂ) -
                ((∫ x, u₀ x : ℝ) : ℂ) *
                  ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) : ℝ) : ℂ) -
                highFreqProfileC 0 (⇑(bochnerPlancherelReal n u₀))
                  (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
              C * t ^ (-(n : ℝ) / 8 - 1 / 4) := by
  refine ⟨by push_cast; linarith [show (n : ℝ) ≤ 14 from Nat.cast_le.2 hn14],
    0, gaussianLp n, mildWaveSol 0 (gaussianLp n), memSobolevPaper_zero n 1,
    memL1Weighted_lp_zero n 1, memL1Weighted_gaussianLp n 2,
    isDampedWaveSolution_mildWaveSol (memSobolevPaper_zero n 1), ?_⟩
  simp_rw [integral_coord_mul_gaussianLp_eq_zero, integral_lp_zero_eq n, Complex.ofReal_zero,
    zero_mul, Finset.sum_const_zero, mul_zero, add_zero, sub_zero]
  exact not_exists_full_zero_gaussian_sub_le (by omega) (highFreqProfileC_zero_zero_ae n _)
    (neg_eighth_sub_quarter_lt_lowFreqRate (by omega))

end UnnormalizedUpperCounterexamples

/-! ### 3. Counterexample to the Uncorrected $E_1$ High-Frequency Taylor Identity -/

section HighFreqE1TaylorCounterexample

private lemma deriv_highFreqAux₁_nonneg_of_mem {t : ℝ} {ξ : EuclideanSpace ℝ (Fin 1)}
    (ht0 : 0 ≤ t) (ht_le : t ≤ 1 / 4) (hξ : ‖ξ‖ = 2) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 8) :
    0 ≤ deriv (highFreqAux₁ t ξ) b := by
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; norm_num)
  have hb_pos : 0 < 1 - 4 * b := by linarith
  set s : ℝ := Real.sqrt (1 - 4 * b)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hb_pos
  have hs_sq : s ^ 2 = 1 - 4 * b := Real.sq_sqrt hb_pos.le
  have hs_gt : (1 / 2 : ℝ) < s := Real.lt_sqrt_of_sq_lt (by linarith)
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - 4 * x) (-4) b := by
    simpa using ((hasDerivAt_id b).const_mul 4).const_sub 1
  have hs_deriv : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - 4 * x)) (-2 / s) b := by
    refine ((Real.hasDerivAt_sqrt hb_pos.ne').comp b hsub).congr_deriv ?_
    dsimp only [s]; field_simp [hs_pos.ne']; ring
  have h1s : HasDerivAt (fun x : ℝ ↦ 1 + Real.sqrt (1 - 4 * x)) (-2 / s) b := by
    simpa using hs_deriv.const_add 1
  have hpsi : HasDerivAt highFreqPsi (4 / (s * (1 + s) ^ 2)) b := by
    rw [show highFreqPsi = fun x ↦ 2 / (1 + Real.sqrt (1 - 4 * x)) from funext highFreqPsi_def]
    refine ((hasDerivAt_const b (2 : ℝ)).div h1s (by positivity)).congr_deriv ?_
    simp only [zero_mul, zero_sub]
    field_simp [hs_pos.ne', (by positivity : 1 + s ≠ 0)]; ring
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi x))
      (Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b) *
        (-(t / ‖ξ‖ ^ 2) * (4 / (s * (1 + s) ^ 2)))) b :=
    (hpsi.const_mul (-(t / ‖ξ‖ ^ 2))).exp
  have hden : HasDerivAt (fun x : ℝ ↦ ‖ξ‖ ^ 4 * Real.sqrt (1 - 4 * x))
      (‖ξ‖ ^ 4 * (-2 / s)) b := hs_deriv.const_mul (‖ξ‖ ^ 4)
  have hfun : highFreqAux₁ t ξ = (fun x ↦ Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi x)) /
      (fun x ↦ ‖ξ‖ ^ 4 * Real.sqrt (1 - 4 * x)) := funext (highFreqAux₁_of_ne t hξ_ne)
  have hdiv := hexp.div hden (by positivity)
  rw [hfun, hdiv.deriv]
  have hquot : 4 / (s * (1 + s) ^ 2) ≤ 8 := by
    have hden_ge : (1 / 2 : ℝ) ≤ s * (1 + s) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (1 + s) ^ 2 := by nlinarith [hs_pos.le]
      nlinarith [hs_gt]
    rw [div_le_iff₀ (by positivity)]; linarith
  have hfrac : (t / ‖ξ‖ ^ 2) * (4 / (s * (1 + s) ^ 2)) ≤ 2 := by
    rw [hξ]; norm_num at ht_le ⊢
    nlinarith [div_nonneg ht0 (by norm_num : (0 : ℝ) ≤ 4)]
  have hexp_pos : 0 < Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b) := Real.exp_pos _
  have hnum_nn : 0 ≤ (Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b) *
      (-(t / ‖ξ‖ ^ 2) * (4 / (s * (1 + s) ^ 2)))) * (‖ξ‖ ^ 4 * s) -
      Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b) * (‖ξ‖ ^ 4 * (-2 / s)) := by
    have hid : (Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b) *
          (-(t / ‖ξ‖ ^ 2) * (4 / (s * (1 + s) ^ 2)))) * (‖ξ‖ ^ 4 * s) -
          Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b) * (‖ξ‖ ^ 4 * (-2 / s)) =
        Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b) * ‖ξ‖ ^ 4 * s *
          (2 / s ^ 2 - (t / ‖ξ‖ ^ 2) * (4 / (s * (1 + s) ^ 2))) := by
      field_simp [hs_pos.ne']; ring
    rw [hid]
    have h2s : 2 ≤ 2 / s ^ 2 := (le_div_iff₀ (sq_pos_of_pos hs_pos)).2
      (by nlinarith [sq_nonneg s])
    exact mul_nonneg (mul_nonneg (mul_nonneg hexp_pos.le (pow_nonneg (norm_nonneg ξ) 4))
      hs_pos.le) (by linarith)
  exact div_nonneg hnum_nn (sq_nonneg _)

/-- Counterexample to the uncorrected $E_1$ Taylor remainder identity (source lines 1880 and 1885):
for $j = 0$, $t = 1/100 > 0$, and $\|\xi\| = 2 \ge \sqrt{2}$, no $\theta \in [0, 1]$ satisfies the
literal formula with $\sum_{p=1}^0$ and $+ e^{\lambda_2 t} / \sqrt{|\xi|^8 - 4|\xi|^2}$. -/
theorem not_exists_taylor_highFreqTerm₁_uncorrected :
    ∃ (n : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)), 1 ≤ n ∧ 0 < t ∧ Real.sqrt 2 ≤ ‖ξ‖ ∧
      ¬ ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        waveKernel₁ t ξ - ∑ p ∈ Finset.Icc 1 0, highFreqTerm₁ p t ξ =
          ((Nat.factorial (0 + 1) : ℝ)⁻¹ *
            iteratedDeriv (0 + 1) (highFreqAux₁ t ξ) (θ * (‖ξ‖ ^ 6)⁻¹)) *
            (‖ξ‖ ^ (6 * 0 + 6))⁻¹ +
            Real.exp (dampedCharRoot₂ ξ * t) / Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) := by
  let ξ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
  have hnorm : ‖ξ‖ = 2 := by
    rw [EuclideanSpace.norm_eq]; norm_num [ξ]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgt : 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8 := by rw [hnorm]; norm_num
  have hrt2 : Real.sqrt 2 ≤ ‖ξ‖ := by
    rw [hnorm]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨1, 1 / 100, ξ, le_rfl, by norm_num, hrt2, ?_⟩
  rintro ⟨θ, hθ, heq⟩
  simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, sub_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_mul, mul_zero, zero_add,
    iteratedDeriv_one] at heq
  have hderiv_nn : 0 ≤ deriv (highFreqAux₁ (1 / 100) ξ) (θ * (‖ξ‖ ^ 6)⁻¹) :=
    deriv_highFreqAux₁_nonneg_of_mem (by norm_num) (by norm_num) hnorm
      (mul_nonneg hθ.1 (by positivity))
      (by rw [hnorm]; exact (mul_le_of_le_one_left (by positivity) hθ.2).trans (by norm_num))
  have hterm1_nn : 0 ≤ deriv (highFreqAux₁ (1 / 100) ξ) (θ * (‖ξ‖ ^ 6)⁻¹) * (‖ξ‖ ^ 6)⁻¹ :=
    mul_nonneg hderiv_nn (by positivity)
  have hsqrt_le : Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) ≤ 16 := by
    rw [hnorm]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt_pos : 0 < Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hroot2_ge : -16 ≤ dampedCharRoot₂ ξ := by
    have hsqrt_le2 : Real.sqrt ((2 : ℝ) ^ 8 - 4 * 2 ^ 2) ≤ 16 := hnorm ▸ hsqrt_le
    rw [dampedCharRoot₂_def, hnorm]
    norm_num at hsqrt_le2 ⊢
    linarith
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (dampedCharRoot₂ ξ * (1 / 100)) := by
    have h1 : (-1 / 2 : ℝ) ≤ dampedCharRoot₂ ξ * (1 / 100) := by linarith
    exact (by norm_num : (1 / 2 : ℝ) ≤ (-1 / 2 : ℝ) + 1).trans
      ((Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr h1))
  have hterm2_ge : (1 / 32 : ℝ) ≤
      Real.exp (dampedCharRoot₂ ξ * (1 / 100)) / Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) := by
    rw [le_div_iff₀ hsqrt_pos]; nlinarith
  have hlhs_le : waveKernel₁ (1 / 100) ξ ≤ 1 / 100 := by
    have h1 := waveKernel₁_le_t_mul_exp_root₁_of_gt (1 / 100) hgt
    have h2 : Real.exp (dampedCharRoot₁ ξ * (1 / 100)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (dampedCharRoot₁_nonpos ξ)
        (by norm_num))
    linarith
  linarith

end HighFreqE1TaylorCounterexample

end Papers.arxiv_1907_09299

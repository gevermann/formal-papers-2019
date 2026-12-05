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

public import Papers.arxiv_1907_09299.GlobalThresholds
public import Papers.arxiv_1907_09299.OptimalLowFreqSecond

import Papers.arxiv_1907_09299.AppendixBounds
import Papers.arxiv_1907_09299.LowFreqAsymptotics
import Papers.arxiv_1907_09299.MildSolutionUniqueness
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Section 6 Applications: High-Frequency Profile Subtraction in Low Regularity

Global $L^2(\mathbb{R}^n; \mathbb{C})$ two-sided asymptotic bounds obtained by subtracting the
high-frequency asymptotic profiles $C^k(t, \xi)$ (possibly together with leading first- and
second-order low-frequency profiles) for genuine mild solutions of
$u_{tt} - \Delta u + \Delta^2 u_t = 0$ on $\mathbb{R}^n$ ($n \ge 3$) with minimal low-regularity
data $(u_0, u_1) \in H^1(\mathbb{R}^n) \times L^2(\mathbb{R}^n)$, formalizing Section 6 of
`main.tex` (`arXiv:1907.09299`) under standard Lean axioms.

## Main declarations

* `l2_mildSol_sub_highFreqProfileC_le_of_three_le`,
  `exists_bounds_l2_mildSol_sub_highFreqProfileC_of_three_le`: Theorem 6.1,
  two-sided $t^{-n/8 + 1/4}$ bounds for $(n - 18)/12 \le k$.
* `exists_bounds_norm_mildSol_of_ge_threshold_of_three_le`,
  `exists_bounds_l2_mildSol_sub_highFreqProfileC_zero_of_seven_to_eighteen`,
  `exists_bounds_l2_mildSol_sub_highFreqProfileC_one_of_nineteen_to_thirty`: Remark 6.1
  physical-space comparison and explicit $k = 0$ ($7 \le n \le 18$) and
  $k = 1$ ($19 \le n \le 30$) cases.
* `exists_bounds_l2_mildSol_sub_lowFreqProfileA₁_zero_sub_highFreqProfileC`,
  `exists_bounds_l2_mildSol_sub_leading_sub_highFreqProfileC`: Theorem 6.2
  (normalized first-order global two-sided $t^{-n/8}$ bounds for $(n - 16)/12 \le k$).
* `exists_upper_and_explicit_lower_l2_mildSol_sub_secondOrder_sub_highFreqProfileC`,
  `exists_upper_and_explicit_lower_l2_mildSol_secondOrder_sub_highFreqProfileC`: Theorem 6.3
  (normalized second-order global two-sided $t^{-n/8 - 1/4}$ bounds with explicit
  lower-bound quadratic form `secondOrderMomentQuad` for $(n - 14)/12 \le k$).

## Formalization notes

* In Theorems 6.2–6.3 (source lines 2309–2397), the source omits the
  $(2\pi)^{-n/2}$ Fourier normalization factor from `momentPoly`; the normalized statements are
  proved here, while the literal unnormalized claims are refuted in
  `NormalizationCounterexamples.lean` and `NormalizationLowerCounterexamples.lean`.
-/

public section
noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_1907_09299

/-! ### 1. Exponential-vs-Polynomial and $L^2$ Splitting Helpers -/

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev CBall (n : ℕ) : Set (Euc n) := Metric.closedBall 0 1
private abbrev L2Euc (n : ℕ) := Lp ℝ 2 (volume : Measure (Euc n))

private lemma sqrt_add_le_app {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := Real.sqrt_le_iff.2 ⟨by positivity, by
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

private lemma exp_neg_div_eight_le_rpow_app {m : ℝ} (hm : 0 ≤ m) :
    ∃ K > 0, ∀ t ≥ (1 : ℝ), Real.exp (-t / 8) ≤ K * t ^ (-m) := by
  let K : ℝ := (8 : ℝ) ^ m * ((Nat.ceil m).factorial : ℝ)
  refine ⟨K, by dsimp only [K]; positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hfac := rpow_mul_exp_neg_le_factorial hm (by positivity : 0 ≤ t / 8)
  rw [Real.div_rpow ht_pos.le (by norm_num)] at hfac
  have h8 : (0 : ℝ) < (8 : ℝ) ^ m := Real.rpow_pos_of_pos (by norm_num) m
  have hmul : t ^ m * Real.exp (-t / 8) ≤ K := by
    rw [show -t / 8 = -(t / 8) by ring, show t ^ m = (8 : ℝ) ^ m * (t ^ m / (8 : ℝ) ^ m) by
      field_simp [h8.ne'], mul_assoc]
    exact mul_le_mul_of_nonneg_left hfac h8.le
  exact (by rw [mul_right_comm, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, one_mul] :
    Real.exp (-t / 8) = (t ^ m * Real.exp (-t / 8)) * t ^ (-m)).trans_le
    (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg ht_pos.le _))

private lemma exp_neg_div_eight_eventually_le_mul_rpow {m A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    ∀ᶠ t : ℝ in atTop, A * Real.exp (-t / 8) ≤ B * t ^ (-m) := by
  let p : ℝ := max 0 (m + 1)
  obtain ⟨K, hK_pos, hK⟩ := exp_neg_div_eight_le_rpow_app (m := p) (le_max_left 0 (m + 1))
  have htend : Tendsto (fun t : ℝ ↦ (A * K) * t⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (A * K)
  filter_upwards [eventually_ge_atTop (1 : ℝ), htend.eventually (Iic_mem_nhds hB)] with t ht hAK
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hp_le : t ^ (-p) ≤ t ^ (-(m + 1)) :=
    Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg (le_max_right 0 (m + 1)))
  have hexp : Real.exp (-t / 8) ≤ K * (t⁻¹ * t ^ (-m)) :=
    (hK t ht).trans ((mul_le_mul_of_nonneg_left hp_le hK_pos.le).trans_eq (by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]; congr 2; ring))
  exact (mul_le_mul_of_nonneg_left hexp hA).trans ((by ring :
    A * (K * (t⁻¹ * t ^ (-m))) = ((A * K) * t⁻¹) * t ^ (-m)).trans_le
    (mul_le_mul_of_nonneg_right hAK (Real.rpow_nonneg ht_pos.le _)))

private lemma sqrt_norm_sq_toLp_app {E : Type*} [MeasurableSpace E] {μ : Measure E} {f : E → ℂ}
    (hf : MemLp f 2 μ) : Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖hf.toLp f‖ := by
  rw [← MemLp.norm_toLp_sq hf, Real.sqrt_sq (norm_nonneg _)]

private lemma memLp_l2_add_le_app {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℂ}
    {a b : ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (ha : Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ a) (hb : Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ b) :
    MemLp (fun x ↦ f x + g x) 2 μ ∧ Real.sqrt (∫ x, ‖f x + g x‖ ^ 2 ∂μ) ≤ a + b := by
  have hm : MemLp (fun x ↦ f x + g x) 2 μ := hf.add hg
  have htoLp : hm.toLp (fun x ↦ f x + g x) = hf.toLp f + hg.toLp g := by
    ext1; filter_upwards [hm.coeFn_toLp, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
      hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3 h4; rw [h1, h2, Pi.add_apply, h3, h4]
  refine ⟨hm, ?_⟩; rw [sqrt_norm_sq_toLp_app hm, htoLp]
  exact (norm_add_le _ _).trans (by
    rw [← sqrt_norm_sq_toLp_app hf, ← sqrt_norm_sq_toLp_app hg]; linarith)

private lemma memLp_l2_sub_le_app {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℂ}
    {a b : ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (ha : Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ a) (hb : Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ b) :
    MemLp (fun x ↦ f x - g x) 2 μ ∧ Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ a + b := by
  have hneg : MemLp (fun x ↦ -g x) 2 μ := hg.neg
  simpa only [sub_eq_add_neg] using memLp_l2_add_le_app hf hneg ha
    (by simpa only [norm_neg] using hb)

private lemma sqrt_integral_le_sum_three_cover_app {n : ℕ} {S₁ S₂ S₃ : Set (Euc n)}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hS₃ : MeasurableSet S₃)
    (hcov : ∀ ξ : Euc n, ξ ∈ S₁ ∨ ξ ∈ S₂ ∨ ξ ∈ S₃)
    {g : Euc n → ℝ} (hg_nn : ∀ ξ, 0 ≤ g ξ) (hg_int : Integrable g volume) :
    Real.sqrt (∫ ξ, g ξ) ≤
      Real.sqrt (∫ ξ in S₁, g ξ) + Real.sqrt (∫ ξ in S₂, g ξ) + Real.sqrt (∫ ξ in S₃, g ξ) := by
  have h1 := hg_int.integrableOn (s := S₁).integrable_indicator hS₁
  have h2 := hg_int.integrableOn (s := S₂).integrable_indicator hS₂
  have h3 := hg_int.integrableOn (s := S₃).integrable_indicator hS₃
  have hpt : ∀ ξ, g ξ ≤ ((S₁.indicator g + S₂.indicator g) + S₃.indicator g) ξ := fun ξ ↦ by
    dsimp only [Pi.add_apply]; have i1 := Set.indicator_nonneg (s := S₁) (fun x _ ↦ hg_nn x) ξ
    have i2 := Set.indicator_nonneg (s := S₂) (fun x _ ↦ hg_nn x) ξ
    have i3 := Set.indicator_nonneg (s := S₃) (fun x _ ↦ hg_nn x) ξ
    rcases hcov ξ with hξ | hξ | hξ <;> simp only [Set.indicator_of_mem hξ] <;> linarith
  have j12 := integral_add h1 h2; have j123 := integral_add (h1.add h2) h3
  rw [integral_indicator hS₁, integral_indicator hS₂] at j12; rw [integral_indicator hS₃] at j123
  dsimp only [Pi.add_apply] at j12 j123
  have hm : ∫ ξ, g ξ ≤ (∫ ξ in S₁, g ξ) + (∫ ξ in S₂, g ξ) + ∫ ξ in S₃, g ξ :=
    (integral_mono hg_int ((h1.add h2).add h3) hpt).trans_eq
      (by dsimp only [Pi.add_apply]; rw [j123, j12])
  have hI1 : 0 ≤ ∫ ξ in S₁, g ξ := integral_nonneg hg_nn
  have hI2 : 0 ≤ ∫ ξ in S₂, g ξ := integral_nonneg hg_nn
  have hI3 : 0 ≤ ∫ ξ in S₃, g ξ := integral_nonneg hg_nn
  linarith [Real.sqrt_le_sqrt hm, sqrt_add_le_app (add_nonneg hI1 hI2) hI3,
    sqrt_add_le_app hI1 hI2]

private lemma l2_full_ge_closedBall_sub_app {n : ℕ} {M P : Euc n → ℂ}
    (hM : MemLp M 2 volume) (hP : MemLp P 2 volume) :
    Integrable (fun ξ ↦ ‖M ξ - P ξ‖ ^ 2) volume ∧
      Real.sqrt (∫ ξ in CBall n, ‖M ξ‖ ^ 2) - Real.sqrt (∫ ξ in CBall n, ‖P ξ‖ ^ 2) ≤
        Real.sqrt (∫ ξ, ‖M ξ - P ξ‖ ^ 2) := by
  have hsub_full : MemLp (fun ξ ↦ M ξ - P ξ) 2 volume := hM.sub hP
  refine ⟨hsub_full.integrable_norm_pow two_ne_zero, ?_⟩
  have hMb := hM.restrict (CBall n); have hPb := hP.restrict (CBall n)
  have hSb := hsub_full.restrict (CBall n)
  have htoLp : hSb.toLp (fun ξ ↦ M ξ - P ξ) = hMb.toLp M - hPb.toLp P := by
    ext1; filter_upwards [hSb.coeFn_toLp, Lp.coeFn_sub (hMb.toLp M) (hPb.toLp P),
      hMb.coeFn_toLp, hPb.coeFn_toLp] with ξ h1 h2 h3 h4; rw [h1, h2, Pi.sub_apply, h3, h4]
  have hrev : Real.sqrt (∫ ξ in CBall n, ‖M ξ‖ ^ 2) - Real.sqrt (∫ ξ in CBall n, ‖P ξ‖ ^ 2) ≤
      Real.sqrt (∫ ξ in CBall n, ‖M ξ - P ξ‖ ^ 2) := by
    rw [sqrt_norm_sq_toLp_app hMb, sqrt_norm_sq_toLp_app hPb, sqrt_norm_sq_toLp_app hSb, htoLp]
    have htri := norm_add_le (hMb.toLp M - hPb.toLp P) (hPb.toLp P)
    rw [sub_add_cancel] at htri; linarith
  exact hrev.trans (Real.sqrt_le_sqrt (setIntegral_le_integral
    (hsub_full.integrable_norm_pow two_ne_zero) (.of_forall fun _ ↦ sq_nonneg _)))

private lemma l2_cball_highFreqProfileC_le_app {n k : ℕ} {C_cb : ℝ} (u₀ u₁ : L2Euc n) {t : ℝ}
    (hcb : IntegrableOn (fun ξ ↦ ‖highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
        (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) (Metric.closedBall 0 (Real.sqrt 2)) volume ∧
      Real.sqrt (∫ ξ in Metric.closedBall 0 (Real.sqrt 2),
        ‖highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤ C_cb * (‖u₀‖ + ‖u₁‖) * Real.exp (-t / 8)) :
    Real.sqrt (∫ ξ in CBall n, ‖highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
        (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤ C_cb * (‖u₀‖ + ‖u₁‖) * Real.exp (-t / 8) :=
  (Real.sqrt_le_sqrt (setIntegral_mono_set hcb.1 (.of_forall fun _ ↦ sq_nonneg _)
    (Metric.closedBall_subset_closedBall
      (Real.le_sqrt_of_sq_le (by norm_num))).eventuallySubset)).trans hcb.2

private lemma ae_ne_zero_app {n : ℕ} (hn : 1 ≤ n) : ∀ᵐ ξ : Euc n ∂volume, ξ ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos (R := ℝ) (M := Euc n)
    (by simp only [finrank_euclideanSpace, Fintype.card_fin]; exact hn)
  rw [ae_iff]; simp [measure_singleton]

/-! ### 2. Exterior $L^2$ Tails for `lowFreqProfileB₀ 0` and `lowFreqProfileB₁ 1` -/

private lemma norm_lowFreqProfileB₀_zero_le {n : ℕ} {u₀ : Euc n → ℝ} (hu₀ : MemL1Weighted n 0 u₀)
    (t : ℝ) (ξ : Euc n) :
    ‖lowFreqProfileB₀ 0 u₀ t ξ‖ ≤
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n 0 u₀) *
        Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) := by
  rw [lowFreqProfileB₀_zero_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _)]
  have h1 : |Real.cos (t * ‖ξ‖)| ≤ 1 := Real.abs_cos_le_one _
  have h2 := abs_integral_le_l1WeightedNorm le_rfl hu₀
  calc Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * |Real.cos (t * ‖ξ‖)| *
          ((2 * Real.pi) ^ (-(n : ℝ) / 2) * |∫ x, u₀ x|)
      ≤ Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * 1 *
          ((2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n 0 u₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity) (by positivity)
    _ = ((2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n 0 u₀) *
          Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) := by ring

private lemma memLp_lowFreqProfileB₀_zero_app {n : ℕ} {u₀ : Euc n → ℝ}
    (hu₀ : MemL1Weighted n 0 u₀) {t : ℝ} (ht : 0 < t) :
    MemLp (lowFreqProfileB₀ 0 u₀ t) 2 volume := by
  have hm : AEStronglyMeasurable (lowFreqProfileB₀ 0 u₀ t) volume := by
    rw [funext (lowFreqProfileB₀_zero_eq u₀ t)]; fun_prop
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have hdom : Integrable (fun ξ : Euc n ↦
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n 0 u₀) ^ 2 *
        Real.exp (-t * ‖ξ‖ ^ 4)) volume :=
    (integrable_exp_neg_fourth n ht).const_mul _
  refine hdom.mono' (hm.norm.pow 2) (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_lowFreqProfileB₀_zero_le hu₀ t ξ) 2).trans_eq ?_
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring

private lemma norm_lowFreqProfileB₁_one_le {n : ℕ} {u₁ : Euc n → ℝ} (hu₁ : MemL1Weighted n 1 u₁)
    (t : ℝ) (ξ : Euc n) :
    ‖lowFreqProfileB₁ 1 u₁ t ξ‖ ≤
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (n : ℝ) * l1WeightedNorm n 1 u₁) *
        Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) := by
  rw [lowFreqProfileB₁_def, show (1 : ℕ) / 3 = 0 by decide, Finset.sum_range_one, Nat.mul_zero,
    Nat.sub_zero, lowFreqTerm₁_zero, momentPoly_one_deg hu₁ ξ, Complex.real_smul]
  have hpi_nn : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) := by positivity
  by_cases hξ : ξ = 0
  · subst hξ; simp only [PiLp.zero_apply, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero,
      norm_zero]
    have := l1WeightedNorm_nonneg n 1 u₁; positivity
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have hsum : ‖((Real.sin (t * ‖ξ‖) / ‖ξ‖ : ℝ) : ℂ) *
        ∑ j : Fin n, ((∫ x, x j * u₁ x : ℝ) : ℂ) * (ξ j : ℂ)‖ ≤
        (n : ℝ) * l1WeightedNorm n 1 u₁ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ l1WeightedNorm n 1 u₁)
        fun j _ ↦ ?_).trans_eq (by simp))
      rw [mul_comm (((Real.sin (t * ‖ξ‖) / ‖ξ‖ : ℝ) : ℂ)), mul_assoc, ← Complex.ofReal_mul,
        norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_div, abs_of_pos hξ_pos]
      have hcoord : |ξ j| / ‖ξ‖ ≤ 1 :=
        (div_le_one hξ_pos).2 (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ξ j)
      have hsin_c : |ξ j| * (|Real.sin (t * ‖ξ‖)| / ‖ξ‖) ≤ 1 := by
        rw [← mul_div_assoc, mul_comm |ξ j|, mul_div_assoc]
        simpa only [mul_one] using mul_le_mul (Real.abs_sin_le_one _) hcoord (by positivity)
          zero_le_one
      have hmom := abs_integral_coord_mul_le_l1WeightedNorm le_rfl hu₁ j
      simpa only [mul_one] using
        mul_le_mul hmom hsin_c (by positivity) (l1WeightedNorm_nonneg n 1 u₁)
    rw [show ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) *
        ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I *
          ∑ j : Fin n, ((∫ x, x j * u₁ x : ℝ) : ℂ) * (ξ j : ℂ))) =
        (((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          (-Complex.I)) * (((Real.sin (t * ‖ξ‖) / ‖ξ‖ : ℝ) : ℂ) *
          ∑ j : Fin n, ((∫ x, x j * u₁ x : ℝ) : ℂ) * (ξ j : ℂ)) by push_cast; ring,
      norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hpi_nn)]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

private lemma memLp_lowFreqProfileB₁_one_app {n : ℕ} {u₁ : Euc n → ℝ}
    (hu₁ : MemL1Weighted n 1 u₁) {t : ℝ} (ht : 0 < t) :
    MemLp (lowFreqProfileB₁ 1 u₁ t) 2 volume := by
  have hm : AEStronglyMeasurable (lowFreqProfileB₁ 1 u₁ t) volume := by
    rw [show lowFreqProfileB₁ 1 u₁ t = fun ξ ↦
        ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I *
            ∑ j : Fin n, ((∫ x, x j * u₁ x : ℝ) : ℂ) * (ξ j : ℂ))) from funext fun ξ ↦ by
      rw [lowFreqProfileB₁_def, show (1 : ℕ) / 3 = 0 by decide, Finset.sum_range_one, Nat.mul_zero,
        Nat.sub_zero, lowFreqTerm₁_zero, momentPoly_one_deg hu₁ ξ, Complex.real_smul]]
    exact ((Complex.continuous_ofReal.measurable.comp
      ((by fun_prop : Continuous fun ξ : Euc n ↦ Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4)).measurable.mul
        ((by fun_prop : Continuous fun ξ : Euc n ↦ Real.sin (t * ‖ξ‖)).measurable.div
          continuous_norm.measurable))).mul (measurable_const.mul (measurable_const.mul
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
        (Complex.continuous_ofReal.comp
          (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j))).measurable))).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have hdom : Integrable (fun ξ : Euc n ↦
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (n : ℝ) * l1WeightedNorm n 1 u₁) ^ 2 *
        Real.exp (-t * ‖ξ‖ ^ 4)) volume :=
    (integrable_exp_neg_fourth n ht).const_mul _
  refine hdom.mono' (hm.norm.pow 2) (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_lowFreqProfileB₁_one_le hu₁ t ξ) 2).trans_eq ?_
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring

private lemma l2_compl_ball_secondOrderProfile_le (n : ℕ) :
    ∃ C > 0, ∀ (u₀ u₁ : Euc n → ℝ), MemL1Weighted n 0 u₀ → MemL1Weighted n 1 u₁ →
      ∀ t ≥ (1 : ℝ),
        MemLp (fun ξ ↦ lowFreqProfileA₁ 1 u₁ t ξ + lowFreqProfileA₀ 0 u₀ t ξ) 2 volume ∧
        Real.sqrt (∫ ξ in (Metric.ball 0 1)ᶜ,
          ‖lowFreqProfileA₁ 1 u₁ t ξ + lowFreqProfileA₀ 0 u₀ t ξ‖ ^ 2) ≤
          C * (l1WeightedNorm n 0 u₀ + l1WeightedNorm n 1 u₁) * Real.exp (-t / 4) := by
  obtain ⟨C₀, hC₀_pos, hA₀⟩ := l2_compl_ball_lowFreqProfileA₁_zero_le n
  obtain ⟨C_tail, hC_tail_pos, hC_tail⟩ := integral_compl_ball_exp_neg_fourth_le n zero_lt_one
  let C_b : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * (n + 1 : ℝ) * Real.sqrt C_tail
  let C : ℝ := C₀ + 2 * C_b
  refine ⟨C, by dsimp only [C, C_b]; positivity, fun u₀ u₁ hu₀ hu₁ t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hmA₀ := memLp_lowFreqProfileA₁_zero u₁ ht_pos
  have hmB₁ := memLp_lowFreqProfileB₁_one_app hu₁ ht_pos
  have hmB₀ := memLp_lowFreqProfileB₀_zero_app hu₀ ht_pos
  have hmem_all : MemLp (fun ξ ↦ lowFreqProfileA₁ 1 u₁ t ξ + lowFreqProfileA₀ 0 u₀ t ξ)
      2 volume := ((hmA₀.add hmB₁).add hmB₀).ae_eq (.of_forall fun ξ ↦ by
    dsimp only [Pi.add_apply]; rw [lowFreqProfileA₁_succ, lowFreqProfileA₀_zero_deg])
  refine ⟨hmem_all, ?_⟩
  let S : Set (Euc n) := (Metric.ball 0 1)ᶜ
  have hS_eq : S = {ξ : Euc n | 1 ≤ ‖ξ‖} := by ext ξ; simp [S, Metric.mem_ball, dist_zero_right]
  have htail_bd {f : Euc n → ℂ} {W : ℝ} (hW : 0 ≤ W) (hmf : MemLp f 2 volume)
      (hpt : ∀ ξ : Euc n, ‖f ξ‖ ≤
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) * W) * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4)) :
      Real.sqrt (∫ ξ in S, ‖f ξ‖ ^ 2) ≤
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) * W * Real.sqrt C_tail) * Real.exp (-t / 4) := by
    have hsq_le : ∫ ξ in S, ‖f ξ‖ ^ 2 ≤
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * W * Real.sqrt C_tail) * Real.exp (-t / 4)) ^ 2 := by
      have hint_exp : IntegrableOn (fun ξ : Euc n ↦ Real.exp (-1 * t * ‖ξ‖ ^ 4)) S volume := by
        rw [hS_eq]
        have hbase : IntegrableOn (fun ξ : Euc n ↦ Real.exp (-t * ‖ξ‖ ^ 4))
            {ξ : Euc n | 1 ≤ ‖ξ‖} volume := (integrable_exp_neg_fourth n ht_pos).integrableOn
        exact hbase.congr_fun (fun _ _ ↦ by simp only [neg_one_mul])
          (isClosed_le continuous_const continuous_norm).measurableSet
      have hmono := setIntegral_mono_on (hmf.integrable_norm_pow two_ne_zero).integrableOn
        (hint_exp.const_mul _) measurableSet_ball.compl fun ξ _ ↦ by
          refine (pow_le_pow_left₀ (norm_nonneg _) (hpt ξ) 2).trans_eq ?_
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
      rw [integral_const_mul, hS_eq] at hmono
      rw [hS_eq]
      refine (hmono.trans (mul_le_mul_of_nonneg_left (hC_tail t ht) (sq_nonneg _))).trans_eq ?_
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC_tail_pos.le, sq (Real.exp _), ← Real.exp_add]
      rw [show (-t / 4 + -t / 4 : ℝ) = -(1 / 2) * t by ring]; ring
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  have hB₁_bd : Real.sqrt (∫ ξ in S, ‖lowFreqProfileB₁ 1 u₁ t ξ‖ ^ 2) ≤
      C_b * l1WeightedNorm n 1 u₁ * Real.exp (-t / 4) := by
    have h1 := htail_bd (mul_nonneg (Nat.cast_nonneg n) (l1WeightedNorm_nonneg n 1 u₁)) hmB₁
      (fun ξ ↦ (norm_lowFreqProfileB₁_one_le hu₁ t ξ).trans_eq (by ring))
    have h1_nn := l1WeightedNorm_nonneg n 1 u₁
    have hle : (n : ℝ) * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n 1 u₁ *
        Real.sqrt C_tail * Real.exp (-t / 4)) ≤
        (n + 1 : ℝ) * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n 1 u₁ *
        Real.sqrt C_tail * Real.exp (-t / 4)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (h1.trans_eq (by ring)).trans (hle.trans_eq (by dsimp only [C_b]; ring))
  have hB₀_bd : Real.sqrt (∫ ξ in S, ‖lowFreqProfileB₀ 0 u₀ t ξ‖ ^ 2) ≤
      C_b * l1WeightedNorm n 0 u₀ * Real.exp (-t / 4) := by
    have h1 := htail_bd (l1WeightedNorm_nonneg n 0 u₀) hmB₀ (norm_lowFreqProfileB₀_zero_le hu₀ t)
    have h0_nn := l1WeightedNorm_nonneg n 0 u₀
    have hle : (1 : ℝ) * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n 0 u₀ *
        Real.sqrt C_tail * Real.exp (-t / 4)) ≤
        (n + 1 : ℝ) * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n 0 u₀ *
        Real.sqrt C_tail * Real.exp (-t / 4)) :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    exact (h1.trans_eq (by ring)).trans (hle.trans_eq (by dsimp only [C_b]; ring))
  have hA₀_bd := (hA₀ u₁ (hu₁.mono zero_le_one) t ht).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (l1WeightedNorm_mono zero_le_one hu₁) hC₀_pos.le)
    (Real.exp_pos _).le)
  have h1 := memLp_l2_add_le_app (hmA₀.restrict S) (hmB₁.restrict S) hA₀_bd hB₁_bd
  have h2 := (memLp_l2_add_le_app h1.1 (hmB₀.restrict S) h1.2 hB₀_bd).2
  simp_rw [← lowFreqProfileA₁_succ, ← lowFreqProfileA₀_zero_deg] at h2
  have h0_nn := l1WeightedNorm_nonneg n 0 u₀; have h1_nn := l1WeightedNorm_nonneg n 1 u₁
  have he_pos := (Real.exp_pos (-t / 4)).le
  have hCb_nn : 0 ≤ C_b := by dsimp only [C_b]; positivity
  have h1_0 : C₀ * l1WeightedNorm n 1 u₁ * Real.exp (-t / 4) ≤
      C₀ * (l1WeightedNorm n 0 u₀ + l1WeightedNorm n 1 u₁) * Real.exp (-t / 4) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h0_nn)
      hC₀_pos.le) he_pos
  have h2_0 : C_b * l1WeightedNorm n 1 u₁ * Real.exp (-t / 4) ≤
      C_b * (l1WeightedNorm n 0 u₀ + l1WeightedNorm n 1 u₁) * Real.exp (-t / 4) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h0_nn)
      hCb_nn) he_pos
  have h2_1 : C_b * l1WeightedNorm n 0 u₀ * Real.exp (-t / 4) ≤
      C_b * (l1WeightedNorm n 0 u₀ + l1WeightedNorm n 1 u₁) * Real.exp (-t / 4) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h1_nn)
      hCb_nn) he_pos
  exact (h2.trans (add_le_add (add_le_add h1_0 h2_0) h2_1)).trans_eq
    (by dsimp only [C]; ring)

/-! ### 3. Theorem 6.1 and Remark 6.1 -/

/-- Global upper bound of Theorem 6.1 for all $t \ge 1$ when $n \ge 3$ and
$(n - 18) / 12 \le k$: $\|\widehat{u(t)} - C^k(t)\|_{L^2(\mathbb{R}^n)} \le C I^{0,0}(u_0, u_1)
t^{-n/8 + 1/4}$. -/
theorem l2_mildSol_sub_highFreqProfileC_le_of_three_le {n k : ℕ} (hn : 3 ≤ n)
    (hk : ((n : ℝ) - 18) / 12 ≤ (k : ℝ)) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemSobolevPaper n 1 u₀ → MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) →
      IsDampedWaveSolution n u₀ u₁ u → ∀ t ≥ 1,
      Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) volume ∧
      Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ -
        highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
        C * dataNormI n 0 0 u₀ u₁ * t ^ (-(n : ℝ) / 8 + 1 / 4) := by
  let S₁ : Set (Euc n) := CBall n
  let S₂ : Set (Euc n) := {ξ | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt 2}
  let S₃ : Set (Euc n) := {ξ | Real.sqrt 2 ≤ ‖ξ‖}
  have hS₂ : MeasurableSet S₂ := ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)).measurableSet
  have hS₃ : MeasurableSet S₃ := (isClosed_le continuous_const continuous_norm).measurableSet
  have hcov : ∀ ξ : Euc n, ξ ∈ S₁ ∨ ξ ∈ S₂ ∨ ξ ∈ S₃ := fun ξ ↦ by
    rcases le_or_gt ‖ξ‖ 1 with h1 | h1; · exact Or.inl (mem_closedBall_zero_iff.2 h1)
    rcases le_or_gt ‖ξ‖ (Real.sqrt 2) with h2 | h2
    exacts [Or.inr (Or.inl ⟨h1.le, h2⟩), Or.inr (Or.inr h2.le)]
  obtain ⟨C_low, hC_low, hlow⟩ := l2_closedBall_mildSol_le_of_three_le hn
  obtain ⟨C_high, hC_high, hhigh⟩ := l2_highFreq_mildSol_sub_highFreqProfileC_le n le_rfl k
  obtain ⟨C_cb, hC_cb, hcb⟩ := l2_closedBall_sqrt_two_highFreqProfileC_le n k
  obtain ⟨C_mid, hC_mid, hmid⟩ := l2_midShell_mildSol_le n
  have hβ_nn : 0 ≤ (n : ℝ) / 8 - 1 / 4 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨K_exp, hK_exp, hexp⟩ := exp_neg_div_eight_le_rpow_app hβ_nn
  let C : ℝ := (C_low + C_high) + (2 * C_cb + C_mid) * K_exp
  refine ⟨C, by dsimp only [C]; positivity, fun u₀ u₁ u hu₀ hu₀_w hu₁_w hu t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hmU : MemLp (⇑(bochnerPlancherelReal n (u t))) 2 volume := Lp.memLp _
  have hmP := memLp_highFreqProfileC_of_pos k u₀ u₁ ht_pos
  have hint_tot := (hmU.sub hmP).integrable_norm_pow two_ne_zero
  refine ⟨hint_tot, ?_⟩
  have hP_sub {S : Set (Euc n)} (hsub : S ⊆ Metric.closedBall (0 : Euc n) (Real.sqrt 2)) :=
    (Real.sqrt_le_sqrt (setIntegral_mono_set (hcb u₀ u₁ t ht).1
      (.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset)).trans (hcb u₀ u₁ t ht).2
  have hS₁_bd := (memLp_l2_sub_le_app (hmU.restrict S₁) (hmP.restrict S₁)
    (hlow u₀ u₁ u hu₀ hu₀_w hu₁_w hu t ht).2
    (hP_sub (Metric.closedBall_subset_closedBall (Real.le_sqrt_of_sq_le (by norm_num))))).2
  have hS₂_bd := (memLp_l2_sub_le_app (hmU.restrict S₂) (hmP.restrict S₂)
    ((hmid u₀ u₁ u hu₀ hu t ht_pos.le).2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith : -t / 4 ≤ -t / 8)) (mul_nonneg hC_mid.le (by positivity))))
    (hP_sub fun _ hξ ↦ mem_closedBall_zero_iff.2 hξ.2)).2
  have hS₃_bd := (hhigh u₀ u₁ u (by simpa only [zero_add] using hu₀)
    ((memSobolevPaper_zero_iff n u₁).2 trivial) hu t ht_pos.le).2
  have hexp_t : Real.exp (-t / 8) ≤ K_exp * t ^ (-(n : ℝ) / 8 + 1 / 4) := by
    simpa only [show -((n : ℝ) / 8 - 1 / 4) = -(n : ℝ) / 8 + 1 / 4 by ring] using hexp t ht
  have hrate_h : (1 + t) ^ (-(0 + 3 * (k : ℝ) + 4) / 2) ≤ t ^ (-(n : ℝ) / 8 + 1 / 4) := by
    have h1t : (1 + t) ^ (-(0 + 3 * (k : ℝ) + 4) / 2) ≤ t ^ (-(0 + 3 * (k : ℝ) + 4) / 2) :=
      Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact h1t.trans (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
  have hU_sum : ‖u₀‖ + ‖u₁‖ ≤ dataNormI n 0 0 u₀ u₁ := by
    have := norm_le_dataNormI (by simpa only [zero_add] using hu₀)
      ((memSobolevPaper_zero_iff n u₁).2 trivial) 0
    rw [dataNormI_def] at this ⊢
    have h1 : ‖u₀‖ ≤ sobolevNorm n (0 + 1) u₀ := norm_toLp_le_sobolevNorm (by simpa using hu₀)
    have h2 : ‖u₁‖ ≤ sobolevNorm n 0 u₁ :=
      norm_toLp_le_sobolevNorm ((memSobolevPaper_zero_iff n u₁).2 trivial)
    linarith [l1WeightedNorm_nonneg n 0 (⇑u₀), l1WeightedNorm_nonneg n (0 + 1) (⇑u₁)]
  have hS_sum : sobolevNorm n (0 + 1) u₀ + sobolevNorm n 0 u₁ ≤ dataNormI n 0 0 u₀ u₁ := by
    rw [dataNormI_def]
    linarith [l1WeightedNorm_nonneg n 0 (⇑u₀), l1WeightedNorm_nonneg n (0 + 1) (⇑u₁)]
  have hW_sum : l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁) ≤ dataNormI n 0 0 u₀ u₁ := by
    rw [dataNormI_def, zero_add]
    linarith [sobolevNorm_nonneg n 1 u₀, sobolevNorm_nonneg n 0 u₁]
  have hsum := (sqrt_integral_le_sum_three_cover_app measurableSet_closedBall hS₂ hS₃ hcov
    (fun _ ↦ sq_nonneg _) hint_tot).trans (add_le_add (add_le_add hS₁_bd hS₂_bd) hS₃_bd)
  have hI_nn := dataNormI_nonneg n 0 0 u₀ u₁
  have ht_rpow_nn : 0 ≤ t ^ (-(n : ℝ) / 8 + 1 / 4) := Real.rpow_nonneg ht_pos.le _
  have hb1 : C_low * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) *
      t ^ (-(n : ℝ) / 8 + 1 / 4) ≤ C_low * dataNormI n 0 0 u₀ u₁ * t ^ (-(n : ℝ) / 8 + 1 / 4) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_sum hC_low.le) ht_rpow_nn
  have hb2 : (2 * C_cb + C_mid) * (‖u₀‖ + ‖u₁‖) * Real.exp (-t / 8) ≤
      ((2 * C_cb + C_mid) * K_exp) * dataNormI n 0 0 u₀ u₁ * t ^ (-(n : ℝ) / 8 + 1 / 4) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hU_sum (by positivity)) hexp_t
      (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hb3 : C_high * (sobolevNorm n (0 + 1) u₀ + sobolevNorm n 0 u₁) *
      (1 + t) ^ (-(0 + 3 * (k : ℝ) + 4) / 2) ≤
      C_high * dataNormI n 0 0 u₀ u₁ * t ^ (-(n : ℝ) / 8 + 1 / 4) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hS_sum hC_high.le) hrate_h (by positivity) (by positivity)
  have hsum' : Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ -
      highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
        (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
      C_low * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) *
        t ^ (-(n : ℝ) / 8 + 1 / 4) +
      (2 * C_cb + C_mid) * (‖u₀‖ + ‖u₁‖) * Real.exp (-t / 8) +
      C_high * (sobolevNorm n (0 + 1) u₀ + sobolevNorm n 0 u₁) *
        (1 + t) ^ (-(0 + 3 * (k : ℝ) + 4) / 2) := hsum.trans_eq (by ring)
  have hC_eq : (C_low * dataNormI n 0 0 u₀ u₁ * t ^ (-(n : ℝ) / 8 + 1 / 4) +
      ((2 * C_cb + C_mid) * K_exp) * dataNormI n 0 0 u₀ u₁ * t ^ (-(n : ℝ) / 8 + 1 / 4)) +
      C_high * dataNormI n 0 0 u₀ u₁ * t ^ (-(n : ℝ) / 8 + 1 / 4) =
      C * dataNormI n 0 0 u₀ u₁ * t ^ (-(n : ℝ) / 8 + 1 / 4) := by
    dsimp only [C]; ring
  exact (hsum'.trans (add_le_add (add_le_add hb1 hb2) hb3)).trans_eq hC_eq

/-- Theorem 6.1: for $n \ge 3$ and $(n - 18) / 12 \le k$, genuine mild
solutions satisfy sharp two-sided global $L^2(\mathbb{R}^n; \mathbb{C})$ bounds for
$\|\widehat{u(t)} - C^k(t)\|_2$ at rate $t^{-n/8 + 1/4}$ as $t \to \infty$. -/
theorem exists_bounds_l2_mildSol_sub_highFreqProfileC_of_three_le {n k : ℕ} (hn : 3 ≤ n)
    (hk : ((n : ℝ) - 18) / 12 ≤ (k : ℝ)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n 1 u₀ → MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) →
        IsDampedWaveSolution n u₀ u₁ u → ∀ᶠ t : ℝ in atTop,
          Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
            highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
              (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) volume ∧
          C₁ * |∫ x, u₁ x| * t ^ (-(n : ℝ) / 8 + 1 / 4) ≤ Real.sqrt (∫ ξ,
            ‖(bochnerPlancherelReal n (u t)) ξ -
              highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
                (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ∧
          Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ -
              highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
                (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
            C₂ * dataNormI n 0 0 u₀ u₁ * t ^ (-(n : ℝ) / 8 + 1 / 4) := by
  obtain ⟨B₁, hB₁, _, _, hball⟩ := exists_bounds_l2_closedBall_mildSol_of_three_le hn
  obtain ⟨C_cb, hC_cb, hcb⟩ := l2_closedBall_sqrt_two_highFreqProfileC_le n k
  obtain ⟨C₂, hC₂, hupp⟩ := l2_mildSol_sub_highFreqProfileC_le_of_three_le hn hk
  refine ⟨B₁ / 2, half_pos hB₁, C₂, hC₂, fun u₀ u₁ u hu₀ hu₀_w hu₁_w hu ↦ ?_⟩
  by_cases hP : |∫ x, u₁ x| = 0
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    obtain ⟨hint, hub⟩ := hupp u₀ u₁ u hu₀ hu₀_w hu₁_w hu t ht
    refine ⟨hint, ?_, hub⟩
    rw [hP, mul_zero, zero_mul]
    exact Real.sqrt_nonneg _
  · have hP_pos : 0 < |∫ x, u₁ x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hP)
    have htail_ev := exp_neg_div_eight_eventually_le_mul_rpow (m := (n : ℝ) / 8 - 1 / 4)
      (A := C_cb * (‖u₀‖ + ‖u₁‖)) (by positivity) (by positivity : 0 < (B₁ / 2) * |∫ x, u₁ x|)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hball u₀ u₁ u hu₀ hu₀_w hu₁_w hu,
      htail_ev] with t ht ⟨hlb, _⟩ htail
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    obtain ⟨hint, hub⟩ := hupp u₀ u₁ u hu₀ hu₀_w hu₁_w hu t ht
    obtain ⟨_, hrev⟩ := l2_full_ge_closedBall_sub_app
      (Lp.memLp (bochnerPlancherelReal n (u t))) (memLp_highFreqProfileC_of_pos k u₀ u₁ ht_pos)
    have hP_le := l2_cball_highFreqProfileC_le_app u₀ u₁ (hcb u₀ u₁ t ht)
    have htail' : C_cb * (‖u₀‖ + ‖u₁‖) * Real.exp (-t / 8) ≤
        (B₁ / 2) * |∫ x, u₁ x| * t ^ (-(n : ℝ) / 8 + 1 / 4) := by
      simpa only [show -((n : ℝ) / 8 - 1 / 4) = -(n : ℝ) / 8 + 1 / 4 by ring] using htail
    have hdiff : B₁ * |∫ x, u₁ x| * t ^ (-(n : ℝ) / 8 + 1 / 4) -
        (B₁ / 2) * |∫ x, u₁ x| * t ^ (-(n : ℝ) / 8 + 1 / 4) =
        (B₁ / 2) * |∫ x, u₁ x| * t ^ (-(n : ℝ) / 8 + 1 / 4) := by ring
    exact ⟨hint, by linarith, hub⟩

/-- Remark 6.1 (physical-space two-sided decay): for $n \ge 3$ and $l \ge \max(0, n/4 - 3/2)$,
$\|u(t)\|_2$ satisfies sharp two-sided bounds at rate $t^{-n/8 + 1/4}$ as $t \to \infty$. -/
theorem exists_bounds_norm_mildSol_of_ge_threshold_of_three_le {n : ℕ} (hn : 3 ≤ n) {l : ℝ}
    (hl0 : 0 ≤ l) (hl : (n : ℝ) / 4 - 3 / 2 ≤ l) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
        MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) → IsDampedWaveSolution n u₀ u₁ u →
        ∀ᶠ t : ℝ in atTop,
          C₁ * |∫ x, u₁ x| * t ^ (-(n : ℝ) / 8 + 1 / 4) ≤ ‖u t‖ ∧
          ‖u t‖ ≤ C₂ * dataNormI n l 0 u₀ u₁ * t ^ (-(n : ℝ) / 8 + 1 / 4) := by
  have hreg : (3 ≤ n ∧ n ≤ 6 ∧ 0 ≤ l) ∨ (7 ≤ n ∧ (n : ℝ) / 4 - 3 / 2 ≤ l) := by
    rcases le_or_gt n 6 with hn6 | hn7
    · exact Or.inl ⟨hn, hn6, hl0⟩
    · exact Or.inr ⟨hn7, hl⟩
  obtain ⟨C₁, hC₁, _, _, hball⟩ := exists_bounds_l2_closedBall_mildSol_of_three_le hn
  obtain ⟨C₂, hC₂, hupp⟩ := norm_mildSol_le_of_ge_threshold_of_three_le hreg
  refine ⟨C₁, hC₁, C₂, hC₂, fun u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu ↦ ?_⟩
  have hu₀_1 : MemSobolevPaper n 1 u₀ := (sobolevNorm_mono zero_le_one (by linarith) hu₀).1
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hball u₀ u₁ u hu₀_1 hu₀_w hu₁_w hu] with t ht ⟨hlb, _⟩
  have hpl : Real.sqrt (∫ ξ in CBall n, ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) ≤ ‖u t‖ := by
    rw [← (bochnerPlancherelReal n).norm_map (u t), ← Real.sqrt_sq (norm_nonneg _),
      ← Lp.integral_norm_sq_eq_norm_sq (bochnerPlancherelReal n (u t))]
    exact Real.sqrt_le_sqrt (setIntegral_le_integral
      ((Lp.memLp (bochnerPlancherelReal n (u t))).integrable_norm_pow two_ne_zero)
      (.of_forall fun _ ↦ sq_nonneg _))
  exact ⟨hlb.trans hpl, hupp u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht⟩

/-- Remark 6.1 ($7 \le n \le 18$, $k = 0$): sharp two-sided global
$L^2(\mathbb{R}^n; \mathbb{C})$ bounds after subtracting the leading high-frequency profile
$e^{-t/\|\xi\|^2} \widehat{u_0}(\xi)$. -/
theorem exists_bounds_l2_mildSol_sub_highFreqProfileC_zero_of_seven_to_eighteen {n : ℕ}
    (hn7 : 7 ≤ n) (hn18 : n ≤ 18) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n 1 u₀ → MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) →
        IsDampedWaveSolution n u₀ u₁ u → ∀ᶠ t : ℝ in atTop,
          Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
            ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2)
            volume ∧
          C₁ * |∫ x, u₁ x| * t ^ (-(n : ℝ) / 8 + 1 / 4) ≤ Real.sqrt (∫ ξ,
            ‖(bochnerPlancherelReal n (u t)) ξ -
              ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2) ∧
          Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ -
              ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2) ≤
            C₂ * dataNormI n 0 0 u₀ u₁ * t ^ (-(n : ℝ) / 8 + 1 / 4) := by
  have hk : ((n : ℝ) - 18) / 12 ≤ ((0 : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 18 := by exact_mod_cast hn18
    linarith
  obtain ⟨C₁, hC₁, C₂, hC₂, hbd⟩ :=
    exists_bounds_l2_mildSol_sub_highFreqProfileC_of_three_le (n := n) (k := 0) (by omega) hk
  refine ⟨C₁, hC₁, C₂, hC₂, fun u₀ u₁ u hu₀ hu₀_w hu₁_w hu ↦ ?_⟩
  filter_upwards [hbd u₀ u₁ u hu₀ hu₀_w hu₁_w hu] with t ⟨hint, hlb, hub⟩
  have hae : (fun ξ : Euc n ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
      highFreqProfileC 0 (⇑(bochnerPlancherelReal n u₀))
        (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) =ᵐ[volume]
      fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2 := by
    filter_upwards [ae_ne_zero_app (by omega : 1 ≤ n)] with ξ hξ
    rw [highFreqProfileC_zero_eq _ _ t hξ]
  rw [integrable_congr hae] at hint
  rw [integral_congr_ae hae] at hlb hub
  exact ⟨hint, hlb, hub⟩

/-- Remark 6.1 ($19 \le n \le 30$, $k = 1$): sharp two-sided global $L^2(\mathbb{R}^n; \mathbb{C})$
bounds after subtracting the first-order high-frequency profile $C^1(t, \xi)$. -/
theorem exists_bounds_l2_mildSol_sub_highFreqProfileC_one_of_nineteen_to_thirty {n : ℕ}
    (hn19 : 19 ≤ n) (hn30 : n ≤ 30) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n 1 u₀ → MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) →
        IsDampedWaveSolution n u₀ u₁ u → ∀ᶠ t : ℝ in atTop,
          Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
            ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ -
            ((Real.exp (-(t / ‖ξ‖ ^ 2)) / ‖ξ‖ ^ 4 : ℝ) : ℂ) *
              (bochnerPlancherelReal n u₁) ξ‖ ^ 2) volume ∧
          C₁ * |∫ x, u₁ x| * t ^ (-(n : ℝ) / 8 + 1 / 4) ≤ Real.sqrt (∫ ξ,
            ‖(bochnerPlancherelReal n (u t)) ξ -
              ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ -
              ((Real.exp (-(t / ‖ξ‖ ^ 2)) / ‖ξ‖ ^ 4 : ℝ) : ℂ) *
                (bochnerPlancherelReal n u₁) ξ‖ ^ 2) ∧
          Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ -
              ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ -
              ((Real.exp (-(t / ‖ξ‖ ^ 2)) / ‖ξ‖ ^ 4 : ℝ) : ℂ) *
                (bochnerPlancherelReal n u₁) ξ‖ ^ 2) ≤
            C₂ * dataNormI n 0 0 u₀ u₁ * t ^ (-(n : ℝ) / 8 + 1 / 4) := by
  have hk : ((n : ℝ) - 18) / 12 ≤ ((1 : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 30 := by exact_mod_cast hn30
    norm_num; linarith
  obtain ⟨C₁, hC₁, C₂, hC₂, hbd⟩ :=
    exists_bounds_l2_mildSol_sub_highFreqProfileC_of_three_le (n := n) (k := 1) (by omega) hk
  refine ⟨C₁, hC₁, C₂, hC₂, fun u₀ u₁ u hu₀ hu₀_w hu₁_w hu ↦ ?_⟩
  filter_upwards [hbd u₀ u₁ u hu₀ hu₀_w hu₁_w hu] with t ⟨hint, hlb, hub⟩
  have hae : (fun ξ : Euc n ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
      highFreqProfileC 1 (⇑(bochnerPlancherelReal n u₀))
        (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) =ᵐ[volume]
      fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ -
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) / ‖ξ‖ ^ 4 : ℝ) : ℂ) *
          (bochnerPlancherelReal n u₁) ξ‖ ^ 2 := by
    filter_upwards [ae_ne_zero_app (by omega : 1 ≤ n)] with ξ hξ
    rw [highFreqProfileC_one_eq _ _ t hξ]; congr 2; ring
  rw [integrable_congr hae] at hint
  rw [integral_congr_ae hae] at hlb hub
  exact ⟨hint, hlb, hub⟩

/-! ### 4. Second Theorem of Section 6 (First-Order Global Two-Sided $t^{-n/8}$ Bounds) -/

/-- Second theorem of Section 6 (abstract profile form): for $n \ge 3$ and $(n - 16) / 12 \le k$,
sharp two-sided global $L^2(\mathbb{R}^n; \mathbb{C})$ bounds at rate $t^{-n/8}$ after subtracting
the normalized leading low-frequency profile `lowFreqProfileA₁ 0` and `highFreqProfileC k`. -/
theorem exists_bounds_l2_mildSol_sub_lowFreqProfileA₁_zero_sub_highFreqProfileC {n k : ℕ}
    (hn : 3 ≤ n) (hk : ((n : ℝ) - 16) / 12 ≤ (k : ℝ)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n 1 u₀ → MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) →
        IsDampedWaveSolution n u₀ u₁ u → ∀ᶠ t : ℝ in atTop,
          Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
            lowFreqProfileA₁ 0 (⇑u₁) t ξ -
            highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
              (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) volume ∧
          C₁ * Real.sqrt ((∫ x, u₀ x) ^ 2 + ∑ j : Fin n, (∫ x, x j * u₁ x) ^ 2) *
              t ^ (-(n : ℝ) / 8) ≤ Real.sqrt (∫ ξ,
            ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ -
              highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
                (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ∧
          Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ -
              highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
                (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
            C₂ * dataNormI n 0 0 u₀ u₁ * t ^ (-(n : ℝ) / 8) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨B₁, hB₁, _, _, hball⟩ := exists_bounds_l2_closedBall_mildSol_sub_lowFreqProfileA₁_zero hn1
  obtain ⟨C_cb, hC_cb, hcb⟩ := l2_closedBall_sqrt_two_highFreqProfileC_le n k
  obtain ⟨C_m, hC_m, hm_bd⟩ :=
    l2_mildSol_sub_lowFreqProfileA₁_zero_sub_highFreqProfileC_le hn1 le_rfl k
  refine ⟨B₁ / 2, half_pos hB₁, 2 * C_m, by positivity, fun u₀ u₁ u hu₀ hu₀_w hu₁_w hu ↦ ?_⟩
  have hup_t : ∀ t ≥ (1 : ℝ), Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
      lowFreqProfileA₁ 0 (⇑u₁) t ξ - highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
        (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) volume ∧
      Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ -
        highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
        2 * C_m * dataNormI n 0 0 u₀ u₁ * t ^ (-(n : ℝ) / 8) := fun t ht ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    obtain ⟨hint, hbd⟩ := hm_bd u₀ u₁ u (by simpa only [zero_add] using hu₀)
      ((memSobolevPaper_zero_iff n u₁).2 trivial) hu₀_w hu₁_w hu t ht
    refine ⟨hint, hbd.trans ?_⟩
    have hI1 : l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁) ≤ dataNormI n 0 0 u₀ u₁ := by
      rw [dataNormI_def, zero_add]
      linarith [sobolevNorm_nonneg n 1 u₀, sobolevNorm_nonneg n 0 u₁]
    have hI2 : sobolevNorm n (0 + 1) u₀ + sobolevNorm n 0 u₁ ≤ dataNormI n 0 0 u₀ u₁ := by
      rw [dataNormI_def]
      linarith [l1WeightedNorm_nonneg n 0 (⇑u₀), l1WeightedNorm_nonneg n (0 + 1) (⇑u₁)]
    have h1t1 : (1 + t) ^ (-(n : ℝ) / 8) ≤ t ^ (-(n : ℝ) / 8) :=
      Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h1t2 : (1 + t) ^ (-(0 + 3 * (k : ℝ) + 4) / 2) ≤ t ^ (-(n : ℝ) / 8) :=
      (Real.rpow_le_rpow_of_nonpos ht_pos (by linarith)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans
        (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
    have hInn := dataNormI_nonneg n 0 0 u₀ u₁
    have hsum : (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) * (1 + t) ^ (-(n : ℝ) / 8) +
        (sobolevNorm n (0 + 1) u₀ + sobolevNorm n 0 u₁) *
          (1 + t) ^ (-(0 + 3 * (k : ℝ) + 4) / 2) ≤ 2 * dataNormI n 0 0 u₀ u₁ * t ^ (-(n : ℝ) / 8) :=
      (add_le_add (mul_le_mul hI1 h1t1 (by positivity) hInn)
        (mul_le_mul hI2 h1t2 (by positivity) hInn)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hsum hC_m.le).trans_eq (by ring)
  set M : ℝ := Real.sqrt ((∫ x, u₀ x) ^ 2 + ∑ j : Fin n, (∫ x, x j * u₁ x) ^ 2)
  by_cases hM0 : M = 0
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    obtain ⟨hint, hub⟩ := hup_t t ht
    refine ⟨hint, ?_, hub⟩
    change (B₁ / 2) * M * t ^ (-(n : ℝ) / 8) ≤ _
    rw [hM0, mul_zero, zero_mul]; exact Real.sqrt_nonneg _
  · have hM_pos : 0 < M := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hM0)
    have htail_ev := exp_neg_div_eight_eventually_le_mul_rpow (m := (n : ℝ) / 8)
      (A := C_cb * (‖u₀‖ + ‖u₁‖)) (by positivity) (by positivity : 0 < (B₁ / 2) * M)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hball u₀ u₁ u hu₀ hu₀_w hu₁_w hu,
      htail_ev] with t ht ⟨hlb, _⟩ htail
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    obtain ⟨hint, hub⟩ := hup_t t ht
    obtain ⟨_, hrev⟩ := l2_full_ge_closedBall_sub_app
      ((Lp.memLp (bochnerPlancherelReal n (u t))).sub (memLp_lowFreqProfileA₁_zero (⇑u₁) ht_pos))
      (memLp_highFreqProfileC_of_pos k u₀ u₁ ht_pos)
    have hP_le := l2_cball_highFreqProfileC_le_app u₀ u₁ (hcb u₀ u₁ t ht)
    have htail' : C_cb * (‖u₀‖ + ‖u₁‖) * Real.exp (-t / 8) ≤
        (B₁ / 2) * M * t ^ (-(n : ℝ) / 8) := by
      simpa only [neg_div] using htail
    dsimp only [Pi.sub_apply] at hrev
    change B₁ * M * t ^ (-(n : ℝ) / 8) ≤ _ at hlb
    have hdiff : B₁ * M * t ^ (-(n : ℝ) / 8) - (B₁ / 2) * M * t ^ (-(n : ℝ) / 8) =
        (B₁ / 2) * M * t ^ (-(n : ℝ) / 8) := by ring
    exact ⟨hint, by change (B₁ / 2) * M * t ^ (-(n : ℝ) / 8) ≤ _; linarith, hub⟩

/-- Second theorem of Section 6 (explicit Fourier-normalized profile form): for $n \ge 3$ and
$(n - 16) / 12 \le k$, sharp two-sided global $L^2(\mathbb{R}^n; \mathbb{C})$ bounds at rate
$t^{-n/8}$ with the normalized leading diffusive wave profile written out explicitly. -/
theorem exists_bounds_l2_mildSol_sub_leading_sub_highFreqProfileC {n k : ℕ} (hn : 3 ≤ n)
    (hk : ((n : ℝ) - 16) / 12 ≤ (k : ℝ)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n 1 u₀ → MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) →
        IsDampedWaveSolution n u₀ u₁ u → ∀ᶠ t : ℝ in atTop,
          Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
            (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
              ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) -
            highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
              (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) volume ∧
          C₁ * Real.sqrt ((∫ x, u₀ x) ^ 2 + ∑ j : Fin n, (∫ x, x j * u₁ x) ^ 2) *
              t ^ (-(n : ℝ) / 8) ≤ Real.sqrt (∫ ξ,
            ‖(bochnerPlancherelReal n (u t)) ξ -
              (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
                ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) -
              highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
                (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ∧
          Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ -
              (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
                ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) -
              highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
                (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
            C₂ * dataNormI n 0 0 u₀ u₁ * t ^ (-(n : ℝ) / 8) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbd⟩ :=
    exists_bounds_l2_mildSol_sub_lowFreqProfileA₁_zero_sub_highFreqProfileC hn hk
  exact ⟨C₁, hC₁, C₂, hC₂, fun u₀ u₁ u hu₀ hu₀_w hu₁_w hu ↦
    (hbd u₀ u₁ u hu₀ hu₀_w hu₁_w hu).mono fun t ht ↦ by
      simpa only [lowFreqProfileA₁_zero_eq] using ht⟩

/-! ### 5. Third Theorem of Section 6 (Second-Order Global Two-Sided $t^{-n/8 - 1/4}$ Bounds) -/

/-- Third theorem of Section 6 (abstract profile form): for $n \ge 3$ and $(n - 14) / 12 \le k$,
sharp two-sided global $L^2(\mathbb{R}^n; \mathbb{C})$ bounds at rate $t^{-n/8 - 1/4}$ after
subtracting `lowFreqProfileA₁ 1`, `lowFreqProfileA₀ 0`, and `highFreqProfileC k`, with explicit
Fourier-normalized lower-bound quadratic form `secondOrderMomentQuad`. -/
theorem exists_upper_and_explicit_lower_l2_mildSol_sub_secondOrder_sub_highFreqProfileC
    {n k : ℕ} (hn : 3 ≤ n) (hk : ((n : ℝ) - 14) / 12 ≤ (k : ℝ)) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n 1 u₀ → MemL1Weighted n 1 (⇑u₀) → MemL1Weighted n 2 (⇑u₁) →
        IsDampedWaveSolution n u₀ u₁ u → ∀ᶠ t : ℝ in atTop,
          Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
            lowFreqProfileA₁ 1 (⇑u₁) t ξ - lowFreqProfileA₀ 0 (⇑u₀) t ξ -
            highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
              (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) volume ∧
          (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (secondOrderMomentQuad n (⇑u₀) (⇑u₁)) *
              t ^ (-(n : ℝ) / 8 - 1 / 4) ≤ Real.sqrt (∫ ξ,
            ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 1 (⇑u₁) t ξ -
              lowFreqProfileA₀ 0 (⇑u₀) t ξ -
              highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
                (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ∧
          Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 1 (⇑u₁) t ξ -
              lowFreqProfileA₀ 0 (⇑u₀) t ξ -
              highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
                (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
            C * dataNormI n 0 1 u₀ u₁ * t ^ (-(n : ℝ) / 8 - 1 / 4) := by
  have hn1 : 1 ≤ n := by omega
  let S₁ : Set (Euc n) := CBall n
  let S₂ : Set (Euc n) := {ξ | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt 2}
  let S₃ : Set (Euc n) := {ξ | Real.sqrt 2 ≤ ‖ξ‖}
  have hS₂ : MeasurableSet S₂ := ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)).measurableSet
  have hS₃ : MeasurableSet S₃ := (isClosed_le continuous_const continuous_norm).measurableSet
  have hcov : ∀ ξ : Euc n, ξ ∈ S₁ ∨ ξ ∈ S₂ ∨ ξ ∈ S₃ := fun ξ ↦ by
    rcases le_or_gt ‖ξ‖ 1 with h1 | h1; · exact Or.inl (mem_closedBall_zero_iff.2 h1)
    rcases le_or_gt ‖ξ‖ (Real.sqrt 2) with h2 | h2
    exacts [Or.inr (Or.inl ⟨h1.le, h2⟩), Or.inr (Or.inr h2.le)]
  obtain ⟨C_low, hC_low, hlow⟩ := l2_closedBall_mildSol_sub_secondOrder_le hn1
  obtain ⟨C_high, hC_high, hhigh⟩ := l2_highFreq_mildSol_sub_highFreqProfileC_le n le_rfl k
  obtain ⟨C_cb, hC_cb, hcb⟩ := l2_closedBall_sqrt_two_highFreqProfileC_le n k
  obtain ⟨C_mid, hC_mid, hmid⟩ := l2_midShell_mildSol_le n
  obtain ⟨C_ext, hC_ext, hext⟩ := l2_compl_ball_secondOrderProfile_le n
  have hβ_nn : 0 ≤ (n : ℝ) / 8 + 1 / 4 := by positivity
  obtain ⟨K_exp, hK_exp, hexp⟩ := exp_neg_div_eight_le_rpow_app hβ_nn
  let C : ℝ := (C_low + C_high) + (2 * C_cb + C_mid + 2 * C_ext) * K_exp
  refine ⟨C, by dsimp only [C]; positivity, fun u₀ u₁ u hu₀ hu₀_w hu₁_w hu ↦ ?_⟩
  have hupp_t : ∀ t ≥ (1 : ℝ), Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
      lowFreqProfileA₁ 1 (⇑u₁) t ξ - lowFreqProfileA₀ 0 (⇑u₀) t ξ -
      highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
        (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) volume ∧
      Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 1 (⇑u₁) t ξ -
        lowFreqProfileA₀ 0 (⇑u₀) t ξ -
        highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
        C * dataNormI n 0 1 u₀ u₁ * t ^ (-(n : ℝ) / 8 - 1 / 4) := fun t ht ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hu₀_w0 : MemL1Weighted n 0 (⇑u₀) := hu₀_w.mono zero_le_one
    have hu₁_w1 : MemL1Weighted n 1 (⇑u₁) := hu₁_w.mono (by norm_num)
    obtain ⟨hm_ext, hext_bd⟩ := hext (⇑u₀) (⇑u₁) hu₀_w0 hu₁_w1 t ht
    have hmU : MemLp (⇑(bochnerPlancherelReal n (u t))) 2 volume := Lp.memLp _
    have hmP := memLp_highFreqProfileC_of_pos k u₀ u₁ ht_pos
    have hm_tot : MemLp (fun ξ ↦ (bochnerPlancherelReal n (u t)) ξ -
        lowFreqProfileA₁ 1 (⇑u₁) t ξ - lowFreqProfileA₀ 0 (⇑u₀) t ξ -
        highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ) 2 volume :=
      ((hmU.sub hm_ext).sub hmP).ae_eq (.of_forall fun ξ ↦ by dsimp only [Pi.sub_apply]; ring)
    have hint_tot := hm_tot.integrable_norm_pow two_ne_zero
    refine ⟨hint_tot, ?_⟩
    have hP_sub {S : Set (Euc n)} (hsub : S ⊆ Metric.closedBall (0 : Euc n) (Real.sqrt 2)) :=
      (Real.sqrt_le_sqrt (setIntegral_mono_set (hcb u₀ u₁ t ht).1
        (.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset)).trans (hcb u₀ u₁ t ht).2
    have hExt_sub {S : Set (Euc n)} (hsub : S ⊆ (Metric.ball (0 : Euc n) 1)ᶜ) :=
      ((Real.sqrt_le_sqrt (setIntegral_mono_set
        ((hm_ext.integrable_norm_pow two_ne_zero).integrableOn)
        (.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset)).trans hext_bd).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith : -t / 4 ≤ -t / 8))
          (mul_nonneg hC_ext.le (add_nonneg (l1WeightedNorm_nonneg n 0 _)
            (l1WeightedNorm_nonneg n 1 _))))
    have hS₁_bd : Real.sqrt (∫ ξ in S₁, ‖(bochnerPlancherelReal n (u t)) ξ -
        lowFreqProfileA₁ 1 (⇑u₁) t ξ - lowFreqProfileA₀ 0 (⇑u₀) t ξ -
        highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
        C_low * (l1WeightedNorm n 1 (⇑u₀) + l1WeightedNorm n 2 (⇑u₁)) *
          (1 + t) ^ (-(n : ℝ) / 8 - 1 / 4) + C_cb * (‖u₀‖ + ‖u₁‖) * Real.exp (-t / 8) :=
      (memLp_l2_sub_le_app (((hmU.restrict S₁).sub (hm_ext.restrict S₁)).ae_eq
          (.of_forall fun ξ ↦ by dsimp only [Pi.sub_apply]; ring)) (hmP.restrict S₁)
        (hlow u₀ u₁ u hu₀ hu₀_w hu₁_w hu t ht_pos.le).2
        (hP_sub (Metric.closedBall_subset_closedBall (Real.le_sqrt_of_sq_le (by norm_num))))).2
    have hmUP2 := memLp_l2_sub_le_app (hmU.restrict S₂) (hm_ext.restrict S₂)
      ((hmid u₀ u₁ u hu₀ hu t ht_pos.le).2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith : -t / 4 ≤ -t / 8)) (mul_nonneg hC_mid.le (by positivity))))
      (hExt_sub fun ξ hξ ↦ by
        simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]; exact hξ.1)
    have hS₂_bd := (memLp_l2_sub_le_app hmUP2.1 (hmP.restrict S₂) hmUP2.2
      (hP_sub fun _ hξ ↦ mem_closedBall_zero_iff.2 hξ.2)).2
    simp_rw [← sub_sub] at hS₂_bd
    have hS₃_sub := memLp_l2_sub_le_app ((hmU.restrict S₃).sub (hmP.restrict S₃))
      (hm_ext.restrict S₃)
      (hhigh u₀ u₁ u (by simpa only [zero_add] using hu₀)
        ((memSobolevPaper_zero_iff n u₁).2 trivial) hu t ht_pos.le).2
      (hExt_sub fun ξ hξ ↦ by
        simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
        exact (Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 2)).trans hξ)
    have hS₃_bd : Real.sqrt (∫ ξ in S₃, ‖(bochnerPlancherelReal n (u t)) ξ -
        lowFreqProfileA₁ 1 (⇑u₁) t ξ - lowFreqProfileA₀ 0 (⇑u₀) t ξ -
        highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
        C_high * (sobolevNorm n (0 + 1) u₀ + sobolevNorm n 0 u₁) *
          (1 + t) ^ (-(0 + 3 * (k : ℝ) + 4) / 2) +
        C_ext * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) * Real.exp (-t / 8) := by
      refine hS₃_sub.2.trans_eq' (congrArg Real.sqrt (setIntegral_congr_fun hS₃ fun ξ _ ↦ ?_))
      dsimp only [Pi.sub_apply]; congr 1; exact congrArg (‖·‖) (by ring)
    have hsum := (sqrt_integral_le_sum_three_cover_app measurableSet_closedBall hS₂ hS₃ hcov
      (fun _ ↦ sq_nonneg _) hint_tot).trans (add_le_add (add_le_add hS₁_bd hS₂_bd) hS₃_bd)
    have hI_nn := dataNormI_nonneg n 0 1 u₀ u₁
    have ht_rpow_nn : 0 ≤ t ^ (-(n : ℝ) / 8 - 1 / 4) := Real.rpow_nonneg ht_pos.le _
    have hU_sum : ‖u₀‖ + ‖u₁‖ ≤ dataNormI n 0 1 u₀ u₁ := by
      rw [dataNormI_def]
      have h1 : ‖u₀‖ ≤ sobolevNorm n (0 + 1) u₀ := norm_toLp_le_sobolevNorm (by simpa using hu₀)
      have h2 : ‖u₁‖ ≤ sobolevNorm n 0 u₁ :=
        norm_toLp_le_sobolevNorm ((memSobolevPaper_zero_iff n u₁).2 trivial)
      linarith [l1WeightedNorm_nonneg n 1 (⇑u₀), l1WeightedNorm_nonneg n (1 + 1) (⇑u₁)]
    have hS_sum : sobolevNorm n (0 + 1) u₀ + sobolevNorm n 0 u₁ ≤ dataNormI n 0 1 u₀ u₁ := by
      rw [dataNormI_def]
      linarith [l1WeightedNorm_nonneg n 1 (⇑u₀), l1WeightedNorm_nonneg n (1 + 1) (⇑u₁)]
    have hW12 : l1WeightedNorm n 1 (⇑u₀) + l1WeightedNorm n 2 (⇑u₁) ≤ dataNormI n 0 1 u₀ u₁ := by
      rw [dataNormI_def, show (1 + 1 : ℝ) = 2 by norm_num]
      linarith [sobolevNorm_nonneg n (0 + 1) u₀, sobolevNorm_nonneg n 0 u₁]
    have hW01 : l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁) ≤ dataNormI n 0 1 u₀ u₁ := by
      have h0 : l1WeightedNorm n 0 (⇑u₀) ≤ l1WeightedNorm n 1 (⇑u₀) :=
        l1WeightedNorm_mono zero_le_one hu₀_w
      have h1 : l1WeightedNorm n 1 (⇑u₁) ≤ l1WeightedNorm n 2 (⇑u₁) :=
        l1WeightedNorm_mono (by norm_num) hu₁_w
      linarith
    have hexp_t : Real.exp (-t / 8) ≤ K_exp * t ^ (-(n : ℝ) / 8 - 1 / 4) := by
      simpa only [show -((n : ℝ) / 8 + 1 / 4) = -(n : ℝ) / 8 - 1 / 4 by ring] using hexp t ht
    have hrate_low : (1 + t) ^ (-(n : ℝ) / 8 - 1 / 4) ≤ t ^ (-(n : ℝ) / 8 - 1 / 4) :=
      Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hrate_h : (1 + t) ^ (-(0 + 3 * (k : ℝ) + 4) / 2) ≤ t ^ (-(n : ℝ) / 8 - 1 / 4) :=
      (Real.rpow_le_rpow_of_nonpos ht_pos (by linarith)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans
        (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
    have hb_low := mul_le_mul (mul_le_mul_of_nonneg_left hW12 hC_low.le) hrate_low
      (by positivity) (by positivity)
    have hb_high := mul_le_mul (mul_le_mul_of_nonneg_left hS_sum hC_high.le) hrate_h
      (by positivity) (by positivity)
    have hb_cb := mul_le_mul (mul_le_mul_of_nonneg_left hU_sum hC_cb.le) hexp_t
      (Real.exp_pos _).le (by positivity)
    have hb_mid := mul_le_mul (mul_le_mul_of_nonneg_left hU_sum hC_mid.le) hexp_t
      (Real.exp_pos _).le (by positivity)
    have hb_ext := mul_le_mul (mul_le_mul_of_nonneg_left hW01 hC_ext.le) hexp_t
      (Real.exp_pos _).le (by positivity)
    have hsum' : Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ -
        lowFreqProfileA₁ 1 (⇑u₁) t ξ - lowFreqProfileA₀ 0 (⇑u₀) t ξ -
        highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
        C_low * (l1WeightedNorm n 1 (⇑u₀) + l1WeightedNorm n 2 (⇑u₁)) *
          (1 + t) ^ (-(n : ℝ) / 8 - 1 / 4) +
        C_high * (sobolevNorm n (0 + 1) u₀ + sobolevNorm n 0 u₁) *
          (1 + t) ^ (-(0 + 3 * (k : ℝ) + 4) / 2) +
        (2 * (C_cb * (‖u₀‖ + ‖u₁‖) * Real.exp (-t / 8)) +
          C_mid * (‖u₀‖ + ‖u₁‖) * Real.exp (-t / 8) +
          2 * (C_ext * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) *
            Real.exp (-t / 8))) := hsum.trans_eq (by ring)
    have hb_tail : 2 * (C_cb * (‖u₀‖ + ‖u₁‖) * Real.exp (-t / 8)) +
        C_mid * (‖u₀‖ + ‖u₁‖) * Real.exp (-t / 8) +
        2 * (C_ext * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) *
          Real.exp (-t / 8)) ≤
        (2 * C_cb + C_mid + 2 * C_ext) * K_exp * dataNormI n 0 1 u₀ u₁ *
          t ^ (-(n : ℝ) / 8 - 1 / 4) := by
      refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb_cb zero_le_two) hb_mid)
        (mul_le_mul_of_nonneg_left hb_ext zero_le_two)).trans_eq (by ring)
    have hC_eq : C_low * dataNormI n 0 1 u₀ u₁ * t ^ (-(n : ℝ) / 8 - 1 / 4) +
        C_high * dataNormI n 0 1 u₀ u₁ * t ^ (-(n : ℝ) / 8 - 1 / 4) +
        (2 * C_cb + C_mid + 2 * C_ext) * K_exp * dataNormI n 0 1 u₀ u₁ *
          t ^ (-(n : ℝ) / 8 - 1 / 4) =
        C * dataNormI n 0 1 u₀ u₁ * t ^ (-(n : ℝ) / 8 - 1 / 4) := by
      dsimp only [C]; ring
    exact (hsum'.trans (add_le_add (add_le_add hb_low hb_high) hb_tail)).trans_eq hC_eq
  set M : ℝ := Real.sqrt (secondOrderMomentQuad n (⇑u₀) (⇑u₁))
  by_cases hM0 : M = 0
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    obtain ⟨hint, hub⟩ := hupp_t t ht
    refine ⟨hint, ?_, hub⟩
    rw [hM0, mul_zero, zero_mul]; exact Real.sqrt_nonneg _
  · have hM_pos : 0 < M := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hM0)
    have hc_pi : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) := by positivity
    have hrt2 : 0 < ((Real.sqrt 2 - 1) / 2) * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * M) :=
      mul_pos (half_pos (sub_pos.2 (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2))))
        (mul_pos hc_pi hM_pos)
    have htail_ev := exp_neg_div_eight_eventually_le_mul_rpow (m := (n : ℝ) / 8 + 1 / 4)
      (A := C_cb * (‖u₀‖ + ‖u₁‖)) (by positivity) hrt2
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_strong_lower_l2_closedBall_mildSol_sub_secondOrder hn1 hu₀ hu₀_w hu₁_w hu,
      htail_ev] with t ht hstrong htail
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    obtain ⟨hint, hub⟩ := hupp_t t ht
    obtain ⟨hm_ext, _⟩ := hext (⇑u₀) (⇑u₁) (hu₀_w.mono zero_le_one) (hu₁_w.mono (by norm_num)) t ht
    have hm_M : MemLp (fun ξ ↦ (bochnerPlancherelReal n (u t)) ξ -
        lowFreqProfileA₁ 1 (⇑u₁) t ξ - lowFreqProfileA₀ 0 (⇑u₀) t ξ) 2 volume :=
      ((Lp.memLp (bochnerPlancherelReal n (u t))).sub hm_ext).ae_eq
        (.of_forall fun ξ ↦ by dsimp only [Pi.sub_apply]; ring)
    obtain ⟨_, hrev⟩ :=
      l2_full_ge_closedBall_sub_app hm_M (memLp_highFreqProfileC_of_pos k u₀ u₁ ht_pos)
    have hP_le := l2_cball_highFreqProfileC_le_app u₀ u₁ (hcb u₀ u₁ t ht)
    have htail' : C_cb * (‖u₀‖ + ‖u₁‖) * Real.exp (-t / 8) ≤
        ((Real.sqrt 2 - 1) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) * M *
          t ^ (-(n : ℝ) / 8 - 1 / 4) := by
      simpa only [show -((n : ℝ) / 8 + 1 / 4) = -(n : ℝ) / 8 - 1 / 4 by ring, mul_assoc]
        using htail
    change ((1 + Real.sqrt 2) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) * M *
        t ^ (-(n : ℝ) / 8 - 1 / 4) ≤ _ at hstrong
    have hdiff : ((1 + Real.sqrt 2) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) * M *
          t ^ (-(n : ℝ) / 8 - 1 / 4) -
        ((Real.sqrt 2 - 1) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) * M *
          t ^ (-(n : ℝ) / 8 - 1 / 4) =
        (2 * Real.pi) ^ (-(n : ℝ) / 2) * M * t ^ (-(n : ℝ) / 8 - 1 / 4) := by ring
    refine ⟨hint, ?_, hub⟩
    linarith

/-- Third theorem of Section 6 (explicit three-term Fourier-normalized profile form): for $n \ge 3$
and $(n - 14) / 12 \le k$, sharp two-sided global $L^2(\mathbb{R}^n; \mathbb{C})$ bounds at rate
$t^{-n/8 - 1/4}$ with all second-order subtracted terms written out explicitly. -/
theorem exists_upper_and_explicit_lower_l2_mildSol_secondOrder_sub_highFreqProfileC
    {n k : ℕ} (hn : 3 ≤ n) (hk : ((n : ℝ) - 14) / 12 ≤ (k : ℝ)) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n 1 u₀ → MemL1Weighted n 1 (⇑u₀) → MemL1Weighted n 2 (⇑u₁) →
        IsDampedWaveSolution n u₀ u₁ u → ∀ᶠ t : ℝ in atTop,
          Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
            (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
              ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) +
            Complex.I * ∑ j : Fin n,
              (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, x j * u₁ x : ℝ) : ℂ) *
                ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
                  (Real.sin (t * ‖ξ‖) / ‖ξ‖) * ξ j : ℝ) : ℂ) -
            (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₀ x : ℝ) : ℂ) *
              ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) : ℝ) : ℂ) -
            highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
              (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) volume ∧
          (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (secondOrderMomentQuad n (⇑u₀) (⇑u₁)) *
              t ^ (-(n : ℝ) / 8 - 1 / 4) ≤ Real.sqrt (∫ ξ,
            ‖(bochnerPlancherelReal n (u t)) ξ -
              (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
                ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) +
              Complex.I * ∑ j : Fin n,
                (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, x j * u₁ x : ℝ) : ℂ) *
                  ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
                    (Real.sin (t * ‖ξ‖) / ‖ξ‖) * ξ j : ℝ) : ℂ) -
              (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₀ x : ℝ) : ℂ) *
                ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) : ℝ) : ℂ) -
              highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
                (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ∧
          Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ -
              (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
                ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) +
              Complex.I * ∑ j : Fin n,
                (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, x j * u₁ x : ℝ) : ℂ) *
                  ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
                    (Real.sin (t * ‖ξ‖) / ‖ξ‖) * ξ j : ℝ) : ℂ) -
              (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₀ x : ℝ) : ℂ) *
                ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) : ℝ) : ℂ) -
              highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
                (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
            C * dataNormI n 0 1 u₀ u₁ * t ^ (-(n : ℝ) / 8 - 1 / 4) := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_upper_and_explicit_lower_l2_mildSol_sub_secondOrder_sub_highFreqProfileC hn hk
  refine ⟨C, hC, fun u₀ u₁ u hu₀ hu₀_w hu₁_w hu ↦ ?_⟩
  have hid (t : ℝ) (ξ : Euc n) : (bochnerPlancherelReal n (u t)) ξ -
      lowFreqProfileA₁ 1 (⇑u₁) t ξ - lowFreqProfileA₀ 0 (⇑u₀) t ξ =
      (bochnerPlancherelReal n (u t)) ξ -
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) +
        Complex.I * ∑ j : Fin n, (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, x j * u₁ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) * ξ j : ℝ) : ℂ) -
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₀ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) : ℝ) : ℂ) := by
    rw [sub_sub, lowFreqProfileA₁_one_add_lowFreqProfileA₀_zero_eq (hu₁_w.mono (by norm_num))]; ring
  exact (hbd u₀ u₁ u hu₀ hu₀_w hu₁_w hu).mono fun t ht ↦ by
    simpa only [hid t] using ht

end Papers.arxiv_1907_09299

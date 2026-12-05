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

public import Papers.arxiv_1907_09299.HighFreqAsymptotics
public import Papers.arxiv_1907_09299.InitialData
public import Papers.arxiv_1907_09299.LowFreqProfiles

import Papers.arxiv_1907_09299.AppendixOscillatory
import Papers.arxiv_1907_09299.LowFreqAsymptotics
import Papers.arxiv_1907_09299.MildSolutionUniqueness
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global Regularity Thresholds and $L^2$ Decay Rates

Full-space and exterior $L^2(\mathbb{R}^n; \mathbb{C})$ bounds for $A_1^0(t, \xi)$, the
arbitrary-order global two-profile remainder estimate for $\widehat{u}(t) - A_1^0(t) - C^k(t)$,
and the regularity threshold asymptotics and physical-space $L^2(\mathbb{R}^n)$ decay rates around
$l^* = n/4 - 3/2$ from `main.tex` (`arXiv:1907.09299`) under
standard Lean axioms.

## Main declarations & source correspondence

* `lowFreqProfileA₁_zero_eq_leading`, `memLp_lowFreqProfileA₁_zero`,
  `l2_compl_ball_lowFreqProfileA₁_zero_le`, `l2_lowFreqProfileA₁_zero_le_of_three_le`,
  `l2_lowFreqProfileA₁_zero_le_all_dim`: leading low-frequency profile identity and $L^2$ bounds.
* `l2_mildSol_sub_lowFreqProfileA₁_zero_sub_highFreqProfileC_le`: global two-profile remainder.
* `l2_mildSol_sub_highFreq_subcritical_veryLow_le`, `l2_mildSol_sub_highFreq_subcritical_mid_le`,
  `l2_mildSol_sub_both_critical_le`, `l2_mildSol_sub_lowFreq_supercritical_near_le`,
  `l2_mildSol_sub_lowFreq_supercritical_high_le`: Theorem 4.7 regimes; see
  `LowFreqProfiles.lean` and `NormalizationCounterexamples.lean` for the $(2\pi)^{-n/2}$ factor.
* `norm_mildSol_le_of_le_threshold`, `norm_mildSol_le_of_ge_threshold`,
  `norm_mildSol_le_of_ge_threshold_fin_one`, `norm_mildSol_le_of_ge_threshold_fin_two`,
  `norm_mildSol_le_of_ge_threshold_of_three_le`: Corollary 4.1 $L^2$ decay.
-/

public section
noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_1907_09299

/-! ### 1. Leading Low-Frequency Profile Identity and Exterior / Full-Space $L^2$ Bounds -/

private lemma sqrt_add_le_local {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := Real.sqrt_le_iff.2 ⟨by positivity, by
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
private lemma exp_neg_div_eight_le_one_add_rpow {m : ℝ} (hm : 0 ≤ m) :
    ∃ C > 0, ∀ t ≥ (0 : ℝ), Real.exp (-t / 8) ≤ C * (1 + t) ^ (-m) := by
  let C : ℝ := Real.exp (1 / 8) * (8 : ℝ) ^ m * ((Nat.ceil m).factorial : ℝ)
  refine ⟨C, by dsimp only [C]; positivity, fun t ht ↦ ?_⟩; have h1t : 0 < 1 + t := by linarith
  have hfac := rpow_mul_exp_neg_le_factorial hm (by positivity : 0 ≤ (1 + t) / 8)
  rw [Real.div_rpow h1t.le (by norm_num)] at hfac
  have h8 : (0 : ℝ) < (8 : ℝ) ^ m := Real.rpow_pos_of_pos (by norm_num) m
  have hexp : Real.exp (-t / 8) = Real.exp (1 / 8) * Real.exp (-((1 + t) / 8)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul := (by rw [hexp]; field_simp [h8.ne'] : (1 + t) ^ m * Real.exp (-t / 8) =
    Real.exp (1 / 8) * (8 : ℝ) ^ m * ((1 + t) ^ m / (8 : ℝ) ^ m *
      Real.exp (-((1 + t) / 8)))).trans_le
    (mul_le_mul_of_nonneg_left hfac (mul_nonneg (Real.exp_pos (1 / 8)).le h8.le))
  exact (by rw [mul_right_comm, ← Real.rpow_add h1t, add_neg_cancel, Real.rpow_zero, one_mul] :
    Real.exp (-t / 8) = ((1 + t) ^ m * Real.exp (-t / 8)) * (1 + t) ^ (-m)).trans_le
    (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg h1t.le _))

/-- Factorization of the leading low-frequency profile $A_1^0(t, \xi)$ as the normalized spatial
mean of $u_1$ times $e^{-\frac{1}{2} t \|\xi\|^4} \frac{\sin(t \|\xi\|)}{\|\xi\|}$. -/
theorem lowFreqProfileA₁_zero_eq_leading {n : ℕ} (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqProfileA₁ 0 u₁ t ξ = (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
      ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) := by
  rw [lowFreqProfileA₁_zero_deg, lowFreqProfileB₁_zero_eq, ← Complex.ofReal_mul]; congr 1; ring

private lemma norm_sq_lowFreqProfileA₁_zero {n : ℕ} (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖lowFreqProfileA₁ 0 u₁ t ξ‖ ^ 2 = ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x) ^ 2 *
      (Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2)) := by
  rw [lowFreqProfileA₁_zero_eq_leading, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
  congr 1; rw [mul_pow, div_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
private lemma aestronglyMeasurable_lowFreqProfileA₁_zero {n : ℕ}
    (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    AEStronglyMeasurable (lowFreqProfileA₁ 0 u₁ t) volume := by
  let cn := continuous_norm (E := EuclideanSpace ℝ (Fin n))
  rw [funext (lowFreqProfileA₁_zero_eq_leading u₁ t)]
  exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
    (((Real.continuous_exp.comp (continuous_const.mul (cn.pow 4))).measurable).mul
      (((Real.continuous_sin.comp (continuous_const.mul cn)).measurable).div
        cn.measurable)))).aestronglyMeasurable

/-- For every $u_1 : \mathbb{R}^n \to \mathbb{R}$ and $t > 0$, $A_1^0(t, \cdot) \in L^2$. -/
theorem memLp_lowFreqProfileA₁_zero {n : ℕ} (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    {t : ℝ} (ht : 0 < t) : MemLp (lowFreqProfileA₁ 0 u₁ t) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_lowFreqProfileA₁_zero u₁ t)]
  simp_rw [norm_sq_lowFreqProfileA₁_zero]
  exact (integrable_exp_mul_sin_sq_div_norm_sq n ht).const_mul _

private lemma compl_ball_eq_setOf_one_le {n : ℕ} :
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ = {ξ | 1 ≤ ‖ξ‖} := by
  ext ξ; simp [Metric.mem_ball, dist_zero_right]
private lemma l2_lowFreqProfileA₁_zero_bound_of_osc_le {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) {t B : ℝ} (hB : 0 ≤ B)
    {u₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₁ : MemL1Weighted n 0 u₁)
    (hosc : ∫ ξ, Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ∂μ ≤ B ^ 2) :
    Real.sqrt (∫ ξ, ‖lowFreqProfileA₁ 0 u₁ t ξ‖ ^ 2 ∂μ) ≤
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n 0 u₁ * B := by
  have hpre : |(2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x| ≤
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n 0 u₁ := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_l1WeightedNorm le_rfl hu₁) (by positivity)
  simp_rw [norm_sq_lowFreqProfileA₁_zero]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  exact mul_le_mul hpre ((Real.sqrt_le_sqrt hosc).trans_eq (Real.sqrt_sq hB))
    (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (l1WeightedNorm_nonneg n 0 u₁))

/-- Exterior exponential tail bound on $B(0, 1)^c$ for $A_1^0(t, \cdot)$ for all $t \ge 1$. -/
theorem l2_compl_ball_lowFreqProfileA₁_zero_le (n : ℕ) :
    ∃ C > 0, ∀ (u₁ : EuclideanSpace ℝ (Fin n) → ℝ), MemL1Weighted n 0 u₁ → ∀ t ≥ 1,
      IntegrableOn (fun ξ ↦ ‖lowFreqProfileA₁ 0 u₁ t ξ‖ ^ 2) (Metric.ball 0 1)ᶜ volume ∧
      Real.sqrt (∫ ξ in (Metric.ball 0 1)ᶜ, ‖lowFreqProfileA₁ 0 u₁ t ξ‖ ^ 2) ≤
        C * l1WeightedNorm n 0 u₁ * Real.exp (-t / 4) := by
  obtain ⟨C_tail, hC_tail_pos, hC_tail⟩ := integral_compl_ball_exp_neg_fourth_le n zero_lt_one
  refine ⟨(2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt C_tail, by positivity, fun u₁ hu₁ t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  refine ⟨((memLp_lowFreqProfileA₁_zero u₁ ht_pos).integrable_norm_pow
    two_ne_zero).integrableOn, ?_⟩
  have hS : MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖ξ‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hint_exp : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-1 * t * ‖ξ‖ ^ 4))
      {ξ | 1 ≤ ‖ξ‖} volume := (integrable_exp_neg_fourth n ht_pos).integrableOn.congr_fun
    (fun ξ _ ↦ by dsimp only; congr 1; ring) hS
  have hosc_le : ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖ξ‖},
      Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ≤
      (Real.sqrt C_tail * Real.exp (-t / 4)) ^ 2 := by
    refine ((setIntegral_mono_on (integrable_exp_mul_sin_sq_div_norm_sq n ht_pos).integrableOn
      hint_exp hS fun ξ hξ ↦ ?_).trans (hC_tail t ht)).trans_eq ?_
    · rw [neg_one_mul]; exact mul_le_of_le_one_right (Real.exp_pos _).le
        (div_le_one_of_le₀ ((Real.sin_sq_le_one _).trans (one_le_pow₀ hξ)) (sq_nonneg _))
    · rw [one_div, mul_pow, Real.sq_sqrt hC_tail_pos.le, sq (Real.exp _), ← Real.exp_add]
      congr 2; ring
  rw [compl_ball_eq_setOf_one_le]; exact (l2_lowFreqProfileA₁_zero_bound_of_osc_le _
    (by positivity) hu₁ hosc_le).trans_eq (by ring)

/-- Full-space $L^2(\mathbb{R}^n; \mathbb{C})$ polynomial decay bound for $A_1^0(t, \cdot)$ in
dimensions $n \ge 3$ for all $t \ge 1$. -/
theorem l2_lowFreqProfileA₁_zero_le_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ C > 0, ∀ (u₁ : EuclideanSpace ℝ (Fin n) → ℝ), MemL1Weighted n 0 u₁ → ∀ t ≥ 1,
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin n), ‖lowFreqProfileA₁ 0 u₁ t ξ‖ ^ 2) ≤
        C * l1WeightedNorm n 0 u₁ * t ^ (-(n : ℝ) / 8 + 1 / 4) := by
  obtain ⟨_, _, C₂, hC₂_pos, _, _, hupp⟩ :=
    exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_of_three_le n hn
  obtain ⟨C_ext, hC_ext_pos, hext⟩ := l2_compl_ball_lowFreqProfileA₁_zero_le n
  have hβ_nn : 0 ≤ (n : ℝ) / 8 - 1 / 4 := by
    have : (3 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); linarith
  obtain ⟨K, hK_pos, hexp⟩ := exp_neg_div_eight_le_one_add_rpow hβ_nn
  let C_cb : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt C₂
  refine ⟨C_cb + C_ext * K, by dsimp only [C_cb]; positivity, fun u₁ hu₁ t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hsplit := integral_add_compl (s := Metric.closedBall 0 1) measurableSet_closedBall
    ((memLp_lowFreqProfileA₁_zero u₁ ht_pos).integrable_norm_pow two_ne_zero)
  have hosc_cb : ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ≤
      (Real.sqrt C₂ * t ^ (-(n : ℝ) / 8 + 1 / 4)) ^ 2 := (hupp t ht_pos).trans_eq (by
    symm; rw [mul_pow, Real.sq_sqrt hC₂_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    congr 2; ring)
  have hcb_le := l2_lowFreqProfileA₁_zero_bound_of_osc_le _ (by positivity) hu₁ hosc_cb
  have h1 := (Real.sqrt_le_sqrt (setIntegral_mono_set (hext u₁ hu₁ t ht).1
    (.of_forall fun _ ↦ sq_nonneg _)
    (compl_subset_compl.2 Metric.ball_subset_closedBall).eventuallySubset)).trans
    (hext u₁ hu₁ t ht).2
  have h2 : Real.exp (-t / 4) ≤ K * t ^ (-(n : ℝ) / 8 + 1 / 4) :=
    ((Real.exp_le_exp.2 (by linarith : -t / 4 ≤ -t / 8)).trans (hexp t ht_pos.le)).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht_pos (by linarith)
        (neg_nonpos.2 hβ_nn)) hK_pos.le).trans_eq (by congr 2; ring))
  have hext_le := h1.trans (mul_le_mul_of_nonneg_left h2
    (mul_nonneg hC_ext_pos.le (l1WeightedNorm_nonneg n 0 u₁)))
  dsimp only [C_cb]; linarith [(Real.sqrt_le_sqrt hsplit.symm.le).trans (sqrt_add_le_local
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)), hcb_le, hext_le]

/-- Unified full-space $L^2(\mathbb{R}^n; \mathbb{C})$ bound for $A_1^0(t, \cdot)$ across all
dimensions $n \ge 1$ and times $t \ge e$. -/
theorem l2_lowFreqProfileA₁_zero_le_all_dim {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ (u₁ : EuclideanSpace ℝ (Fin n) → ℝ), MemL1Weighted n 0 u₁ → ∀ t ≥ Real.exp 1,
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin n), ‖lowFreqProfileA₁ 0 u₁ t ξ‖ ^ 2) ≤
        C * l1WeightedNorm n 0 u₁ * (if n = 1 then Real.sqrt t else if n = 2 then
          Real.sqrt (Real.log t) else t ^ (-(n : ℝ) / 8 + 1 / 4)) := by
  obtain ⟨C₀, hC₀_pos, hosc⟩ := integral_exp_mul_sin_sq_div_norm_sq_le hn
  refine ⟨(2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt C₀, by positivity, fun u₁ hu₁ t ht ↦ ?_⟩
  have ht_pos : 0 < t := (Real.exp_pos 1).trans_le ht
  let β : ℝ := if n = 1 then Real.sqrt t else if n = 2 then Real.sqrt (Real.log t)
    else t ^ (-(n : ℝ) / 8 + 1 / 4)
  have hβ_nn : 0 ≤ β := by dsimp only [β]; split_ifs <;> positivity
  have hβ_sq : β ^ 2 =
      if n = 1 then t else if n = 2 then Real.log t else t ^ (-(n : ℝ) / 4 + 1 / 2) := by
    dsimp only [β]; rcases eq_or_ne n 1 with rfl | hn1; · simp [Real.sq_sqrt ht_pos.le]
    rcases eq_or_ne n 2 with rfl | hn2
    · simp [hn1, Real.sq_sqrt (le_trans zero_le_one
        ((Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) ht)))]
    · simp only [hn1, hn2, ↓reduceIte]
      rw [← Real.rpow_natCast (t ^ _) 2, ← Real.rpow_mul ht_pos.le]; congr 1; ring
  have hosc_bd := (hosc t ht).2.trans_eq
    (by rw [mul_pow, Real.sq_sqrt hC₀_pos.le, hβ_sq] : _ = (Real.sqrt C₀ * β) ^ 2)
  exact (l2_lowFreqProfileA₁_zero_bound_of_osc_le _
    (mul_nonneg (Real.sqrt_nonneg C₀) hβ_nn) hu₁ hosc_bd).trans_eq (by dsimp only [β]; ring)

/-! ### 2. Master Global Two-Profile Remainder Estimate -/

private lemma sqrt_norm_sq_toLp {E : Type*} [MeasurableSpace E] {μ : Measure E} {f : E → ℂ}
    (hf : MemLp f 2 μ) : Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖hf.toLp f‖ := by
  rw [← MeasureTheory.MemLp.norm_toLp_sq hf, Real.sqrt_sq (norm_nonneg _)]
private lemma memLp_l2_add_le {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℂ}
    {a b : ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (ha : Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ a) (hb : Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ b) :
    MemLp (fun x ↦ f x + g x) 2 μ ∧ Real.sqrt (∫ x, ‖f x + g x‖ ^ 2 ∂μ) ≤ a + b := by
  have hm : MemLp (fun x ↦ f x + g x) 2 μ := hf.add hg
  have htoLp : hm.toLp (fun x ↦ f x + g x) = hf.toLp f + hg.toLp g := by
    ext1; filter_upwards [hm.coeFn_toLp, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
      hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3 h4; rw [h1, h2, Pi.add_apply, h3, h4]
  refine ⟨hm, ?_⟩; rw [sqrt_norm_sq_toLp hm, htoLp]
  exact (norm_add_le _ _).trans (by rw [← sqrt_norm_sq_toLp hf, ← sqrt_norm_sq_toLp hg]; linarith)
private lemma memLp_l2_sub_le {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℂ}
    {a b : ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (ha : Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ a) (hb : Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ b) :
    MemLp (fun x ↦ f x - g x) 2 μ ∧ Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ a + b := by
  have hneg : MemLp (fun x ↦ -g x) 2 μ := hg.neg
  simpa only [sub_eq_add_neg] using memLp_l2_add_le hf hneg ha (by simpa only [norm_neg] using hb)
private lemma sqrt_integral_le_sum_three_cover {n : ℕ} {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin n))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hS₃ : MeasurableSet S₃)
    (hcov : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ∈ S₁ ∨ ξ ∈ S₂ ∨ ξ ∈ S₃)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_nn : ∀ ξ, 0 ≤ g ξ) (hg_int : Integrable g volume) :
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
  linarith [Real.sqrt_le_sqrt hm, sqrt_add_le_local (add_nonneg hI1 hI2) hI3,
    sqrt_add_le_local hI1 hI2]
private lemma five_sq_sum_le {i₁ i₂ i₃ i₄ i₅ C₁ C₂ C₃ C₄ C₅ W₀ W₁ r : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅)
    (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁) (hr : 0 ≤ r)
    (h1 : i₁ ≤ (C₁ * W₀ * r) ^ 2) (h2 : i₂ ≤ (C₂ * W₀ * r) ^ 2) (h3 : i₃ ≤ (C₃ * W₀ * r) ^ 2)
    (h4 : i₄ ≤ (C₄ * W₁ * r) ^ 2) (h5 : i₅ ≤ (C₅ * W₁ * r) ^ 2) :
    5 * (i₁ + i₂ + i₃ + i₄ + i₅) ≤ (5 * (C₁ + C₂ + C₃ + C₄ + C₅) * (W₀ + W₁) * r) ^ 2 := by
  set a₁ := C₁ * W₀ * r; set a₂ := C₂ * W₀ * r; set a₃ := C₃ * W₀ * r
  set a₄ := C₄ * W₁ * r; set a₅ := C₅ * W₁ * r; set S := (C₁ + C₂ + C₃ + C₄ + C₅) * (W₀ + W₁) * r
  have ha : 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ 0 ≤ a₄ ∧ 0 ≤ a₅ :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  have hsum : a₁ + a₂ + a₃ + a₄ + a₅ ≤ S := by
    dsimp only [a₁, a₂, a₃, a₄, a₅, S]; nlinarith [mul_nonneg hC₁ hr, mul_nonneg hC₂ hr,
      mul_nonneg hC₃ hr, mul_nonneg hC₄ hr, mul_nonneg hC₅ hr]
  have hsq := (by nlinarith [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2] :
      a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 + a₅ ^ 2 ≤ (a₁ + a₂ + a₃ + a₄ + a₅) ^ 2).trans
    (pow_le_pow_left₀ (by linarith [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2]) hsum 2)
  have h5S : (5 * (C₁ + C₂ + C₃ + C₄ + C₅) * (W₀ + W₁) * r) ^ 2 = 25 * S ^ 2 := by
    dsimp only [S]; ring
  nlinarith [sq_nonneg S]
private lemma l2_closedBall_mildSol_sub_lowFreqA₁_zero_local {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) u,
      MemSobolevPaper n 1 u₀ → MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) →
      IsDampedWaveSolution n u₀ u₁ u → ∀ t ≥ (0 : ℝ),
      IntegrableOn (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        lowFreqProfileA₁ 0 (⇑u₁) t ξ‖ ^ 2) (Metric.closedBall 0 1) volume ∧
      Real.sqrt (∫ ξ in Metric.closedBall 0 1, ‖(bochnerPlancherelReal n (u t)) ξ -
        lowFreqProfileA₁ 0 (⇑u₁) t ξ‖ ^ 2) ≤
        C * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) * (1 + t) ^ (-(n : ℝ) / 8) := by
  have hγ₁ : (n = 1 ∧ (1 / 2 : ℝ) < 1) ∨ (n = 2 ∧ (0 : ℝ) < 1) ∨ (3 ≤ n ∧ (0 : ℝ) ≤ 1) := by
    rcases eq_or_ne n 1 with rfl | _; · exact Or.inl ⟨rfl, by norm_num⟩
    rcases eq_or_ne n 2 with rfl | _
    exacts [Or.inr (Or.inl ⟨rfl, by norm_num⟩), Or.inr (Or.inr ⟨by omega, zero_le_one⟩)]
  obtain ⟨C₁, hC₁, hb₁⟩ :=
    l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀_le hn (γ := 0) le_rfl
  obtain ⟨C₂, hC₂, hb₂⟩ := l2_closedBall_lowFreqProfileB₀_le hn 0
  obtain ⟨C₃, hC₃, hb₃⟩ := l2_closedBall_quartic_waveKernel₁_bochnerFourier_le hn
  obtain ⟨C₄, hC₄, hb₄⟩ := l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁_le hn hγ₁
  obtain ⟨C₅, hC₅, hb₅⟩ := l2_closedBall_lowFreqProfileB₁_le hn (k := 1) le_rfl
  refine ⟨5 * (C₁ + C₂ + C₃ + C₄ + C₅), by positivity, fun u₀ u₁ u hu₀ hu₀_w hu₁_w hu t ht ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin n); let μ := volume.restrict (Metric.closedBall (0 : E) 1)
  let G : E → ℂ := fun ξ ↦ (bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ
  let T₁ : E → ℂ := fun ξ ↦ (waveKernel₀ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ -
    lowFreqProfileA₀ 0 (⇑u₀) t ξ; let T₂ : E → ℂ := lowFreqProfileB₀ 0 (⇑u₀) t
  let T₃ : E → ℂ := fun ξ ↦ ((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ) * (waveKernel₁ t ξ : ℂ) *
    bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ
  let T₄ : E → ℂ := fun ξ ↦ (waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₁ x : ℂ)) ξ -
    lowFreqProfileA₁ 1 (⇑u₁) t ξ; let T₅ : E → ℂ := lowFreqProfileB₁ 1 (⇑u₁) t
  have h1 := hb₁ (⇑u₀) hu₀_w t ht; rw [Nat.floor_zero] at h1
  have h2 := hb₂ (⇑u₀) (by simpa using hu₀_w) t ht; rw [Nat.cast_zero] at h2
  have h3 := hb₃ (⇑u₀) hu₀_w t ht; have h4 := hb₄ (⇑u₁) hu₁_w t ht; rw [Nat.floor_one] at h4
  have h5 := hb₅ (⇑u₁) (by simpa using hu₁_w) t ht; rw [Nat.cast_one] at h5
  let D : E → ℝ := fun x ↦ 5 * (‖T₁ x‖ ^ 2 + ‖T₂ x‖ ^ 2 + ‖T₃ x‖ ^ 2 + ‖T₄ x‖ ^ 2 + ‖T₅ x‖ ^ 2)
  have hD_int : Integrable D μ := ((((h1.1.add h2.1).add h3.1).add h4.1).add h5.1 |>.const_mul
    5).congr (.of_forall fun _ ↦ by dsimp only [D, Pi.add_apply])
  have hae_le : (fun x ↦ ‖G x‖ ^ 2) ≤ᵐ[μ] D := by
    filter_upwards [
      ae_restrict_of_ae (bochnerPlancherelReal_ae_of_isDampedWaveSolution hu₀ hu ht),
      ae_restrict_of_ae (coeFn_bochnerPlancherelReal_of_memL1Weighted le_rfl hu₀_w),
      ae_restrict_of_ae (coeFn_bochnerPlancherelReal_of_memL1Weighted zero_le_one hu₁_w)]
      with x hs h0 h1'
    have hx : G x = T₁ x + T₂ x + T₃ x + T₄ x + T₅ x := by
      dsimp only [G, T₁, T₂, T₃, T₄, T₅]
      rw [hs, waveFourierSol_def, h0, h1', lowFreqProfileA₀_zero_deg, lowFreqProfileA₁_succ 0]
      ring
    have htri : ‖G x‖ ≤ ‖T₁ x‖ + ‖T₂ x‖ + ‖T₃ x‖ + ‖T₄ x‖ + ‖T₅ x‖ := by
      rw [hx]; exact (((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
        (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _)).trans
        (add_le_add_left (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _) _)
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_; dsimp only [D]
    nlinarith [sq_nonneg (‖T₁ x‖ - ‖T₂ x‖), sq_nonneg (‖T₁ x‖ - ‖T₃ x‖),
      sq_nonneg (‖T₁ x‖ - ‖T₄ x‖), sq_nonneg (‖T₁ x‖ - ‖T₅ x‖), sq_nonneg (‖T₂ x‖ - ‖T₃ x‖),
      sq_nonneg (‖T₂ x‖ - ‖T₄ x‖), sq_nonneg (‖T₂ x‖ - ‖T₅ x‖), sq_nonneg (‖T₃ x‖ - ‖T₄ x‖),
      sq_nonneg (‖T₃ x‖ - ‖T₅ x‖), sq_nonneg (‖T₄ x‖ - ‖T₅ x‖)]
  have hG_int : Integrable (fun x ↦ ‖G x‖ ^ 2) μ := hD_int.mono'
    ((((Lp.aestronglyMeasurable (bochnerPlancherelReal n (u t))).sub
      (aestronglyMeasurable_lowFreqProfileA₁_zero (⇑u₁) t)).restrict).norm.pow 2)
    (hae_le.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have sq_bd {f : E → ℂ} {b : ℝ} (h : Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ b) (hb : 0 ≤ b) :
      ∫ x, ‖f x‖ ^ 2 ∂μ ≤ b ^ 2 := (Real.sq_sqrt (integral_nonneg fun _ ↦
    sq_nonneg _)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  set r := (1 + t) ^ (-(n : ℝ) / 8); set W₀ := l1WeightedNorm n 0 (⇑u₀)
  set W₁ := l1WeightedNorm n 1 (⇑u₁); have hr : 0 ≤ r := Real.rpow_nonneg (by linarith) _
  have hW₀ := l1WeightedNorm_nonneg n 0 (⇑u₀); have hW₁ := l1WeightedNorm_nonneg n 1 (⇑u₁)
  have hi₁ := sq_bd (b := C₁ * W₀ * r) (h1.2.trans_eq (by congr 2; ring)) (by positivity)
  have hi₂ := sq_bd (b := C₂ * W₀ * r) (h2.2.trans_eq (by congr 2; ring)) (by positivity)
  have hi₃ := sq_bd (b := C₃ * W₀ * r) (h3.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    (mul_nonneg hC₃.le hW₀))) (by positivity)
  have hi₄ := sq_bd (b := C₄ * W₁ * r) (h4.2.trans_eq (by congr 2; ring)) (by positivity)
  have hi₅ := sq_bd (b := C₅ * W₁ * r) (h5.2.trans_eq (by congr 2; ring)) (by positivity)
  have hint_sum : ∫ x, D x ∂μ = 5 * ((∫ x, ‖T₁ x‖ ^ 2 ∂μ) + (∫ x, ‖T₂ x‖ ^ 2 ∂μ) +
      (∫ x, ‖T₃ x‖ ^ 2 ∂μ) + (∫ x, ‖T₄ x‖ ^ 2 ∂μ) + (∫ x, ‖T₅ x‖ ^ 2 ∂μ)) := by
    have j2 := integral_add h1.1 h2.1; have j3 := integral_add (h1.1.add h2.1) h3.1
    have j4 := integral_add ((h1.1.add h2.1).add h3.1) h4.1
    have j5 := integral_add (((h1.1.add h2.1).add h3.1).add h4.1) h5.1
    dsimp only [Pi.add_apply] at j2 j3 j4 j5; dsimp only [D]
    rw [integral_const_mul, j5, j4, j3, j2]
  have hsq := (integral_mono_ae hG_int hD_int hae_le).trans (hint_sum.trans_le
    (five_sq_sum_le hC₁.le hC₂.le hC₃.le hC₄.le hC₅.le hW₀ hW₁ hr hi₁ hi₂ hi₃ hi₄ hi₅))
  exact ⟨hG_int, (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))⟩

/-- Master global two-profile $L^2(\mathbb{R}^n; \mathbb{C})$ remainder estimate of arbitrary
high-frequency order $k \in \mathbb{N}$ for $n \ge 1$, $l \ge 0$, and $t \ge 1$. -/
theorem l2_mildSol_sub_lowFreqProfileA₁_zero_sub_highFreqProfileC_le
    {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 0 ≤ l) (k : ℕ) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
      MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) → IsDampedWaveSolution n u₀ u₁ u →
      ∀ t ≥ 1, Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        lowFreqProfileA₁ 0 (⇑u₁) t ξ - highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) volume ∧
      Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ -
        highFreqProfileC k (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
        C * ((l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) * (1 + t) ^ (-(n : ℝ) / 8) +
          (sobolevNorm n (l + 1) u₀ + sobolevNorm n l u₁) *
            (1 + t) ^ (-(l + 3 * (k : ℝ) + 4) / 2)) := by
  let E := EuclideanSpace ℝ (Fin n); let S₁ : Set E := Metric.closedBall 0 1
  let S₂ : Set E := {ξ | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt 2}; let S₃ : Set E := {ξ | Real.sqrt 2 ≤ ‖ξ‖}
  have hS₂ : MeasurableSet S₂ := ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)).measurableSet
  have hS₃ : MeasurableSet S₃ := (isClosed_le continuous_const continuous_norm).measurableSet
  have hcov : ∀ ξ : E, ξ ∈ S₁ ∨ ξ ∈ S₂ ∨ ξ ∈ S₃ := fun ξ ↦ by
    rcases le_or_gt ‖ξ‖ 1 with h1 | h1; · exact Or.inl (mem_closedBall_zero_iff.2 h1)
    rcases le_or_gt ‖ξ‖ (Real.sqrt 2) with h2 | h2
    exacts [Or.inr (Or.inl ⟨h1.le, h2⟩), Or.inr (Or.inr h2.le)]
  obtain ⟨C_low, hC_low, hlow⟩ := l2_closedBall_mildSol_sub_lowFreqA₁_zero_local hn
  obtain ⟨C_high, hC_high, hhigh⟩ := l2_highFreq_mildSol_sub_highFreqProfileC_le n hl k
  obtain ⟨C_cb, hC_cb, hcb⟩ := l2_closedBall_sqrt_two_highFreqProfileC_le n k
  obtain ⟨C_mid, hC_mid, hmid⟩ := l2_midShell_mildSol_le n
  obtain ⟨C_ext, hC_ext, hext⟩ := l2_compl_ball_lowFreqProfileA₁_zero_le n
  obtain ⟨K_l1, hK_l1, hexp_l1⟩ :=
    exp_neg_div_eight_le_one_add_rpow (m := (n : ℝ) / 8) (by positivity)
  obtain ⟨K_sob, hK_sob, hexp_sob⟩ :=
    exp_neg_div_eight_le_one_add_rpow (m := (l + 3 * (k : ℝ) + 4) / 2) (by positivity)
  let C : ℝ := max (C_low + 2 * C_ext * K_l1) (C_high + (2 * C_cb + C_mid) * K_sob)
  refine ⟨C, lt_max_of_lt_left (by positivity), fun u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ht; have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hu₀_1 : MemSobolevPaper n 1 u₀ := (sobolevNorm_mono zero_le_one (by linarith) hu₀).1
  let U : E → ℂ := ⇑(bochnerPlancherelReal n (u t)); let A : E → ℂ := lowFreqProfileA₁ 0 (⇑u₁) t
  let P := highFreqProfileC k (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t
  have hmU : MemLp U 2 volume := Lp.memLp _; have hmA := memLp_lowFreqProfileA₁_zero (⇑u₁) ht_pos
  have hmP := memLp_highFreqProfileC_of_pos k u₀ u₁ ht_pos
  have hint_tot := ((hmU.sub hmA).sub hmP).integrable_norm_pow two_ne_zero; refine ⟨hint_tot, ?_⟩
  have hP_sub {S : Set E} (hsub : S ⊆ Metric.closedBall (0 : E) (Real.sqrt 2)) :=
    (Real.sqrt_le_sqrt (setIntegral_mono_set (hcb u₀ u₁ t ht).1
      (.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset)).trans (hcb u₀ u₁ t ht).2
  have hA_sub {S : Set E} (hsub : S ⊆ (Metric.ball (0 : E) 1)ᶜ) :=
    ((Real.sqrt_le_sqrt (setIntegral_mono_set (hext (⇑u₁) (hu₁_w.mono zero_le_one) t ht).1
      (.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset)).trans
      (hext (⇑u₁) (hu₁_w.mono zero_le_one) t ht).2).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (l1WeightedNorm_mono zero_le_one hu₁_w) hC_ext.le)
        (Real.exp_le_exp.2 (by linarith : -t / 4 ≤ -t / 8)) (Real.exp_pos _).le
        (mul_nonneg hC_ext.le (l1WeightedNorm_nonneg n 1 (⇑u₁))))
  have hU_mid := (hmid u₀ u₁ u hu₀_1 hu t ht0).2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (by linarith : -t / 4 ≤ -t / 8)) (mul_nonneg hC_mid.le (by positivity)))
  have hS₁_bd := (memLp_l2_sub_le (hmU.restrict S₁ |>.sub (hmA.restrict S₁)) (hmP.restrict S₁)
    (hlow u₀ u₁ u hu₀_1 hu₀_w hu₁_w hu t ht0).2
    (hP_sub (Metric.closedBall_subset_closedBall (Real.le_sqrt_of_sq_le (by norm_num))))).2
  obtain ⟨hmUA, hbUA⟩ := memLp_l2_sub_le (hmU.restrict S₂) (hmA.restrict S₂) hU_mid
    (hA_sub (by rw [compl_ball_eq_setOf_one_le]; exact fun _ hξ ↦ hξ.1))
  have hS₂_bd := (memLp_l2_sub_le hmUA (hmP.restrict S₂) hbUA
    (hP_sub fun _ hξ ↦ mem_closedBall_zero_iff.2 hξ.2)).2
  have hS₃_bd := (memLp_l2_sub_le (hmU.restrict S₃ |>.sub (hmP.restrict S₃)) (hmA.restrict S₃)
    (hhigh u₀ u₁ u hu₀ hu₁ hu t ht0).2 (hA_sub (by rw [compl_ball_eq_setOf_one_le]; exact
      fun _ hξ ↦ (Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 2)).trans hξ))).2
  dsimp only [Pi.sub_apply] at hS₃_bd
  rw [show (fun ξ ↦ ‖(U ξ - P ξ) - A ξ‖ ^ 2) = fun ξ ↦ ‖U ξ - A ξ - P ξ‖ ^ 2 from
    funext fun ξ ↦ by congr 1; exact congrArg (‖·‖) (by ring)] at hS₃_bd
  have hsum := (sqrt_integral_le_sum_three_cover measurableSet_closedBall hS₂ hS₃ hcov
    (fun _ ↦ sq_nonneg _) hint_tot).trans (add_le_add (add_le_add hS₁_bd hS₂_bd) hS₃_bd)
  dsimp only [U, A, P, Pi.sub_apply] at hsum
  have abs_exp {X Y K a b : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) (hK : 0 ≤ K)
      (hexp : Real.exp (-t / 8) ≤ K * (1 + t) ^ (-(a / b))) :
      X * Real.exp (-t / 8) ≤ K * Y * (1 + t) ^ (-a / b) := by
    rw [show -a / b = -(a / b) by ring]; exact ((mul_le_mul_of_nonneg_left hexp hX).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXY hK)
        (Real.rpow_nonneg (by linarith) _))
  have hl1_abs := abs_exp (l1WeightedNorm_nonneg n 1 (⇑u₁))
    (le_add_of_nonneg_left (l1WeightedNorm_nonneg n 0 (⇑u₀))) hK_l1.le (hexp_l1 t ht0)
  have hsob_abs := abs_exp (add_nonneg (norm_nonneg u₀) (norm_nonneg u₁))
    (add_le_add (norm_toLp_le_sobolevNorm hu₀) (norm_toLp_le_sobolevNorm hu₁)) hK_sob.le
    (hexp_sob t ht0)
  have hnn_l1 := mul_nonneg (add_nonneg (l1WeightedNorm_nonneg n 0 (⇑u₀))
    (l1WeightedNorm_nonneg n 1 (⇑u₁))) (Real.rpow_nonneg (by linarith : 0 ≤ 1 + t) (-(n : ℝ) / 8))
  have hnn_sob := mul_nonneg (add_nonneg (sobolevNorm_nonneg n (l + 1) u₀) (sobolevNorm_nonneg
    n l u₁)) (Real.rpow_nonneg (by linarith : 0 ≤ 1 + t) (-(l + 3 * (k : ℝ) + 4) / 2))
  linarith [mul_le_mul_of_nonneg_left hl1_abs (by positivity : 0 ≤ 2 * C_ext),
    mul_le_mul_of_nonneg_left hsob_abs (by positivity : 0 ≤ 2 * C_cb + C_mid),
    mul_le_mul_of_nonneg_right (le_max_left (C_low + 2 * C_ext * K_l1)
      (C_high + (2 * C_cb + C_mid) * K_sob)) hnn_l1,
    mul_le_mul_of_nonneg_right (le_max_right (C_low + 2 * C_ext * K_l1)
      (C_high + (2 * C_cb + C_mid) * K_sob)) hnn_sob]

/-! ### 3. Regularity Threshold Asymptotic Regimes around $l^* = n/4 - 3/2$ -/

private lemma ae_ne_zero_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin n))
    (by simp only [finrank_euclideanSpace, Fintype.card_fin]; exact hn)
  rw [ae_iff]; simp [measure_singleton]
private lemma l1WeightedNorm_zero_u₁_le_dataNormI {n : ℕ} (l : ℝ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hu₁_w : MemL1Weighted n 1 (⇑u₁)) : l1WeightedNorm n 0 (⇑u₁) ≤ dataNormI n l 0 u₀ u₁ :=
  (l1WeightedNorm_mono zero_le_one hu₁_w).trans
    (by simpa only [zero_add] using (l1WeightedNorm_le_dataNormI n l 0 u₀ u₁).2)
private lemma mul_add_rpow_le {C D a b c t : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (ht : 1 ≤ t)
    (hac : a ≤ c) (hbc : b ≤ c) : C * D * (t ^ a + t ^ b) ≤ (2 * C) * D * t ^ c :=
  (mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow_of_exponent_le ht hac)
    (Real.rpow_le_rpow_of_exponent_le ht hbc)) (mul_nonneg hC hD)).trans_eq (by ring)
private lemma master_k_zero_dataNormI {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
      MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) → IsDampedWaveSolution n u₀ u₁ u →
      ∀ t ≥ 1, MemLp (fun ξ ↦ (bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ -
        highFreqProfileC 0 (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ) 2 volume ∧
      Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ -
        highFreqProfileC 0 (⇑(bochnerPlancherelReal n u₀))
          (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
        C * dataNormI n l 0 u₀ u₁ * (t ^ (-(n : ℝ) / 8) + t ^ (-(l + 4) / 2)) := by
  obtain ⟨C, hC, hrem⟩ := l2_mildSol_sub_lowFreqProfileA₁_zero_sub_highFreqProfileC_le hn hl 0
  refine ⟨C, hC, fun u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  refine ⟨((Lp.memLp _).sub (memLp_lowFreqProfileA₁_zero (⇑u₁) ht_pos)).sub
    (memLp_highFreqProfileC_of_pos 0 u₀ u₁ ht_pos), ?_⟩
  have hbd := (hrem u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht).2
  rw [Nat.cast_zero, mul_zero, add_zero] at hbd
  have hI1 : l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁) ≤ dataNormI n l 0 u₀ u₁ := by
    rw [dataNormI_def, zero_add]; linarith [sobolevNorm_nonneg n (l + 1) u₀,
      sobolevNorm_nonneg n l u₁]
  have hI2 : sobolevNorm n (l + 1) u₀ + sobolevNorm n l u₁ ≤ dataNormI n l 0 u₀ u₁ := by
    rw [dataNormI_def]; linarith [l1WeightedNorm_nonneg n 0 (⇑u₀),
      l1WeightedNorm_nonneg n (0 + 1) (⇑u₁)]
  have hr1 := Real.rpow_le_rpow_of_nonpos ht_pos (by linarith : t ≤ 1 + t)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)] : -(n : ℝ) / 8 ≤ 0)
  have hr2 := Real.rpow_le_rpow_of_nonpos ht_pos (by linarith : t ≤ 1 + t)
    (by linarith : -(l + 4) / 2 ≤ 0)
  have hInn := dataNormI_nonneg n l 0 u₀ u₁
  exact hbd.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hI1 hr1 (Real.rpow_nonneg (by linarith) _) hInn)
    (mul_le_mul hI2 hr2 (Real.rpow_nonneg (by linarith) _) hInn)) hC.le).trans_eq (by ring))
private lemma l2_mildSol_sub_highFreq_zero_general_le {n : ℕ} (hn : 3 ≤ n) {l β : ℝ} (hl : 0 ≤ l)
    (hβ1 : -(n : ℝ) / 8 + 1 / 4 ≤ β) (hβ2 : -(l + 4) / 2 ≤ β) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
      MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) → IsDampedWaveSolution n u₀ u₁ u →
      ∀ t ≥ 1, Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2) volume ∧
      Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ -
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2) ≤
        C * dataNormI n l 0 u₀ u₁ * t ^ β := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨C_m, hC_m, hm_bd⟩ := master_k_zero_dataNormI hn1 hl
  obtain ⟨C_A, hC_A, hA_bd⟩ := l2_lowFreqProfileA₁_zero_le_of_three_le hn
  refine ⟨2 * (C_m + C_A), by positivity, fun u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hm_rem, hrem_le⟩ := hm_bd u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht
  have hA_le := (hA_bd (⇑u₁) (hu₁_w.mono zero_le_one) t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (l1WeightedNorm_zero_u₁_le_dataNormI l u₀ u₁ hu₁_w) hC_A.le)
    (Real.rpow_nonneg ht_pos.le _))
  obtain ⟨hm_sum, hsum_le⟩ :=
    memLp_l2_add_le hm_rem (memLp_lowFreqProfileA₁_zero (⇑u₁) ht_pos) hrem_le hA_le
  have hae_sq : (fun ξ ↦ ‖((bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ -
      highFreqProfileC 0 (⇑(bochnerPlancherelReal n u₀))
        (⇑(bochnerPlancherelReal n u₁)) t ξ) + lowFreqProfileA₁ 0 (⇑u₁) t ξ‖ ^ 2) =ᵐ[volume]
      fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2 := by
    filter_upwards [ae_ne_zero_of_one_le hn1] with ξ hξ
    rw [highFreqProfileC_zero_eq _ _ t hξ]; congr 2; ring
  refine ⟨(integrable_congr hae_sq).1 (hm_sum.integrable_norm_pow two_ne_zero), ?_⟩
  rw [← integral_congr_ae hae_sq]
  have hr :=
    Real.rpow_le_rpow_of_exponent_le ht (by linarith : -(n : ℝ) / 8 ≤ -(n : ℝ) / 8 + 1 / 4)
  have hI_nn := dataNormI_nonneg n l 0 u₀ u₁
  refine (hsum_le.trans ?_).trans
    (mul_add_rpow_le (C := C_m + C_A) (by positivity) hI_nn ht hβ1 hβ2)
  linarith [mul_le_mul_of_nonneg_left hr (mul_nonneg hC_m.le hI_nn),
    mul_nonneg (mul_nonneg hC_A.le hI_nn) (Real.rpow_nonneg ht_pos.le (-(l + 4) / 2))]
private lemma l2_mildSol_sub_lowFreq_zero_general_le {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
      MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) → IsDampedWaveSolution n u₀ u₁ u →
      ∀ t ≥ 1, MemLp (fun ξ ↦ (bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ)
        2 volume ∧
      Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ‖ ^ 2) ≤
        C * dataNormI n l 0 u₀ u₁ * (t ^ (-(n : ℝ) / 8) + t ^ (-(l + 1) / 2)) := by
  obtain ⟨C_m, hC_m, hm_bd⟩ := master_k_zero_dataNormI hn hl
  obtain ⟨C_P, hC_P, hP_bd⟩ := norm_highFreqProfileCLp_zero_le n hl
  refine ⟨C_m + C_P, by positivity, fun u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hm_P := memLp_highFreqProfileC_of_pos 0 u₀ u₁ ht_pos
  obtain ⟨hm_rem, hrem_le⟩ := hm_bd u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht
  have hP_l2 : Real.sqrt (∫ ξ, ‖highFreqProfileC 0 (⇑(bochnerPlancherelReal n u₀))
      (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) ≤
      C_P * dataNormI n l 0 u₀ u₁ * t ^ (-(l + 1) / 2) := by
    rw [sqrt_norm_sq_toLp hm_P, show hm_P.toLp _ = highFreqProfileCLp 0 u₀ u₁ t by
      rw [highFreqProfileCLp_def]; split_ifs; rfl]
    exact (hP_bd u₀ u₁ hu₀ t ht_pos).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sobolevNorm_le_dataNormI n l 0 u₀ u₁).1 hC_P.le)
      (Real.rpow_nonneg ht_pos.le _))
  obtain ⟨hm_sum, hsum_le⟩ := memLp_l2_add_le hm_rem hm_P hrem_le hP_l2
  simp_rw [sub_add_cancel] at hm_sum hsum_le; refine ⟨hm_sum, ?_⟩
  have hr := Real.rpow_le_rpow_of_exponent_le ht (by linarith : -(l + 4) / 2 ≤ -(l + 1) / 2)
  have hI_nn := dataNormI_nonneg n l 0 u₀ u₁
  linarith [hsum_le, mul_le_mul_of_nonneg_left hr (mul_nonneg hC_m.le hI_nn),
    mul_nonneg (mul_nonneg hC_P.le hI_nn) (Real.rpow_nonneg ht_pos.le (-(n : ℝ) / 8))]
private lemma l2_mildSol_sub_leading_le {n : ℕ} (hn : 1 ≤ n) {l β : ℝ} (hl : 0 ≤ l)
    (hβ1 : -(n : ℝ) / 8 ≤ β) (hβ2 : -(l + 1) / 2 ≤ β) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
      MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) → IsDampedWaveSolution n u₀ u₁ u →
      ∀ t ≥ 1, Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
            (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ)‖ ^ 2) volume ∧
      Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ -
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ)‖ ^ 2) ≤
        C * dataNormI n l 0 u₀ u₁ * t ^ β := by
  obtain ⟨C₀, hC₀, hgen⟩ := l2_mildSol_sub_lowFreq_zero_general_le hn hl
  refine ⟨2 * C₀, by positivity, fun u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht ↦ ?_⟩
  obtain ⟨hm, hbd⟩ := hgen u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht
  simp_rw [← lowFreqProfileA₁_zero_eq_leading]; exact ⟨hm.integrable_norm_pow two_ne_zero,
    hbd.trans (mul_add_rpow_le hC₀.le (dataNormI_nonneg n l 0 u₀ u₁) ht hβ1 hβ2)⟩

/-- Subcritical global Fourier-space asymptotic bound in the very low regularity regime
($n \ge 18$, $0 \le l \le n/4 - 9/2$), with rate $t^{-(l+4)/2}$ for all $t \ge 1$. -/
theorem l2_mildSol_sub_highFreq_subcritical_veryLow_le {n : ℕ} (hn : 18 ≤ n) {l : ℝ}
    (hl : 0 ≤ l ∧ l ≤ (n : ℝ) / 4 - 9 / 2) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
      MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) → IsDampedWaveSolution n u₀ u₁ u →
      ∀ t ≥ 1, Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2) volume ∧
      Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ -
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2) ≤
        C * dataNormI n l 0 u₀ u₁ * t ^ (-(l + 4) / 2) :=
  l2_mildSol_sub_highFreq_zero_general_le (by omega) hl.1 (by linarith [hl.2]) le_rfl

/-- Subcritical global Fourier-space asymptotic bound in the intermediate subcritical regime,
with rate $t^{-n/8 + 1/4}$ for all $t \ge 1$. -/
theorem l2_mildSol_sub_highFreq_subcritical_mid_le {n : ℕ} {l : ℝ}
    (hreg : ((n : ℝ) / 4 - 9 / 2 < l ∧ l < (n : ℝ) / 4 - 3 / 2 ∧ 18 ≤ n) ∨
      (0 ≤ l ∧ l < (n : ℝ) / 4 - 3 / 2 ∧ 7 ≤ n ∧ n ≤ 17)) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
      MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) → IsDampedWaveSolution n u₀ u₁ u →
      ∀ t ≥ 1, Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2) volume ∧
      Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ -
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2) ≤
        C * dataNormI n l 0 u₀ u₁ * t ^ (-(n : ℝ) / 8 + 1 / 4) := by
  rcases hreg with ⟨hl1, _, hn18⟩ | ⟨hl0, _, _, hn17⟩
  · have : (18 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn18)
    exact l2_mildSol_sub_highFreq_zero_general_le (by omega) (by linarith) le_rfl (by linarith)
  · have : (n : ℝ) ≤ 17 := (by exact_mod_cast hn17)
    exact l2_mildSol_sub_highFreq_zero_general_le (by omega) hl0 le_rfl (by linarith)

/-- Critical global Fourier-space asymptotic bound at $l = n/4 - 3/2$ ($n \ge 6$), subtracting
both leading profiles with remainder rate $t^{-n/8}$ for $t \ge 1$. -/
theorem l2_mildSol_sub_both_critical_le {n : ℕ} (hn : 6 ≤ n) {l : ℝ}
    (hl : l = (n : ℝ) / 4 - 3 / 2) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
      MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) → IsDampedWaveSolution n u₀ u₁ u →
      ∀ t ≥ 1, Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) -
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2) volume ∧
      Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ -
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) -
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2) ≤
        C * dataNormI n l 0 u₀ u₁ * t ^ (-(n : ℝ) / 8) := by
  have hn1 : 1 ≤ n := by omega
  have hl0 : 0 ≤ l := by have : (6 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); linarith
  obtain ⟨C₀, hC₀, hm_bd⟩ := master_k_zero_dataNormI hn1 hl0
  refine ⟨2 * C₀, by positivity, fun u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht ↦ ?_⟩
  obtain ⟨hm_rem, hrem_le⟩ := hm_bd u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht
  have hae_sq : (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ -
      highFreqProfileC 0 (⇑(bochnerPlancherelReal n u₀))
        (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ^ 2) =ᵐ[volume]
      fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) -
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (bochnerPlancherelReal n u₀) ξ‖ ^ 2 := by
    filter_upwards [ae_ne_zero_of_one_le hn1] with ξ hξ
    rw [lowFreqProfileA₁_zero_eq_leading, highFreqProfileC_zero_eq _ _ t hξ]
  refine ⟨(integrable_congr hae_sq).1 (hm_rem.integrable_norm_pow two_ne_zero), ?_⟩
  rw [← integral_congr_ae hae_sq]; exact hrem_le.trans (mul_add_rpow_le hC₀.le
    (dataNormI_nonneg n l 0 u₀ u₁) ht le_rfl (by linarith))

/-- Supercritical global Fourier-space asymptotic bound just above the threshold
($l \le n/4 - 1$), with remainder rate $t^{-(l+1)/2}$ for all $t \ge 1$. -/
theorem l2_mildSol_sub_lowFreq_supercritical_near_le {n : ℕ} {l : ℝ}
    (hreg : ((n : ℝ) / 4 - 3 / 2 < l ∧ l ≤ (n : ℝ) / 4 - 1 ∧ 6 ≤ n) ∨
      (0 ≤ l ∧ l ≤ (n : ℝ) / 4 - 1 ∧ (n = 4 ∨ n = 5))) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
      MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) → IsDampedWaveSolution n u₀ u₁ u →
      ∀ t ≥ 1, Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
            (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ)‖ ^ 2) volume ∧
      Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ -
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ)‖ ^ 2) ≤
        C * dataNormI n l 0 u₀ u₁ * t ^ (-(l + 1) / 2) := by
  rcases hreg with ⟨hl1, hl2, hn6⟩ | ⟨hl0, hl2, _⟩
  · have : (6 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn6)
    exact l2_mildSol_sub_leading_le (by omega) (by linarith) (by linarith) le_rfl
  · exact l2_mildSol_sub_leading_le (by omega) hl0 (by linarith) le_rfl

/-- Supercritical global Fourier-space asymptotic bound in the high-regularity or low-dimensional
regime ($l > n/4 - 1$ for $n \ge 4$, or $l \ge 0$ for $n \le 3$), with rate $t^{-n/8}$. -/
theorem l2_mildSol_sub_lowFreq_supercritical_high_le {n : ℕ} {l : ℝ}
    (hreg : ((n : ℝ) / 4 - 1 < l ∧ 4 ≤ n) ∨ (0 ≤ l ∧ (n = 1 ∨ n = 2 ∨ n = 3))) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
      MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) → IsDampedWaveSolution n u₀ u₁ u →
      ∀ t ≥ 1, Integrable (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ -
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
            (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ)‖ ^ 2) volume ∧
      Real.sqrt (∫ ξ, ‖(bochnerPlancherelReal n (u t)) ξ -
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ)‖ ^ 2) ≤
        C * dataNormI n l 0 u₀ u₁ * t ^ (-(n : ℝ) / 8) := by
  rcases hreg with ⟨hl1, hn4⟩ | ⟨hl0, hn123⟩
  · have : (4 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn4)
    exact l2_mildSol_sub_leading_le (by omega) (by linarith) le_rfl (by linarith)
  · have : (n : ℝ) ≤ 3 := (by exact_mod_cast (by omega : n ≤ 3))
    exact l2_mildSol_sub_leading_le (by omega) hl0 le_rfl (by linarith)

/-! ### 4. Physical-Space $L^2(\mathbb{R}^n)$ Decay Rates Below and Above the Threshold -/

private lemma norm_mildSol_three_le_general {n : ℕ} (hn : 3 ≤ n) {l β : ℝ} (hl0 : 0 ≤ l)
    (hβ1 : -(n : ℝ) / 8 + 1 / 4 ≤ β) (hβ2 : -(l + 1) / 2 ≤ β) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
      MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) → IsDampedWaveSolution n u₀ u₁ u →
      ∀ t ≥ 1, ‖u t‖ ≤ C * dataNormI n l 0 u₀ u₁ * t ^ β := by
  obtain ⟨C₁, hC₁, hsub⟩ := l2_mildSol_sub_lowFreq_zero_general_le (by omega : 1 ≤ n) hl0
  obtain ⟨C₂, hC₂, hA⟩ := l2_lowFreqProfileA₁_zero_le_of_three_le hn
  refine ⟨2 * (C₁ + C₂), by positivity, fun u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hm_sub, hsub_le⟩ := hsub u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht
  have hA_le := (hA (⇑u₁) (hu₁_w.mono zero_le_one) t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (l1WeightedNorm_zero_u₁_le_dataNormI l u₀ u₁ hu₁_w) hC₂.le)
    (Real.rpow_nonneg ht_pos.le _))
  have htot := (memLp_l2_add_le hm_sub (memLp_lowFreqProfileA₁_zero (⇑u₁) ht_pos) hsub_le hA_le).2
  simp_rw [sub_add_cancel] at htot; rw [MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), (bochnerPlancherelReal n).norm_map] at htot
  have hr :=
    Real.rpow_le_rpow_of_exponent_le ht (by linarith : -(n : ℝ) / 8 ≤ -(n : ℝ) / 8 + 1 / 4)
  have hI_nn := dataNormI_nonneg n l 0 u₀ u₁
  refine (htot.trans ?_).trans (mul_add_rpow_le (C := C₁ + C₂) (by positivity) hI_nn ht hβ1 hβ2)
  linarith [mul_le_mul_of_nonneg_left hr (mul_nonneg hC₁.le hI_nn),
    mul_nonneg (mul_nonneg hC₂.le hI_nn) (Real.rpow_nonneg ht_pos.le (-(l + 1) / 2))]

/-- Physical-space $L^2(\mathbb{R}^n)$ decay rate at and below the regularity threshold
($n \ge 6$, $0 \le l \le n/4 - 3/2$) for all $t \ge 1$. -/
theorem norm_mildSol_le_of_le_threshold {n : ℕ} (hn : 6 ≤ n) {l : ℝ}
    (hl0 : 0 ≤ l) (hl : l ≤ (n : ℝ) / 4 - 3 / 2) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
      MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) → IsDampedWaveSolution n u₀ u₁ u →
      ∀ t ≥ 1, ‖u t‖ ≤ C * dataNormI n l 0 u₀ u₁ * t ^ (-(l + 1) / 2) :=
  norm_mildSol_three_le_general (by omega) hl0 (by linarith) le_rfl

/-- Unified physical-space $L^2(\mathbb{R}^n)$ bound at and above the regularity threshold across
all dimensions $n \ge 1$ for $t \ge e$. -/
theorem norm_mildSol_le_of_ge_threshold {n : ℕ} {l : ℝ}
    (hreg : (1 ≤ n ∧ n ≤ 6 ∧ 0 ≤ l) ∨ (7 ≤ n ∧ (n : ℝ) / 4 - 3 / 2 ≤ l)) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
      MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) → IsDampedWaveSolution n u₀ u₁ u →
      ∀ t ≥ Real.exp 1, ‖u t‖ ≤ C * dataNormI n l 0 u₀ u₁ * (if n = 1 then Real.sqrt t else
        if n = 2 then Real.sqrt (Real.log t) else t ^ (-(n : ℝ) / 8 + 1 / 4)) := by
  have hprops : 1 ≤ n ∧ 0 ≤ l ∧ (n : ℝ) / 4 - 3 / 2 ≤ l := by
    rcases hreg with ⟨hn1, hn6, hl0⟩ | ⟨hn7, hl1⟩
    · have : (n : ℝ) ≤ 6 := (by exact_mod_cast hn6); exact ⟨hn1, hl0, by linarith⟩
    · have : (7 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn7); exact ⟨by omega, by linarith, hl1⟩
  obtain ⟨C₁, hC₁, hsub⟩ := l2_mildSol_sub_lowFreq_zero_general_le hprops.1 hprops.2.1
  obtain ⟨C₂, hC₂, hA⟩ := l2_lowFreqProfileA₁_zero_le_all_dim hprops.1
  refine ⟨2 * C₁ + C₂, by positivity, fun u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (Real.one_le_exp zero_le_one).trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  obtain ⟨hm_sub, hsub_le⟩ := hsub u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht1
  let β : ℝ := if n = 1 then Real.sqrt t else if n = 2 then Real.sqrt (Real.log t)
    else t ^ (-(n : ℝ) / 8 + 1 / 4)
  have hβ_nn : 0 ≤ β := by dsimp only [β]; split_ifs <;> positivity
  have hA_le := (hA (⇑u₁) (hu₁_w.mono zero_le_one) t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (l1WeightedNorm_zero_u₁_le_dataNormI l u₀ u₁ hu₁_w) hC₂.le) hβ_nn)
  have htot := (memLp_l2_add_le hm_sub (memLp_lowFreqProfileA₁_zero (⇑u₁) ht_pos) hsub_le hA_le).2
  simp_rw [sub_add_cancel] at htot; rw [MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), (bochnerPlancherelReal n).norm_map] at htot
  have hr : t ^ (-(n : ℝ) / 8) ≤ β ∧ t ^ (-(l + 1) / 2) ≤ β := by
    dsimp only [β]; rcases eq_or_ne n 1 with rfl | hn1
    · simp only [↓reduceIte, Real.sqrt_eq_rpow]; exact ⟨Real.rpow_le_rpow_of_exponent_le ht1
        (by norm_num), Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hprops.2.1])⟩
    · rcases eq_or_ne n 2 with rfl | hn2
      · simp only [hn1, ↓reduceIte]
        have h1_le : 1 ≤ Real.sqrt (Real.log t) := Real.sqrt_one ▸ Real.sqrt_le_sqrt
          ((Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) ht))
        exact ⟨(Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)).trans h1_le,
          (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith [hprops.2.1])).trans h1_le⟩
      · simp only [hn1, hn2, ↓reduceIte]
        exact ⟨Real.rpow_le_rpow_of_exponent_le ht1 (by linarith),
          Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hprops.2.2])⟩
  have hI_nn := dataNormI_nonneg n l 0 u₀ u₁
  linarith [mul_le_mul_of_nonneg_left hr.1 (mul_nonneg hC₁.le hI_nn),
    mul_le_mul_of_nonneg_left hr.2 (mul_nonneg hC₁.le hI_nn)]

/-- Physical-space $L^2(\mathbb{R})$ bound in dimension $n = 1$ for $l \ge 0$ and $t \ge e$. -/
theorem norm_mildSol_le_of_ge_threshold_fin_one {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper 1 (l + 1) u₀ → MemSobolevPaper 1 l u₁ →
      MemL1Weighted 1 0 (⇑u₀) → MemL1Weighted 1 1 (⇑u₁) → IsDampedWaveSolution 1 u₀ u₁ u →
      ∀ t ≥ Real.exp 1, ‖u t‖ ≤ C * dataNormI 1 l 0 u₀ u₁ * Real.sqrt t := by
  obtain ⟨C, hC, hbd⟩ := norm_mildSol_le_of_ge_threshold (n := 1) (Or.inl ⟨le_rfl, by omega, hl⟩)
  exact ⟨C, hC, fun u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht ↦ by
    simpa using hbd u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht⟩

/-- Physical-space $L^2(\mathbb{R}^2)$ bound in dimension $n = 2$ for $l \ge 0$ and $t \ge e$. -/
theorem norm_mildSol_le_of_ge_threshold_fin_two {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper 2 (l + 1) u₀ → MemSobolevPaper 2 l u₁ →
      MemL1Weighted 2 0 (⇑u₀) → MemL1Weighted 2 1 (⇑u₁) → IsDampedWaveSolution 2 u₀ u₁ u →
      ∀ t ≥ Real.exp 1, ‖u t‖ ≤ C * dataNormI 2 l 0 u₀ u₁ * Real.sqrt (Real.log t) := by
  obtain ⟨C, hC, hbd⟩ :=
    norm_mildSol_le_of_ge_threshold (n := 2) (Or.inl ⟨by omega, by omega, hl⟩)
  exact ⟨C, hC, fun u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht ↦ by
    simpa using hbd u₀ u₁ u hu₀ hu₁ hu₀_w hu₁_w hu t ht⟩

/-- Physical-space $L^2(\mathbb{R}^n)$ polynomial decay bound in dimensions $n \ge 3$ at and above
the regularity threshold for all $t \ge 1$. -/
theorem norm_mildSol_le_of_ge_threshold_of_three_le {n : ℕ} {l : ℝ}
    (hreg : (3 ≤ n ∧ n ≤ 6 ∧ 0 ≤ l) ∨ (7 ≤ n ∧ (n : ℝ) / 4 - 3 / 2 ≤ l)) :
    ∃ C > 0, ∀ u₀ u₁ u, MemSobolevPaper n (l + 1) u₀ → MemSobolevPaper n l u₁ →
      MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) → IsDampedWaveSolution n u₀ u₁ u →
      ∀ t ≥ 1, ‖u t‖ ≤ C * dataNormI n l 0 u₀ u₁ * t ^ (-(n : ℝ) / 8 + 1 / 4) := by
  rcases hreg with ⟨hn3, hn6, hl0⟩ | ⟨hn7, hl1⟩
  · have : (n : ℝ) ≤ 6 := (by exact_mod_cast hn6)
    exact norm_mildSol_three_le_general hn3 hl0 le_rfl (by linarith)
  · have : (7 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn7)
    exact norm_mildSol_three_le_general (by omega) (by linarith) le_rfl (by linarith)

end Papers.arxiv_1907_09299

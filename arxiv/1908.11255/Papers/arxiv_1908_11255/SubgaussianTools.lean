module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_1908_11255.Defs

import PaperLib.Probability.Concentration.BoundedMomentsMGF
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Subgaussian Concentration, Lévy Approximation, and Matrix Bilinear Tails

Subgaussian moment and MGF bounds for centered complex random variables, linear-form tail
concentration with sharp prefactor `3`, Euclidean perturbation bounds for complex Lévy
concentration functions, and bilinear / matrix-vector concentration bounds for i.i.d. complex
subgaussian random matrices (`arXiv:1908.11255v3`, Section 3.1).

## Main declarations

* `subgaussianConcConst`, `subgaussianConcConst_def`, `subgaussianConcConst_pos`:
  the subgaussian concentration exponent constant `1 / (32 * C ^ 2)`.
* `IsSubgaussianComplexLaw.integrable_norm_rpow_and_integral_le`,
  `IsSubgaussianComplexLaw.integrable_id`, `IsSubgaussianComplexLaw.integrable_norm_sq`,
  `IsSubgaussianComplexLaw.hasSubgaussianMGF_re_mul`:
  layer-cake `L^p` norm moments and real-linear-functional subgaussian MGF bounds for centered
  `C`-subgaussian complex laws.
* `subgaussian_linearForm_concentration_fintype_of_map`,
  `subgaussian_linearForm_concentration_of_map`,
  `subgaussian_linearForm_concentration_fintype`,
  `subgaussian_linearForm_concentration`:
  subgaussian concentration inequality with prefactor `3` for complex linear forms.
* `vecLevyConc_add_ge_sub_subgaussian_of_map`, `vecLevyConc_add_ge_sub_subgaussian`,
  `lawLevyConc_add_ge_sub_subgaussian`:
  Euclidean approximation inequality for the complex Lévy concentration function under
  independent centered subgaussian coordinates.
* `subgaussian_bilinearForm_concentration_general`, `subgaussian_bilinearForm_concentration`,
  `subgaussian_inner_mulVec_concentration`, `subgaussian_row_linearForm_concentration`:
  bilinear-form and row-linear-form tail bounds for i.i.d. subgaussian complex matrices.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`):
- Lemma 3.3:
  `subgaussian_linearForm_concentration_of_map`, `subgaussian_linearForm_concentration`,
  `subgaussian_linearForm_concentration_fintype_of_map`,
  `subgaussian_linearForm_concentration_fintype`.
- Proposition 3.4:
  `vecLevyConc_add_ge_sub_subgaussian_of_map`, `vecLevyConc_add_ge_sub_subgaussian`,
  `lawLevyConc_add_ge_sub_subgaussian`.
- Single-pair / row ingredients for Lemma 3.6:
  `subgaussian_bilinearForm_concentration_general`, `subgaussian_bilinearForm_concentration`,
  `subgaussian_inner_mulVec_concentration`, `subgaussian_row_linearForm_concentration`.

-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Subgaussian concentration constant and `L^p` moment bounds -/

section MomentsAndMGF

/-- Subgaussian concentration exponent constant `1 / (32 * C ^ 2)` associated with a
`C`-subgaussian complex law. -/
def subgaussianConcConst (C : ℝ) : ℝ :=
  1 / (32 * C ^ 2)

/-- Definitional expansion of `subgaussianConcConst`. -/
theorem subgaussianConcConst_def (C : ℝ) :
    subgaussianConcConst C = 1 / (32 * C ^ 2) := by rfl

/-- Positivity of `subgaussianConcConst C` when `C ≠ 0`. -/
theorem subgaussianConcConst_pos_of_ne_zero {C : ℝ} (hC : C ≠ 0) :
    0 < subgaussianConcConst C := by
  rw [subgaussianConcConst_def]
  positivity

/-- Positivity of `subgaussianConcConst C` when `0 < C`. -/
theorem subgaussianConcConst_pos {C : ℝ} (hC : 0 < C) :
    0 < subgaussianConcConst C :=
  subgaussianConcConst_pos_of_ne_zero hC.ne'

/-- Nonnegativity of `subgaussianConcConst C` for all `C : ℝ`. -/
theorem subgaussianConcConst_nonneg (C : ℝ) :
    0 ≤ subgaussianConcConst C := by
  rw [subgaussianConcConst_def]
  positivity

/-- Raw `L^p` norm moment bound (`p > 0`) for a `C`-subgaussian complex probability law `μ`:
`z ↦ ‖z‖ ^ p` is `μ`-integrable and
`∫ z, ‖z‖ ^ p ∂μ ≤ 2 ^ (-p / 2) * p * Real.Gamma (p / 2) * (Real.sqrt 2 * C) ^ p`. -/
theorem IsSubgaussianComplexLaw.integrable_norm_rpow_and_integral_le {μ : Measure ℂ}
    [IsProbabilityMeasure μ] {C : ℝ} (hsub : IsSubgaussianComplexLaw μ C) {p : ℝ} (hp : 0 < p) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ p) μ ∧
      ∫ z : ℂ, ‖z‖ ^ p ∂μ ≤
        2 ^ (-p / 2) * p * Real.Gamma (p / 2) * (Real.sqrt 2 * C) ^ p := by
  have hC : 0 < C := hsub.pos
  set σ : ℝ := Real.sqrt 2 * C
  have hσ : 0 < σ := by positivity
  have hσ_sq : σ ^ 2 = 2 * C ^ 2 := by
    dsimp [σ]
    rw [mul_pow, Real.sq_sqrt zero_le_two]
  have hmeas_norm : AEMeasurable (fun z : ℂ ↦ ‖z‖) μ :=
    continuous_norm.measurable.aemeasurable
  have hmeas_pow : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ p) μ :=
    (hmeas_norm.pow_const p).aestronglyMeasurable
  have hgamma_eq := ProbabilityTheory.two_mul_mul_integral_rpow_exp_neg_two_div_sq_Ioi hp hσ
  have hGpos : 0 < 2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p := by
    have hGp : 0 < Real.Gamma (p / 2) := Real.Gamma_pos_of_pos (half_pos hp)
    positivity
  have hint_rhs : IntegrableOn (fun r : ℝ ↦ r ^ (p - 1) * Real.exp (-2 * r ^ 2 / σ ^ 2))
      (Ioi (0 : ℝ)) volume := by
    by_contra hnot
    rw [integral_undef hnot, mul_zero] at hgamma_eq
    linarith
  have htail_ofReal : ∀ r : ℝ, 0 < r →
      μ {z : ℂ | r < ‖z‖} ≤ ENNReal.ofReal (2 * Real.exp (-2 * r ^ 2 / σ ^ 2)) := by
    intro r hr
    have h1 : μ.real {z : ℂ | r < ‖z‖} ≤ 2 * Real.exp (-2 * r ^ 2 / σ ^ 2) := by
      refine (hsub.tail_le hr).trans_eq ?_
      congr 2
      rw [hσ_sq]
      field_simp [hC.ne']
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal h1
  have hlint_le : ∫⁻ z : ℂ, ENNReal.ofReal (‖z‖ ^ p) ∂μ ≤
      ENNReal.ofReal (2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hmeas_norm hp]
    calc ENNReal.ofReal p *
          ∫⁻ r in Ioi (0 : ℝ), μ {z : ℂ | r < ‖z‖} * ENNReal.ofReal (r ^ (p - 1))
        ≤ ENNReal.ofReal p * ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (2 * (r ^ (p - 1) * Real.exp (-2 * r ^ 2 / σ ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_)
            zero_le
          refine (mul_le_mul_left (htail_ofReal r hr) _).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ = ENNReal.ofReal (2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hint_rhs.const_mul 2)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
                exact mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _)
                  (Real.exp_nonneg _))),
            integral_const_mul, ← ENNReal.ofReal_mul hp.le]
          congr 1
          linarith [hgamma_eq]
  have hfin : ∫⁻ z : ℂ, ‖‖z‖ ^ p‖ₑ ∂μ ≤
      ENNReal.ofReal (2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p) := by
    simpa [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) p)] using hlint_le
  refine ⟨⟨hmeas_pow, hfin.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hmeas_pow]
  exact ENNReal.toReal_le_of_le_ofReal hGpos.le hlint_le

/-- Every positive real moment `‖z‖ ^ p` (`0 < p`) is integrable under a `C`-subgaussian complex
probability law. -/
theorem IsSubgaussianComplexLaw.integrable_norm_rpow {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {C : ℝ} (hsub : IsSubgaussianComplexLaw μ C) {p : ℝ} (hp : 0 < p) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ p) μ :=
  (hsub.integrable_norm_rpow_and_integral_le hp).1

/-- Every `C`-subgaussian complex probability law has integrable first moment (`z ↦ z` is Bochner
integrable). -/
theorem IsSubgaussianComplexLaw.integrable_id {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {C : ℝ} (hsub : IsSubgaussianComplexLaw μ C) :
    Integrable (id : ℂ → ℂ) μ := by
  have h1 : Integrable (fun z : ℂ ↦ ‖z‖) μ := by
    simpa using hsub.integrable_norm_rpow one_pos
  exact (integrable_norm_iff aestronglyMeasurable_id).mp h1

/-- Every `C`-subgaussian complex probability law has finite second moment (`z ↦ ‖z‖ ^ 2` is
integrable). -/
theorem IsSubgaussianComplexLaw.integrable_norm_sq {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {C : ℝ} (hsub : IsSubgaussianComplexLaw μ C) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ := by
  simpa [Real.rpow_two] using hsub.integrable_norm_rpow two_pos

/-- Explicit even-moment bound `∫ z, ‖z‖ ^ (2 * k) ∂μ ≤ 2 * k! * C ^ (2 * k)` (`k ≥ 1`) for a
`C`-subgaussian complex probability law. -/
theorem IsSubgaussianComplexLaw.integrable_norm_pow_two_mul_and_integral_le {μ : Measure ℂ}
    [IsProbabilityMeasure μ] {C : ℝ} (hsub : IsSubgaussianComplexLaw μ C) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ (2 * k)) μ ∧
      ∫ z : ℂ, ‖z‖ ^ (2 * k) ∂μ ≤ 2 * (k.factorial : ℝ) * C ^ (2 * k) := by
  rcases k with _ | m
  · omega
  · have hp : (0 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) := by positivity
    obtain ⟨hint, hle⟩ := hsub.integrable_norm_rpow_and_integral_le hp
    have hint_nat : Integrable (fun z : ℂ ↦ ‖z‖ ^ (2 * (m + 1))) μ := by
      simpa only [Real.rpow_natCast] using hint
    refine ⟨hint_nat, ?_⟩
    have hint_eq : (∫ z : ℂ, ‖z‖ ^ (2 * (m + 1)) ∂μ) =
        ∫ z : ℂ, ‖z‖ ^ ((2 * (m + 1) : ℕ) : ℝ) ∂μ := by
      simp only [Real.rpow_natCast]
    rw [hint_eq]
    refine hle.trans_eq ?_
    have hdiv : ((2 * (m + 1) : ℕ) : ℝ) / 2 = (m : ℝ) + 1 := by push_cast; ring
    have hndiv : -((2 * (m + 1) : ℕ) : ℝ) / 2 = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
    have hpow : (Real.sqrt 2 * C) ^ ((2 * (m + 1) : ℕ) : ℝ) =
        (2 : ℝ) ^ (m + 1) * C ^ (2 * (m + 1)) := by
      rw [Real.rpow_natCast, mul_pow, pow_mul, Real.sq_sqrt zero_le_two]
    have h2cancel : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (m + 1) = 1 := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
    rw [hdiv, hndiv, hpow, Real.Gamma_nat_eq_factorial m, Nat.factorial_succ]
    push_cast
    calc (2 : ℝ) ^ (-((m : ℝ) + 1)) * (2 * ((m : ℝ) + 1)) * (m.factorial : ℝ) *
            (2 ^ (m + 1) * C ^ (2 * (m + 1)))
        = ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (m + 1)) *
            (2 * ((m : ℝ) + 1) * (m.factorial : ℝ) * C ^ (2 * (m + 1))) := by
          push_cast
          ring
      _ = 2 * (((m : ℝ) + 1) * (m.factorial : ℝ)) * C ^ (2 * (m + 1)) := by
          rw [h2cancel]
          ring

private lemma two_pow_mul_sq_factorial_le_two_mul_factorial :
    ∀ k : ℕ, 2 ^ k * k.factorial ^ 2 ≤ (2 * k).factorial
  | 0 => by simp
  | k + 1 => by
    have ih := two_pow_mul_sq_factorial_le_two_mul_factorial k
    have hstep : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have h1 : 2 * (k + 1) * (k + 1) ≤ (2 * k + 2) * (2 * k + 1) := by nlinarith
    have h2 : 2 ^ (k + 1) * (k + 1).factorial ^ 2 =
        (2 * (k + 1) * (k + 1)) * (2 ^ k * k.factorial ^ 2) := by
      rw [Nat.factorial_succ, pow_succ]
      ring
    rw [hstep, h2]
    exact Nat.mul_le_mul h1 ih

private lemma four_mul_sq_factorial_le_two_mul_two_mul_factorial {k : ℕ} (hk : 1 ≤ k) :
    4 * (k.factorial : ℝ) ^ 2 ≤ 2 * ((2 * k).factorial : ℝ) := by
  have hpow : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right two_pos hk
  have hnat : 4 * k.factorial ^ 2 ≤ 2 * (2 * k).factorial :=
    calc 4 * k.factorial ^ 2
        = 2 * (2 * k.factorial ^ 2) := by ring
      _ ≤ 2 * (2 ^ k * k.factorial ^ 2) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hpow)
      _ ≤ 2 * (2 * k).factorial :=
          Nat.mul_le_mul_left 2 (two_pow_mul_sq_factorial_le_two_mul_factorial k)
  exact_mod_cast hnat

private lemma hasSum_exp_real_aux (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma hasSum_even_exp_add_exp_neg_aux (u : ℝ) :
    HasSum (fun k : ℕ ↦ 2 * u ^ (2 * k) / ((2 * k).factorial : ℝ))
      (Real.exp u + Real.exp (-u)) := by
  have hadd : HasSum (fun n : ℕ ↦ (u ^ n + (-u) ^ n) / (n.factorial : ℝ))
      (Real.exp u + Real.exp (-u)) := by
    simpa [add_div] using (hasSum_exp_real_aux u).add (hasSum_exp_real_aux (-u))
  rw [← (mul_right_injective₀ (a := 2) two_ne_zero).hasSum_iff] at hadd
  · exact hadd.congr_fun fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [(even_two_mul k).neg_pow]
      ring
  · intro n hn
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact absurd ⟨k, rfl⟩ hn
    · rw [(Odd.neg_pow ⟨k, rfl⟩ u)]
      ring

private lemma hasSubgaussianMGF_re_mul_of_norm_le_one {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {C : ℝ} (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    HasSubgaussianMGF (fun z : ℂ ↦ (u * z).re) ⟨4 * C ^ 2, by positivity⟩ μ := by
  let Y : ℂ → ℝ := fun z ↦ (u * z).re
  have hY_cont : Continuous Y := Complex.continuous_re.comp (continuous_const.mul continuous_id)
  have hY_meas : Measurable Y := hY_cont.measurable
  have hY_abs : ∀ z : ℂ, |Y z| ≤ ‖z‖ := fun z ↦
    (Complex.abs_re_le_norm (u * z)).trans
      ((norm_mul u z).le.trans (mul_le_of_le_one_left (norm_nonneg z) hu))
  have hY_int : Integrable Y μ :=
    hsub.integrable_id.norm.mono' hY_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]
        exact hY_abs z)
  have hY_mean : ∫ z : ℂ, Y z ∂μ = 0 := by
    have hmul_int : Integrable (fun z : ℂ ↦ u * z) μ := hsub.integrable_id.const_mul u
    have hcomm : ∫ z : ℂ, Y z ∂μ = (∫ z : ℂ, u * z ∂μ).re :=
      Complex.reCLM.integral_comp_comm hmul_int
    rw [hcomm, integral_const_mul, hmean, mul_zero, Complex.zero_re]
  have hcosh : ∀ t : ℝ, Integrable (fun z : ℂ ↦ Real.exp (t * Y z)) μ ∧
      ∫ z : ℂ, (Real.exp (t * Y z) + Real.exp (-(t * Y z))) ∂μ ≤
        2 * Real.exp (C ^ 2 * t ^ 2) := by
    intro t
    have hpoint (z : ℂ) :
        ∑' k : ℕ, ENNReal.ofReal (2 * (t * Y z) ^ (2 * k) / ((2 * k).factorial : ℝ)) =
          ENNReal.ofReal (Real.exp (t * Y z) + Real.exp (-(t * Y z))) := by
      have hs := hasSum_even_exp_add_exp_neg_aux (t * Y z)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
        have := Even.pow_nonneg (even_two_mul k) (t * Y z); positivity) hs.summable, hs.tsum_eq]
    have hterm_le (k : ℕ) :
        ∫⁻ z : ℂ, ENNReal.ofReal (2 * (t * Y z) ^ (2 * k) / ((2 * k).factorial : ℝ)) ∂μ ≤
          ENNReal.ofReal (2 * ((C ^ 2 * t ^ 2) ^ k / (k.factorial : ℝ))) := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        obtain ⟨hint_norm, hle_norm⟩ := hsub.integrable_norm_pow_two_mul_and_integral_le hk1
        have hY_pow_le : ∀ z : ℂ, Y z ^ (2 * k) ≤ ‖z‖ ^ (2 * k) := fun z ↦ by
          rw [← (even_two_mul k).pow_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hY_abs z) (2 * k)
        have hint_Ypow : Integrable (fun z : ℂ ↦ Y z ^ (2 * k)) μ :=
          hint_norm.mono' (hY_meas.pow_const (2 * k)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun z ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (even_two_mul k) _)]
              exact hY_pow_le z)
        have hle_Ypow : (∫ z : ℂ, Y z ^ (2 * k) ∂μ) ≤ 2 * (k.factorial : ℝ) * C ^ (2 * k) :=
          (integral_mono hint_Ypow hint_norm hY_pow_le).trans hle_norm
        have hint_k : Integrable
            (fun z : ℂ ↦ 2 * (t * Y z) ^ (2 * k) / ((2 * k).factorial : ℝ)) μ :=
          ((hint_Ypow.const_mul (2 * t ^ (2 * k))).div_const
            (((2 * k).factorial : ℝ))).congr
            (Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [mul_pow]; ring)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_k (Filter.Eventually.of_forall fun z ↦ by
          have := Even.pow_nonneg (even_two_mul k) (t * Y z); positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpull : (∫ z : ℂ, 2 * (t * Y z) ^ (2 * k) / ((2 * k).factorial : ℝ) ∂μ) =
            (2 * t ^ (2 * k) / ((2 * k).factorial : ℝ)) * ∫ z : ℂ, Y z ^ (2 * k) ∂μ := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
            dsimp only; rw [mul_pow]; ring)
        rw [hpull]
        have ht_nn : 0 ≤ t ^ (2 * k) := Even.pow_nonneg (even_two_mul k) t
        have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hcomb := four_mul_sq_factorial_le_two_mul_two_mul_factorial hk1
        calc (2 * t ^ (2 * k) / ((2 * k).factorial : ℝ)) * ∫ z : ℂ, Y z ^ (2 * k) ∂μ
            ≤ (2 * t ^ (2 * k) / ((2 * k).factorial : ℝ)) *
                (2 * (k.factorial : ℝ) * C ^ (2 * k)) :=
              mul_le_mul_of_nonneg_left hle_Ypow (by positivity)
          _ = ((C ^ 2 * t ^ 2) ^ k) *
                ((4 * (k.factorial : ℝ)) / ((2 * k).factorial : ℝ)) := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
              ring
          _ ≤ ((C ^ 2 * t ^ 2) ^ k) * (2 / (k.factorial : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_div_iff₀ hfac_pos hkfac_pos]
              linarith
          _ = 2 * ((C ^ 2 * t ^ 2) ^ k / (k.factorial : ℝ)) := by ring
    have hs_rhs := (hasSum_exp_real_aux (C ^ 2 * t ^ 2)).mul_left 2
    have hlint : ∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (t * Y z) + Real.exp (-(t * Y z))) ∂μ ≤
        ENNReal.ofReal (2 * Real.exp (C ^ 2 * t ^ 2)) := by
      rw [lintegral_congr fun z ↦ (hpoint z).symm, lintegral_tsum fun k ↦
        (((((hY_meas.const_mul t).pow_const (2 * k)).const_mul 2).div_const
          _).aemeasurable).ennreal_ofReal]
      exact (tsum_le_tsum hterm_le).trans_eq <| by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_rhs.summable,
          hs_rhs.tsum_eq]
    have hint_sum : Integrable (fun z : ℂ ↦ Real.exp (t * Y z) + Real.exp (-(t * Y z))) μ :=
      ⟨(((hY_meas.const_mul t).exp).add
          ((hY_meas.const_mul t).neg.exp)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ by positivity)).mpr
          (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hint_sum.mono' (hY_meas.const_mul t).exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        linarith [Real.exp_pos (-(t * Y z))]), ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sum
      (Filter.Eventually.of_forall fun _ ↦ by positivity)] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
  refine ⟨fun t ↦ (hcosh t).1, fun t ↦ ?_⟩
  obtain ⟨hint_pos, hsum_le⟩ := hcosh t
  have hint_neg' : Integrable (fun z : ℂ ↦ Real.exp ((-t) * Y z)) μ := (hcosh (-t)).1
  have hint_neg : Integrable (fun z : ℂ ↦ Real.exp (-(t * Y z))) μ := by
    simpa only [neg_mul] using hint_neg'
  have hjensen : 1 ≤ ∫ z : ℂ, Real.exp (-(t * Y z)) ∂μ := by
    have hlin_int : Integrable (fun z : ℂ ↦ (1 : ℝ) + (-t) * Y z) μ :=
      (integrable_const (1 : ℝ)).add (hY_int.const_mul (-t))
    have h1 := integral_mono hlin_int hint_neg' fun z ↦ by
      dsimp only
      linarith [Real.add_one_le_exp ((-t) * Y z)]
    rw [integral_add (integrable_const (1 : ℝ)) (hY_int.const_mul (-t)), integral_const,
      probReal_univ, one_smul, integral_const_mul, hY_mean, mul_zero, add_zero] at h1
    simpa only [neg_mul] using h1
  rw [integral_add hint_pos hint_neg] at hsum_le
  have hmgf_le_two : mgf Y μ t ≤ 2 * Real.exp (C ^ 2 * t ^ 2) - 1 := by
    rw [mgf]
    linarith
  have hexp_sq : 2 * Real.exp (C ^ 2 * t ^ 2) - 1 ≤
      Real.exp ((⟨4 * C ^ 2, by positivity⟩ : ℝ≥0) * t ^ 2 / 2) := by
    have hrew : Real.exp ((⟨4 * C ^ 2, by positivity⟩ : ℝ≥0) * t ^ 2 / 2) =
        Real.exp (C ^ 2 * t ^ 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hrew]
    nlinarith [sq_nonneg (Real.exp (C ^ 2 * t ^ 2) - 1)]
  exact hmgf_le_two.trans hexp_sq

/-- For any centered `C`-subgaussian complex probability law `μ` and any `w : ℂ`, the real linear
functional `z ↦ (w * z).re` has a subgaussian MGF with variance proxy `4 * C ^ 2 * ‖w‖ ^ 2`. -/
theorem IsSubgaussianComplexLaw.hasSubgaussianMGF_re_mul {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {C : ℝ} (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0) (w : ℂ) :
    HasSubgaussianMGF (fun z : ℂ ↦ (w * z).re) ⟨4 * C ^ 2 * ‖w‖ ^ 2, by positivity⟩ μ := by
  by_cases hw : w = 0
  · subst hw
    have hfun0 : (fun z : ℂ ↦ ((0 : ℂ) * z).re) = fun _ : ℂ ↦ (0 : ℝ) := by
      ext z
      simp
    have hparam0 : (⟨4 * C ^ 2 * ‖(0 : ℂ)‖ ^ 2, by positivity⟩ : ℝ≥0) = 0 := by
      ext
      simp
    rw [hfun0, hparam0]
    exact HasSubgaussianMGF.fun_zero
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u : ℂ := w / (‖w‖ : ℂ)
    have hu_norm : ‖u‖ ≤ 1 := by
      simp [u, div_self hnorm_pos.ne']
    have hu_subG := hasSubgaussianMGF_re_mul_of_norm_le_one hsub hmean hu_norm
    have hscaled := hu_subG.const_mul ‖w‖
    have hfun : ∀ z : ℂ, ‖w‖ * (u * z).re = (w * z).re := by
      intro z
      have hwu : (‖w‖ : ℂ) * (u * z) = w * z := by
        dsimp [u]
        rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
      rw [← Complex.re_ofReal_mul, hwu]
    have hparam : NNReal.mk (‖w‖ ^ 2) (sq_nonneg ‖w‖) * ⟨4 * C ^ 2, by positivity⟩ =
        ⟨4 * C ^ 2 * ‖w‖ ^ 2, by positivity⟩ := by
      ext
      change ‖w‖ ^ 2 * (4 * C ^ 2) = 4 * C ^ 2 * ‖w‖ ^ 2
      ring
    exact (hparam ▸ hscaled).congr (Filter.Eventually.of_forall hfun)

end MomentsAndMGF

/-! ### 2. Subgaussian linear-form concentration with prefactor `3` -/

section LinearFormConcentration

private def cubeRootUnity : Fin 3 → ℂ
  | 0 => 1
  | 1 => (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  | 2 => (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

private lemma norm_cubeRootUnity (k : Fin 3) : ‖cubeRootUnity k‖ = 1 := by
  fin_cases k
  · simp [cubeRootUnity]
  · have hsq : ‖cubeRootUnity 1‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [cubeRootUnity]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (cubeRootUnity 1)])
  · have hsq : ‖cubeRootUnity 2‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [cubeRootUnity]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (cubeRootUnity 2)])

private lemma half_norm_le_re_cubeRootUnity_mul (z : ℂ) :
    ‖z‖ / 2 ≤ (cubeRootUnity 0 * z).re ∨
      ‖z‖ / 2 ≤ (cubeRootUnity 1 * z).re ∨
      ‖z‖ / 2 ≤ (cubeRootUnity 2 * z).re := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1, h2⟩ := h
  set r : ℝ := ‖z‖
  have hr_nn : 0 ≤ r := norm_nonneg z
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre0 : (cubeRootUnity 0 * z).re = z.re := by simp [cubeRootUnity]
  have hre1 : (cubeRootUnity 1 * z).re = -1 / 2 * z.re - Real.sqrt 3 / 2 * z.im := by
    simp [cubeRootUnity]
  have hre2 : (cubeRootUnity 2 * z).re = -1 / 2 * z.re + Real.sqrt 3 / 2 * z.im := by
    simp [cubeRootUnity]
  rw [hre0] at h0
  rw [hre1] at h1
  rw [hre2] at h2
  have hrx_pos : 0 < r + z.re := by linarith
  have hy_lo : -(r + z.re) < Real.sqrt 3 * z.im := by linarith
  have hy_hi : Real.sqrt 3 * z.im < r + z.re := by linarith
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hy_sq : 3 * z.im ^ 2 < (r + z.re) ^ 2 := by
    have hmul : (Real.sqrt 3 * z.im) ^ 2 < (r + z.re) ^ 2 := by
      nlinarith
    rwa [mul_pow, hsq3] at hmul
  nlinarith

/-- One-sided subgaussian tail bound along a unit complex direction `u` (`‖u‖ = 1`) for a finite
linear combination of independent centered `C`-subgaussian complex random variables. -/
private lemma subgaussian_re_linearForm_tail_fintype_of_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {ξ : ι → Ω → ℂ}
    (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P) {C : ℝ}
    (hsub : ∀ i, IsSubgaussianComplexLaw (P.map (ξ i)) C) (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    {u : ℂ} (hu : ‖u‖ = 1) (v : ι → ℂ) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s ≤ (u * ∑ i : ι, v i * ξ i ω).re} ≤
      Real.exp (-s ^ 2 / (8 * C ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2)) := by
  let f : ι → ℂ → ℝ := fun i z ↦ ((u * v i) * z).re
  let X : ι → Ω → ℝ := fun i ω ↦ f i (ξ i ω)
  have hf_meas : ∀ i, Measurable (f i) := fun i ↦
    (Complex.continuous_re.comp (continuous_const.mul continuous_id)).measurable
  have hind_X : iIndepFun X P := hind.comp f hf_meas
  let c : ι → ℝ≥0 := fun i ↦ ⟨4 * C ^ 2 * ‖v i‖ ^ 2, by positivity⟩
  have hsubG_X : ∀ i ∈ (Finset.univ : Finset ι), HasSubgaussianMGF (X i) (c i) P := by
    intro i _
    have hprob_i : IsProbabilityMeasure (P.map (ξ i)) :=
      ⟨by rw [Measure.map_apply (hmeas i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hmean_i : ∫ z : ℂ, z ∂(P.map (ξ i)) = 0 := by
      have hint_map : ∫ z : ℂ, z ∂(P.map (ξ i)) = ∫ ω, ξ i ω ∂P := by
        simpa using integral_map (hmeas i).aemeasurable aestronglyMeasurable_id
      rw [hint_map, hmean i]
    have hmap_subG : HasSubgaussianMGF (f i) ⟨4 * C ^ 2 * ‖u * v i‖ ^ 2, by positivity⟩
        (P.map (ξ i)) :=
      (hsub i).hasSubgaussianMGF_re_mul hmean_i (u * v i)
    have hnorm_uv : ‖u * v i‖ = ‖v i‖ := by rw [norm_mul, hu, one_mul]
    have hc_eq : (⟨4 * C ^ 2 * ‖u * v i‖ ^ 2, by positivity⟩ : ℝ≥0) = c i := by
      ext
      dsimp [c]
      rw [hnorm_uv]
    rw [hc_eq] at hmap_subG
    exact HasSubgaussianMGF.of_map (X := f i) (Y := ξ i) (hmeas i).aemeasurable hmap_subG
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_X hsubG_X hs
  have hsum_X : ∀ ω : Ω, (∑ i : ι, X i ω) = (u * ∑ i : ι, v i * ξ i ω).re := by
    intro ω
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [X, f, mul_assoc]
  have hsum_c : ((∑ i : ι, c i : ℝ≥0) : ℝ) = 4 * C ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [NNReal.coe_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    rfl
  simpa only [hsum_X, hsum_c, show 2 * (4 * C ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2) =
    8 * C ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 by ring] using htail

/-- Subgaussian concentration inequality over any finite index type `ι` for independent centered
`C`-subgaussian complex random variables (not required to be identically distributed):
`P(‖∑ i, v i * ξ i‖ ≥ t) ≤ 3 * exp(-c * t^2 / ‖v‖₂^2)` for all `t ≥ 0`. -/
theorem subgaussian_linearForm_concentration_fintype_of_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {ξ : ι → Ω → ℂ}
    (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P) {C : ℝ}
    (hsub : ∀ i, IsSubgaussianComplexLaw (P.map (ξ i)) C) (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    (v : ι → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i : ι, v i * ξ i ω‖} ≤
      3 * Real.exp (-subgaussianConcConst C * t ^ 2 / ‖WithLp.toLp 2 v‖ ^ 2) := by
  let S : Ω → ℂ := fun ω ↦ ∑ i : ι, v i * ξ i ω
  let E : Fin 3 → Set Ω := fun k ↦ {ω | t / 2 ≤ (cubeRootUnity k * S ω).re}
  have hcover : {ω | t ≤ ‖S ω‖} ⊆ E 0 ∪ E 1 ∪ E 2 := by
    intro ω hω
    have ht2 : t / 2 ≤ ‖S ω‖ / 2 := by linarith [Set.mem_ofPred.mp hω]
    rcases half_norm_le_re_cubeRootUnity_mul (S ω) with h0 | h1 | h2
    · exact Or.inl (Or.inl (ht2.trans h0))
    · exact Or.inl (Or.inr (ht2.trans h1))
    · exact Or.inr (ht2.trans h2)
  have hexp_eq : Real.exp (-(t / 2) ^ 2 / (8 * C ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2)) =
      Real.exp (-subgaussianConcConst C * t ^ 2 / ‖WithLp.toLp 2 v‖ ^ 2) := by
    congr 1
    by_cases hv : ‖WithLp.toLp 2 v‖ = 0
    · simp [hv]
    · have hex_i : ∃ i : ι, v i ≠ 0 := by
        by_contra hall
        push Not at hall
        have hv0 : v = 0 := funext hall
        simp [hv0] at hv
      obtain ⟨i₀, _⟩ := hex_i
      have hC : C ≠ 0 := (hsub i₀).pos.ne'
      rw [subgaussianConcConst_def]
      field_simp [hv, hC]
      ring
  have hEk : ∀ k : Fin 3,
      P.real (E k) ≤ Real.exp (-subgaussianConcConst C * t ^ 2 / ‖WithLp.toLp 2 v‖ ^ 2) := by
    intro k
    refine (subgaussian_re_linearForm_tail_fintype_of_map hmeas hind hsub hmean
      (norm_cubeRootUnity k) v (div_nonneg ht zero_le_two)).trans_eq hexp_eq
  have hu1 : P.real {ω | t ≤ ‖S ω‖} ≤ P.real (E 0 ∪ E 1 ∪ E 2) := measureReal_mono hcover
  have hu2 : P.real (E 0 ∪ E 1 ∪ E 2) ≤ P.real (E 0 ∪ E 1) + P.real (E 2) :=
    measureReal_union_le _ _
  have hu3 : P.real (E 0 ∪ E 1) ≤ P.real (E 0) + P.real (E 1) := measureReal_union_le _ _
  linarith [hEk 0, hEk 1, hEk 2]

/-- Subgaussian concentration inequality on `Fin n` for independent centered `C`-subgaussian
complex random variables (not required to be identically distributed). -/
theorem subgaussian_linearForm_concentration_of_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {ξ : Fin n → Ω → ℂ}
    (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P) {C : ℝ}
    (hsub : ∀ i, IsSubgaussianComplexLaw (P.map (ξ i)) C) (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    (v : Fin n → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i : Fin n, v i * ξ i ω‖} ≤
      3 * Real.exp (-subgaussianConcConst C * t ^ 2 / ‖WithLp.toLp 2 v‖ ^ 2) :=
  subgaussian_linearForm_concentration_fintype_of_map hmeas hind hsub hmean v ht

/-- Subgaussian concentration inequality over any finite index type `ι` for independent complex
random variables with common centered `C`-subgaussian law `μ`. -/
theorem subgaussian_linearForm_concentration_fintype {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {μ : Measure ℂ} {C : ℝ}
    (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0) {ξ : ι → Ω → ℂ}
    (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) μ P)
    (v : ι → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i : ι, v i * ξ i ω‖} ≤
      3 * Real.exp (-subgaussianConcConst C * t ^ 2 / ‖WithLp.toLp 2 v‖ ^ 2) := by
  refine subgaussian_linearForm_concentration_fintype_of_map hmeas hind
    (fun i ↦ (hlaw i).map_eq.symm ▸ hsub) (fun i ↦ ?_) v ht
  have hint_map : ∫ z : ℂ, z ∂(P.map (ξ i)) = ∫ ω, ξ i ω ∂P := by
    simpa using integral_map (hmeas i).aemeasurable aestronglyMeasurable_id
  rw [← hint_map, (hlaw i).map_eq, hmean]

/-- Subgaussian concentration inequality on `Fin n` for independent complex random variables with
common centered `C`-subgaussian law `μ`. -/
theorem subgaussian_linearForm_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {μ : Measure ℂ} {C : ℝ}
    (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0) {ξ : Fin n → Ω → ℂ}
    (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) μ P)
    (v : Fin n → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i : Fin n, v i * ξ i ω‖} ≤
      3 * Real.exp (-subgaussianConcConst C * t ^ 2 / ‖WithLp.toLp 2 v‖ ^ 2) :=
  subgaussian_linearForm_concentration_fintype hsub hmean hmeas hind hlaw v ht

end LinearFormConcentration

/-! ### 3. Euclidean approximation of complex Lévy concentration -/

section LevyApproximation

/-- Euclidean perturbation inequality for `vecLevyConc` under independent centered `C`-subgaussian
complex random variables (not required to be identically distributed):
`ρ_{r₁ + r₂, ξ}(b) ≥ ρ_{r₁, ξ}(a) - 3 * exp(-c * r₂^2 / ‖a - b‖₂^2)` for all `r₁, r₂ ≥ 0`. -/
theorem vecLevyConc_add_ge_sub_subgaussian_of_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {ξ : Fin n → Ω → ℂ}
    (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P) {C : ℝ}
    (hsub : ∀ i, IsSubgaussianComplexLaw (P.map (ξ i)) C) (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    (a b : Fin n → ℂ) {r₁ r₂ : ℝ} (_hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    vecLevyConc a ξ P r₁ -
        3 * Real.exp (-subgaussianConcConst C * r₂ ^ 2 / ‖WithLp.toLp 2 (a - b)‖ ^ 2) ≤
      vecLevyConc b ξ P (r₁ + r₂) := by
  rw [sub_le_iff_le_add, vecLevyConc_def]
  refine complexLevyConc_le_of_forall fun x ↦ ?_
  let A : Set Ω := {ω | ‖∑ i : Fin n, a i * ξ i ω - x‖ ≤ r₁}
  let B : Set Ω := {ω | ‖∑ i : Fin n, b i * ξ i ω - x‖ ≤ r₁ + r₂}
  let D : Set Ω := {ω | r₂ ≤ ‖∑ i : Fin n, (a - b) i * ξ i ω‖}
  have hsub_union : A ⊆ B ∪ D := by
    intro ω hω
    by_cases hB : ω ∈ B
    · exact Or.inl hB
    · right
      simp only [B, Set.mem_ofPred_eq, not_le] at hB
      simp only [A, D, Set.mem_ofPred_eq] at hω ⊢
      have hdecomp : (∑ i : Fin n, b i * ξ i ω - x) =
          (∑ i : Fin n, a i * ξ i ω - x) - ∑ i : Fin n, (a - b) i * ξ i ω := by
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        ring
      have htri : ‖∑ i : Fin n, b i * ξ i ω - x‖ ≤
          ‖∑ i : Fin n, a i * ξ i ω - x‖ + ‖∑ i : Fin n, (a - b) i * ξ i ω‖ := by
        rw [hdecomp]
        exact norm_sub_le _ _
      linarith
  have hB_le : P.real B ≤ vecLevyConc b ξ P (r₁ + r₂) := by
    rw [vecLevyConc_def]
    exact measureReal_norm_sub_le_complexLevyConc _ P (r₁ + r₂) x
  have hD_le : P.real D ≤
      3 * Real.exp (-subgaussianConcConst C * r₂ ^ 2 / ‖WithLp.toLp 2 (a - b)‖ ^ 2) :=
    subgaussian_linearForm_concentration_of_map hmeas hind hsub hmean (a - b) hr₂
  calc P.real A
      ≤ P.real (B ∪ D) := measureReal_mono hsub_union
    _ ≤ P.real B + P.real D := measureReal_union_le B D
    _ ≤ vecLevyConc b ξ P (r₁ + r₂) +
          3 * Real.exp (-subgaussianConcConst C * r₂ ^ 2 / ‖WithLp.toLp 2 (a - b)‖ ^ 2) :=
        add_le_add hB_le hD_le

/-- Euclidean perturbation inequality for `vecLevyConc` under independent complex random variables
with common centered `C`-subgaussian law `μ`. -/
theorem vecLevyConc_add_ge_sub_subgaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {μ : Measure ℂ} {C : ℝ}
    (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0) {ξ : Fin n → Ω → ℂ}
    (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) μ P)
    (a b : Fin n → ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    vecLevyConc a ξ P r₁ -
        3 * Real.exp (-subgaussianConcConst C * r₂ ^ 2 / ‖WithLp.toLp 2 (a - b)‖ ^ 2) ≤
      vecLevyConc b ξ P (r₁ + r₂) := by
  refine vecLevyConc_add_ge_sub_subgaussian_of_map hmeas hind
    (fun i ↦ (hlaw i).map_eq.symm ▸ hsub) (fun i ↦ ?_) a b hr₁ hr₂
  have hint_map : ∫ z : ℂ, z ∂(P.map (ξ i)) = ∫ ω, ξ i ω ∂P := by
    simpa using integral_map (hmeas i).aemeasurable aestronglyMeasurable_id
  rw [← hint_map, (hlaw i).map_eq, hmean]

/-- Law-level Euclidean perturbation inequality for `lawLevyConc` under a centered `C`-subgaussian
complex probability law `μ`:
`lawLevyConc b μ (r₁ + r₂) ≥ lawLevyConc a μ r₁ - 3 * exp(-c * r₂^2 / ‖a - b‖₂^2)`. -/
theorem lawLevyConc_add_ge_sub_subgaussian {n : ℕ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {C : ℝ} (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    (a b : Fin n → ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    lawLevyConc a μ r₁ -
        3 * Real.exp (-subgaussianConcConst C * r₂ ^ 2 / ‖WithLp.toLp 2 (a - b)‖ ^ 2) ≤
      lawLevyConc b μ (r₁ + r₂) := by
  have hind : iIndepFun (fun (i : Fin n) (ω : Fin n → ℂ) ↦ ω i) (Measure.pi fun _ ↦ μ) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin n, HasLaw (fun ω : Fin n → ℂ ↦ ω i) μ (Measure.pi fun _ ↦ μ) :=
    fun i ↦
      { aemeasurable := (measurable_pi_apply i).aemeasurable
        map_eq := (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq }
  rw [lawLevyConc_def, lawLevyConc_def, ← vecLevyConc_def, ← vecLevyConc_def]
  exact vecLevyConc_add_ge_sub_subgaussian hsub hmean (fun i ↦ measurable_pi_apply i) hind hlaw
    a b hr₁ hr₂

end LevyApproximation

/-! ### 4. Matrix bilinear-form and row-linear-form concentration -/

section MatrixBilinearConcentration

/-- General bilinear-form subgaussian tail bound for an i.i.d. centered `C`-subgaussian complex
random matrix `N` and arbitrary vectors `u, v : Fin n → ℂ`. -/
theorem subgaussian_bilinearForm_concentration_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {μ : Measure ℂ} {C : ℝ}
    (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    {N : Ω → Matrix (Fin n) (Fin n) ℂ} (hN : IsIIDComplexMatrix N μ P)
    (u v : Fin n → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i : Fin n, ∑ j : Fin n, star (u i) * N ω i j * v j‖} ≤
      3 * Real.exp (-subgaussianConcConst C * t ^ 2 /
        (‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2)) := by
  obtain ⟨hmeas, hind, hlaw⟩ := isIIDComplexMatrix_iff.mp hN
  let w : Fin n × Fin n → ℂ := fun p ↦ star (u p.1) * v p.2
  have htail := subgaussian_linearForm_concentration_fintype hsub hmean
    (fun p : Fin n × Fin n ↦ hmeas p.1 p.2) hind (fun p : Fin n × Fin n ↦ hlaw p.1 p.2) w ht
  have hsum_eq : ∀ ω : Ω,
      (∑ p : Fin n × Fin n, w p * N ω p.1 p.2) =
        ∑ i : Fin n, ∑ j : Fin n, star (u i) * N ω i j * v j := by
    intro ω
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [w]
    ring
  have hnorm_w : ‖WithLp.toLp 2 w‖ ^ 2 = ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [w, mul_pow]
  simpa only [hsum_eq, hnorm_w] using htail

/-- Unit-vector bilinear-form subgaussian tail bound for an i.i.d. centered `C`-subgaussian
complex random matrix `N` and unit vectors `u, v : Fin n → ℂ` (`‖u‖₂ = ‖v‖₂ = 1`). -/
theorem subgaussian_bilinearForm_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {μ : Measure ℂ} {C : ℝ}
    (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    {N : Ω → Matrix (Fin n) (Fin n) ℂ} (hN : IsIIDComplexMatrix N μ P)
    {u v : Fin n → ℂ} (hu : ‖WithLp.toLp 2 u‖ = 1) (hv : ‖WithLp.toLp 2 v‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i : Fin n, ∑ j : Fin n, star (u i) * N ω i j * v j‖} ≤
      3 * Real.exp (-subgaussianConcConst C * t ^ 2) := by
  simpa [hu, hv] using subgaussian_bilinearForm_concentration_general hsub hmean hN u v ht

/-- Unit-vector inner-product `star u ⬝ᵥ (N ω *ᵥ v)` subgaussian tail bound for an i.i.d.
centered `C`-subgaussian complex random matrix `N`. -/
theorem subgaussian_inner_mulVec_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {μ : Measure ℂ} {C : ℝ}
    (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    {N : Ω → Matrix (Fin n) (Fin n) ℂ} (hN : IsIIDComplexMatrix N μ P)
    {u v : Fin n → ℂ} (hu : ‖WithLp.toLp 2 u‖ = 1) (hv : ‖WithLp.toLp 2 v‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖star u ⬝ᵥ (N ω *ᵥ v)‖} ≤
      3 * Real.exp (-subgaussianConcConst C * t ^ 2) := by
  have hdot : ∀ ω : Ω, star u ⬝ᵥ (N ω *ᵥ v) =
      ∑ i : Fin n, ∑ j : Fin n, star (u i) * N ω i j * v j := by
    intro ω
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  simpa only [hdot] using subgaussian_bilinearForm_concentration hsub hmean hN hu hv ht

/-- Single-row linear-form subgaussian tail bound for row `i` of an i.i.d. centered
`C`-subgaussian complex random matrix `N`. -/
theorem subgaussian_row_linearForm_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {μ : Measure ℂ} {C : ℝ}
    (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    {N : Ω → Matrix (Fin n) (Fin n) ℂ} (hN : IsIIDComplexMatrix N μ P)
    (i : Fin n) (v : Fin n → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖(N ω *ᵥ v) i‖} ≤
      3 * Real.exp (-subgaussianConcConst C * t ^ 2 / ‖WithLp.toLp 2 v‖ ^ 2) := by
  obtain ⟨hmeas, _, hlaw⟩ := isIIDComplexMatrix_iff.mp hN
  have hind_row := hN.iIndepFun_row i
  have hrow_eq : ∀ ω : Ω, (N ω *ᵥ v) i = ∑ j : Fin n, v j * N ω i j := by
    intro ω
    simp only [Matrix.mulVec, dotProduct, mul_comm]
  simpa only [hrow_eq] using subgaussian_linearForm_concentration hsub hmean
    (fun j ↦ hmeas i j) hind_row (fun j ↦ hlaw i j) v ht

/-- Dual `(1/2)`-net norm bound on `Fin n → ℂ`: if `N` is a `(1/2)`-net of the complex unit
sphere and `‖star u ⬝ᵥ z‖ ≤ B` (`0 ≤ B`) for all `u ∈ N`, then `‖WithLp.toLp 2 z‖ ≤ 2 * B`. -/
theorem norm_toLp_le_two_mul_of_net_inner_bound {n : ℕ} (z : Fin n → ℂ)
    {N : Finset (Fin n → ℂ)}
    (hN : ∀ x : Fin n → ℂ, ‖WithLp.toLp 2 x‖ = 1 → ∃ y ∈ N, ‖WithLp.toLp 2 (x - y)‖ ≤ 1 / 2)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ u ∈ N, ‖star u ⬝ᵥ z‖ ≤ B) :
    ‖WithLp.toLp 2 z‖ ≤ 2 * B := by
  by_cases hz : ‖WithLp.toLp 2 z‖ = 0
  · rw [hz]
    linarith
  · have hz_pos : 0 < ‖WithLp.toLp 2 z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    let x : Fin n → ℂ := (‖WithLp.toLp 2 z‖ : ℂ)⁻¹ • z
    have hx_norm : ‖WithLp.toLp 2 x‖ = 1 := by
      have htoLp : WithLp.toLp 2 x = (‖WithLp.toLp 2 z‖ : ℝ)⁻¹ • WithLp.toLp 2 z := by
        ext i
        simp [x, Complex.real_smul]
      rw [htoLp, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hz_pos,
        inv_mul_cancel₀ hz_pos.ne']
    obtain ⟨u, huN, hxu⟩ := hN x hx_norm
    have hxz : star x ⬝ᵥ z = (‖WithLp.toLp 2 z‖ : ℂ) := by
      have hsq : ∑ i : Fin n, (‖z i‖ : ℂ) ^ 2 = ((‖WithLp.toLp 2 z‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq]
        push_cast
        rfl
      calc star x ⬝ᵥ z
          = (‖WithLp.toLp 2 z‖ : ℂ)⁻¹ * ∑ i : Fin n, star (z i) * z i := by
            simp [x, dotProduct, Finset.mul_sum, mul_assoc]
        _ = (‖WithLp.toLp 2 z‖ : ℂ)⁻¹ * ((‖WithLp.toLp 2 z‖ ^ 2 : ℝ) : ℂ) := by
            congr 1
            rw [← hsq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Complex.star_def, Complex.conj_mul', pow_two]
        _ = (‖WithLp.toLp 2 z‖ : ℂ) := by
            have hne : (‖WithLp.toLp 2 z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
            push_cast
            field_simp [hne]
    have hcs : ∀ w : Fin n → ℂ, ‖star w ⬝ᵥ z‖ ≤ ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 z‖ := by
      intro w
      have hinner : star w ⬝ᵥ z = @inner ℂ _ _ (WithLp.toLp 2 w) (WithLp.toLp 2 z) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [hinner]
      exact norm_inner_le_norm (WithLp.toLp 2 w) (WithLp.toLp 2 z)
    have hdecomp : star x ⬝ᵥ z = star u ⬝ᵥ z + star (x - u) ⬝ᵥ z := by
      simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
    have htri : ‖WithLp.toLp 2 z‖ ≤ ‖star u ⬝ᵥ z‖ + ‖star (x - u) ⬝ᵥ z‖ := by
      have hnorm_xz : ‖star x ⬝ᵥ z‖ = ‖WithLp.toLp 2 z‖ := by
        rw [hxz, Complex.norm_of_nonneg hz_pos.le]
      rw [← hnorm_xz, hdecomp]
      exact norm_add_le _ _
    have hrem : ‖star (x - u) ⬝ᵥ z‖ ≤ (1 / 2) * ‖WithLp.toLp 2 z‖ :=
      (hcs (x - u)).trans (mul_le_mul_of_nonneg_right hxu hz_pos.le)
    linarith [hbound u huN]

end MatrixBilinearConcentration

end Papers.arxiv_1908_11255

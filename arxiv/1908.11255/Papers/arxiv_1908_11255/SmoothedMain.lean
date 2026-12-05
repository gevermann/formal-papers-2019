module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.SmoothedPoor
public import Papers.arxiv_1908_11255.SmoothedRichMain
public import Papers.arxiv_1908_11255.SubgaussianMain
public import Papers.arxiv_1908_11255.ErrataCounterexamples

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Smoothed-Analysis Invertibility Theorem and Joint Non-Vacuity

Assembles the poor-vector elimination (`SmoothedPoor`) and rich-vector elimination
(`SmoothedRichMain`) bounds to prove the main smoothed-analysis least-singular-value theorem
(Theorem 1.1 of Vishesh Jain, *Quantitative invertibility of random matrices: a combinatorial
perspective*, `arXiv:1908.11255v3`), together with joint intended-domain non-vacuity checks for the
headline theorems (`main_smoothed_analysis`, `main_subgaussian`).

## Main declarations

* `main_smoothed_analysis`: Theorem 1.1 (full-range sharp
  repair): for every centered unit-variance complex entry law `μ`, there exists `C ≥ 1` depending
  only on `μ` such that for all `n : ℕ`, `‖M‖ ≤ 2^{n^{0.001}}`, `α ≥ 2^{-n^{0.001}}`, and
  `η ≤ (C (‖M‖ + √n) α⁻¹ n²)^{-300 (1 + log(α⁻¹) / log n)}`,
  `P(s_n(M + N) ≤ η) ≤ C α`.
* `main_smoothed_analysis_of_le_inv_sq`: Theorem 1.1 with the exact literal exponent
  `-300 log(α⁻¹) / log n` under the additional hypothesis `α ≤ n⁻²`.
* `nonvacuity_main_smoothed_and_subgaussian`: concrete intended-domain witness confirming that the
  joint hypotheses of Theorems 1.1 and 3.2 are simultaneously satisfied on a non-degenerate complex
  random matrix with nonzero deterministic shift.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`), Section 1.2
(Theorem 1.1) and Section 4.3.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `ErrataCounterexamples.lean`
(`not_main_smoothed_analysis_literal`): the literal exponent `-300 log(α⁻¹) / log n` omits the `+ 1`
contribution from `log(β⁻¹) = log(α⁻¹) + log(2n + 1)` when `α = Θ(1)`; both sharp repairs
(`main_smoothed_analysis` with `-300 (1 + log(α⁻¹) / log n)` for all `α ≥ 2^{-n^{0.001}}`, and
`main_smoothed_analysis_of_le_inv_sq` with the literal exponent for `α ≤ n⁻²`) are proved below.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Asymptotic parameter inequalities for Theorem 1.1 -/

section MainAsymptotics

private lemma tendsto_rpow_div_rpow_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun x : ℝ ↦ x ^ a / x ^ b) atTop (nhds 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ x ^ (-(b - a))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_sub hx]
  congr 1
  ring

private lemma eventually_exp_decay_le_two_rpow {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      C * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤ (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) := by
  have h1 : Tendsto (fun x : ℝ ↦ (Real.log C + Real.log 2 * x ^ ((1 : ℝ) / 1000)) /
      x ^ ((2 : ℝ) / 3)) atTop (nhds 0) := by
    have ha : Tendsto (fun x : ℝ ↦ Real.log C / x ^ ((2 : ℝ) / 3)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    have hb : Tendsto (fun x : ℝ ↦ Real.log 2 * (x ^ ((1 : ℝ) / 1000) / x ^ ((2 : ℝ) / 3)))
        atTop (nhds 0) := by
      simpa using (tendsto_rpow_div_rpow_zero (a := (1 : ℝ) / 1000) (b := (2 : ℝ) / 3)
        (by norm_num)).const_mul (Real.log 2)
    have hsum := ha.add hb
    simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards with x
    ring
  have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hc)
  filter_upwards [h2, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have hlt : Real.log C + Real.log 2 * (n : ℝ) ^ ((1 : ℝ) / 1000) <
      c * (n : ℝ) ^ ((2 : ℝ) / 3) := (div_lt_iff₀ hpow_pos).mp hn
  have hlog_le : Real.log (C * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3))) ≤
      Real.log ((2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000))) := by
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_rpow zero_lt_two]
    linarith
  exact (Real.log_le_log_iff (mul_pos hC (Real.exp_pos _))
    (Real.rpow_pos_of_pos zero_lt_two _)).mp hlog_le

private lemma eventually_main_floor_rad_le {C_thm : ℝ} (hC : 1 ≤ C_thm) :
    ∀ᶠ n : ℕ in atTop,
      (C_thm * ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) + Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) * (n : ℝ) ^ 2) ^
        (150 * (n : ℝ) ^ ((1 : ℝ) / 1000) + 250) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) := by
  have hsub1 : ∀ᶠ x : ℝ in atTop,
      C_thm * ((2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000)) + Real.sqrt x) *
          (2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000)) * x ^ 2 ≤
        (2 : ℝ) ^ (4 * x ^ ((1 : ℝ) / 1000)) := by
    have hlim : Tendsto (fun x : ℝ ↦
        (Real.log (2 * C_thm) + 3 * Real.log x) / x ^ ((1 : ℝ) / 1000)) atTop (nhds 0) := by
      have ha : Tendsto (fun x : ℝ ↦ Real.log (2 * C_thm) / x ^ ((1 : ℝ) / 1000)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
      have hb : Tendsto (fun x : ℝ ↦ 3 * (Real.log x / x ^ ((1 : ℝ) / 1000))) atTop (nhds 0) := by
        simpa using (isLittleO_log_rpow_atTop
          (by norm_num : (0 : ℝ) < 1 / 1000)).tendsto_div_nhds_zero.const_mul 3
      have hsum := ha.add hb
      simp only [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards with x; ring
    filter_upwards [hlim.eventually (gt_mem_nhds (Real.log_pos one_lt_two)),
      eventually_ge_atTop (4 : ℝ)] with x hlt hx4
    have hx_pos : 0 < x := by linarith
    have hpow_pos : 0 < x ^ ((1 : ℝ) / 1000) := Real.rpow_pos_of_pos hx_pos _
    have hlog_lt : Real.log (2 * C_thm) + 3 * Real.log x < Real.log 2 * x ^ ((1 : ℝ) / 1000) :=
      (div_lt_iff₀ hpow_pos).mp hlt
    have h2C_le : 2 * C_thm * x ^ 3 ≤ (2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000)) := by
      refine (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos zero_lt_two _)).mp ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow zero_lt_two]
      push_cast; linarith
    have hsq_le : Real.sqrt x ≤ x := by
      have : Real.sqrt x ≤ Real.sqrt (x * x) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_mul_self hx_pos.le] at this
    have hx2_le_x3 : x ^ 2 ≤ x ^ 3 := by nlinarith [sq_nonneg x]
    have hx_le_x3 : x ≤ x ^ 3 := by nlinarith [sq_nonneg x]
    have hx_le_two : x ≤ (2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000)) := by
      have : x ≤ 2 * C_thm * x ^ 3 := by
        have h1 : x ^ 3 ≤ 2 * C_thm * x ^ 3 := by nlinarith [pow_nonneg hx_pos.le 3]
        linarith
      exact this.trans h2C_le
    have hsum_le : (2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000)) + Real.sqrt x ≤
        2 * (2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000)) := by linarith
    have h2C_x2 : 2 * C_thm * x ^ 2 ≤ (2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000)) :=
      (mul_le_mul_of_nonneg_left hx2_le_x3 (by linarith)).trans h2C_le
    calc C_thm * ((2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000)) + Real.sqrt x) *
            (2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000)) * x ^ 2
        ≤ C_thm * (2 * (2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000))) *
            (2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000)) * x ^ 2 := by gcongr
      _ = (2 * C_thm * x ^ 2) * (2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000)) *
            (2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000)) := by ring
      _ ≤ (2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000)) * (2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000)) *
            (2 : ℝ) ^ (x ^ ((1 : ℝ) / 1000)) := by gcongr
      _ = (2 : ℝ) ^ (3 * x ^ ((1 : ℝ) / 1000)) := by
            rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (4 * x ^ ((1 : ℝ) / 1000)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hsub2 : ∀ᶠ x : ℝ in atTop,
      4 * x ^ ((1 : ℝ) / 1000) * (150 * x ^ ((1 : ℝ) / 1000) + 250) ≤ x ^ ((1 : ℝ) / 100) := by
    have hlim : Tendsto (fun x : ℝ ↦
        (600 * x ^ ((2 : ℝ) / 1000) + 1000 * x ^ ((1 : ℝ) / 1000)) / x ^ ((1 : ℝ) / 100))
        atTop (nhds 0) := by
      have ha : Tendsto (fun x : ℝ ↦ 600 * (x ^ ((2 : ℝ) / 1000) / x ^ ((1 : ℝ) / 100)))
          atTop (nhds 0) := by
        simpa using (tendsto_rpow_div_rpow_zero (a := (2 : ℝ) / 1000) (b := (1 : ℝ) / 100)
          (by norm_num)).const_mul 600
      have hb : Tendsto (fun x : ℝ ↦ 1000 * (x ^ ((1 : ℝ) / 1000) / x ^ ((1 : ℝ) / 100)))
          atTop (nhds 0) := by
        simpa using (tendsto_rpow_div_rpow_zero (a := (1 : ℝ) / 1000) (b := (1 : ℝ) / 100)
          (by norm_num)).const_mul 1000
      have hsum := ha.add hb
      simp only [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards with x; ring
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one),
      eventually_gt_atTop (0 : ℝ)] with x hlt hx
    have hpow_pos : 0 < x ^ ((1 : ℝ) / 100) := Real.rpow_pos_of_pos hx _
    have hlt' : 600 * x ^ ((2 : ℝ) / 1000) + 1000 * x ^ ((1 : ℝ) / 1000) < x ^ ((1 : ℝ) / 100) := by
      simpa using (div_lt_iff₀ hpow_pos).mp hlt
    have hsq : x ^ ((1 : ℝ) / 1000) * x ^ ((1 : ℝ) / 1000) = x ^ ((2 : ℝ) / 1000) := by
      rw [← Real.rpow_add hx]; congr 1; norm_num
    nlinarith
  have hcomb : ∀ᶠ n : ℕ in atTop,
      C_thm * ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) + Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) * (n : ℝ) ^ 2 ≤
        (2 : ℝ) ^ (4 * (n : ℝ) ^ ((1 : ℝ) / 1000)) ∧
      4 * (n : ℝ) ^ ((1 : ℝ) / 1000) * (150 * (n : ℝ) ^ ((1 : ℝ) / 1000) + 250) ≤
        (n : ℝ) ^ ((1 : ℝ) / 100) :=
    tendsto_natCast_atTop_atTop.eventually (hsub1.and hsub2)
  filter_upwards [hcomb, eventually_ge_atTop (1 : ℕ)] with n ⟨h1, h2⟩ hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_nn : 0 ≤ 150 * (n : ℝ) ^ ((1 : ℝ) / 1000) + 250 := by positivity
  calc (C_thm * ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) + Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) * (n : ℝ) ^ 2) ^
        (150 * (n : ℝ) ^ ((1 : ℝ) / 1000) + 250)
      ≤ ((2 : ℝ) ^ (4 * (n : ℝ) ^ ((1 : ℝ) / 1000))) ^
          (150 * (n : ℝ) ^ ((1 : ℝ) / 1000) + 250) :=
        Real.rpow_le_rpow (by positivity) h1 hexp_nn
    _ = (2 : ℝ) ^ (4 * (n : ℝ) ^ ((1 : ℝ) / 1000) * (150 * (n : ℝ) ^ ((1 : ℝ) / 1000) + 250)) := by
        rw [← Real.rpow_mul zero_le_two]
    _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two h2

private lemma main_heavy_one_le_base {n : ℕ} (hn : 1 ≤ n) {C_thm : ℝ} (hC : 1 ≤ C_thm)
    {M : Matrix (Fin n) (Fin n) ℂ} {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    1 ≤ C_thm * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn1
  have hM1 : 1 ≤ ‖M‖ + Real.sqrt (n : ℝ) := by linarith [norm_nonneg M]
  have hα1 : 1 ≤ α⁻¹ := (one_le_inv₀ hα_pos).mpr hα_le
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h1 : 1 ≤ C_thm * (‖M‖ + Real.sqrt (n : ℝ)) := by nlinarith
  have h2 : 1 ≤ C_thm * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ := by nlinarith
  nlinarith

private lemma main_heavy_threshold_of_rpow {n : ℕ} (hn6 : 6 ≤ n) {C_f v₀ C_thm : ℝ}
    (hC_f1 : 1 ≤ C_f) (hv₀ : 0 < v₀) (hC_ge_f : 12 * C_f ≤ C_thm) (hC_ge_v : v₀⁻¹ ≤ C_thm)
    (M : Matrix (Fin n) (Fin n) ℂ) {α η : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) (hη_pos : 0 < η)
    (hη_le : η ≤ (C_thm * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^
      (-(150 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 250))) :
    4 * smoothedScale M (smoothedBeta α n) * η * Real.sqrt (n : ℝ) *
        (2 * smoothedScale M (smoothedBeta α n) * (C_f * (smoothedBeta α n)⁻¹)) ^
          (smoothedJ (smoothedBeta α n) n + 1) ≤ v₀ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hC1 : 1 ≤ C_thm := by linarith
  have hC8 : 8 ≤ C_thm := by linarith
  set β : ℝ := smoothedBeta α n
  set S : ℝ := smoothedScale M β
  set B : ℝ := C_thm * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2
  have hβ_pos : 0 < β := smoothedBeta_pos hα_pos n
  have hB1 : 1 ≤ B := main_heavy_one_le_base (by omega) hC1 hα_pos hα_le
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn1
  have hM1 : 1 ≤ ‖M‖ + Real.sqrt (n : ℝ) := by linarith [norm_nonneg M]
  have hα_inv1 : 1 ≤ α⁻¹ := (one_le_inv₀ hα_pos).mpr hα_le
  have hα_half : 1 ≤ α ^ (-(1 : ℝ) / 2) := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hα_pos.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hα_pos _)).mpr
      (Real.rpow_le_one hα_pos.le hα_le (by norm_num))
  have hα_half_le : α ^ (-(1 : ℝ) / 2) ≤ α⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hα_pos.le]
    have hle : α ≤ α ^ ((1 : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hα_pos hα_le (by norm_num : (1 : ℝ) / 2 ≤ 1)
    exact inv_anti₀ hα_pos hle
  have hS_ub : S ≤ 2 * (‖M‖ + Real.sqrt (n : ℝ)) * α ^ (-(1 : ℝ) / 2) * (n : ℝ) := by
    have hβ_rpow : β ^ (-(1 : ℝ) / 2) = α ^ (-(1 : ℝ) / 2) * Real.sqrt (2 * (n : ℝ) + 1) := by
      dsimp only [β]
      rw [smoothedBeta_def, Real.div_rpow hα_pos.le (by positivity),
        show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hα_pos.le,
        Real.rpow_neg (by positivity), div_inv_eq_mul, Real.sqrt_eq_rpow]
    have h2n1 : Real.sqrt (2 * (n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have : Real.sqrt (2 * (n : ℝ) + 1) ≤ Real.sqrt (4 * (n : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith)
      rwa [Real.sqrt_mul (by norm_num), hsq4] at this
    have hM_le : ‖M‖ ≤ 2 * ‖M‖ * α ^ (-(1 : ℝ) / 2) * (n : ℝ) := by
      have h1 : ‖M‖ ≤ ‖M‖ * α ^ (-(1 : ℝ) / 2) := le_mul_of_one_le_right (norm_nonneg M) hα_half
      have h2 : ‖M‖ * α ^ (-(1 : ℝ) / 2) ≤ ‖M‖ * α ^ (-(1 : ℝ) / 2) * (n : ℝ) :=
        le_mul_of_one_le_right (by positivity) hn1
      have h12 : ‖M‖ ≤ ‖M‖ * α ^ (-(1 : ℝ) / 2) * (n : ℝ) := h1.trans h2
      have hnn : 0 ≤ ‖M‖ * α ^ (-(1 : ℝ) / 2) * (n : ℝ) := by positivity
      linarith
    dsimp only [S]
    rw [smoothedScale_def, hβ_rpow]
    have hterm : α ^ (-(1 : ℝ) / 2) * Real.sqrt (2 * (n : ℝ) + 1) * (n : ℝ) ≤
        2 * Real.sqrt (n : ℝ) * α ^ (-(1 : ℝ) / 2) * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left h2n1 (Real.rpow_nonneg hα_pos.le (-(1 : ℝ) / 2))
      have h2 := mul_le_mul_of_nonneg_right h1 hn_pos.le
      linarith
    linarith
  have h4S_le_B : 4 * S * Real.sqrt (n : ℝ) ≤ B := by
    have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * (n : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_mul_self hn_pos.le] at this
    calc 4 * S * Real.sqrt (n : ℝ)
        ≤ 4 * (2 * (‖M‖ + Real.sqrt (n : ℝ)) * α ^ (-(1 : ℝ) / 2) * (n : ℝ)) * (n : ℝ) := by
          gcongr
      _ ≤ 4 * (2 * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ)) * (n : ℝ) := by gcongr
      _ = 8 * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2 := by ring
      _ ≤ C_thm * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2 := by gcongr
  have h2SC_le : 2 * S * (C_f * β⁻¹) ≤ B ^ ((3 : ℝ) / 2) := by
    have hβ_inv : β⁻¹ ≤ 3 * α⁻¹ * (n : ℝ) := by
      dsimp only [β]
      rw [smoothedBeta_def, inv_div, div_eq_mul_inv]
      have : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by linarith
      nlinarith [inv_nonneg.mpr hα_pos.le]
    have hα_32 : α ^ (-(1 : ℝ) / 2) * α⁻¹ = (α⁻¹) ^ ((3 : ℝ) / 2) := by
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hα_pos.le,
        ← Real.inv_rpow hα_pos.le, ← Real.rpow_add_one (inv_pos.mpr hα_pos).ne']
      congr 1; norm_num
    have hmul : 2 * S * (C_f * β⁻¹) ≤
        12 * C_f * (‖M‖ + Real.sqrt (n : ℝ)) * (α⁻¹) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ 2 := by
      calc 2 * S * (C_f * β⁻¹)
          ≤ 2 * (2 * (‖M‖ + Real.sqrt (n : ℝ)) * α ^ (-(1 : ℝ) / 2) * (n : ℝ)) *
              (C_f * (3 * α⁻¹ * (n : ℝ))) := by gcongr
        _ = 12 * C_f * (‖M‖ + Real.sqrt (n : ℝ)) * (α ^ (-(1 : ℝ) / 2) * α⁻¹) * (n : ℝ) ^ 2 := by
            ring
        _ = 12 * C_f * (‖M‖ + Real.sqrt (n : ℝ)) * (α⁻¹) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ 2 := by
            rw [hα_32]
    have hB_32 : B ^ ((3 : ℝ) / 2) =
        C_thm ^ ((3 : ℝ) / 2) * (‖M‖ + Real.sqrt (n : ℝ)) ^ ((3 : ℝ) / 2) *
          (α⁻¹) ^ ((3 : ℝ) / 2) * ((n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) := by
      dsimp only [B]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    have hC_32 : 12 * C_f ≤ C_thm ^ ((3 : ℝ) / 2) :=
      hC_ge_f.trans (by
        simpa using Real.rpow_le_rpow_of_exponent_le hC1 (by norm_num : (1 : ℝ) ≤ 3 / 2))
    have hM_32 : ‖M‖ + Real.sqrt (n : ℝ) ≤ (‖M‖ + Real.sqrt (n : ℝ)) ^ ((3 : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hn_32 : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith)
        (by norm_num : (1 : ℝ) ≤ 3 / 2)
    rw [hB_32]
    exact hmul.trans (by gcongr)
  have hJ_ub : ((smoothedJ β n + 1 : ℕ) : ℝ) ≤
      100 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 151 := by
    have hβ_le1 : β ≤ 1 := (smoothedBeta_le_self hα_pos.le n).trans hα_le
    have hJ_floor : (smoothedJ β n : ℝ) ≤ 100 * Real.log β⁻¹ / Real.log (n : ℝ) := by
      rw [smoothedJ_def]
      exact Nat.floor_le (div_nonneg (mul_nonneg (by norm_num)
        (Real.log_nonneg ((one_le_inv₀ hβ_pos).mpr hβ_le1))) hlogn_pos.le)
    have h2n1_le : 2 * (n : ℝ) + 1 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have hn6' : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
      have hsq : (2 * (n : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
      have hpow : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      nlinarith [Real.rpow_nonneg hn_pos.le ((3 : ℝ) / 2)]
    have hlog_2n1 : Real.log (2 * (n : ℝ) + 1) ≤ (3 / 2) * Real.log (n : ℝ) := by
      calc Real.log (2 * (n : ℝ) + 1)
          ≤ Real.log ((n : ℝ) ^ ((3 : ℝ) / 2)) := Real.log_le_log (by positivity) h2n1_le
        _ = (3 / 2) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
    have hlogβ : Real.log β⁻¹ = Real.log α⁻¹ + Real.log (2 * (n : ℝ) + 1) := by
      dsimp only [β]
      rw [smoothedBeta_def, inv_div, div_eq_mul_inv, mul_comm,
        Real.log_mul (inv_pos.mpr hα_pos).ne' (by positivity)]
    have hdiv_le : 100 * Real.log β⁻¹ / Real.log (n : ℝ) ≤
        100 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 150 := by
      rw [hlogβ, mul_add, add_div, mul_div_assoc]
      have h2 : 100 * Real.log (2 * (n : ℝ) + 1) / Real.log (n : ℝ) ≤ 150 := by
        rw [div_le_iff₀ hlogn_pos]; linarith
      linarith
    push_cast; linarith
  have hexp_le : 2 + ((3 : ℝ) / 2) * ((smoothedJ β n + 1 : ℕ) : ℝ) ≤
      150 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 250 := by linarith
  have hv0_le_B : v₀⁻¹ ≤ B := by
    have h1 : 1 ≤ (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2 := by
      have ha : 1 ≤ (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ := by
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ :=
            mul_le_mul hM1 hα_inv1 zero_le_one (zero_le_one.trans hM1)
      have hb : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        simpa using pow_le_pow_left₀ zero_le_one hn1 2
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ ((‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹) * (n : ℝ) ^ 2 :=
          mul_le_mul ha hb zero_le_one (zero_le_one.trans ha)
    have hCB : C_thm ≤ B := by
      calc C_thm = C_thm * 1 := (mul_one _).symm
        _ ≤ C_thm * ((‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hC1)
        _ = B := by dsimp only [B]; ring
    exact hC_ge_v.trans hCB
  have hpow_le : (2 * S * (C_f * β⁻¹)) ^ (smoothedJ β n + 1) ≤
      B ^ (((3 : ℝ) / 2) * ((smoothedJ β n + 1 : ℕ) : ℝ)) := by
    have hS_nn : 0 ≤ S := smoothedScale_nonneg M hβ_pos.le
    calc (2 * S * (C_f * β⁻¹)) ^ (smoothedJ β n + 1)
        ≤ (B ^ ((3 : ℝ) / 2)) ^ (smoothedJ β n + 1) :=
          pow_le_pow_left₀ (by positivity) h2SC_le _
      _ = B ^ (((3 : ℝ) / 2) * ((smoothedJ β n + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]
  have hB2 : B * B = B ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
  have hprod_le : v₀⁻¹ * (4 * S * Real.sqrt (n : ℝ)) *
      (2 * S * (C_f * β⁻¹)) ^ (smoothedJ β n + 1) ≤
      B ^ (150 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 250) := by
    have hS_nn : 0 ≤ S := smoothedScale_nonneg M hβ_pos.le
    calc v₀⁻¹ * (4 * S * Real.sqrt (n : ℝ)) * (2 * S * (C_f * β⁻¹)) ^ (smoothedJ β n + 1)
        ≤ B * B * B ^ (((3 : ℝ) / 2) * ((smoothedJ β n + 1 : ℕ) : ℝ)) := by gcongr
      _ = B ^ (2 + ((3 : ℝ) / 2) * ((smoothedJ β n + 1 : ℕ) : ℝ)) := by
          rw [hB2, ← Real.rpow_add hB_pos]
      _ ≤ B ^ (150 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 250) :=
          Real.rpow_le_rpow_of_exponent_le hB1 hexp_le
  have hS_nn : 0 ≤ S := smoothedScale_nonneg M hβ_pos.le
  have hmul1 : (v₀⁻¹ * (4 * S * Real.sqrt (n : ℝ)) *
      (2 * S * (C_f * β⁻¹)) ^ (smoothedJ β n + 1)) * η ≤ 1 := by
    calc (v₀⁻¹ * (4 * S * Real.sqrt (n : ℝ)) *
            (2 * S * (C_f * β⁻¹)) ^ (smoothedJ β n + 1)) * η
        ≤ B ^ (150 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 250) *
            B ^ (-(150 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 250)) :=
          mul_le_mul hprod_le hη_le hη_pos.le (by positivity)
      _ = 1 := by rw [← Real.rpow_add hB_pos, add_neg_cancel, Real.rpow_zero]
  have hfinal := mul_le_mul_of_nonneg_left hmul1 hv₀.le
  rw [mul_one] at hfinal
  have heq : v₀ * (v₀⁻¹ * (4 * S * Real.sqrt (n : ℝ)) *
      (2 * S * (C_f * β⁻¹)) ^ (smoothedJ β n + 1) * η) =
      4 * S * η * Real.sqrt (n : ℝ) * (2 * S * (C_f * β⁻¹)) ^ (smoothedJ β n + 1) := by
    have hv0_ne : v₀ ≠ 0 := hv₀.ne'
    calc v₀ * (v₀⁻¹ * (4 * S * Real.sqrt (n : ℝ)) *
            (2 * S * (C_f * β⁻¹)) ^ (smoothedJ β n + 1) * η)
        = (v₀ * v₀⁻¹) * (4 * S * η * Real.sqrt (n : ℝ) *
            (2 * S * (C_f * β⁻¹)) ^ (smoothedJ β n + 1)) := by ring
      _ = 4 * S * η * Real.sqrt (n : ℝ) *
            (2 * S * (C_f * β⁻¹)) ^ (smoothedJ β n + 1) := by
            rw [mul_inv_cancel₀ hv0_ne, one_mul]
  rwa [heq] at hfinal

end MainAsymptotics

/-! ### 2. Main smoothed-analysis theorem (Theorem 1.1) -/

section MainSmoothedTheorem

private theorem main_smoothed_analysis_core {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) :
    ∃ C_thm : ℝ, 1 ≤ C_thm ∧
      ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (M : Matrix (Fin n) (Fin n) ℂ) {N : Ω → Matrix (Fin n) (Fin n) ℂ},
        IsIIDComplexMatrix N μ P →
        ∀ {α η : ℝ},
          ‖M‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) →
          (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α →
          (6 ≤ n → α < 1 →
            η ≤ (C_thm * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^
              (-(150 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 250))) →
          P.real {ω | (M + N ω).minSingularValue ≤ η} ≤ C_thm * α := by
  obtain ⟨C_p, hC_p1, c_p, hc_p_pos, hpoor⟩ := eliminate_poor hμ
  obtain ⟨C_f, hC_f1, v₀, hv₀_pos, C_r, hC_r1, c_r, hc_r_pos, hrich⟩ := eliminate_rich hμ
  let C_base : ℝ := max (max (12 * C_f) v₀⁻¹) 2
  have hC_base1 : 1 ≤ C_base := le_trans (by norm_num) (le_max_right _ _)
  let C_e : ℝ := C_p + C_r
  let c_e : ℝ := min c_p c_r
  have hC_e_pos : 0 < C_e := by dsimp only [C_e]; linarith
  have hc_e_pos : 0 < c_e := lt_min hc_p_pos hc_r_pos
  have hev_all := (eventually_exp_decay_le_two_rpow hC_e_pos hc_e_pos).and
    (eventually_main_floor_rad_le hC_base1)
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N₀, hN₀⟩ := hev_all
  let N₁ : ℕ := max N₀ 6
  let C_thm : ℝ := max C_base ((2 : ℝ) ^ ((N₁ : ℝ) ^ ((1 : ℝ) / 1000)))
  have hC_thm_ge_base : C_base ≤ C_thm := le_max_left _ _
  have hC_thm1 : 1 ≤ C_thm := hC_base1.trans hC_thm_ge_base
  have hC_thm_ge2 : 2 ≤ C_thm := (le_max_right _ _).trans hC_thm_ge_base
  have hC_thm_ge_f : 12 * C_f ≤ C_thm :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hC_thm_ge_base
  have hC_thm_ge_v : v₀⁻¹ ≤ C_thm :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hC_thm_ge_base
  refine ⟨C_thm, hC_thm1, ?_⟩
  intro n Ω _ P _ M N hN α η hM_ub hα_lb hη_ub
  have hα_pos : 0 < α := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hα_lb
  by_cases hn_small : n < N₁
  · have hpow_le : (n : ℝ) ^ ((1 : ℝ) / 1000) ≤ (N₁ : ℝ) ^ ((1 : ℝ) / 1000) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.mpr hn_small.le) (by norm_num)
    have h1_le : 1 ≤ C_thm * α := by
      have hC_ge_pow : (2 : ℝ) ^ ((N₁ : ℝ) ^ ((1 : ℝ) / 1000)) ≤ C_thm := le_max_right _ _
      have h2_le : (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ C_thm :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two hpow_le).trans hC_ge_pow
      calc (1 : ℝ)
          = (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) *
              (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) := by
            rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
        _ ≤ C_thm * α :=
            mul_le_mul h2_le hα_lb (Real.rpow_pos_of_pos zero_lt_two _).le (by linarith)
    exact (measureReal_le_one (μ := P)).trans h1_le
  · push Not at hn_small
    have hn6 : 6 ≤ n := (le_max_right _ _).trans hn_small
    have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hn_small
    have : NeZero n := ⟨by omega⟩
    by_cases hα_ge1 : 1 ≤ α
    · exact (measureReal_le_one (μ := P)).trans (by nlinarith)
    · push Not at hα_ge1
      have hη_bound := hη_ub hn6 hα_ge1
      set β : ℝ := smoothedBeta α n
      set S : ℝ := smoothedScale M β
      set η' : ℝ := max η ((2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)))
      have hη_le_η' : η ≤ η' := le_max_left _ _
      have hη'_lb : (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) ≤ η' := le_max_right _ _
      have hη'_pos : 0 < η' := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hη'_lb
      have hη'_le1 : η' ≤ 1 := by
        refine max_le ?_ (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
          (neg_nonpos.mpr (by positivity)))
        have hB1 : 1 ≤ C_thm * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2 :=
          main_heavy_one_le_base (by omega) hC_thm1 hα_pos hα_ge1.le
        have hlogn_pos : 0 < Real.log (n : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hlogα_nn : 0 ≤ Real.log α⁻¹ :=
          Real.log_nonneg ((one_le_inv₀ hα_pos).mpr hα_ge1.le)
        have hexp_np : -(150 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 250) ≤ 0 := by
          have : 0 ≤ Real.log α⁻¹ / Real.log (n : ℝ) := div_nonneg hlogα_nn hlogn_pos.le
          linarith
        exact hη_bound.trans (Real.rpow_le_one_of_one_le_of_nonpos hB1 hexp_np)
      have hrad_η' : 4 * S * η' * Real.sqrt (n : ℝ) *
          (2 * S * (C_f * β⁻¹)) ^ (smoothedJ β n + 1) ≤ v₀ := by
        rcases le_total η ((2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100))) with hle | hge
        · rw [show η' = (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) from max_eq_right hle]
          refine main_heavy_threshold_of_rpow (C_thm := C_base) hn6 hC_f1 hv₀_pos
            ((le_max_left _ _).trans (le_max_left _ _))
            ((le_max_right _ _).trans (le_max_left _ _)) M hα_pos hα_ge1.le
            (Real.rpow_pos_of_pos zero_lt_two _) ?_
          have hB_le : C_base * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2 ≤
              C_base * ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) + Real.sqrt (n : ℝ)) *
                (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) * (n : ℝ) ^ 2 := by
            have hα_inv_le : α⁻¹ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := by
              have h1 := inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _) hα_lb
              rwa [← Real.rpow_neg zero_le_two, neg_neg] at h1
            gcongr
          have hlog_ratio : Real.log α⁻¹ / Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := by
            have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
              Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ n))
            have hα_inv_le : α⁻¹ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := by
              have h1 := inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _) hα_lb
              rwa [← Real.rpow_neg zero_le_two, neg_neg] at h1
            have hlog_le : Real.log α⁻¹ ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) * Real.log 2 := by
              calc Real.log α⁻¹
                  ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000))) :=
                    Real.log_le_log (inv_pos.mpr hα_pos) hα_inv_le
                _ = (n : ℝ) ^ ((1 : ℝ) / 1000) * Real.log 2 := Real.log_rpow zero_lt_two _
            rw [div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))]
            exact hlog_le.trans (mul_le_mul_of_nonneg_left hlogn_ge (by positivity))
          have hB1 := main_heavy_one_le_base (by omega) hC_base1 (M := M) hα_pos hα_ge1.le
          have hpow_le : (C_base * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^
              (150 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 250) ≤
              (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) := by
            calc (C_base * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^
                  (150 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 250)
                ≤ (C_base * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^
                    (150 * (n : ℝ) ^ ((1 : ℝ) / 1000) + 250) :=
                  Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
              _ ≤ (C_base * ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) + Real.sqrt (n : ℝ)) *
                    (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) * (n : ℝ) ^ 2) ^
                    (150 * (n : ℝ) ^ ((1 : ℝ) / 1000) + 250) :=
                  Real.rpow_le_rpow (zero_le_one.trans hB1) hB_le (by positivity)
              _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) := (hN₀ n hnN₀).2
          rw [Real.rpow_neg zero_le_two, Real.rpow_neg (zero_le_one.trans hB1)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hB1) _) hpow_le
        · have hη_pos : 0 < η := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hge
          rw [show η' = η from max_eq_left hge]
          exact main_heavy_threshold_of_rpow hn6 hC_f1 hv₀_pos hC_thm_ge_f hC_thm_ge_v M
            hα_pos hα_ge1.le hη_pos hη_bound
      have hsub_pr : {ω | (M + N ω).minSingularValue ≤ η} ⊆
          {ω | ∃ v ∈ poorHeavy n μ smoothedEps S β η', ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η'} ∪
            {ω | ∃ v ∈ richHeavy n μ smoothedEps S β η',
              ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η'} := by
        intro ω hω
        obtain ⟨v, hv1, hv_norm⟩ :=
          (minSingularValue_le_iff_exists_unit (M + N ω)).mp (le_trans hω hη_le_η')
        by_cases hp : condGoodLevyConc v μ smoothedEps (2 * η' * S * Real.sqrt (n : ℝ)) ≤ β
        · exact Or.inl ⟨v, mem_poorHeavy.mpr ⟨hv1, hp⟩, hv_norm⟩
        · exact Or.inr ⟨v, mem_richHeavy.mpr ⟨hv1, lt_of_not_ge hp⟩, hv_norm⟩
      have hpoor_le := hpoor n (by omega) M N hN hM_ub hα_lb hα_ge1.le hη'_pos hη'_le1
      have hrich_le := hrich n M N hN hα_lb hα_ge1.le hη'_lb hrad_η'
      have hexp_comb : C_p * Real.exp (-c_p * (n : ℝ) ^ ((2 : ℝ) / 3)) +
          C_r * Real.exp (-c_r * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤ α := by
        have h1 : Real.exp (-c_p * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤
            Real.exp (-c_e * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
          Real.exp_le_exp.mpr (by
            have := min_le_left c_p c_r
            have hnn : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by positivity
            nlinarith)
        have h2 : Real.exp (-c_r * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤
            Real.exp (-c_e * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
          Real.exp_le_exp.mpr (by
            have := min_le_right c_p c_r
            have hnn : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by positivity
            nlinarith)
        have h3 : C_p * Real.exp (-c_p * (n : ℝ) ^ ((2 : ℝ) / 3)) +
            C_r * Real.exp (-c_r * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤
            C_e * Real.exp (-c_e * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
          dsimp only [C_e]; nlinarith
        exact h3.trans ((hN₀ n hnN₀).1.trans hα_lb)
      have h2n1_β : 2 * (n : ℝ) * β + β = α := by
        dsimp only [β]; rw [smoothedBeta_def]
        have hne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
      calc P.real {ω | (M + N ω).minSingularValue ≤ η}
          ≤ P.real {ω | ∃ v ∈ poorHeavy n μ smoothedEps S β η',
                ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η'} +
              P.real {ω | ∃ v ∈ richHeavy n μ smoothedEps S β η',
                ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η'} :=
            (measureReal_mono hsub_pr (measure_ne_top P _)).trans (measureReal_union_le _ _)
        _ ≤ (2 * (n : ℝ) * β + C_p * Real.exp (-c_p * (n : ℝ) ^ ((2 : ℝ) / 3))) +
              (β + C_r * Real.exp (-c_r * (n : ℝ) ^ ((2 : ℝ) / 3))) :=
            add_le_add hpoor_le hrich_le
        _ = (2 * (n : ℝ) * β + β) +
              (C_p * Real.exp (-c_p * (n : ℝ) ^ ((2 : ℝ) / 3)) +
                C_r * Real.exp (-c_r * (n : ℝ) ^ ((2 : ℝ) / 3))) := by ring
        _ ≤ α + α := by rw [h2n1_β]; linarith
        _ ≤ C_thm * α := by nlinarith

/-- **Theorem 1.1** (full-range sharp repair):
for every complex probability law `μ` with mean `0` and variance `1`, there exists `C ≥ 1`
depending only on `μ` such that for all `n : ℕ`, every deterministic matrix `M` with
`‖M‖ ≤ 2 ^ (n^{1/1000})`, every i.i.d. random matrix `N` with entry law `μ`, all
`α ≥ 2 ^ (-n^{1/1000})`, and all
`η ≤ (C * (‖M‖ + √n) * α⁻¹ * n^2) ^ (-300 * (1 + log(α⁻¹) / log n))`,
we have `P(s_n(M + N) ≤ η) ≤ C * α`. -/
theorem main_smoothed_analysis {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) :
    ∃ C_thm : ℝ, 1 ≤ C_thm ∧
      ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (M : Matrix (Fin n) (Fin n) ℂ) {N : Ω → Matrix (Fin n) (Fin n) ℂ},
        IsIIDComplexMatrix N μ P →
        ∀ {α η : ℝ},
          ‖M‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) →
          (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α →
          η ≤ (C_thm * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^
            (-300 * (1 + Real.log α⁻¹ / Real.log (n : ℝ))) →
          P.real {ω | (M + N ω).minSingularValue ≤ η} ≤ C_thm * α := by
  obtain ⟨C_thm, hC1, hcore⟩ := main_smoothed_analysis_core hμ
  refine ⟨C_thm, hC1,
    fun n Ω _ P _ M N hN {α η} hM hα hη ↦ hcore n M hN hM hα fun hn6 hα_lt ↦ ?_⟩
  have hα_pos : 0 < α := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hα
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogα_nn : 0 ≤ Real.log α⁻¹ := Real.log_nonneg ((one_le_inv₀ hα_pos).mpr hα_lt.le)
  have hB1 := main_heavy_one_le_base (by omega) hC1 (M := M) hα_pos hα_lt.le
  have hexp : -300 * (1 + Real.log α⁻¹ / Real.log (n : ℝ)) ≤
      -(150 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 250) := by
    have : 0 ≤ Real.log α⁻¹ / Real.log (n : ℝ) := div_nonneg hlogα_nn hlogn_pos.le
    linarith
  exact hη.trans (Real.rpow_le_rpow_of_exponent_le hB1 hexp)

/-- **Theorem 1.1** (literal-exponent form for `α ≤ n⁻²`):
under the additional condition `α ≤ (n : ℝ) ^ (-2 : ℤ)`, the conclusion of Theorem 1.1 holds with
the exact literal exponent `-300 * Real.log α⁻¹ / Real.log n`. -/
theorem main_smoothed_analysis_of_le_inv_sq {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) :
    ∃ C_thm : ℝ, 1 ≤ C_thm ∧
      ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (M : Matrix (Fin n) (Fin n) ℂ) {N : Ω → Matrix (Fin n) (Fin n) ℂ},
        IsIIDComplexMatrix N μ P →
        ∀ {α η : ℝ},
          ‖M‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) →
          (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α →
          α ≤ (n : ℝ) ^ (-2 : ℤ) →
          η ≤ (C_thm * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^
            (-300 * Real.log α⁻¹ / Real.log (n : ℝ)) →
          P.real {ω | (M + N ω).minSingularValue ≤ η} ≤ C_thm * α := by
  obtain ⟨C_thm, hC1, hcore⟩ := main_smoothed_analysis_core hμ
  refine ⟨C_thm, hC1,
    fun n Ω _ P _ M N hN {α η} hM hα hα_le hη ↦ hcore n M hN hM hα fun hn6 hα_lt ↦ ?_⟩
  have hα_pos : 0 < α := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hα
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hratio_ge2 : 2 ≤ Real.log α⁻¹ / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogn_pos]
    have hinv : (n : ℝ) ^ 2 ≤ α⁻¹ := by
      have hα_le' : α ≤ ((n : ℝ) ^ 2)⁻¹ := by simpa [zpow_neg] using hα_le
      have := inv_anti₀ hα_pos hα_le'
      rwa [inv_inv] at this
    calc 2 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log α⁻¹ := Real.log_le_log (by positivity) hinv
  have hB1 := main_heavy_one_le_base (by omega) hC1 (M := M) hα_pos hα_lt.le
  have hexp : -300 * Real.log α⁻¹ / Real.log (n : ℝ) ≤
      -(150 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 250) := by
    rw [mul_div_assoc]; linarith
  exact hη.trans (Real.rpow_le_rpow_of_exponent_le hB1 hexp)

end MainSmoothedTheorem

/-! ### 3. Joint intended-domain non-vacuity checks -/

section NonVacuity

/-- Intended-domain non-vacuity witness for `main_smoothed_analysis` and `main_subgaussian`:
the symmetric 4-point complex law `fourPointComplexLaw` is a centered unit-variance `2`-subgaussian
complex probability law, and there exist `n ≥ 2`, `α ∈ (0, 1)`, `η ∈ (0, 1)`, and nonzero
`M = 1 : Matrix (Fin n) (Fin n) ℂ` jointly satisfying all hypotheses of Theorems 1.1 and 3.2 in the
non-trivial regime where both probability upper bounds satisfy `C₁ * α ≤ 1 / 2` and
`C₂ * α ≤ 1 / 2`. -/
theorem nonvacuity_main_smoothed_and_subgaussian :
    ∃ (C₁ C₂ : ℝ), 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∃ (n : ℕ), 2 ≤ n ∧ ∃ (α η : ℝ), 0 < α ∧ α < 1 ∧ 0 < η ∧ η < 1 ∧
        let μ := fourPointComplexLaw
        let P : Measure (Fin n × Fin n → ℂ) := Measure.pi fun _ ↦ μ
        let N : (Fin n × Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
          fun ω ↦ Matrix.of fun i j ↦ ω (i, j)
        let M : Matrix (Fin n) (Fin n) ℂ := 1
        IsCenteredUnitVarComplexLaw μ ∧
        IsSubgaussianComplexLaw μ 2 ∧
        IsIIDComplexMatrix N μ P ∧
        ‖M‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) ∧
        (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α ∧
        C₁ * α ≤ 1 / 2 ∧
        C₂ * α ≤ 1 / 2 ∧
        P.real {ω | (M + N ω).minSingularValue ≤ η} ≤ C₁ * α ∧
        P.real {ω | (M + N ω).minSingularValue ≤ η} ≤ C₂ * α := by
  have : IsProbabilityMeasure fourPointComplexLaw := fourPointComplexLaw_isProbability
  have hμ := fourPointComplexLaw_isCenteredUnitVar
  have hsub := fourPointComplexLaw_isSubgaussian
  obtain ⟨C₁, hC₁, hthm₁⟩ := main_smoothed_analysis hμ
  obtain ⟨C₂, hC₂, hthm₂⟩ := main_subgaussian hμ hsub
  let C_max : ℝ := max C₁ C₂
  have hCmax1 : 1 ≤ C_max := hC₁.trans (le_max_left _ _)
  let K : ℝ := 2 * C_max
  have hK2 : 2 ≤ K := by dsimp only [K]; linarith
  have hK_pos : 0 < K := by linarith
  let α : ℝ := K⁻¹
  have hα_pos : 0 < α := inv_pos.mpr hK_pos
  have hα_lt1 : α < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hC1α : C₁ * α ≤ 1 / 2 := by
    dsimp only [α, K]
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith [le_max_left C₁ C₂]
  have hC2α : C₂ * α ≤ 1 / 2 := by
    dsimp only [α, K]
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith [le_max_right C₁ C₂]
  let n : ℕ := max 2 (Nat.ceil ((max 1 (Real.log K / Real.log 2)) ^ 1000))
  have hn2 : 2 ≤ n := le_max_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hα_lo : (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α := by
    have h1 := Real.rpow_le_rpow (by positivity)
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _)) :
        (max 1 (Real.log K / Real.log 2)) ^ 1000 ≤ (n : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    have hlog_le : Real.log K / Real.log 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) :=
      (le_max_right _ _).trans (by simpa using h1)
    rw [Real.rpow_neg zero_le_two]
    refine inv_anti₀ hK_pos ?_
    rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log hK_pos]
    exact Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ (Real.log_pos one_lt_two)).mp hlog_le])
  let M : Matrix (Fin n) (Fin n) ℂ := 1
  have hM1 : ‖M‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := by
    have h1 : ‖M‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      simp [M]
    exact h1.trans (Real.one_le_rpow one_le_two (by positivity))
  let B : ℝ := C_max * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2
  have hB_gt1 : 1 < B := by
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ (n : ℝ))
    have hM_nn : 0 ≤ ‖M‖ := norm_nonneg M
    have hα_inv : 2 ≤ α⁻¹ := by dsimp only [α]; rwa [inv_inv]
    dsimp only [B]
    have h0 : 1 ≤ C_max * (‖M‖ + Real.sqrt (n : ℝ)) := by nlinarith
    have h1 : 2 ≤ C_max * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ := by nlinarith
    have h2 : 4 ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hB_pos : 0 < B := zero_lt_one.trans hB_gt1
  let e : ℝ := -300 * (1 + Real.log α⁻¹ / Real.log (n : ℝ))
  have he_neg : e < 0 := by
    have hlogα : 0 ≤ Real.log α⁻¹ := Real.log_nonneg ((one_le_inv₀ hα_pos).mpr hα_lt1.le)
    have : 0 ≤ Real.log α⁻¹ / Real.log (n : ℝ) := div_nonneg hlogα hlogn_pos.le
    dsimp only [e]; linarith
  let η : ℝ := B ^ e
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hB_pos e
  have hη_lt1 : η < 1 := Real.rpow_lt_one_of_one_lt_of_neg hB_gt1 he_neg
  have hN : IsIIDComplexMatrix (fun (ω : Fin n × Fin n → ℂ) ↦ Matrix.of fun i j ↦ ω (i, j))
      fourPointComplexLaw (Measure.pi fun _ ↦ fourPointComplexLaw) := by
    rw [isIIDComplexMatrix_iff]
    refine ⟨fun i j ↦ measurable_pi_apply (i, j), iIndepFun_pi (fun _ ↦ aemeasurable_id),
      fun i j ↦ ⟨(measurable_pi_apply (i, j)).aemeasurable,
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n × Fin n ↦ fourPointComplexLaw)
          (i, j)).map_eq⟩⟩
  have hη_le1 : η ≤ (C₁ * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^ e := by
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ he_neg.le
    dsimp only [B]; have h1 := le_max_left C₁ C₂; gcongr
  have hη_le2 : η ≤ (C₂ * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^ e := by
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ he_neg.le
    dsimp only [B]; have h2 := le_max_right C₁ C₂; gcongr
  exact ⟨C₁, C₂, hC₁, hC₂, n, hn2, α, η, hα_pos, hα_lt1, hη_pos, hη_lt1,
    hμ, hsub, hN, hM1, hα_lo, hC1α, hC2α,
    hthm₁ n M hN hM1 hα_lo hη_le1, hthm₂ n M hN hM1 hα_lo hη_le2⟩

end NonVacuity

end Papers.arxiv_1908_11255

end

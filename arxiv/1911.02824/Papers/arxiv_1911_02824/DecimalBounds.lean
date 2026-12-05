module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Decimal Enclosures for the Sharp Burnside Lower Constant

In Necdet Batir's sharp Burnside-type factorial double inequality (`arXiv:1911.02824v1`), the best
possible lower shift `a_* = a_1 = 0.428844044...` is determined by the `n = 1` equation
`a_1 + 1 - (a_1 + 1) * Real.log (a_1 + 1) - Real.log (√(2 * Real.pi)) = 0`, equivalently
`√(2 * Real.pi) * ((a_1 + 1) / Real.exp 1) ^ (a_1 + 1) = 1`.

This module proves a general remainder estimate for the hyperbolic-arctangent series of
`Real.log ((1 + t) / (1 - t))`, derives high-precision rational bounds for `Real.log (2 * Real.pi)`
accurate to within `1.2 * 10⁻¹²`, and certifies the strict sign changes of both forms of the
defining equation between `0.428844044` and `0.428844045`.

## Main declarations

- `abs_log_one_add_div_one_sub_sub_sum_le`: geometric-series remainder bound for the
  hyperbolic-arctangent expansion of `Real.log ((1 + t) / (1 - t))` on `|t| < 1`.
- `log_two_pi_gt`, `log_two_pi_lt`: rational enclosure
  `1.8378770664083 < Real.log (2 * Real.pi) < 1.8378770664095`.
- `log_burnside_eq_pos_at_d9_lower`, `log_burnside_eq_neg_at_d9_upper`: strict positivity at
  `0.428844044` and strict negativity at `0.428844045` of
  `(x + 1) - (x + 1) * Real.log (x + 1) - Real.log (√(2 * Real.pi))`.
- `sqrt_two_pi_mul_rpow_lt_one_d9`, `one_lt_sqrt_two_pi_mul_rpow_d9`: strict inequalities `< 1` at
  `0.428844044` and `> 1` at `0.428844045` for
  `√(2 * Real.pi) * ((x + 1) / Real.exp 1) ^ (x + 1)`.

## Source correspondence

- Necdet Batir, *An alternating proof of sharp inequalities related with Burnside's formula*
  (`arXiv:1911.02824v1`, `main.tex`), Theorem 2.1 / Eq. (2.1) and Eq. (2.2):
  numerical enclosure `a_* = a_1 = 0.428844044...` of the `n = 1` Burnside shift equation.
-/

public section

namespace Papers.arxiv_1911_02824

/-- Remainder bound for the hyperbolic-arctangent series of `Real.log ((1 + t) / (1 - t))`:
for `|t| < 1` and every `N : ℕ`, truncating after `N` odd powers incurs absolute error at most
`2 * |t| ^ (2 * N + 1) / ((2 * N + 1) * (1 - t ^ 2))`. -/
theorem abs_log_one_add_div_one_sub_sub_sum_le {t : ℝ} (ht : |t| < 1) (N : ℕ) :
    |Real.log ((1 + t) / (1 - t)) - 2 * ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1)| ≤
      2 * |t| ^ (2 * N + 1) / ((2 * N + 1) * (1 - t ^ 2)) := by
  have ht_lt : -1 < t ∧ t < 1 := abs_lt.1 ht
  have ht2 : t ^ 2 < 1 := by nlinarith [ht_lt.1, ht_lt.2]
  let f : ℕ → ℝ := fun k ↦ 2 * (t ^ (2 * k + 1) / (2 * k + 1))
  have hf : HasSum f (Real.log ((1 + t) / (1 - t))) := by
    rw [Real.log_div (by linarith) (by linarith)]
    have hf_eq : f = fun k : ℕ ↦ (2 : ℝ) * (1 / (2 * k + 1)) * t ^ (2 * k + 1) := by
      ext k
      simp only [f]
      ring
    rw [hf_eq]
    exact Real.hasSum_log_sub_log_of_abs_lt_one ht
  have htail : HasSum (fun k ↦ f (k + N))
      (Real.log ((1 + t) / (1 - t)) - 2 * ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1)) := by
    rw [Finset.mul_sum]
    exact (hasSum_nat_add_iff' N).2 hf
  let c : ℝ := 2 * |t| ^ (2 * N + 1) / (2 * N + 1)
  let g : ℕ → ℝ := fun k ↦ c * (t ^ 2) ^ k
  have hg : HasSum g (2 * |t| ^ (2 * N + 1) / ((2 * N + 1) * (1 - t ^ 2))) := by
    convert (hasSum_geometric_of_lt_one (sq_nonneg t) ht2).mul_left c using 1
    simp only [c, div_eq_mul_inv, mul_inv, mul_assoc]
  have hfg : ∀ k : ℕ, ‖f (k + N)‖ ≤ g k := fun k ↦ by
    have hden_pos : (0 : ℝ) < 2 * (↑(k + N) : ℝ) + 1 := by positivity
    have hden_le : (2 * (N : ℝ) + 1) ≤ 2 * (↑(k + N) : ℝ) + 1 := by
      push_cast
      linarith
    have hpow : |t| ^ (2 * (k + N) + 1) = |t| ^ (2 * N + 1) * (t ^ 2) ^ k := by
      rw [show 2 * (k + N) + 1 = (2 * N + 1) + 2 * k by omega, pow_add, pow_mul, sq_abs]
    calc
      ‖f (k + N)‖ = 2 * |t| ^ (2 * (k + N) + 1) / (2 * (↑(k + N) : ℝ) + 1) := by
        simp only [f, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
          abs_of_pos (zero_lt_two' ℝ), abs_of_pos hden_pos, mul_div_assoc]
      _ ≤ 2 * |t| ^ (2 * (k + N) + 1) / (2 * (N : ℝ) + 1) := by
        gcongr
      _ = g k := by
        simp only [g, c, hpow]
        ring
  have hsum_norm : Summable fun k ↦ ‖f (k + N)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hfg hg.summable
  rw [← htail.tsum_eq, ← Real.norm_eq_abs, ← hg.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hfg hg.summable)

private lemma log_ge_of_atanh_sum {x t b e : ℝ} (N : ℕ) (ht : |t| < 1)
    (hx : (1 + t) / (1 - t) = x)
    (hsum : b ≤ 2 * ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1))
    (herr : 2 * |t| ^ (2 * N + 1) / ((2 * N + 1) * (1 - t ^ 2)) ≤ e) :
    b - e ≤ Real.log x := by
  have h := abs_log_one_add_div_one_sub_sub_sum_le ht N
  rw [hx] at h
  linarith [(abs_le.1 h).1]

private lemma log_le_of_atanh_sum {x t b e : ℝ} (N : ℕ) (ht : |t| < 1)
    (hx : (1 + t) / (1 - t) = x)
    (hsum : 2 * ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1) ≤ b)
    (herr : 2 * |t| ^ (2 * N + 1) / ((2 * N + 1) * (1 - t ^ 2)) ≤ e) :
    Real.log x ≤ b + e := by
  have h := abs_log_one_add_div_one_sub_sub_sum_le ht N
  rw [hx] at h
  linarith [(abs_le.1 h).2]

private lemma sum_range_four_ge {f : ℕ → ℝ} {a₀ a₁ a₂ a₃ b : ℝ}
    (h₀ : a₀ ≤ f 0) (h₁ : a₁ ≤ f 1) (h₂ : a₂ ≤ f 2) (h₃ : a₃ ≤ f 3)
    (hb : b ≤ 2 * (a₀ + a₁ + a₂ + a₃)) :
    b ≤ 2 * ∑ k ∈ Finset.range 4, f k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith

private lemma sum_range_four_le {f : ℕ → ℝ} {a₀ a₁ a₂ a₃ b : ℝ}
    (h₀ : f 0 ≤ a₀) (h₁ : f 1 ≤ a₁) (h₂ : f 2 ≤ a₂) (h₃ : f 3 ≤ a₃)
    (hb : 2 * (a₀ + a₁ + a₂ + a₃) ≤ b) :
    2 * ∑ k ∈ Finset.range 4, f k ≤ b := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith

private lemma sum_range_seven_ge {f : ℕ → ℝ} {a₀ a₁ a₂ a₃ a₄ a₅ a₆ b : ℝ}
    (h₀ : a₀ ≤ f 0) (h₁ : a₁ ≤ f 1) (h₂ : a₂ ≤ f 2) (h₃ : a₃ ≤ f 3)
    (h₄ : a₄ ≤ f 4) (h₅ : a₅ ≤ f 5) (h₆ : a₆ ≤ f 6)
    (hb : b ≤ 2 * (a₀ + a₁ + a₂ + a₃ + a₄ + a₅ + a₆)) :
    b ≤ 2 * ∑ k ∈ Finset.range 7, f k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith

private lemma sum_range_seven_le {f : ℕ → ℝ} {a₀ a₁ a₂ a₃ a₄ a₅ a₆ b : ℝ}
    (h₀ : f 0 ≤ a₀) (h₁ : f 1 ≤ a₁) (h₂ : f 2 ≤ a₂) (h₃ : f 3 ≤ a₃)
    (h₄ : f 4 ≤ a₄) (h₅ : f 5 ≤ a₅) (h₆ : f 6 ≤ a₆)
    (hb : 2 * (a₀ + a₁ + a₂ + a₃ + a₄ + a₅ + a₆) ≤ b) :
    2 * ∑ k ∈ Finset.range 7, f k ≤ b := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith

private lemma sum_range_eight_ge {f : ℕ → ℝ} {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b : ℝ}
    (h₀ : a₀ ≤ f 0) (h₁ : a₁ ≤ f 1) (h₂ : a₂ ≤ f 2) (h₃ : a₃ ≤ f 3)
    (h₄ : a₄ ≤ f 4) (h₅ : a₅ ≤ f 5) (h₆ : a₆ ≤ f 6) (h₇ : a₇ ≤ f 7)
    (hb : b ≤ 2 * (a₀ + a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇)) :
    b ≤ 2 * ∑ k ∈ Finset.range 8, f k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith

private lemma sum_range_eight_le {f : ℕ → ℝ} {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b : ℝ}
    (h₀ : f 0 ≤ a₀) (h₁ : f 1 ≤ a₁) (h₂ : f 2 ≤ a₂) (h₃ : f 3 ≤ a₃)
    (h₄ : f 4 ≤ a₄) (h₅ : f 5 ≤ a₅) (h₆ : f 6 ≤ a₆) (h₇ : f 7 ≤ a₇)
    (hb : 2 * (a₀ + a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇) ≤ b) :
    2 * ∑ k ∈ Finset.range 8, f k ≤ b := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith

private lemma sum_range_twelve_ge {f : ℕ → ℝ}
    {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ b : ℝ}
    (h₀ : a₀ ≤ f 0) (h₁ : a₁ ≤ f 1) (h₂ : a₂ ≤ f 2) (h₃ : a₃ ≤ f 3)
    (h₄ : a₄ ≤ f 4) (h₅ : a₅ ≤ f 5) (h₆ : a₆ ≤ f 6) (h₇ : a₇ ≤ f 7)
    (h₈ : a₈ ≤ f 8) (h₉ : a₉ ≤ f 9) (h₁₀ : a₁₀ ≤ f 10) (h₁₁ : a₁₁ ≤ f 11)
    (hb : b ≤ 2 * (a₀ + a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁)) :
    b ≤ 2 * ∑ k ∈ Finset.range 12, f k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith

private lemma sum_range_twelve_le {f : ℕ → ℝ}
    {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ b : ℝ}
    (h₀ : f 0 ≤ a₀) (h₁ : f 1 ≤ a₁) (h₂ : f 2 ≤ a₂) (h₃ : f 3 ≤ a₃)
    (h₄ : f 4 ≤ a₄) (h₅ : f 5 ≤ a₅) (h₆ : f 6 ≤ a₆) (h₇ : f 7 ≤ a₇)
    (h₈ : f 8 ≤ a₈) (h₉ : f 9 ≤ a₉) (h₁₀ : f 10 ≤ a₁₀) (h₁₁ : f 11 ≤ a₁₁)
    (hb : 2 * (a₀ + a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁) ≤ b) :
    2 * ∑ k ∈ Finset.range 12, f k ≤ b := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith

private lemma log_two_ge_d15 : (693147180559721 : ℝ) / 10 ^ 15 ≤ Real.log 2 := by
  have h := log_ge_of_atanh_sum (x := 2) (t := 1 / 3)
    (b := 693147180559828 / 10 ^ 15) (e := 107 / 10 ^ 15) 12 (by norm_num) (by norm_num)
    (sum_range_twelve_ge
      (by norm_num : (333333333333333 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (12345679012345 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (823045267489 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (65321052975 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (5645029269 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (513184479 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (48248113 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (4646114 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (455501 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (45283 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (4552 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (461 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num))
    (by norm_num)
  linarith

private lemma log_two_le_d15 : Real.log 2 ≤ (693147180559959 : ℝ) / 10 ^ 15 := by
  have h := log_le_of_atanh_sum (x := 2) (t := 1 / 3)
    (b := 693147180559852 / 10 ^ 15) (e := 107 / 10 ^ 15) 12 (by norm_num) (by norm_num)
    (sum_range_twelve_le
      (by norm_num : _ ≤ (333333333333334 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (12345679012346 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (823045267490 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (65321052976 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (5645029270 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (513184480 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (48248114 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (4646115 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (455502 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (45284 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (4553 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (462 : ℝ) / 10 ^ 15)
      (by norm_num))
    (by norm_num)
  linarith

private lemma log_three_halves_ge_d15 : (405465108107837 : ℝ) / 10 ^ 15 ≤ Real.log (3 / 2) := by
  have h := log_ge_of_atanh_sum (x := 3 / 2) (t := 1 / 5)
    (b := 405465108107998 / 10 ^ 15) (e := 161 / 10 ^ 15) 8 (by norm_num) (by norm_num)
    (sum_range_eight_ge
      (by norm_num : (200000000000000 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (2666666666666 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (64000000000 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (1828571428 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (56888888 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (1861818 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (63015 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (2184 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num))
    (by norm_num)
  linarith

private lemma log_three_halves_le_d15 : Real.log (3 / 2) ≤ (405465108108171 : ℝ) / 10 ^ 15 := by
  have h := log_le_of_atanh_sum (x := 3 / 2) (t := 1 / 5)
    (b := 405465108108010 / 10 ^ 15) (e := 161 / 10 ^ 15) 8 (by norm_num) (by norm_num)
    (sum_range_eight_le
      (by norm_num : _ ≤ (200000000000000 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (2666666666667 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (64000000000 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (1828571429 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (56888889 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (1861819 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (63016 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (2185 : ℝ) / 10 ^ 15)
      (by norm_num))
    (by norm_num)
  linarith

private lemma log_pi_div_three_gt_d15 :
    (46117597181033 : ℝ) / 10 ^ 15 < Real.log (Real.pi / 3) := by
  have hpi : (3141592653589 : ℝ) / 1000000000000 < Real.pi :=
    lt_trans (by norm_num) Real.pi_gt_d20
  have hlt : Real.log ((3141592653589 : ℝ) / 3000000000000) < Real.log (Real.pi / 3) :=
    Real.log_lt_log (by norm_num) (by linarith)
  have hge := log_ge_of_atanh_sum (x := 3141592653589 / 3000000000000)
    (t := 141592653589 / 6141592653589)
    (b := 46117597181034 / 10 ^ 15) (e := 1 / 10 ^ 15) 4 (by norm_num) (by norm_num)
    (sum_range_four_ge
      (by norm_num : (23054712608830 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (4084678541 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (1302652 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (494 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num))
    (by norm_num)
  linarith

private lemma log_pi_div_three_lt_d15 :
    Real.log (Real.pi / 3) < (46117597181361 : ℝ) / 10 ^ 15 := by
  have hpi : Real.pi < (3141592653590 : ℝ) / 1000000000000 :=
    lt_trans Real.pi_lt_d20 (by norm_num)
  have hlt : Real.log (Real.pi / 3) < Real.log ((3141592653590 : ℝ) / 3000000000000) :=
    Real.log_lt_log (div_pos Real.pi_pos (by norm_num)) (by linarith)
  have hle := log_le_of_atanh_sum (x := 3141592653590 / 3000000000000)
    (t := 14159265359 / 614159265359)
    (b := 46117597181360 / 10 ^ 15) (e := 1 / 10 ^ 15) 4 (by norm_num) (by norm_num)
    (sum_range_four_le
      (by norm_num : _ ≤ (23054712608990 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (4084678542 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (1302653 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (495 : ℝ) / 10 ^ 15)
      (by norm_num))
    (by norm_num)
  linarith

private lemma log_two_pi_decomp :
    Real.log (2 * Real.pi) = 2 * Real.log 2 + Real.log (3 / 2) + Real.log (Real.pi / 3) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hdecomp : (2 : ℝ) * Real.pi = 2 * 2 * (3 / 2) * (Real.pi / 3) := by ring
  rw [hdecomp, Real.log_mul (by norm_num) (div_ne_zero hpi_ne (by norm_num)),
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul two_ne_zero two_ne_zero]
  ring

/-- Lower rational bound on `Real.log (2 * Real.pi)` accurate to within `1.2 * 10⁻¹²`. -/
theorem log_two_pi_gt : 1.8378770664083 < Real.log (2 * Real.pi) := by
  rw [log_two_pi_decomp]
  linarith [log_two_ge_d15, log_three_halves_ge_d15, log_pi_div_three_gt_d15]

/-- Upper rational bound on `Real.log (2 * Real.pi)` accurate to within `1.2 * 10⁻¹²`. -/
theorem log_two_pi_lt : Real.log (2 * Real.pi) < 1.8378770664095 := by
  rw [log_two_pi_decomp]
  linarith [log_two_le_d15, log_three_halves_le_d15, log_pi_div_three_lt_d15]

private lemma log_one_add_d9_lower_le :
    Real.log ((0.428844044 : ℝ) + 1) ≤ (356865756532862 : ℝ) / 10 ^ 15 := by
  have h := log_le_of_atanh_sum (x := (0.428844044 : ℝ) + 1)
    (t := 107211011 / 607211011)
    (b := 356865756532166 / 10 ^ 15) (e := 696 / 10 ^ 15) 7 (by norm_num) (by norm_num)
    (sum_range_seven_le
      (by norm_num : _ ≤ (176563021845466 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (1834754681717 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (34318536648 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (764188032 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (18529141 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (472612 : ℝ) / 10 ^ 15)
      (by norm_num : _ ≤ (12467 : ℝ) / 10 ^ 15)
      (by norm_num))
    (by norm_num)
  linarith

private lemma log_one_add_d9_upper_ge :
    (356865757231320 : ℝ) / 10 ^ 15 ≤ Real.log ((0.428844045 : ℝ) + 1) := by
  have h := log_ge_of_atanh_sum (x := (0.428844045 : ℝ) + 1)
    (t := 85768809 / 485768809)
    (b := 356865757232016 / 10 ^ 15) (e := 696 / 10 ^ 15) 7 (by norm_num) (by norm_num)
    (sum_range_seven_ge
      (by norm_num : (176563022184489 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (1834754692285 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (34318536976 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (764188041 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (18529140 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (472611 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num : (12466 : ℝ) / 10 ^ 15 ≤ _)
      (by norm_num))
    (by norm_num)
  linarith

/-- At `x = 0.428844044`, the logarithmic Burnside residual
`(x + 1) - (x + 1) * Real.log (x + 1) - Real.log (√(2 * Real.pi))` is strictly positive. -/
theorem log_burnside_eq_pos_at_d9_lower :
    0 < ((0.428844044 : ℝ) + 1) - ((0.428844044 : ℝ) + 1) * Real.log ((0.428844044 : ℝ) + 1) -
      Real.log (√(2 * Real.pi)) := by
  rw [Real.log_sqrt Real.two_pi_pos.le]
  have hlog := log_one_add_d9_lower_le
  have hpi := log_two_pi_lt
  nlinarith

/-- At `x = 0.428844045`, the logarithmic Burnside residual
`(x + 1) - (x + 1) * Real.log (x + 1) - Real.log (√(2 * Real.pi))` is strictly negative. -/
theorem log_burnside_eq_neg_at_d9_upper :
    ((0.428844045 : ℝ) + 1) - ((0.428844045 : ℝ) + 1) * Real.log ((0.428844045 : ℝ) + 1) -
      Real.log (√(2 * Real.pi)) < 0 := by
  rw [Real.log_sqrt Real.two_pi_pos.le]
  have hlog := log_one_add_d9_upper_ge
  have hpi := log_two_pi_gt
  nlinarith

private lemma sqrt_two_pi_mul_rpow_eq_exp {u : ℝ} (hu : 0 < u) :
    √(2 * Real.pi) * (u / Real.exp 1) ^ u =
      Real.exp (-(u - u * Real.log u - Real.log (√(2 * Real.pi)))) := by
  have hsqrt : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 Real.two_pi_pos
  have hdiv : 0 < u / Real.exp 1 := div_pos hu (Real.exp_pos 1)
  nth_rw 1 [← Real.exp_log hsqrt]
  rw [Real.rpow_def_of_pos hdiv, ← Real.exp_add,
    Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp]
  congr 1
  ring

/-- At `x = 0.428844044`, the `n = 1` Burnside approximation
`√(2 * Real.pi) * ((x + 1) / Real.exp 1) ^ (x + 1)` is strictly less than `1`. -/
theorem sqrt_two_pi_mul_rpow_lt_one_d9 :
    √(2 * Real.pi) * (((0.428844044 : ℝ) + 1) / Real.exp 1) ^ ((0.428844044 : ℝ) + 1) < 1 := by
  rw [sqrt_two_pi_mul_rpow_eq_exp (by norm_num), Real.exp_lt_one_iff]
  linarith [log_burnside_eq_pos_at_d9_lower]

/-- At `x = 0.428844045`, the `n = 1` Burnside approximation
`√(2 * Real.pi) * ((x + 1) / Real.exp 1) ^ (x + 1)` is strictly greater than `1`. -/
theorem one_lt_sqrt_two_pi_mul_rpow_d9 :
    1 < √(2 * Real.pi) * (((0.428844045 : ℝ) + 1) / Real.exp 1) ^ ((0.428844045 : ℝ) + 1) := by
  rw [sqrt_two_pi_mul_rpow_eq_exp (by norm_num), Real.one_lt_exp_iff]
  linarith [log_burnside_eq_neg_at_d9_upper]

end Papers.arxiv_1911_02824

end

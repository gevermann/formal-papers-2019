module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas B. G. Blobel, "An Asymptotic Form of
   the Generating Function \prod_{k=1}^\infty (1+x^k/k)", arXiv:1904.07808 (v1, 2019-04-15),
   https://arxiv.org/abs/1904.07808. Original paper copyright (c) 2019 Andreas B. G. Blobel,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_1904_07808.AnalyticProduct

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Conditional Zeta Partial Sums, Polylogarithm Tails, and Radial Limits as `x → 1⁻`

This module formalizes the ordered partial-sum representation of `ln C` and `C` via Riemann zeta
values, the decomposition of `ln(1 - x) + ln R(x)` via the polylogarithm tail series
`polylogTailSum`, and the radial asymptotic limits `ln((1 - x) R(x)) → ln C`,
`(1 - x) R(x) → C`, and `R(x) / (C / (1 - x)) → 1` as `x → 1⁻`.

## Main declarations

- `Papers.arxiv_1904_07808.tendsto_alternating_harmonic_atTop` ,
  `Papers.arxiv_1904_07808.tendsto_sum_Ico_neg_one_pow_div` ,
  `Papers.arxiv_1904_07808.tendsto_neg_sum_Ico_zeta` ,
  `Papers.arxiv_1904_07808.tendsto_exp_neg_sum_Ico_zeta` :
  ordered partial-sum limits for the alternating harmonic series and conditional zeta formulas
  for `\ln C` and `C`.
- `Papers.arxiv_1904_07808.polylogTail` , `Papers.arxiv_1904_07808.polylogTail_def` ,
  `Papers.arxiv_1904_07808.polylogTail_zero` ,
  `Papers.arxiv_1904_07808.summable_polylogTail_term`, `Papers.arxiv_1904_07808.hasSum_polylogTail`,
  `Papers.arxiv_1904_07808.abs_polylogTail_le`, `Papers.arxiv_1904_07808.polylogTail_one`,
  `Papers.arxiv_1904_07808.realPolylog_add_two_eq_add_polylogTail`: higher-order polylogarithm tails
  `Li_{k+2}(y) - y` on `|y| ≤ 1`.
- `Papers.arxiv_1904_07808.polylogTailSum`, `Papers.arxiv_1904_07808.polylogTailSum_def`,
  `Papers.arxiv_1904_07808.polylogTailSum_zero` ,
  `Papers.arxiv_1904_07808.summable_norm_polylogTailSum_term` ,
  `Papers.arxiv_1904_07808.summable_polylogTailSum_term` ,
  `Papers.arxiv_1904_07808.polylogTailSum_one` :
  the uniformly convergent remainder series `∑_{k=0}^∞ ((-1)^{k+1}/(k+2)) polylogTail k (x^{k+2})`
  on `|x| ≤ 1` and its value `-Δ` at `x = 1`.
- `Papers.arxiv_1904_07808.log_one_sub_add_log_RReal` ,
  `Papers.arxiv_1904_07808.one_sub_mul_RReal_eq` ,
  `Papers.arxiv_1904_07808.tendsto_polylogTail_nhdsWithin_lt`,
  `Papers.arxiv_1904_07808.tendsto_polylogTailSum_nhdsWithin_lt`,
  `Papers.arxiv_1904_07808.tendsto_log_one_sub_add_log_RReal` ,
  `Papers.arxiv_1904_07808.tendsto_one_sub_mul_RReal` ,
  `Papers.arxiv_1904_07808.tendsto_RReal_div_asymptoticC`:
  exact factorization of `(1 - x) R(x)` on `(-1, 1)` and radial limits as `x → 1⁻`.

## Source correspondence

Corresponds to `BlobelPapers.arxiv_1904_07808.tex` (lines 127–219):
- `Eqs. (6)–(8)`:
  `Papers.arxiv_1904_07808.tendsto_log_one_sub_add_log_RReal`,
  `Papers.arxiv_1904_07808.tendsto_one_sub_mul_RReal` ,
  `Papers.arxiv_1904_07808.tendsto_RReal_div_asymptoticC` .
- `Eqs. (10)–(11)`:
  `Papers.arxiv_1904_07808.tendsto_neg_sum_Ico_zeta` ,
  `Papers.arxiv_1904_07808.tendsto_exp_neg_sum_Ico_zeta` .
-/

@[expose] public section

open Filter
open scoped Finset Topology

namespace Papers.arxiv_1904_07808

/-! ### Conditional Zeta Partial-Sum Formulas for `\ln C` and `C` -/

private theorem sum_range_two_mul_alternating_eq (m : ℕ) :
    (∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j / (j + 1 : ℝ)) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, 1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hpow0 : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
    have hpow1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ, hpow0]
    rw [hpow0, hpow1]
    push_cast
    have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (m : ℝ) + 1 + 1) ≠ 0 := by positivity
    have h3 : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- Ordered partial-sum limit of the alternating harmonic series:
`∑_{j=0}^{N-1} (-1)^j / (j + 1) → ln 2` as `N → ∞`. -/
theorem tendsto_alternating_harmonic_atTop :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / (j + 1 : ℝ))
      atTop (𝓝 (Real.log 2)) := by
  have heven_half : Tendsto
      (fun m : ℕ ↦ (1 / 2 : ℝ) * ∑ k ∈ Finset.range m,
        1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)))
      atTop (𝓝 ((1 / 2 : ℝ) * (2 * Real.log 2))) :=
    Harmonic.hasSum_one_div_nat_add_one_mul_two_mul_add_one.tendsto_sum_nat.const_mul (1 / 2 : ℝ)
  have heven : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j / (j + 1 : ℝ))
      atTop (𝓝 (Real.log 2)) := by
    refine (heven_half.congr fun m ↦ (sum_range_two_mul_alternating_eq m).symm).trans ?_
    rw [show (1 / 2 : ℝ) * (2 * Real.log 2) = Real.log 2 by ring]
  have hdiv2 : Tendsto (fun N : ℕ ↦ N / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun a ha ↦ by omega⟩
  have hmain : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range (2 * (N / 2)), (-1 : ℝ) ^ j / (j + 1 : ℝ))
      atTop (𝓝 (Real.log 2)) :=
    heven.comp hdiv2
  have hdiff : Tendsto
      (fun N : ℕ ↦ (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / (j + 1 : ℝ)) -
        ∑ j ∈ Finset.range (2 * (N / 2)), (-1 : ℝ) ^ j / (j + 1 : ℝ))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun N ↦ ?_) ?_
    · rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
      · simp
      · have hq : 2 * ((2 * m + 1) / 2) = 2 * m := by omega
        rw [hq, Finset.sum_range_succ, add_sub_cancel_left]
        have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
        rw [hpow]
        positivity
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
      · simp
      · have hq : 2 * ((2 * m + 1) / 2) = 2 * m := by omega
        rw [hq, Finset.sum_range_succ, add_sub_cancel_left]
        have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
        rw [hpow]
        push_cast
        exact le_rfl
  simpa using hmain.add hdiff

/-- Ordered partial-sum limit starting at `k = 2`:
`∑_{k=2}^{N-1} (-1)^k / k → 1 - ln 2` as `N → ∞`. -/
theorem tendsto_sum_Ico_neg_one_pow_div :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Ico 2 N, (-1 : ℝ) ^ k / (k : ℝ))
      atTop (𝓝 (1 - Real.log 2)) := by
  have hsub : Tendsto (fun N : ℕ ↦ N - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun _ ha ↦ by omega⟩
  have hlim : Tendsto
      (fun N : ℕ ↦ 1 - ∑ j ∈ Finset.range (N - 1), (-1 : ℝ) ^ j / (j + 1 : ℝ))
      atTop (𝓝 (1 - Real.log 2)) :=
    (tendsto_alternating_harmonic_atTop.comp hsub).const_sub 1
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN1 : N - 1 = (N - 2) + 1 := by omega
  rw [hN1, Finset.sum_range_succ', pow_zero, Nat.cast_zero, zero_add, div_one]
  rw [Finset.sum_Ico_eq_sum_range]
  have hterm : ∑ j ∈ Finset.range (N - 2), (-1 : ℝ) ^ (j + 1) / ((j + 1 : ℕ) + 1 : ℝ) =
      - ∑ j ∈ Finset.range (N - 2), (-1 : ℝ) ^ (2 + j) / ((2 + j : ℕ) : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : (-1 : ℝ) ^ (2 + j) = - ((-1 : ℝ) ^ (j + 1)) := by
      rw [show 2 + j = (j + 1) + 1 by omega, pow_succ]
      ring
    rw [hpow]
    push_cast
    ring
  rw [hterm]
  ring

/-- Conditional partial-sum formula for `\ln C`:
`- ∑_{k=2}^{N-1} ((-1)^k / k) Re ζ(k) → \ln C` as `N → ∞`. -/
theorem tendsto_neg_sum_Ico_zeta :
    Tendsto (fun N : ℕ ↦
      - ∑ k ∈ Finset.Ico 2 N, (-1 : ℝ) ^ k / (k : ℝ) * (riemannZeta (k : ℂ)).re)
      atTop (𝓝 (Real.log asymptoticC)) := by
  have hsub2 : Tendsto (fun N : ℕ ↦ N - 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 2, fun _ ha ↦ by omega⟩
  have hdelta : Tendsto
      (fun N : ℕ ↦ - ∑ k ∈ Finset.range (N - 2),
        (-1 : ℝ) ^ k / (k + 2 : ℝ) * ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1))
      atTop (𝓝 (-deltaConst)) :=
    (summable_deltaConst_term.hasSum.tendsto_sum_nat.comp hsub2).neg
  have hcomb : Tendsto
      (fun N : ℕ ↦ (- ∑ k ∈ Finset.range (N - 2),
          (-1 : ℝ) ^ k / (k + 2 : ℝ) * ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1)) -
        ∑ k ∈ Finset.Ico 2 N, (-1 : ℝ) ^ k / (k : ℝ))
      atTop (𝓝 (-deltaConst - (1 - Real.log 2))) :=
    hdelta.sub tendsto_sum_Ico_neg_one_pow_div
  rw [show -deltaConst - (1 - Real.log 2) = Real.log asymptoticC by
    rw [log_asymptoticC]; ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hsplit : ∑ k ∈ Finset.Ico 2 N, (-1 : ℝ) ^ k / (k : ℝ) * (riemannZeta (k : ℂ)).re =
      (∑ k ∈ Finset.Ico 2 N, (-1 : ℝ) ^ k / (k : ℝ) * ((riemannZeta (k : ℂ)).re - 1)) +
        ∑ k ∈ Finset.Ico 2 N, (-1 : ℝ) ^ k / (k : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit]
  simp_rw [Finset.sum_Ico_eq_sum_range]
  have hshift :
      ∑ j ∈ Finset.range (N - 2),
          (-1 : ℝ) ^ (2 + j) / ((2 + j : ℕ) : ℝ) * ((riemannZeta ((2 + j : ℕ) : ℂ)).re - 1) =
        ∑ k ∈ Finset.range (N - 2),
          (-1 : ℝ) ^ k / (k + 2 : ℝ) * ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (-1 : ℝ) ^ (2 + k) = (-1 : ℝ) ^ k := by rw [pow_add]; norm_num
    rw [hpow, Nat.add_comm 2 k]
    push_cast
    rfl
  rw [hshift]
  ring

/-- Conditional partial-sum formula for `C`:
`\exp(- ∑_{k=2}^{N-1} ((-1)^k / k) Re ζ(k)) → C` as `N → ∞`. -/
theorem tendsto_exp_neg_sum_Ico_zeta :
    Tendsto (fun N : ℕ ↦
      Real.exp (- ∑ k ∈ Finset.Ico 2 N, (-1 : ℝ) ^ k / (k : ℝ) * (riemannZeta (k : ℂ)).re))
      atTop (𝓝 asymptoticC) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp tendsto_neg_sum_Ico_zeta
  simpa only [Function.comp_def, Real.exp_log asymptoticC_pos] using h

/-! ### Polylogarithm Tail Decomposition and Radial Limits `x → 1⁻` -/

/-- Higher-order polylogarithm tail `Li_{k+2}(y) - y = ∑_{n=0}^∞ y^{n+2} / (n + 2)^{k+2}`. -/
noncomputable def polylogTail (k : ℕ) (y : ℝ) : ℝ :=
  ∑' n : ℕ, y ^ (n + 2) / ((n + 2 : ℝ) ^ (k + 2))

/-- Definitional unfolding of `Papers.arxiv_1904_07808.polylogTail`. -/
theorem polylogTail_def (k : ℕ) (y : ℝ) :
    polylogTail k y = ∑' n : ℕ, y ^ (n + 2) / ((n + 2 : ℝ) ^ (k + 2)) :=
  rfl

/-- Vanishing `polylogTail k 0 = 0`. -/
@[simp, grind =]
theorem polylogTail_zero (k : ℕ) : polylogTail k 0 = 0 := by
  simp [polylogTail_def]

/-- Summability of the defining series of `polylogTail k y` for all `|y| ≤ 1`. -/
theorem summable_polylogTail_term (k : ℕ) {y : ℝ} (hy : |y| ≤ 1) :
    Summable fun n : ℕ ↦ y ^ (n + 2) / ((n + 2 : ℝ) ^ (k + 2)) := by
  have hdom : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ (k + 2) :=
    (hasSum_riemannZeta_re_sub_one (k := k + 2) (by omega)).summable
  refine hdom.of_norm_bounded fun n ↦ ?_
  have hn_pos : (0 : ℝ) ≤ (n + 2 : ℝ) ^ (k + 2) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hn_pos]
  have hpow : |y| ^ (n + 2) ≤ 1 := pow_le_one₀ (abs_nonneg y) hy
  exact div_le_div_of_nonneg_right hpow hn_pos

/-- `HasSum` representation of `polylogTail k y` on `|y| ≤ 1`. -/
theorem hasSum_polylogTail (k : ℕ) {y : ℝ} (hy : |y| ≤ 1) :
    HasSum (fun n : ℕ ↦ y ^ (n + 2) / ((n + 2 : ℝ) ^ (k + 2))) (polylogTail k y) :=
  (summable_polylogTail_term k hy).hasSum

/-- Uniform bound `|polylogTail k y| ≤ Re ζ(k + 2) - 1` on `|y| ≤ 1`. -/
theorem abs_polylogTail_le (k : ℕ) {y : ℝ} (hy : |y| ≤ 1) :
    |polylogTail k y| ≤ (riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1 := by
  have hsum_y := summable_polylogTail_term k hy
  have hdom := hasSum_riemannZeta_re_sub_one (k := k + 2) (by omega)
  have hnorm_sum : Summable fun n : ℕ ↦ ‖y ^ (n + 2) / ((n + 2 : ℝ) ^ (k + 2))‖ := by
    refine hdom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hn_pos : (0 : ℝ) ≤ (n + 2 : ℝ) ^ (k + 2) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hn_pos]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg y) hy) hn_pos
  have htsum_norm : ‖polylogTail k y‖ ≤
      ∑' n : ℕ, ‖y ^ (n + 2) / ((n + 2 : ℝ) ^ (k + 2))‖ :=
    norm_tsum_le_tsum_norm hnorm_sum
  have htsum_le : (∑' n : ℕ, ‖y ^ (n + 2) / ((n + 2 : ℝ) ^ (k + 2))‖) ≤
      ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ (k + 2) := by
    refine hnorm_sum.tsum_le_tsum (fun n ↦ ?_) hdom.summable
    have hn_pos : (0 : ℝ) ≤ (n + 2 : ℝ) ^ (k + 2) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hn_pos]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg y) hy) hn_pos
  rw [← Real.norm_eq_abs]
  exact htsum_norm.trans (htsum_le.trans_eq hdom.tsum_eq)

/-- Evaluation `polylogTail k 1 = Re ζ(k + 2) - 1`. -/
theorem polylogTail_one (k : ℕ) :
    polylogTail k 1 = (riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1 := by
  have hs := hasSum_riemannZeta_re_sub_one (k := k + 2) (by omega)
  have hs' : HasSum (fun n : ℕ ↦ (1 : ℝ) ^ (n + 2) / ((n + 2 : ℝ) ^ (k + 2)))
      ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) := by
    simpa only [one_pow] using hs
  exact (hasSum_polylogTail k (by norm_num)).unique hs'

/-- Splitting `Li_{k+2}(y) = y + polylogTail k y` on `|y| < 1`. -/
theorem realPolylog_add_two_eq_add_polylogTail (k : ℕ) {y : ℝ} (hy : |y| < 1) :
    realPolylog (k + 2) y = y + polylogTail k y := by
  rw [realPolylog_def, (summable_realPolylog_term (k + 2) hy).tsum_eq_zero_add, polylogTail_def]
  simp only [Nat.cast_zero, zero_add, pow_one, one_pow, div_one]
  congr 1
  exact tsum_congr fun n ↦ by push_cast; ring_nf

/-- Remainder series `∑_{k=0}^∞ ((-1)^{k+1} / (k + 2)) polylogTail k (x^{k+2})` for
`\ln(1 - x) + \ln R(x) - (\ln(1 + x) - x)`. -/
noncomputable def polylogTailSum (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) / (k + 2 : ℝ) * polylogTail k (x ^ (k + 2))

/-- Definitional unfolding of `Papers.arxiv_1904_07808.polylogTailSum`. -/
theorem polylogTailSum_def (x : ℝ) :
    polylogTailSum x =
      ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) / (k + 2 : ℝ) * polylogTail k (x ^ (k + 2)) :=
  rfl

/-- Vanishing `polylogTailSum 0 = 0`. -/
@[simp, grind =]
theorem polylogTailSum_zero : polylogTailSum 0 = 0 := by
  simp [polylogTailSum_def]

/-- Absolute summability of the terms of `polylogTailSum x` for all `|x| ≤ 1`. -/
theorem summable_norm_polylogTailSum_term {x : ℝ} (hx : |x| ≤ 1) :
    Summable fun k : ℕ ↦ ‖(-1 : ℝ) ^ (k + 1) / (k + 2 : ℝ) * polylogTail k (x ^ (k + 2))‖ := by
  refine summable_norm_deltaConst_term.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hk_pos : (0 : ℝ) ≤ (k + 2 : ℝ) := by positivity
  have hneg1 : |(-1 : ℝ)| = 1 := by norm_num
  have hpow_le : |x ^ (k + 2)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg x) hx
  have hz_pos : 0 ≤ (riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1 :=
    (riemannZeta_nat_re_sub_one_pos (by omega)).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div,
    abs_pow, abs_pow, hneg1, one_pow, one_pow, abs_of_nonneg hk_pos, abs_of_nonneg hz_pos]
  exact mul_le_mul_of_nonneg_left (abs_polylogTail_le k hpow_le) (by positivity)

/-- Summability of the defining series of `polylogTailSum x` for all `|x| ≤ 1`. -/
theorem summable_polylogTailSum_term {x : ℝ} (hx : |x| ≤ 1) :
    Summable fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) / (k + 2 : ℝ) * polylogTail k (x ^ (k + 2)) :=
  (summable_norm_polylogTailSum_term hx).of_norm

/-- Evaluation `polylogTailSum 1 = -Δ`. -/
theorem polylogTailSum_one : polylogTailSum 1 = -deltaConst := by
  rw [polylogTailSum_def, deltaConst_def, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  rw [one_pow, polylogTail_one, pow_succ (-1 : ℝ) k]
  ring

private theorem hasSum_log_one_add_sub {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) / (k + 2 : ℝ) * x ^ (k + 2))
      (Real.log (1 + x) - x) := by
  have hx' : |-x| < 1 := by simpa using hx
  have h0 := Real.hasSum_pow_div_log_of_abs_lt_one hx'
  have h1 := (hasSum_nat_add_iff' 1).mpr h0
  have hneg := h1.mul_left (-1 : ℝ)
  have hrew : (fun k : ℕ ↦ -1 * ((-x) ^ (k + 1 + 1) / ((k + 1 : ℕ) + 1 : ℝ))) =
      fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) / (k + 2 : ℝ) * x ^ (k + 2) := by
    ext k
    rw [show k + 1 + 1 = k + 2 by omega, neg_eq_neg_one_mul x, mul_pow, pow_succ (-1 : ℝ) (k + 1)]
    push_cast
    ring
  have hrhs : -1 * (-Real.log (1 - -x) - ∑ i ∈ Finset.range 1, (-x) ^ (i + 1) / (i + 1 : ℝ)) =
      Real.log (1 + x) - x := by
    simp only [Finset.sum_range_one, zero_add, Nat.cast_zero, pow_one, div_one]
    ring_nf
  rwa [hrew, hrhs] at hneg

/-- Exact logarithmic identity on `|x| < 1`:
`\ln(1 - x) + \ln R(x) = (\ln(1 + x) - x) + \mathrm{polylogTailSum}(x)`. -/
theorem log_one_sub_add_log_RReal {x : ℝ} (hx : |x| < 1) :
    Real.log (1 - x) + Real.log (RReal x) = (Real.log (1 + x) - x) + polylogTailSum x := by
  have hlogR := log_RReal_eq_tsum_realPolylog hx
  have hsum := summable_log_RReal_realPolylog hx
  rw [hsum.tsum_eq_zero_add] at hlogR
  have hm0 : (-1 : ℝ) ^ 0 / ((0 : ℕ) + 1 : ℝ) * realPolylog (0 + 1) (x ^ (0 + 1)) =
      -Real.log (1 - x) := by
    simp [realPolylog_one_eq hx]
  rw [hm0] at hlogR
  have hsplit_term : ∀ k : ℕ,
      (-1 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) + 1 : ℝ) * realPolylog (k + 1 + 1) (x ^ (k + 1 + 1)) =
        (-1 : ℝ) ^ (k + 1) / (k + 2 : ℝ) * x ^ (k + 2) +
          (-1 : ℝ) ^ (k + 1) / (k + 2 : ℝ) * polylogTail k (x ^ (k + 2)) := by
    intro k
    have hpow_lt : |x ^ (k + 2)| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg x) hx (by omega)
    have hli := realPolylog_add_two_eq_add_polylogTail k hpow_lt
    rw [show k + 1 + 1 = k + 2 by omega, hli]
    push_cast
    ring
  simp_rw [hsplit_term] at hlogR
  have hs1 := (hasSum_log_one_add_sub hx).summable
  have hs2 := summable_polylogTailSum_term hx.le
  rw [hs1.tsum_add hs2, (hasSum_log_one_add_sub hx).tsum_eq, ← polylogTailSum_def] at hlogR
  linarith

/-- Exact factorization of `(1 - x) R(x)` on `|x| < 1`:
`(1 - x) R(x) = (1 + x) \exp(-x) \exp(\mathrm{polylogTailSum}(x))`. -/
theorem one_sub_mul_RReal_eq {x : ℝ} (hx : |x| < 1) :
    (1 - x) * RReal x = (1 + x) * Real.exp (-x) * Real.exp (polylogTailSum x) := by
  have hx_lt := abs_lt.mp hx
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have hR : 0 < RReal x := RReal_pos hx
  have h := congrArg Real.exp (log_one_sub_add_log_RReal hx)
  rw [Real.exp_add, Real.exp_log h1mx, Real.exp_log hR, Real.exp_add, Real.exp_sub,
    Real.exp_log h1px] at h
  simpa only [Real.exp_neg, div_eq_mul_inv, mul_assoc] using h

/-- Termwise radial limit `polylogTail k (x^{k+2}) → Re ζ(k + 2) - 1` as `x → 1⁻`. -/
theorem tendsto_polylogTail_nhdsWithin_lt (k : ℕ) :
    Tendsto (fun x : ℝ ↦ polylogTail k (x ^ (k + 2))) (𝓝[<] 1)
      (𝓝 ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1)) := by
  have hdom := hasSum_riemannZeta_re_sub_one (k := k + 2) (by omega)
  rw [← hdom.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence hdom.summable (fun n ↦ ?_) ?_
  · have hcont : Continuous fun x : ℝ ↦ (x ^ (k + 2)) ^ (n + 2) / ((n + 2 : ℝ) ^ (k + 2)) := by
      fun_prop
    have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio 1) (hcont.tendsto 1)
    simpa only [one_pow, one_div] using ht
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx n
    have hn_pos : (0 : ℝ) ≤ (n + 2 : ℝ) ^ (k + 2) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow, abs_of_nonneg hn_pos]
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩
    have hpow : (|x| ^ (k + 2)) ^ (n + 2) ≤ 1 :=
      pow_le_one₀ (by positivity) (pow_le_one₀ (abs_nonneg x) hx_abs)
    simpa only [one_div] using div_le_div_of_nonneg_right hpow hn_pos

/-- Radial limit `polylogTailSum x → -Δ` as `x → 1⁻`. -/
theorem tendsto_polylogTailSum_nhdsWithin_lt :
    Tendsto polylogTailSum (𝓝[<] 1) (𝓝 (-deltaConst)) := by
  rw [← polylogTailSum_one, polylogTailSum_def]
  simp only [one_pow, polylogTail_one]
  refine tendsto_tsum_of_dominated_convergence summable_norm_deltaConst_term (fun k ↦ ?_) ?_
  · simpa only [one_pow] using
      (tendsto_polylogTail_nhdsWithin_lt k).const_mul ((-1 : ℝ) ^ (k + 1) / (k + 2 : ℝ))
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx k
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩
    have hpow_abs : |x ^ (k + 2)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg x) hx_abs
    have hk_pos : (0 : ℝ) ≤ (k + 2 : ℝ) := by positivity
    have hneg1 : |(-1 : ℝ)| = 1 := by norm_num
    have hz_pos : 0 ≤ (riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1 :=
      (riemannZeta_nat_re_sub_one_pos (by omega)).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div,
      abs_pow, abs_pow, hneg1, one_pow, one_pow, abs_of_nonneg hk_pos, abs_of_nonneg hz_pos]
    exact mul_le_mul_of_nonneg_left (abs_polylogTail_le k hpow_abs) (by positivity)

/-- Logarithmic radial limit: `\ln(1 - x) + \ln R(x) → \ln C` as `x → 1⁻`. -/
theorem tendsto_log_one_sub_add_log_RReal :
    Tendsto (fun x : ℝ ↦ Real.log (1 - x) + Real.log (RReal x)) (𝓝[<] 1)
      (𝓝 (Real.log asymptoticC)) := by
  have hlog2 : Tendsto (fun x : ℝ ↦ Real.log (1 + x) - x) (𝓝[<] 1) (𝓝 (Real.log 2 - 1)) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.log (1 + x) - x) 1 :=
      ((Real.continuousAt_log (by norm_num)).comp
        (continuous_const.add continuous_id).continuousAt).sub continuousAt_id
    simpa [one_add_one_eq_two] using
      tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio 1) hcont.tendsto
  have hsum : Tendsto (fun x : ℝ ↦ (Real.log (1 + x) - x) + polylogTailSum x) (𝓝[<] 1)
      (𝓝 (Real.log asymptoticC)) := by
    have h := hlog2.add tendsto_polylogTailSum_nhdsWithin_lt
    rwa [show Real.log 2 - 1 + -deltaConst = Real.log asymptoticC by
      rw [log_asymptoticC]; ring] at h
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  exact (log_one_sub_add_log_RReal hx_abs).symm

/-- Radial limit: `(1 - x) R(x) → C` as `x → 1⁻`. -/
theorem tendsto_one_sub_mul_RReal :
    Tendsto (fun x : ℝ ↦ (1 - x) * RReal x) (𝓝[<] 1) (𝓝 asymptoticC) := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 + x) * Real.exp (-x)) (𝓝[<] 1) (𝓝 (2 * Real.exp (-1))) := by
    have hcont : Continuous (fun x : ℝ ↦ (1 + x) * Real.exp (-x)) := by fun_prop
    simpa [one_add_one_eq_two] using
      tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio 1) (hcont.tendsto 1)
  have h2 : Tendsto (fun x : ℝ ↦ Real.exp (polylogTailSum x)) (𝓝[<] 1)
      (𝓝 (Real.exp (-deltaConst))) :=
    Real.continuous_exp.continuousAt.tendsto.comp tendsto_polylogTailSum_nhdsWithin_lt
  have hprod : Tendsto (fun x : ℝ ↦ (1 + x) * Real.exp (-x) * Real.exp (polylogTailSum x))
      (𝓝[<] 1) (𝓝 asymptoticC) := by
    have h := h1.mul h2
    rwa [show 2 * Real.exp (-1) * Real.exp (-deltaConst) = asymptoticC by
      rw [asymptoticC_def, Real.exp_neg, Real.exp_neg, Real.exp_add]
      ring] at h
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  exact (one_sub_mul_RReal_eq hx_abs).symm

/-- Asymptotic form: `R(x) / (C / (1 - x)) → 1` as `x → 1⁻`. -/
theorem tendsto_RReal_div_asymptoticC :
    Tendsto (fun x : ℝ ↦ RReal x / (asymptoticC / (1 - x))) (𝓝[<] 1) (𝓝 1) := by
  have hdiv : Tendsto (fun x : ℝ ↦ ((1 - x) * RReal x) / asymptoticC) (𝓝[<] 1)
      (𝓝 (asymptoticC / asymptoticC)) :=
    tendsto_one_sub_mul_RReal.div_const asymptoticC
  rw [div_self asymptoticC_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
  have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr hx.ne'
  field_simp [h1mx, asymptoticC_pos.ne']

end Papers.arxiv_1904_07808

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashantkumar Patel, "Some Approximation
   Properties of New Families of Positive Linear Operators", arXiv:1904.08635v1,
   https://arxiv.org/abs/1904.08635v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_08635.OperatorAndMoments

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Central Moment Upper Bounds and Fourth-Moment Asymptotics

Proves the second-order central moment upper bound (Lemma 4), the fourth-order central moment
upper bound and `n²`-rescaled asymptotic limit (Lemma 5), and compiling counterexamples for the
two display discrepancies in Lemma 4 and Lemma 5 from Sections 3 and 4.4 of Prashantkumar Patel,
*Some Approximation Properties of New Families of Positive Linear Operators* (`arXiv:1904.08635v1`,
*FILOMAT*).

## Main declarations
- `Papers.arxiv_1904_08635.patelOpEval_central_two_le_sharp`,
  `Papers.arxiv_1904_08635.patelOpEval_central_two_le`,
  `Papers.arxiv_1904_08635.lemma4_sqrt_counterexample` (Lemma 4).
- `Papers.arxiv_1904_08635.patelOpEval_central_fourth_le`,
  `Papers.arxiv_1904_08635.tendsto_sq_mul_patelOpEval_central_fourth`,
  `Papers.arxiv_1904_08635.lemma5_n4_counterexample` (Lemma 5).

## Source correspondence
- `Family_of_New_Positive_Linear_Operators_for_arxis.tex`:
  Lemma 4 (Section 3) and Lemma 5 (Section 4.4).

## Formalization notes
- In Lemma 4, the display inequality writes `φ(x) + 1/n` where `φ²(x) = x(1 + x)` instead of
  `φ²(x) + 1/n` (derived in the proof and used in Theorem 2); formalized via
  `patelOpEval_central_two_le` alongside `lemma4_sqrt_counterexample`.
- In Lemma 5, the display inequality writes `267 (x + x² + x³ + x⁴) / (n⁴ (1 - β)⁸)`, omitting
  the `1, n, n², n³` denominators and the constant term `105 / (n⁴ (1 - β)⁸)` from the proof;
  formalized via `patelOpEval_central_fourth_le` alongside `lemma5_n4_counterexample`.
- See `README.md` (`## Formalization Notes`, Notes 1–2) for full details.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_1904_08635

/-- **Lemma 4 (sharp intermediate form from the proof)**:
`P_n^{[β]}((t - x)², x) ≤ (1 + (2 + n) β²) / (n (1 - β)⁴) * (x (1 + x) + 1 / n)`. -/
theorem patelOpEval_central_two_le_sharp {β x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : 0 ≤ x)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    patelOpEval β n (fun t ↦ (t - x) ^ 2) x ≤
      (1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) * (x * (1 + x) + 1 / (n : ℝ)) := by
  rw [patelOpEval_central_two hn hx hβ0 hβ1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1β_le1 : 1 - β ≤ 1 := by linarith
  have hpow43 : (1 - β) ^ 4 ≤ (1 - β) ^ 3 := by
    calc
      (1 - β) ^ 4 = (1 - β) ^ 3 * (1 - β) := pow_succ _ 3
      _ ≤ (1 - β) ^ 3 * 1 := mul_le_mul_of_nonneg_left h1β_le1 (by positivity)
      _ = (1 - β) ^ 3 := mul_one _
  have hinv43 : ((1 - β) ^ 3)⁻¹ ≤ ((1 - β) ^ 4)⁻¹ :=
    inv_anti₀ (by positivity) hpow43
  have hcoeff1 :
      x ^ 2 * β ^ 2 / (1 - β) ^ 2 + x * (1 + 2 * β ^ 2) / ((n : ℝ) * (1 - β) ^ 3) ≤
        (x * (1 + x)) * ((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 3)) := by
    have hnum_le :
        x ^ 2 * β ^ 2 * (n : ℝ) * (1 - β) + x * (1 + 2 * β ^ 2) ≤
          x * (1 + x) * (1 + (2 + (n : ℝ)) * β ^ 2) := by
      have hxx : x ≤ x * (1 + x) := by nlinarith
      have hx2 : x ^ 2 ≤ x * (1 + x) := by nlinarith
      have h1 : x ^ 2 * β ^ 2 * (n : ℝ) * (1 - β) ≤ x * (1 + x) * (β ^ 2 * (n : ℝ) * (1 - β)) := by
        have hfac : 0 ≤ β ^ 2 * (n : ℝ) * (1 - β) := by positivity
        calc
          x ^ 2 * β ^ 2 * (n : ℝ) * (1 - β) = x ^ 2 * (β ^ 2 * (n : ℝ) * (1 - β)) := by ring
          _ ≤ (x * (1 + x)) * (β ^ 2 * (n : ℝ) * (1 - β)) :=
              mul_le_mul_of_nonneg_right hx2 hfac
      have h2 : x * (1 + 2 * β ^ 2) ≤ x * (1 + x) * (1 + 2 * β ^ 2) :=
        mul_le_mul_of_nonneg_right hxx (by positivity)
      have hβ3 : 0 ≤ x * (1 + x) * ((n : ℝ) * β ^ 3) := by positivity
      linarith [show x * (1 + x) * (1 + (2 + (n : ℝ)) * β ^ 2) =
        x * (1 + x) * (β ^ 2 * (n : ℝ) * (1 - β)) + x * (1 + x) * (1 + 2 * β ^ 2) +
          x * (1 + x) * ((n : ℝ) * β ^ 3) by ring]
    calc
      x ^ 2 * β ^ 2 / (1 - β) ^ 2 + x * (1 + 2 * β ^ 2) / ((n : ℝ) * (1 - β) ^ 3)
        = (x ^ 2 * β ^ 2 * (n : ℝ) * (1 - β) + x * (1 + 2 * β ^ 2)) / ((n : ℝ) * (1 - β) ^ 3) := by
            field_simp [hn_pos.ne', h1β.ne']
      _ ≤ (x * (1 + x) * (1 + (2 + (n : ℝ)) * β ^ 2)) / ((n : ℝ) * (1 - β) ^ 3) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = (x * (1 + x)) * ((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 3)) := by ring
  have hterm1 :
      (x * (1 + x)) * ((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 3)) ≤
        (x * (1 + x)) * ((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_inv, mul_inv]
    exact mul_le_mul_of_nonneg_left hinv43 (inv_nonneg.mpr hn_pos.le)
  have hterm2 :
      β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4) ≤
        ((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4)) * (1 / (n : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnum : β * (1 + 2 * β) ≤ 1 + (2 + (n : ℝ)) * β ^ 2 := by nlinarith [sq_nonneg (1 - β)]
    calc
      β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4)
        ≤ (1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) ^ 2 * (1 - β) ^ 4) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4)) * (1 / (n : ℝ)) := by
          field_simp [hn_pos.ne', h1β.ne']
  calc
    x ^ 2 * β ^ 2 / (1 - β) ^ 2 + x * (1 + 2 * β ^ 2) / ((n : ℝ) * (1 - β) ^ 3) +
        β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4)
      ≤ (x * (1 + x)) * ((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4)) +
          ((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4)) * (1 / (n : ℝ)) :=
        add_le_add (hcoeff1.trans hterm1) hterm2
    _ = (1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) * (x * (1 + x) + 1 / (n : ℝ)) := by
        ring

/-- **Lemma 4 (repaired with `φ²(x) = x(1 + x)`)**:
`P_n^{[β]}((t - x)², x) ≤ (3 + n) / (n (1 - β)⁴) * (x (1 + x) + 1 / n)`. -/
theorem patelOpEval_central_two_le {β x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    patelOpEval β n (fun t ↦ (t - x) ^ 2) x ≤
      (3 + (n : ℝ)) / ((n : ℝ) * (1 - β) ^ 4) * (x * (1 + x) + 1 / (n : ℝ)) := by
  refine (patelOpEval_central_two_le_sharp hn hx hβ0 hβ1).trans ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hβsq : β ^ 2 ≤ 1 := by nlinarith
  have hnum : 1 + (2 + (n : ℝ)) * β ^ 2 ≤ 3 + (n : ℝ) := by nlinarith
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hnum (by positivity)) (by positivity)

/-- Counterexample showing the literal display `φ(x) + 1/n` (with `φ(x) = √(x(1+x))`) in
Lemma 4 fails at `n = 2`, `β = 1/2`, `x = 100`. -/
theorem lemma4_sqrt_counterexample :
    ¬ (patelOpEval (1 / 2) 2 (fun t ↦ (t - 100) ^ 2) 100 ≤
      (3 + 2) / (2 * (1 - 1 / 2) ^ 4) * (Real.sqrt (100 * (1 + 100)) + 1 / 2)) := by
  rw [patelOpEval_central_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hsqrt : Real.sqrt (100 * (1 + 100)) < 101 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  norm_num at *
  linarith

/-- **Lemma 5 (repaired from its proof)**:
`P_n^{[β]}((t - x)⁴, x) ≤
  x⁴/(1-β)⁴ + 10 x³/(n(1-β)⁵) + 45 x²/(n²(1-β)⁶) + 105 x/(n³(1-β)⁷) + 105/(n⁴(1-β)⁸)`. -/
theorem patelOpEval_central_fourth_le {β x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : 0 ≤ x)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    patelOpEval β n (fun t ↦ (t - x) ^ 4) x ≤
      x ^ 4 / (1 - β) ^ 4 + 10 * x ^ 3 / ((n : ℝ) * (1 - β) ^ 5) +
        45 * x ^ 2 / ((n : ℝ) ^ 2 * (1 - β) ^ 6) + 105 * x / ((n : ℝ) ^ 3 * (1 - β) ^ 7) +
        105 / ((n : ℝ) ^ 4 * (1 - β) ^ 8) := by
  rw [patelOpEval_central_fourth hn hx hβ0 hβ1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hβ_le : β ≤ 1 := hβ1.le
  have hβ2 : β ^ 2 ≤ 1 := by nlinarith
  have hβ3 : β ^ 3 ≤ 1 := by nlinarith
  have hβ4 : β ^ 4 ≤ 1 := by nlinarith
  have ht4 : x ^ 4 * β ^ 4 / (1 - β) ^ 4 ≤ x ^ 4 / (1 - β) ^ 4 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [pow_nonneg hx 4]
  have ht3 : 2 * x ^ 3 * β ^ 2 * (3 + 2 * β ^ 2) / ((n : ℝ) * (1 - β) ^ 5) ≤
      10 * x ^ 3 / ((n : ℝ) * (1 - β) ^ 5) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [pow_nonneg hx 3]
  have ht2 : x ^ 2 * (3 + 4 * β + 20 * β ^ 2 + 6 * β ^ 3 + 12 * β ^ 4) /
      ((n : ℝ) ^ 2 * (1 - β) ^ 6) ≤ 45 * x ^ 2 / ((n : ℝ) ^ 2 * (1 - β) ^ 6) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [sq_nonneg x]
  have ht1 : x * (1 + 18 * β + 30 * β ^ 2 + 32 * β ^ 3 + 24 * β ^ 4) /
      ((n : ℝ) ^ 3 * (1 - β) ^ 7) ≤ 105 * x / ((n : ℝ) ^ 3 * (1 - β) ^ 7) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  have ht0 : β * (1 + 22 * β + 58 * β ^ 2 + 24 * β ^ 3) /
      ((n : ℝ) ^ 4 * (1 - β) ^ 8) ≤ 105 / ((n : ℝ) ^ 4 * (1 - β) ^ 8) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  linarith

/-- Fourth-moment asymptotic formula from Section 4.4
(`lim_{n → ∞} n² P_n^{[β_n]}((t-x)⁴, x) = 3 x²`) when `n * β_n → 0`. -/
theorem tendsto_sq_mul_patelOpEval_central_fourth {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n)
    (hβ1 : ∀ n, β n < 1) (hnβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 0))
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * patelOpEval (β n) n (fun t ↦ (t - x) ^ 4) x)
      atTop (𝓝 (3 * x ^ 2)) := by
  have hβ_lim : Tendsto β atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hprod := hnβ.mul hinv
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have h1β_lim : Tendsto (fun n : ℕ ↦ 1 - β n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hβ_lim
  have hinv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht0 : Tendsto (fun n : ℕ ↦
      x ^ 4 * ((n : ℝ) * β n) ^ 2 * (β n) ^ 2 / (1 - β n) ^ 4) atTop (𝓝 0) := by
    have h := (((hnβ.pow 2).const_mul (x ^ 4)).mul (hβ_lim.pow 2)).div
      (h1β_lim.pow 4) (by norm_num)
    norm_num at h
    exact h.congr fun _ ↦ rfl
  have ht1 : Tendsto (fun n : ℕ ↦
      2 * x ^ 3 * ((n : ℝ) * β n) * β n * (3 + 2 * (β n) ^ 2) / (1 - β n) ^ 5) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun n : ℕ ↦ 3 + 2 * (β n) ^ 2) atTop (𝓝 3) := by
      simpa using tendsto_const_nhds.add ((hβ_lim.pow 2).const_mul 2)
    have h := ((((hnβ.const_mul (2 * x ^ 3)).mul hβ_lim).mul hpoly)).div
      (h1β_lim.pow 5) (by norm_num)
    norm_num at h
    exact h.congr fun _ ↦ rfl
  have ht2 : Tendsto (fun n : ℕ ↦
      x ^ 2 * (3 + 4 * β n + 20 * (β n) ^ 2 + 6 * (β n) ^ 3 + 12 * (β n) ^ 4) / (1 - β n) ^ 6)
      atTop (𝓝 (3 * x ^ 2)) := by
    have hpoly : Tendsto (fun n : ℕ ↦
        3 + 4 * β n + 20 * (β n) ^ 2 + 6 * (β n) ^ 3 + 12 * (β n) ^ 4) atTop (𝓝 3) := by
      have p1 := (tendsto_const_nhds (x := (3 : ℝ))).add (hβ_lim.const_mul 4)
      have p2 := p1.add ((hβ_lim.pow 2).const_mul 20)
      have p3 := p2.add ((hβ_lim.pow 3).const_mul 6)
      have p4 := p3.add ((hβ_lim.pow 4).const_mul 12)
      simpa using p4
    have h := (hpoly.const_mul (x ^ 2)).div (h1β_lim.pow 6) (by norm_num)
    norm_num at h
    rw [mul_comm] at h
    exact h.congr fun _ ↦ rfl
  have ht3 : Tendsto (fun n : ℕ ↦
      x * ((n : ℝ))⁻¹ * (1 + 18 * β n + 30 * (β n) ^ 2 + 32 * (β n) ^ 3 + 24 * (β n) ^ 4) /
        (1 - β n) ^ 7) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun n : ℕ ↦
        1 + 18 * β n + 30 * (β n) ^ 2 + 32 * (β n) ^ 3 + 24 * (β n) ^ 4) atTop (𝓝 1) := by
      have p1 := (tendsto_const_nhds (x := (1 : ℝ))).add (hβ_lim.const_mul 18)
      have p2 := p1.add ((hβ_lim.pow 2).const_mul 30)
      have p3 := p2.add ((hβ_lim.pow 3).const_mul 32)
      have p4 := p3.add ((hβ_lim.pow 4).const_mul 24)
      simpa using p4
    have h := ((hinv_lim.const_mul x).mul hpoly).div (h1β_lim.pow 7) (by norm_num)
    norm_num at h
    exact h.congr fun _ ↦ rfl
  have ht4 : Tendsto (fun n : ℕ ↦
      ((n : ℝ))⁻¹ ^ 2 * β n * (1 + 22 * β n + 58 * β n ^ 2 + 24 * β n ^ 3) /
        (1 - β n) ^ 8) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun n : ℕ ↦
        1 + 22 * β n + 58 * β n ^ 2 + 24 * β n ^ 3) atTop (𝓝 1) := by
      have p1 := (tendsto_const_nhds (x := (1 : ℝ))).add (hβ_lim.const_mul 22)
      have p2 := p1.add ((hβ_lim.pow 2).const_mul 58)
      have p3 := p2.add ((hβ_lim.pow 3).const_mul 24)
      simpa using p3
    have h := (((hinv_lim.pow 2).mul hβ_lim).mul hpoly).div (h1β_lim.pow 8) (by norm_num)
    norm_num at h
    exact h.congr fun _ ↦ by simp [inv_pow]
  have hsum := (((ht0.add ht1).add ht2).add ht3).add ht4
  rw [zero_add, zero_add, add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1β_ne : 1 - β n ≠ 0 := sub_ne_zero.mpr (hβ1 n).ne'
  rw [patelOpEval_central_fourth hn hx (hβ0 n) (hβ1 n)]
  field_simp [hn_ne, h1β_ne]

/-- Counterexample showing the literal display `267 (x + x² + x³ + x⁴) / (n⁴ (1 - β)⁸)` in
Lemma 5 fails at `n = 1`, `β = 1/2`, `x = 0`. -/
theorem lemma5_n4_counterexample :
    ¬ (patelOpEval (1 / 2) 1 (fun t ↦ (t - 0) ^ 4) 0 ≤
      267 * (0 + 0 ^ 2 + 0 ^ 3 + 0 ^ 4) / (1 ^ 4 * (1 - 1 / 2) ^ 8)) := by
  rw [patelOpEval_central_fourth (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Papers.arxiv_1904_08635

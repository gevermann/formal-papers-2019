module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashantkumar Patel, "Some Approximation
   Properties of New Families of Positive Linear Operators", arXiv:1904.08635v1,
   https://arxiv.org/abs/1904.08635v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_08635.AbelClosedForms

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sharp Lagrange-Inversion Domain and Divergence Counterexamples for `S(r, α, β)`

Addresses the parameter-domain discrepancy in Sections 1–2 of Prashantkumar Patel,
*Some Approximation Properties of New Families of Positive Linear Operators* (`arXiv:1904.08635v1`,
*FILOMAT*), where Eqs. `(1.5)`–`(1.6)`, Lemma 1, and Eqs. `(2.3)`–`(2.6)` (`S(1, α, β)` through
`S(4, α, β)`) state `|β| < 1`, whereas substituting `z = 1` into Lagrange's inversion series
Eq. `(1.2)` with `u = z e^{-β z}` requires `|β| e^{1 - β} < 1` (i.e., `β ∈ (-W(1 / e), 1)`,
`-W(1 / e) ≈ -0.27846`).

## Main declarations
- `Papers.arxiv_1904_08635.tendsto_abs_abelTerm_neg_half_atTop`,
  `Papers.arxiv_1904_08635.not_summable_abelPowerSum_neg_half`,
  `Papers.arxiv_1904_08635.not_summable_patelWeight_neg_half`,
  `Papers.arxiv_1904_08635.abel_eq4_neg_half_counterexample`,
  `Papers.arxiv_1904_08635.abelPowerSum_one_neg_half_counterexample`: formal counterexamples at
  `α = 1 > 0` and `β = -1 / 2` (`|β| = 1 / 2 < 1`) proving divergence of the defining series of
  `S(r, 1, -1 / 2)` for every `r : ℕ` and of `patelWeight (-1 / 2) 1`.
- `Papers.arxiv_1904_08635.summable_abelPowerSum_of_abs_mul_exp_lt_one`,
  `Papers.arxiv_1904_08635.summable_patelWeight_of_abs_mul_exp_lt_one`: absolute summability on
  the sharp Lagrange-inversion domain `|β| * Real.exp (1 - β) < 1`.
- `Papers.arxiv_1904_08635.abelPowerSum_step_of_abs_mul_exp_lt_one`,
  `Papers.arxiv_1904_08635.abelPowerSum_zero_eq_inv_one_sub_of_abs_mul_exp_lt_one`,
  `Papers.arxiv_1904_08635.tsum_patelWeight_eq_one_of_abs_mul_exp_lt_one`,
  `Papers.arxiv_1904_08635.abelPowerSum_eq_tsum_of_abs_mul_exp_lt_one`,
  `Papers.arxiv_1904_08635.abelPowerSum_one_of_abs_mul_exp_lt_one`..
  `Papers.arxiv_1904_08635.abelPowerSum_four_of_abs_mul_exp_lt_one`: sharp repaired identities
  on `|β| < 1` and `|β| * Real.exp (1 - β) < 1` (covering negative parameters such as `β = -1 / 5`,
  witnessed by `Papers.arxiv_1904_08635.neg_fifth_sharp_domain_witness`).

## Source correspondence
- `Family_of_New_Positive_Linear_Operators_for_arxis.tex`:
  Equations `(1.5)`–`(1.6)`, Lemma 1, and Eqs. `(2.3)`–`(2.6)` (`S(1)`–`S(4)`).

## Formalization notes
- Equations `(1.5)`–`(1.6)`, Lemma 1, and Eqs. `(2.3)`–`(2.6)` state `|β| < 1`, which fails
  whenever `-1 < β ≤ -W(1 / e)` because `|β| e^{1 - β} ≥ 1`; see `README.md`
  (`## Formalization Notes`, Note 5).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_1904_08635

/-! ### Counterexample at `β = -1 / 2`, `α = 1` (`|β| < 1`, `|β| e^{1 - β} > 1`) -/

private noncomputable def negHalfAbsTerm (r k : ℕ) : ℝ :=
  |((1 + (-1 / 2 : ℝ) * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) *
    Real.exp (-(1 + (-1 / 2 : ℝ) * (k : ℝ)))|

private lemma negHalfAbsTerm_eq_of_ge_six (r : ℕ) {k : ℕ} (hk : 6 ≤ k) :
    negHalfAbsTerm r k =
      ((((k : ℝ) - 2) / 2) ^ (k + r) / (k.factorial : ℝ)) * Real.exp ((k : ℝ) / 2 - 1) := by
  rw [negHalfAbsTerm]
  have hk_real : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hneg : 1 + (-1 / 2 : ℝ) * (k : ℝ) = -(((k : ℝ) - 2) / 2) := by ring
  have hpos : 0 < ((k : ℝ) - 2) / 2 := by linarith
  have hexp_arg : -(1 + (-1 / 2 : ℝ) * (k : ℝ)) = (k : ℝ) / 2 - 1 := by ring
  rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_pos (Real.exp_pos _), hexp_arg, hneg,
    abs_neg, abs_of_pos hpos]

private lemma negHalfAbsTerm_six_pos (r : ℕ) : 0 < negHalfAbsTerm r 6 := by
  rw [negHalfAbsTerm_eq_of_ge_six r le_rfl]
  positivity

private lemma negHalfAbsTerm_ratio_ge (r : ℕ) {k : ℕ} (hk : 6 ≤ k) :
    (15 / 14 : ℝ) * negHalfAbsTerm r k ≤ negHalfAbsTerm r (k + 1) := by
  have hk1 : 6 ≤ k + 1 := by omega
  rw [negHalfAbsTerm_eq_of_ge_six r hk, negHalfAbsTerm_eq_of_ge_six r hk1]
  have hk_real : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2_pos : 0 < (k : ℝ) - 2 := by linarith
  have hk1_pos : 0 < (k : ℝ) + 1 := by linarith
  have hfact : (((k + 1).factorial : ℕ) : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hbernoulli : (2 : ℝ) ≤ (1 + 1 / ((k : ℝ) - 2)) ^ (k + r) := by
    have hge : k - 2 ≤ k + r := by omega
    have hbase1 : 1 ≤ 1 + 1 / ((k : ℝ) - 2) := by
      have : 0 ≤ 1 / ((k : ℝ) - 2) := by positivity
      linarith
    have hpow_mono : (1 + 1 / ((k : ℝ) - 2)) ^ (k - 2) ≤ (1 + 1 / ((k : ℝ) - 2)) ^ (k + r) :=
      pow_le_pow_right₀ hbase1 hge
    have hdiv_nn : 0 ≤ 1 / ((k : ℝ) - 2) := by positivity
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / ((k : ℝ) - 2)) (k - 2)
    have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
    rw [hcast, mul_one_div_cancel hk2_pos.ne'] at hbern
    linarith
  have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hlin_fac : (5 / 14 : ℝ) ≤ ((k : ℝ) - 1) / (2 * ((k : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hprod_ge : (15 / 14 : ℝ) ≤
      (((k : ℝ) - 1) / (2 * ((k : ℝ) + 1))) *
        (1 + 1 / ((k : ℝ) - 2)) ^ (k + r) * Real.exp (1 / 2) := by
    have h12 : (5 / 7 : ℝ) ≤
        (((k : ℝ) - 1) / (2 * ((k : ℝ) + 1))) * (1 + 1 / ((k : ℝ) - 2)) ^ (k + r) := by
      calc
        (5 / 7 : ℝ) = (5 / 14 : ℝ) * 2 := by norm_num
        _ ≤ (((k : ℝ) - 1) / (2 * ((k : ℝ) + 1))) * (1 + 1 / ((k : ℝ) - 2)) ^ (k + r) :=
          mul_le_mul hlin_fac hbernoulli zero_le_two (by positivity)
    calc
      (15 / 14 : ℝ) = (5 / 7 : ℝ) * (3 / 2 : ℝ) := by norm_num
      _ ≤ (((k : ℝ) - 1) / (2 * ((k : ℝ) + 1))) *
            (1 + 1 / ((k : ℝ) - 2)) ^ (k + r) * Real.exp (1 / 2) :=
        mul_le_mul h12 hexp_half (by norm_num) (by positivity)
  have hrew :
      ((((k + 1 : ℕ) : ℝ) - 2) / 2) ^ (k + 1 + r) / (((k + 1).factorial : ℕ) : ℝ) *
          Real.exp (((k + 1 : ℕ) : ℝ) / 2 - 1) =
        ((((k : ℝ) - 1) / (2 * ((k : ℝ) + 1))) *
          (1 + 1 / ((k : ℝ) - 2)) ^ (k + r) * Real.exp (1 / 2)) *
          (((((k : ℝ) - 2) / 2) ^ (k + r) / (k.factorial : ℝ)) *
            Real.exp ((k : ℝ) / 2 - 1)) := by
    have hk_sub : ((k + 1 : ℕ) : ℝ) - 2 = (k : ℝ) - 1 := by push_cast; ring
    have hexp_split : Real.exp (((k + 1 : ℕ) : ℝ) / 2 - 1) =
        Real.exp (1 / 2) * Real.exp ((k : ℝ) / 2 - 1) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have h1_plus : 1 + 1 / ((k : ℝ) - 2) = ((k : ℝ) - 1) / ((k : ℝ) - 2) := by
      field_simp [hk2_pos.ne']; ring
    have hfact_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hk_sub, hexp_split, hfact, h1_plus,
      show k + 1 + r = (k + r) + 1 by omega, pow_succ, div_pow, div_pow, div_pow]
    have hpow_ne : ((k : ℝ) - 2) ^ (k + r) ≠ 0 := pow_ne_zero _ hk2_pos.ne'
    field_simp [hk1_pos.ne', hfact_ne, hpow_ne]
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hprod_ge (by positivity)

private lemma negHalfAbsTerm_geom_lower (r n : ℕ) :
    negHalfAbsTerm r 6 * (15 / 14 : ℝ) ^ n ≤ negHalfAbsTerm r (n + 6) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := negHalfAbsTerm_ratio_ge r (by omega : 6 ≤ n + 6)
    rw [show n + 1 + 6 = (n + 6) + 1 by omega, pow_succ]
    calc
      negHalfAbsTerm r 6 * ((15 / 14 : ℝ) ^ n * (15 / 14 : ℝ))
        = (15 / 14 : ℝ) * (negHalfAbsTerm r 6 * (15 / 14 : ℝ) ^ n) := by ring
      _ ≤ (15 / 14 : ℝ) * negHalfAbsTerm r (n + 6) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ negHalfAbsTerm r ((n + 6) + 1) := hstep

/-- At `α = 1 > 0` and `β = -1 / 2` (`|β| < 1`), the absolute summands of `S(r, 1, -1 / 2)`
diverge to `+∞` as `k → ∞` for every `r : ℕ`. -/
theorem tendsto_abs_abelTerm_neg_half_atTop (r : ℕ) :
    Tendsto
      (fun k : ℕ ↦
        |((1 + (-1 / 2 : ℝ) * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) *
          Real.exp (-(1 + (-1 / 2 : ℝ) * (k : ℝ)))|)
      atTop atTop := by
  have hgeom : Tendsto (fun n : ℕ ↦ negHalfAbsTerm r 6 * (15 / 14 : ℝ) ^ n) atTop atTop :=
    Tendsto.const_mul_atTop (negHalfAbsTerm_six_pos r)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hshift : Tendsto (fun n : ℕ ↦ negHalfAbsTerm r (n + 6)) atTop atTop :=
    tendsto_atTop_mono (negHalfAbsTerm_geom_lower r) hgeom
  rw [← tendsto_add_atTop_iff_nat 6]
  exact hshift

/-- Formal counterexample to summability of `S(r, α, β)` under `0 < α` and `|β| < 1`
(Lemma 1, lines 167–174): at `α = 1` and `β = -1 / 2`, the series diverges for every `r : ℕ`. -/
theorem not_summable_abelPowerSum_neg_half (r : ℕ) :
    ¬ Summable (fun k : ℕ ↦
      ((1 + (-1 / 2 : ℝ) * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) *
        Real.exp (-(1 + (-1 / 2 : ℝ) * (k : ℝ)))) := by
  intro hs
  have hzero : Tendsto (fun k : ℕ ↦ negHalfAbsTerm r k) atTop (𝓝 0) := by
    have h := (continuous_abs.tendsto 0).comp hs.tendsto_atTop_zero
    rw [abs_zero] at h
    exact h.congr fun _ ↦ rfl
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_abs_abelTerm_neg_half_atTop r) 0 hzero

/-- Formal counterexample to summability of `patelWeight β α` under `0 < α` and `|β| < 1`
(Eqs. `(1.5)`–`(1.6)`): `patelWeight (-1 / 2) 1` is not summable. -/
theorem not_summable_patelWeight_neg_half :
    ¬ Summable (patelWeight (-1 / 2) 1) := by
  intro hs
  have hs0 : Summable fun k : ℕ ↦
      ((1 + (-1 / 2 : ℝ) * (k : ℝ)) ^ (k + 0) / (k.factorial : ℝ)) *
        Real.exp (-(1 + (-1 / 2 : ℝ) * (k : ℝ))) := by
    refine (hs.mul_left (2 / 3 : ℝ)).congr fun k ↦ ?_
    rw [patelWeight_def, add_zero]
    ring
  exact not_summable_abelPowerSum_neg_half 0 hs0

/-- Formal counterexample to Eq. `(1.5)` and `∑_{k=0}^∞ p_β(k, α) = 1` under `0 < α` and
`|β| < 1`: at `α = 1` and `β = -1 / 2`, the series diverges and its `tsum` does not equal `1`. -/
theorem abel_eq4_neg_half_counterexample :
    (0 : ℝ) < 1 ∧ |(-1 / 2 : ℝ)| < 1 ∧
      ¬ Summable (patelWeight (-1 / 2) 1) ∧
      (1 - (-1 / 2 : ℝ)) * abelPowerSum 0 1 (-1 / 2) ≠ 1 ∧
      (∑' k : ℕ, patelWeight (-1 / 2) 1 k) ≠ 1 := by
  refine ⟨zero_lt_one, by norm_num, not_summable_patelWeight_neg_half, ?_, ?_⟩
  · rw [abelPowerSum_def, tsum_eq_zero_of_not_summable (not_summable_abelPowerSum_neg_half 0)]
    norm_num
  · rw [tsum_eq_zero_of_not_summable not_summable_patelWeight_neg_half]
    exact zero_ne_one

/-- Formal counterexample to the displayed closed form of `S(1, α, β)` under `0 < α` and `|β| < 1`
(lines 184–188): at `α = 1` and `β = -1 / 2`, the series defining `S(1, 1, -1 / 2)` diverges and
does not equal `α / (1 - β)^2 + β^2 / (1 - β)^3 = 14 / 27`. -/
theorem abelPowerSum_one_neg_half_counterexample :
    (0 : ℝ) < 1 ∧ |(-1 / 2 : ℝ)| < 1 ∧
      ¬ Summable (fun k : ℕ ↦
        ((1 + (-1 / 2 : ℝ) * (k : ℝ)) ^ (k + 1) / (k.factorial : ℝ)) *
          Real.exp (-(1 + (-1 / 2 : ℝ) * (k : ℝ)))) ∧
      abelPowerSum 1 1 (-1 / 2) ≠
        1 / (1 - (-1 / 2 : ℝ)) ^ 2 + (-1 / 2 : ℝ) ^ 2 / (1 - (-1 / 2 : ℝ)) ^ 3 := by
  refine ⟨zero_lt_one, by norm_num, not_summable_abelPowerSum_neg_half 1, ?_⟩
  rw [abelPowerSum_def, tsum_eq_zero_of_not_summable (not_summable_abelPowerSum_neg_half 1)]
  norm_num

/-! ### Sharp Lagrange-inversion domain `|β| * Real.exp (1 - β) < 1` -/

/-- Non-vacuity witness in `(-W(1 / e), 0)`: `β = -1 / 5 < 0` satisfies both `|β| < 1` and the
sharp Lagrange-inversion condition `|β| * Real.exp (1 - β) < 1`. -/
theorem neg_fifth_sharp_domain_witness :
    (-1 / 5 : ℝ) < 0 ∧ |(-1 / 5 : ℝ)| < 1 ∧
      |(-1 / 5 : ℝ)| * Real.exp (1 - (-1 / 5 : ℝ)) < 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h1 : (3 / 5 : ℝ) ≤ Real.exp (-2 / 5 : ℝ) := by
    linarith [Real.add_one_le_exp (-2 / 5 : ℝ)]
  have h2 : Real.exp (2 / 5 : ℝ) ≤ 5 / 3 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 / 5 : ℝ)).le
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    linarith
  have h3 : Real.exp (6 / 5 : ℝ) ≤ (5 / 3 : ℝ) ^ 3 := by
    have hexp3 : Real.exp (6 / 5 : ℝ) = Real.exp (2 / 5 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hexp3]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h2 3
  have habs : |(-1 / 5 : ℝ)| = 1 / 5 := by norm_num
  have hsub : (1 : ℝ) - (-1 / 5 : ℝ) = 6 / 5 := by norm_num
  rw [habs, hsub]
  linarith [show ((5 / 3 : ℝ) ^ 3) = 125 / 27 by norm_num]

private lemma summable_one_add_pow_mul_geom (r : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun k : ℕ ↦ (1 + (k : ℝ)) ^ r * q ^ k := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) r
    (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)
  rw [← summable_nat_add_iff 1] at hs
  by_cases hq_zero : q = 0
  · subst hq_zero
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    simp [zero_pow hk]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
    refine (hs.mul_left q⁻¹).congr fun k ↦ ?_
    push_cast
    rw [pow_succ, show (k : ℝ) + 1 = 1 + (k : ℝ) by ring]
    field_simp [hq_pos.ne']

private lemma pow_div_factorial_le_pow_mul_exp {x ρ : ℝ} (hx : 0 ≤ x) (hρ : 0 < ρ) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ ρ ^ k * Real.exp (x / ρ) := by
  have hsum := Real.sum_le_exp_of_nonneg (div_nonneg hx hρ.le) (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hterm : (x / ρ) ^ k / (k.factorial : ℝ) ≤ Real.exp (x / ρ) :=
    (Finset.single_le_sum (fun i _ ↦ by positivity) hmem).trans hsum
  have hρk : 0 < ρ ^ k := pow_pos hρ k
  rw [div_pow, div_div] at hterm
  have hmul := (div_le_iff₀ (mul_pos hρk (Nat.cast_pos.mpr (Nat.factorial_pos k)))).mp hterm
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
  linarith

private lemma abs_abelTerm_le_sharp_bound (r : ℕ) (γ : ℝ) {β ρ q : ℝ}
    (hβ_lt_ρ : |β| < ρ) (hq_eq : q = ρ * Real.exp (1 - β)) (k : ℕ) :
    |((γ + β * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) * Real.exp (-(γ + β * (k : ℝ)))| ≤
      ((1 + |γ|) ^ r * (1 + ρ) ^ r * Real.exp (|γ| / ρ - γ)) * ((1 + (k : ℝ)) ^ r * q ^ k) := by
  have hρ_pos : 0 < ρ := (abs_nonneg β).trans_lt hβ_lt_ρ
  have habs_lin : |γ + β * (k : ℝ)| ≤ |γ| + |β| * (k : ℝ) := by
    calc
      |γ + β * (k : ℝ)| ≤ |γ| + |β * (k : ℝ)| := abs_add_le _ _
      _ = |γ| + |β| * (k : ℝ) := by rw [abs_mul, Nat.abs_cast]
  have habs_r : |γ + β * (k : ℝ)| ^ r ≤ (1 + |γ|) ^ r * (1 + ρ) ^ r * (1 + (k : ℝ)) ^ r := by
    have hbase : |γ + β * (k : ℝ)| ≤ (1 + |γ|) * (1 + ρ) * (1 + (k : ℝ)) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hβρ : |β| * (k : ℝ) ≤ ρ * (k : ℝ) := mul_le_mul_of_nonneg_right hβ_lt_ρ.le hk0
      nlinarith [abs_nonneg γ, mul_nonneg (abs_nonneg γ) hρ_pos.le,
        mul_nonneg (abs_nonneg γ) hk0, mul_nonneg (mul_nonneg (abs_nonneg γ) hρ_pos.le) hk0]
    calc
      |γ + β * (k : ℝ)| ^ r ≤ ((1 + |γ|) * (1 + ρ) * (1 + (k : ℝ))) ^ r :=
        pow_le_pow_left₀ (abs_nonneg _) hbase r
      _ = (1 + |γ|) ^ r * (1 + ρ) ^ r * (1 + (k : ℝ)) ^ r := by rw [mul_pow, mul_pow]
  have hpow_fact : |γ + β * (k : ℝ)| ^ k / (k.factorial : ℝ) ≤
      ρ ^ k * Real.exp (|γ| / ρ + (k : ℝ)) := by
    have h1 := pow_div_factorial_le_pow_mul_exp (abs_nonneg (γ + β * (k : ℝ))) hρ_pos k
    have hexp_le : |γ + β * (k : ℝ)| / ρ ≤ |γ| / ρ + (k : ℝ) := by
      have hdiv : |γ + β * (k : ℝ)| / ρ ≤ (|γ| + |β| * (k : ℝ)) / ρ :=
        div_le_div_of_nonneg_right habs_lin hρ_pos.le
      have hsplit : (|γ| + |β| * (k : ℝ)) / ρ = |γ| / ρ + (|β| / ρ) * (k : ℝ) := by ring
      have hrat : |β| / ρ ≤ 1 := (div_le_one hρ_pos).mpr hβ_lt_ρ.le
      have hk_le : (|β| / ρ) * (k : ℝ) ≤ 1 * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hrat (Nat.cast_nonneg k)
      linarith
    exact h1.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (pow_nonneg hρ_pos.le k))
  rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_pos (Real.exp_pos _), pow_add]
  calc
    |γ + β * (k : ℝ)| ^ k * |γ + β * (k : ℝ)| ^ r / (k.factorial : ℝ) *
        Real.exp (-(γ + β * (k : ℝ)))
      = |γ + β * (k : ℝ)| ^ r * (|γ + β * (k : ℝ)| ^ k / (k.factorial : ℝ)) *
          (Real.exp (-γ) * Real.exp (-(β * (k : ℝ)))) := by
        rw [neg_add, Real.exp_add]; ring
    _ ≤ ((1 + |γ|) ^ r * (1 + ρ) ^ r * (1 + (k : ℝ)) ^ r) *
          (ρ ^ k * Real.exp (|γ| / ρ + (k : ℝ))) *
          (Real.exp (-γ) * Real.exp (-(β * (k : ℝ)))) := by
        refine mul_le_mul
          (mul_le_mul habs_r hpow_fact (by positivity) (by positivity))
          le_rfl (by positivity) (by positivity)
    _ = ((1 + |γ|) ^ r * (1 + ρ) ^ r * Real.exp (|γ| / ρ - γ)) *
          ((1 + (k : ℝ)) ^ r * (ρ ^ k * Real.exp ((k : ℝ) * (1 - β)))) := by
        have hexp_comb :
            Real.exp (|γ| / ρ + (k : ℝ)) * (Real.exp (-γ) * Real.exp (-(β * (k : ℝ)))) =
              Real.exp (|γ| / ρ - γ) * Real.exp ((k : ℝ) * (1 - β)) := by
          rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        calc
          ((1 + |γ|) ^ r * (1 + ρ) ^ r * (1 + (k : ℝ)) ^ r) *
              (ρ ^ k * Real.exp (|γ| / ρ + (k : ℝ))) *
              (Real.exp (-γ) * Real.exp (-(β * (k : ℝ))))
            = (1 + |γ|) ^ r * (1 + ρ) ^ r * (1 + (k : ℝ)) ^ r * ρ ^ k *
                (Real.exp (|γ| / ρ + (k : ℝ)) * (Real.exp (-γ) * Real.exp (-(β * (k : ℝ))))) := by
              ring
          _ = (1 + |γ|) ^ r * (1 + ρ) ^ r * (1 + (k : ℝ)) ^ r * ρ ^ k *
                (Real.exp (|γ| / ρ - γ) * Real.exp ((k : ℝ) * (1 - β))) := by
              rw [hexp_comb]
          _ = ((1 + |γ|) ^ r * (1 + ρ) ^ r * Real.exp (|γ| / ρ - γ)) *
                ((1 + (k : ℝ)) ^ r * (ρ ^ k * Real.exp ((k : ℝ) * (1 - β)))) := by
              ring
    _ = ((1 + |γ|) ^ r * (1 + ρ) ^ r * Real.exp (|γ| / ρ - γ)) *
          ((1 + (k : ℝ)) ^ r * q ^ k) := by
        rw [hq_eq, mul_pow, Real.exp_nat_mul]

private lemma exists_sharp_majorant_params {β : ℝ} (hβ : |β| * Real.exp (1 - β) < 1) :
    ∃ (q ρ : ℝ), 0 < q ∧ q < 1 ∧ q = ρ * Real.exp (1 - β) ∧ |β| < ρ := by
  let q : ℝ := (1 + |β| * Real.exp (1 - β)) / 2
  let ρ : ℝ := q / Real.exp (1 - β)
  refine ⟨q, ρ, by dsimp [q]; positivity, by dsimp [q]; linarith, ?_, ?_⟩
  · dsimp [ρ]; exact (div_mul_cancel₀ q (Real.exp_pos (1 - β)).ne').symm
  · dsimp [ρ, q]; rw [lt_div_iff₀ (Real.exp_pos (1 - β))]; linarith

/-- Absolute summability of the series defining `abelPowerSum r α β` on the sharp
Lagrange-inversion domain `|β| * Real.exp (1 - β) < 1`, for all `r : ℕ` and `α : ℝ`. -/
theorem summable_abelPowerSum_of_abs_mul_exp_lt_one (r : ℕ) (α : ℝ) {β : ℝ}
    (hβ : |β| * Real.exp (1 - β) < 1) :
    Summable fun k : ℕ ↦
      ((α + β * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) * Real.exp (-(α + β * (k : ℝ))) := by
  obtain ⟨q, ρ, hq0, hq1, hq_eq, hβ_lt_ρ⟩ := exists_sharp_majorant_params hβ
  have hdom := (summable_one_add_pow_mul_geom r hq0.le hq1).mul_left
    ((1 + |α|) ^ r * (1 + ρ) ^ r * Real.exp (|α| / ρ - α))
  exact Summable.of_norm_bounded hdom fun k ↦ by
    rw [Real.norm_eq_abs]
    exact abs_abelTerm_le_sharp_bound r α hβ_lt_ρ hq_eq k

/-- Summability of `patelWeight β α` on the sharp Lagrange-inversion domain
`|β| * Real.exp (1 - β) < 1`, for all `α : ℝ`. -/
theorem summable_patelWeight_of_abs_mul_exp_lt_one (α : ℝ) {β : ℝ}
    (hβ : |β| * Real.exp (1 - β) < 1) :
    Summable (patelWeight β α) := by
  have hs := (summable_abelPowerSum_of_abs_mul_exp_lt_one 0 α hβ).mul_left (1 - β)
  refine hs.congr fun k ↦ ?_
  rw [patelWeight_def, add_zero, mul_assoc]

/-- One-step recurrence (Eq. `(2.2)`) on the sharp Lagrange-inversion domain
`|β| * Real.exp (1 - β) < 1`. -/
theorem abelPowerSum_step_of_abs_mul_exp_lt_one (r : ℕ) (α : ℝ) {β : ℝ}
    (hβ : |β| * Real.exp (1 - β) < 1) :
    abelPowerSum (r + 1) α β =
      α * abelPowerSum r α β + β * abelPowerSum (r + 1) (α + β) β := by
  let f : ℕ → ℝ := fun k ↦
    ((α + β * (k : ℝ)) ^ (k + r) / (k.factorial : ℝ)) * Real.exp (-(α + β * (k : ℝ)))
  let g : ℕ → ℝ := fun k ↦ β * (k : ℝ) * f k
  have hf : Summable f := summable_abelPowerSum_of_abs_mul_exp_lt_one r α hβ
  have hg : Summable g := by
    have hsum1 := summable_abelPowerSum_of_abs_mul_exp_lt_one (r + 1) α hβ
    have hdiff : (fun k : ℕ ↦
        ((α + β * (k : ℝ)) ^ (k + (r + 1)) / (k.factorial : ℝ)) *
          Real.exp (-(α + β * (k : ℝ))) - α * f k) = g := by
      ext k; dsimp [f, g]
      rw [show k + (r + 1) = (k + r) + 1 by omega, pow_succ]
      ring
    rw [← hdiff]
    exact hsum1.sub (hf.mul_left α)
  have hsplit : abelPowerSum (r + 1) α β = α * abelPowerSum r α β + ∑' k : ℕ, g k := by
    rw [abelPowerSum_def, abelPowerSum_def, ← Summable.tsum_mul_left _ hf,
      ← Summable.tsum_add (hf.mul_left α) hg]
    congr 1; ext k; dsimp [f, g]
    rw [show k + (r + 1) = (k + r) + 1 by omega, pow_succ]
    ring
  have hshift : ∑' k : ℕ, g k = β * abelPowerSum (r + 1) (α + β) β := by
    rw [hg.tsum_eq_zero_add]
    have hg0 : g 0 = 0 := by dsimp [g]; simp
    rw [hg0, zero_add, abelPowerSum_def,
      ← Summable.tsum_mul_left _ (summable_abelPowerSum_of_abs_mul_exp_lt_one (r + 1) (α + β) hβ)]
    congr 1; ext k; dsimp [g, f]
    have hfact : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfact, show α + β * ((k + 1 : ℕ) : ℝ) = (α + β) + β * (k : ℝ) by push_cast; ring,
      show k + 1 + r = k + (r + 1) by omega]
    field_simp [hk_ne]
  rw [hsplit, hshift]

private lemma tendsto_one_add_div_pow_exp' (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 + x / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp x)) := by
  have hslope : Tendsto (fun h : ℝ ↦ (Real.log (1 + h) - Real.log 1) / h) (𝓝[≠] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun h : ℝ ↦ Real.log (1 + h)) 1 (0 : ℝ) := by
      have h1 : HasDerivAt (fun h : ℝ ↦ Real.log (1 + h)) ((1 + (0 : ℝ))⁻¹ * 1) (0 : ℝ) :=
        (Real.hasDerivAt_log (by norm_num : (1 + (0 : ℝ)) ≠ 0)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_add 1)
      convert h1 using 1; norm_num
    simpa only [smul_eq_mul, zero_add, add_zero, div_eq_inv_mul] using hd.tendsto_slope_zero
  have hseq_h : Tendsto (fun n : ℕ ↦ x / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hseq_nhds : Tendsto (fun n : ℕ ↦ x / (n : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hseq_h, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_ne_zero hx0 (Nat.cast_ne_zero.mpr (by omega))
    have hlog_quot :
        Tendsto (fun n : ℕ ↦ x * ((Real.log (1 + x / (n : ℝ)) - Real.log 1) / (x / (n : ℝ))))
          atTop (𝓝 (x * 1)) :=
      (hslope.comp hseq_nhds).const_mul x
    rw [mul_one] at hlog_quot
    have hexp_lim := Real.continuous_exp.continuousAt.tendsto.comp hlog_quot
    refine hexp_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (|x| + 1) + 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1x_pos : 0 < 1 + x / (n : ℝ) := by
      have hceil : |x| < (n : ℝ) := by
        have := Nat.le_ceil (|x| + 1)
        have hle' : ((Nat.ceil (|x| + 1) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast at hle'; linarith
      have habs_lt : |x / (n : ℝ)| < 1 := by
        rw [abs_div, Nat.abs_cast, div_lt_one hn_pos]; exact hceil
      linarith [(abs_lt.mp habs_lt).1]
    simp only [Function.comp_apply, Real.log_one, sub_zero]
    have harg : x * (Real.log (1 + x / (n : ℝ)) / (x / (n : ℝ))) =
        (n : ℝ) * Real.log (1 + x / (n : ℝ)) := by field_simp [hx0, hn_pos.ne']
    rw [harg, Real.exp_nat_mul, Real.exp_log h1x_pos]

private lemma tendsto_one_sub_div_pow_sub_const' (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (1 - c / (n : ℝ)) ^ (n - k)) atTop (𝓝 (Real.exp (-c))) := by
  have hbase : Tendsto (fun n : ℕ ↦ (1 + (-c) / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-c))) :=
    tendsto_one_add_div_pow_exp' (-c)
  have hratio : Tendsto (fun n : ℕ ↦ (1 + (-c) / (n : ℝ)) ^ k) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + (-c) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using h1.pow k
  have hquot :
      Tendsto (fun n : ℕ ↦ ((1 + (-c) / (n : ℝ)) ^ n) / ((1 + (-c) / (n : ℝ)) ^ k))
        atTop (𝓝 (Real.exp (-c) / 1)) :=
    hbase.div hratio one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (max k (Nat.ceil (|c| + 1) + 1))] with n hn
  have hkn : k ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : 1 + (-c) / (n : ℝ) ≠ 0 := by
    have hc_lt : |c| < (n : ℝ) := by
      have hceil : |c| < (Nat.ceil (|c| + 1) + 1 : ℕ) := by
        have := Nat.le_ceil (|c| + 1)
        push_cast; linarith
      exact hceil.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
    have hdiv_lt : |(-c) / (n : ℝ)| < 1 := by
      rw [abs_div, abs_neg, Nat.abs_cast, div_lt_one hn_pos]
      exact hc_lt
    linarith [(abs_lt.mp hdiv_lt).1]
  have hpow : (1 + (-c) / (n : ℝ)) ^ n =
      (1 + (-c) / (n : ℝ)) ^ (n - k) * (1 + (-c) / (n : ℝ)) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [sub_eq_add_neg, ← neg_div, hpow, mul_div_cancel_right₀ _ (pow_ne_zero k hne)]

private lemma abs_tsum_le_tsum_of_abs_le {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hle : ∀ k, |f k| ≤ g k) : |∑' k, f k| ≤ ∑' k, g k := by
  have hlim1 : Tendsto (fun N : ℕ ↦ |∑ k ∈ Finset.range N, f k|) atTop (𝓝 |∑' k, f k|) :=
    (continuous_abs.tendsto _).comp hf.hasSum.tendsto_sum_nat
  have hlim2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g k) atTop (𝓝 (∑' k, g k)) :=
    hg.hasSum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto' hlim1 hlim2 fun N ↦ ?_
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hle k)

private lemma tendsto_tsum_of_abs_dom {term : ℕ → ℕ → ℝ} {dom lim : ℕ → ℝ}
    (hdom : Summable dom)
    (hle : ∀ n m, |term n m| ≤ dom m)
    (hpt : ∀ m, Tendsto (fun n ↦ term n m) atTop (𝓝 (lim m))) :
    Tendsto (fun n ↦ ∑' m, term n m) atTop (𝓝 (∑' m, lim m)) := by
  have hdom_nn : ∀ m, 0 ≤ dom m := fun m ↦ (abs_nonneg _).trans (hle 0 m)
  have hlim_le : ∀ m, |lim m| ≤ dom m := fun m ↦
    le_of_tendsto' ((continuous_abs.tendsto _).comp (hpt m)) fun n ↦ hle n m
  have hlim_sum : Summable lim := Summable.of_norm_bounded hdom fun m ↦ by
    rw [Real.norm_eq_abs]; exact hlim_le m
  have hterm_sum : ∀ n, Summable (term n) := fun n ↦
    Summable.of_norm_bounded hdom fun m ↦ by rw [Real.norm_eq_abs]; exact hle n m
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_dom : Tendsto (fun K : ℕ ↦ ∑' m : ℕ, dom (m + K)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K, dom k) + ∑' m : ℕ, dom (m + K))
        atTop (𝓝 (∑' k, dom k)) := by
      simp_rw [hdom.sum_add_tsum_nat_add]; exact tendsto_const_nhds
    simpa using h1.sub hdom.hasSum.tendsto_sum_nat
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail_dom) (ε / 3) (by positivity)
  have hK_dom : ∑' m : ℕ, dom (m + K) < ε / 3 := by
    have hd := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun m ↦ hdom_nn (m + K))] at hd
  have hfin_all : ∀ r : ℕ, Tendsto (fun n : ℕ ↦ ∑ m ∈ Finset.range r, term n m) atTop
      (𝓝 (∑ m ∈ Finset.range r, lim m)) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hpt r)
  have hfin_lim := hfin_all K
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hfin_lim) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hfin_dist := hN n hn
  rw [Real.dist_eq] at hfin_dist
  have hs_n := (hterm_sum n).sum_add_tsum_nat_add K
  have hs_l := hlim_sum.sum_add_tsum_nat_add K
  have htail_n_le : |∑' m : ℕ, term n (m + K)| ≤ ∑' m : ℕ, dom (m + K) :=
    abs_tsum_le_tsum_of_abs_le ((summable_nat_add_iff K).mpr (hterm_sum n))
      ((summable_nat_add_iff K).mpr hdom) fun m ↦ hle n (m + K)
  have htail_l_le : |∑' m : ℕ, lim (m + K)| ≤ ∑' m : ℕ, dom (m + K) :=
    abs_tsum_le_tsum_of_abs_le ((summable_nat_add_iff K).mpr hlim_sum)
      ((summable_nat_add_iff K).mpr hdom) fun m ↦ hlim_le (m + K)
  have hdiff_eq : (∑' m, term n m) - (∑' m, lim m) =
      ((∑ m ∈ Finset.range K, term n m) - (∑ m ∈ Finset.range K, lim m)) +
        (∑' m, term n (m + K)) - (∑' m, lim (m + K)) := by
    linarith
  rw [hdiff_eq]
  have htri1 := abs_sub
    (((∑ m ∈ Finset.range K, term n m) - (∑ m ∈ Finset.range K, lim m)) + (∑' m, term n (m + K)))
    (∑' m, lim (m + K))
  have htri2 := abs_add_le
    ((∑ m ∈ Finset.range K, term n m) - (∑ m ∈ Finset.range K, lim m))
    (∑' m, term n (m + K))
  linarith

private lemma choose_div_pow_le_inv_factorial (M k : ℕ) (hM : 1 ≤ M) :
    (M.choose k : ℝ) / (M : ℝ) ^ k ≤ 1 / (k.factorial : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_le_div_iff₀ (pow_pos hM_pos k) hfact_pos, one_mul, mul_comm]
  have hd := Nat.descFactorial_eq_factorial_mul_choose M k
  have hle_nat : M.descFactorial k ≤ M ^ k := Nat.descFactorial_le_pow M k
  rw [hd] at hle_nat
  exact_mod_cast hle_nat

private lemma jain_weight_sum_eq_one_of_neg (α : ℝ) {β : ℝ} (hβ_neg : β < 0) (hβ1 : |β| < 1)
    (hβexp : |β| * Real.exp (1 - β) < 1) :
    Real.exp (-α) +
      ∑' m : ℕ,
        (α * (α + β * ((m + 1 : ℕ) : ℝ)) ^ m / ((m + 1).factorial : ℝ)) *
          Real.exp (-(α + β * ((m + 1 : ℕ) : ℝ))) = 1 := by
  have h1β : 0 < 1 - |β| := sub_pos.mpr hβ1
  let N₀ : ℕ := Nat.ceil (|α| / (1 - |β|)) + 1
  let term : ℕ → ℕ → ℝ := fun n m ↦
    if m + 1 ≤ n + N₀ then
      (((n + N₀).choose (m + 1) : ℝ) * (α / ((n + N₀ : ℕ) : ℝ)) *
        ((α + β * ((m + 1 : ℕ) : ℝ)) / ((n + N₀ : ℕ) : ℝ)) ^ m) *
        (1 - (α + β * ((m + 1 : ℕ) : ℝ)) / ((n + N₀ : ℕ) : ℝ)) ^ ((n + N₀) - (m + 1))
    else 0
  have hid : ∀ n : ℕ,
      (1 - α / ((n + N₀ : ℕ) : ℝ)) ^ (n + N₀) + ∑ m ∈ Finset.range (n + N₀), term n m = 1 := by
    intro n
    let M : ℕ := n + N₀
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by dsimp [M, N₀]; omega)
    have habel := abel_binomial_identity M (α / (M : ℝ))
      (1 - (α + (M : ℝ) * β) / (M : ℝ)) (β / (M : ℝ))
    have hlhs : α / (M : ℝ) + (1 - (α + (M : ℝ) * β) / (M : ℝ)) +
        (M : ℝ) * (β / (M : ℝ)) = 1 := by
      field_simp [hM_pos.ne']; ring
    have hyz : 1 - (α + (M : ℝ) * β) / (M : ℝ) + (M : ℝ) * (β / (M : ℝ)) =
        1 - α / (M : ℝ) := by
      field_simp [hM_pos.ne']; ring
    rw [hlhs, one_pow, hyz] at habel
    dsimp only [M] at habel
    refine (congrArg ((1 - α / ((n + N₀ : ℕ) : ℝ)) ^ (n + N₀) + ·) ?_).trans habel.symm
    refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ hab; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      refine ⟨k - 1, ?_, by omega⟩; simp only [Finset.mem_range]; omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      dsimp [term]
      split_ifs with hle
      · have harg1 : α / (M : ℝ) + ((m + 1 : ℕ) : ℝ) * (β / (M : ℝ)) =
            (α + β * ((m + 1 : ℕ) : ℝ)) / (M : ℝ) := by
          field_simp [hM_pos.ne']
        have harg2 : 1 - (α + (M : ℝ) * β) / (M : ℝ) +
            ((M - (m + 1) : ℕ) : ℝ) * (β / (M : ℝ)) =
            1 - (α + β * ((m + 1 : ℕ) : ℝ)) / (M : ℝ) := by
          rw [Nat.cast_sub hle]
          field_simp [hM_pos.ne']; ring
        dsimp only [M] at harg1 harg2
        rw [harg1, harg2]
      · omega
  let dom : ℕ → ℝ := fun m ↦
    (|α| * ((|α| + |β| * ((m + 1 : ℕ) : ℝ)) ^ m / (((m + 1).factorial : ℕ) : ℝ))) *
      Real.exp (|α| - β * ((m + 1 : ℕ) : ℝ))
  have hdom_summable : Summable dom := by
    obtain ⟨q, ρ, hq0, hq1, hq_eq, hβ_lt_ρ⟩ := exists_sharp_majorant_params hβexp
    have hρ_pos : 0 < ρ := (abs_nonneg β).trans_lt hβ_lt_ρ
    have hgeom : Summable fun k : ℕ ↦ (|α| * Real.exp ((1 + |α|) / ρ + |α|)) * q ^ k :=
      (summable_geometric_of_lt_one hq0.le hq1).mul_left _
    rw [← summable_nat_add_iff 1] at hgeom
    refine Summable.of_nonneg_of_le (fun m ↦ by dsimp [dom]; positivity) (fun m ↦ ?_) hgeom
    dsimp [dom]
    let k : ℕ := m + 1
    have hbase_ge : (0 : ℝ) ≤ |α| + |β| * (k : ℝ) := by positivity
    have hclean : (|α| + |β| * (k : ℝ)) ^ m / (k.factorial : ℝ) ≤
        ρ ^ k * Real.exp ((1 + |α|) / ρ + (k : ℝ)) := by
      have hmono_base : (|α| + |β| * (k : ℝ)) ^ m ≤ (1 + |α| + |β| * (k : ℝ)) ^ k := by
        have hb1 : |α| + |β| * (k : ℝ) ≤ 1 + |α| + |β| * (k : ℝ) := by linarith
        exact (pow_le_pow_left₀ hbase_ge hb1 m).trans
          (pow_le_pow_right₀ (by linarith) (Nat.le_succ m))
      have h1 := pow_div_factorial_le_pow_mul_exp
        (by positivity : 0 ≤ 1 + |α| + |β| * (k : ℝ)) hρ_pos k
      have hexp_le : (1 + |α| + |β| * (k : ℝ)) / ρ ≤ (1 + |α|) / ρ + (k : ℝ) := by
        have hsplit : (1 + |α| + |β| * (k : ℝ)) / ρ =
            (1 + |α|) / ρ + (|β| / ρ) * (k : ℝ) := by ring
        have hrat : |β| / ρ ≤ 1 := (div_le_one hρ_pos).mpr hβ_lt_ρ.le
        linarith [mul_le_mul_of_nonneg_right hrat (Nat.cast_nonneg k)]
      exact (div_le_div_of_nonneg_right hmono_base (Nat.cast_nonneg _)).trans
        (h1.trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (pow_nonneg hρ_pos.le k)))
    calc
      (|α| * ((|α| + |β| * (k : ℝ)) ^ m / (k.factorial : ℝ))) * Real.exp (|α| - β * (k : ℝ))
        ≤ (|α| * (ρ ^ k * Real.exp ((1 + |α|) / ρ + (k : ℝ)))) *
            Real.exp (|α| - β * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hclean (abs_nonneg α))
            (Real.exp_pos _).le
      _ = (|α| * Real.exp ((1 + |α|) / ρ + |α|)) * (ρ ^ k * Real.exp ((k : ℝ) * (1 - β))) := by
          have hexp_eq :
              Real.exp ((1 + |α|) / ρ + (k : ℝ)) * Real.exp (|α| - β * (k : ℝ)) =
                Real.exp ((1 + |α|) / ρ + |α|) * Real.exp ((k : ℝ) * (1 - β)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc
            (|α| * (ρ ^ k * Real.exp ((1 + |α|) / ρ + (k : ℝ)))) * Real.exp (|α| - β * (k : ℝ))
              = |α| * ρ ^ k *
                  (Real.exp ((1 + |α|) / ρ + (k : ℝ)) * Real.exp (|α| - β * (k : ℝ))) := by ring
            _ = |α| * ρ ^ k *
                  (Real.exp ((1 + |α|) / ρ + |α|) * Real.exp ((k : ℝ) * (1 - β))) := by
              rw [hexp_eq]
            _ = (|α| * Real.exp ((1 + |α|) / ρ + |α|)) *
                  (ρ ^ k * Real.exp ((k : ℝ) * (1 - β))) := by ring
      _ = (|α| * Real.exp ((1 + |α|) / ρ + |α|)) * q ^ k := by
          rw [hq_eq, mul_pow, Real.exp_nat_mul]
  have hterm_le_dom : ∀ (n m : ℕ), ‖term n m‖ ≤ dom m := by
    intro n m
    rw [Real.norm_eq_abs]
    dsimp [term]
    split_ifs with hle
    · let M : ℕ := n + N₀
      let k : ℕ := m + 1
      have hM_ge1 : 1 ≤ M := by dsimp [M, N₀]; omega
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_le_M : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hle
      have harg_lt_M : α + β * (k : ℝ) < (M : ℝ) := by
        have hN₀_gt : |α| / (1 - |β|) < (M : ℝ) := by
          have hceil := Nat.le_ceil (|α| / (1 - |β|))
          have hlt : (Nat.ceil (|α| / (1 - |β|)) : ℝ) < (M : ℝ) := by
            exact_mod_cast (by dsimp [M, N₀]; omega : Nat.ceil (|α| / (1 - |β|)) < n + N₀)
          exact hceil.trans_lt hlt
        have hα_lt : |α| < (1 - |β|) * (M : ℝ) := (div_lt_iff₀' h1β).mp hN₀_gt
        have habs_k : |β * (k : ℝ)| ≤ |β| * (M : ℝ) := by
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left hk_le_M (abs_nonneg β)
        linarith [le_abs_self α, le_abs_self (β * (k : ℝ))]
      have h1_sub_pos : 0 < 1 - (α + β * (k : ℝ)) / (M : ℝ) :=
        sub_pos.mpr ((div_lt_one hM_pos).mpr harg_lt_M)
      have htail_exp :
          (1 - (α + β * (k : ℝ)) / (M : ℝ)) ^ (M - k) ≤ Real.exp (|α| - β * (k : ℝ)) := by
        have h1_le : 1 - (α + β * (k : ℝ)) / (M : ℝ) ≤
            Real.exp (-((α + β * (k : ℝ)) / (M : ℝ))) := by
          linarith [Real.add_one_le_exp (-((α + β * (k : ℝ)) / (M : ℝ)))]
        have hpow_exp : (1 - (α + β * (k : ℝ)) / (M : ℝ)) ^ (M - k) ≤
            Real.exp (((M - k : ℕ) : ℝ) * (-((α + β * (k : ℝ)) / (M : ℝ)))) := by
          calc
            (1 - (α + β * (k : ℝ)) / (M : ℝ)) ^ (M - k)
              ≤ Real.exp (-((α + β * (k : ℝ)) / (M : ℝ))) ^ (M - k) :=
                pow_le_pow_left₀ h1_sub_pos.le h1_le (M - k)
            _ = Real.exp (((M - k : ℕ) : ℝ) * (-((α + β * (k : ℝ)) / (M : ℝ)))) :=
                (Real.exp_nat_mul _ _).symm
        refine hpow_exp.trans (Real.exp_le_exp.mpr ?_)
        let θ : ℝ := ((M - k : ℕ) : ℝ) / (M : ℝ)
        have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
        have hθ1 : θ ≤ 1 := by
          dsimp [θ]
          rw [div_le_one hM_pos]
          exact_mod_cast Nat.sub_le M k
        have hrew_θ : ((M - k : ℕ) : ℝ) * (-((α + β * (k : ℝ)) / (M : ℝ))) =
            -(θ * α) + θ * ((-β) * (k : ℝ)) := by
          dsimp [θ]; field_simp [hM_pos.ne']; ring
        have hpart1 : -(θ * α) ≤ |α| := by
          have h1 : -(θ * α) ≤ |θ * α| := neg_le_abs _
          rw [abs_mul, abs_of_nonneg hθ0] at h1
          exact h1.trans (mul_le_of_le_one_left (abs_nonneg α) hθ1)
        have hpart2 : θ * ((-β) * (k : ℝ)) ≤ (-β) * (k : ℝ) := by
          have hnegβ : 0 ≤ (-β) * (k : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg k)
          exact mul_le_of_le_one_left hnegβ hθ1
        rw [hrew_θ]
        linarith
      have hchoose_le := choose_div_pow_le_inv_factorial M k hM_ge1
      have hfront_le :
          |(M.choose k : ℝ) * (α / (M : ℝ)) * ((α + β * (k : ℝ)) / (M : ℝ)) ^ m| ≤
            |α| * ((|α| + |β| * (k : ℝ)) ^ m / (k.factorial : ℝ)) := by
        rw [abs_mul, abs_mul, Nat.abs_cast, abs_div, Nat.abs_cast, abs_pow, abs_div, Nat.abs_cast]
        have hrew_M :
            (M.choose k : ℝ) * (|α| / (M : ℝ)) * (|α + β * (k : ℝ)| / (M : ℝ)) ^ m =
              ((M.choose k : ℝ) / (M : ℝ) ^ k) * (|α| * |α + β * (k : ℝ)| ^ m) := by
          dsimp [k]; rw [div_pow, pow_succ']; field_simp [hM_pos.ne']
        have habs_m : |α + β * (k : ℝ)| ^ m ≤ (|α| + |β| * (k : ℝ)) ^ m := by
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ m
          calc
            |α + β * (k : ℝ)| ≤ |α| + |β * (k : ℝ)| := abs_add_le _ _
            _ = |α| + |β| * (k : ℝ) := by rw [abs_mul, Nat.abs_cast]
        rw [hrew_M]
        calc
          ((M.choose k : ℝ) / (M : ℝ) ^ k) * (|α| * |α + β * (k : ℝ)| ^ m)
            ≤ (1 / (k.factorial : ℝ)) * (|α| * (|α| + |β| * (k : ℝ)) ^ m) :=
              mul_le_mul hchoose_le
                (mul_le_mul_of_nonneg_left habs_m (abs_nonneg α))
                (by positivity) (by positivity)
          _ = |α| * ((|α| + |β| * (k : ℝ)) ^ m / (k.factorial : ℝ)) := by ring
      change |((M.choose k : ℝ) * (α / (M : ℝ)) * ((α + β * (k : ℝ)) / (M : ℝ)) ^ m) *
          (1 - (α + β * (k : ℝ)) / (M : ℝ)) ^ (M - k)| ≤ dom m
      rw [abs_mul, abs_of_pos (pow_pos h1_sub_pos (M - k))]
      exact mul_le_mul hfront_le htail_exp (by positivity) (by positivity)
    · rw [abs_zero]; dsimp [dom]; positivity
  have hpointwise : ∀ m : ℕ,
      Tendsto (fun n : ℕ ↦ term n m) atTop
        (𝓝 ((α * (α + β * ((m + 1 : ℕ) : ℝ)) ^ m / ((m + 1).factorial : ℝ)) *
          Real.exp (-(α + β * ((m + 1 : ℕ) : ℝ))))) := by
    intro m
    let c : ℝ := α + β * ((m + 1 : ℕ) : ℝ)
    have hprod : Tendsto (fun n : ℕ ↦
        ∏ j ∈ Finset.range (m + 1), ((((n + N₀) - j : ℕ) : ℝ) / ((n + N₀ : ℕ) : ℝ)))
        atTop (𝓝 1) := by
      have hprod_aux : ∀ r : ℕ, Tendsto (fun n : ℕ ↦
          ∏ j ∈ Finset.range r, ((((n + N₀) - j : ℕ) : ℝ) / ((n + N₀ : ℕ) : ℝ)))
          atTop (𝓝 1) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          have hlim_j : Tendsto (fun n : ℕ ↦
              ((((n + N₀) - r : ℕ) : ℝ) / ((n + N₀ : ℕ) : ℝ))) atTop (𝓝 1) := by
            have h1 : Tendsto (fun M : ℕ ↦ 1 - (r : ℝ) / (M : ℝ)) atTop (𝓝 (1 - 0)) :=
              tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
            rw [sub_zero] at h1
            refine (h1.comp (tendsto_add_atTop_nat N₀)).congr' ?_
            filter_upwards [eventually_ge_atTop r] with n hn
            have hM_pos : (0 : ℝ) < ((n + N₀ : ℕ) : ℝ) := by positivity
            simp only [Function.comp_apply]
            rw [Nat.cast_sub (by omega : r ≤ n + N₀)]
            field_simp [hM_pos.ne']
          have hmul := ih.mul hlim_j
          rw [mul_one] at hmul
          refine hmul.congr fun n ↦ ?_
          rw [Finset.prod_range_succ]
      exact hprod_aux (m + 1)
    have h1 : Tendsto (fun n : ℕ ↦
        (((n + N₀).choose (m + 1) : ℝ) * (α / ((n + N₀ : ℕ) : ℝ)) *
          (c / ((n + N₀ : ℕ) : ℝ)) ^ m)) atTop
        (𝓝 (α * c ^ m / ((m + 1).factorial : ℝ))) := by
      have hscaled := hprod.const_mul (α * c ^ m / ((m + 1).factorial : ℝ))
      rw [mul_one] at hscaled
      refine hscaled.congr' ?_
      filter_upwards [eventually_ge_atTop (m + 1)] with n hn
      have hM_pos : (0 : ℝ) < ((n + N₀ : ℕ) : ℝ) := by positivity
      have hchoose_prod :
          (((m + 1).factorial : ℕ) : ℝ) * (((n + N₀).choose (m + 1) : ℕ) : ℝ) =
            ∏ j ∈ Finset.range (m + 1), (((n + N₀) - j : ℕ) : ℝ) := by
        have hd := Nat.descFactorial_eq_factorial_mul_choose (n + N₀) (m + 1)
        rw [Nat.descFactorial_eq_prod_range] at hd
        exact_mod_cast hd.symm
      have hprod_div :
          (∏ j ∈ Finset.range (m + 1), ((((n + N₀) - j : ℕ) : ℝ) / ((n + N₀ : ℕ) : ℝ))) =
            (∏ j ∈ Finset.range (m + 1), (((n + N₀) - j : ℕ) : ℝ)) /
              ((n + N₀ : ℕ) : ℝ) ^ (m + 1) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      have hfact_ne : (((m + 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hprod_div, ← hchoose_prod, pow_succ, div_pow]
      field_simp [hfact_ne, hM_pos.ne']
    have h2 : Tendsto (fun n : ℕ ↦
        (1 - c / ((n + N₀ : ℕ) : ℝ)) ^ ((n + N₀) - (m + 1))) atTop (𝓝 (Real.exp (-c))) :=
      (tendsto_one_sub_div_pow_sub_const' c (m + 1)).comp (tendsto_add_atTop_nat N₀)
    refine (h1.mul h2).congr' ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    dsimp [term, c]
    split_ifs with hlt
    · rfl
    · omega
  have htsum_lim := tendsto_tsum_of_abs_dom hdom_summable
    (fun n m ↦ by simpa [Real.norm_eq_abs] using hterm_le_dom n m) hpointwise
  have hlead_lim : Tendsto (fun n : ℕ ↦ (1 - α / ((n + N₀ : ℕ) : ℝ)) ^ (n + N₀))
      atTop (𝓝 (Real.exp (-α))) := by
    have h0 := (tendsto_one_sub_div_pow_sub_const' α 0).comp (tendsto_add_atTop_nat N₀)
    refine h0.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.sub_zero, Nat.cast_add]
  have hsum_eq : ∀ n : ℕ,
      (1 - α / ((n + N₀ : ℕ) : ℝ)) ^ (n + N₀) + ∑' m : ℕ, term n m = 1 := by
    intro n
    have hfin : ∑' m : ℕ, term n m = ∑ m ∈ Finset.range (n + N₀), term n m := by
      refine tsum_eq_sum fun m hm ↦ ?_
      simp only [Finset.mem_range, not_lt] at hm
      dsimp [term]; split_ifs with hlt
      · omega
      · rfl
    rw [hfin]; exact hid n
  have hlim_all := hlead_lim.add htsum_lim
  have hlim_const : Tendsto (fun n : ℕ ↦
      (1 - α / ((n + N₀ : ℕ) : ℝ)) ^ (n + N₀) + ∑' m : ℕ, term n m) atTop (𝓝 1) := by
    simp_rw [hsum_eq]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim_all hlim_const

private lemma abs_abelPowerSum_le_sharp (r : ℕ) {β : ℝ} (hβexp : |β| * Real.exp (1 - β) < 1) :
    ∃ (C ρ : ℝ), 0 ≤ C ∧ |β| < ρ ∧
      ∀ γ : ℝ, |abelPowerSum r γ β| ≤ C * (1 + |γ|) ^ r * Real.exp (|γ| / ρ - γ) := by
  obtain ⟨q, ρ, hq0, hq1, hq_eq, hβ_lt_ρ⟩ := exists_sharp_majorant_params hβexp
  have hρ_pos : 0 < ρ := (abs_nonneg β).trans_lt hβ_lt_ρ
  have hs_geom := summable_one_add_pow_mul_geom r hq0.le hq1
  let T : ℝ := ∑' k : ℕ, (1 + (k : ℝ)) ^ r * q ^ k
  have hT0 : 0 ≤ T := tsum_nonneg fun k ↦ by positivity
  refine ⟨T * (1 + ρ) ^ r, ρ, by positivity, hβ_lt_ρ, fun γ ↦ ?_⟩
  have hs := summable_abelPowerSum_of_abs_mul_exp_lt_one r γ hβexp
  let Kγ : ℝ := (1 + |γ|) ^ r * (1 + ρ) ^ r * Real.exp (|γ| / ρ - γ)
  have hs_dom := hs_geom.mul_left Kγ
  rw [abelPowerSum_def]
  have hle_tsum := abs_tsum_le_tsum_of_abs_le hs hs_dom fun k ↦
    abs_abelTerm_le_sharp_bound r γ hβ_lt_ρ hq_eq k
  rw [Summable.tsum_mul_left Kγ hs_geom] at hle_tsum
  exact hle_tsum.trans_eq (by dsimp [Kγ, T]; ring)

private lemma summable_shifted_abelPowerSum (r s : ℕ) (α : ℝ) {β : ℝ} (hβ1 : |β| < 1)
    (hβexp : |β| * Real.exp (1 - β) < 1) :
    Summable fun N : ℕ ↦
      |β| ^ N * (1 + |α + (N : ℝ) * β|) ^ s * |abelPowerSum r (α + (N : ℝ) * β) β| := by
  obtain ⟨C, ρ, hC0, hβ_lt_ρ, hbound⟩ := abs_abelPowerSum_le_sharp r hβexp
  have hρ_pos : 0 < ρ := (abs_nonneg β).trans_lt hβ_lt_ρ
  let q₀ : ℝ := |β| * Real.exp (1 - β)
  have hq₀0 : 0 ≤ q₀ := by dsimp [q₀]; positivity
  have hq₀1 : q₀ < 1 := hβexp
  let M : ℝ := C * (1 + |α|) ^ (r + s) * Real.exp (|α| / ρ - α)
  have hdom := (summable_one_add_pow_mul_geom (r + s) hq₀0 hq₀1).mul_left M
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun N ↦ ?_) hdom
  have hγ_le : 1 + |α + (N : ℝ) * β| ≤ (1 + |α|) * (1 + (N : ℝ)) := by
    have h1 : |α + (N : ℝ) * β| ≤ |α| + (N : ℝ) := by
      have habs : |α + (N : ℝ) * β| ≤ |α| + |(N : ℝ) * β| := abs_add_le _ _
      rw [abs_mul, Nat.abs_cast] at habs
      exact habs.trans (add_le_add_right (mul_le_of_le_one_right (Nat.cast_nonneg N) hβ1.le) _)
    nlinarith [abs_nonneg α, Nat.cast_nonneg (α := ℝ) N,
      mul_nonneg (abs_nonneg α) (Nat.cast_nonneg (α := ℝ) N)]
  have hexp_le : |α + (N : ℝ) * β| / ρ - (α + (N : ℝ) * β) ≤
      (|α| / ρ - α) + (N : ℝ) * (1 - β) := by
    have habs : |α + (N : ℝ) * β| ≤ |α| + (N : ℝ) * |β| := by
      calc
        |α + (N : ℝ) * β| ≤ |α| + |(N : ℝ) * β| := abs_add_le _ _
        _ = |α| + (N : ℝ) * |β| := by rw [abs_mul, Nat.abs_cast]
    have hdiv : |α + (N : ℝ) * β| / ρ ≤ |α| / ρ + (N : ℝ) * (|β| / ρ) := by
      calc
        |α + (N : ℝ) * β| / ρ ≤ (|α| + (N : ℝ) * |β|) / ρ :=
          div_le_div_of_nonneg_right habs hρ_pos.le
        _ = |α| / ρ + (N : ℝ) * (|β| / ρ) := by ring
    have hrat : |β| / ρ ≤ 1 := (div_le_one hρ_pos).mpr hβ_lt_ρ.le
    linarith [mul_le_mul_of_nonneg_left hrat (Nat.cast_nonneg N)]
  have hb := hbound (α + (N : ℝ) * β)
  calc
    |β| ^ N * (1 + |α + (N : ℝ) * β|) ^ s * |abelPowerSum r (α + (N : ℝ) * β) β|
      ≤ |β| ^ N * ((1 + |α|) * (1 + (N : ℝ))) ^ s *
          (C * ((1 + |α|) * (1 + (N : ℝ))) ^ r *
            Real.exp ((|α| / ρ - α) + (N : ℝ) * (1 - β))) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hγ_le s) (by positivity))
          (hb.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hγ_le r) hC0)
            (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)))
          (abs_nonneg _) (by positivity)
    _ = M * ((1 + (N : ℝ)) ^ (r + s) * q₀ ^ N) := by
        dsimp [M, q₀]
        rw [Real.exp_add, Real.exp_nat_mul, mul_pow, mul_pow, mul_pow, pow_add, pow_add]
        ring

private lemma abelPowerSum_zero_eq_inv_one_sub_of_neg (α : ℝ) {β : ℝ} (hβ_neg : β < 0)
    (hβ1 : |β| < 1) (hβexp : |β| * Real.exp (1 - β) < 1) :
    abelPowerSum 0 α β = (1 - β)⁻¹ := by
  have hrel : ∀ γ : ℝ, abelPowerSum 0 γ β - β * abelPowerSum 0 (γ + β) β = 1 := by
    intro γ
    have hsum0 := summable_abelPowerSum_of_abs_mul_exp_lt_one 0 γ hβexp
    rw [abelPowerSum_def, hsum0.tsum_eq_zero_add]
    have hterm0 : ((γ + β * (0 : ℕ)) ^ (0 + 0) / ((0 : ℕ).factorial : ℝ)) *
        Real.exp (-(γ + β * (0 : ℕ))) = Real.exp (-γ) := by simp
    rw [hterm0]
    have hjain := jain_weight_sum_eq_one_of_neg γ hβ_neg hβ1 hβexp
    let u₁ : ℕ → ℝ := fun m ↦
      (γ * (γ + β * ((m + 1 : ℕ) : ℝ)) ^ m / ((m + 1).factorial : ℝ)) *
        Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ)))
    let u₂ : ℕ → ℝ := fun m ↦
      β * (((γ + β) + β * (m : ℝ)) ^ (m + 0) / (m.factorial : ℝ)) *
        Real.exp (-((γ + β) + β * (m : ℝ)))
    have hu₂ : Summable u₂ := by
      refine ((summable_abelPowerSum_of_abs_mul_exp_lt_one 0 (γ + β) hβexp).mul_left β).congr
        fun m ↦ ?_
      dsimp [u₂]; ring
    have hu₁ : Summable u₁ := by
      have hshift_sum : Summable fun m : ℕ ↦
          ((γ + β * ((m + 1 : ℕ) : ℝ)) ^ (m + 1 + 0) / ((m + 1).factorial : ℝ)) *
            Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ))) :=
        (summable_nat_add_iff 1).mpr hsum0
      have hdiff : (fun m : ℕ ↦
          ((γ + β * ((m + 1 : ℕ) : ℝ)) ^ (m + 1 + 0) / ((m + 1).factorial : ℝ)) *
            Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ))) - u₂ m) = u₁ := by
        ext m; dsimp [u₁, u₂]
        have hfact : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ m
        have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hfact, show γ + β * ((m + 1 : ℕ) : ℝ) = (γ + β) + β * (m : ℝ) by push_cast; ring,
          pow_succ]
        field_simp [hm_ne]; push_cast; ring
      rw [← hdiff]
      exact hshift_sum.sub hu₂
    have hsplit : (∑' m : ℕ,
        ((γ + β * ((m + 1 : ℕ) : ℝ)) ^ (m + 1 + 0) / ((m + 1).factorial : ℝ)) *
          Real.exp (-(γ + β * ((m + 1 : ℕ) : ℝ)))) =
        (∑' m : ℕ, u₁ m) + (∑' m : ℕ, u₂ m) := by
      rw [← Summable.tsum_add hu₁ hu₂]
      congr 1; ext m; dsimp [u₁, u₂]
      have hfact : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ m
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hfact, show γ + β * ((m + 1 : ℕ) : ℝ) = (γ + β) + β * (m : ℝ) by push_cast; ring,
        pow_succ]
      field_simp [hm_ne]; push_cast; ring
    rw [hsplit, ← add_assoc, hjain]
    have hu₂_eq : ∑' m : ℕ, u₂ m = β * abelPowerSum 0 (γ + β) β := by
      rw [abelPowerSum_def,
        ← Summable.tsum_mul_left _ (summable_abelPowerSum_of_abs_mul_exp_lt_one 0 (γ + β) hβexp)]
      congr 1; ext m; dsimp [u₂]; ring
    rw [hu₂_eq, add_sub_cancel_right]
  have hiter : ∀ N : ℕ,
      abelPowerSum 0 α β =
        (∑ j ∈ Finset.range N, β ^ j) + β ^ N * abelPowerSum 0 (α + (N : ℝ) * β) β := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep := hrel (α + (N : ℝ) * β)
      have harg : α + (N : ℝ) * β + β = α + ((N + 1 : ℕ) : ℝ) * β := by push_cast; ring
      rw [harg] at hstep
      have hsub : abelPowerSum 0 (α + (N : ℝ) * β) β =
          1 + β * abelPowerSum 0 (α + ((N + 1 : ℕ) : ℝ) * β) β := by linarith
      rw [hsub, pow_succ']; ring
  have hlim_geom : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, β ^ j) atTop (𝓝 ((1 - β)⁻¹)) :=
    (hasSum_geometric_of_abs_lt_one hβ1).tendsto_sum_nat
  have hlim_rem :
      Tendsto (fun N : ℕ ↦ β ^ N * abelPowerSum 0 (α + (N : ℝ) * β) β) atTop (𝓝 0) := by
    have hmaj := (summable_shifted_abelPowerSum 0 0 α hβ1 hβexp).tendsto_atTop_zero
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hmaj)
    intro N
    rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_zero, mul_one]
  have hlim_all := hlim_geom.add hlim_rem
  rw [add_zero] at hlim_all
  have hlim_eq : Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range N, β ^ j) + β ^ N * abelPowerSum 0 (α + (N : ℝ) * β) β)
      atTop (𝓝 (abelPowerSum 0 α β)) := by
    simp_rw [← hiter]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim_eq hlim_all

/-- Repaired identity Eq. `(1.5)` on the sharp Lagrange-inversion domain:
`S(0, α, β) = (1 - β)⁻¹` for `0 ≤ α`, `|β| < 1`, and `|β| * Real.exp (1 - β) < 1`. -/
theorem abelPowerSum_zero_eq_inv_one_sub_of_abs_mul_exp_lt_one {α β : ℝ} (hα : 0 ≤ α)
    (hβ1 : |β| < 1) (hβexp : |β| * Real.exp (1 - β) < 1) :
    abelPowerSum 0 α β = (1 - β)⁻¹ := by
  rcases lt_or_ge β 0 with hneg | hnonneg
  · exact abelPowerSum_zero_eq_inv_one_sub_of_neg α hneg hβ1 hβexp
  · exact abelPowerSum_zero_eq_inv_one_sub hα hnonneg (abs_lt.mp hβ1).2

/-- Repaired basis-weight normalization `∑' k, patelWeight β α k = 1` on the sharp
Lagrange-inversion domain `0 ≤ α`, `|β| < 1`, and `|β| * Real.exp (1 - β) < 1`. -/
theorem tsum_patelWeight_eq_one_of_abs_mul_exp_lt_one {α β : ℝ} (hα : 0 ≤ α)
    (hβ1 : |β| < 1) (hβexp : |β| * Real.exp (1 - β) < 1) :
    ∑' k : ℕ, patelWeight β α k = 1 := by
  have hsum := summable_abelPowerSum_of_abs_mul_exp_lt_one 0 α hβexp
  have hrew : ∑' k : ℕ, patelWeight β α k = (1 - β) * abelPowerSum 0 α β := by
    rw [abelPowerSum_def, ← Summable.tsum_mul_left _ hsum]
    congr 1; ext k; rw [patelWeight_def]; ring
  rw [hrew, abelPowerSum_zero_eq_inv_one_sub_of_abs_mul_exp_lt_one hα hβ1 hβexp]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr (abs_lt.mp hβ1).2.ne')

private lemma abelPowerSum_eq_tsum_of_neg (r : ℕ) (α : ℝ) {β : ℝ}
    (hβ1 : |β| < 1) (hβexp : |β| * Real.exp (1 - β) < 1) :
    abelPowerSum (r + 1) α β =
      ∑' k : ℕ, β ^ k * (α + (k : ℝ) * β) * abelPowerSum r (α + (k : ℝ) * β) β := by
  have hiter : ∀ N : ℕ,
      abelPowerSum (r + 1) α β =
        (∑ k ∈ Finset.range N, β ^ k * (α + (k : ℝ) * β) * abelPowerSum r (α + (k : ℝ) * β) β) +
          β ^ N * abelPowerSum (r + 1) (α + (N : ℝ) * β) β := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep := abelPowerSum_step_of_abs_mul_exp_lt_one r (α + (N : ℝ) * β) hβexp
      have harg : α + (N : ℝ) * β + β = α + ((N + 1 : ℕ) : ℝ) * β := by push_cast; ring
      rw [harg] at hstep
      rw [hstep, pow_succ']; ring
  have hrem_tendsto :
      Tendsto (fun N : ℕ ↦ β ^ N * abelPowerSum (r + 1) (α + (N : ℝ) * β) β) atTop (𝓝 0) := by
    have hmaj := (summable_shifted_abelPowerSum (r + 1) 0 α hβ1 hβexp).tendsto_atTop_zero
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hmaj)
    intro N
    rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_zero, mul_one]
  have hsummable_rhs :
      Summable fun k : ℕ ↦ β ^ k * (α + (k : ℝ) * β) * abelPowerSum r (α + (k : ℝ) * β) β := by
    have hdom := summable_shifted_abelPowerSum r 1 α hβ1 hβexp
    refine Summable.of_norm_bounded hdom fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, pow_one]
    have hle : |α + (k : ℝ) * β| ≤ 1 + |α + (k : ℝ) * β| := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (pow_nonneg (abs_nonneg β) k))
      (abs_nonneg _)
  have hall := hsummable_rhs.hasSum.tendsto_sum_nat.add hrem_tendsto
  rw [add_zero] at hall
  have hconst : Tendsto (fun N : ℕ ↦
      (∑ k ∈ Finset.range N, β ^ k * (α + (k : ℝ) * β) * abelPowerSum r (α + (k : ℝ) * β) β) +
        β ^ N * abelPowerSum (r + 1) (α + (N : ℝ) * β) β)
      atTop (𝓝 (abelPowerSum (r + 1) α β)) := by
    simp_rw [← hiter]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hconst hall

/-- Repaired **Lemma 1** on the sharp Lagrange-inversion domain:
`S(r + 1, α, β) = ∑' k, β ^ k * (α + k * β) * S(r, α + k * β, β)` for `0 ≤ α`, `|β| < 1`, and
`|β| * Real.exp (1 - β) < 1`. -/
theorem abelPowerSum_eq_tsum_of_abs_mul_exp_lt_one (r : ℕ) {α β : ℝ} (_hα : 0 ≤ α)
    (hβ1 : |β| < 1) (hβexp : |β| * Real.exp (1 - β) < 1) :
    abelPowerSum (r + 1) α β =
      ∑' k : ℕ, β ^ k * (α + (k : ℝ) * β) * abelPowerSum r (α + (k : ℝ) * β) β :=
  abelPowerSum_eq_tsum_of_neg r α hβ1 hβexp

/-! ### Signed geometric power sums and sharp-domain closed forms for `S(1)` through `S(4)` -/

private lemma summable_nat_pow_mul_geom_abs (m : ℕ) {β : ℝ} (hβ1 : |β| < 1) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ m * β ^ k := by
  simpa using summable_pow_mul_geometric_of_norm_lt_one m (by rwa [Real.norm_eq_abs])

private lemma tsum_poly4_geom {β : ℝ} (hβ1 : |β| < 1) (a0 a1 a2 a3 a4 : ℝ) (f : ℕ → ℝ)
    (hf : ∀ k : ℕ, f k = a0 * β ^ k + a1 * ((k : ℝ) * β ^ k) +
      a2 * ((k : ℝ) ^ 2 * β ^ k) + a3 * ((k : ℝ) ^ 3 * β ^ k) +
      a4 * ((k : ℝ) ^ 4 * β ^ k)) :
    (∑' k : ℕ, f k) =
      a0 * (∑' k : ℕ, β ^ k) + a1 * (∑' k : ℕ, (k : ℝ) * β ^ k) +
        a2 * (∑' k : ℕ, (k : ℝ) ^ 2 * β ^ k) +
        a3 * (∑' k : ℕ, (k : ℝ) ^ 3 * β ^ k) +
        a4 * (∑' k : ℕ, (k : ℝ) ^ 4 * β ^ k) := by
  have h0 := summable_geometric_of_abs_lt_one hβ1
  have h1 : Summable fun k : ℕ ↦ (k : ℝ) * β ^ k := by
    simpa using summable_nat_pow_mul_geom_abs 1 hβ1
  have h2 := summable_nat_pow_mul_geom_abs 2 hβ1
  have h3 := summable_nat_pow_mul_geom_abs 3 hβ1
  have h4 := summable_nat_pow_mul_geom_abs 4 hβ1
  have s0 := h0.mul_left a0
  have s1 := h1.mul_left a1
  have s2 := h2.mul_left a2
  have s3 := h3.mul_left a3
  have s4 := h4.mul_left a4
  rw [← Summable.tsum_mul_left a0 h0, ← Summable.tsum_mul_left a1 h1,
    ← Summable.tsum_mul_left a2 h2, ← Summable.tsum_mul_left a3 h3,
    ← Summable.tsum_mul_left a4 h4, ← Summable.tsum_add s0 s1,
    ← Summable.tsum_add (s0.add s1) s2, ← Summable.tsum_add ((s0.add s1).add s2) s3,
    ← Summable.tsum_add (((s0.add s1).add s2).add s3) s4]
  congr 1; ext k; exact hf k

private lemma tsum_geom_zero_abs {β : ℝ} (hβ1 : |β| < 1) :
    ∑' k : ℕ, β ^ k = (1 - β)⁻¹ :=
  tsum_geometric_of_abs_lt_one hβ1

private lemma tsum_geom_one_abs {β : ℝ} (hβ1 : |β| < 1) :
    ∑' k : ℕ, (k : ℝ) * β ^ k = β / (1 - β) ^ 2 := by
  have h1 : Summable fun k : ℕ ↦ (k : ℝ) * β ^ k := by
    simpa using summable_nat_pow_mul_geom_abs 1 hβ1
  have hrew := tsum_poly4_geom hβ1 β β 0 0 0
    (fun k ↦ ((k + 1 : ℕ) : ℝ) * β ^ (k + 1))
    (fun k ↦ by push_cast; rw [pow_succ']; ring)
  simp only [zero_mul, add_zero] at hrew
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hβ1).2.ne'
  have heq := h1.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_mul, zero_add] at heq
  rw [hrew, tsum_geom_zero_abs hβ1] at heq
  rw [eq_div_iff (pow_ne_zero 2 hne)]
  have hlin : (1 - β) * (∑' k : ℕ, (k : ℝ) * β ^ k) = β * (1 - β)⁻¹ := by linarith
  calc
    (∑' k : ℕ, (k : ℝ) * β ^ k) * (1 - β) ^ 2
      = ((1 - β) * (∑' k : ℕ, (k : ℝ) * β ^ k)) * (1 - β) := by ring
    _ = (β * (1 - β)⁻¹) * (1 - β) := by rw [hlin]
    _ = β := by field_simp [hne]

private lemma tsum_geom_two_abs {β : ℝ} (hβ1 : |β| < 1) :
    ∑' k : ℕ, (k : ℝ) ^ 2 * β ^ k = β * (1 + β) / (1 - β) ^ 3 := by
  have heq := (summable_nat_pow_mul_geom_abs 2 hβ1).tsum_eq_zero_add
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_add] at heq
  have hrew := tsum_poly4_geom hβ1 β (2 * β) β 0 0
    (fun k ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * β ^ (k + 1))
    (fun k ↦ by push_cast; rw [pow_succ']; ring)
  simp only [zero_mul, add_zero] at hrew
  rw [hrew, tsum_geom_one_abs hβ1, tsum_geom_zero_abs hβ1] at heq
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hβ1).2.ne'
  rw [eq_div_iff (pow_ne_zero 3 hne)]
  have hlin : (1 - β) * (∑' k : ℕ, (k : ℝ) ^ 2 * β ^ k) =
      2 * β * (β / (1 - β) ^ 2) + β * (1 - β)⁻¹ := by linarith
  calc
    (∑' k : ℕ, (k : ℝ) ^ 2 * β ^ k) * (1 - β) ^ 3
      = ((1 - β) * (∑' k : ℕ, (k : ℝ) ^ 2 * β ^ k)) * (1 - β) ^ 2 := by ring
    _ = (2 * β * (β / (1 - β) ^ 2) + β * (1 - β)⁻¹) * (1 - β) ^ 2 := by rw [hlin]
    _ = β * (1 + β) := by field_simp [hne]; ring

private lemma tsum_geom_three_abs {β : ℝ} (hβ1 : |β| < 1) :
    ∑' k : ℕ, (k : ℝ) ^ 3 * β ^ k = β * (1 + 4 * β + β ^ 2) / (1 - β) ^ 4 := by
  have heq := (summable_nat_pow_mul_geom_abs 3 hβ1).tsum_eq_zero_add
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_add] at heq
  have hrew := tsum_poly4_geom hβ1 β (3 * β) (3 * β) β 0
    (fun k ↦ ((k + 1 : ℕ) : ℝ) ^ 3 * β ^ (k + 1))
    (fun k ↦ by push_cast; rw [pow_succ']; ring)
  simp only [zero_mul, add_zero] at hrew
  rw [hrew, tsum_geom_two_abs hβ1, tsum_geom_one_abs hβ1, tsum_geom_zero_abs hβ1] at heq
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hβ1).2.ne'
  rw [eq_div_iff (pow_ne_zero 4 hne)]
  have hlin : (1 - β) * (∑' k : ℕ, (k : ℝ) ^ 3 * β ^ k) =
      3 * β * (β * (1 + β) / (1 - β) ^ 3) + 3 * β * (β / (1 - β) ^ 2) + β * (1 - β)⁻¹ := by
    linarith
  calc
    (∑' k : ℕ, (k : ℝ) ^ 3 * β ^ k) * (1 - β) ^ 4
      = ((1 - β) * (∑' k : ℕ, (k : ℝ) ^ 3 * β ^ k)) * (1 - β) ^ 3 := by ring
    _ = (3 * β * (β * (1 + β) / (1 - β) ^ 3) + 3 * β * (β / (1 - β) ^ 2) + β * (1 - β)⁻¹) *
          (1 - β) ^ 3 := by rw [hlin]
    _ = β * (1 + 4 * β + β ^ 2) := by field_simp [hne]; ring

private lemma tsum_geom_four_abs {β : ℝ} (hβ1 : |β| < 1) :
    ∑' k : ℕ, (k : ℝ) ^ 4 * β ^ k =
      β * (1 + 11 * β + 11 * β ^ 2 + β ^ 3) / (1 - β) ^ 5 := by
  have heq := (summable_nat_pow_mul_geom_abs 4 hβ1).tsum_eq_zero_add
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_add] at heq
  have hrew := tsum_poly4_geom hβ1 β (4 * β) (6 * β) (4 * β) β
    (fun k ↦ ((k + 1 : ℕ) : ℝ) ^ 4 * β ^ (k + 1))
    (fun k ↦ by push_cast; rw [pow_succ']; ring)
  rw [hrew, tsum_geom_three_abs hβ1, tsum_geom_two_abs hβ1, tsum_geom_one_abs hβ1,
    tsum_geom_zero_abs hβ1] at heq
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hβ1).2.ne'
  rw [eq_div_iff (pow_ne_zero 5 hne)]
  have hlin : (1 - β) * (∑' k : ℕ, (k : ℝ) ^ 4 * β ^ k) =
      4 * β * (β * (1 + 4 * β + β ^ 2) / (1 - β) ^ 4) +
        6 * β * (β * (1 + β) / (1 - β) ^ 3) + 4 * β * (β / (1 - β) ^ 2) + β * (1 - β)⁻¹ := by
    linarith
  calc
    (∑' k : ℕ, (k : ℝ) ^ 4 * β ^ k) * (1 - β) ^ 5
      = ((1 - β) * (∑' k : ℕ, (k : ℝ) ^ 4 * β ^ k)) * (1 - β) ^ 4 := by ring
    _ = (4 * β * (β * (1 + 4 * β + β ^ 2) / (1 - β) ^ 4) +
          6 * β * (β * (1 + β) / (1 - β) ^ 3) + 4 * β * (β / (1 - β) ^ 2) +
          β * (1 - β)⁻¹) * (1 - β) ^ 4 := by rw [hlin]
    _ = β * (1 + 11 * β + 11 * β ^ 2 + β ^ 3) := by field_simp [hne]; ring

private lemma abelPowerSum_one_of_neg (α : ℝ) {β : ℝ} (hβ_neg : β < 0) (hβ1 : |β| < 1)
    (hβexp : |β| * Real.exp (1 - β) < 1) :
    abelPowerSum 1 α β = α / (1 - β) ^ 2 + β ^ 2 / (1 - β) ^ 3 := by
  rw [abelPowerSum_eq_tsum_of_neg 0 α hβ1 hβexp]
  have hrew := tsum_poly4_geom hβ1 (α * (1 - β)⁻¹) (β * (1 - β)⁻¹) 0 0 0
    (fun k ↦ β ^ k * (α + (k : ℝ) * β) * abelPowerSum 0 (α + (k : ℝ) * β) β)
    (fun k ↦ by
      rw [abelPowerSum_zero_eq_inv_one_sub_of_neg (α + (k : ℝ) * β) hβ_neg hβ1 hβexp]; ring)
  simp only [zero_mul, add_zero] at hrew
  rw [hrew, tsum_geom_zero_abs hβ1, tsum_geom_one_abs hβ1]
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hβ1).2.ne'
  field_simp [hne]

/-- Repaired closed form of `S(1, α, β)` on the sharp Lagrange-inversion domain:
`0 ≤ α`, `|β| < 1`, and `|β| * Real.exp (1 - β) < 1`. -/
theorem abelPowerSum_one_of_abs_mul_exp_lt_one {α β : ℝ} (hα : 0 ≤ α)
    (hβ1 : |β| < 1) (hβexp : |β| * Real.exp (1 - β) < 1) :
    abelPowerSum 1 α β = α / (1 - β) ^ 2 + β ^ 2 / (1 - β) ^ 3 := by
  rcases lt_or_ge β 0 with hneg | hnonneg
  · exact abelPowerSum_one_of_neg α hneg hβ1 hβexp
  · exact abelPowerSum_one hα hnonneg (abs_lt.mp hβ1).2

private lemma abelPowerSum_two_of_neg (α : ℝ) {β : ℝ} (hβ_neg : β < 0) (hβ1 : |β| < 1)
    (hβexp : |β| * Real.exp (1 - β) < 1) :
    abelPowerSum 2 α β =
      α ^ 2 / (1 - β) ^ 3 + 3 * α * β ^ 2 / (1 - β) ^ 4 + β ^ 3 * (1 + 2 * β) / (1 - β) ^ 5 := by
  rw [abelPowerSum_eq_tsum_of_neg 1 α hβ1 hβexp]
  let c0 : ℝ := α ^ 2 / (1 - β) ^ 2 + α * β ^ 2 / (1 - β) ^ 3
  let c1 : ℝ := 2 * α * β / (1 - β) ^ 2 + β ^ 3 / (1 - β) ^ 3
  let c2 : ℝ := β ^ 2 / (1 - β) ^ 2
  have hrew := tsum_poly4_geom hβ1 c0 c1 c2 0 0
    (fun k ↦ β ^ k * (α + (k : ℝ) * β) * abelPowerSum 1 (α + (k : ℝ) * β) β)
    (fun k ↦ by
      rw [abelPowerSum_one_of_neg (α + (k : ℝ) * β) hβ_neg hβ1 hβexp]
      dsimp [c0, c1, c2]; ring)
  simp only [zero_mul, add_zero] at hrew
  rw [hrew, tsum_geom_zero_abs hβ1, tsum_geom_one_abs hβ1, tsum_geom_two_abs hβ1]
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hβ1).2.ne'
  dsimp [c0, c1, c2]; field_simp [hne]; ring

/-- Repaired closed form of `S(2, α, β)` on the sharp Lagrange-inversion domain:
`0 ≤ α`, `|β| < 1`, and `|β| * Real.exp (1 - β) < 1`. -/
theorem abelPowerSum_two_of_abs_mul_exp_lt_one {α β : ℝ} (hα : 0 ≤ α)
    (hβ1 : |β| < 1) (hβexp : |β| * Real.exp (1 - β) < 1) :
    abelPowerSum 2 α β =
      α ^ 2 / (1 - β) ^ 3 + 3 * α * β ^ 2 / (1 - β) ^ 4 + β ^ 3 * (1 + 2 * β) / (1 - β) ^ 5 := by
  rcases lt_or_ge β 0 with hneg | hnonneg
  · exact abelPowerSum_two_of_neg α hneg hβ1 hβexp
  · exact abelPowerSum_two hα hnonneg (abs_lt.mp hβ1).2

private lemma abelPowerSum_three_of_neg (α : ℝ) {β : ℝ} (hβ_neg : β < 0) (hβ1 : |β| < 1)
    (hβexp : |β| * Real.exp (1 - β) < 1) :
    abelPowerSum 3 α β =
      α ^ 3 / (1 - β) ^ 4 + 6 * α ^ 2 * β ^ 2 / (1 - β) ^ 5 +
        α * β ^ 3 * (4 + 11 * β) / (1 - β) ^ 6 +
        (β ^ 4 + 8 * β ^ 5 + 6 * β ^ 6) / (1 - β) ^ 7 := by
  rw [abelPowerSum_eq_tsum_of_neg 2 α hβ1 hβexp]
  let c0 : ℝ := α ^ 3 / (1 - β) ^ 3 + 3 * α ^ 2 * β ^ 2 / (1 - β) ^ 4 +
    α * β ^ 3 * (1 + 2 * β) / (1 - β) ^ 5
  let c1 : ℝ := 3 * α ^ 2 * β / (1 - β) ^ 3 + 6 * α * β ^ 3 / (1 - β) ^ 4 +
    β ^ 4 * (1 + 2 * β) / (1 - β) ^ 5
  let c2 : ℝ := 3 * α * β ^ 2 / (1 - β) ^ 3 + 3 * β ^ 4 / (1 - β) ^ 4
  let c3 : ℝ := β ^ 3 / (1 - β) ^ 3
  have hrew := tsum_poly4_geom hβ1 c0 c1 c2 c3 0
    (fun k ↦ β ^ k * (α + (k : ℝ) * β) * abelPowerSum 2 (α + (k : ℝ) * β) β)
    (fun k ↦ by
      rw [abelPowerSum_two_of_neg (α + (k : ℝ) * β) hβ_neg hβ1 hβexp]
      dsimp [c0, c1, c2, c3]; ring)
  simp only [zero_mul, add_zero] at hrew
  rw [hrew, tsum_geom_zero_abs hβ1, tsum_geom_one_abs hβ1, tsum_geom_two_abs hβ1,
    tsum_geom_three_abs hβ1]
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hβ1).2.ne'
  dsimp [c0, c1, c2, c3]; field_simp [hne]; ring

/-- Repaired closed form of `S(3, α, β)` on the sharp Lagrange-inversion domain:
`0 ≤ α`, `|β| < 1`, and `|β| * Real.exp (1 - β) < 1`. -/
theorem abelPowerSum_three_of_abs_mul_exp_lt_one {α β : ℝ} (hα : 0 ≤ α)
    (hβ1 : |β| < 1) (hβexp : |β| * Real.exp (1 - β) < 1) :
    abelPowerSum 3 α β =
      α ^ 3 / (1 - β) ^ 4 + 6 * α ^ 2 * β ^ 2 / (1 - β) ^ 5 +
        α * β ^ 3 * (4 + 11 * β) / (1 - β) ^ 6 +
        (β ^ 4 + 8 * β ^ 5 + 6 * β ^ 6) / (1 - β) ^ 7 := by
  rcases lt_or_ge β 0 with hneg | hnonneg
  · exact abelPowerSum_three_of_neg α hneg hβ1 hβexp
  · exact abelPowerSum_three hα hnonneg (abs_lt.mp hβ1).2

private lemma abelPowerSum_four_of_neg (α : ℝ) {β : ℝ} (hβ_neg : β < 0) (hβ1 : |β| < 1)
    (hβexp : |β| * Real.exp (1 - β) < 1) :
    abelPowerSum 4 α β =
      α ^ 4 / (1 - β) ^ 5 + 10 * α ^ 3 * β ^ 2 / (1 - β) ^ 6 +
        5 * α ^ 2 * (2 * β ^ 3 + 7 * β ^ 4) / (1 - β) ^ 7 +
        5 * α * (β ^ 4 + 10 * β ^ 5 + 10 * β ^ 6) / (1 - β) ^ 8 +
        (β ^ 5 + 22 * β ^ 6 + 58 * β ^ 7 + 24 * β ^ 8) / (1 - β) ^ 9 := by
  rw [abelPowerSum_eq_tsum_of_neg 3 α hβ1 hβexp]
  let c0 : ℝ := α ^ 4 / (1 - β) ^ 4 + 6 * α ^ 3 * β ^ 2 / (1 - β) ^ 5 +
    α ^ 2 * β ^ 3 * (4 + 11 * β) / (1 - β) ^ 6 +
    α * (β ^ 4 + 8 * β ^ 5 + 6 * β ^ 6) / (1 - β) ^ 7
  let c1 : ℝ := 4 * α ^ 3 * β / (1 - β) ^ 4 + 18 * α ^ 2 * β ^ 3 / (1 - β) ^ 5 +
    2 * α * β ^ 4 * (4 + 11 * β) / (1 - β) ^ 6 +
    β * (β ^ 4 + 8 * β ^ 5 + 6 * β ^ 6) / (1 - β) ^ 7
  let c2 : ℝ := 6 * α ^ 2 * β ^ 2 / (1 - β) ^ 4 + 18 * α * β ^ 4 / (1 - β) ^ 5 +
    β ^ 5 * (4 + 11 * β) / (1 - β) ^ 6
  let c3 : ℝ := 4 * α * β ^ 3 / (1 - β) ^ 4 + 6 * β ^ 5 / (1 - β) ^ 5
  let c4 : ℝ := β ^ 4 / (1 - β) ^ 4
  have hrew := tsum_poly4_geom hβ1 c0 c1 c2 c3 c4
    (fun k ↦ β ^ k * (α + (k : ℝ) * β) * abelPowerSum 3 (α + (k : ℝ) * β) β)
    (fun k ↦ by
      rw [abelPowerSum_three_of_neg (α + (k : ℝ) * β) hβ_neg hβ1 hβexp]
      dsimp [c0, c1, c2, c3, c4]; ring)
  rw [hrew, tsum_geom_zero_abs hβ1, tsum_geom_one_abs hβ1, tsum_geom_two_abs hβ1,
    tsum_geom_three_abs hβ1, tsum_geom_four_abs hβ1]
  have hne : 1 - β ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hβ1).2.ne'
  dsimp [c0, c1, c2, c3, c4]; field_simp [hne]; ring

/-- Repaired closed form of `S(4, α, β)` on the sharp Lagrange-inversion domain:
`0 ≤ α`, `|β| < 1`, and `|β| * Real.exp (1 - β) < 1`. -/
theorem abelPowerSum_four_of_abs_mul_exp_lt_one {α β : ℝ} (hα : 0 ≤ α)
    (hβ1 : |β| < 1) (hβexp : |β| * Real.exp (1 - β) < 1) :
    abelPowerSum 4 α β =
      α ^ 4 / (1 - β) ^ 5 + 10 * α ^ 3 * β ^ 2 / (1 - β) ^ 6 +
        5 * α ^ 2 * (2 * β ^ 3 + 7 * β ^ 4) / (1 - β) ^ 7 +
        5 * α * (β ^ 4 + 10 * β ^ 5 + 10 * β ^ 6) / (1 - β) ^ 8 +
        (β ^ 5 + 22 * β ^ 6 + 58 * β ^ 7 + 24 * β ^ 8) / (1 - β) ^ 9 := by
  rcases lt_or_ge β 0 with hneg | hnonneg
  · exact abelPowerSum_four_of_neg α hneg hβ1 hβexp
  · exact abelPowerSum_four hα hnonneg (abs_lt.mp hβ1).2

end Papers.arxiv_1904_08635

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koneri Chandrasekran, Devasir John
   Prabhakaran, "Geometric properties of Clausen's Hypergeometric Function
   $_3F_2(a,b,c;d,e;z)$", arXiv:1912.11821, https://arxiv.org/abs/1912.11821v1, DOI:
   https://doi.org/10.7153/jmi-2021-15-66. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1912_11821.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries

/-!
# Unit-Argument Clausen Summation Identities and Refutations for `arXiv:1912.11821v1`

This module formalizes the four unit-argument summation identities of Lemma `lem1eq1` in
Chandrasekran and Prabhakaran (`arXiv:1912.11821v1`), including the sharp parameter repairs for
parts (1) and (4), concrete non-vacuity and counterexample witnesses, and complete standard-axiom
refutations of the divergent identities in parts (2) and (3):

* `lem1eq1_standing_hypotheses_nonvacuous`: joint witness `(1/2, 2, 3)` for the standing
  hypotheses of `lem1eq1`.
* `lem1eq1_part1`, `lem1eq1_part1_witness`, `lem1eq1_part1_counterexample`: sharp repaired
  `(n + 1)` identity under `a < 1` (`0 < b, c`, `b ≠ c`), explicit `(1/2, 2, 3)` sum `24 / 5`, and
  counterexample at `(3/2, 2, 3)` showing `b, c > a - 1` alone is insufficient.
* `lem1eq1_part2_not_summable`, `lem1eq1_part2_disproof`: proof via Euler–Gamma coefficient
  asymptotics that `∑ (n + 1)^2 * clausenTermReal a b c n` diverges for all `a, b, c > 0`,
  refuting part (2).
* `lem1eq1_part3_not_summable`, `lem1eq1_part3_disproof`: comparison divergence of
  `∑ (n + 1)^3 * clausenTermReal a b c n` for all `a, b, c > 0`, refuting part (3).
* `lem1eq1_part4`, `lem1eq1_part4_witness`, `lem1eq1_part4_counterexample`: sharp repaired
  `(n + 1)⁻¹` identity under `a < 3` (`a ∉ {1, 2}`, `0 < b, c`, `b, c ≠ 1`, `b ≠ c`), explicit
  `(1/2, 2, 3)` sum `6 / 5`, and counterexample at `(9/2, 4, 5)`.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_1912_11821

/-! ### Standing Hypotheses Non-Vacuity and Gamma Evaluation Helpers -/

/-- The standing hypotheses `0 < a, b, c`, `a - 1 < b, c`, and `b ≠ c` are jointly satisfied. -/
theorem lem1eq1_standing_hypotheses_nonvacuous :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a - 1 < b ∧ a - 1 < c ∧ b ≠ c :=
  ⟨1 / 2, 2, 3, by norm_num⟩

private lemma gamma_three_halves : Real.Gamma (3 / 2 : ℝ) = 1 / 2 * Real.sqrt Real.pi := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]

private lemma gamma_five_halves : Real.Gamma (5 / 2 : ℝ) = 3 / 4 * Real.sqrt Real.pi := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_three_halves]
  ring

private lemma gamma_seven_halves : Real.Gamma (7 / 2 : ℝ) = 15 / 8 * Real.sqrt Real.pi := by
  rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_five_halves]
  ring

private lemma gamma_three : Real.Gamma (3 : ℝ) = 2 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two, mul_one]

/-! ### Part (1): Repaired `(n + 1)`-Weighted Identity, Witness, and Counterexample -/

/-- Repaired `(n + 1)`-weighted Clausen unit-argument summation identity under the sharp
convergence threshold `a < 1`, together with `0 < b`, `0 < c`, and `b ≠ c`. -/
theorem lem1eq1_part1 {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * clausenTermReal a b c n)
      ((b * c / (c - b)) * Real.Gamma (1 - a) *
        ((1 - b) * Real.Gamma b / Real.Gamma (1 - a + b) -
          (1 - c) * Real.Gamma c / Real.Gamma (1 - a + c))) :=
  hasSum_succ_mul_clausenTermReal ha hb hc hbc

/-- Joint parameter witness `(1/2, 2, 3)` and exact sum `24 / 5` for `lem1eq1_part1`. -/
theorem lem1eq1_part1_witness :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧
      (1 / 2 : ℝ) - 1 < 2 ∧ (1 / 2 : ℝ) - 1 < 3 ∧ (2 : ℝ) ≠ 3 ∧
      HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * clausenTermReal (1 / 2) 2 3 n) (24 / 5) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  have hs := lem1eq1_part1 (a := 1 / 2) (b := 2) (c := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hrhs : (2 * 3 / (3 - 2)) * Real.Gamma (1 - 1 / 2) *
      ((1 - 2) * Real.Gamma 2 / Real.Gamma (1 - 1 / 2 + 2) -
        (1 - 3) * Real.Gamma 3 / Real.Gamma (1 - 1 / 2 + 3)) = (24 / 5 : ℝ) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) + 2 = 5 / 2 by norm_num,
      show (1 / 2 : ℝ) + 3 = 7 / 2 by norm_num,
      Real.Gamma_one_half_eq, Real.Gamma_two, gamma_three, gamma_five_halves, gamma_seven_halves]
    field_simp [hpi]
    norm_num
  rwa [hrhs] at hs

private lemma factorial_le_ascPochhammer_three_halves (n : ℕ) :
    (n.factorial : ℝ) ≤ (ascPochhammer ℝ n).eval (3 / 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm, ascPochhammer_succ_eval]
    refine mul_le_mul ih ?_ (by positivity) ?_
    · push_cast
      linarith
    · exact le_trans (by positivity) ih

/-- Counterexample refuting the literal statement of Part (1) under `b, c > a - 1` alone:
at `(3/2, 2, 3)`, all literal hypotheses hold yet the weighted series diverges. -/
theorem lem1eq1_part1_counterexample :
    ¬ (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a - 1 < b → a - 1 < c → b ≠ c →
      HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * clausenTermReal a b c n)
        ((b * c / (c - b)) * Real.Gamma (1 - a) *
          ((1 - b) * Real.Gamma b / Real.Gamma (1 - a + b) -
            (1 - c) * Real.Gamma c / Real.Gamma (1 - a + c)))) := by
  intro h
  have hs := (h (3 / 2) 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).summable
  have hle : ∀ n : ℕ, (3 : ℝ) / ((n : ℝ) + 3) ≤
      ((n : ℝ) + 1) * clausenTermReal (3 / 2) 2 3 n := by
    intro n
    rw [clausenTermReal_eq_mul_div (3 / 2) (by norm_num) (by norm_num) n, mul_div_assoc']
    have hden_pos : 0 < (2 + (n : ℝ)) * (3 + (n : ℝ)) * (n.factorial : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have h1 : (2 + (n : ℝ)) * (n.factorial : ℝ) ≤
        2 * ((n : ℝ) + 1) * (ascPochhammer ℝ n).eval (3 / 2) := by
      refine mul_le_mul ?_ (factorial_le_ascPochhammer_three_halves n) (by positivity) ?_
      · linarith [Nat.cast_nonneg (α := ℝ) n]
      · positivity
    have h2 : 3 * ((n : ℝ) + 3) * ((2 + (n : ℝ)) * (n.factorial : ℝ)) ≤
        3 * ((n : ℝ) + 3) * (2 * ((n : ℝ) + 1) * (ascPochhammer ℝ n).eval (3 / 2)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hsum3 : Summable (fun n : ℕ ↦ (3 : ℝ) / ((n : ℝ) + 3)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hs
  have hsum1 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) := by
    refine (hsum3.mul_left (3 : ℝ)⁻¹).congr fun n ↦ ?_
    rw [mul_div_assoc', inv_mul_cancel₀ (by norm_num)]
  have hharm : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
    rw [← summable_nat_add_iff 3]
    simpa [Nat.cast_add] using hsum1
  exact Real.not_summable_one_div_natCast hharm

/-! ### Part (2): Divergence and Refutation of `(n + 1)^2`-Weighted Series -/

/-- For all `a, b, c > 0`, the `(n + 1)^2`-weighted Clausen series fails to be summable. -/
theorem lem1eq1_part2_not_summable {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * clausenTermReal a b c n) := by
  intro hs
  let ua : Fin 3 → ℂ := ![(a : ℂ), (b : ℂ), (c : ℂ)]
  let lb : Fin 2 → ℂ := ![(b : ℂ) + 1, (c : ℂ) + 1]
  have ha_all : ∀ (i : Fin 3) (m : ℕ), ua i ≠ -(m : ℂ) := by
    intro i m hm
    fin_cases i <;> dsimp [ua] at hm <;>
      have hre := congrArg Complex.re hm <;>
      rw [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre <;>
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb_nr : Hypergeometric.NonResonantLower lb :=
    nonResonantLower_succ_of_gt_neg_one (by linarith) (by linarith)
  have heq := Hypergeometric.isEquivalent_generalizedCoeff_one ua ha_all hb_nr
  let C : ℂ := (∏ j : Fin 2, Complex.Gamma (lb j)) / ∏ i : Fin 3, Complex.Gamma (ua i)
  have hGb_ne : (∏ j : Fin 2, Complex.Gamma (lb j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.Gamma_ne_zero_of_re_pos ?_
    fin_cases j <;> dsimp [lb] <;> linarith
  have hGa_ne : (∏ i : Fin 3, Complex.Gamma (ua i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.Gamma_ne_zero_of_re_pos ?_
    fin_cases i <;> dsimp [ua]
    · exact ha
    · exact hb
    · exact hc
  have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr (div_ne_zero hGb_ne hGa_ne)
  have hexp : (-Hypergeometric.balanceExcess ua lb - 1).re = a - 3 := by
    rw [Hypergeometric.balanceExcess_def, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [ua, lb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Complex.sub_re, Complex.neg_re, Complex.add_re,
      Complex.ofReal_re, Complex.one_re]
    ring
  have hO_term : (fun n : ℕ ↦ ‖C * (n : ℂ) ^ (-Hypergeometric.balanceExcess ua lb - 1)‖) =O[atTop]
      clausenTermReal a b c := by
    refine heq.symm.isBigO.norm_left.norm_right.congr_right fun n ↦ ?_
    rw [← ofReal_clausenTermReal, Complex.norm_real,
      Real.norm_of_nonneg (clausenTermReal_nonneg ha.le hb hc n)]
  have hO_sq : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 *
        ‖C * (n : ℂ) ^ (-Hypergeometric.balanceExcess ua lb - 1)‖) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * clausenTermReal a b c n :=
    (Asymptotics.isBigO_refl (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop).mul hO_term
  have hO_inv : (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 *
        ‖C * (n : ℂ) ^ (-Hypergeometric.balanceExcess ua lb - 1)‖ := by
    refine Asymptotics.IsBigO.of_bound ‖C‖⁻¹ ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hrhs_nn : 0 ≤ ((n : ℝ) + 1) ^ 2 *
        ‖C * (n : ℂ) ^ (-Hypergeometric.balanceExcess ua lb - 1)‖ := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hrhs_nn, one_div,
      ← Real.rpow_neg_one, norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hexp]
    have hpow : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (a - 3) * (n : ℝ) ^ 2 := by
      have h1 : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (a - 3 + 2) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      rwa [Real.rpow_add hn_pos, Real.rpow_two] at h1
    have hsq : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
      gcongr
      linarith
    have hle1 : (n : ℝ) ^ (-1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (a - 3) := by
      calc (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (a - 3) * (n : ℝ) ^ 2 := hpow
        _ ≤ (n : ℝ) ^ (a - 3) * ((n : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hn_pos.le _)
        _ = ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (a - 3) := mul_comm _ _
    have hcancel : ‖C‖⁻¹ * (((n : ℝ) + 1) ^ 2 * (‖C‖ * (n : ℝ) ^ (a - 3))) =
        ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (a - 3) := by
      rw [show ‖C‖⁻¹ * (((n : ℝ) + 1) ^ 2 * (‖C‖ * (n : ℝ) ^ (a - 3))) =
          (‖C‖⁻¹ * ‖C‖) * (((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (a - 3)) by ring,
        inv_mul_cancel₀ hC_pos.ne', one_mul]
    linarith [hcancel]
  exact Real.not_summable_one_div_natCast (summable_of_isBigO_nat hs (hO_inv.trans hO_sq))

/-- Refutation of the `(n + 1)^2`-weighted summation formula in Part (2). -/
theorem lem1eq1_part2_disproof :
    ¬ (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a - 1 < b → a - 1 < c → b ≠ c →
      HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * clausenTermReal a b c n)
        ((b * c / (c - b)) * Real.Gamma (1 - a) *
          ((1 - b) ^ 2 * Real.Gamma b / Real.Gamma (1 - a + b) -
            (1 - c) ^ 2 * Real.Gamma c / Real.Gamma (1 - a + c)))) := by
  intro h
  have hs := (h (1 / 2) 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).summable
  exact lem1eq1_part2_not_summable (by norm_num) (by norm_num) (by norm_num) hs

/-! ### Part (3): Divergence and Refutation of `(n + 1)^3`-Weighted Series -/

/-- For all `a, b, c > 0`, the `(n + 1)^3`-weighted Clausen series fails to be summable. -/
theorem lem1eq1_part3_not_summable {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 3 * clausenTermReal a b c n) := by
  intro hs
  refine lem1eq1_part2_not_summable ha hb hc
    (Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hs)
  · exact mul_nonneg (by positivity) (clausenTermReal_nonneg ha.le hb hc n)
  · have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
      rw [show ((n : ℝ) + 1) ^ 3 = ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) by ring]
      exact le_mul_of_one_le_right (by positivity) h1
    exact mul_le_mul_of_nonneg_right hpow (clausenTermReal_nonneg ha.le hb hc n)

/-- Refutation of the `(n + 1)^3`-weighted summation formula in Part (3). -/
theorem lem1eq1_part3_disproof :
    ¬ (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a - 1 < b → a - 1 < c → b ≠ c →
      HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 3 * clausenTermReal a b c n)
        ((b * c / (c - b)) * Real.Gamma (1 - a) *
          (((1 - b) ^ 3 - b ^ 2) * Real.Gamma b / Real.Gamma (1 - a + b) -
            ((1 - c) ^ 3 - c ^ 2) * Real.Gamma c / Real.Gamma (1 - a + c)))) := by
  intro h
  have hs := (h (1 / 2) 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).summable
  exact lem1eq1_part3_not_summable (by norm_num) (by norm_num) (by norm_num) hs

/-! ### Part (4): Repaired `(n + 1)⁻¹`-Weighted Identity, Witness, and Counterexample -/

/-- Repaired `(n + 1)⁻¹`-weighted Clausen unit-argument summation identity under the sharp
convergence threshold `a < 3`, together with `a ≠ 1`, `a ≠ 2`, `b ≠ 1`, `c ≠ 1`, `0 < b`,
`0 < c`, and `b ≠ c`. -/
theorem lem1eq1_part4 {a b c : ℝ} (ha : a < 3) (ha1 : a ≠ 1) (ha2 : a ≠ 2) (hb1 : b ≠ 1)
    (hc1 : c ≠ 1) (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c) :
    HasSum (fun n : ℕ ↦ clausenTermReal a b c n / ((n : ℝ) + 1))
      ((b * c / ((a - 1) * (b - 1) * (c - 1))) *
        (Real.Gamma (2 - a) / (c - b) *
          ((c - 1) * Real.Gamma b / Real.Gamma (1 - a + b) -
            (b - 1) * Real.Gamma c / Real.Gamma (1 - a + c)) - 1)) :=
  hasSum_clausenTermReal_div_succ ha ha1 ha2 hb1 hc1 hb hc hbc

/-- Joint parameter witness `(1/2, 2, 3)` and exact sum `6 / 5` for `lem1eq1_part4`. -/
theorem lem1eq1_part4_witness :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 3 ∧ (1 / 2 : ℝ) ≠ 1 ∧ (1 / 2 : ℝ) ≠ 2 ∧
      (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧ (2 : ℝ) ≠ 1 ∧ (3 : ℝ) ≠ 1 ∧
      max 0 ((1 / 2 : ℝ) - 1) < 2 ∧ max 0 ((1 / 2 : ℝ) - 1) < 3 ∧ (2 : ℝ) ≠ 3 ∧
      HasSum (fun n : ℕ ↦ clausenTermReal (1 / 2) 2 3 n / ((n : ℝ) + 1)) (6 / 5) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hs := lem1eq1_part4 (a := 1 / 2) (b := 2) (c := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hrhs : (2 * 3 / ((1 / 2 - 1) * (2 - 1) * (3 - 1))) *
      (Real.Gamma (2 - 1 / 2) / (3 - 2) *
        ((3 - 1) * Real.Gamma 2 / Real.Gamma (1 - 1 / 2 + 2) -
          (2 - 1) * Real.Gamma 3 / Real.Gamma (1 - 1 / 2 + 3)) - 1) = (6 / 5 : ℝ) := by
    rw [show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 + 2 = 5 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 + 3 = 7 / 2 by norm_num,
      gamma_three_halves, Real.Gamma_two, gamma_three, gamma_five_halves, gamma_seven_halves]
    field_simp [hpi]
    norm_num
  rwa [hrhs] at hs

private lemma one_le_clausenTermReal_nine_halves_div_succ (n : ℕ) :
    (1 : ℝ) ≤ clausenTermReal (9 / 2) 4 5 n / ((n : ℝ) + 1) := by
  induction n with
  | zero => rw [clausenTermReal_zero]; norm_num
  | succ k ih =>
    have hratio :
        (clausenTermReal (9 / 2) 4 5 (k + 1) / (((k + 1 : ℕ) : ℝ) + 1)) *
            ((6 + (k : ℝ)) * ((k : ℝ) + 2)) =
          (clausenTermReal (9 / 2) 4 5 k / ((k : ℝ) + 1)) *
            ((9 / 2 + (k : ℝ)) * (4 + (k : ℝ))) := by
      rw [clausenTermReal_eq_mul_div (9 / 2) (by norm_num) (by norm_num) (k + 1),
        clausenTermReal_eq_mul_div (9 / 2) (by norm_num) (by norm_num) k,
        ascPochhammer_succ_eval, Nat.factorial_succ]
      push_cast
      have hden1 : (4 + ((k : ℝ) + 1)) * (5 + ((k : ℝ) + 1)) *
          (((k : ℝ) + 1) * (k.factorial : ℝ)) ≠ 0 := by positivity
      have hden2 : (4 + (k : ℝ)) * (5 + (k : ℝ)) * (k.factorial : ℝ) ≠ 0 := by positivity
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [hden1, hden2, hk1, hk2]
      ring
    have hpoly : (6 + (k : ℝ)) * ((k : ℝ) + 2) ≤ (9 / 2 + (k : ℝ)) * (4 + (k : ℝ)) := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hden_pos : 0 < (6 + (k : ℝ)) * ((k : ℝ) + 2) := by positivity
    have hprod : (6 + (k : ℝ)) * ((k : ℝ) + 2) ≤
        (clausenTermReal (9 / 2) 4 5 (k + 1) / (((k + 1 : ℕ) : ℝ) + 1)) *
          ((6 + (k : ℝ)) * ((k : ℝ) + 2)) := by
      rw [hratio]
      calc (6 + (k : ℝ)) * ((k : ℝ) + 2)
          ≤ (9 / 2 + (k : ℝ)) * (4 + (k : ℝ)) := hpoly
        _ = 1 * ((9 / 2 + (k : ℝ)) * (4 + (k : ℝ))) := (one_mul _).symm
        _ ≤ (clausenTermReal (9 / 2) 4 5 k / ((k : ℝ) + 1)) *
              ((9 / 2 + (k : ℝ)) * (4 + (k : ℝ))) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
    exact le_of_mul_le_mul_right (by linarith) hden_pos

/-- Counterexample refuting the literal statement of Part (4) under `b, c > max 0 (a - 1)` alone:
at `(9/2, 4, 5)`, all literal hypotheses hold yet the terms stay at least `1`. -/
theorem lem1eq1_part4_counterexample :
    ¬ (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ≠ 1 → b ≠ 1 → c ≠ 1 →
      max 0 (a - 1) < b → max 0 (a - 1) < c → b ≠ c →
      HasSum (fun n : ℕ ↦ clausenTermReal a b c n / ((n : ℝ) + 1))
        ((b * c / ((a - 1) * (b - 1) * (c - 1))) *
          (Real.Gamma (2 - a) / (c - b) *
            ((c - 1) * Real.Gamma b / Real.Gamma (1 - a + b) -
              (b - 1) * Real.Gamma c / Real.Gamma (1 - a + c)) - 1))) := by
  intro h
  have hs := h (9 / 2) 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := (hs.summable.tendsto_atTop_zero.eventually (Iio_mem_nhds one_pos)).exists
  exact absurd (one_le_clausenTermReal_nine_halves_div_succ N) (not_le_of_gt hN)

end Papers.arxiv_1912_11821

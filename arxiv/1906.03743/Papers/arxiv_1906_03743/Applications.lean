module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Agrawal, "Coin Theorems and the
   Fourier Expansion", arXiv:1906.03743v1, https://arxiv.org/abs/1906.03743, DOI:
   https://doi.org/10.4086/cjtcs.2020.004. Original paper copyright (c) 2019 Rohit Agrawal,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.Boppana
public import PaperLib.Computability.Circuit.ReadOnceCoin
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_1906_03743.LowBias

import PaperLib.Computability.Circuit.BranchingCoin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1906_03743.HighBias

/-!
# Black-Box Coin Theorem Applications for Read-Once Branching Programs and $\mathsf{AC}^0$

This module formalizes Corollary 2.4, the very-small-bias read-once branching
program coin improvement, and Corollary 3.3 (the Cohen–Ganor–Raz $\mathsf{AC}^0$ coin theorem) from
Rohit Agrawal, *"Coin Theorems and the Fourier Expansion"* (`arXiv:1906.03743v1`), directly on
canonical `Cslib.BranchingPrograms.ReadOnceProgram`
(`PaperLib.BooleanCircuit.ComputableByReadOnceBP`) and
`Cslib.Circuits.Circuit Unbounded.signature n 1` carriers.

## Main definitions

* `Papers.arxiv_1906_03743.majorityThreeROBP`: explicit width-`3` `ReadOnceProgram 3 (Fin 3) Bool`
  computing `Cslib.majority 3`.
* `Papers.arxiv_1906_03743.parityTwoCircuit`: explicit size-`4`, depth-`3` (AND/OR depth `2`)
  `Circuit Unbounded.signature 2 1` computing `Cslib.BitString.parity 2`.

## Main results

* `Papers.arxiv_1906_03743.robp_levelOneNorm_bound_explicit`,
  `Papers.arxiv_1906_03743.robp_levelOneNorm_bound`,
  `Papers.arxiv_1906_03743.robp_totalInfluence_bound`: Corollary 2.4,
  deriving `L_{1,1}(f) ≤ O_w(log_2 n)^{w - 2} + O(1)` for width-`w` read-once branching programs
  from the unconditional general-width ROBP coin theorem
  (`PaperLib.BooleanCircuit.readOnceBP_coin_bound`) under standard Lean axioms.
* `Papers.arxiv_1906_03743.robp_coin_bound_very_small_bias`: small-bias ROBP coin bound without
  additive error (`main.tex` lines 406–412).
* `Papers.arxiv_1906_03743.ac0_coin_theorem`,
  `Papers.arxiv_1906_03743.ac0_coin_theorem_of_two_le_size`: Corollary 3.3 (Cohen–Ganor–Raz
  $\mathsf{AC}^0$ coin theorem), proved under **standard Lean axioms** from Boppana's total
  influence theorem (`PaperLib.Computability.Circuit.Boppana`) and Tal's restriction-closed coin
  theorem (`Papers.arxiv_1906_03743.tal_full_coin_bound_of_restriction_closed`).
* `Papers.arxiv_1906_03743.robp_majorityThree_witness`,
  `Papers.arxiv_1906_03743.ac0_parityTwo_witness`: concrete intended-domain witnesses.

## References

* R. Agrawal, *Coin Theorems and the Fourier Expansion*, `arXiv:1906.03743v1`, Chicago Journal of
  Theoretical Computer Science 2020, Art. 4 (doi:10.4086/cjtcs.2020.004).
-/

public section

namespace Papers.arxiv_1906_03743

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Circuits
open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded
open Finset PaperLib PaperLib.BooleanCircuit PaperLib.BooleanFunction
open scoped BigOperators

/-! ### Corollary 2.4: Width-`w` Read-Once Branching Program Level-1 Bound -/

section ROBPApplication

private lemma three_fourths_rpow_five_logb_two_le {n : ℕ} (hn : 2 ≤ n) :
    (3 / 4 : ℝ) ^ (5 * Real.logb 2 (n : ℝ)) ≤ 1 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
  have hmul : (3 / 4 : ℝ) ^ (5 * Real.logb 2 (n : ℝ)) =
      ((3 / 4 : ℝ) ^ (5 : ℝ)) ^ Real.logb 2 (n : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]
  have hpow5 : (3 / 4 : ℝ) ^ (5 : ℝ) ≤ 1 / 4 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hbase : ((3 / 4 : ℝ) ^ (5 : ℝ)) ^ Real.logb 2 (n : ℝ) ≤
      (1 / 4 : ℝ) ^ Real.logb 2 (n : ℝ) :=
    Real.rpow_le_rpow (by positivity) hpow5 hlog_nonneg
  have h14 : (1 / 4 : ℝ) ^ Real.logb 2 (n : ℝ) = 1 / (n : ℝ) ^ 2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      mul_comm (-2 : ℝ), Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
      hn_pos, Real.rpow_neg hn_pos.le, one_div]
    norm_num
  exact (hmul ▸ hbase).trans_eq h14

private lemma half_one_add_inv_nat_pow_le {n : ℕ} (hn : 2 ≤ n) :
    ((1 + 1 / (n : ℝ)) / 2) ^ (Nat.ceil (5 * Real.logb 2 (n : ℝ))) ≤ 1 / (n : ℝ) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinv_le : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
  have hbase_le : (1 + 1 / (n : ℝ)) / 2 ≤ 3 / 4 := by linarith
  have hbase_pos : 0 ≤ (1 + 1 / (n : ℝ)) / 2 := by positivity
  set k : ℕ := Nat.ceil (5 * Real.logb 2 (n : ℝ))
  calc ((1 + 1 / (n : ℝ)) / 2) ^ k ≤ (3 / 4 : ℝ) ^ k := pow_le_pow_left₀ hbase_pos hbase_le k
    _ = (3 / 4 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast (3 / 4 : ℝ) k).symm
    _ ≤ (3 / 4 : ℝ) ^ (5 * Real.logb 2 (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (Nat.le_ceil _)
    _ ≤ 1 / (n : ℝ) ^ 2 := three_fourths_rpow_five_logb_two_le hn

/-- Explicit quantitative black-box level-`1` Fourier `ℓ₁` bound for width-`w` (`w ≥ 2`) read-once
branching programs on `n` bits:
`levelL1Norm 1 f ≤ ((2 * w) * 7 ^ (w - 2)) * (Real.logb 2 n) ^ (w - 2) + 2`. -/
theorem robp_levelOneNorm_bound_explicit {w n : ℕ} (hw : 2 ≤ w) {f : (Fin n → Bool) → ℝ}
    (hf : ComputableByReadOnceBP w f) :
    levelL1Norm 1 f ≤ ((2 * (w : ℝ)) * 7 ^ (w - 2)) * (Real.logb 2 (n : ℝ)) ^ (w - 2) + 2 := by
  rcases eq_or_lt_of_le hw with rfl | hw3
  · have hl1 := levelOneNorm_le_two_of_computableByReadOnceBP_two hf
    have hpow0 : (Real.logb 2 (n : ℝ)) ^ (2 - 2) = 1 := by simp
    rw [hpow0]
    norm_num
    linarith
  · by_cases hn2 : n < 2
    · have hl1 : levelL1Norm 1 f ≤ 1 := by
        have hsqrt := levelOneNorm_le_sqrt_of_abs_le_one fun x ↦ (hf.abs_eq_one x).le
        rw [Fintype.card_fin] at hsqrt
        have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
        exact hsqrt.trans ((Real.sqrt_le_sqrt hn1).trans_eq Real.sqrt_one)
      have hlog : Real.logb 2 (n : ℝ) = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : n ≤ 1) with rfl | rfl <;> simp
      have hpow : (Real.logb 2 (n : ℝ)) ^ (w - 2) = 0 := by rw [hlog, zero_pow (by omega)]
      rw [hpow, mul_zero, zero_add]
      linarith
    · push Not at hn2
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hlog_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn_ge2
      let ε : ℝ := 1 / (n : ℝ)
      have hε_pos : 0 < ε := by positivity
      have hε1 : ε ≤ 1 := by
        dsimp [ε]
        rw [div_le_one hn_pos]
        exact_mod_cast hn1
      have hε_sqrt : ε ≤ 1 / Real.sqrt n := by
        dsimp [ε]
        refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn_pos) ?_
        calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
      let r : ℕ := Nat.ceil (5 * Real.logb 2 (n : ℝ)) + 1
      have hr1 : 1 ≤ r := Nat.le_add_left 1 _
      have hr_sub : r - 1 = Nat.ceil (5 * Real.logb 2 (n : ℝ)) := by simp [r]
      have hstein : ∀ g : (Fin n → Bool) → ℝ, ComputableByReadOnceBP w g →
          coinAdvantage ε g ≤
            2 * ε * (r : ℝ) ^ (w - 2) +
              2 * (n : ℝ) * ((w - 2 : ℕ) : ℝ) * ((1 + ε) / 2) ^ (r - 1) :=
        fun _ hg ↦ readOnceBP_coin_bound hw hr1 hε_pos.le hε1 hg
      have hl1_raw := levelOneNorm_le_of_coinAdvantage_le_at hn1
        (ℱ := {g | ComputableByReadOnceBP w g})
        (fun _ hg x ↦ (hg.abs_eq_one x).le)
        (exists_fourierCoeff_singleton_eq_abs_of_comp_add_closed fun σ _ hg ↦ hg.comp_add σ)
        hε_pos.ne'
        (by rw [abs_of_pos hε_pos]; exact hε_sqrt)
        (fun g hg ↦ hstein g hg)
        hf
      have hinv_ε : |(2 * ε * (r : ℝ) ^ (w - 2) +
          2 * (n : ℝ) * ((w - 2 : ℕ) : ℝ) * ((1 + ε) / 2) ^ (r - 1)) / ε| =
          2 * (r : ℝ) ^ (w - 2) +
            2 * (n : ℝ) ^ 2 * ((w - 2 : ℕ) : ℝ) * ((1 + ε) / 2) ^ (r - 1) := by
        have hr_nonneg : 0 ≤ 2 * (r : ℝ) ^ (w - 2) +
            2 * (n : ℝ) ^ 2 * ((w - 2 : ℕ) : ℝ) * ((1 + ε) / 2) ^ (r - 1) := by positivity
        have heq : (2 * ε * (r : ℝ) ^ (w - 2) +
            2 * (n : ℝ) * ((w - 2 : ℕ) : ℝ) * ((1 + ε) / 2) ^ (r - 1)) / ε =
            2 * (r : ℝ) ^ (w - 2) +
              2 * (n : ℝ) ^ 2 * ((w - 2 : ℕ) : ℝ) * ((1 + ε) / 2) ^ (r - 1) := by
          dsimp [ε]
          field_simp [hn_pos.ne']
        rw [heq, abs_of_nonneg hr_nonneg]
      have hε_n : |ε| * (n : ℝ) = 1 := by
        rw [abs_of_pos hε_pos]
        dsimp [ε]
        field_simp [hn_pos.ne']
      rw [hinv_ε, hε_n] at hl1_raw
      have hpow_le : ((1 + ε) / 2) ^ (r - 1) ≤ 1 / (n : ℝ) ^ 2 := by
        rw [hr_sub]
        exact half_one_add_inv_nat_pow_le hn2
      have hr_le : (r : ℝ) ≤ 7 * Real.logb 2 (n : ℝ) := by
        have hceil : (Nat.ceil (5 * Real.logb 2 (n : ℝ)) : ℝ) < 5 * Real.logb 2 (n : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hr_cast : (r : ℝ) = (Nat.ceil (5 * Real.logb 2 (n : ℝ)) : ℝ) + 1 := by simp [r]
        linarith
      have hr_pow_le : (r : ℝ) ^ (w - 2) ≤ 7 ^ (w - 2) * (Real.logb 2 (n : ℝ)) ^ (w - 2) := by
        calc (r : ℝ) ^ (w - 2) ≤ (7 * Real.logb 2 (n : ℝ)) ^ (w - 2) :=
              pow_le_pow_left₀ (by positivity) hr_le (w - 2)
          _ = 7 ^ (w - 2) * (Real.logb 2 (n : ℝ)) ^ (w - 2) := mul_pow _ _ _
      have hmid : 2 * (n : ℝ) ^ 2 * ((w - 2 : ℕ) : ℝ) * ((1 + ε) / 2) ^ (r - 1) ≤
          2 * ((w - 2 : ℕ) : ℝ) := by
        have h1 : 2 * (n : ℝ) ^ 2 * ((w - 2 : ℕ) : ℝ) * ((1 + ε) / 2) ^ (r - 1) ≤
            2 * (n : ℝ) ^ 2 * ((w - 2 : ℕ) : ℝ) * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
        have h2 : 2 * (n : ℝ) ^ 2 * ((w - 2 : ℕ) : ℝ) * (1 / (n : ℝ) ^ 2) =
            2 * ((w - 2 : ℕ) : ℝ) := by
          field_simp [hn_pos.ne']
        linarith
      have hlog_pow_ge1 : 1 ≤ (Real.logb 2 (n : ℝ)) ^ (w - 2) := one_le_pow₀ hlog_ge1
      have h7_ge1 : (1 : ℝ) ≤ 7 ^ (w - 2) := one_le_pow₀ (by norm_num)
      have hw_cast : ((w - 2 : ℕ) : ℝ) = (w : ℝ) - 2 := by rw [Nat.cast_sub hw]; norm_num
      have h2w_bound : 2 * ((w - 2 : ℕ) : ℝ) ≤
          2 * ((w - 2 : ℕ) : ℝ) * (7 ^ (w - 2) * (Real.logb 2 (n : ℝ)) ^ (w - 2)) := by
        have hprod1 : 1 ≤ 7 ^ (w - 2) * (Real.logb 2 (n : ℝ)) ^ (w - 2) := by nlinarith
        exact le_mul_of_one_le_right (by positivity) hprod1
      have hsum_bd : 2 * (r : ℝ) ^ (w - 2) + 2 * ((w - 2 : ℕ) : ℝ) ≤
          ((2 * (w : ℝ)) * 7 ^ (w - 2)) * (Real.logb 2 (n : ℝ)) ^ (w - 2) := by
        have h1 : 2 * (r : ℝ) ^ (w - 2) ≤
            2 * (7 ^ (w - 2) * (Real.logb 2 (n : ℝ)) ^ (w - 2)) := by linarith
        have hcomb : (2 + 2 * ((w - 2 : ℕ) : ℝ)) *
            (7 ^ (w - 2) * (Real.logb 2 (n : ℝ)) ^ (w - 2)) ≤
            ((2 * (w : ℝ)) * 7 ^ (w - 2)) * (Real.logb 2 (n : ℝ)) ^ (w - 2) := by
          have hcoef : 2 + 2 * ((w - 2 : ℕ) : ℝ) ≤ 2 * (w : ℝ) := by rw [hw_cast]; linarith
          calc (2 + 2 * ((w - 2 : ℕ) : ℝ)) * (7 ^ (w - 2) * (Real.logb 2 (n : ℝ)) ^ (w - 2))
              ≤ (2 * (w : ℝ)) * (7 ^ (w - 2) * (Real.logb 2 (n : ℝ)) ^ (w - 2)) :=
                mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = ((2 * (w : ℝ)) * 7 ^ (w - 2)) * (Real.logb 2 (n : ℝ)) ^ (w - 2) := by ring
        linarith
      linarith

/-- **Corollary 2.4**: every Boolean function computable in sign semantics by
a width-`w` (`w ≥ 2`) read-once branching program satisfies
`levelL1Norm 1 f ≤ O_w(log_2 n)^{w - 2} + O(1)`. -/
theorem robp_levelOneNorm_bound (w : ℕ) (hw : 2 ≤ w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ},
      ComputableByReadOnceBP w f →
        levelL1Norm 1 f ≤ C * (Real.logb 2 (n : ℝ)) ^ (w - 2) + 2 :=
  ⟨(2 * (w : ℝ)) * 7 ^ (w - 2), by positivity, fun hf ↦ robp_levelOneNorm_bound_explicit hw hf⟩

/-- **Corollary 2.4 (monotone total influence specialization)**: if `f` is sign-monotone and
width-`w` (`w ≥ 2`) ROBP-computable, then `totalInfluence f = levelL1Norm 1 f` satisfies the same
`O_w(log_2 n)^{w - 2} + O(1)` bound. -/
theorem robp_totalInfluence_bound (w : ℕ) (hw : 2 ≤ w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ},
      ComputableByReadOnceBP w f → IsSignMonotone f →
        totalInfluence f = levelL1Norm 1 f ∧
          totalInfluence f ≤ C * (Real.logb 2 (n : ℝ)) ^ (w - 2) + 2 := by
  refine ⟨(2 * (w : ℝ)) * 7 ^ (w - 2), by positivity, fun hf hmono ↦ ?_⟩
  have hti := totalInfluence_eq_levelOneNorm_of_isSignMonotone hmono hf.eq_one_or_neg_one
  exact ⟨hti, hti.symm ▸ robp_levelOneNorm_bound_explicit hw hf⟩

/-- **Very-small-bias ROBP coin theorem** (`main.tex` lines 406–412): combining Corollary 2.4 with
Corollary 2.6 eliminates the additive error term in the small-bias regime. -/
theorem robp_coin_bound_very_small_bias {w n : ℕ} (hw : 2 ≤ w) (hn : 1 ≤ n)
    {f : (Fin n → Bool) → ℝ} (hf : ComputableByReadOnceBP w f) :
    let B : ℝ := ((2 * (w : ℝ)) * 7 ^ (w - 2)) * (Real.logb 2 (n : ℝ)) ^ (w - 2) + 2
    (∀ ε : ℝ, |ε| ≤ 1 / Real.sqrt n → coinAdvantage ε f ≤ |ε| * (B + |ε| * (n : ℝ))) ∧
      (∀ ε : ℝ, |ε| ≤ 1 → |ε| ≤ B / (n : ℝ) → coinAdvantage ε f ≤ 2 * B * |ε|) := by
  intro B
  have hB : levelL1Norm 1 f ≤ B := robp_levelOneNorm_bound_explicit hw hf
  have hbdd : ∀ x : Fin n → Bool, |f x| ≤ 1 := fun x ↦ (hf.abs_eq_one x).le
  exact ⟨fun ε hε ↦ coinAdvantage_le_of_levelOneNorm_le hn hε hbdd hB,
    fun ε hε1 hεB ↦ coinAdvantage_le_two_mul_of_levelOneNorm_le hn hε1 hεB hbdd hB⟩

end ROBPApplication

/-! ### Corollary 3.3: Cohen–Ganor–Raz $\mathsf{AC}^0$ Coin Theorem (Standard Lean Axioms) -/

section AC0Application

/-- **Corollary 3.3 (Cohen–Ganor–Raz $\mathsf{AC}^0$ coin theorem)**: for every depth `d`, size `s`,
input length `n`, circuit `C : Circuit Unbounded.signature n 1` computing `single g` with
`C.depth ≤ d` and `C.size ≤ s`, and coin bias `|ε| ≤ 1`,
`coinAdvantage ε (signVal ∘ g) ≤ |ε| * C_d * max (log_2 s) 1 ^ (max d 1 - 1)`.
Proved under standard Lean axioms from Boppana's bounded-depth total influence theorem and Tal's
restriction-closed coin theorem. -/
theorem ac0_coin_theorem :
    ∃ C_const : ℕ → ℝ, (∀ d : ℕ, 0 < C_const d) ∧
      ∀ {n d s : ℕ} {C : Circuit Unbounded.signature n 1} {g : (Fin n → Bool) → Bool} {ε : ℝ},
        C.Computes interpretation (single g) → C.depth ≤ d → C.size ≤ s → |ε| ≤ 1 →
          coinAdvantage ε (fun x ↦ signVal (g x)) ≤
            |ε| * C_const d * (max (Real.logb 2 (s : ℝ)) 1) ^ (max d 1 - 1) := by
  let C_const : ℕ → ℝ := fun d ↦ 5 * (442 * max (Real.log 2) 1) ^ (max d 1 - 1)
  have hC_pos : ∀ d : ℕ, 0 < C_const d := fun d ↦ by
    have hlog2 : 0 < max (Real.log 2) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact mul_pos (by norm_num) (pow_pos (mul_pos (by norm_num) hlog2) _)
  refine ⟨C_const, hC_pos, fun {n d s C g ε} hC hd hs hε ↦ ?_⟩
  let ℱ : Set ((Fin n → Bool) → ℝ) :=
    {h | (∃ b : Bool, h = fun _ ↦ signVal b) ∨
      ∃ (C' : Circuit Unbounded.signature n 1) (g' : (Fin n → Bool) → Bool),
        C'.Computes interpretation (single g') ∧ C'.depth ≤ d ∧ C'.size ≤ s ∧
        h = fun x ↦ signVal (g' x)}
  have hrest : ∀ h ∈ ℱ, ∀ ρ : PartialAssignment (Fin n), h ∘ ρ.fill ∈ ℱ := by
    rintro h (⟨b, rfl⟩ | ⟨C', g', hC', hd', hs', rfl⟩) ρ
    · exact Or.inl ⟨b, rfl⟩
    · rcases exists_const_or_circuit_of_comp_fill hC' ρ with
        ⟨b, hb⟩ | ⟨C'', hC'', hs'', _, hd'', _⟩
      · exact Or.inl ⟨b, funext fun x ↦ congrArg signVal (hb x)⟩
      · exact Or.inr ⟨C'', g' ∘ ρ.fill, hC'', hd''.trans hd', hs''.trans hs', rfl⟩
  let t : ℝ := (442 * max (Real.log (s : ℝ)) 1) ^ (max d 1 - 1)
  have ht_one : 1 ≤ t := by
    have hm : 1 ≤ max (Real.log (s : ℝ)) 1 := le_max_right _ _
    exact one_le_pow₀ (by linarith)
  have ht_bd : ∀ h ∈ ℱ, |∑ i : Fin n, fourierCoeff h {i}| ≤ t := by
    rintro h (⟨b, rfl⟩ | ⟨C', g', hC', hd', hs', rfl⟩)
    · have hzero : ∑ i : Fin n, fourierCoeff (fun _ : Fin n → Bool ↦ signVal b) {i} = 0 :=
        sum_eq_zero fun i _ ↦ by simp [fourierCoeff_const]
      rw [hzero, abs_zero]
      linarith
    · exact (abs_sum_le_sum_abs _ _).trans
        ((levelOneNorm_eq_sum_singleton _).symm.trans_le (boppana_levelOneNorm_le hC' hd' hs'))
  have hf_mem : (fun x ↦ signVal (g x)) ∈ ℱ := Or.inr ⟨C, g, hC, hd, hs, rfl⟩
  have hbdd : ∀ x : Fin n → Bool, |signVal (g x)| ≤ 1 := fun x ↦ (abs_signVal (g x)).le
  have htal := tal_full_coin_bound_of_restriction_closed hrest ht_one ht_bd hf_mem hbdd hε
  have hlog_le : max (Real.log (s : ℝ)) 1 ≤
      max (Real.log 2) 1 * max (Real.logb 2 (s : ℝ)) 1 := by
    have hm1 : 1 ≤ max (Real.log 2) 1 := le_max_right _ _
    have hms : 1 ≤ max (Real.logb 2 (s : ℝ)) 1 := le_max_right _ _
    refine max_le ?_ (by nlinarith)
    by_cases hs0 : s = 0
    · subst hs0
      simp
    · have hlog_eq : Real.log (s : ℝ) = Real.log 2 * Real.logb 2 (s : ℝ) := by
        rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']
      rw [hlog_eq]
      exact mul_le_mul (le_max_left _ _) (le_max_left _ _)
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs0))
        (zero_le_one.trans hm1)
  have ht_le : t ≤ (442 * max (Real.log 2) 1) ^ (max d 1 - 1) *
      (max (Real.logb 2 (s : ℝ)) 1) ^ (max d 1 - 1) := by
    have hmul : 442 * max (Real.log (s : ℝ)) 1 ≤
        (442 * max (Real.log 2) 1) * max (Real.logb 2 (s : ℝ)) 1 := by linarith
    calc t ≤ ((442 * max (Real.log 2) 1) * max (Real.logb 2 (s : ℝ)) 1) ^ (max d 1 - 1) :=
          pow_le_pow_left₀ (by positivity) hmul _
      _ = (442 * max (Real.log 2) 1) ^ (max d 1 - 1) *
            (max (Real.logb 2 (s : ℝ)) 1) ^ (max d 1 - 1) := mul_pow _ _ _
  calc coinAdvantage ε (fun x ↦ signVal (g x))
      ≤ 5 * t * |ε| := htal
    _ ≤ 5 * ((442 * max (Real.log 2) 1) ^ (max d 1 - 1) *
          (max (Real.logb 2 (s : ℝ)) 1) ^ (max d 1 - 1)) * |ε| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le (by norm_num)) (abs_nonneg ε)
    _ = |ε| * C_const d * (max (Real.logb 2 (s : ℝ)) 1) ^ (max d 1 - 1) := by
        dsimp [C_const]
        ring

/-- **Corollary 3.3 (positive-depth, size `≥ 2` specialization)**: for `1 ≤ d` and `2 ≤ s`, any
circuit `C : Circuit Unbounded.signature n 1` computing `single g` with `C.depth ≤ d` and
`C.size ≤ s` satisfies `coinAdvantage ε (signVal ∘ g) ≤ |ε| * C_d * (log_2 s) ^ (d - 1)`. -/
theorem ac0_coin_theorem_of_two_le_size :
    ∃ C_const : ℕ → ℝ, (∀ d : ℕ, 0 < C_const d) ∧
      ∀ {n d s : ℕ} {C : Circuit Unbounded.signature n 1} {g : (Fin n → Bool) → Bool} {ε : ℝ},
        1 ≤ d → 2 ≤ s → C.Computes interpretation (single g) →
          C.depth ≤ d → C.size ≤ s → |ε| ≤ 1 →
            coinAdvantage ε (fun x ↦ signVal (g x)) ≤
              |ε| * C_const d * (Real.logb 2 (s : ℝ)) ^ (d - 1) := by
  obtain ⟨C_const, hC_pos, hC⟩ := ac0_coin_theorem
  refine ⟨C_const, hC_pos, fun {n d s C g ε} hd2 hs2 hc hd hs hε ↦ ?_⟩
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hlog1 : 1 ≤ Real.logb 2 (s : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hs_real
  have h := hC hc hd hs hε
  rwa [max_eq_left hlog1, Nat.max_eq_left hd2] at h

end AC0Application

/-! ### Concrete Intended-Domain Joint-Satisfiability Witnesses -/

section ConcreteWitnesses

/-- Layer transition function for `majorityThreeROBP`, counting up to `2` `true` inputs. -/
def maj3Step : Fin 3 → Fin 3 → Bool → Fin 3
  | ⟨0, _⟩, _, false => 0
  | ⟨0, _⟩, _, true => 1
  | ⟨1, _⟩, ⟨0, _⟩, false => 0
  | ⟨1, _⟩, ⟨0, _⟩, true => 1
  | ⟨1, _⟩, ⟨1, _⟩, false => 1
  | ⟨1, _⟩, ⟨1, _⟩, true => 2
  | ⟨1, _⟩, _, _ => 2
  | ⟨2, _⟩, ⟨0, _⟩, false => 0
  | ⟨2, _⟩, ⟨0, _⟩, true => 1
  | ⟨2, _⟩, ⟨1, _⟩, false => 1
  | ⟨2, _⟩, ⟨1, _⟩, true => 2
  | ⟨2, _⟩, _, _ => 2

/-- Concrete width-`3` `ReadOnceProgram 3 (Fin 3) Bool` computing `Cslib.majority 3`. -/
def majorityThreeROBP : ReadOnceProgram 3 (Fin 3) Bool where
  start := 0
  step := maj3Step
  accept q := q == 2

/-- `majorityThreeROBP` witnesses `ComputableByReadOnceBP 3` for `signVal ∘ majority 3`. -/
theorem computableByReadOnceBP_majorityThree :
    ComputableByReadOnceBP 3 (fun x : Fin 3 → Bool ↦ signVal (majority 3 x)) := by
  refine ⟨Equiv.refl _, majorityThreeROBP, fun x ↦ ?_⟩
  change signVal (majorityThreeROBP.eval x) = signVal (majority 3 x)
  congr 1
  have hev : majorityThreeROBP.eval x =
      (maj3Step 2 (maj3Step 1 (maj3Step 0 0 (x 0)) (x 1)) (x 2) == 2) := rfl
  have hmaj : majority 3 x = decide (2 ≤ (x 0).toNat + (x 1).toNat + (x 2).toNat) := by
    simp only [majority, threshold_apply, weight_eq_sum_toNat, Fin.sum_univ_three]
  rw [hev, hmaj]
  generalize x 0 = b0, x 1 = b1, x 2 = b2
  cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Joint intended-domain witness for Corollary 2.4 on `majority 3` and
4-bit parity `chi ℝ univ`. -/
theorem robp_majorityThree_witness :
    let maj3 := fun x : Fin 3 → Bool ↦ signVal (majority 3 x)
    ComputableByReadOnceBP 3 maj3 ∧
      IsSignMonotone maj3 ∧
      totalInfluence maj3 = levelL1Norm 1 maj3 ∧
      levelL1Norm 1 maj3 = 3 / 2 ∧
      ComputableByReadOnceBP 2 (chi ℝ (univ : Finset (Fin 4))) ∧
      levelL1Norm 1 (chi ℝ (univ : Finset (Fin 4))) = 0 := by
  intro maj3
  have hm_mono : IsSignMonotone maj3 := isSignMonotone_signVal_majority 3
  have hm_bool : ∀ x : Fin 3 → Bool, maj3 x = 1 ∨ maj3 x = -1 := fun x ↦ by
    dsimp [maj3]
    cases majority 3 x <;> norm_num [signVal]
  have hm_ti := totalInfluence_eq_levelOneNorm_of_isSignMonotone hm_mono hm_bool
  have hm_l1 : levelL1Norm 1 maj3 = 3 / 2 := by
    rw [levelOneNorm_eq_sum_singleton, Fin.sum_univ_three]
    have hc : ∀ i : Fin 3, |fourierCoeff maj3 {i}| = 1 / 2 := fun i ↦ by
      have heq := fourierCoeff_signVal_majority_of_card_eq 1 0 (S := {i}) (card_singleton i)
      norm_num [Nat.choose] at heq
      rw [show maj3 = _ from rfl, heq]
      norm_num
    rw [hc 0, hc 1, hc 2]
    norm_num
  have hp_l1 : levelL1Norm 1 (chi ℝ (univ : Finset (Fin 4))) = 0 := by
    rw [levelL1Norm_chi]
    simp
  exact ⟨computableByReadOnceBP_majorityThree, hm_mono, hm_ti, hm_l1,
    computableByReadOnceBP_parity 4, hp_l1⟩

/-- Explicit size-`4`, depth-`3` (AND/OR depth `2`) `Circuit Unbounded.signature 2 1` computing
`parity 2` via `(x 0 || x 1) && !(x 0 && x 1)`. -/
@[expose] def parityTwoCircuit : Circuit Unbounded.signature 2 1 where
  size := 4
  program :=
    let p0 : Program Unbounded.signature 2 0 := .empty
    let p1 := p0.gate ⟨Unbounded.Op.or 2, fun i ↦ if i = 0 then .input 0 else .input 1⟩
    let p2 := p1.gate ⟨Unbounded.Op.and 2, fun i ↦ if i = 0 then .input 0 else .input 1⟩
    let p3 := p2.gate ⟨Unbounded.Op.not, fun _ ↦ .gate 1⟩
    p3.gate ⟨Unbounded.Op.and 2, fun i ↦ if i = 0 then .gate 0 else .gate 2⟩
  outputs _ := .gate 3

/-- Joint intended-domain witness for Corollary 3.3: `parityTwoCircuit` computes `single (parity 2)`
with `size = 4`, `depth ≤ 3`, and `depthWith andOrCost ≤ 2`, achieving
`coinAdvantage ε (signVal ∘ parity 2) = ε ^ 2`. -/
theorem ac0_parityTwo_witness :
    parityTwoCircuit.Computes interpretation (single (parity 2)) ∧
      parityTwoCircuit.size = 4 ∧
      parityTwoCircuit.depth ≤ 3 ∧
      parityTwoCircuit.depthWith andOrCost ≤ 2 ∧
      ∀ ε : ℝ, coinAdvantage ε (fun x ↦ signVal (parity 2 x)) = ε ^ 2 := by
  have hchi : (fun x : Fin 2 → Bool ↦ signVal (parity 2 x)) = chi ℝ (univ : Finset (Fin 2)) :=
    funext fun x ↦ (chi_eq_signVal_parityOn univ x).symm
  have hcomp : parityTwoCircuit.Computes interpretation (single (parity 2)) := fun x ↦ by
    funext j
    rw [Subsingleton.elim j 0, single_apply]
    have heval : parityTwoCircuit.eval interpretation x 0 = ((x 0 || x 1) && !(x 0 && x 1)) := by
      have hx : x = fun i : Fin 2 ↦ if i = 0 then x 0 else x 1 := by
        ext i
        fin_cases i <;> rfl
      conv_lhs => rw [hx]
      generalize x 0 = b0, x 1 = b1
      cases b0 <;> cases b1 <;> decide
    have hsign_eq :
        signVal ((x 0 || x 1) && !(x 0 && x 1)) = signVal (parity 2 x) := by
      rw [congrFun hchi x, chi_eq_prod_signVal, Fin.prod_univ_two]
      cases x 0 <;> cases x 1 <;> norm_num [signVal]
    rw [heval]
    generalize ((x 0 || x 1) && !(x 0 && x 1)) = a, parity 2 x = b at hsign_eq ⊢
    cases a <;> cases b <;> first | rfl | norm_num [signVal] at hsign_eq
  have hd : parityTwoCircuit.depth ≤ 3 := by decide
  have hd_ao : parityTwoCircuit.depthWith andOrCost ≤ 2 := by decide
  refine ⟨hcomp, rfl, hd, hd_ao, fun ε ↦ ?_⟩
  rw [hchi, coinAdvantage_chi ε univ_nonempty, card_univ, Fintype.card_fin, sq_abs]

end ConcreteWitnesses

end Papers.arxiv_1906_03743

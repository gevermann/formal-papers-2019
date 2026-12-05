/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadev Chattopadhyay, Yuval Filmus, Sajin
   Koroth, Or Meir, Toniann Pitassi, "Query-To-Communication Lifting for BPP Using Inner
   Product", lipics-icalp-2019-35, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.35. Original
   paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2019_35.Defs
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Probability.PMF.Event

import CslibFrontier.Computability.Communication.Lifting.BitStringLifting
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Lifting and Deficiency Accounting

This module formalizes the deterministic query-to-communication lifting theorem (Theorem 2 /
Theorem 13) and the Section 3.2 deficiency accounting lemmas from Chattopadhyay, Filmus, Koroth,
Meir, and Pitassi, *Query-To-Communication Lifting for BPP Using Inner Product* (ICALP 2019).

1. `discrepancy_innerProdGadget_le`: the inner-product gadget on `b`-bit strings has uniform
   discrepancy at most `2 ^ (-b / 2)`.
2. `thm_13_deterministic_lifting` / `thm_2_deterministic_lifting`: deterministic lifting for
   search problems composed with `n` copies of the `b`-bit inner-product gadget when
   `b ≥ 40000 * log₂ n`, yielding `T.depth * b ≤ 768 * P.depth` (and `(T.depth : ℝ) ≤
   768 * (P.depth : ℝ) / b`).
3. Section 3.2 deficiency accounting: `deficiency_nonneg`, `deficiency_cond_le_add`,
   `deficiency_bit_step_le`, `deficiency_query_step_le`, and `deficiency_query_step_drop_le`.
-/

public section

namespace Papers.lipics_icalp_2019_35

open Cslib Cslib.BitString Cslib.Probability
open scoped BigOperators Finset

/-! ### Discrepancy of the inner-product gadget -/

/-- The inner-product (mod 2) gadget on `b`-bit strings has uniform discrepancy at most
`2 ^ (-b / 2)`. -/
theorem discrepancy_innerProdGadget_le (b : ℕ) :
    Cslib.Communication.discrepancy
        (PMF.uniformOfFintype (BitString b × BitString b)) (innerProdGadget b) ≤
      (2 : ℝ) ^ (-((1 / 2 : ℝ) * b)) := by
  have hfun : innerProdGadget b = fun x y : BitString b => x ⬝ᵥ y :=
    funext₂ fun _ _ => rfl
  have hsq :
      Cslib.Communication.discrepancy
          (PMF.uniformOfFintype (BitString b × BitString b)) (innerProdGadget b) ^ 2 *
        (2 : ℝ) ^ b ≤ 1 := by
    rw [hfun]
    exact Cslib.Communication.discrepancy_dotProduct_sq_mul_two_pow_le b
  have hsq_le :
      Cslib.Communication.discrepancy
          (PMF.uniformOfFintype (BitString b × BitString b)) (innerProdGadget b) ^ 2 ≤
        ((2 : ℝ) ^ (-((1 / 2 : ℝ) * b))) ^ 2 := by
    have hpow_eq : ((2 : ℝ) ^ (-((1 / 2 : ℝ) * b))) ^ 2 = 1 / (2 : ℝ) ^ b := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((1 / 2 : ℝ) * b))) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : -((1 / 2 : ℝ) * (b : ℝ)) * (2 : ℕ) = -(b : ℝ) := by
        push_cast
        ring
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_eq_one_div]
    rw [hpow_eq, le_div_iff₀ (by positivity)]
    exact hsq
  exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2

/-! ### Deterministic lifting theorem (Theorem 2 / Theorem 13) -/

private theorem log_bound_of_logb_bound {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) :
    ((2048 * 1 ^ 2 : ℕ) : ℝ) * Real.log n ≤ (b : ℝ) * Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmul : (40000 : ℝ) * Real.log n ≤ (b : ℝ) * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hb hlog2.le
    rwa [mul_assoc, Real.logb, div_mul_cancel₀ _ hlog2.ne'] at h
  have hcoeff : ((2048 * 1 ^ 2 : ℕ) : ℝ) ≤ 40000 := by norm_num
  exact (mul_le_mul_of_nonneg_right hcoeff hlogn.le).trans hmul

private theorem pos_of_logb_bound {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) : 0 < b := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogb : 0 < Real.logb 2 n := div_pos hlogn hlog2
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le (by positivity) hb
  exact_mod_cast hb_pos

/-- Theorem 13 (Restatement of Theorem 2): deterministic query-to-communication lifting for any
search problem `S` composed with `n` copies of the `b`-bit inner-product gadget when
`b ≥ 40000 * log₂ n`. -/
theorem thm_13_deterministic_lifting {n b : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (S : SearchProblem n O)
    (P : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O)
    (hP : P.Solves (composeGadget S) Set.univ Set.univ) :
    ∃ T : DecisionTree (Fin n) O, (∀ z, S z (T.eval z)) ∧ T.depth * b ≤ 768 * P.depth := by
  have hb_log := log_bound_of_logb_bound hn hb
  have hp : ∀ x y, S (fun i => innerProdGadget b (x i) (y i)) (P.run x y) :=
    fun x y => hP x trivial y trivial
  obtain ⟨T, hT, hdepth⟩ :=
    Cslib.Communication.Lifting.exists_decisionTree_bitString_of_log_bound
      (k := 1) (η := 1 / 2) le_rfl (by norm_num) hn hb_log (innerProdGadget b)
      (discrepancy_innerProdGadget_le b) S P hp
  refine ⟨T, hT, ?_⟩
  simpa using hdepth

/-- Theorem 2 (Deterministic lifting): any deterministic protocol for `S ∘ g^n` of depth `c`
yields a deterministic decision tree for `S` of depth at most `768 * c / b` when
`b ≥ 40000 * log₂ n`. -/
theorem thm_2_deterministic_lifting {n b : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (S : SearchProblem n O)
    (P : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O)
    (hP : P.Solves (composeGadget S) Set.univ Set.univ) :
    ∃ T : DecisionTree (Fin n) O, (∀ z, S z (T.eval z)) ∧ T.depth * b ≤ 768 * P.depth :=
  thm_13_deterministic_lifting hn hb S P hP

/-- Real-valued query-complexity corollary of Theorem 2 / Theorem 13:
`T.depth ≤ 768 * P.depth / b`. -/
theorem deterministic_lifting_query_depth_le {n b : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (S : SearchProblem n O)
    (P : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O)
    (hP : P.Solves (composeGadget S) Set.univ Set.univ) :
    ∃ T : DecisionTree (Fin n) O,
      (∀ z, S z (T.eval z)) ∧ (T.depth : ℝ) ≤ 768 * (P.depth : ℝ) / (b : ℝ) := by
  obtain ⟨T, hT, hdepth⟩ := thm_13_deterministic_lifting hn hb S P hP
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast pos_of_logb_bound hn hb
  refine ⟨T, hT, (le_div_iff₀ hb_pos).mpr ?_⟩
  exact_mod_cast hdepth

/-! ### Section 3.2 Deficiency accounting -/

private theorem minEntropy_projPMF_le {n b : ℕ} (X : PMF (Fin n → BitString b))
    (F : Finset (Fin n)) :
    PMF.minEntropy (projPMF X F) ≤ (b : ℝ) * (F.card : ℝ) := by
  have hcard : Fintype.card (F → BitString b) = 2 ^ (b * F.card) := by
    simp [BitString, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
  have hle := Cslib.Probability.PMF.minEntropy_le_logb_card (projPMF X F)
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow] at hle
  simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Nat.cast_mul, mul_comm] using hle

private theorem deficiency_eq {n b : ℕ} (ρ : Restriction n)
    (X Y : PMF (Fin n → BitString b)) :
    deficiency ρ X Y =
      2 * (b : ℝ) * ((freeCoords ρ).card : ℝ) -
        PMF.minEntropy (projPMF X (freeCoords ρ)) -
        PMF.minEntropy (projPMF Y (freeCoords ρ)) :=
  rfl

/-- Deficiency is always nonnegative: `0 ≤ deficiency ρ X Y`. -/
theorem deficiency_nonneg {n b : ℕ} (ρ : Restriction n)
    (X Y : PMF (Fin n → BitString b)) : 0 ≤ deficiency ρ X Y := by
  have hX := minEntropy_projPMF_le X (freeCoords ρ)
  have hY := minEntropy_projPMF_le Y (freeCoords ρ)
  rw [deficiency_eq]
  linarith

/-- Conditioning `X` on an event `E` of probability at least `p > 0` decreases the min-entropy of
`projPMF X F` by at most `log₂ (1 / p)`. -/
theorem minEntropy_projPMF_filter_ge {n b : ℕ} (X : PMF (Fin n → BitString b))
    (F : Finset (Fin n)) (E : Set (Fin n → BitString b)) {p : ℝ} (hp : 0 < p)
    (hE_mass : p ≤ (X.toOuterMeasure E).toReal) :
    PMF.minEntropy (projPMF X F) - Real.logb 2 (1 / p) ≤
      PMF.minEntropy
        (projPMF (X.filter E
          ((Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff X E).mp (hp.trans_le hE_mass)))
          F) := by
  classical
  have hE : ∃ x ∈ E, x ∈ X.support :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff X E).mp (hp.trans_le hE_mass)
  rw [Cslib.Probability.PMF.le_minEntropy_iff]
  intro β
  let A : Set (Fin n → BitString b) := {x | F.restrict x = β}
  have hmass_eq :
      (projPMF (X.filter E hE) F β).toReal =
        ((X.filter E hE).toOuterMeasure A).toReal :=
    projPMF_apply_toReal (X.filter E hE) F β
  have hfilter_sum :
      ((X.filter E hE).toOuterMeasure A).toReal =
        ∑ x : Fin n → BitString b,
          if x ∈ A then (if x ∈ E then (X x).toReal / (X.toOuterMeasure E).toReal else 0)
          else 0 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxA : x ∈ A
    · rw [Cslib.Probability.PMF.filter_apply_toReal]
      simp only [hxA, ↓reduceIte]
    · simp [hxA]
  have hsum_le :
      (∑ x : Fin n → BitString b,
        if x ∈ A then (if x ∈ E then (X x).toReal / (X.toOuterMeasure E).toReal else 0)
        else 0) ≤
        (∑ x : Fin n → BitString b, if x ∈ A then (X x).toReal else 0) /
          (X.toOuterMeasure E).toReal := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hxA : x ∈ A
    · by_cases hxE : x ∈ E
      · simp [hxA, hxE]
      · simp only [hxA, hxE, ↓reduceIte]; positivity
    · simp [hxA]
  have hA_eq :
      (∑ x : Fin n → BitString b, if x ∈ A then (X x).toReal else 0) =
        (projPMF X F β).toReal := by
    rw [projPMF_apply_toReal X F β]
    convert (Cslib.Probability.PMF.toOuterMeasure_apply_toReal X A).symm
  have hrpow :
      (2 : ℝ) ^ (-(PMF.minEntropy (projPMF X F) - Real.logb 2 (1 / p))) =
        (2 : ℝ) ^ (-PMF.minEntropy (projPMF X F)) / p := by
    rw [show -(PMF.minEntropy (projPMF X F) - Real.logb 2 (1 / p)) =
        -PMF.minEntropy (projPMF X F) + Real.logb 2 (1 / p) by ring]
    rw [Real.rpow_add two_pos,
      Real.rpow_logb two_pos (by norm_num) (one_div_pos.mpr hp), mul_one_div]
  calc
    (projPMF (X.filter E hE) F β).toReal
        = ((X.filter E hE).toOuterMeasure A).toReal := hmass_eq
    _ = ∑ x : Fin n → BitString b,
          if x ∈ A then (if x ∈ E then (X x).toReal / (X.toOuterMeasure E).toReal else 0)
          else 0 := hfilter_sum
    _ ≤ (∑ x : Fin n → BitString b, if x ∈ A then (X x).toReal else 0) /
          (X.toOuterMeasure E).toReal := hsum_le
    _ = (projPMF X F β).toReal / (X.toOuterMeasure E).toReal := by rw [hA_eq]
    _ ≤ (2 : ℝ) ^ (-PMF.minEntropy (projPMF X F)) / p :=
        div_le_div₀ (by positivity)
          (Cslib.Probability.PMF.toReal_apply_le_rpow_neg_minEntropy (projPMF X F) β) hp hE_mass
    _ = (2 : ℝ) ^ (-(PMF.minEntropy (projPMF X F) - Real.logb 2 (1 / p))) := hrpow.symm

/-- Conditioning `X` on an event `E` with `(X.toOuterMeasure E).toReal ≥ p` (`0 < p`) increases
`deficiency` by at most `log₂ (1 / p)`. -/
theorem deficiency_cond_le_add {n b : ℕ} (ρ : Restriction n)
    (X Y : PMF (Fin n → BitString b)) (E : Set (Fin n → BitString b)) {p : ℝ} (hp : 0 < p)
    (hE_mass : p ≤ (X.toOuterMeasure E).toReal) :
    deficiency ρ
        (X.filter E
          ((Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff X E).mp (hp.trans_le hE_mass)))
        Y ≤
      deficiency ρ X Y + Real.logb 2 (1 / p) := by
  have hmin := minEntropy_projPMF_filter_ge X (freeCoords ρ) E hp hE_mass
  rw [deficiency_eq, deficiency_eq]
  linarith

/-- Conditioning `Y` on an event `E` with `(Y.toOuterMeasure E).toReal ≥ p` (`0 < p`) increases
`deficiency` by at most `log₂ (1 / p)`. -/
theorem deficiency_cond_right_le_add {n b : ℕ} (ρ : Restriction n)
    (X Y : PMF (Fin n → BitString b)) (E : Set (Fin n → BitString b)) {p : ℝ} (hp : 0 < p)
    (hE_mass : p ≤ (Y.toOuterMeasure E).toReal) :
    deficiency ρ X
        (Y.filter E
          ((Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff Y E).mp (hp.trans_le hE_mass))) ≤
      deficiency ρ X Y + Real.logb 2 (1 / p) := by
  have hmin := minEntropy_projPMF_filter_ge Y (freeCoords ρ) E hp hE_mass
  rw [deficiency_eq, deficiency_eq]
  linarith

/-- Section 3.2 bit-transmission step: conditioning `X` on an event of probability at least `1 / 2`
increases `deficiency` by at most `1`. -/
theorem deficiency_bit_step_le {n b : ℕ} (ρ : Restriction n)
    (X Y : PMF (Fin n → BitString b)) (E : Set (Fin n → BitString b))
    (hE_mass : (1 / 2 : ℝ) ≤ (X.toOuterMeasure E).toReal) :
    deficiency ρ
        (X.filter E
          ((Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff X E).mp
            (lt_of_lt_of_le (by norm_num) hE_mass)))
        Y ≤
      deficiency ρ X Y + 1 := by
  have h := deficiency_cond_le_add ρ X Y E (by norm_num : (0 : ℝ) < 1 / 2) hE_mass
  have hlog : Real.logb 2 (1 / (1 / 2 : ℝ)) = 1 := by
    norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  linarith

/-- Symmetric Section 3.2 bit-transmission step for Bob: conditioning `Y` on an event of
probability at least `1 / 2` increases `deficiency` by at most `1`. -/
theorem deficiency_bit_step_right_le {n b : ℕ} (ρ : Restriction n)
    (X Y : PMF (Fin n → BitString b)) (E : Set (Fin n → BitString b))
    (hE_mass : (1 / 2 : ℝ) ≤ (Y.toOuterMeasure E).toReal) :
    deficiency ρ X
        (Y.filter E
          ((Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff Y E).mp
            (lt_of_lt_of_le (by norm_num) hE_mass))) ≤
      deficiency ρ X Y + 1 := by
  have h := deficiency_cond_right_le_add ρ X Y E (by norm_num : (0 : ℝ) < 1 / 2) hE_mass
  have hlog : Real.logb 2 (1 / (1 / 2 : ℝ)) = 1 := by
    norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  linarith

/-- Section 3.2 query-step arithmetic bound: when `b ≥ 40000 * log₂ n` (`n ≥ 2`) and `I` is
nonempty, `b * |I| - 0.9 * b * |I| - (|I| + 1) - 2 ≥ 0.05 * b * |I|`. -/
theorem deficiency_query_step_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    {I : Finset (Fin n)} (hI : I.Nonempty) :
    (0.05 : ℝ) * (b : ℝ) * (I.card : ℝ) ≤
      (b : ℝ) * (I.card : ℝ) - 0.9 * (b : ℝ) * (I.card : ℝ) - ((I.card : ℝ) + 1) - 2 := by
  have hlogn : 1 ≤ Real.logb 2 n := by
    rw [Real.logb, one_le_div (Real.log_pos (by norm_num))]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hI_ge : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hI.card_pos
  nlinarith

/-- Section 3.2 full query-step deficiency drop: if `I ⊆ freeCoords ρ` is nonempty, `ρ'` removes
`I` from the free coordinates, `X'` loses at most `0.9 * b * |I|` min-entropy, and `Y'` loses at
most `b * |I| + |I| + 1` min-entropy, then `deficiency ρ' X' Y' + 2 ≤
  deficiency ρ X Y - 0.05 * b * |I|`. -/
theorem deficiency_query_step_drop_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (ρ ρ' : Restriction n) {I : Finset (Fin n)} (hI_sub : I ⊆ freeCoords ρ)
    (hI_ne : I.Nonempty) (hfree : freeCoords ρ' = freeCoords ρ \ I)
    (X X' Y Y' : PMF (Fin n → BitString b))
    (hX' : PMF.minEntropy (projPMF X (freeCoords ρ)) - 0.9 * (b : ℝ) * (I.card : ℝ) ≤
      PMF.minEntropy (projPMF X' (freeCoords ρ')))
    (hY' : PMF.minEntropy (projPMF Y (freeCoords ρ)) - (b : ℝ) * (I.card : ℝ) -
        ((I.card : ℝ) + 1) ≤
      PMF.minEntropy (projPMF Y' (freeCoords ρ'))) :
    deficiency ρ' X' Y' + 2 ≤ deficiency ρ X Y - (0.05 : ℝ) * (b : ℝ) * (I.card : ℝ) := by
  have harith := deficiency_query_step_le hn hb hI_ne
  have hcard : (freeCoords ρ').card + I.card = (freeCoords ρ).card := by
    rw [hfree]
    exact Finset.card_sdiff_add_card_eq_card hI_sub
  have hcard_real : ((freeCoords ρ').card : ℝ) = ((freeCoords ρ).card : ℝ) - (I.card : ℝ) := by
    have : ((freeCoords ρ').card : ℝ) + (I.card : ℝ) = ((freeCoords ρ).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  rw [deficiency_eq, deficiency_eq, hcard_real]
  linarith

end Papers.lipics_icalp_2019_35

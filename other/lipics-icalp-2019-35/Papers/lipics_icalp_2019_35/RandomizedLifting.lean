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
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.RandomizedCost
public import CslibFrontier.Probability.StatisticalDistance

import CslibFrontier.Computability.DecisionTree.Cost
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Markov
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_icalp_2019_35.CouplingAux
import Papers.lipics_icalp_2019_35.DensityMachinery
import Papers.lipics_icalp_2019_35.DeterministicLifting
import Papers.lipics_icalp_2019_35.FourierBadness
import Papers.lipics_icalp_2019_35.RandomizedCost
import Papers.lipics_icalp_2019_35.RandomizedCoupling
import Papers.lipics_icalp_2019_35.RandomizedCouplingAux
import Papers.lipics_icalp_2019_35.RandomizedSim

/-!
# Randomized Query-to-Communication Lifting

This module formalizes the randomized query-to-communication lifting theorem (Theorem 14 /
Theorem 1) from Chattopadhyay, Filmus, Koroth, Meir, and Pitassi, *Query-To-Communication Lifting
for BPP Using Inner Product* (ICALP 2019), together with complexity and private-coin corollaries
and unconditional non-degenerate joint-hypothesis witnesses for the paper's headline results.

## Main definitions

* `Papers.lipics_icalp_2019_35.decisionTreeRandomizedCost`: randomized decision-tree model
  with evaluation `DecisionTree.eval` and worst-case query depth `DecisionTree.depth`.
* `Papers.lipics_icalp_2019_35.RandomizedDecisionTree`: public-coin distributions over
  deterministic decision trees.
* `Papers.lipics_icalp_2019_35.projCoord0Protocol`: concrete `b + 1`-bit protocol computing
  `⟨x 0, y 0⟩` on `n = 2` coordinates for non-vacuity witnesses.

## Main results

* `Papers.lipics_icalp_2019_35.thm_14_randomized_lifting` /
  `Papers.lipics_icalp_2019_35.thm_1_randomized_lifting`: randomized lifting for search problems
  composed with `n` copies of the `b`-bit inner-product gadget when `b ≥ 40000 * log₂ n`, yielding
  error `ε + 1 / 10` and query depth `≤ 1600 * c / b`.
* `Papers.lipics_icalp_2019_35.thm_1_randomized_lifting_ecomplexity` and
  `Papers.lipics_icalp_2019_35.thm_1_randomized_lifting_privateCoin`: `ecomplexity` and
  private-coin corollaries.
* `Papers.lipics_icalp_2019_35.thm_1_randomized_lifting_nonvacuity`,
  `Papers.lipics_icalp_2019_35.thm_2_deterministic_lifting_nonvacuity`,
  `Papers.lipics_icalp_2019_35.thm_7_main_technical_tool_nonvacuity`, and
  `Papers.lipics_icalp_2019_35.lem_8_uniformMarginals_dist_le_nonvacuity`: unconditional
  non-degenerate joint-hypothesis witnesses under standard Lean axioms.
-/

public section

namespace Papers.lipics_icalp_2019_35

open Cslib Cslib.BitString Cslib.Probability
open scoped BigOperators Cslib.Probability.PMF ENNReal Finset

/-! ### Randomized decision trees and cost model -/

/-- Randomized decision-tree complexity model with evaluation `DecisionTree.eval` and worst-case
cost `DecisionTree.depth`. -/
@[expose] def decisionTreeRandomizedCost (n : ℕ) (O : Type*) :
    Cslib.RandomizedCost (DecisionTree (Fin n) O) (Fin n → Bool) O where
  eval := DecisionTree.eval
  cost := DecisionTree.depth

/-- A randomized decision tree over `Fin n` with outputs in `O`, represented as a probability
distribution over deterministic decision trees. -/
abbrev RandomizedDecisionTree (n : ℕ) (O : Type*) : Type _ :=
  PMF (DecisionTree (Fin n) O)

/-! ### Private local bridge, arithmetic, and tail-bound helpers -/

private theorem composeGadget_iff {n b : ℕ} {O : Type*} (S : SearchProblem n O)
    (x y : Fin n → BitString b) (o : O) :
    composeGadget S x y o ↔ S (gadgetN n b x y) o :=
  Iff.rfl

private theorem expectedCostPMF_eq {ι γ : Type*} (μ : PMF (DecisionTree ι γ)) (z : ι → Bool) :
    expectedCostPMF μ z = ∑' u, (μ u).toReal * (u.cost z : ℝ) :=
  rfl

private theorem decisionTreeErrorProb_eq {n : ℕ} {O : Type*} (T : RandomizedDecisionTree n O)
    (S : SearchProblem n O) (z : Fin n → Bool) :
    (decisionTreeRandomizedCost n O).errorProb T S z =
      (T.toOuterMeasure {t | ¬ S z (t.eval z)}).toReal :=
  rfl

private theorem decisionTreeSolves_iff {n : ℕ} {O : Type*} (T : RandomizedDecisionTree n O)
    (ε : ℝ) (S : SearchProblem n O) (A : Set (Fin n → Bool)) :
    (decisionTreeRandomizedCost n O).Solves T ε S A ↔
      ∀ z ∈ A, (decisionTreeRandomizedCost n O).errorProb T S z ≤ ε :=
  Iff.rfl

private theorem publicCoinErrorProb_eq {n b : ℕ} {O : Type*}
    (π : Communication.PublicCoin (Fin n → BitString b) (Fin n → BitString b) O)
    (S : SearchProblem n O) (x y : Fin n → BitString b) :
    π.errorProb (composeGadget S) x y =
      (π.toOuterMeasure {P | ¬ composeGadget S x y (P.run x y)}).toReal :=
  rfl

private theorem protocolDistributionalError_eq {n b : ℕ} {O : Type*}
    (P : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O)
    (ν : PMF (Pair n b)) (S : SearchProblem n O) :
    P.distributionalError ν (composeGadget S) =
      (ν.toOuterMeasure {q | ¬ composeGadget S q.1 q.2 (P.run q.1 q.2)}).toReal :=
  rfl

private def protocolOutput {X Y O : Type*} : Communication.Protocol X Y O → O
  | .output o => o
  | .alice _ p₀ _ => protocolOutput p₀
  | .bob _ p₀ _ => protocolOutput p₀

private theorem hb_ge_40000_real {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) : (40000 : ℝ) ≤ (b : ℝ) := by
  have hlog : 1 ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  linarith

private theorem hb_pos_nat {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) : 0 < b := by
  have h : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le (by norm_num) (hb_ge_40000_real hn hb)
  exact_mod_cast h

private theorem one_third_lt_log_two : (1 / 3 : ℝ) < Real.log 2 := by
  have h1 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  rw [Real.exp_neg] at h1
  have h2 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hpos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by positivity) hpos] at h1
    linarith
  have hlt : Real.exp (1 / 3 : ℝ) < 2 := lt_of_le_of_lt h2 (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos _) hlt
  rwa [Real.log_exp] at hlog

private theorem rpow_neg_0005_mul_le_inv_sq {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) :
    (2 : ℝ) ^ (-(0.005 : ℝ) * (b : ℝ)) ≤ 1 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have hn2 : (n : ℝ) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 n) := by
    calc (n : ℝ) ^ 2 = ((2 : ℝ) ^ Real.logb 2 n) ^ (2 : ℕ) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
      _ = (2 : ℝ) ^ (2 * Real.logb 2 n) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  rw [one_div, hn2, ← Real.rpow_neg (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private theorem b_mul_rpow_neg_0005_le {b : ℕ} (hb : (40000 : ℝ) ≤ (b : ℝ)) :
    (b : ℝ) * (2 : ℝ) ^ (-(0.005 : ℝ) * (b : ℝ)) ≤ 1 / 100 := by
  have hlog2 := one_third_lt_log_two
  have hlin : (b : ℝ) / 1200 ≤ (2 : ℝ) ^ ((0.0025 : ℝ) * (b : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hexp := Real.add_one_le_exp (Real.log 2 * ((0.0025 : ℝ) * (b : ℝ)))
    have hm : (1 / 3 : ℝ) * ((0.0025 : ℝ) * (b : ℝ)) ≤ Real.log 2 * ((0.0025 : ℝ) * (b : ℝ)) :=
      mul_le_mul_of_nonneg_right hlog2.le (by positivity)
    linarith
  have hbig : (120000 : ℝ) ≤ (2 : ℝ) ^ ((0.0025 : ℝ) * (b : ℝ)) := by
    have hpow : (120000 : ℝ) ≤ (2 : ℝ) ^ ((17 : ℕ) : ℝ) := by norm_num
    refine hpow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    linarith
  have hprod : 100 * (b : ℝ) ≤ (2 : ℝ) ^ ((0.005 : ℝ) * (b : ℝ)) := by
    calc 100 * (b : ℝ) = 120000 * ((b : ℝ) / 1200) := by ring
      _ ≤ (2 : ℝ) ^ ((0.0025 : ℝ) * (b : ℝ)) * (2 : ℝ) ^ ((0.0025 : ℝ) * (b : ℝ)) :=
          mul_le_mul hbig hlin (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((0.005 : ℝ) * (b : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((0.005 : ℝ) * (b : ℝ)) := by positivity
  rw [show -(0.005 : ℝ) * (b : ℝ) = -((0.005 : ℝ) * (b : ℝ)) by ring,
    Real.rpow_neg (by norm_num), mul_inv_le_iff₀ hpos]
  linarith

private theorem sim_extra_error_le {n b c : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (hc_nb : c ≤ n * b)
    {P : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O}
    (hPc : P.depth ≤ c) :
    (P.depth : ℝ) * ((2 : ℝ) ^ (-((0.01 : ℝ) * b)) + (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) +
        (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + 0)) ≤
      1 / 20 := by
  have hb4 := hb_ge_40000_real hn hb
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_trans (by norm_num) hn
  have hPnb : (P.depth : ℝ) ≤ (n : ℝ) * (b : ℝ) := by exact_mod_cast hPc.trans hc_nb
  have h046 : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ (2 : ℝ) ^ (-((0.01 : ℝ) * b)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    linarith
  have hinner :
      (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) +
        (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + 0) ≤
        5 * (n : ℝ) * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) := by
    have h2n : 2 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) ≤
        2 * (n : ℝ) * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) := by
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-((0.01 : ℝ) * b)) := by positivity
      nlinarith
    linarith
  have hsplit : (2 : ℝ) ^ (-((0.01 : ℝ) * b)) =
      (2 : ℝ) ^ (-(0.005 : ℝ) * (b : ℝ)) * (2 : ℝ) ^ (-(0.005 : ℝ) * (b : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hn2_le : (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(0.005 : ℝ) * (b : ℝ)) ≤ 1 := by
    have h1 := rpow_neg_0005_mul_le_inv_sq hn hb
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hn2_pos] at h1
    nlinarith
  have hb_le := b_mul_rpow_neg_0005_le hb4
  calc (P.depth : ℝ) * ((2 : ℝ) ^ (-((0.01 : ℝ) * b)) + (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) +
        (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + 0))
      ≤ ((n : ℝ) * (b : ℝ)) * (5 * (n : ℝ) * (2 : ℝ) ^ (-((0.01 : ℝ) * b))) :=
        mul_le_mul hPnb hinner (by positivity) (by positivity)
    _ = 5 * ((n : ℝ) ^ 2 * (2 : ℝ) ^ (-(0.005 : ℝ) * (b : ℝ))) *
          ((b : ℝ) * (2 : ℝ) ^ (-(0.005 : ℝ) * (b : ℝ))) := by
        rw [hsplit]; ring
    _ ≤ 5 * 1 * (1 / 100) := by
        have h2 : 0 ≤ (b : ℝ) * (2 : ℝ) ^ (-(0.005 : ℝ) * (b : ℝ)) := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hn2_le (by norm_num)) hb_le h2 (by norm_num)
    _ = 1 / 20 := by norm_num

private theorem simTree_markov_tail_le {n b c : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    {τ_bit τ_tail : ℝ} (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (P : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O)
    (hPc : P.depth ≤ c) (hd_lt : 1600 * c < ((1600 * c) / b + 1) * b) (z : Fin n → Bool) :
    ((simTree hn hb τ_bit τ_tail hτ_bit P (initState n b)).toOuterMeasure
        {t | (1600 * c) / b + 1 ≤ t.cost z}).toReal ≤
      1 / 20 := by
  set d := (1600 * c) / b
  set μ := simTree hn hb τ_bit τ_tail hτ_bit P (initState n b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le (by norm_num) (hb_ge_40000_real hn hb)
  have hfin : μ.support.Finite := simTree_support_finite hn hb τ_bit τ_tail hτ_bit P (initState n b)
  have hmarkov := Cslib.Probability.PMF.mul_toOuterMeasure_le_tsum μ
    (fun t => (t.cost z : ℝ≥0∞)) ((d + 1 : ℕ) : ℝ≥0∞)
  have hset : {t : DecisionTree (Fin n) (Option O) | ((d + 1 : ℕ) : ℝ≥0∞) ≤ (t.cost z : ℝ≥0∞)} =
      {t | d + 1 ≤ t.cost z} := by
    ext t; exact Nat.cast_le (α := ℝ≥0∞)
  rw [hset] at hmarkov
  have htsum_eq : ∑' t, μ t * (t.cost z : ℝ≥0∞) =
      ∑ t ∈ hfin.toFinset, μ t * (t.cost z : ℝ≥0∞) := by
    refine tsum_eq_sum fun t ht => ?_
    rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at ht
    simp [ht]
  have hne_top : (∑ t ∈ hfin.toFinset, μ t * (t.cost z : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun t _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top μ t) (ENNReal.natCast_ne_top _)
  have hreal := ENNReal.toReal_mono (htsum_eq ▸ hne_top) hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, htsum_eq,
    ENNReal.toReal_sum fun t _ => ENNReal.mul_ne_top (PMF.apply_ne_top μ t)
      (ENNReal.natCast_ne_top _)] at hreal
  have hsum_real :
      (∑ t ∈ hfin.toFinset, (μ t * (t.cost z : ℝ≥0∞)).toReal) = expectedCostPMF μ z := by
    rw [expectedCostPMF_eq, tsum_toReal_mul_of_finite μ hfin]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [hsum_real] at hreal
  have hcost : expectedCostPMF μ z ≤ 80 * (P.depth : ℝ) / (b : ℝ) :=
    expectedCostPMF_simTree_le hn hb τ_bit τ_tail hτ_bit P z
  have hmul : (((d + 1 : ℕ) : ℝ) * (b : ℝ)) * (μ.toOuterMeasure {t | d + 1 ≤ t.cost z}).toReal ≤
      (1 / 20 : ℝ) * (((d + 1 : ℕ) : ℝ) * (b : ℝ)) := by
    have h1 : ((d + 1 : ℕ) : ℝ) * (μ.toOuterMeasure {t | d + 1 ≤ t.cost z}).toReal * (b : ℝ) ≤
        (80 * (P.depth : ℝ) / (b : ℝ)) * (b : ℝ) :=
      mul_le_mul_of_nonneg_right (hreal.trans hcost) hb_pos.le
    have h2 : (80 * (P.depth : ℝ) / (b : ℝ)) * (b : ℝ) = 80 * (P.depth : ℝ) :=
      div_mul_cancel₀ _ hb_pos.ne'
    have hP_real : 80 * (P.depth : ℝ) ≤ 80 * (c : ℝ) := by
      have : (P.depth : ℝ) ≤ (c : ℝ) := by exact_mod_cast hPc
      linarith
    have hd_real : (1600 : ℝ) * (c : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (b : ℝ) := by
      exact_mod_cast hd_lt.le
    linarith
  have hdb_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) * (b : ℝ) := by positivity
  exact le_of_mul_le_mul_right (by linarith) hdb_pos

private theorem simTrunc_error_le {n b c : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (hc_nb : c ≤ n * b)
    (hd_lt : 1600 * c < ((1600 * c) / b + 1) * b)
    {P : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O}
    (hPc : P.depth ≤ c) (S : SearchProblem n O) (o₀ : O) (z : Fin n → Bool)
    (hPre : (gadgetPreimage Finset.univ Finset.univ z).Nonempty) :
    let d := (1600 * c) / b
    let τ_bit : ℝ := (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ))
    let simTrunc := (simTree hn hb τ_bit 0 le_rfl P (initState n b)).map
      (fun t => truncateTree d t o₀)
    (simTrunc.toOuterMeasure {t | ¬ S z (t.eval z)}).toReal ≤
      P.distributionalError
        (PMF.uniformOfFinset (gadgetPreimage Finset.univ Finset.univ z) hPre)
        (composeGadget S) + 1 / 10 := by
  intro d τ_bit simTrunc
  set μ := simTree hn hb τ_bit 0 le_rfl P (initState n b)
  have hmap : simTrunc.toOuterMeasure {t | ¬ S z (t.eval z)} =
      μ.toOuterMeasure {t | ¬ S z ((truncateTree d t o₀).eval z)} := by
    rw [PMF.toOuterMeasure_map_apply]; rfl
  have hsub : {t : DecisionTree (Fin n) (Option O) | ¬ S z ((truncateTree d t o₀).eval z)} ⊆
      {t | d + 1 ≤ t.cost z} ∪
        {t | match t.eval z with | none => True | some o => ¬ S z o} := by
    intro t ht
    by_cases hcost : d + 1 ≤ t.cost z
    · exact Or.inl hcost
    · refine Or.inr ?_
      have hle : t.cost z ≤ d := by omega
      have hev := eval_truncateTree_of_cost_le (o₀ := o₀) hle
      simp only [Set.mem_ofPred_eq] at ht ⊢
      cases hopt : t.eval z with
      | none => trivial
      | some o => rwa [hev, hopt, Option.getD_some] at ht
  have hmono : μ.toOuterMeasure {t | ¬ S z ((truncateTree d t o₀).eval z)} ≤
      μ.toOuterMeasure ({t | d + 1 ≤ t.cost z} ∪
        {t | match t.eval z with | none => True | some o => ¬ S z o}) :=
    μ.toOuterMeasure.mono hsub
  have hne_union := Cslib.Probability.PMF.toOuterMeasure_ne_top μ
    ({t | d + 1 ≤ t.cost z} ∪
      {t | match t.eval z with | none => True | some o => ¬ S z o})
  have hreal_union := (ENNReal.toReal_mono hne_union hmono).trans
    (toOuterMeasure_union_toReal_le μ _ _)
  have htail' : (μ.toOuterMeasure {t | d + 1 ≤ t.cost z}).toReal ≤ 1 / 20 :=
    simTree_markov_tail_le hn hb (τ_tail := 0)
      (le_rfl : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit) P hPc hd_lt z
  have hτ_bit_half : τ_bit ≤ 1 / 2 := by
    have hb4 := hb_ge_40000_real hn hb
    calc τ_bit = (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) := rfl
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have hsim_err := simTree_errorProb_le hn hb hτ_bit_half le_rfl le_rfl S P z hPre
  have heval_eq :
      (μ.map (·.eval z)).toOuterMeasure
        {opt | match opt with | none => True | some o => ¬ S z o} =
        μ.toOuterMeasure {t | match t.eval z with | none => True | some o => ¬ S z o} := by
    rw [PMF.toOuterMeasure_map_apply]; rfl
  have hsim_err' :
      (μ.toOuterMeasure {t | match t.eval z with | none => True | some o => ¬ S z o}).toReal ≤
        P.distributionalError
          (PMF.uniformOfFinset (gadgetPreimage Finset.univ Finset.univ z) hPre)
          (composeGadget S) +
        (P.depth : ℝ) * ((2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_bit +
          (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + 0)) :=
    heval_eq ▸ hsim_err
  have hextra : (P.depth : ℝ) * ((2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_bit +
      (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + 0)) ≤ 1 / 20 :=
    sim_extra_error_le hn hb hc_nb hPc
  rw [hmap]
  linarith

private theorem avg_errorProb_of_pointwise {n b : ℕ} {O : Type*}
    (π : Communication.PublicCoin (Fin n → BitString b) (Fin n → BitString b) O)
    (simTrunc : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O →
      RandomizedDecisionTree n O)
    (S : SearchProblem n O) (z : Fin n → Bool)
    (hPre : (gadgetPreimage Finset.univ Finset.univ z).Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hπ : ∀ x y, π.errorProb (composeGadget S) x y ≤ ε)
    (hstep : ∀ P ∈ π.support,
      ((simTrunc P).toOuterMeasure {t | ¬ S z (t.eval z)}).toReal ≤
        P.distributionalError
          (PMF.uniformOfFinset (gadgetPreimage Finset.univ Finset.univ z) hPre)
          (composeGadget S) + 1 / 10) :
    ((π.bind simTrunc).toOuterMeasure {t | ¬ S z (t.eval z)}).toReal ≤ ε + 1 / 10 := by
  classical
  set U : PMF (Pair n b) := PMF.uniformOfFinset (gadgetPreimage Finset.univ Finset.univ z) hPre
  let Err : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O →
      Pair n b → Prop :=
    fun P q => ¬ composeGadget S q.1 q.2 (P.run q.1 q.2)
  have hstep_enn : ∀ P ∈ π.support,
      (simTrunc P).toOuterMeasure {t | ¬ S z (t.eval z)} ≤
        U.toOuterMeasure {q | Err P q} + ENNReal.ofReal (1 / 10) := by
    intro P hP
    have hs := hstep P hP
    rw [protocolDistributionalError_eq] at hs
    have hL := ENNReal.ofReal_toReal
      (Cslib.Probability.PMF.toOuterMeasure_ne_top (simTrunc P) {t | ¬ S z (t.eval z)})
    have hR := ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top U {q | Err P q})
    rw [← hL, ← hR]
    calc ENNReal.ofReal ((simTrunc P).toOuterMeasure {t | ¬ S z (t.eval z)}).toReal
        ≤ ENNReal.ofReal ((U.toOuterMeasure {q | Err P q}).toReal + 1 / 10) :=
          ENNReal.ofReal_le_ofReal hs
      _ = ENNReal.ofReal (U.toOuterMeasure {q | Err P q}).toReal + ENNReal.ofReal (1 / 10) :=
          ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num)
  have hbind_le :
      (π.bind simTrunc).toOuterMeasure {t | ¬ S z (t.eval z)} ≤
        (∑' P, π P * U.toOuterMeasure {q | Err P q}) + ENNReal.ofReal (1 / 10) := by
    rw [PMF.toOuterMeasure_bind_apply]
    calc (∑' P, π P * (simTrunc P).toOuterMeasure {t | ¬ S z (t.eval z)})
        ≤ ∑' P, π P * (U.toOuterMeasure {q | Err P q} + ENNReal.ofReal (1 / 10)) := by
          refine tsum_le_tsum fun P => ?_
          by_cases hP : P ∈ π.support
          · exact mul_le_mul_of_nonneg_left (hstep_enn P hP) zero_le
          · simp [(PMF.apply_eq_zero_iff π P).mpr hP]
      _ = (∑' P, π P * U.toOuterMeasure {q | Err P q}) +
            ∑' P, π P * ENNReal.ofReal (1 / 10) := by
          simp_rw [mul_add]; exact tsum_add
      _ = (∑' P, π P * U.toOuterMeasure {q | Err P q}) + ENNReal.ofReal (1 / 10) := by
          rw [ENNReal.tsum_mul_right, π.tsum_coe, one_mul]
  have hswap :
      (∑' P, π P * U.toOuterMeasure {q | Err P q}) =
        ∑' q, U q * π.toOuterMeasure {P | Err P q} := by
    have hL : (∑' P, π P * U.toOuterMeasure {q | Err P q}) =
        ∑' P, ∑' q, π P * (U q * if Err P q then (1 : ℝ≥0∞) else 0) := by
      refine tsum_congr fun P => ?_
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun q => ?_
      simp [Set.indicator_apply]
    have hR : (∑' q, U q * π.toOuterMeasure {P | Err P q}) =
        ∑' q, ∑' P, U q * (π P * if Err P q then (1 : ℝ≥0∞) else 0) := by
      refine tsum_congr fun q => ?_
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun P => ?_
      simp [Set.indicator_apply]
    rw [hL, hR, tsum_comm]
    refine tsum_congr fun q => tsum_congr fun P => by ring
  have havg_le : (∑' q, U q * π.toOuterMeasure {P | Err P q}) ≤ ENNReal.ofReal ε := by
    calc (∑' q, U q * π.toOuterMeasure {P | Err P q})
        ≤ ∑' q, U q * ENNReal.ofReal ε := by
          refine tsum_le_tsum fun q => mul_le_mul_of_nonneg_left ?_ zero_le
          have hq := hπ q.1 q.2
          rw [publicCoinErrorProb_eq] at hq
          rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top π _)]
          exact ENNReal.ofReal_le_ofReal hq
      _ = ENNReal.ofReal ε := by rw [ENNReal.tsum_mul_right, U.tsum_coe, one_mul]
  have htot_enn : (π.bind simTrunc).toOuterMeasure {t | ¬ S z (t.eval z)} ≤
      ENNReal.ofReal (ε + 1 / 10) := by
    rw [ENNReal.ofReal_add hε (by norm_num)]
    exact hbind_le.trans (add_le_add (hswap ▸ havg_le) le_rfl)
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) htot_enn

/-! ### Randomized lifting theorems (Theorem 14 / Theorem 1) -/

/-- **Theorem 14** (`thm:14`, Restatement of Theorem 1): any public-coin protocol `π` for
`S ∘ G` of depth at most `c` and error `ε` yields a randomized decision tree `T` solving `S` with
error at most `ε + 1 / 10` and worst-case depth `d` satisfying `d * b ≤ 1600 * c` (and
`d ≤ 1600 * c / b`), whenever `n ≥ 2` and `b ≥ 40000 * log₂ n`. -/
theorem thm_14_randomized_lifting {n b c : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (S : SearchProblem n O)
    (π : Communication.PublicCoin (Fin n → BitString b) (Fin n → BitString b) O) (ε : ℝ)
    (hc : π.depth ≤ (c : ℕ∞)) (hπ : π.Solves ε (composeGadget S) Set.univ Set.univ) :
    ∃ T : RandomizedDecisionTree n O,
      (decisionTreeRandomizedCost n O).Solves T (ε + 1 / 10) S Set.univ ∧
      (∀ t ∈ T.support, t.depth * b ≤ 1600 * c) ∧
      (∀ t ∈ T.support, (t.depth : ℝ) ≤ 1600 * (c : ℝ) / (b : ℝ)) := by
  classical
  obtain ⟨P₀, _⟩ := π.support_nonempty
  let o₀ : O := protocolOutput P₀
  have hb_pos : 0 < b := hb_pos_nat hn hb
  have hb_pos_real : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hε_nonneg : 0 ≤ ε :=
    Communication.PublicCoin.errorProb_nonneg.trans
      (hπ (fun _ _ => false) trivial (fun _ _ => false) trivial)
  let d : ℕ := (1600 * c) / b
  have hd_mul : d * b ≤ 1600 * c := Nat.div_mul_le_self (1600 * c) b
  have hd_real : (d : ℝ) ≤ 1600 * (c : ℝ) / (b : ℝ) :=
    (le_div_iff₀ hb_pos_real).mpr (by exact_mod_cast hd_mul)
  by_cases hnd : n ≤ d
  · let f : (Fin n → Bool) → O := fun z => if h : ∃ o, S z o then h.choose else o₀
    obtain ⟨t, ht_comp, ht_depth⟩ := DecisionTree.exists_computes f
    rw [Fintype.card_fin] at ht_depth
    refine ⟨PMF.pure t, ?_, ?_, ?_⟩
    · rw [decisionTreeSolves_iff]
      intro z _
      rw [Cslib.RandomizedCost.errorProb_pure]
      by_cases hz : ∃ o, S z o
      · have hS : S z (t.eval z) := by
          rw [ht_comp z]; simp only [f, hz, ↓reduceDIte]; exact hz.choose_spec
        split_ifs with h_if
        · linarith
        · exact False.elim (h_if hS)
      · have hz0 : IsConsistent (initState n b).ρ z := by
          rw [isConsistent_iff, initState_ρ]
          intro _ _ h
          simp at h
        obtain ⟨⟨x, y⟩, hxy⟩ := statePreimageNonempty hn hb (initState n b) z hz0
        rw [initState_𝒳, initState_𝒴, mem_gadgetPreimage] at hxy
        have h1 : π.errorProb (composeGadget S) x y = 1 := by
          rw [publicCoinErrorProb_eq]
          have huniv : {P : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O |
              ¬ composeGadget S x y (P.run x y)} = Set.univ := by
            ext P
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, composeGadget_iff, hxy.2.2]
            exact fun hS => hz ⟨P.run x y, hS⟩
          rw [huniv, PMF.toOuterMeasure_apply]; simp [π.tsum_coe]
        have h1ε : 1 ≤ ε := h1 ▸ hπ x trivial y trivial
        split_ifs <;> linarith
    · intro u hu
      rw [(PMF.mem_support_pure_iff _ _).mp hu]
      exact (Nat.mul_le_mul_right b (ht_depth.trans hnd)).trans hd_mul
    · intro u hu
      rw [(PMF.mem_support_pure_iff _ _).mp hu]
      have hdn : (t.depth : ℝ) ≤ (d : ℝ) := by exact_mod_cast ht_depth.trans hnd
      exact hdn.trans hd_real
  · have hdn : d < n := lt_of_not_ge hnd
    have hc_lt : 1600 * c < n * b := (Nat.div_lt_iff_lt_mul hb_pos).mp hdn
    have hc_nb : c ≤ n * b := by omega
    have hd_lt : 1600 * c < (d + 1) * b := by
      have hdiv : b * d + 1600 * c % b = 1600 * c := Nat.div_add_mod (1600 * c) b
      have hmod := Nat.mod_lt (1600 * c) hb_pos
      nlinarith
    let τ_bit : ℝ := (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ))
    let simTrunc : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O →
        RandomizedDecisionTree n O :=
      fun P => (simTree hn hb τ_bit 0 le_rfl P (initState n b)).map (fun t => truncateTree d t o₀)
    refine ⟨π.bind simTrunc, ?_, ?_, ?_⟩
    · rw [decisionTreeSolves_iff]
      intro z _
      rw [decisionTreeErrorProb_eq]
      have hz0 : IsConsistent (initState n b).ρ z := by
        rw [isConsistent_iff, initState_ρ]
        intro _ _ h
        simp at h
      have hPre : (gadgetPreimage Finset.univ Finset.univ z).Nonempty :=
        statePreimageNonempty hn hb (initState n b) z hz0
      refine avg_errorProb_of_pointwise π simTrunc S z hPre hε_nonneg
        (fun x y => hπ x trivial y trivial) (fun P hP => ?_)
      have hPc : P.depth ≤ c := Nat.cast_le.mp (Communication.PublicCoin.depth_le_iff.mp hc P hP)
      exact simTrunc_error_le hn hb hc_nb hd_lt hPc S o₀ z hPre
    · intro t ht
      obtain ⟨P, _, ht'⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
      obtain ⟨u, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht'
      exact (Nat.mul_le_mul_right b (depth_truncateTree_le d u o₀)).trans hd_mul
    · intro t ht
      obtain ⟨P, _, ht'⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
      obtain ⟨u, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht'
      have hle : ((truncateTree d u o₀).depth : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast depth_truncateTree_le d u o₀
      exact hle.trans hd_real

/-- **Theorem 1** (`thm:1`, Randomized lifting): public-coin communication complexity of `S ∘ G`
at error `ε` lifts to randomized decision-tree complexity of `S` at error `ε + 1 / 10` with depth
at most `1600 * c / b`. -/
theorem thm_1_randomized_lifting {n b c : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (S : SearchProblem n O)
    (π : Communication.PublicCoin (Fin n → BitString b) (Fin n → BitString b) O) (ε : ℝ)
    (hc : π.depth ≤ (c : ℕ∞)) (hπ : π.Solves ε (composeGadget S) Set.univ Set.univ) :
    ∃ T : RandomizedDecisionTree n O,
      (decisionTreeRandomizedCost n O).Solves T (ε + 1 / 10) S Set.univ ∧
      (∀ t ∈ T.support, t.depth * b ≤ 1600 * c) ∧
      (∀ t ∈ T.support, (t.depth : ℝ) ≤ 1600 * (c : ℝ) / (b : ℝ)) :=
  thm_14_randomized_lifting hn hb S π ε hc hπ

/-- `ecomplexity` corollary of Theorem 1: `(decisionTreeRandomizedCost n O).ecomplexity` is at
most `1600 * c / b`. -/
theorem thm_1_randomized_lifting_ecomplexity {n b c : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (S : SearchProblem n O)
    (π : Communication.PublicCoin (Fin n → BitString b) (Fin n → BitString b) O) (ε : ℝ)
    (hc : π.depth ≤ (c : ℕ∞)) (hπ : π.Solves ε (composeGadget S) Set.univ Set.univ) :
    (decisionTreeRandomizedCost n O).ecomplexity (ε + 1 / 10) S Set.univ ≤
      ((1600 * c / b : ℕ) : ℕ∞) := by
  obtain ⟨T, hT, hmul, _⟩ := thm_1_randomized_lifting hn hb S π ε hc hπ
  have hb_pos : 0 < b := hb_pos_nat hn hb
  refine (Cslib.RandomizedCost.ecomplexity_le_maxCost hT).trans ?_
  refine Cslib.Probability.PMF.maxCost_le_iff.mpr fun t ht => ?_
  exact_mod_cast (Nat.le_div_iff_mul_le hb_pos).mpr (hmul t ht)

/-- Private-coin corollary of Theorem 1 via `Communication.PrivateCoin.toPublicCoin`. -/
theorem thm_1_randomized_lifting_privateCoin {n b c rA rB : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (S : SearchProblem n O)
    (P : Communication.PrivateCoin rA rB (Fin n → BitString b) (Fin n → BitString b) O)
    (ε : ℝ) (hc : P.depth ≤ c) (hP : P.Solves ε (composeGadget S) Set.univ Set.univ) :
    ∃ T : RandomizedDecisionTree n O,
      (decisionTreeRandomizedCost n O).Solves T (ε + 1 / 10) S Set.univ ∧
      (∀ t ∈ T.support, t.depth * b ≤ 1600 * c) ∧
      (∀ t ∈ T.support, (t.depth : ℝ) ≤ 1600 * (c : ℝ) / (b : ℝ)) :=
  thm_1_randomized_lifting hn hb S P.toPublicCoin ε
    (P.depth_toPublicCoin_le.trans (Nat.cast_le.mpr hc)) hP.toPublicCoin

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

/-- Concrete deterministic protocol on `n = 2` coordinates of depth at most `b + 1` computing
`innerProdGadget b (x 0) (y 0)`: Alice sends the `b` bits of `x 0` and Bob announces the inner
product. -/
@[expose] def projCoord0Protocol (b : ℕ) :
    Communication.Protocol (Fin 2 → BitString b) (Fin 2 → BitString b) Bool :=
  Communication.Protocol.aliceSend b (fun x => x 0) fun a =>
    .bob (fun y => innerProdGadget b a (y 0)) (.output false) (.output true)

/-- Running `projCoord0Protocol b` on `(x, y)` outputs `innerProdGadget b (x 0) (y 0)`. -/
theorem projCoord0Protocol_run (b : ℕ) (x y : Fin 2 → BitString b) :
    (projCoord0Protocol b).run x y = innerProdGadget b (x 0) (y 0) := by
  rw [projCoord0Protocol, Communication.Protocol.run_aliceSend,
    Communication.Protocol.run_bob, Communication.Protocol.run_output,
    Communication.Protocol.run_output]
  cases innerProdGadget b (x 0) (y 0) <;> rfl

/-- The depth of `projCoord0Protocol b` is at most `b + 1`. -/
theorem projCoord0Protocol_depth_le (b : ℕ) : (projCoord0Protocol b).depth ≤ b + 1 := by
  refine Communication.Protocol.depth_aliceSend_le fun a => ?_
  simp [Communication.Protocol.depth_bob, Communication.Protocol.depth_output]

private theorem logb_two_bound_40000 :
    (40000 : ℝ) * Real.logb 2 (2 : ℕ) ≤ (40000 : ℝ) := by
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
  norm_num

private theorem projCoord0_solves_compose :
    let S : SearchProblem 2 Bool := fun z o => z 0 = o
    (projCoord0Protocol 40000).Solves (composeGadget S) Set.univ Set.univ := by
  intro S x _ y _
  rw [composeGadget_iff, projCoord0Protocol_run]
  rfl

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_1_randomized_lifting` with
`n = 2`, `b = 40000`, `c = 40001`, `O = Bool`, `S z o := z 0 = o`, and `ε = 0`. -/
theorem thm_1_randomized_lifting_nonvacuity :
    let S : SearchProblem 2 Bool := fun z o => z 0 = o
    let π : Communication.PublicCoin (Fin 2 → BitString 40000)
        (Fin 2 → BitString 40000) Bool := PMF.pure (projCoord0Protocol 40000)
    2 ≤ (2 : ℕ) ∧ (40000 : ℝ) * Real.logb 2 (2 : ℕ) ≤ (40000 : ℝ) ∧
      π.depth ≤ (40001 : ℕ∞) ∧ π.Solves (0 : ℝ) (composeGadget S) Set.univ Set.univ ∧
      ∃ T : RandomizedDecisionTree 2 Bool,
        (decisionTreeRandomizedCost 2 Bool).Solves T ((0 : ℝ) + 1 / 10) S Set.univ ∧
        (∀ t ∈ T.support, t.depth * 40000 ≤ 1600 * 40001) ∧
        (∀ t ∈ T.support, (t.depth : ℝ) ≤ 1600 * (40001 : ℝ) / (40000 : ℝ)) := by
  intro S π
  have hdet := projCoord0_solves_compose
  have hc : π.depth ≤ (40001 : ℕ∞) := by
    rw [Communication.PublicCoin.depth_pure]
    exact_mod_cast projCoord0Protocol_depth_le 40000
  have hπ : π.Solves (0 : ℝ) (composeGadget S) Set.univ Set.univ :=
    Communication.PublicCoin.solves_pure hdet le_rfl
  exact ⟨le_rfl, logb_two_bound_40000, hc, hπ,
    thm_1_randomized_lifting le_rfl logb_two_bound_40000 S π 0 hc hπ⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_2_deterministic_lifting` with
`n = 2`, `b = 40000`, `O = Bool`, and `S z o := z 0 = o`. -/
theorem thm_2_deterministic_lifting_nonvacuity :
    let S : SearchProblem 2 Bool := fun z o => z 0 = o
    let P := projCoord0Protocol 40000
    2 ≤ (2 : ℕ) ∧ (40000 : ℝ) * Real.logb 2 (2 : ℕ) ≤ (40000 : ℝ) ∧
      P.Solves (composeGadget S) Set.univ Set.univ ∧
      ∃ T : DecisionTree (Fin 2) Bool,
        (∀ z, S z (T.eval z)) ∧ T.depth * 40000 ≤ 768 * P.depth := by
  intro S P
  have hP := projCoord0_solves_compose
  exact ⟨le_rfl, logb_two_bound_40000, hP,
    thm_2_deterministic_lifting le_rfl logb_two_bound_40000 S P hP⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_7_main_technical_tool` on
`PMF.uniformOfFintype (Fin 2 → BitString 40000)` with `δX = 0.9` and `δY = 0.9`. -/
theorem thm_7_main_technical_tool_nonvacuity :
    let X : PMF (Fin 2 → BitString 40000) := PMF.uniformOfFintype (Fin 2 → BitString 40000)
    2 ≤ (2 : ℕ) ∧ (40000 : ℝ) * Real.logb 2 (2 : ℕ) ≤ (40000 : ℝ) ∧
      (1.3 : ℝ) ≤ 0.9 + 0.9 ∧ (0.1 : ℝ) ≤ 0.9 ∧
      IsDeltaDense 2 40000 0.9 X ∧
      (X.toOuterMeasure {α | IsEtaBad (0.9 / 2.01) X α}).toReal ≤
        (2 : ℝ) ^ (-((0.01 : ℝ) * 40000)) := by
  intro X
  have hX : IsDeltaDense 2 40000 0.9 X := by
    rw [isDeltaDense_iff_isDeltaDenseOn_univ]
    exact isDeltaDenseOn_univ_of_univ 2 40000 Finset.univ
  exact ⟨le_rfl, logb_two_bound_40000, by norm_num, by norm_num, hX,
    thm_7_main_technical_tool le_rfl logb_two_bound_40000 (by norm_num) (by norm_num) hX hX⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `lem_8_uniformMarginals_dist_le`
on `Finset.univ`, `PartialAssignment.empty`, and `z := fun i : Fin 2 => decide (i = 0)`. -/
theorem lem_8_uniformMarginals_dist_le_nonvacuity :
    let 𝒳 : Finset (Fin 2 → BitString 40000) := Finset.univ
    let ρ : Restriction 2 := PartialAssignment.empty
    let z : Fin 2 → Bool := fun i => decide (i = 0)
    2 ≤ (2 : ℕ) ∧ (40000 : ℝ) * Real.logb 2 (2 : ℕ) ≤ (40000 : ℝ) ∧
      IsRhoStructured ρ (PMF.uniformOfFinset 𝒳 Finset.univ_nonempty)
        (PMF.uniformOfFinset 𝒳 Finset.univ_nonempty) ∧
      IsConsistent ρ z ∧
      ∃ hPre : (gadgetPreimage 𝒳 𝒳 z).Nonempty,
        dist ((PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒳 z) hPre).map Prod.fst)
            (PMF.uniformOfFinset 𝒳 Finset.univ_nonempty) ≤ 1 / (2 : ℝ) ^ 3 ∧
          dist ((PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒳 z) hPre).map Prod.snd)
            (PMF.uniformOfFinset 𝒳 Finset.univ_nonempty) ≤ 1 / (2 : ℝ) ^ 3 := by
  intro 𝒳 ρ z
  have hρ : IsRhoStructured ρ (PMF.uniformOfFinset 𝒳 Finset.univ_nonempty)
      (PMF.uniformOfFinset 𝒳 Finset.univ_nonempty) := (initState 2 40000).hStruct
  have hz : IsConsistent ρ z := by
    rw [isConsistent_iff]
    intro _ _ h
    dsimp [ρ] at h
    simp at h
  have hPre : (gadgetPreimage 𝒳 𝒳 z).Nonempty :=
    statePreimageNonempty le_rfl logb_two_bound_40000 (initState 2 40000) z hz
  exact ⟨le_rfl, logb_two_bound_40000, hρ, hz, hPre,
    lem_8_uniformMarginals_dist_le le_rfl logb_two_bound_40000 Finset.univ_nonempty
      Finset.univ_nonempty hρ hz hPre⟩

end Papers.lipics_icalp_2019_35

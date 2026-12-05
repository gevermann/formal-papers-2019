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

import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier-Theoretic Badness Bound for Inner-Product Lifting

This module proves the Fourier-theoretic pseudorandomness results from Section 5 (and Section 2,
Theorem 7) of Chattopadhyay, Filmus, Koroth, Meir, and Pitassi, *Query-To-Communication Lifting
for BPP Using Inner Product* (ICALP 2019):

1. `prop_21_not_isEpsBadOn_of_isEpsBiasedWrt` (Proposition 21): `ε`-biased implies not `ε`-bad.
2. `prop_22_prob_not_isEpsBiasedWrt_le` (Proposition 22): probability bound on not `ε`-biased.
3. `lem_19_prob_isEpsBadOn_le` (Lemma 19): probability bound on `ε`-badness on `J`.
4. `thm_17_prob_isEtaBad_le` and `thm_7_main_technical_tool` (Theorem 17 / Theorem 7): main
   technical tool bounding the probability of `η`-badness.
5. `IsEtaBadOn`, `prob_isEtaBad_restrict_le`, `prob_isEtaBad_projPMF_le`, and
   `two_rpow_neg_001_mul_le_half`: subset restrictions for lifting theorems.
-/

public section

namespace Papers.lipics_icalp_2019_35

open Cslib Cslib.BitString Cslib.Probability
open scoped BigOperators Finset

/-! ### Analytic, measure, and Fourier-expansion helpers -/

private theorem mem_gadgetEvent_iff {n b : ℕ} {I : Finset (Fin n)} {α : Fin n → BitString b}
    {σ : I → Bool} {y : Fin n → BitString b} :
    y ∈ gadgetEvent I α σ ↔ ∀ i : I, innerProdGadget b (α i.1) (y i.1) = σ i := Iff.rfl

private theorem gadgetEvent_empty {n b : ℕ} (α : Fin n → BitString b)
    (σ : ↥(∅ : Finset (Fin n)) → Bool) : gadgetEvent ∅ α σ = Set.univ :=
  Set.eq_univ_of_forall fun _ i => False.elim (Finset.notMem_empty _ i.2)

private theorem jointSlice_eq_toReal {n b : ℕ} (Y : PMF (Fin n → BitString b))
    (I J : Finset (Fin n)) (βJ : J → BitString b) (βI : I → BitString b) :
    jointSlice Y I J βJ βI = (Y.toOuterMeasure {y | I.restrict y = βI ∧
      J.restrict y = βJ}).toReal :=
  rfl

private theorem hadamardCoeff_eq {n b : ℕ} {I : Finset (Fin n)}
    (f : (I → BitString b) → ℝ) (γ : I → BitString b) :
    hadamardCoeff f γ = ((2 : ℝ) ^ (b * I.card))⁻¹ *
      ∑ y : I → BitString b, f y * signVal (∑ i : I, innerProdGadget b (γ i) (y i)) := rfl

private theorem one_add_rpow_sub_one_le {t : ℝ} (ht0 : 0 ≤ t) {k : ℕ}
    (hkt : (k : ℝ) * t ≤ 1 / 2) : (1 + t) ^ k - 1 ≤ 2 * (k : ℝ) * t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkt' : (k : ℝ) * t ≤ 1 / 2 := by
      have : (k : ℝ) * t ≤ ((k + 1 : ℕ) : ℝ) * t := by
        gcongr
        exact Nat.le_add_right k 1
      exact this.trans hkt
    have ih' := ih hkt'
    have hstep : (1 + t) ^ (k + 1) ≤ (1 + 2 * (k : ℝ) * t) * (1 + t) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hquad : (k : ℝ) * t ^ 2 ≤ t / 2 := by
      calc (k : ℝ) * t ^ 2 = ((k : ℝ) * t) * t := by ring
        _ ≤ (1 / 2) * t := mul_le_mul_of_nonneg_right hkt' ht0
        _ = t / 2 := by ring
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
    rw [hcast]
    nlinarith

private theorem sum_pow_card_erase_empty (α : Type*) [Fintype α] [DecidableEq α] (t : ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Finset α)).erase ∅, t ^ S.card =
      (1 + t) ^ Fintype.card α - 1 := by
  have h0 := Finset.add_sum_erase Finset.univ (fun S : Finset α => t ^ S.card)
    (Finset.mem_univ (∅ : Finset α))
  simp only [Finset.card_empty, pow_zero] at h0
  have hprod : (1 + t) ^ Fintype.card α = ∑ S : Finset α, t ^ S.card := by
    calc (1 + t) ^ Fintype.card α = ∏ _i : α, (1 + t) := by simp [Finset.prod_const]
      _ = ∑ S ∈ (Finset.univ : Finset α).powerset, ∏ _i ∈ S, t := Finset.prod_one_add _
      _ = ∑ S : Finset α, t ^ S.card := by
          rw [Finset.powerset_univ]
          refine Finset.sum_congr rfl fun S _ => by simp
  linarith

private theorem indicator_eq_sum_signVal {α : Type*} [Fintype α]
    (u σ : α → Bool) :
    (if u = σ then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ Fintype.card α)⁻¹ *
        ∑ S : Finset α, signVal (∑ i ∈ S, u i) * signVal (∑ i ∈ S, σ i) := by
  classical
  have hprod :
      ∑ S : Finset α, signVal (∑ i ∈ S, u i) * signVal (∑ i ∈ S, σ i) =
        ∏ i : α, (1 + signVal (u i) * signVal (σ i)) := by
    rw [Finset.prod_one_add, ← Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [signVal_sum, Finset.prod_mul_distrib]
  have hterm (i : α) :
      (1 : ℝ) + signVal (u i) * signVal (σ i) = if u i = σ i then 2 else 0 := by
    cases u i <;> cases σ i <;> norm_num
  rw [hprod]
  simp_rw [hterm]
  by_cases h : u = σ
  · subst h
    simp [Finset.prod_const]
  · have hex : ∃ i : α, u i ≠ σ i := by
      by_contra hcon
      push Not at hcon
      exact h (funext hcon)
    obtain ⟨i, hi⟩ := hex
    have hzero : (∏ j : α, if u j = σ j then (2 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [h, hzero]

private theorem toOuterMeasure_ne_top {α : Type*} (X : PMF α) (S : Set α) :
    X.toOuterMeasure S ≠ ⊤ := by
  classical
  have hle : X.toOuterMeasure S ≤ X.toOuterMeasure Set.univ :=
    X.toOuterMeasure.mono (Set.subset_univ S)
  have huniv : X.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply]
    simp only [Set.indicator_univ]
    exact X.tsum_coe
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans_eq huniv)

private theorem toOuterMeasure_univ_toReal {α : Type*} [Finite α] (X : PMF α) :
    (X.toOuterMeasure Set.univ).toReal = 1 := by
  let _ := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simpa using Cslib.Probability.PMF.sum_toReal X

private theorem toOuterMeasure_mono_toReal {α : Type*} (X : PMF α)
    {A B : Set α} (h : A ⊆ B) :
    (X.toOuterMeasure A).toReal ≤ (X.toOuterMeasure B).toReal :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top X B) (X.toOuterMeasure.mono h)

private theorem toOuterMeasure_subset_biUnion_le {α β : Type*} [Finite α] (X : PMF α)
    {A : Set α} {S : Finset β} {E : β → Set α} (hsub : A ⊆ ⋃ b ∈ S, E b) :
    (X.toOuterMeasure A).toReal ≤ ∑ b ∈ S, (X.toOuterMeasure (E b)).toReal := by
  classical
  let _ := Fintype.ofFinite α
  calc (X.toOuterMeasure A).toReal
      ≤ (X.toOuterMeasure (⋃ b ∈ S, E b)).toReal := toOuterMeasure_mono_toReal X hsub
    _ = ∑ a : α, if a ∈ ⋃ b ∈ S, E b then (X a).toReal else 0 :=
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal _ _
    _ ≤ ∑ a : α, ∑ b ∈ S, if a ∈ E b then (X a).toReal else 0 := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : a ∈ ⋃ b ∈ S, E b
        · obtain ⟨b, hb, hab⟩ := Set.mem_iUnion₂.mp ha
          calc (if a ∈ ⋃ b ∈ S, E b then (X a).toReal else 0)
              = (if a ∈ E b then (X a).toReal else 0) := by simp [ha, hab]
            _ ≤ ∑ b' ∈ S, if a ∈ E b' then (X a).toReal else 0 :=
                Finset.single_le_sum (f := fun b' => if a ∈ E b' then (X a).toReal else 0)
                  (fun _ _ => by positivity) hb
        · simp only [ha, ↓reduceIte]
          exact Finset.sum_nonneg fun _ _ => by positivity
    _ = ∑ b ∈ S, (X.toOuterMeasure (E b)).toReal := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        convert (Cslib.Probability.PMF.toOuterMeasure_apply_toReal X (E b)).symm

private theorem rpow_logb_bounds {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) :
    (40000 : ℝ) ≤ (b : ℝ) ∧ (n : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) / 40000) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hb_ge : (40000 : ℝ) ≤ b := by linarith
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) / 40000) := by
    have hlog_le : Real.logb 2 n ≤ (b : ℝ) / 40000 := by linarith
    calc (n : ℝ) = (2 : ℝ) ^ Real.logb 2 n :=
      (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
      _ ≤ (2 : ℝ) ^ ((b : ℝ) / 40000) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
  exact ⟨hb_ge, hn_le⟩

private theorem rpow_2b_mul_rpow_neg {b : ℕ} (c : ℝ) :
    ((2 : ℝ) ^ b) ^ c = (2 : ℝ) ^ (c * (b : ℝ)) := by
  rw [← Real.rpow_natCast (2 : ℝ) b, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

private theorem sum_nonempty_rpow_01_le_one {k b : ℕ} (hb : (40000 : ℝ) ≤ b)
    (hk : (k : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) / 40000)) :
    (1 + (2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ))) ^ k - 1 ≤ 1 := by
  let t : ℝ := (2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ))
  have ht0 : 0 ≤ t := by positivity
  have hkt : (k : ℝ) * t ≤ 1 / 2 := by
    calc (k : ℝ) * t ≤ (2 : ℝ) ^ ((b : ℝ) / 40000) * (2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ)) :=
          mul_le_mul_of_nonneg_right hk ht0
      _ = (2 : ℝ) ^ ((b : ℝ) / 40000 - (0.1 : ℝ) * (b : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have h1 := one_add_rpow_sub_one_le ht0 hkt
  change (1 + t) ^ k - 1 ≤ 1
  linarith

private theorem sum_nonempty_rpow_01_le_005 {n b : ℕ} (hb : (40000 : ℝ) ≤ b)
    (hn : (n : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) / 40000)) :
    (1 + ((2 : ℝ) ^ b) ^ (-(0.1 : ℝ))) ^ n - 1 ≤ ((2 : ℝ) ^ b) ^ (-(0.05 : ℝ)) := by
  let t : ℝ := ((2 : ℝ) ^ b) ^ (-(0.1 : ℝ))
  have ht_eq : t = (2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ)) := rpow_2b_mul_rpow_neg (-0.1)
  have ht0 : 0 ≤ t := by positivity
  have hnt_rpow : (n : ℝ) * t ≤ (2 : ℝ) ^ ((b : ℝ) / 40000 - (0.1 : ℝ) * (b : ℝ)) := by
    rw [ht_eq]
    calc (n : ℝ) * (2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ))
        ≤ (2 : ℝ) ^ ((b : ℝ) / 40000) * (2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ)) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = (2 : ℝ) ^ ((b : ℝ) / 40000 - (0.1 : ℝ) * (b : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hnt_half : (n : ℝ) * t ≤ 1 / 2 := by
    calc (n : ℝ) * t ≤ (2 : ℝ) ^ ((b : ℝ) / 40000 - (0.1 : ℝ) * (b : ℝ)) := hnt_rpow
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have h1 := one_add_rpow_sub_one_le ht0 hnt_half
  calc (1 + t) ^ n - 1 ≤ 2 * ((n : ℝ) * t) := by linarith
    _ ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((b : ℝ) / 40000 - (0.1 : ℝ) * (b : ℝ)) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_left hnt_rpow (by norm_num)
    _ = (2 : ℝ) ^ (1 + ((b : ℝ) / 40000 - (0.1 : ℝ) * (b : ℝ))) := by
        rw [← Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ (-(0.05 : ℝ) * (b : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = ((2 : ℝ) ^ b) ^ (-(0.05 : ℝ)) := (rpow_2b_mul_rpow_neg (-0.05)).symm

private theorem sum_nonempty_rpow_delta_le_one {n b : ℕ} {δY : ℝ} (hb : (40000 : ℝ) ≤ b)
    (hn : (n : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) / 40000)) (hδY : 0.1 ≤ δY) :
    (1 + ((2 : ℝ) ^ b) ^ (-(δY * 0.01 / 2.01))) ^ n - 1 ≤ 1 := by
  let c : ℝ := δY * 0.01 / 2.01
  let s : ℝ := ((2 : ℝ) ^ b) ^ (-c)
  have hs_eq : s = (2 : ℝ) ^ (-c * (b : ℝ)) := rpow_2b_mul_rpow_neg (-c)
  have hs0 : 0 ≤ s := by positivity
  have hc_ge : (1 : ℝ) / 2500 ≤ c := by
    have h1 : (0.1 : ℝ) * 0.01 / 2.01 ≤ δY * 0.01 / 2.01 := by gcongr
    have h2 : (1 : ℝ) / 2500 ≤ (0.1 : ℝ) * 0.01 / 2.01 := by norm_num
    exact h2.trans h1
  have hns : (n : ℝ) * s ≤ 1 / 2 := by
    rw [hs_eq]
    calc (n : ℝ) * (2 : ℝ) ^ (-c * (b : ℝ))
        ≤ (2 : ℝ) ^ ((b : ℝ) / 40000) * (2 : ℝ) ^ (-c * (b : ℝ)) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = (2 : ℝ) ^ ((b : ℝ) / 40000 - c * (b : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hcb : (1 : ℝ) / 2500 * (b : ℝ) ≤ c * (b : ℝ) := by gcongr
          linarith
      _ = 1 / 2 := by norm_num
  have h1 := one_add_rpow_sub_one_le hs0 hns
  change (1 + s) ^ n - 1 ≤ 1
  linarith

/-! ### Proposition 21: `ε`-biased implies not `ε`-bad -/

private theorem sum_filter_restrict_jointSlice {n b : ℕ} (Y : PMF (Fin n → BitString b))
    (S₀ J : Finset (Fin n)) (βS₀ : S₀ → BitString b) (βJ : J → BitString b) :
    (∑ y : Fin n → BitString b with S₀.restrict y = βS₀,
        if J.restrict y = βJ then (Y y).toReal else 0) =
      jointSlice Y S₀ J βJ βS₀ := by
  classical
  rw [jointSlice_eq_toReal, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hS : S₀.restrict y = βS₀ <;> by_cases hJ : J.restrict y = βJ <;> simp [hS, hJ]

private theorem slice_gadget_expand {n b : ℕ} (Y : PMF (Fin n → BitString b))
    (I J : Finset (Fin n)) (βJ : J → BitString b) (α : Fin n → BitString b) (σ : I → Bool) :
    (Y.toOuterMeasure ({y | J.restrict y = βJ} ∩ gadgetEvent I α σ)).toReal -
        (2 : ℝ) ^ (-(I.card : ℝ)) * (Y.toOuterMeasure {y | J.restrict y = βJ}).toReal =
      ((2 : ℝ) ^ I.card)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset (Finset I)).erase ∅,
          signVal (∑ i ∈ S, σ i) *
            ((2 : ℝ) ^ (b * S.card) *
              hadamardCoeff (jointSlice Y (S.map ⟨Subtype.val, Subtype.val_injective⟩) J βJ)
                ((S.map ⟨Subtype.val, Subtype.val_injective⟩).restrict α)) := by
  classical
  have hL :
      (Y.toOuterMeasure ({y | J.restrict y = βJ} ∩ gadgetEvent I α σ)).toReal =
        ((2 : ℝ) ^ I.card)⁻¹ *
          ∑ S : Finset I, signVal (∑ i ∈ S, σ i) *
            ∑ y : Fin n → BitString b,
              (if J.restrict y = βJ then (Y y).toReal else 0) *
                signVal (∑ i ∈ S, innerProdGadget b (α i.1) (y i.1)) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hterm (y : Fin n → BitString b) :
        (if y ∈ {y | J.restrict y = βJ} ∩ gadgetEvent I α σ then (Y y).toReal else 0) =
          (if J.restrict y = βJ then (Y y).toReal else 0) *
            (if (fun i : I => innerProdGadget b (α i.1) (y i.1)) = σ then 1 else 0) := by
      have hg : y ∈ gadgetEvent I α σ ↔ (fun i : I => innerProdGadget b (α i.1) (y i.1)) = σ :=
        mem_gadgetEvent_iff.trans funext_iff.symm
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hg]
      by_cases h1 : J.restrict y = βJ <;>
        by_cases h2 : (fun i : I => innerProdGadget b (α i.1) (y i.1)) = σ
      · simp only [h1, h2, and_self, ↓reduceIte, mul_one]
      · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]
      · simp only [h1, false_and, ↓reduceIte, zero_mul]
      · simp only [h1, false_and, ↓reduceIte, zero_mul]
    trans ∑ y : Fin n → BitString b,
        (if J.restrict y = βJ then (Y y).toReal else 0) *
          (((2 : ℝ) ^ Fintype.card I)⁻¹ *
            ∑ S : Finset I,
              signVal (∑ i ∈ S, innerProdGadget b (α i.1) (y i.1)) *
                signVal (∑ i ∈ S, σ i))
    · refine Finset.sum_congr rfl fun y _ => ?_
      convert (hterm y).trans ?_
      rw [indicator_eq_sum_signVal _ σ]
    simp only [Fintype.card_coe]
    have hinner (y : Fin n → BitString b) :
        (if J.restrict y = βJ then (Y y).toReal else 0) *
            (((2 : ℝ) ^ I.card)⁻¹ *
              ∑ S : Finset I,
                signVal (∑ i ∈ S, innerProdGadget b (α i.1) (y i.1)) *
                  signVal (∑ i ∈ S, σ i)) =
          ((2 : ℝ) ^ I.card)⁻¹ *
            ∑ S : Finset I,
              signVal (∑ i ∈ S, σ i) *
                ((if J.restrict y = βJ then (Y y).toReal else 0) *
                  signVal (∑ i ∈ S, innerProdGadget b (α i.1) (y i.1))) := by
      rw [← mul_assoc, mul_comm (if J.restrict y = βJ then (Y y).toReal else 0), mul_assoc,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun S _ => by ring
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum]
  rw [hL, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset I))]
  have h_empty :
      signVal (∑ i ∈ (∅ : Finset I), σ i) *
          ∑ y : Fin n → BitString b,
            (if J.restrict y = βJ then (Y y).toReal else 0) *
              signVal (∑ i ∈ (∅ : Finset I), innerProdGadget b (α i.1) (y i.1)) =
        (Y.toOuterMeasure {y | J.restrict y = βJ}).toReal := by
    simp only [Finset.sum_empty]
    change signVal false * ∑ y, (if J.restrict y = βJ then (Y y).toReal else 0) * signVal false = _
    simp only [signVal_false, one_mul, mul_one]
    convert (Cslib.Probability.PMF.toOuterMeasure_apply_toReal Y {y | J.restrict y = βJ}).symm
  rw [h_empty, mul_add]
  have hpow_inv : ((2 : ℝ) ^ I.card)⁻¹ = (2 : ℝ) ^ (-(I.card : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  have h_rest :
      ∑ S ∈ (Finset.univ : Finset (Finset I)).erase ∅,
          signVal (∑ i ∈ S, σ i) *
            ∑ y : Fin n → BitString b,
              (if J.restrict y = βJ then (Y y).toReal else 0) *
                signVal (∑ i ∈ S, innerProdGadget b (α i.1) (y i.1)) =
        ∑ S ∈ (Finset.univ : Finset (Finset I)).erase ∅,
          signVal (∑ i ∈ S, σ i) *
            ((2 : ℝ) ^ (b * S.card) *
              hadamardCoeff (jointSlice Y (S.map ⟨Subtype.val, Subtype.val_injective⟩) J βJ)
                ((S.map ⟨Subtype.val, Subtype.val_injective⟩).restrict α)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    let S₀ : Finset (Fin n) := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS₀card : S₀.card = S.card := Finset.card_map _
    let eIdx : S ≃ S₀ :=
      { toFun := fun i => ⟨i.1.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
        invFun := fun j =>
          ⟨⟨j.1, by obtain ⟨i, _, hij⟩ := Finset.mem_map.mp j.2; exact hij ▸ i.2⟩, by
            obtain ⟨i, hi, hij⟩ := Finset.mem_map.mp j.2
            have hieq : i = ⟨j.1, hij ▸ i.2⟩ := Subtype.ext hij
            rwa [← hieq]⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    have hsum_y :
        (∑ y : Fin n → BitString b,
            (if J.restrict y = βJ then (Y y).toReal else 0) *
              signVal (∑ i ∈ S, innerProdGadget b (α i.1) (y i.1))) =
          ∑ βS₀ : S₀ → BitString b,
            jointSlice Y S₀ J βJ βS₀ *
              signVal (∑ j : S₀, innerProdGadget b (S₀.restrict α j) (βS₀ j)) := by
      rw [← Finset.sum_fiberwise Finset.univ S₀.restrict]
      refine Finset.sum_congr rfl fun βS₀ _ => ?_
      calc (∑ y with S₀.restrict y = βS₀,
              (if J.restrict y = βJ then (Y y).toReal else 0) *
                signVal (∑ i ∈ S, innerProdGadget b (α i.1) (y i.1)))
          = ∑ y with S₀.restrict y = βS₀,
              (if J.restrict y = βJ then (Y y).toReal else 0) *
                signVal (∑ j : S₀, innerProdGadget b (S₀.restrict α j) (βS₀ j)) := by
            refine Finset.sum_congr rfl fun y hy => ?_
            have hy' := (Finset.mem_filter.mp hy).2
            congr 2
            rw [← Finset.sum_coe_sort S]
            refine (Equiv.sum_comp eIdx.symm
              (fun i : S => innerProdGadget b (α i.1.1) (y i.1.1))).symm.trans ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj_eq : (eIdx.symm j).1.1 = j.1 :=
              congrArg Subtype.val (eIdx.apply_symm_apply j)
            have hyj : y j.1 = βS₀ j := congrFun hy' j
            change innerProdGadget b (α (eIdx.symm j).1.1) (y (eIdx.symm j).1.1) =
              innerProdGadget b (α j.1) (βS₀ j)
            rw [hj_eq, hyj]
        _ = (∑ y with S₀.restrict y = βS₀,
              if J.restrict y = βJ then (Y y).toReal else 0) *
              signVal (∑ j : S₀, innerProdGadget b (S₀.restrict α j) (βS₀ j)) :=
            (Finset.sum_mul _ _ _).symm
        _ = jointSlice Y S₀ J βJ βS₀ *
              signVal (∑ j : S₀, innerProdGadget b (S₀.restrict α j) (βS₀ j)) := by
            rw [sum_filter_restrict_jointSlice]
    rw [hsum_y, hadamardCoeff_eq, hS₀card]
    have hpow_ne : (2 : ℝ) ^ (b * S.card) ≠ 0 := by positivity
    rw [← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]
  rw [h_rest, hpow_inv]
  ring

private theorem prop_21_of_le {n b : ℕ} (hb : (40000 : ℝ) ≤ (b : ℝ))
    (hn : (n : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) / 40000)) {ε : ℝ} (hε : 0 < ε)
    {Y : PMF (Fin n → BitString b)} {J : Finset (Fin n)} {α : Fin n → BitString b}
    (h : IsEpsBiasedWrt ε Y J α) : ¬ IsEpsBadOn ε Y J α := by
  classical
  rw [isEpsBadOn_iff]
  rintro ⟨βJ, I, _hI, hIJ, σ, hgt⟩
  have hI_le_n : (I.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
  let t : ℝ := (2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ))
  have htail : (1 + t) ^ I.card - 1 ≤ 1 := sum_nonempty_rpow_01_le_one hb (hI_le_n.trans hn)
  have hbound :
      |(Y.toOuterMeasure ({y | J.restrict y = βJ} ∩ gadgetEvent I α σ)).toReal -
          (2 : ℝ) ^ (-(I.card : ℝ)) * (Y.toOuterMeasure {y | J.restrict y = βJ}).toReal| ≤
        (2 : ℝ) ^ (-(I.card : ℝ)) * ε := by
    rw [slice_gadget_expand, abs_mul, abs_of_nonneg (by positivity)]
    have h2 : ((2 : ℝ) ^ I.card)⁻¹ = (2 : ℝ) ^ (-(I.card : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∑ S ∈ (Finset.univ : Finset (Finset I)).erase ∅,
            signVal (∑ i ∈ S, σ i) *
              ((2 : ℝ) ^ (b * S.card) *
                hadamardCoeff (jointSlice Y (S.map ⟨Subtype.val, Subtype.val_injective⟩) J βJ)
                  ((S.map ⟨Subtype.val, Subtype.val_injective⟩).restrict α))|
        ≤ ∑ S ∈ (Finset.univ : Finset (Finset I)).erase ∅,
            |signVal (∑ i ∈ S, σ i) *
              ((2 : ℝ) ^ (b * S.card) *
                hadamardCoeff (jointSlice Y (S.map ⟨Subtype.val, Subtype.val_injective⟩) J βJ)
                  ((S.map ⟨Subtype.val, Subtype.val_injective⟩).restrict α))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset I)).erase ∅, ε * t ^ S.card := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
          let S₀ : Finset (Fin n) := S.map ⟨Subtype.val, Subtype.val_injective⟩
          have hS₀_ne : S₀.Nonempty := hS_ne.map
          have hS₀I : S₀ ⊆ I := by
            intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; exact i.2
          have hS₀J : Disjoint S₀ J := Disjoint.mono_left hS₀I hIJ
          have hS₀card : S₀.card = S.card := Finset.card_map _
          have hcoeff := (isEpsBiasedWrt_iff.mp h) S₀ hS₀_ne hS₀J βJ
          rw [abs_mul, abs_signVal, one_mul, abs_mul, abs_of_nonneg (by positivity)]
          calc (2 : ℝ) ^ (b * S.card) * |hadamardCoeff (jointSlice Y S₀ J βJ) (S₀.restrict α)|
              ≤ (2 : ℝ) ^ (b * S.card) * (ε * ((2 : ℝ) ^ b) ^ (-((1.1 : ℝ) * (S₀.card : ℝ)))) :=
                mul_le_mul_of_nonneg_left hcoeff (by positivity)
            _ = ε * t ^ S.card := by
                rw [hS₀card, ← Real.rpow_natCast (2 : ℝ) (b * S.card),
                  ← Real.rpow_natCast t S.card,
                  ← Real.rpow_natCast (2 : ℝ) b, ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_mul (by norm_num), mul_left_comm]
                congr 1
                rw [← Real.rpow_add (by norm_num)]
                congr 1
                push_cast
                ring
      _ = ε * ∑ S ∈ (Finset.univ : Finset (Finset I)).erase ∅, t ^ S.card :=
          (Finset.mul_sum _ _ _).symm
      _ = ε * ((1 + t) ^ I.card - 1) := by
          rw [sum_pow_card_erase_empty, Fintype.card_coe]
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left htail hε.le
      _ = ε := mul_one ε
  linarith

/-- **Proposition 21** (`prop:21`): If `α` is `ε`-biased for `Y` with respect to `J`, then `α`
is not `ε`-bad for `Y` on `J`. -/
theorem prop_21_not_isEpsBadOn_of_isEpsBiasedWrt {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) {ε : ℝ} (hε : 0 < ε)
    {Y : PMF (Fin n → BitString b)} {J : Finset (Fin n)} {α : Fin n → BitString b}
    (h : IsEpsBiasedWrt ε Y J α) : ¬ IsEpsBadOn ε Y J α := by
  obtain ⟨hb4, hn4⟩ := rpow_logb_bounds hn hb
  exact prop_21_of_le hb4 hn4 hε h

/-! ### Proposition 22: Probability bound on not `ε`-biased -/

private theorem parseval_hadamardCoeff {n b : ℕ} {I : Finset (Fin n)}
    (f : (I → BitString b) → ℝ) :
    ∑ γ : I → BitString b, hadamardCoeff f γ ^ 2 =
      ((2 : ℝ) ^ (b * I.card))⁻¹ * ∑ y : I → BitString b, f y ^ 2 := by
  classical
  let e : (I × Fin b → Bool) ≃ (I → BitString b) :=
    { toFun := fun u i j => u (i, j)
      invFun := fun y p => y p.1 p.2
      left_inv := fun _ => funext fun ⟨_, _⟩ => rfl
      right_inv := fun _ => funext fun _ => funext fun _ => rfl }
  have hdot (u v : I × Fin b → Bool) :
      (∑ i : I, innerProdGadget b (e u i) (e v i)) = v ⬝ᵥ u := by
    change (∑ i : I, ∑ j : Fin b, u (i, j) * v (i, j)) = ∑ p : I × Fin b, v p * u p
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hrew :
      (∑ γ : I → BitString b, hadamardCoeff f γ ^ 2) =
        (((2 : ℝ) ^ (b * I.card))⁻¹) ^ 2 *
          ∑ u : I × Fin b → Bool, (∑ v : I × Fin b → Bool, f (e v) * signVal (v ⬝ᵥ u)) ^ 2 := by
    rw [← Equiv.sum_comp e (fun γ => hadamardCoeff f γ ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hadamardCoeff_eq, mul_pow]
    congr 1
    rw [← Equiv.sum_comp e (fun y => f y * signVal (∑ i : I, innerProdGadget b (e u i) (y i)))]
    congr 1
    refine Finset.sum_congr rfl fun v _ => by rw [hdot u v]
  rw [hrew, Cslib.BitString.sum_sq_sum_mul_signVal_dotProduct (fun v => f (e v))]
  have hcard : Fintype.card (I × Fin b) = b * I.card := by
    simp [Fintype.card_prod, Fintype.card_coe, mul_comm]
  rw [hcard, Equiv.sum_comp e (fun y => f y ^ 2)]
  have hne : (2 : ℝ) ^ (b * I.card) ≠ 0 := by positivity
  field_simp [hne]

private theorem jointSlice_le_of_isDeltaDense {n b : ℕ} {δY : ℝ}
    {Y : PMF (Fin n → BitString b)} (hY : IsDeltaDense n b δY Y)
    {I J : Finset (Fin n)} (hIJ : Disjoint I J)
    (βJ : J → BitString b) (βI : I → BitString b) :
    jointSlice Y I J βJ βI ≤
      ((2 : ℝ) ^ b) ^ (-(δY * ((I.card : ℝ) + (J.card : ℝ)))) := by
  classical
  let combine : ↥(I ∪ J) → BitString b := fun k =>
    if hk : k.1 ∈ I then βI ⟨k.1, hk⟩ else βJ ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩
  have hset :
      {y : Fin n → BitString b | I.restrict y = βI ∧ J.restrict y = βJ} =
        {y : Fin n → BitString b | (I ∪ J).restrict y = combine} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      funext k
      change y k.1 = combine k
      dsimp [combine]
      split_ifs with hk
      · exact congrFun h1 ⟨k.1, hk⟩
      · exact congrFun h2 ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩
    · intro h
      constructor
      · funext i
        have hi := congrFun h ⟨i.1, Finset.mem_union_left J i.2⟩
        change y i.1 = combine ⟨i.1, Finset.mem_union_left J i.2⟩ at hi
        simpa [combine, i.2] using hi
      · funext j
        have hj_not : j.1 ∉ I := Finset.disjoint_right.mp hIJ j.2
        have hj := congrFun h ⟨j.1, Finset.mem_union_right I j.2⟩
        change y j.1 = combine ⟨j.1, Finset.mem_union_right I j.2⟩ at hj
        simpa [combine, hj_not] using hj
  rw [jointSlice_eq_toReal, hset, ← projPMF_apply_toReal]
  have hmass := isDeltaDenseOn_iff_mass_le.mp (isDeltaDense_iff_isDeltaDenseOn_univ.mp hY)
    (I ∪ J) (Finset.subset_univ _) combine
  refine hmass.trans_eq ?_
  rw [Finset.card_union_of_disjoint hIJ, rpow_2b_mul_rpow_neg]
  congr 1; push_cast; ring

private theorem sum_jointSlice_eq {n b : ℕ} (Y : PMF (Fin n → BitString b))
    (I J : Finset (Fin n)) (βJ : J → BitString b) :
    ∑ βI : I → BitString b, jointSlice Y I J βJ βI =
      (Y.toOuterMeasure {y | J.restrict y = βJ}).toReal := by
  classical
  simp only [jointSlice_eq_toReal, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hJ : J.restrict y = βJ <;> simp [hJ]

private theorem sum_sum_sq_hadamardCoeff_le {n b : ℕ} {δY : ℝ}
    {Y : PMF (Fin n → BitString b)} (hY : IsDeltaDense n b δY Y)
    {I J : Finset (Fin n)} (hIJ : Disjoint I J) :
    ∑ βJ : J → BitString b, ∑ γ : I → BitString b,
        hadamardCoeff (jointSlice Y I J βJ) γ ^ 2 ≤
      ((2 : ℝ) ^ b) ^ (-((1 + δY) * (I.card : ℝ) + δY * (J.card : ℝ))) := by
  classical
  let M : ℝ := ((2 : ℝ) ^ b) ^ (-(δY * ((I.card : ℝ) + (J.card : ℝ))))
  have hstep (βJ : J → BitString b) :
      ∑ γ : I → BitString b, hadamardCoeff (jointSlice Y I J βJ) γ ^ 2 ≤
        ((2 : ℝ) ^ (b * I.card))⁻¹ * M * (Y.toOuterMeasure {y | J.restrict y = βJ}).toReal := by
    rw [parseval_hadamardCoeff, ← sum_jointSlice_eq Y I J βJ]
    conv_rhs => rw [mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun βI _ => ?_
    rw [sq, mul_comm M _]
    exact mul_le_mul_of_nonneg_left (jointSlice_le_of_isDeltaDense hY hIJ βJ βI)
      ENNReal.toReal_nonneg
  calc ∑ βJ : J → BitString b, ∑ γ : I → BitString b,
          hadamardCoeff (jointSlice Y I J βJ) γ ^ 2
      ≤ ∑ βJ : J → BitString b,
          ((2 : ℝ) ^ (b * I.card))⁻¹ * M * (Y.toOuterMeasure {y | J.restrict y = βJ}).toReal :=
        Finset.sum_le_sum fun βJ _ => hstep βJ
    _ = ((2 : ℝ) ^ (b * I.card))⁻¹ * M *
          ∑ βJ : J → BitString b, (Y.toOuterMeasure {y | J.restrict y = βJ}).toReal :=
        (Finset.mul_sum _ _ _).symm
    _ = ((2 : ℝ) ^ (b * I.card))⁻¹ * M * 1 := by
        congr 1
        simpa [projPMF_apply_toReal] using Cslib.Probability.PMF.sum_toReal (projPMF Y J)
    _ = ((2 : ℝ) ^ b) ^ (-((1 + δY) * (I.card : ℝ) + δY * (J.card : ℝ))) := by
        rw [mul_one]
        dsimp [M]
        rw [rpow_2b_mul_rpow_neg, rpow_2b_mul_rpow_neg, ← Real.rpow_natCast (2 : ℝ) (b * I.card),
          ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1
        push_cast
        ring

private theorem prob_bad_on_I_eq {n b : ℕ} (X Y : PMF (Fin n → BitString b))
    (I J : Finset (Fin n)) (thr : ℝ) :
    (X.toOuterMeasure {α | ∃ βJ : J → BitString b,
        |hadamardCoeff (jointSlice Y I J βJ) (I.restrict α)| > thr}).toReal =
      ∑ γ ∈ Finset.univ.filter (fun γ : I → BitString b =>
          ∃ βJ : J → BitString b, |hadamardCoeff (jointSlice Y I J βJ) γ| > thr),
        (projPMF X I γ).toReal := by
  classical
  let badSet : Finset (I → BitString b) := Finset.univ.filter fun γ =>
    ∃ βJ : J → BitString b, |hadamardCoeff (jointSlice Y I J βJ) γ| > thr
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    ← Finset.sum_fiberwise Finset.univ I.restrict]
  have hterm (γ : I → BitString b) :
      (∑ α with I.restrict α = γ,
          if α ∈ {α | ∃ βJ : J → BitString b,
            |hadamardCoeff (jointSlice Y I J βJ) (I.restrict α)| > thr} then (X α).toReal
          else 0) =
        if γ ∈ badSet then (projPMF X I γ).toReal else 0 := by
    by_cases hγ : γ ∈ badSet
    · have hγ' := (Finset.mem_filter.mp hγ).2
      simp only [hγ, ↓reduceIte, projPMF_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases hα : I.restrict α = γ
      · simp [hα, hγ']
      · simp [hα]
    · simp only [hγ, ↓reduceIte]
      refine Finset.sum_eq_zero fun α hα => ?_
      have hα' := (Finset.mem_filter.mp hα).2
      have hnot : ¬ ∃ βJ : J → BitString b,
          |hadamardCoeff (jointSlice Y I J βJ) (I.restrict α)| > thr := by
        rw [hα']
        intro hcon
        exact hγ (Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hcon⟩)
      change (if ∃ βJ : J → BitString b,
          |hadamardCoeff (jointSlice Y I J βJ) (I.restrict α)| > thr then (X α).toReal else 0) = 0
      simp only [hnot, ↓reduceIte]
  trans ∑ γ : I → BitString b, if γ ∈ badSet then (projPMF X I γ).toReal else 0
  · refine Finset.sum_congr rfl fun γ _ => ?_
    convert hterm γ
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem card_badSet_mul_sq_le {n b : ℕ} {δY : ℝ} (Y : PMF (Fin n → BitString b))
    (hY : IsDeltaDense n b δY Y) {I J : Finset (Fin n)} (hIJ : Disjoint I J)
    {thr : ℝ} (hthr : 0 ≤ thr) :
    ((Finset.univ.filter (fun γ : I → BitString b =>
        ∃ βJ : J → BitString b, |hadamardCoeff (jointSlice Y I J βJ) γ| > thr)).card : ℝ) *
        thr ^ 2 ≤
      ((2 : ℝ) ^ b) ^ (-((1 + δY) * (I.card : ℝ) + δY * (J.card : ℝ))) := by
  classical
  let badSet : Finset (I → BitString b) := Finset.univ.filter fun γ =>
    ∃ βJ : J → BitString b, |hadamardCoeff (jointSlice Y I J βJ) γ| > thr
  calc (badSet.card : ℝ) * thr ^ 2 = ∑ _γ ∈ badSet, thr ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ γ ∈ badSet, ∑ βJ : J → BitString b,
          hadamardCoeff (jointSlice Y I J βJ) γ ^ 2 := by
        refine Finset.sum_le_sum fun γ hγ => ?_
        obtain ⟨βJ, hβJ⟩ := (Finset.mem_filter.mp hγ).2
        have hsq : thr ^ 2 ≤ hadamardCoeff (jointSlice Y I J βJ) γ ^ 2 := by
          rw [← sq_abs (hadamardCoeff (jointSlice Y I J βJ) γ), sq, sq]
          exact mul_self_le_mul_self hthr hβJ.le
        exact hsq.trans (Finset.single_le_sum (f := fun βJ =>
          hadamardCoeff (jointSlice Y I J βJ) γ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ βJ))
    _ ≤ ∑ γ : I → BitString b, ∑ βJ : J → BitString b,
          hadamardCoeff (jointSlice Y I J βJ) γ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = ∑ βJ : J → BitString b, ∑ γ : I → BitString b,
          hadamardCoeff (jointSlice Y I J βJ) γ ^ 2 := Finset.sum_comm
    _ ≤ ((2 : ℝ) ^ b) ^ (-((1 + δY) * (I.card : ℝ) + δY * (J.card : ℝ))) :=
        sum_sum_sq_hadamardCoeff_le hY hIJ

private theorem prob_bad_on_I_le {n b : ℕ} {ε δX δY : ℝ} (hε : 0 < ε) (hsum : 1.3 ≤ δX + δY)
    {X Y : PMF (Fin n → BitString b)} (hX : IsDeltaDense n b δX X)
    (hY : IsDeltaDense n b δY Y) {I J : Finset (Fin n)} (hIJ : Disjoint I J) :
    (X.toOuterMeasure {α | ∃ βJ : J → BitString b,
        |hadamardCoeff (jointSlice Y I J βJ) (I.restrict α)| >
          ε * ((2 : ℝ) ^ b) ^ (-((1.1 : ℝ) * (I.card : ℝ)))}).toReal ≤
      ((2 : ℝ) ^ b) ^ (-(0.1 * (I.card : ℝ) + δY * (J.card : ℝ))) / ε ^ 2 := by
  classical
  let thr : ℝ := ε * ((2 : ℝ) ^ b) ^ (-((1.1 : ℝ) * (I.card : ℝ)))
  let badSet : Finset (I → BitString b) := Finset.univ.filter fun γ =>
    ∃ βJ : J → BitString b, |hadamardCoeff (jointSlice Y I J βJ) γ| > thr
  have hX_mass (γ : I → BitString b) :
      (projPMF X I γ).toReal ≤ ((2 : ℝ) ^ b) ^ (-(δX * (I.card : ℝ))) := by
    have hmass := isDeltaDenseOn_iff_mass_le.mp (isDeltaDense_iff_isDeltaDenseOn_univ.mp hX)
      I (Finset.subset_univ _) γ
    refine hmass.trans_eq ?_
    rw [rpow_2b_mul_rpow_neg]
    congr 1
    ring
  have hthr_pos : 0 < thr ^ 2 := by positivity
  have hcard_le :
      (badSet.card : ℝ) ≤
        ((2 : ℝ) ^ b) ^ (-((1 + δY) * (I.card : ℝ) + δY * (J.card : ℝ))) / thr ^ 2 :=
    (le_div_iff₀ hthr_pos).mpr (card_badSet_mul_sq_le Y hY hIJ (by positivity))
  calc (X.toOuterMeasure {α | ∃ βJ : J → BitString b,
          |hadamardCoeff (jointSlice Y I J βJ) (I.restrict α)| > thr}).toReal
      = ∑ γ ∈ badSet, (projPMF X I γ).toReal := prob_bad_on_I_eq X Y I J thr
    _ ≤ ∑ _γ ∈ badSet, ((2 : ℝ) ^ b) ^ (-(δX * (I.card : ℝ))) :=
        Finset.sum_le_sum fun γ _ => hX_mass γ
    _ = (badSet.card : ℝ) * ((2 : ℝ) ^ b) ^ (-(δX * (I.card : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((2 : ℝ) ^ b) ^ (-((1 + δY) * (I.card : ℝ) + δY * (J.card : ℝ))) / thr ^ 2) *
          ((2 : ℝ) ^ b) ^ (-(δX * (I.card : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = ((2 : ℝ) ^ b) ^ (((1.2 : ℝ) - (δX + δY)) * (I.card : ℝ) - δY * (J.card : ℝ)) / ε ^ 2 := by
        dsimp [thr]
        rw [mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ b) ^ _), ← Real.rpow_mul (by positivity),
          rpow_2b_mul_rpow_neg, rpow_2b_mul_rpow_neg, rpow_2b_mul_rpow_neg, rpow_2b_mul_rpow_neg,
          div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by norm_num), div_eq_mul_inv]
        have hneg : -(-(1.1 * (I.card : ℝ)) * (2 : ℕ) * (b : ℝ)) =
            (1.1 : ℝ) * (I.card : ℝ) * (2 : ℕ) * (b : ℝ) := by ring
        rw [hneg]
        calc (2 : ℝ) ^ (-((1 + δY) * (I.card : ℝ) + δY * (J.card : ℝ)) * (b : ℝ)) *
              ((ε ^ 2)⁻¹ * (2 : ℝ) ^ ((1.1 : ℝ) * (I.card : ℝ) * (2 : ℕ) * (b : ℝ))) *
              (2 : ℝ) ^ (-(δX * (I.card : ℝ)) * (b : ℝ))
            = ((2 : ℝ) ^ (-((1 + δY) * (I.card : ℝ) + δY * (J.card : ℝ)) * (b : ℝ)) *
                ((2 : ℝ) ^ ((1.1 : ℝ) * (I.card : ℝ) * (2 : ℕ) * (b : ℝ)) *
                (2 : ℝ) ^ (-(δX * (I.card : ℝ)) * (b : ℝ)))) * (ε ^ 2)⁻¹ := by ring
          _ = (2 : ℝ) ^ (((1.2 - (δX + δY)) * (I.card : ℝ) - δY * (J.card : ℝ)) * (b : ℝ)) *
                (ε ^ 2)⁻¹ := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 2
              norm_num
              ring
    _ ≤ ((2 : ℝ) ^ b) ^ (-(0.1 * (I.card : ℝ) + δY * (J.card : ℝ))) / ε ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) ?_
        nlinarith

private theorem prop_22_of_le {n b : ℕ} (hb : (40000 : ℝ) ≤ (b : ℝ))
    (hn : (n : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) / 40000)) {ε : ℝ} (hε : 0 < ε)
    {δX δY : ℝ} (hsum : 1.3 ≤ δX + δY)
    {X Y : PMF (Fin n → BitString b)} (hX : IsDeltaDense n b δX X)
    (hY : IsDeltaDense n b δY Y) (J : Finset (Fin n)) :
    (X.toOuterMeasure {α | ¬ IsEpsBiasedWrt ε Y J α}).toReal ≤
      ((2 : ℝ) ^ b) ^ (-(δY * (J.card : ℝ) + 0.05)) / ε ^ 2 := by
  classical
  let condI : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun I => I.Nonempty ∧ Disjoint I J
  let E (I : Finset (Fin n)) : Set (Fin n → BitString b) :=
    {α | ∃ βJ : J → BitString b,
      |hadamardCoeff (jointSlice Y I J βJ) (I.restrict α)| >
        ε * ((2 : ℝ) ^ b) ^ (-((1.1 : ℝ) * (I.card : ℝ)))}
  have hsub : {α | ¬ IsEpsBiasedWrt ε Y J α} ⊆ ⋃ I ∈ condI, E I := by
    intro α hα
    simp only [Set.mem_ofPred_eq, isEpsBiasedWrt_iff, not_forall, not_le] at hα
    obtain ⟨I, hI, hIJ, βJ, hgt⟩ := hα
    exact Set.mem_iUnion₂.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI, hIJ⟩, βJ, hgt⟩
  let t : ℝ := ((2 : ℝ) ^ b) ^ (-(0.1 : ℝ))
  have hcond_sub : condI ⊆ (Finset.univ : Finset (Finset (Fin n))).erase ∅ := by
    intro I hI
    rw [Finset.mem_erase]
    exact ⟨((Finset.mem_filter.mp hI).2.1).ne_empty, Finset.mem_univ I⟩
  calc (X.toOuterMeasure {α | ¬ IsEpsBiasedWrt ε Y J α}).toReal
      ≤ ∑ I ∈ condI, (X.toOuterMeasure (E I)).toReal := toOuterMeasure_subset_biUnion_le X hsub
    _ ≤ ∑ I ∈ condI, ((2 : ℝ) ^ b) ^ (-(0.1 * (I.card : ℝ) + δY * (J.card : ℝ))) / ε ^ 2 :=
        Finset.sum_le_sum fun I hI => prob_bad_on_I_le hε hsum hX hY (Finset.mem_filter.mp hI).2.2
    _ = ∑ I ∈ condI, (((2 : ℝ) ^ b) ^ (-(δY * (J.card : ℝ))) / ε ^ 2) * t ^ I.card := by
        refine Finset.sum_congr rfl fun I _ => ?_
        dsimp [t]
        rw [div_mul_eq_mul_div]
        congr 1
        rw [← Real.rpow_natCast (((2 : ℝ) ^ b) ^ _), ← Real.rpow_mul (by positivity),
          ← Real.rpow_add (by positivity)]
        congr 1
        ring
    _ = (((2 : ℝ) ^ b) ^ (-(δY * (J.card : ℝ))) / ε ^ 2) * ∑ I ∈ condI, t ^ I.card :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (((2 : ℝ) ^ b) ^ (-(δY * (J.card : ℝ))) / ε ^ 2) *
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, t ^ I.card := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hcond_sub fun _ _ _ => by positivity
    _ = (((2 : ℝ) ^ b) ^ (-(δY * (J.card : ℝ))) / ε ^ 2) * ((1 + t) ^ n - 1) := by
        rw [sum_pow_card_erase_empty, Fintype.card_fin]
    _ ≤ (((2 : ℝ) ^ b) ^ (-(δY * (J.card : ℝ))) / ε ^ 2) * ((2 : ℝ) ^ b) ^ (-(0.05 : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_nonempty_rpow_01_le_005 hb hn) (by positivity)
    _ = ((2 : ℝ) ^ b) ^ (-(δY * (J.card : ℝ) + 0.05)) / ε ^ 2 := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add (by positivity)]
        congr 2
        ring

/-- **Proposition 22** (`prop:22`): Probability that `X` takes a value that is not `ε`-biased
for `Y` with respect to `J`. -/
theorem prop_22_prob_not_isEpsBiasedWrt_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) {ε : ℝ} (hε : 0 < ε)
    {δX δY : ℝ} (hsum : 1.3 ≤ δX + δY)
    {X Y : PMF (Fin n → BitString b)} (hX : IsDeltaDense n b δX X)
    (hY : IsDeltaDense n b δY Y) (J : Finset (Fin n)) :
    (X.toOuterMeasure {α | ¬ IsEpsBiasedWrt ε Y J α}).toReal ≤
      ((2 : ℝ) ^ b) ^ (-(δY * (J.card : ℝ) + 0.05)) / ε ^ 2 := by
  obtain ⟨hb4, hn4⟩ := rpow_logb_bounds hn hb
  exact prop_22_of_le hb4 hn4 hε hsum hX hY J

/-! ### Lemma 19: Probability bound on `ε`-badness on `J` -/

private theorem lem_19_of_le {n b : ℕ} (hb : (40000 : ℝ) ≤ (b : ℝ))
    (hn : (n : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) / 40000)) {ε : ℝ} (hε : 0 < ε)
    {δX δY : ℝ} (hsum : 1.3 ≤ δX + δY)
    {X Y : PMF (Fin n → BitString b)} (hX : IsDeltaDense n b δX X)
    (hY : IsDeltaDense n b δY Y) (J : Finset (Fin n)) :
    (X.toOuterMeasure {α | IsEpsBadOn ε Y J α}).toReal ≤
      ((2 : ℝ) ^ b) ^ (-(δY * (J.card : ℝ) + 0.05)) / ε ^ 2 := by
  have hsub : {α | IsEpsBadOn ε Y J α} ⊆ {α | ¬ IsEpsBiasedWrt ε Y J α} :=
    fun _ hα hbi => prop_21_of_le hb hn hε hbi hα
  exact (toOuterMeasure_mono_toReal X hsub).trans (prop_22_of_le hb hn hε hsum hX hY J)

/-- **Lemma 19** (`lem:19`): Probability that `X` takes a value that is `ε`-bad for `Y` on `J`. -/
theorem lem_19_prob_isEpsBadOn_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) {ε : ℝ} (hε : 0 < ε)
    {δX δY : ℝ} (hsum : 1.3 ≤ δX + δY)
    {X Y : PMF (Fin n → BitString b)} (hX : IsDeltaDense n b δX X)
    (hY : IsDeltaDense n b δY Y) (J : Finset (Fin n)) :
    (X.toOuterMeasure {α | IsEpsBadOn ε Y J α}).toReal ≤
      ((2 : ℝ) ^ b) ^ (-(δY * (J.card : ℝ) + 0.05)) / ε ^ 2 := by
  obtain ⟨hb4, hn4⟩ := rpow_logb_bounds hn hb
  exact lem_19_of_le hb4 hn4 hε hsum hX hY J

/-! ### Theorem 17 / Theorem 7: Main Technical Tool -/

private theorem toOuterMeasure_filter_restrict_toReal {n b : ℕ}
    (Y : PMF (Fin n → BitString b)) (I K J : Finset (Fin n)) (hJK : J ⊆ K)
    (α : Fin n → BitString b) (σ : I → Bool)
    (hE : ∃ y ∈ gadgetEvent I α σ, y ∈ Y.support) (βJ : J → BitString b) :
    (projPMFCoords ((Y.filter (gadgetEvent I α σ) hE).map K.restrict) J hJK βJ).toReal =
      (Y.toOuterMeasure ({y | J.restrict y = βJ} ∩ gadgetEvent I α σ)).toReal /
        (Y.toOuterMeasure (gadgetEvent I α σ)).toReal := by
  classical
  rw [projPMFCoords_apply_toReal, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hcomp :
      (((Y.filter (gadgetEvent I α σ) hE).map K.restrict).toOuterMeasure
          {x | (fun i : J => x ⟨i.1, hJK i.2⟩) = βJ}).toReal =
        ((Y.filter (gadgetEvent I α σ) hE).toOuterMeasure {y | J.restrict y = βJ}).toReal := by
    rw [_root_.PMF.toOuterMeasure_map_apply]
    congr 2
  rw [← Cslib.Probability.PMF.toOuterMeasure_apply_toReal, hcomp,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp_rw [Cslib.Probability.PMF.filter_apply_toReal, Set.mem_ofPred_eq]
  have hrew :
      (∑ y : Fin n → BitString b,
          if J.restrict y = βJ then
            if y ∈ gadgetEvent I α σ then
              (Y y).toReal / (Y.toOuterMeasure (gadgetEvent I α σ)).toReal
            else 0
          else 0) =
        (∑ y : Fin n → BitString b,
          if y ∈ {y | J.restrict y = βJ} ∩ gadgetEvent I α σ then (Y y).toReal else 0) /
          (Y.toOuterMeasure (gadgetEvent I α σ)).toReal := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : J.restrict y = βJ <;> by_cases h2 : y ∈ gadgetEvent I α σ <;>
      simp [Set.mem_inter_iff, h1, h2]
  rw [hrew]
  congr 1
  convert (Cslib.Probability.PMF.toOuterMeasure_apply_toReal Y
    ({y | J.restrict y = βJ} ∩ gadgetEvent I α σ)).symm

private theorem prob_gadgetEvent_ge_of_not_epsBadOn_empty {n b : ℕ}
    (Y : PMF (Fin n → BitString b)) {I : Finset (Fin n)} (hI : I.Nonempty)
    (α : Fin n → BitString b) (σ : I → Bool) (h0 : ¬ IsEpsBadOn (1 / 2) Y ∅ α) :
    (2 : ℝ) ^ (-((I.card : ℝ) + 1)) ≤ (Y.toOuterMeasure (gadgetEvent I α σ)).toReal := by
  let β0 : ↥(∅ : Finset (Fin n)) → BitString b := fun i => False.elim (Finset.notMem_empty _ i.2)
  have hbad :
      |(Y.toOuterMeasure ({y | (∅ : Finset (Fin n)).restrict y = β0} ∩
          gadgetEvent I α σ)).toReal -
        (2 : ℝ) ^ (-(I.card : ℝ)) *
          (Y.toOuterMeasure {y | (∅ : Finset (Fin n)).restrict y = β0}).toReal| ≤
        (2 : ℝ) ^ (-(I.card : ℝ)) * (1 / 2) := by
    by_contra hgt
    push Not at hgt
    exact h0 (isEpsBadOn_iff.mpr ⟨β0, I, hI, Finset.disjoint_empty_right I, σ, hgt⟩)
  have huniv : {y : Fin n → BitString b | (∅ : Finset (Fin n)).restrict y = β0} = Set.univ := by
    ext y; simp [funext_iff]
  rw [huniv, Set.univ_inter, toOuterMeasure_univ_toReal Y, mul_one] at hbad
  have hlow := (abs_sub_le_iff.mp hbad).2
  have hpow_eq : (2 : ℝ) ^ (-(I.card : ℝ)) - (2 : ℝ) ^ (-(I.card : ℝ)) * (1 / 2) =
      (2 : ℝ) ^ (-((I.card : ℝ) + 1)) := by
    calc (2 : ℝ) ^ (-(I.card : ℝ)) - (2 : ℝ) ^ (-(I.card : ℝ)) * (1 / 2)
        = (2 : ℝ) ^ (-(I.card : ℝ)) * (2 : ℝ) ^ (-1 : ℝ) := by norm_num; ring
      _ = (2 : ℝ) ^ (-((I.card : ℝ) + 1)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  linarith

private theorem not_isEtaBad_of_not_isEpsBadOn {n b : ℕ} {δY : ℝ} (hb : (40000 : ℝ) ≤ b)
    (hδY : 0.1 ≤ δY) {Y : PMF (Fin n → BitString b)} (hY : IsDeltaDense n b δY Y)
    {α : Fin n → BitString b} (h0 : ¬ IsEpsBadOn (1 / 2) Y ∅ α)
    (hJ_all : ∀ J : Finset (Fin n), J.Nonempty →
      ¬ IsEpsBadOn ((1 / 4) * ((2 : ℝ) ^ b) ^ (-((δY / 2.01) * (J.card : ℝ)))) Y J α) :
    ¬ IsEtaBad (δY / 2.01) Y α := by
  classical
  let η : ℝ := δY / 2.01
  rw [isEtaBad_iff]
  rintro ⟨I, σ, hA | ⟨hE, hB⟩⟩
  · by_cases hI : I.Nonempty
    · exact absurd hA (not_lt_of_ge (prob_gadgetEvent_ge_of_not_epsBadOn_empty Y hI α σ h0))
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      subst hI
      rw [gadgetEvent_empty α σ, toOuterMeasure_univ_toReal Y] at hA
      norm_num at hA
  · rw [isDeltaDenseCoords_iff_mass_le] at hB
    push Not at hB
    obtain ⟨J, hJI, βJ, hgt⟩ := hB
    have hJ_ne : J.Nonempty := by
      by_contra hJ0
      rw [Finset.not_nonempty_iff_eq_empty] at hJ0
      subst hJ0
      have hsum1 :
          (projPMFCoords ((Y.filter (gadgetEvent I α σ) hE).map (Finset.univ \ I).restrict)
              ∅ hJI βJ).toReal = 1 := by
        have hsum := Cslib.Probability.PMF.sum_toReal
          (projPMFCoords ((Y.filter (gadgetEvent I α σ) hE).map (Finset.univ \ I).restrict) ∅ hJI)
        simpa [Fintype.sum_unique, Unique.eq_default βJ] using hsum
      rw [hsum1] at hgt
      norm_num at hgt
    have hIJ : Disjoint I J :=
      Finset.disjoint_right.mpr fun j hj => (Finset.mem_sdiff.mp (hJI hj)).2
    have hratio :
        (Y.toOuterMeasure ({y | J.restrict y = βJ} ∩ gadgetEvent I α σ)).toReal /
            (Y.toOuterMeasure (gadgetEvent I α σ)).toReal >
          ((2 : ℝ) ^ b) ^ (-(η * (J.card : ℝ))) := by
      rw [← toOuterMeasure_filter_restrict_toReal Y I (Finset.univ \ I) J hJI α σ hE βJ]
      refine hgt.trans_eq' ?_
      rw [rpow_2b_mul_rpow_neg]
      congr 1
      ring
    have hY_J :
        (Y.toOuterMeasure {y | J.restrict y = βJ}).toReal ≤
          ((2 : ℝ) ^ b) ^ (-(δY * (J.card : ℝ))) := by
      rw [← projPMF_apply_toReal]
      have hmass := isDeltaDenseOn_iff_mass_le.mp (isDeltaDense_iff_isDeltaDenseOn_univ.mp hY)
        J (Finset.subset_univ _) βJ
      refine hmass.trans_eq ?_
      rw [rpow_2b_mul_rpow_neg]
      congr 1
      ring
    have hgap_le :
        ((2 : ℝ) ^ b) ^ (-(δY * (J.card : ℝ))) ≤
          (1 / 4) * ((2 : ℝ) ^ b) ^ (-(η * (J.card : ℝ))) := by
      have hJ1 : (1 : ℝ) ≤ J.card := by exact_mod_cast hJ_ne.card_pos
      have hdiff : (0.05 : ℝ) ≤ (δY - η) * (J.card : ℝ) := by
        have h1 : (0.05 : ℝ) ≤ δY - η := by
          have : (0.05 : ℝ) ≤ (0.1 : ℝ) * (1.01 / 2.01) := by norm_num
          linarith [show δY - η = δY * (1.01 / 2.01) by dsimp [η]; ring]
        nlinarith
      have hratio_le : ((2 : ℝ) ^ b) ^ (-((δY - η) * (J.card : ℝ))) ≤ 1 / 4 := by
        rw [rpow_2b_mul_rpow_neg]
        calc (2 : ℝ) ^ (-((δY - η) * (J.card : ℝ)) * (b : ℝ))
            ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
          _ = 1 / 4 := by norm_num
      have hprod : ((2 : ℝ) ^ b) ^ (-(δY * (J.card : ℝ))) =
          ((2 : ℝ) ^ b) ^ (-((δY - η) * (J.card : ℝ))) * ((2 : ℝ) ^ b) ^ (-(η * (J.card : ℝ))) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      rw [hprod]
      exact mul_le_mul_of_nonneg_right hratio_le (by positivity)
    by_cases hI : I.Nonempty
    · have hE_low := prob_gadgetEvent_ge_of_not_epsBadOn_empty Y hI α σ h0
      let εJ : ℝ := (1 / 4) * ((2 : ℝ) ^ b) ^ (-(η * (J.card : ℝ)))
      have hbadJ :
          |(Y.toOuterMeasure ({y | J.restrict y = βJ} ∩ gadgetEvent I α σ)).toReal -
              (2 : ℝ) ^ (-(I.card : ℝ)) * (Y.toOuterMeasure {y | J.restrict y = βJ}).toReal| ≤
            (2 : ℝ) ^ (-(I.card : ℝ)) * εJ := by
        by_contra hgtJ; push Not at hgtJ
        exact hJ_all J hJ_ne (isEpsBadOn_iff.mpr ⟨βJ, I, hI, hIJ, σ, hgtJ⟩)
      have hup1 := (abs_sub_le_iff.mp hbadJ).1
      have h2 : (2 : ℝ) ^ (-(I.card : ℝ)) * (Y.toOuterMeasure {y | J.restrict y = βJ}).toReal ≤
          (2 : ℝ) ^ (-(I.card : ℝ)) * εJ :=
        mul_le_mul_of_nonneg_left (hY_J.trans hgap_le) (by positivity)
      have h3 : (2 : ℝ) ^ (-(I.card : ℝ)) * εJ + (2 : ℝ) ^ (-(I.card : ℝ)) * εJ =
          (2 : ℝ) ^ (-((I.card : ℝ) + 1)) * ((2 : ℝ) ^ b) ^ (-(η * (J.card : ℝ))) := by
        dsimp [εJ]
        have hhalf : (1 / 4 : ℝ) + 1 / 4 = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        calc (2 : ℝ) ^ (-(I.card : ℝ)) * ((1 / 4) * ((2 : ℝ) ^ b) ^ (-(η * (J.card : ℝ)))) +
              (2 : ℝ) ^ (-(I.card : ℝ)) * ((1 / 4) * ((2 : ℝ) ^ b) ^ (-(η * (J.card : ℝ))))
            = ((2 : ℝ) ^ (-(I.card : ℝ)) * (1 / 4 + 1 / 4)) *
                ((2 : ℝ) ^ b) ^ (-(η * (J.card : ℝ))) := by ring
          _ = (2 : ℝ) ^ (-((I.card : ℝ) + 1)) * ((2 : ℝ) ^ b) ^ (-(η * (J.card : ℝ))) := by
              rw [hhalf, ← Real.rpow_add (by norm_num)]; congr 2; ring
      have hdiv :
          (Y.toOuterMeasure ({y | J.restrict y = βJ} ∩ gadgetEvent I α σ)).toReal /
              (Y.toOuterMeasure (gadgetEvent I α σ)).toReal ≤
            ((2 : ℝ) ^ b) ^ (-(η * (J.card : ℝ))) := by
        rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hE_low)]
        calc (Y.toOuterMeasure ({y | J.restrict y = βJ} ∩ gadgetEvent I α σ)).toReal
            ≤ ((2 : ℝ) ^ b) ^ (-(η * (J.card : ℝ))) * (2 : ℝ) ^ (-((I.card : ℝ) + 1)) := by
              linarith [mul_comm ((2 : ℝ) ^ (-((I.card : ℝ) + 1)))
                (((2 : ℝ) ^ b) ^ (-(η * (J.card : ℝ))))]
          _ ≤ ((2 : ℝ) ^ b) ^ (-(η * (J.card : ℝ))) *
                (Y.toOuterMeasure (gadgetEvent I α σ)).toReal :=
              mul_le_mul_of_nonneg_left hE_low (by positivity)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      subst hI
      rw [gadgetEvent_empty α σ, Set.inter_univ, toOuterMeasure_univ_toReal Y, div_one] at hratio
      have h2 : (Y.toOuterMeasure {y | J.restrict y = βJ}).toReal ≤
          ((2 : ℝ) ^ b) ^ (-(η * (J.card : ℝ))) := by
        refine hY_J.trans (hgap_le.trans ?_)
        nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ b) ^ (-(η * (J.card : ℝ))) by positivity]
      linarith

private theorem thm_17_of_le {n b : ℕ} (hb : (40000 : ℝ) ≤ (b : ℝ))
    (hn : (n : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) / 40000)) {δX δY : ℝ} (hsum : 1.3 ≤ δX + δY)
    (hδY : 0.1 ≤ δY) {X Y : PMF (Fin n → BitString b)} (hX : IsDeltaDense n b δX X)
    (hY : IsDeltaDense n b δY Y) :
    (X.toOuterMeasure {α | IsEtaBad (δY / 2.01) Y α}).toReal ≤
      (2 : ℝ) ^ (-((0.01 : ℝ) * b)) := by
  classical
  let ε₀ : ℝ := 1 / 2
  let εJ : Finset (Fin n) → ℝ := fun J =>
    (1 / 4) * ((2 : ℝ) ^ b) ^ (-((δY / 2.01) * (J.card : ℝ)))
  let allJ : Finset (Option (Finset (Fin n))) :=
    insert none ((Finset.univ.erase ∅).map ⟨some, Option.some_injective _⟩)
  let E : Option (Finset (Fin n)) → Set (Fin n → BitString b) := fun o =>
    match o with
    | none => {α | IsEpsBadOn ε₀ Y ∅ α}
    | some J => {α | IsEpsBadOn (εJ J) Y J α}
  have hsub : {α | IsEtaBad (δY / 2.01) Y α} ⊆ ⋃ o ∈ allJ, E o := by
    intro α hα
    by_contra hnot
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot
    have h0 : ¬ IsEpsBadOn ε₀ Y ∅ α :=
      hnot none (Finset.mem_insert_self _ _)
    have hJ : ∀ J : Finset (Fin n), J.Nonempty → ¬ IsEpsBadOn (εJ J) Y J α := by
      intro J hJ
      refine hnot (some J) (Finset.mem_insert_of_mem (Finset.mem_map.mpr
        ⟨J, Finset.mem_erase.mpr ⟨hJ.ne_empty, Finset.mem_univ J⟩, rfl⟩))
    exact not_isEtaBad_of_not_isEpsBadOn hb hδY hY h0 hJ hα
  have hunion :
      (X.toOuterMeasure {α | IsEtaBad (δY / 2.01) Y α}).toReal ≤
        (X.toOuterMeasure (E none)).toReal +
          ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            (X.toOuterMeasure (E (some J))).toReal := by
    have h1 := toOuterMeasure_subset_biUnion_le X hsub
    have hnotmem : none ∉ (Finset.univ.erase (∅ : Finset (Fin n))).map
        ⟨some, Option.some_injective _⟩ := by
      simp
    rw [Finset.sum_insert hnotmem, Finset.sum_map] at h1
    exact h1
  have hE₀ : (X.toOuterMeasure (E none)).toReal ≤ 4 * ((2 : ℝ) ^ b) ^ (-0.05 : ℝ) := by
    have h19 := lem_19_of_le hb hn (by norm_num : (0 : ℝ) < ε₀) hsum hX hY ∅
    refine h19.trans_eq ?_
    simp [ε₀]
    ring
  let s : ℝ := ((2 : ℝ) ^ b) ^ (-(δY * 0.01 / 2.01))
  have hEJ (J : Finset (Fin n)) :
      (X.toOuterMeasure (E (some J))).toReal ≤ 16 * ((2 : ℝ) ^ b) ^ (-0.05 : ℝ) * s ^ J.card := by
    have h19 := lem_19_of_le hb hn (by positivity : 0 < εJ J) hsum hX hY J
    refine h19.trans_eq ?_
    dsimp [E, εJ, s]
    rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv (a := _ / _),
      ← Real.rpow_natCast (((2 : ℝ) ^ b) ^ _), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (((2 : ℝ) ^ b) ^ _), ← Real.rpow_mul (by positivity),
      rpow_2b_mul_rpow_neg, rpow_2b_mul_rpow_neg, rpow_2b_mul_rpow_neg, rpow_2b_mul_rpow_neg,
      ← Real.rpow_neg (by norm_num)]
    have h16 : ((1 / 4 : ℝ) ^ 2)⁻¹ = 16 := by norm_num
    rw [div_eq_mul_inv _ ((1 / 4 : ℝ) ^ 2), h16]
    have hneg : -(-((δY / 2.01) * (J.card : ℝ)) * (2 : ℕ) * (b : ℝ)) =
        (δY / 2.01) * (J.card : ℝ) * (2 : ℕ) * (b : ℝ) := by ring
    rw [hneg]
    calc ((2 : ℝ) ^ (-(δY * (J.card : ℝ) + 0.05) * (b : ℝ)) * 16) *
          (2 : ℝ) ^ ((δY / 2.01) * (J.card : ℝ) * (2 : ℕ) * (b : ℝ))
        = 16 * ((2 : ℝ) ^ (-(δY * (J.card : ℝ) + 0.05) * (b : ℝ)) *
            (2 : ℝ) ^ ((δY / 2.01) * (J.card : ℝ) * (2 : ℕ) * (b : ℝ))) := by ring
      _ = 16 * ((2 : ℝ) ^ (-0.05 * (b : ℝ)) *
            (2 : ℝ) ^ (-(δY * 0.01 / 2.01) * (J.card : ℕ) * (b : ℝ))) := by
          congr 1
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          norm_num
          ring
      _ = 16 * (2 : ℝ) ^ (-0.05 * (b : ℝ)) *
            (2 : ℝ) ^ (-(δY * 0.01 / 2.01) * (J.card : ℕ) * (b : ℝ)) := by ring
  have hsum_EJ :
      ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          (X.toOuterMeasure (E (some J))).toReal ≤
        16 * ((2 : ℝ) ^ b) ^ (-0.05 : ℝ) := by
    calc ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            (X.toOuterMeasure (E (some J))).toReal
        ≤ ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            16 * ((2 : ℝ) ^ b) ^ (-0.05 : ℝ) * s ^ J.card :=
          Finset.sum_le_sum fun J _ => hEJ J
      _ = 16 * ((2 : ℝ) ^ b) ^ (-0.05 : ℝ) *
            ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, s ^ J.card :=
          (Finset.mul_sum _ _ _).symm
      _ = 16 * ((2 : ℝ) ^ b) ^ (-0.05 : ℝ) * ((1 + s) ^ n - 1) := by
          rw [sum_pow_card_erase_empty, Fintype.card_fin]
      _ ≤ 16 * ((2 : ℝ) ^ b) ^ (-0.05 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (sum_nonempty_rpow_delta_le_one hb hn hδY) (by positivity)
      _ = 16 * ((2 : ℝ) ^ b) ^ (-0.05 : ℝ) := mul_one _
  calc (X.toOuterMeasure {α | IsEtaBad (δY / 2.01) Y α}).toReal
      ≤ (X.toOuterMeasure (E none)).toReal +
          ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            (X.toOuterMeasure (E (some J))).toReal := hunion
    _ ≤ 4 * ((2 : ℝ) ^ b) ^ (-0.05 : ℝ) + 16 * ((2 : ℝ) ^ b) ^ (-0.05 : ℝ) :=
        add_le_add hE₀ hsum_EJ
    _ = 20 * (2 : ℝ) ^ (-0.05 * (b : ℝ)) := by rw [rpow_2b_mul_rpow_neg]; ring
    _ ≤ (2 : ℝ) ^ (5 : ℝ) * (2 : ℝ) ^ (-0.05 * (b : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (2 : ℝ) ^ (5 - 0.05 * (b : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (-((0.01 : ℝ) * b)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Theorem 17** (`thm:17`): Probability that `X` takes a `(δY / 2.01)`-bad value for `Y`. -/
theorem thm_17_prob_isEtaBad_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) {δX δY : ℝ} (hsum : 1.3 ≤ δX + δY)
    (hδY : 0.1 ≤ δY) {X Y : PMF (Fin n → BitString b)} (hX : IsDeltaDense n b δX X)
    (hY : IsDeltaDense n b δY Y) :
    (X.toOuterMeasure {α | IsEtaBad (δY / 2.01) Y α}).toReal ≤
      (2 : ℝ) ^ (-((0.01 : ℝ) * b)) := by
  obtain ⟨hb4, hn4⟩ := rpow_logb_bounds hn hb
  exact thm_17_of_le hb4 hn4 hsum hδY hX hY

/-- **Theorem 7** (`thm:7`, Main Technical Tool): Alias of `thm_17_prob_isEtaBad_le`. -/
theorem thm_7_main_technical_tool {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) {δX δY : ℝ} (hsum : 1.3 ≤ δX + δY)
    (hδY : 0.1 ≤ δY) {X Y : PMF (Fin n → BitString b)} (hX : IsDeltaDense n b δX X)
    (hY : IsDeltaDense n b δY Y) :
    (X.toOuterMeasure {α | IsEtaBad (δY / 2.01) Y α}).toReal ≤
      (2 : ℝ) ^ (-((0.01 : ℝ) * b)) :=
  thm_17_prob_isEtaBad_le hn hb hsum hδY hX hY

/-! ### Subset-restricted badness for lifting theorems -/

/-- `α` is `η`-bad for `Y` on coordinate subset `F ⊆ [n]`. -/
def IsEtaBadOn {n b : ℕ} (η : ℝ) (F : Finset (Fin n)) (Y : PMF (Fin n → BitString b))
    (α : Fin n → BitString b) : Prop :=
  ∃ (I : Finset (Fin n)), I ⊆ F ∧ ∃ (σ : I → Bool),
    (Y.toOuterMeasure (gadgetEvent I α σ)).toReal < (2 : ℝ) ^ (-((I.card : ℝ) + 1)) ∨
      ∃ hE : ∃ y ∈ gadgetEvent I α σ, y ∈ Y.support,
        ¬ IsDeltaDenseCoords b η (F \ I)
          ((Y.filter (gadgetEvent I α σ) hE).map (F \ I).restrict)

theorem isEtaBadOn_iff {n b : ℕ} {η : ℝ} {F : Finset (Fin n)}
    {Y : PMF (Fin n → BitString b)} {α : Fin n → BitString b} :
    IsEtaBadOn η F Y α ↔
      ∃ (I : Finset (Fin n)), I ⊆ F ∧ ∃ (σ : I → Bool),
        (Y.toOuterMeasure (gadgetEvent I α σ)).toReal < (2 : ℝ) ^ (-((I.card : ℝ) + 1)) ∨
          ∃ hE : ∃ y ∈ gadgetEvent I α σ, y ∈ Y.support,
            ¬ IsDeltaDenseCoords b η (F \ I)
              ((Y.filter (gadgetEvent I α σ) hE).map (F \ I).restrict) :=
  Iff.rfl

theorem isEtaBadOn_univ_iff {n b : ℕ} {η : ℝ}
    {Y : PMF (Fin n → BitString b)} {α : Fin n → BitString b} :
    IsEtaBadOn η Finset.univ Y α ↔ IsEtaBad η Y α := by
  rw [isEtaBadOn_iff, isEtaBad_iff]
  simp

theorem two_rpow_neg_001_mul_le_half {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) :
    (2 : ℝ) ^ (-((0.01 : ℝ) * b)) ≤ 1 / 2 := by
  obtain ⟨hb4, _⟩ := rpow_logb_bounds hn hb
  calc (2 : ℝ) ^ (-((0.01 : ℝ) * (b : ℝ)))
      ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 1 / 2 := by norm_num

private noncomputable def finToSubset {n : ℕ} (F : Finset (Fin n))
    (I' : Finset (Fin F.card)) : Finset (Fin n) :=
  I'.map ⟨fun i => (F.equivFin.symm i).1, fun _ _ h => F.equivFin.symm.injective (Subtype.ext h)⟩

private theorem finToSubset_subset {n : ℕ} (F : Finset (Fin n)) (I' : Finset (Fin F.card)) :
    finToSubset F I' ⊆ F := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  exact (F.equivFin.symm i).2

private theorem card_finToSubset {n : ℕ} (F : Finset (Fin n)) (I' : Finset (Fin F.card)) :
    (finToSubset F I').card = I'.card :=
  Finset.card_map _

private noncomputable def finToSubsetEquiv {n : ℕ} (F : Finset (Fin n))
    (I' : Finset (Fin F.card)) : I' ≃ finToSubset F I' :=
  { toFun := fun i => ⟨(F.equivFin.symm i.1).1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
    invFun := fun j =>
      ⟨F.equivFin ⟨j.1, finToSubset_subset F I' j.2⟩, by
        obtain ⟨i, hi, hij⟩ := Finset.mem_map.mp j.2
        have hij' : F.equivFin.symm i = ⟨j.1, finToSubset_subset F I' j.2⟩ := Subtype.ext hij
        rw [← hij', F.equivFin.apply_symm_apply]
        exact hi⟩
    left_inv := fun i => Subtype.ext (by simp)
    right_inv := fun j => Subtype.ext (by simp) }

private noncomputable def subsetToFin {n : ℕ} (F I : Finset (Fin n)) : Finset (Fin F.card) :=
  Finset.univ.filter fun i => (F.equivFin.symm i).1 ∈ I

private theorem subsetToFin_finToSubset {n : ℕ} (F I : Finset (Fin n)) (hIF : I ⊆ F) :
    finToSubset F (subsetToFin F I) = I := by
  ext x
  simp only [finToSubset, subsetToFin, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hx
    refine ⟨F.equivFin ⟨x, hIF hx⟩, ?_, ?_⟩
    · simp [hx]
    · change (F.equivFin.symm (F.equivFin ⟨x, hIF hx⟩)).1 = x
      simp

private theorem card_subsetToFin {n : ℕ} (F I : Finset (Fin n)) (hIF : I ⊆ F) :
    (subsetToFin F I).card = I.card := by
  rw [← card_finToSubset F (subsetToFin F I), subsetToFin_finToSubset F I hIF]

private noncomputable def subsetToFinEquiv {n : ℕ} {F : Finset (Fin n)} (I : Finset (Fin n))
    (hIF : I ⊆ F) : subsetToFin F I ≃ I :=
  { toFun := fun i => ⟨(F.equivFin.symm i.1).1, (Finset.mem_filter.mp i.2).2⟩
    invFun := fun x =>
      ⟨F.equivFin ⟨x.1, hIF x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x.2]⟩⟩
    left_inv := fun i => Subtype.ext (by simp)
    right_inv := fun x => Subtype.ext (by simp) }

private theorem isDeltaDense_map_equivFin {n b : ℕ} {δ : ℝ} (F : Finset (Fin n))
    {X : PMF (Fin n → BitString b)} (hX : IsDeltaDenseOn b δ F X) :
    IsDeltaDense F.card b δ
      ((projPMF X F).map (fun x (i : Fin F.card) => x (F.equivFin.symm i))) := by
  classical
  let e : F ≃ Fin F.card := F.equivFin
  let π : (Fin n → BitString b) → (Fin F.card → BitString b) := fun x i => x (e.symm i).1
  have hmap_eq : (projPMF X F).map (fun x (i : Fin F.card) => x (e.symm i)) = X.map π :=
    PMF.map_comp F.restrict X _
  rw [hmap_eq, isDeltaDense_iff_isDeltaDenseOn_univ, isDeltaDenseOn_iff_mass_le]
  intro I' _ β'
  let I := finToSubset F I'
  let hIF := finToSubset_subset F I'
  let eI := finToSubsetEquiv F I'
  let β : I → BitString b := fun j => β' (eI.symm j)
  have hmass_eq : (projPMF (X.map π) I' β').toReal = (projPMF X I β).toReal := by
    rw [projPMF_apply_toReal, projPMF_apply_toReal, _root_.PMF.toOuterMeasure_map_apply]
    congr 2; ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h; funext j
      have hj := congrFun h (eI.symm j)
      have hval : (e.symm (eI.symm j).1).1 = j.1 := by simp [eI, finToSubsetEquiv, e]
      change x (e.symm (eI.symm j).1).1 = β' (eI.symm j) at hj
      change x j.1 = β' (eI.symm j); rwa [hval] at hj
    · intro h; funext i
      have hi := congrFun h (eI i)
      change x (e.symm i.1).1 = β' i
      have hval : (eI i).1 = (e.symm i.1).1 := rfl
      rw [← hval]; simpa [β, eI.symm_apply_apply] using hi
  rw [hmass_eq, ← card_finToSubset F I']
  exact isDeltaDenseOn_iff_mass_le.mp hX I hIF β

/-- **Subset Theorem 17** (`prob_isEtaBad_projPMF_le`): Theorem 17 applied to the projections of
`X` and `Y` onto a coordinate subset `F ⊆ [n]`. -/
theorem prob_isEtaBad_projPMF_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) {δX δY : ℝ} (hsum : 1.3 ≤ δX + δY)
    (hδY : 0.1 ≤ δY) (F : Finset (Fin n)) {X Y : PMF (Fin n → BitString b)}
    (hX : IsDeltaDenseOn b δX F X) (hY : IsDeltaDenseOn b δY F Y) :
    (((projPMF X F).map (fun x (i : Fin F.card) => x (F.equivFin.symm i))).toOuterMeasure
        {α' | IsEtaBad (δY / 2.01)
          ((projPMF Y F).map (fun y (i : Fin F.card) => y (F.equivFin.symm i))) α'}).toReal ≤
      (2 : ℝ) ^ (-((0.01 : ℝ) * b)) := by
  obtain ⟨hb4, hn4⟩ := rpow_logb_bounds hn hb
  have hF_le : (F.card : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) / 40000) := by
    have h1 : (F.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ F).trans_eq (Fintype.card_fin n)
    exact h1.trans hn4
  exact thm_17_of_le hb4 hF_le hsum hδY
    (isDeltaDense_map_equivFin F hX) (isDeltaDense_map_equivFin F hY)

private theorem gadgetEvent_finToSubset_iff {n b : ℕ} (F : Finset (Fin n))
    (I' : Finset (Fin F.card)) (α : Fin n → BitString b) (σ' : I' → Bool)
    (y : Fin n → BitString b) :
    y ∈ gadgetEvent (finToSubset F I') α (fun j => σ' ((finToSubsetEquiv F I').symm j)) ↔
      (fun i => y (F.equivFin.symm i).1) ∈
        gadgetEvent I' (fun i => α (F.equivFin.symm i).1) σ' := by
  simp only [mem_gadgetEvent_iff, innerProdGadget_apply]
  constructor
  · intro hy i'
    have hi := hy (finToSubsetEquiv F I' i')
    rw [(finToSubsetEquiv F I').symm_apply_apply] at hi; exact hi
  · intro hy j
    have hj := hy ((finToSubsetEquiv F I').symm j)
    have hval : (F.equivFin.symm ((finToSubsetEquiv F I').symm j).1).1 = j.1 := by
      simp [finToSubsetEquiv]
    simpa [hval] using hj

private theorem isEtaBadOn_iff_isEtaBad_map {n b : ℕ} (η : ℝ) (F : Finset (Fin n))
    (Y : PMF (Fin n → BitString b)) (α : Fin n → BitString b) :
    IsEtaBadOn η F Y α ↔
      IsEtaBad η (Y.map (fun y (i : Fin F.card) => y (F.equivFin.symm i).1))
        (fun i => α (F.equivFin.symm i).1) := by
  classical
  let π : (Fin n → BitString b) → (Fin F.card → BitString b) :=
    fun y i => y (F.equivFin.symm i).1
  rw [isEtaBadOn_iff, isEtaBad_iff]
  constructor
  · rintro ⟨I, hIF, σ, hcond⟩
    let I' := subsetToFin F I
    let eI := subsetToFinEquiv I hIF
    let σ' : I' → Bool := fun i => σ (eI i)
    have hEv : ∀ y, y ∈ gadgetEvent I α σ ↔ π y ∈ gadgetEvent I' (π α) σ' := by
      intro y
      simp only [mem_gadgetEvent_iff, innerProdGadget_apply, π, σ']
      constructor
      · intro hy i'; exact hy (eI i')
      · intro hy x
        have hx := hy (eI.symm x)
        have hval : (F.equivFin.symm (eI.symm x).1).1 = x.1 := by simp [eI, subsetToFinEquiv]
        simpa [hval, eI.apply_symm_apply] using hx
    have hprob : ((Y.map π).toOuterMeasure (gadgetEvent I' (π α) σ')).toReal =
        (Y.toOuterMeasure (gadgetEvent I α σ)).toReal := by
      rw [_root_.PMF.toOuterMeasure_map_apply]; congr 2; ext y; exact (hEv y).symm
    rcases hcond with hA | ⟨hE, hB⟩
    · refine ⟨I', σ', Or.inl ?_⟩
      rw [hprob, card_subsetToFin F I hIF]; exact hA
    · have hE' : ∃ y' ∈ gadgetEvent I' (π α) σ', y' ∈ (Y.map π).support := by
        obtain ⟨y, hyE, hyS⟩ := hE
        refine ⟨π y, (hEv y).mp hyE, ?_⟩
        rw [PMF.support_map]; exact Set.mem_image_of_mem π hyS
      refine ⟨I', σ', Or.inr ⟨hE', ?_⟩⟩
      rw [isDeltaDenseCoords_iff_mass_le] at hB ⊢; push Not at hB ⊢
      obtain ⟨J, hJI, βJ, hgt⟩ := hB
      let J' := subsetToFin F J
      have hJ'I' : J' ⊆ Finset.univ \ I' := by
        intro j hj; rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hjI => ?_⟩
        simp only [J', I', subsetToFin, Finset.mem_filter, Finset.mem_univ, true_and] at hj hjI
        exact (Finset.mem_sdiff.mp (hJI hj)).2 hjI
      let eJ := subsetToFinEquiv J (hJI.trans Finset.sdiff_subset)
      let βJ' : J' → BitString b := fun j => βJ (eJ j)
      have hnum :
          ((Y.map π).toOuterMeasure ({y' | J'.restrict y' =
            βJ'} ∩ gadgetEvent I' (π α) σ')).toReal =
            (Y.toOuterMeasure ({y | J.restrict y = βJ} ∩ gadgetEvent I α σ)).toReal := by
        rw [_root_.PMF.toOuterMeasure_map_apply]; congr 2; ext y
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, ← hEv y]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩; funext j
          have hj := congrFun h1 (eJ.symm j)
          have hval : (F.equivFin.symm (eJ.symm j).1).1 = j.1 := by simp [eJ, subsetToFinEquiv]
          change π y (eJ.symm j).1 = βJ' (eJ.symm j) at hj
          dsimp [π] at hj; rw [hval] at hj
          simpa [βJ', eJ.apply_symm_apply] using hj
        · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩; funext j'; exact congrFun h1 (eJ j')
      have hmass_eq :
          (projPMFCoords (((Y.map π).filter (gadgetEvent I' (π α) σ') hE').map
              (Finset.univ \ I').restrict) J' hJ'I' βJ').toReal =
            (projPMFCoords ((Y.filter (gadgetEvent I α σ) hE).map (F \ I).restrict)
              J hJI βJ).toReal := by
        rw [toOuterMeasure_filter_restrict_toReal (Y.map π) I' (Finset.univ \ I') J' hJ'I'
            (π α) σ' hE' βJ',
          toOuterMeasure_filter_restrict_toReal Y I (F \ I) J hJI α σ hE βJ, hnum, hprob]
      refine ⟨J', hJ'I', βJ', ?_⟩
      rw [hmass_eq, card_subsetToFin F J (hJI.trans Finset.sdiff_subset)]; exact hgt
  · rintro ⟨I', σ', hcond⟩
    let I := finToSubset F I'
    have hIF := finToSubset_subset F I'
    let eI := finToSubsetEquiv F I'
    let σ : I → Bool := fun x => σ' (eI.symm x)
    have hEv := gadgetEvent_finToSubset_iff F I' α σ'
    have hprob :
        (Y.toOuterMeasure (gadgetEvent I α σ)).toReal =
          ((Y.map π).toOuterMeasure (gadgetEvent I' (π α) σ')).toReal := by
      rw [_root_.PMF.toOuterMeasure_map_apply]; congr 2; ext y; exact hEv y
    rcases hcond with hA | ⟨hE', hB⟩
    · refine ⟨I, hIF, σ, Or.inl ?_⟩; rw [hprob, card_finToSubset F I']; exact hA
    · have hE : ∃ y ∈ gadgetEvent I α σ, y ∈ Y.support := by
        obtain ⟨y', hy'E, hy'S⟩ := hE'
        rw [PMF.support_map] at hy'S; obtain ⟨y, hyS, rfl⟩ := hy'S
        exact ⟨y, (hEv y).mpr hy'E, hyS⟩
      refine ⟨I, hIF, σ, Or.inr ⟨hE, ?_⟩⟩
      rw [isDeltaDenseCoords_iff_mass_le] at hB ⊢; push Not at hB ⊢
      obtain ⟨J', hJ'I', βJ', hgt⟩ := hB
      let J := finToSubset F J'
      have hJI : J ⊆ F \ I := by
        intro x hx; obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hx
        rw [Finset.mem_sdiff]; refine ⟨(F.equivFin.symm j').2, fun hi => ?_⟩
        obtain ⟨i', hi', hii'⟩ := Finset.mem_map.mp hi
        have hji : j' = i' := F.equivFin.symm.injective (Subtype.ext hii'.symm)
        exact (Finset.mem_sdiff.mp (hJ'I' hj')).2 (hji ▸ hi')
      let eJ := finToSubsetEquiv F J'
      let βJ : J → BitString b := fun x => βJ' (eJ.symm x)
      have hnum :
          (Y.toOuterMeasure ({y | J.restrict y = βJ} ∩ gadgetEvent I α σ)).toReal =
            ((Y.map π).toOuterMeasure ({y' | J'.restrict y' =
              βJ'} ∩ gadgetEvent I' (π α) σ')).toReal := by
        rw [_root_.PMF.toOuterMeasure_map_apply]; congr 2; ext y
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨?_, (hEv y).mp h2⟩; funext j'
          have hj := congrFun h1 (eJ j')
          change y (eJ j').1 = βJ (eJ j') at hj
          have hval : (eJ j').1 = (F.equivFin.symm j').1 := rfl
          rw [hval] at hj; simpa [π, βJ, eJ.symm_apply_apply] using hj
        · rintro ⟨h1, h2⟩; refine ⟨?_, (hEv y).mpr h2⟩; funext j
          have hj := congrFun h1 (eJ.symm j)
          have hval : (F.equivFin.symm (eJ.symm j).1).1 = j.1 := by simp [eJ, finToSubsetEquiv]
          change π y (eJ.symm j).1 = βJ' (eJ.symm j) at hj
          dsimp [π] at hj; rw [hval] at hj; exact hj
      have hmass_eq :
          (projPMFCoords ((Y.filter (gadgetEvent I α σ) hE).map (F \ I).restrict)
              J hJI βJ).toReal =
            (projPMFCoords (((Y.map π).filter (gadgetEvent I' (π α) σ') hE').map
              (Finset.univ \ I').restrict) J' hJ'I' βJ').toReal := by
        rw [toOuterMeasure_filter_restrict_toReal Y I (F \ I) J hJI α σ hE βJ,
          toOuterMeasure_filter_restrict_toReal (Y.map π) I' (Finset.univ \ I') J' hJ'I'
            (π α) σ' hE' βJ', hnum, hprob]
      refine ⟨J, hJI, βJ, ?_⟩
      rw [hmass_eq, card_finToSubset F J']; exact hgt

/-- **Subset Theorem 17** (`prob_isEtaBad_restrict_le`): If `X` and `Y` are `δX`- and `δY`-dense
on `F ⊆ [n]` with `δX + δY ≥ 1.3` and `δY ≥ 0.1`, then the probability under `X` of being
`(δY / 2.01)`-bad for `Y` on `F` is at most `2^(-0.01 * b)`. -/
theorem prob_isEtaBad_restrict_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) {δX δY : ℝ} (hsum : 1.3 ≤ δX + δY)
    (hδY : 0.1 ≤ δY) (F : Finset (Fin n)) {X Y : PMF (Fin n → BitString b)}
    (hX : IsDeltaDenseOn b δX F X) (hY : IsDeltaDenseOn b δY F Y) :
    (X.toOuterMeasure {α | IsEtaBadOn (δY / 2.01) F Y α}).toReal ≤
      (2 : ℝ) ^ (-((0.01 : ℝ) * b)) := by
  let π : (Fin n → BitString b) → (Fin F.card → BitString b) :=
    fun x i => x (F.equivFin.symm i).1
  have hXmap : (projPMF X F).map (fun x (i : Fin F.card) => x (F.equivFin.symm i)) = X.map π :=
    PMF.map_comp F.restrict X _
  have hYmap : (projPMF Y F).map (fun y (i : Fin F.card) => y (F.equivFin.symm i)) = Y.map π :=
    PMF.map_comp F.restrict Y _
  have hbound := prob_isEtaBad_projPMF_le hn hb hsum hδY F hX hY
  rw [hXmap, hYmap, _root_.PMF.toOuterMeasure_map_apply] at hbound
  refine hbound.trans_eq' ?_
  congr 2; ext α; exact (isEtaBadOn_iff_isEtaBad_map (δY / 2.01) F Y α).symm

end Papers.lipics_icalp_2019_35

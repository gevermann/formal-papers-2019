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

public import CslibFrontier.Computability.DecisionTree.Cost
public import CslibFrontier.Probability.Minimax
public import CslibFrontier.Probability.StatisticalDistance
public import Papers.lipics_icalp_2019_35.Defs
public import Papers.lipics_icalp_2019_35.DensityMachinery
public import Papers.lipics_icalp_2019_35.FourierBadness

import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupling, Asymmetric Density, and Decision Tree Truncation Auxiliaries

This module supplies auxiliary lemmas supporting the randomized lifting theorem (Section 4 of
Chattopadhyay, Filmus, Koroth, Meir, and Pitassi, *Query-To-Communication Lifting for BPP Using
Inner Product*, ICALP 2019):

1. Generalized Lemma 10 and Lemma 8 (`gadgetSub_isPointwiseCloseToUniform_of_sum_dense`,
   `gadgetPreimage_nonempty_of_sum_dense`, `uniformMarginals_dist_le_of_sum_dense`) for asymmetric
   densities `δX + δY ≥ 1.3`.
2. Projected density-restoring partition (`ProjDensityPiece`, `IsProjDensityPartition`,
   `exists_projDensityPartition`) controlling `H_∞(X_F)`.
3. Maximal coupling for finite probability mass functions (`exists_maximal_coupling`).
4. Decision-tree truncation (`truncateTree`, `depth_truncateTree_le`,
   `eval_truncateTree_of_cost_le`), and conversion from finitely supported `PMF`s to
   `Convexity.StdSimplex` (`pmfToStdSimplex`).
-/

public section

namespace Papers.lipics_icalp_2019_35

open Cslib Cslib.BitString Cslib.Probability
open scoped BigOperators Cslib.Probability.PMF Finset

/-! ### 1. Generalized Lemma 10 and Lemma 8 for asymmetric densities -/

private theorem one_add_rpow_sub_one_le {t : ℝ} (ht0 : 0 ≤ t) {k : ℕ}
    (hkt : (k : ℝ) * t ≤ 1 / 2) : (1 + t) ^ k - 1 ≤ 2 * (k : ℝ) * t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkt' : (k : ℝ) * t ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right k 1) ht0).trans hkt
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

private theorem indicator_eq_sum_signVal {α : Type*} [Fintype α] (u σ : α → Bool) :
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

private theorem sum_dotProduct_eq_dotProduct {n b : ℕ} {I : Finset (Fin n)} (S : Finset I)
    (a b' : I → BitString b) :
    (∑ i ∈ S, a i ⬝ᵥ b' i) =
      ((fun p : S × Fin b => a p.1 p.2) ⬝ᵥ (fun p : S × Fin b => b' p.1 p.2)) := by
  classical
  change (∑ i ∈ S, ∑ j : Fin b, a i j * b' i j) =
    ∑ p : S × Fin b, a p.1 p.2 * b' p.1 p.2
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_coe_sort S fun i => ∑ j : Fin b, a i j * b' i j).symm

private theorem abs_sum_signVal_dotProduct_le_of_sum_dense {n b : ℕ} {I : Finset (Fin n)}
    {δA δB : ℝ} (hsum : 1.2 ≤ δA + δB) {A B : PMF (I → BitString b)}
    (hA : IsDeltaDenseCoords b δA I A) (hB : IsDeltaDenseCoords b δB I B) (S : Finset I) :
    |∑ a : I → BitString b, ∑ b' : I → BitString b,
        (A a).toReal * (B b').toReal * signVal (∑ i ∈ S, a i ⬝ᵥ b' i)| ≤
      (2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ) * (S.card : ℝ)) := by
  classical
  let S₀ : Finset (Fin n) := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS₀I : S₀ ⊆ I := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact i.2
  have hS₀card : S₀.card = S.card := Finset.card_map _
  let eIdx : S ≃ S₀ :=
    { toFun := fun i => ⟨i.1.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
      invFun := fun j => ⟨⟨j.1, hS₀I j.2⟩, by
        obtain ⟨i, hi, hij⟩ := Finset.mem_map.mp j.2
        have hieq : i = ⟨j.1, hS₀I j.2⟩ := Subtype.ext hij
        rwa [← hieq]⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  let e : (S × Fin b → Bool) ≃ (S₀ → BitString b) :=
    { toFun := fun f j k => f (eIdx.symm j, k)
      invFun := fun g p => g (eIdx p.1) p.2
      left_inv := fun _ => funext fun ⟨_, _⟩ => by simp
      right_inv := fun _ => funext fun _ => funext fun _ => by simp }
  let fA : (S × Fin b → Bool) → ℝ := fun u => (projPMFCoords A S₀ hS₀I (e u)).toReal
  let fB : (S × Fin b → Bool) → ℝ := fun v => (projPMFCoords B S₀ hS₀I (e v)).toReal
  have hfA_sum : ∑ u : S × Fin b → Bool, fA u = 1 := by
    rw [Equiv.sum_comp e (fun g => (projPMFCoords A S₀ hS₀I g).toReal)]
    exact Cslib.Probability.PMF.sum_toReal _
  have hfB_sum : ∑ v : S × Fin b → Bool, fB v = 1 := by
    rw [Equiv.sum_comp e (fun g => (projPMFCoords B S₀ hS₀I g).toReal)]
    exact Cslib.Probability.PMF.sum_toReal _
  have hfA_le : ∀ u, fA u ≤ (2 : ℝ) ^ (-(δA * (b : ℝ) * (S.card : ℝ))) := by
    intro u
    simpa [fA, hS₀card] using isDeltaDenseCoords_iff_mass_le.mp hA S₀ hS₀I (e u)
  have hfB_le : ∀ v, fB v ≤ (2 : ℝ) ^ (-(δB * (b : ℝ) * (S.card : ℝ))) := by
    intro v
    simpa [fB, hS₀card] using isDeltaDenseCoords_iff_mass_le.mp hB S₀ hS₀I (e v)
  have hfA_sq : ∑ u : S × Fin b → Bool, fA u ^ 2 ≤ (2 : ℝ) ^ (-(δA * (b : ℝ) * (S.card : ℝ))) := by
    calc ∑ u, fA u ^ 2 = ∑ u, fA u * fA u := Finset.sum_congr rfl fun _ _ => sq _
      _ ≤ ∑ u, fA u * (2 : ℝ) ^ (-(δA * (b : ℝ) * (S.card : ℝ))) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hfA_le u) ENNReal.toReal_nonneg
      _ = (2 : ℝ) ^ (-(δA * (b : ℝ) * (S.card : ℝ))) := by rw [← Finset.sum_mul, hfA_sum, one_mul]
  have hfB_sq : ∑ v : S × Fin b → Bool, fB v ^ 2 ≤ (2 : ℝ) ^ (-(δB * (b : ℝ) * (S.card : ℝ))) := by
    calc ∑ v, fB v ^ 2 = ∑ v, fB v * fB v := Finset.sum_congr rfl fun _ _ => sq _
      _ ≤ ∑ v, fB v * (2 : ℝ) ^ (-(δB * (b : ℝ) * (S.card : ℝ))) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hfB_le v) ENNReal.toReal_nonneg
      _ = (2 : ℝ) ^ (-(δB * (b : ℝ) * (S.card : ℝ))) := by rw [← Finset.sum_mul, hfB_sum, one_mul]
  let proj : (I → BitString b) → (S × Fin b → Bool) := fun a p => a p.1 p.2
  have hproj_eq (a : I → BitString b) : e (proj a) = fun j : S₀ => a ⟨j.1, hS₀I j.2⟩ := by
    funext j k; simp [e, proj, eIdx]
  have hfA_fiber (u : S × Fin b → Bool) :
      fA u = ∑ a : I → BitString b with proj a = u, (A a).toReal := by
    rw [show fA u = (projPMFCoords A S₀ hS₀I (e u)).toReal from rfl,
      projPMFCoords_apply_toReal, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    have heq : ((fun i : S₀ => a ⟨i.1, hS₀I i.2⟩) = e u) ↔ (proj a = u) := by
      rw [← hproj_eq a]; exact e.injective.eq_iff
    simp [heq]
  have hfB_fiber (v : S × Fin b → Bool) :
      fB v = ∑ b' : I → BitString b with proj b' = v, (B b').toReal := by
    rw [show fB v = (projPMFCoords B S₀ hS₀I (e v)).toReal from rfl,
      projPMFCoords_apply_toReal, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun b' _ => ?_
    have heq : ((fun i : S₀ => b' ⟨i.1, hS₀I i.2⟩) = e v) ↔ (proj b' = v) := by
      rw [← hproj_eq b']; exact e.injective.eq_iff
    simp [heq]
  have hsum_eq :
      (∑ a : I → BitString b, ∑ b' : I → BitString b,
          (A a).toReal * (B b').toReal * signVal (∑ i ∈ S, a i ⬝ᵥ b' i)) =
        ∑ u : S × Fin b → Bool, ∑ v : S × Fin b → Bool, fA u * fB v * signVal (u ⬝ᵥ v) := by
    calc ∑ a, ∑ b', (A a).toReal * (B b').toReal * signVal (∑ i ∈ S, a i ⬝ᵥ b' i)
        = ∑ a, ∑ b', (A a).toReal * (B b').toReal * signVal (proj a ⬝ᵥ proj b') := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => ?_
            rw [sum_dotProduct_eq_dotProduct S a b']
      _ = ∑ u, ∑ a with proj a = u, ∑ v, ∑ b' with proj b' = v,
            (A a).toReal * (B b').toReal * signVal (proj a ⬝ᵥ proj b') := by
            rw [← Finset.sum_fiberwise Finset.univ proj]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_fiberwise Finset.univ proj]
      _ = ∑ u, ∑ v, fA u * fB v * signVal (u ⬝ᵥ v) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            calc ∑ a with proj a = u, ∑ v, ∑ b' with proj b' = v,
                    (A a).toReal * (B b').toReal * signVal (proj a ⬝ᵥ proj b')
                = ∑ v, ∑ a with proj a = u, ∑ b' with proj b' = v,
                    (A a).toReal * (B b').toReal * signVal (u ⬝ᵥ v) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a ha => ?_
                    refine Finset.sum_congr rfl fun b' hb' => ?_
                    rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb').2]
              _ = ∑ v, fA u * fB v * signVal (u ⬝ᵥ v) := by
                    refine Finset.sum_congr rfl fun v _ => ?_
                    rw [hfA_fiber u, hfB_fiber v, Finset.sum_mul, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hsum_eq]
  have hlin := Cslib.BitString.sq_sum_mul_signVal_dotProduct_le fA fB
  have hcard : Fintype.card (S × Fin b) = b * S.card := by
    simp [Fintype.card_prod, Fintype.card_coe, mul_comm]
  rw [hcard] at hlin
  have h2pow : (2 : ℝ) ^ (b * S.card) = (2 : ℝ) ^ ((b : ℝ) * (S.card : ℝ)) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  have hbound_sq :
      (∑ u : S × Fin b → Bool, ∑ v : S × Fin b → Bool, fA u * fB v * signVal (u ⬝ᵥ v)) ^ 2 ≤
        ((2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ) * (S.card : ℝ))) ^ 2 := by
    calc (∑ u, ∑ v, fA u * fB v * signVal (u ⬝ᵥ v)) ^ 2
        ≤ (2 : ℝ) ^ (b * S.card) * (∑ u, fA u ^ 2) * ∑ v, fB v ^ 2 := hlin
      _ ≤ (2 : ℝ) ^ ((b : ℝ) * (S.card : ℝ)) *
            (2 : ℝ) ^ (-(δA * (b : ℝ) * (S.card : ℝ))) *
            (2 : ℝ) ^ (-(δB * (b : ℝ) * (S.card : ℝ))) := by
          rw [← h2pow]
          gcongr
      _ = (2 : ℝ) ^ ((1 - (δA + δB)) * (b : ℝ) * (S.card : ℝ)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (-(0.2 : ℝ) * (b : ℝ) * (S.card : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hb0 : (0 : ℝ) ≤ (b : ℝ) * (S.card : ℝ) := by positivity
          nlinarith
      _ = ((2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ) * (S.card : ℝ))) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' hbound_sq (by positivity))

/-- Generalized Lemma 10: if `A` and `B` are `δA`- and `δB`-dense on `I ⊆ [n]` with
`δA + δB ≥ 1.2`, `2 ≤ n`, and `b ≥ 40000 * log₂ n`, then `g^I(A, B)` is `2^(-b/20)`-pointwise
close to uniform on `{0,1}^I`. -/
theorem gadgetSub_isPointwiseCloseToUniform_of_sum_dense {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (I : Finset (Fin n))
    {δA δB : ℝ} (hsum : 1.2 ≤ δA + δB)
    {A B : PMF (I → BitString b)} (hA : IsDeltaDenseCoords b δA I A)
    (hB : IsDeltaDenseCoords b δB I B) :
    IsPointwiseCloseToUniform ((2 : ℝ) ^ (-(b : ℝ) / 20))
      (A.bind fun a => B.map fun b' => gadgetSub I a b') := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hn_le_rpow : (n : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) / 40000) := by
    have hlog_le : Real.logb 2 n ≤ (b : ℝ) / 40000 := by linarith
    calc (n : ℝ) = (2 : ℝ) ^ Real.logb 2 n :=
          (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
      _ ≤ (2 : ℝ) ^ ((b : ℝ) / 40000) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
  have hI_le_n : (I.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
  let t : ℝ := (2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ))
  have ht0 : 0 ≤ t := by positivity
  have hIt_le_rpow : (I.card : ℝ) * t ≤ (2 : ℝ) ^ ((b : ℝ) / 40000 - (0.1 : ℝ) * (b : ℝ)) := by
    calc (I.card : ℝ) * t ≤ (n : ℝ) * t := mul_le_mul_of_nonneg_right hI_le_n ht0
      _ ≤ (2 : ℝ) ^ ((b : ℝ) / 40000) * (2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ)) :=
          mul_le_mul_of_nonneg_right hn_le_rpow ht0
      _ = (2 : ℝ) ^ ((b : ℝ) / 40000 - (0.1 : ℝ) * (b : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hIt_half : (I.card : ℝ) * t ≤ 1 / 2 := by
    calc (I.card : ℝ) * t ≤ (2 : ℝ) ^ ((b : ℝ) / 40000 - (0.1 : ℝ) * (b : ℝ)) := hIt_le_rpow
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have htail_bound : (1 + t) ^ I.card - 1 ≤ (2 : ℝ) ^ (-(b : ℝ) / 20) := by
    have h1 := one_add_rpow_sub_one_le ht0 hIt_half
    have h2 : 2 * ((I.card : ℝ) * t) ≤ (2 : ℝ) ^ (-(b : ℝ) / 20) := by
      calc 2 * ((I.card : ℝ) * t)
          ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((b : ℝ) / 40000 - (0.1 : ℝ) * (b : ℝ)) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hIt_le_rpow (by norm_num)
        _ = (2 : ℝ) ^ (1 + ((b : ℝ) / 40000 - (0.1 : ℝ) * (b : ℝ))) := by
            rw [← Real.rpow_add (by norm_num)]
        _ ≤ (2 : ℝ) ^ (-(b : ℝ) / 20) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  rw [isPointwiseCloseToUniform_iff]
  intro σ
  set V := A.bind fun a => B.map fun b' => gadgetSub I a b'
  have hV_eq : (V σ).toReal =
      ∑ a : I → BitString b, ∑ b' : I → BitString b,
        (A a).toReal * (B b').toReal * (if gadgetSub I a b' = σ then 1 else 0) := by
    simp only [V, Cslib.Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hmap : ((B.map fun b' => gadgetSub I a b') σ).toReal =
        ∑ b' : I → BitString b, (B b').toReal * (if gadgetSub I a b' = σ then 1 else 0) := by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun b' _ => by
        split_ifs <;> simp [PMF.apply_ne_top])]
      refine Finset.sum_congr rfl fun b' _ => ?_
      by_cases h : σ = gadgetSub I a b'
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hmap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => by ring
  have hcard_bool : (Fintype.card (I → Bool) : ℝ) = (2 : ℝ) ^ I.card := by simp [Fintype.card_pi]
  have hV_expand :
      (V σ).toReal - (Fintype.card (I → Bool) : ℝ)⁻¹ =
        ((2 : ℝ) ^ I.card)⁻¹ *
          ∑ S ∈ (Finset.univ : Finset (Finset I)).erase ∅,
            signVal (∑ i ∈ S, σ i) *
              ∑ a : I → BitString b, ∑ b' : I → BitString b,
                (A a).toReal * (B b').toReal * signVal (∑ i ∈ S, a i ⬝ᵥ b' i) := by
    rw [hV_eq]
    simp_rw [indicator_eq_sum_signVal _ σ]
    have h1 :
        (∑ a : I → BitString b, ∑ b' : I → BitString b,
          (A a).toReal * (B b').toReal * (((2 : ℝ) ^ Fintype.card I)⁻¹ *
            ∑ S : Finset I, signVal (∑ i ∈ S, gadgetSub I a b' i) * signVal (∑ i ∈ S, σ i))) =
          ((2 : ℝ) ^ I.card)⁻¹ *
            ∑ S : Finset I, signVal (∑ i ∈ S, σ i) *
              ∑ a : I → BitString b, ∑ b' : I → BitString b,
                (A a).toReal * (B b').toReal * signVal (∑ i ∈ S, a i ⬝ᵥ b' i) := by
      simp only [Fintype.card_coe]
      have hterm (a b' : I → BitString b) :
          (A a).toReal * (B b').toReal * (((2 : ℝ) ^ I.card)⁻¹ *
            ∑ S : Finset I, signVal (∑ i ∈ S, gadgetSub I a b' i) * signVal (∑ i ∈ S, σ i)) =
          ((2 : ℝ) ^ I.card)⁻¹ * ∑ S : Finset I, signVal (∑ i ∈ S, σ i) *
            ((A a).toReal * (B b').toReal * signVal (∑ i ∈ S, a i ⬝ᵥ b' i)) := by
        rw [← mul_assoc, mul_comm ((A a).toReal * (B b').toReal), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        simp only [gadgetSub_apply]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hswap_b (a : I → BitString b) :
          (∑ b', ∑ S : Finset I, signVal (∑ i ∈ S, σ i) *
            ((A a).toReal * (B b').toReal * signVal (∑ i ∈ S, a i ⬝ᵥ b' i))) =
            ∑ S : Finset I, ∑ b', signVal (∑ i ∈ S, σ i) *
              ((A a).toReal * (B b').toReal * signVal (∑ i ∈ S, a i ⬝ᵥ b' i)) :=
        Finset.sum_comm
      simp_rw [hswap_b]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset I))]
    have h_empty :
        signVal (∑ i ∈ (∅ : Finset I), σ i) *
          ∑ a : I → BitString b, ∑ b' : I → BitString b,
            (A a).toReal * (B b').toReal * signVal (∑ i ∈ (∅ : Finset I), a i ⬝ᵥ b' i) = 1 := by
      simp only [Finset.sum_empty]
      have hB_sum : ∀ a, ∑ b' : I → BitString b,
          (A a).toReal * (B b').toReal * signVal 0 = (A a).toReal := by
        intro a
        change ∑ b' : I → BitString b, (A a).toReal * (B b').toReal * signVal false = (A a).toReal
        simp only [signVal_false, mul_one, ← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal]
      change signVal false * ∑ a, ∑ b', (A a).toReal * (B b').toReal * signVal 0 = 1
      simp_rw [hB_sum, signVal_false, one_mul, Cslib.Probability.PMF.sum_toReal]
    rw [h_empty, mul_add, mul_one, hcard_bool]; ring
  have hdiff_abs :
      |(V σ).toReal - (Fintype.card (I → Bool) : ℝ)⁻¹| ≤
        (Fintype.card (I → Bool) : ℝ)⁻¹ * (2 : ℝ) ^ (-(b : ℝ) / 20) := by
    rw [hV_expand, abs_mul, abs_of_nonneg (by positivity), hcard_bool]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∑ S ∈ (Finset.univ : Finset (Finset I)).erase ∅,
            signVal (∑ i ∈ S, σ i) *
              ∑ a : I → BitString b, ∑ b' : I → BitString b,
                (A a).toReal * (B b').toReal * signVal (∑ i ∈ S, a i ⬝ᵥ b' i)|
        ≤ ∑ S ∈ (Finset.univ : Finset (Finset I)).erase ∅,
            |signVal (∑ i ∈ S, σ i) *
              ∑ a : I → BitString b, ∑ b' : I → BitString b,
                (A a).toReal * (B b').toReal * signVal (∑ i ∈ S, a i ⬝ᵥ b' i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset I)).erase ∅, t ^ S.card := by
          refine Finset.sum_le_sum fun S _ => ?_
          rw [abs_mul, abs_signVal, one_mul]
          refine (abs_sum_signVal_dotProduct_le_of_sum_dense hsum hA hB S).trans_eq ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (∑ S : Finset I, t ^ S.card) - 1 := by
          have h0 := Finset.add_sum_erase Finset.univ (fun S : Finset I => t ^ S.card)
            (Finset.mem_univ (∅ : Finset I))
          simp only [Finset.card_empty, pow_zero] at h0; linarith
      _ = (1 + t) ^ I.card - 1 := by
          have hprod : (1 + t) ^ I.card = ∑ S : Finset I, t ^ S.card := by
            calc (1 + t) ^ I.card = ∏ _i : I, (1 + t) := by simp [Finset.prod_const]
              _ = ∑ S ∈ (Finset.univ : Finset I).powerset, ∏ _i ∈ S, t := Finset.prod_one_add _
              _ = ∑ S : Finset I, t ^ S.card := by
                  rw [Finset.powerset_univ]
                  refine Finset.sum_congr rfl fun S _ => by simp
          rw [hprod]
      _ ≤ (2 : ℝ) ^ (-(b : ℝ) / 20) := htail_bound
  have hle := abs_sub_le_iff.mp hdiff_abs
  rw [div_eq_mul_inv (1 - _), div_eq_mul_inv (1 + _)]
  constructor <;> linarith

private theorem projPMFCoords_projPMF' {n b : ℕ} (X : PMF (Fin n → BitString b))
    {I J : Finset (Fin n)} (hIJ : I ⊆ J) :
    projPMFCoords (projPMF X J) I hIJ = projPMF X I := by
  change (X.map J.restrict).map (fun x i => x ⟨i.1, hIJ i.2⟩) = X.map I.restrict
  rw [PMF.map_comp]; rfl

private theorem isDeltaDenseCoords_projPMF {n b : ℕ} {δ : ℝ} {F : Finset (Fin n)}
    {X : PMF (Fin n → BitString b)} (hX : IsDeltaDenseOn b δ F X) :
    IsDeltaDenseCoords b δ F (projPMF X F) := by
  rw [isDeltaDenseCoords_iff]
  intro I hIF
  rw [projPMFCoords_projPMF']
  exact isDeltaDenseOn_iff.mp hX I hIF

private theorem map_uniformOfFinset_toReal {α β : Type*} [DecidableEq β]
    (s : Finset α) (hs : s.Nonempty) (f : α → β) (c : β) :
    (((PMF.uniformOfFinset s hs).map f) c).toReal =
      (#(s.filter fun x => f x = c) : ℝ) / (s.card : ℝ) := by
  classical
  rw [← _root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]

private theorem bind_uniformOfFinset_toReal {α β : Type*} [Finite α]
    (s : Finset α) (hs : s.Nonempty) (k : α → PMF β) (c : β) :
    (((PMF.uniformOfFinset s hs).bind k) c).toReal =
      (∑ x ∈ s, (k x c).toReal) / (s.card : ℝ) := by
  classical
  cases nonempty_fintype α
  rw [Cslib.Probability.PMF.bind_apply_toReal]
  have hterm : ∀ x : α,
      ((PMF.uniformOfFinset s hs) x).toReal * (k x c).toReal =
        if x ∈ s then (s.card : ℝ)⁻¹ * (k x c).toReal else 0 := by
    intro x
    rw [Cslib.Probability.PMF.uniformOfFinset_apply]
    by_cases hx : x ∈ s <;> simp [hx]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.mul_sum, div_eq_mul_inv, mul_comm]

private theorem gadgetN_eq_iff_gadgetSub_of_fix {n b : ℕ} {ρ : Restriction n}
    {𝒳 𝒴 : Finset (Fin n → BitString b)}
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v)
    {z : Fin n → Bool} (hz : IsConsistent ρ z) {x y : Fin n → BitString b}
    (hx : x ∈ 𝒳) (hy : y ∈ 𝒴) :
    gadgetN n b x y = z ↔
      gadgetSub (freeCoords ρ) ((freeCoords ρ).restrict x) ((freeCoords ρ).restrict y) =
        (freeCoords ρ).restrict z := by
  constructor
  · intro h; funext i; exact congrFun h i.1
  · intro h; funext i
    by_cases hi : i ∈ freeCoords ρ
    · exact congrFun h ⟨i, hi⟩
    · have hfix_i : i ∈ fixCoords ρ := by rw [← compl_freeCoords ρ]; exact Finset.mem_compl.mpr hi
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (mem_fixCoords.mp hfix_i)
      rw [gadgetN_apply, ← innerProdGadget_apply, hfix x hx y hy i hfix_i v hv,
        (isConsistent_iff.mp hz) i v hv]

private theorem gadgetSub_proj_bind_toReal_of_fix {n b : ℕ} {ρ : Restriction n}
    {𝒳 𝒳' 𝒴 : Finset (Fin n → BitString b)} (h𝒳' : 𝒳'.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (hsub : 𝒳' ⊆ 𝒳)
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v)
    {z : Fin n → Bool} (hz : IsConsistent ρ z) :
    (((projPMF (PMF.uniformOfFinset 𝒳' h𝒳') (freeCoords ρ)).bind fun a =>
        (projPMF (PMF.uniformOfFinset 𝒴 h𝒴) (freeCoords ρ)).map fun b' =>
          gadgetSub (freeCoords ρ) a b') ((freeCoords ρ).restrict z)).toReal =
      (∑ x ∈ 𝒳', (#(𝒴.filter fun y => gadgetN n b x y = z) : ℝ) / (𝒴.card : ℝ)) /
        (𝒳'.card : ℝ) := by
  classical
  set F := freeCoords ρ
  have hcomp :
      ((projPMF (PMF.uniformOfFinset 𝒳' h𝒳') F).bind fun a =>
        (projPMF (PMF.uniformOfFinset 𝒴 h𝒴) F).map fun b' => gadgetSub F a b') =
      (PMF.uniformOfFinset 𝒳' h𝒳').bind fun x =>
        (PMF.uniformOfFinset 𝒴 h𝒴).map fun y => gadgetSub F (F.restrict x) (F.restrict y) := by
    rw [projPMF_bind]
    refine congrArg ((PMF.uniformOfFinset 𝒳' h𝒳').bind ·) (funext fun x => ?_)
    rw [projPMF_map]
  rw [hcomp, bind_uniformOfFinset_toReal]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_uniformOfFinset_toReal]
  have hfilt :
      (𝒴.filter fun y => gadgetSub F (F.restrict x) (F.restrict y) = F.restrict z) =
        𝒴.filter fun y => gadgetN n b x y = z := by
    ext y
    simp only [Finset.mem_filter]
    exact and_congr_right fun hy => (gadgetN_eq_iff_gadgetSub_of_fix hfix hz (hsub hx) hy).symm
  rw [hfilt]

private theorem uniform_preimage_nonempty_and_fst_dist_le_of_sum_dense {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    {𝒳 𝒴 : Finset (Fin n → BitString b)} (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    {ρ : Restriction n} {δX δY : ℝ} (hsum : 1.3 ≤ δX + δY)
    (hX : IsDeltaDenseOn b δX (freeCoords ρ) (PMF.uniformOfFinset 𝒳 h𝒳))
    (hY : IsDeltaDenseOn b δY (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v)
    {z : Fin n → Bool} (hz : IsConsistent ρ z) :
    ∃ hPre : (gadgetPreimage 𝒳 𝒴 z).Nonempty,
      dist ((PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre).map Prod.fst)
        (PMF.uniformOfFinset 𝒳 h𝒳) ≤ (2 : ℝ) ^ (-((0.01 : ℝ) * b)) := by
  classical
  set F := freeCoords ρ
  set η : ℝ := (2 : ℝ) ^ (-(b : ℝ) / 20)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hb_ge : (40000 : ℝ) ≤ b := by linarith
  have hη_lt_one : η < 1 := by
    have hneg : -(b : ℝ) / 20 < 0 := by linarith
    calc η = (2 : ℝ) ^ (-(b : ℝ) / 20) := rfl
      _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hneg
      _ = 1 := Real.rpow_zero 2
  have hη_pos : 0 < η := by positivity
  have hA : IsDeltaDenseCoords b δX F (projPMF (PMF.uniformOfFinset 𝒳 h𝒳) F) :=
    isDeltaDenseCoords_projPMF hX
  have hB : IsDeltaDenseCoords b δY F (projPMF (PMF.uniformOfFinset 𝒴 h𝒴) F) :=
    isDeltaDenseCoords_projPMF hY
  have h10 := isPointwiseCloseToUniform_iff.mp
    (gadgetSub_isPointwiseCloseToUniform_of_sum_dense hn hb F (by linarith) hA hB) (F.restrict z)
  have hcard_bool : (Fintype.card (F → Bool) : ℝ) = (2 : ℝ) ^ F.card := by simp [Fintype.card_pi]
  rw [hcard_bool] at h10
  let pz : (Fin n → BitString b) → ℝ := fun x =>
    (#(𝒴.filter fun y => gadgetN n b x y = z) : ℝ) / (𝒴.card : ℝ)
  have hV_eq := gadgetSub_proj_bind_toReal_of_fix h𝒳 h𝒴 Finset.Subset.rfl hfix hz
  have hcard_pre :
      ((gadgetPreimage 𝒳 𝒴 z).card : ℝ) =
        ∑ x ∈ 𝒳, (#(𝒴.filter fun y => gadgetN n b x y = z) : ℝ) := by
    exact_mod_cast card_gadgetPreimage 𝒳 𝒴 z
  have h𝒳_pos : (0 : ℝ) < 𝒳.card := by exact_mod_cast Finset.card_pos.mpr h𝒳
  have h𝒴_pos : (0 : ℝ) < 𝒴.card := by exact_mod_cast Finset.card_pos.mpr h𝒴
  have hp_avg :
      ((gadgetPreimage 𝒳 𝒴 z).card : ℝ) / ((𝒳.card : ℝ) * (𝒴.card : ℝ)) =
        (∑ x ∈ 𝒳, pz x) / (𝒳.card : ℝ) := by
    rw [hcard_pre]
    simp only [pz, ← Finset.sum_div]
    rw [div_div, mul_comm (𝒴.card : ℝ)]
  rw [hV_eq, ← hp_avg] at h10
  have hPre_pos : (0 : ℝ) < (gadgetPreimage 𝒳 𝒴 z).card := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ F.card := by positivity
    have hlow : 0 < (1 - η) / (2 : ℝ) ^ F.card := div_pos (by linarith) hpow_pos
    have hfrac_pos : 0 < ((gadgetPreimage 𝒳 𝒴 z).card : ℝ) / ((𝒳.card : ℝ) * (𝒴.card : ℝ)) :=
      lt_of_lt_of_le hlow h10.1
    exact (div_pos_iff_of_pos_right (mul_pos h𝒳_pos h𝒴_pos)).mp hfrac_pos
  have hPre : (gadgetPreimage 𝒳 𝒴 z).Nonempty := Finset.card_pos.mp (by exact_mod_cast hPre_pos)
  refine ⟨hPre, ?_⟩
  let Xminus : Finset (Fin n → BitString b) :=
    𝒳.filter fun x => pz x < (1 - η) / (2 : ℝ) ^ F.card
  have hXminus_small :
      (Xminus.card : ℝ) < (2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ)) * (𝒳.card : ℝ) := by
    by_contra hbig
    push Not at hbig
    have hXminus_pos : (0 : ℝ) < Xminus.card :=
      lt_of_lt_of_le (mul_pos (by positivity) h𝒳_pos) hbig
    have hXminus_ne : Xminus.Nonempty := Finset.card_pos.mp (by exact_mod_cast hXminus_pos)
    have hA_minus :
        IsDeltaDenseCoords b (δX - 0.1) F
          (projPMF (PMF.uniformOfFinset Xminus hXminus_ne) F) := by
      rw [isDeltaDenseCoords_iff_mass_le]
      intro I hIF α
      rw [projPMFCoords_projPMF', projPMF_uniformOfFinset_toReal]
      by_cases hI : I = ∅
      · subst hI
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
        exact div_le_one_of_le₀
          (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
      · have hI_ne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI
        have hI_ge_one : (1 : ℝ) ≤ I.card := by exact_mod_cast Finset.card_pos.mpr hI_ne
        have hb_nonneg : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        have hfilt_le :
            (#(Xminus.filter fun x => I.restrict x = α) : ℝ) ≤
              #(𝒳.filter fun x => I.restrict x = α) := by
          exact_mod_cast Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        have hX_mass := (isDeltaDenseOn_iff_mass_le.mp hX) I hIF α
        rw [projPMF_uniformOfFinset_toReal] at hX_mass
        have h1 :
            (#(Xminus.filter fun x => I.restrict x = α) : ℝ) / (Xminus.card : ℝ) ≤
              (#(𝒳.filter fun x => I.restrict x = α) : ℝ) /
                ((2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ)) * (𝒳.card : ℝ)) :=
          div_le_div₀ (by positivity) hfilt_le (mul_pos (by positivity) h𝒳_pos) hbig
        have h2 :
            (#(𝒳.filter fun x => I.restrict x = α) : ℝ) /
                ((2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ)) * (𝒳.card : ℝ)) =
              (2 : ℝ) ^ ((0.1 : ℝ) * (b : ℝ)) *
                ((#(𝒳.filter fun x => I.restrict x = α) : ℝ) / (𝒳.card : ℝ)) := by
          rw [show -(0.1 : ℝ) * (b : ℝ) =
            -((0.1 : ℝ) * (b : ℝ)) by ring, Real.rpow_neg (by norm_num)]
          field_simp
        have h3 :
            (2 : ℝ) ^ ((0.1 : ℝ) * (b : ℝ)) ≤
              (2 : ℝ) ^ ((0.1 : ℝ) * (b : ℝ) * (I.card : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        calc (#(Xminus.filter fun x => I.restrict x = α) : ℝ) / (Xminus.card : ℝ)
            ≤ (2 : ℝ) ^ ((0.1 : ℝ) * (b : ℝ)) *
                ((#(𝒳.filter fun x => I.restrict x = α) : ℝ) / (𝒳.card : ℝ)) := h1.trans_eq h2
          _ ≤ (2 : ℝ) ^ ((0.1 : ℝ) * (b : ℝ) * (I.card : ℝ)) *
                (2 : ℝ) ^ (-(δX * (b : ℝ) * (I.card : ℝ))) :=
              mul_le_mul h3 hX_mass (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (-((δX - 0.1) * (b : ℝ) * (I.card : ℝ))) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h10_minus := isPointwiseCloseToUniform_iff.mp
      (gadgetSub_isPointwiseCloseToUniform_of_sum_dense hn hb F (by linarith) hA_minus hB)
      (F.restrict z)
    rw [hcard_bool,
      gadgetSub_proj_bind_toReal_of_fix hXminus_ne h𝒴 (Finset.filter_subset _ _) hfix hz]
      at h10_minus
    have havg_lt :
        (∑ x ∈ Xminus, pz x) / (Xminus.card : ℝ) < (1 - η) / (2 : ℝ) ^ F.card := by
      rw [div_lt_iff₀ hXminus_pos]
      have hsum_lt : ∑ x ∈ Xminus, pz x < ∑ _x ∈ Xminus, (1 - η) / (2 : ℝ) ^ F.card :=
        Finset.sum_lt_sum_of_nonempty hXminus_ne fun x hx => (Finset.mem_filter.mp hx).2
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum_lt
    linarith [h10_minus.1]
  set U := PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre
  rw [dist_comm, Cslib.Probability.PMF.dist_eq_sum_filter_lt]
  have hsub_univ :
      (Finset.univ : Finset (Fin n → BitString b)).filter
          (fun x => ((U.map Prod.fst) x).toReal < ((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal) ⊆
        𝒳 := by
    intro x hx
    have hlt := (Finset.mem_filter.mp hx).2
    by_contra hx𝒳
    have hx0 : ((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal = 0 := by
      simp [Cslib.Probability.PMF.uniformOfFinset_apply, hx𝒳]
    rw [hx0] at hlt
    exact not_lt_of_ge ENNReal.toReal_nonneg hlt
  have hsum_le_𝒳 :
      ∑ x ∈ (Finset.univ : Finset (Fin n → BitString b)).filter
          (fun x => ((U.map Prod.fst) x).toReal < ((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal),
          (((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal - ((U.map Prod.fst) x).toReal) ≤
        ∑ _x ∈ Xminus, (1 : ℝ) / (𝒳.card : ℝ) +
          ∑ _x ∈ 𝒳 \ Xminus, (2 * η) / (𝒳.card : ℝ) := by
    have hterm_nonneg : ∀ x, x ∈ (Finset.univ.filter fun x =>
        ((U.map Prod.fst) x).toReal < ((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal) →
        0 ≤ ((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal - ((U.map Prod.fst) x).toReal :=
      fun _ hx => sub_nonneg.mpr (Finset.mem_filter.mp hx).2.le
    have hle1 :
        ∑ x ∈ Finset.univ.filter
            (fun x => ((U.map Prod.fst) x).toReal < ((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal),
            (((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal - ((U.map Prod.fst) x).toReal) ≤
          ∑ x ∈ 𝒳, max 0 (((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal - ((U.map Prod.fst) x).toReal) := by
      calc ∑ x ∈ Finset.univ.filter
              (fun x => ((U.map Prod.fst) x).toReal < ((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal),
              (((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal - ((U.map Prod.fst) x).toReal)
          = ∑ x ∈ Finset.univ.filter
              (fun x => ((U.map Prod.fst) x).toReal < ((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal),
              max 0 (((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal - ((U.map Prod.fst) x).toReal) :=
            Finset.sum_congr rfl fun x hx => (max_eq_right (hterm_nonneg x hx)).symm
        _ ≤ ∑ x ∈ 𝒳, max 0 (((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal - ((U.map Prod.fst) x).toReal) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_univ fun _ _ _ => le_max_left _ _
    have hsplit :
        ∑ x ∈ 𝒳, max 0 (((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal - ((U.map Prod.fst) x).toReal) =
          ∑ x ∈ Xminus, max 0 (((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal -
            ((U.map Prod.fst) x).toReal) +
            ∑ x ∈ 𝒳 \ Xminus,
              max 0 (((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal - ((U.map Prod.fst) x).toReal) := by
      rw [← Finset.sum_sdiff (Finset.filter_subset (fun x => pz x < (1 - η) / (2 : ℝ) ^ F.card) 𝒳),
        add_comm]
    rw [hsplit] at hle1
    refine hle1.trans (add_le_add ?_ ?_)
    · refine Finset.sum_le_sum fun x hx => ?_
      have hx𝒳 : x ∈ 𝒳 := Finset.filter_subset _ 𝒳 hx
      have hX_val : ((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal = 1 / (𝒳.card : ℝ) := by
        simp [Cslib.Probability.PMF.uniformOfFinset_apply, hx𝒳, one_div]
      rw [hX_val]
      exact max_le (by positivity) (sub_le_self _ ENNReal.toReal_nonneg)
    · refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨hx𝒳, hxnot⟩ := Finset.mem_sdiff.mp hx
      have hpz_ge : (1 - η) / (2 : ℝ) ^ F.card ≤ pz x := by
        by_contra hlt; push Not at hlt; exact hxnot (Finset.mem_filter.mpr ⟨hx𝒳, hlt⟩)
      have hX_val : ((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal = 1 / (𝒳.card : ℝ) := by
        simp [Cslib.Probability.PMF.uniformOfFinset_apply, hx𝒳, one_div]
      have hU_val : ((U.map Prod.fst) x).toReal =
          pz x * (𝒴.card : ℝ) / ((gadgetPreimage 𝒳 𝒴 z).card : ℝ) := by
        rw [map_uniformOfFinset_toReal]
        have hfib : ((gadgetPreimage 𝒳 𝒴 z).filter fun p => p.1 = x).card =
            (𝒴.filter fun y => gadgetN n b x y = z).card := by
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            obtain ⟨hp_pre, hpx⟩ := Finset.mem_filter.mp hp
            obtain ⟨hp_prod, hpg⟩ := Finset.mem_filter.mp hp_pre
            exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp_prod).2,
              by simpa [hpx] using hpg⟩
          · intro p₁ hp₁ p₂ hp₂ h12
            exact Prod.ext
              ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h12
          · intro y hy
            obtain ⟨hy𝒴, hyg⟩ := Finset.mem_filter.mp hy
            exact ⟨(x, y), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx𝒳, hy𝒴⟩, hyg⟩, rfl⟩, rfl⟩
        rw [hfib]; simp only [pz]; field_simp
      have hU_ge : (1 - η) / ((1 + η) * (𝒳.card : ℝ)) ≤ ((U.map Prod.fst) x).toReal := by
        rw [hU_val]
        have hpre_le : ((gadgetPreimage 𝒳 𝒴 z).card : ℝ) ≤
            (1 + η) / (2 : ℝ) ^ F.card * ((𝒳.card : ℝ) * (𝒴.card : ℝ)) :=
          (div_le_iff₀ (mul_pos h𝒳_pos h𝒴_pos)).mp h10.2
        have hnum : (1 - η) / (2 : ℝ) ^ F.card * (𝒴.card : ℝ) ≤ pz x * (𝒴.card : ℝ) :=
          mul_le_mul_of_nonneg_right hpz_ge h𝒴_pos.le
        calc (1 - η) / ((1 + η) * (𝒳.card : ℝ))
            = ((1 - η) / (2 : ℝ) ^ F.card * (𝒴.card : ℝ)) /
                ((1 + η) / (2 : ℝ) ^ F.card * ((𝒳.card : ℝ) * (𝒴.card : ℝ))) := by
              have hpow_ne : (2 : ℝ) ^ F.card ≠ 0 := by positivity
              field_simp
          _ ≤ (pz x * (𝒴.card : ℝ)) / ((gadgetPreimage 𝒳 𝒴 z).card : ℝ) :=
              div_le_div₀ (mul_nonneg (div_nonneg (by linarith) (by positivity)) h𝒴_pos.le)
                hnum hPre_pos hpre_le
      have hdiff_le : 1 / (𝒳.card : ℝ) - ((U.map Prod.fst) x).toReal ≤ (2 * η) / (𝒳.card : ℝ) := by
        have hsub : 1 / (𝒳.card : ℝ) - (1 - η) / ((1 + η) * (𝒳.card : ℝ)) =
            (2 * η / (1 + η)) / (𝒳.card : ℝ) := by field_simp; ring
        have h2η : (2 * η / (1 + η)) / (𝒳.card : ℝ) ≤ (2 * η) / (𝒳.card : ℝ) := by
          gcongr; exact div_le_self (by positivity) (by linarith)
        linarith
      rw [hX_val]; exact max_le (by positivity) hdiff_le
  have hsum_num_le :
      ∑ _x ∈ Xminus, (1 : ℝ) / (𝒳.card : ℝ) + ∑ _x ∈ 𝒳 \ Xminus, (2 * η) / (𝒳.card : ℝ) ≤
        (2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ)) + 2 * η := by
    have hs1 : ∑ _x ∈ Xminus, (1 : ℝ) / (𝒳.card : ℝ) ≤ (2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ h𝒳_pos]
      exact hXminus_small.le
    have hs2 : ∑ _x ∈ 𝒳 \ Xminus, (2 * η) / (𝒳.card : ℝ) ≤ 2 * η := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
      have hcard_le : ((𝒳 \ Xminus).card : ℝ) ≤ 𝒳.card := by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      calc ((𝒳 \ Xminus).card : ℝ) * (2 * η) / (𝒳.card : ℝ)
          ≤ (𝒳.card : ℝ) * (2 * η) / (𝒳.card : ℝ) := by gcongr
        _ = 2 * η := by field_simp
    linarith
  have hfinal_num :
      (2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ)) + 2 * η ≤ (2 : ℝ) ^ (-((0.01 : ℝ) * b)) := by
    have hpow_le : (2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ)) ≤ η :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3η : 3 * η ≤ (2 : ℝ) ^ (-((0.01 : ℝ) * b)) := by
      calc 3 * η ≤ (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ) / 20) := by
            have h34 : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num
            exact mul_le_mul_of_nonneg_right h34 hη_pos.le
        _ = (2 : ℝ) ^ (2 + -(b : ℝ) / 20) := by rw [← Real.rpow_add (by norm_num)]
        _ ≤ (2 : ℝ) ^ (-((0.01 : ℝ) * b)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  exact hsum_le_𝒳.trans (hsum_num_le.trans hfinal_num)

/-- Nonemptiness part of generalized Lemma 8 for asymmetric densities `δX + δY ≥ 1.3`. -/
theorem gadgetPreimage_nonempty_of_sum_dense {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (𝒳 𝒴 : Finset (Fin n → BitString b)) (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (ρ : Restriction n) {δX δY : ℝ} (hsum : 1.3 ≤ δX + δY)
    (hX : IsDeltaDenseOn b δX (freeCoords ρ) (PMF.uniformOfFinset 𝒳 h𝒳))
    (hY : IsDeltaDenseOn b δY (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v)
    (z : Fin n → Bool) (hz : IsConsistent ρ z) :
    (gadgetPreimage 𝒳 𝒴 z).Nonempty :=
  (uniform_preimage_nonempty_and_fst_dist_le_of_sum_dense
    hn hb h𝒳 h𝒴 hsum hX hY hfix hz).1

/-- Exponentially sharp generalized Lemma 8 (Uniform marginals lemma) for asymmetric densities
`δX + δY ≥ 1.3`, bounding marginal statistical distance by `2 ^ (-0.01 * b)`. -/
theorem uniformMarginals_dist_le_rpow_of_sum_dense {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (𝒳 𝒴 : Finset (Fin n → BitString b)) (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (ρ : Restriction n) {δX δY : ℝ} (hsum : 1.3 ≤ δX + δY)
    (hX : IsDeltaDenseOn b δX (freeCoords ρ) (PMF.uniformOfFinset 𝒳 h𝒳))
    (hY : IsDeltaDenseOn b δY (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v)
    (z : Fin n → Bool) (hz : IsConsistent ρ z)
    (hPre : (gadgetPreimage 𝒳 𝒴 z).Nonempty :=
      gadgetPreimage_nonempty_of_sum_dense hn hb 𝒳 𝒴 h𝒳 h𝒴 ρ hsum hX hY hfix z hz) :
    dist ((PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre).map Prod.fst)
        (PMF.uniformOfFinset 𝒳 h𝒳) ≤ (2 : ℝ) ^ (-((0.01 : ℝ) * b)) ∧
      dist ((PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre).map Prod.snd)
        (PMF.uniformOfFinset 𝒴 h𝒴) ≤ (2 : ℝ) ^ (-((0.01 : ℝ) * b)) := by
  classical
  have hfst := (uniform_preimage_nonempty_and_fst_dist_le_of_sum_dense
    hn hb h𝒳 h𝒴 hsum hX hY hfix hz).2
  have hfix_sym : ∀ y ∈ 𝒴, ∀ x ∈ 𝒳, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (y i) (x i) = v := by
    intro y hy x hx i hi v hv
    rw [innerProdGadget_apply, dotProduct_comm, ← innerProdGadget_apply]
    exact hfix x hx y hy i hi v hv
  obtain ⟨hPre', hsnd'⟩ := uniform_preimage_nonempty_and_fst_dist_le_of_sum_dense
    hn hb h𝒴 h𝒳 (by linarith) hY hX hfix_sym hz
  have hsnd_eq :
      (PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre).map Prod.snd =
        (PMF.uniformOfFinset (gadgetPreimage 𝒴 𝒳 z) hPre').map Prod.fst := by
    have hswap :
        (PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre).map Prod.swap =
          PMF.uniformOfFinset (gadgetPreimage 𝒴 𝒳 z) hPre' := by
      ext p
      rw [PMF.map_apply]
      have hcard_eq : (gadgetPreimage 𝒳 𝒴 z).card = (gadgetPreimage 𝒴 𝒳 z).card := by
        refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
        · intro q hq
          obtain ⟨hq_prod, hqg⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, ?_⟩
          rw [← hqg]; funext i; simp [gadgetN_apply, dotProduct_comm]
        · intro _ _ _ _ h12; exact Prod.swap_injective h12
        · intro q hq
          obtain ⟨hq_prod, hqg⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
          refine ⟨q.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, ?_⟩,
            Prod.swap_swap q⟩
          rw [← hqg]; funext i; simp [gadgetN_apply, dotProduct_comm]
      have hmem_iff : p.swap ∈ gadgetPreimage 𝒳 𝒴 z ↔ p ∈ gadgetPreimage 𝒴 𝒳 z := by
        simp only [mem_gadgetPreimage, Prod.fst_swap, Prod.snd_swap]
        have hdot : gadgetN n b p.2 p.1 = gadgetN n b p.1 p.2 := by
          funext i; simp [gadgetN_apply, dotProduct_comm]
        rw [hdot]; tauto
      rw [tsum_eq_single p.swap]
      · simp [Cslib.Probability.PMF.uniformOfFinset_apply, hcard_eq, hmem_iff]
      · intro q hq
        have hpq : p ≠ q.swap := fun h => hq (by rw [h, Prod.swap_swap])
        simp [hpq]
    calc (PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre).map Prod.snd
        = ((PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre).map Prod.swap).map Prod.fst := by
          rw [PMF.map_comp]; rfl
      _ = (PMF.uniformOfFinset (gadgetPreimage 𝒴 𝒳 z) hPre').map Prod.fst := by rw [hswap]
  exact ⟨hfst, hsnd_eq ▸ hsnd'⟩

/-- Generalized Lemma 8 (Uniform marginals lemma) for asymmetric densities `δX + δY ≥ 1.3`. -/
theorem uniformMarginals_dist_le_of_sum_dense {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (𝒳 𝒴 : Finset (Fin n → BitString b)) (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (ρ : Restriction n) {δX δY : ℝ} (hsum : 1.3 ≤ δX + δY)
    (hX : IsDeltaDenseOn b δX (freeCoords ρ) (PMF.uniformOfFinset 𝒳 h𝒳))
    (hY : IsDeltaDenseOn b δY (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v)
    (z : Fin n → Bool) (hz : IsConsistent ρ z)
    (hPre : (gadgetPreimage 𝒳 𝒴 z).Nonempty :=
      gadgetPreimage_nonempty_of_sum_dense hn hb 𝒳 𝒴 h𝒳 h𝒴 ρ hsum hX hY hfix z hz) :
    dist ((PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre).map Prod.fst)
        (PMF.uniformOfFinset 𝒳 h𝒳) ≤ 1 / (n : ℝ) ^ 3 ∧
      dist ((PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre).map Prod.snd)
        (PMF.uniformOfFinset 𝒴 h𝒴) ≤ 1 / (n : ℝ) ^ 3 := by
  have h := uniformMarginals_dist_le_rpow_of_sum_dense hn hb 𝒳 𝒴 h𝒳 h𝒴 ρ hsum hX hY hfix z hz hPre
  have hle : (2 : ℝ) ^ (-((0.01 : ℝ) * b)) ≤ 1 / (n : ℝ) ^ 3 := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
    have hn3 : (n : ℝ) ^ 3 = (2 : ℝ) ^ (3 * Real.logb 2 n) := by
      calc (n : ℝ) ^ 3 = ((2 : ℝ) ^ Real.logb 2 n) ^ (3 : ℕ) := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
        _ = (2 : ℝ) ^ (3 * Real.logb 2 n) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    rw [one_div, hn3, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact ⟨h.1.trans hle, h.2.trans hle⟩

/-! ### 2. Projected density-restoring partition -/

/-- A piece `(coords, assign, part)` of a projected density-restoring partition on `F ⊆ [n]`. -/
@[ext]
structure ProjDensityPiece (n b : ℕ) (F : Finset (Fin n)) where
  /-- Fixed coordinate subset `I_i ⊆ F`. -/
  coords : Finset (Fin n)
  /-- Assigned bit-string values `α_i` on `I_i`. -/
  assign : Fin n → BitString b
  /-- Underlying nonempty subset `𝒳^i ⊆ 𝒳`. -/
  part : Finset (Fin n → BitString b)

/-- Specification of a projected density-restoring partition of `𝒳` on `F ⊆ [n]`. -/
structure IsProjDensityPartition {n b : ℕ} (F : Finset (Fin n))
    (𝒳 : Finset (Fin n → BitString b)) (pieces : List (ProjDensityPiece n b F)) : Prop where
  part_nonempty : ∀ i : Fin pieces.length, (pieces[i]).part.Nonempty
  part_subset : ∀ i : Fin pieces.length, (pieces[i]).part ⊆ 𝒳
  pairwise_disjoint : pieces.Pairwise fun p q => Disjoint p.part q.part
  mem_iff : ∀ x, x ∈ 𝒳 ↔ ∃ i : Fin pieces.length, x ∈ (pieces[i]).part
  coords_subset : ∀ i : Fin pieces.length, (pieces[i]).coords ⊆ F
  fixed_on_coords : ∀ i : Fin pieces.length,
    ∀ x ∈ (pieces[i]).part, ∀ j ∈ (pieces[i]).coords, x j = (pieces[i]).assign j
  dense_sdiff : ∀ i : Fin pieces.length,
    IsDeltaDenseOn b 0.9 (F \ (pieces[i]).coords)
      (PMF.uniformOfFinset (pieces[i]).part (part_nonempty i))
  proj_minEntropy_ge : ∀ (h𝒳 : 𝒳.Nonempty) (i : Fin pieces.length),
    PMF.minEntropy (projPMF (PMF.uniformOfFinset 𝒳 h𝒳) F) -
        (0.9 : ℝ) * (b : ℝ) * ((pieces[i]).coords.card : ℝ) -
        Real.logb 2 (1 / ((∑ j : Fin pieces.length with i ≤ j,
          ((pieces[j]).part.card : ℝ)) / (𝒳.card : ℝ))) ≤
      PMF.minEntropy (projPMF (PMF.uniformOfFinset (pieces[i]).part (part_nonempty i)) F)
  empty_coords_last : ∀ i : Fin pieces.length,
    (pieces[i]).coords = ∅ → i.1 + 1 = pieces.length

private theorem isDeltaDenseOn_of_projPMF_isDeltaDenseCoords {n b : ℕ} {δ : ℝ}
    {J : Finset (Fin n)} {X : PMF (Fin n → BitString b)}
    (hX : IsDeltaDenseCoords b δ J (projPMF X J)) :
    IsDeltaDenseOn b δ J X := by
  rw [isDeltaDenseOn_iff]
  intro I hIJ
  rw [← projPMFCoords_projPMF' X hIJ]
  exact isDeltaDenseCoords_iff.mp hX I hIJ

private theorem projPMF_eq_map {n b : ℕ} (X : PMF (Fin n → BitString b)) (I : Finset (Fin n)) :
    projPMF X I = X.map I.restrict :=
  rfl

private theorem projPMF_uniformOfFinset_filter_part {n b : ℕ} (F : Finset (Fin n))
    (𝒳 : Finset (Fin n → BitString b)) (h𝒳 : 𝒳.Nonempty)
    (P_F : Finset (F → BitString b))
    (P : Finset (Fin n → BitString b))
    (hP_eq : P = 𝒳.filter fun x => (F.restrict x : F → BitString b) ∈ P_F)
    (hP : P.Nonempty)
    (hpos : ∃ y ∈ (P_F : Set (F → BitString b)),
      y ∈ (projPMF (PMF.uniformOfFinset 𝒳 h𝒳) F).support) :
    (projPMF (PMF.uniformOfFinset 𝒳 h𝒳) F).filter (P_F : Set (F → BitString b)) hpos =
      projPMF (PMF.uniformOfFinset P hP) F := by
  classical
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    Cslib.Probability.PMF.filter_apply_toReal]
  have hX_mass : (projPMF (PMF.uniformOfFinset 𝒳 h𝒳) F y).toReal =
      (#(𝒳.filter fun x => F.restrict x = y) : ℝ) / (𝒳.card : ℝ) :=
    projPMF_uniformOfFinset_toReal 𝒳 h𝒳 F y
  have hR_mass : (projPMF (PMF.uniformOfFinset P hP) F y).toReal =
      (#(P.filter fun x => F.restrict x = y) : ℝ) / (P.card : ℝ) :=
    projPMF_uniformOfFinset_toReal P hP F y
  have hden_eq : ((projPMF (PMF.uniformOfFinset 𝒳 h𝒳) F).toOuterMeasure
      (P_F : Set (F → BitString b))).toReal = (P.card : ℝ) / (𝒳.card : ℝ) := by
    rw [projPMF_eq_map, _root_.PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
    have hset : 𝒳.filter (· ∈ F.restrict ⁻¹' (P_F : Set (F → BitString b))) = P := by
      rw [hP_eq]; ext x; simp
    rw [hset]
  by_cases hy : y ∈ (P_F : Set (F → BitString b))
  · have hfilt : P.filter (fun x => F.restrict x = y) = 𝒳.filter (fun x => F.restrict x = y) := by
      ext x; simp only [hP_eq, Finset.mem_filter]
      exact ⟨fun ⟨⟨hx𝒳, _⟩, hxy⟩ => ⟨hx𝒳, hxy⟩, fun ⟨hx𝒳, hxy⟩ => ⟨⟨hx𝒳, hxy ▸ hy⟩, hxy⟩⟩
    have h𝒳_ne : (𝒳.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h𝒳).ne'
    simp only [hy, ↓reduceIte]
    rw [hX_mass, hden_eq, hR_mass, hfilt, div_div_div_cancel_right₀ h𝒳_ne]
  · have hfilt : P.filter (fun x => F.restrict x = y) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [hP_eq, Finset.mem_filter, Finset.mem_filter] at hx
      exact hy (hx.2 ▸ hx.1.2)
    simp only [hy, ↓reduceIte]
    rw [hR_mass, hfilt, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Every finite set `𝒳 ⊆ (Fin n → BitString b)` admits a projected density-restoring partition
on `F ⊆ [n]` controlling `H_∞(X_F)`. -/
theorem exists_projDensityPartition {n b : ℕ} (F : Finset (Fin n))
    (𝒳 : Finset (Fin n → BitString b)) :
    ∃ pieces : List (ProjDensityPiece n b F), IsProjDensityPartition F 𝒳 pieces := by
  classical
  by_cases h𝒳 : 𝒳.Nonempty
  · let X : PMF (F → BitString b) := projPMF (PMF.uniformOfFinset 𝒳 h𝒳) F
    let 𝒳_F : Finset (F → BitString b) := 𝒳.image F.restrict
    have hsupp : ∀ y, y ∈ 𝒳_F ↔ y ∈ X.support := by
      intro y
      change y ∈ 𝒳.image F.restrict ↔ y ∈ ((PMF.uniformOfFinset 𝒳 h𝒳).map F.restrict).support
      rw [PMF.support_map, Set.mem_image]
      simp only [Finset.mem_image, Cslib.Probability.PMF.mem_support_uniformOfFinset_iff]
    obtain ⟨L, hL⟩ := lem_12_densityRestoringPartition F X 𝒳_F hsupp
    let pullPiece : PaperLib.CommunicationComplexity.DensityPiece F (BitString b) →
        ProjDensityPiece n b F := fun p =>
      { coords := p.coords.map ⟨Subtype.val, Subtype.val_injective⟩
        assign := fun j => if hj : j ∈ F then p.assign ⟨j, hj⟩ else fun _ => false
        part := 𝒳.filter fun x => F.restrict x ∈ p.part }
    let pieces := L.map pullPiece
    have hlen : pieces.length = L.length := List.length_map pullPiece
    have hget : ∀ i : Fin pieces.length,
        pieces[i] = pullPiece (L[i.1]'(hlen ▸ i.2)) := fun i => List.getElem_map _
    have hne : ∀ i : Fin pieces.length, (pieces[i]).part.Nonempty := by
      intro i
      let iL : Fin L.length := ⟨i.1, hlen ▸ i.2⟩
      obtain ⟨y, hy⟩ := hL.part_nonempty iL
      obtain ⟨x, hx𝒳, hxy⟩ := Finset.mem_image.mp (hL.part_subset iL hy)
      refine ⟨x, ?_⟩
      rw [hget i]
      exact Finset.mem_filter.mpr ⟨hx𝒳, hxy.symm ▸ hy⟩
    have hsub : ∀ i : Fin pieces.length, (pieces[i]).part ⊆ 𝒳 := by
      intro i; rw [hget i]; exact Finset.filter_subset _ _
    have hpw : pieces.Pairwise fun p q => Disjoint p.part q.part := by
      refine hL.pairwise_disjoint.map pullPiece fun p q hpq => ?_
      rw [Finset.disjoint_left]
      intro x hxp hxq
      exact Finset.disjoint_left.mp hpq (Finset.mem_filter.mp hxp).2 (Finset.mem_filter.mp hxq).2
    have hmem : ∀ x, x ∈ 𝒳 ↔ ∃ i : Fin pieces.length, x ∈ (pieces[i]).part := by
      intro x
      constructor
      · intro hx𝒳
        obtain ⟨iL, hiL⟩ := hL.cover (F.restrict x) (Finset.mem_image_of_mem F.restrict hx𝒳)
        refine ⟨⟨iL.1, hlen.symm ▸ iL.2⟩, ?_⟩
        rw [hget ⟨iL.1, hlen.symm ▸ iL.2⟩]
        exact Finset.mem_filter.mpr ⟨hx𝒳, hiL⟩
      · rintro ⟨i, hi⟩; exact hsub i hi
    have hcoords : ∀ i : Fin pieces.length, (pieces[i]).coords ⊆ F := by
      intro i j hj
      rw [hget i] at hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
      exact k.2
    have hfixed : ∀ i : Fin pieces.length,
        ∀ x ∈ (pieces[i]).part, ∀ j ∈ (pieces[i]).coords, x j = (pieces[i]).assign j := by
      intro i x hx j hj
      let iL : Fin L.length := ⟨i.1, hlen ▸ i.2⟩
      rw [hget i] at hx hj ⊢
      obtain ⟨_, hfx⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, hk, hkj⟩ := Finset.mem_map.mp hj
      have hjF : j ∈ F := hkj ▸ k.2
      have hk_eq : k = (⟨j, hjF⟩ : F) := Subtype.ext (by exact hkj)
      have heq := hL.fixed_on_coords iL (F.restrict x) hfx ⟨j, hjF⟩ (hk_eq ▸ hk)
      simpa [pullPiece, hjF] using heq
    have hXi_eq : ∀ (i : Fin pieces.length),
        let iL : Fin L.length := ⟨i.1, hlen ▸ i.2⟩
        let hpos_i : ∃ y ∈ ((L[iL]).part : Set (F → BitString b)), y ∈ X.support :=
          let ⟨y, hy⟩ := hL.part_nonempty iL
          ⟨y, hy, (hsupp y).mp (hL.part_subset iL hy)⟩
        X.filter ((L[iL]).part : Set (F → BitString b)) hpos_i =
          projPMF (PMF.uniformOfFinset (pieces[i]).part (hne i)) F := by
      intro i iL hpos_i
      exact projPMF_uniformOfFinset_filter_part F 𝒳 h𝒳 (L[iL]).part (pieces[i]).part
        (by rw [hget i]; rfl) (hne i) hpos_i
    refine ⟨pieces, hne, hsub, hpw, hmem, hcoords, hfixed, ?_, ?_, ?_⟩
    · intro i
      let iL : Fin L.length := ⟨i.1, hlen ▸ i.2⟩
      have hd := hL.dense_rest iL
      dsimp only at hd
      rw [hXi_eq i, projPMFCoords_projPMF'] at hd
      have hI_eq : (pieces[i]).coords =
          (L[iL]).coords.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        rw [hget i]; rfl
      rw [hI_eq]
      exact isDeltaDenseOn_of_projPMF_isDeltaDenseCoords hd
    · intro _ i
      let iL : Fin L.length := ⟨i.1, hlen ▸ i.2⟩
      have hm := hL.minEntropy_ge iL
      dsimp only at hm
      rw [hXi_eq i] at hm
      have hcard_eq : (pieces[i]).coords.card = (L[iL]).coords.card := by
        rw [hget i]; exact Finset.card_map _
      have htail_eq :
          (X.toOuterMeasure {y | ∃ j : Fin L.length, iL ≤ j ∧ y ∈ (L[j]).part}).toReal =
            (∑ j : Fin pieces.length with i ≤ j, ((pieces[j]).part.card : ℝ)) / (𝒳.card : ℝ) := by
        have hbi : 𝒳.filter
            (fun x => ∃ j : Fin L.length, iL ≤ j ∧
              (F.restrict x : F → BitString b) ∈ (L[j]).part) =
            (Finset.univ.filter fun j : Fin pieces.length => i ≤ j).biUnion
              fun j => (pieces[j]).part := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hx𝒳, jL, hij, hfx⟩
            refine ⟨⟨jL.1, hlen.symm ▸ jL.2⟩, hij, ?_⟩
            rw [hget ⟨jL.1, hlen.symm ▸ jL.2⟩]
            exact Finset.mem_filter.mpr ⟨hx𝒳, hfx⟩
          · rintro ⟨j, hij, hxj⟩
            refine ⟨hsub j hxj, ⟨j.1, hlen ▸ j.2⟩, hij, ?_⟩
            rw [hget j] at hxj
            exact (Finset.mem_filter.mp hxj).2
        have hdisj : Set.PairwiseDisjoint
            (↑(Finset.univ.filter fun j : Fin pieces.length => i ≤ j) : Set (Fin pieces.length))
            (fun j : Fin pieces.length => (pieces[j]).part) := by
          intro j₁ _ j₂ _ hij
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hpw j₁.1 j₂.1 j₁.2 j₂.2 hlt
          · exact (List.pairwise_iff_getElem.mp hpw j₂.1 j₁.1 j₂.2 j₁.2 hgt).symm
        dsimp only [X]
        rw [projPMF_eq_map, _root_.PMF.toOuterMeasure_map_apply,
          Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
        have hfilt_eq :
            𝒳.filter (· ∈ F.restrict ⁻¹' {y | ∃ j : Fin L.length, iL ≤ j ∧
              (y : F → BitString b) ∈ (L[j]).part}) =
              (Finset.univ.filter fun j : Fin pieces.length => i ≤ j).biUnion
                fun j => (pieces[j]).part := by
          rw [← hbi]; ext x; simp
        rw [hfilt_eq, Finset.card_biUnion hdisj, Nat.cast_sum]
      rw [← hcard_eq, htail_eq] at hm
      exact hm
    · intro i hi
      rw [hget i] at hi
      have h0 : (L[i.1]'(hlen ▸ i.2)).coords = ∅ := by
        have := congrArg Finset.card hi
        simpa [pullPiece, Finset.card_map, Finset.card_eq_zero] using this
      simpa [hlen] using hL.empty_coords_last ⟨i.1, hlen ▸ i.2⟩ h0
  · have h𝒳0 : 𝒳 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h𝒳
    subst h𝒳0
    exact ⟨[], fun i => i.elim0, fun i => i.elim0, List.Pairwise.nil,
      fun x => ⟨fun hx => absurd hx (Finset.notMem_empty x), fun ⟨i, _⟩ => i.elim0⟩,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun h => absurd h Finset.not_nonempty_empty, fun i => i.elim0⟩

/-! ### 3. Finite-PMF maximal coupling -/

/-- Maximal coupling of two distributions `p, q` on a finite type: there exists a joint
distribution `γ` with marginals `p` and `q` such that `Pr[X ≠ Y] = dist p q`. -/
theorem exists_maximal_coupling {α : Type*} [Fintype α] (p q : PMF α) :
    ∃ γ : PMF (α × α), γ.map Prod.fst = p ∧ γ.map Prod.snd = q ∧
      (γ.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal = dist p q := by
  classical
  by_cases hd0 : dist p q = 0
  · have hpq : p = q := dist_eq_zero.mp hd0
    refine ⟨p.map (fun a => (a, a)), ?_, ?_, ?_⟩
    · rw [PMF.map_comp]; exact PMF.map_id p
    · rw [PMF.map_comp, ← hpq]; exact PMF.map_id p
    · rw [_root_.PMF.toOuterMeasure_map_apply, hd0]
      have hset : (fun a : α => (a, a)) ⁻¹' {ab : α × α | ab.1 ≠ ab.2} = ∅ := by
        ext a; simp
      rw [hset, MeasureTheory.measure_empty, ENNReal.toReal_zero]
  · set d : ℝ := dist p q
    have hd_pos : 0 < d := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    let posDiff : α → ℝ := fun a => max ((p a).toReal - (q a).toReal) 0
    let negDiff : α → ℝ := fun b => max ((q b).toReal - (p b).toReal) 0
    let w : α × α → ℝ := fun ab =>
      (if ab.1 = ab.2 then min (p ab.1).toReal (q ab.1).toReal else 0) +
        posDiff ab.1 * negDiff ab.2 / d
    have hw_nonneg : ∀ ab : α × α, 0 ≤ w ab := fun ab => by
      dsimp only [w, posDiff, negDiff]
      have h1 : 0 ≤ if ab.1 = ab.2 then min (p ab.1).toReal (q ab.1).toReal else 0 := by
        split_ifs <;> positivity
      exact add_nonneg h1 (div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hd_pos.le)
    have hmin_sum : ∑ a : α, min (p a).toReal (q a).toReal = 1 - d :=
      Cslib.Probability.PMF.sum_min_toReal p q
    have hsub_min (u v : ℝ) : u - min u v = max (u - v) 0 := by
      rcases le_total u v with h | h
      · simp [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      · simp [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    have hpos_sum : ∑ a : α, posDiff a = d := by
      have h1 : ∑ a : α, posDiff a = ∑ a : α, ((p a).toReal - min (p a).toReal (q a).toReal) :=
        Finset.sum_congr rfl fun a _ => (hsub_min _ _).symm
      rw [h1, Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal, hmin_sum]; ring
    have hneg_sum : ∑ b : α, negDiff b = d := by
      have h1 : ∑ b : α, negDiff b = ∑ b : α, ((q b).toReal - min (p b).toReal (q b).toReal) :=
        Finset.sum_congr rfl fun b _ => by rw [min_comm]; exact (hsub_min _ _).symm
      rw [h1, Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal, hmin_sum]; ring
    have hfst_sum (a : α) : ∑ b : α, w (a, b) = (p a).toReal := by
      simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_div, ← Finset.mul_sum, hneg_sum, mul_div_cancel_right₀ _ hd_pos.ne']
      simp only [posDiff, ← hsub_min]
      ring
    have hsnd_sum (b : α) : ∑ a : α, w (a, b) = (q b).toReal := by
      simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_div, ← Finset.sum_mul, hpos_sum, mul_comm d _,
        mul_div_cancel_right₀ _ hd_pos.ne']
      simp only [negDiff, ← hsub_min, min_comm (p b).toReal]
      ring
    have htot : ∑ ab : α × α, w ab = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [hfst_sum]
      exact Cslib.Probability.PMF.sum_toReal p
    have htot_enn : ∑ ab : α × α, ENNReal.ofReal (w ab) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ab _ => hw_nonneg ab), htot, ENNReal.ofReal_one]
    let γ : PMF (α × α) := PMF.ofFintype (fun ab => ENNReal.ofReal (w ab)) htot_enn
    have hγ_toReal (ab : α × α) : (γ ab).toReal = w ab := ENNReal.toReal_ofReal (hw_nonneg ab)
    refine ⟨γ, ?_, ?_, ?_⟩
    · ext a
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        Cslib.Probability.PMF.map_apply_toReal, Fintype.sum_prod_type]
      have hrow (a' : α) :
          (∑ b : α, if a = a' then (γ (a', b)).toReal else 0) =
            if a = a' then (p a').toReal else 0 := by
        by_cases ha : a = a'
        · simp [ha, hγ_toReal, hfst_sum]
        · simp [ha]
      simp_rw [hrow]
      simp
    · ext b
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        Cslib.Probability.PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_comm]
      have hcol (b' : α) :
          (∑ a : α, if b = b' then (γ (a, b')).toReal else 0) =
            if b = b' then (q b').toReal else 0 := by
        by_cases hb : b = b'
        · simp [hb, hγ_toReal, hsnd_sum]
        · simp [hb]
      simp_rw [hcol]
      simp
    · have hcompl :
          (γ.toOuterMeasure {ab : α × α | ab.1 ≠ ab.2}).toReal +
            (γ.toOuterMeasure {ab : α × α | ab.1 ≠ ab.2}ᶜ).toReal = 1 :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl γ _
      have hdiag :
          (γ.toOuterMeasure {ab : α × α | ab.1 ≠ ab.2}ᶜ).toReal = 1 - d := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
        have hdiag_sum :
            (∑ a : α, ∑ b : α, if (a, b) ∈ {ab : α × α | ab.1 ≠ ab.2}ᶜ then
                (γ (a, b)).toReal else 0) =
              ∑ a : α, min (p a).toReal (q a).toReal := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hmem (b : α) : ((a, b) ∈ {ab : α × α | ab.1 ≠ ab.2}ᶜ) ↔ a = b := by simp
          simp_rw [hmem, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hγ_toReal]
          dsimp only [w, posDiff, negDiff]
          have h0 : max ((p a).toReal - (q a).toReal) 0 *
              max ((q a).toReal - (p a).toReal) 0 = 0 := by
            rcases le_total (p a).toReal (q a).toReal with h | h
            · simp [max_eq_right (sub_nonpos.mpr h)]
            · simp [max_eq_right (sub_nonpos.mpr h)]
          simp [h0]
        convert hdiag_sum.trans hmin_sum
      linarith

/-! ### 4. Decision tree truncation and `PMF → StdSimplex` -/

/-- Truncate a decision tree outputting `Option O` at depth `d`, replacing `none` leaves and
cut-off internal nodes with default value `o₀`. -/
@[expose] def truncateTree {ι O : Type*} :
    ℕ → DecisionTree ι (Option O) → O → DecisionTree ι O
  | _, .leaf opt, o₀ => .leaf (opt.getD o₀)
  | 0, .node _ _ _, o₀ => .leaf o₀
  | d + 1, .node i t₀ t₁, o₀ =>
      .node i (truncateTree d t₀ o₀) (truncateTree d t₁ o₀)

/-- Truncating at depth `d` yields a tree of depth at most `d`. -/
theorem depth_truncateTree_le {ι O : Type*} (d : ℕ) (t : DecisionTree ι (Option O)) (o₀ : O) :
    (truncateTree d t o₀).depth ≤ d := by
  induction d generalizing t with
  | zero => cases t <;> simp [truncateTree]
  | succ d ih =>
    cases t with
    | leaf opt => simp [truncateTree]
    | node i t₀ t₁ =>
      simp only [truncateTree, DecisionTree.depth_node]
      exact Nat.add_le_add_right (max_le (ih t₀) (ih t₁)) 1

/-- If `t` makes at most `d` queries on `z`, then `truncateTree d t o₀` evaluates to
`(t.eval z).getD o₀`. -/
theorem eval_truncateTree_of_cost_le {ι O : Type*} {d : ℕ} {t : DecisionTree ι (Option O)}
    {o₀ : O} {z : ι → Bool} (h : t.cost z ≤ d) :
    (truncateTree d t o₀).eval z = (t.eval z).getD o₀ := by
  induction t generalizing d with
  | leaf opt => simp [truncateTree]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases d with
    | zero => simp [DecisionTree.cost] at h
    | succ d =>
      cases hz : z i
      · simp only [DecisionTree.cost_node, hz, Bool.cond_false] at h
        simp only [truncateTree, DecisionTree.eval_node, hz, Bool.cond_false]
        exact ih₀ (by omega)
      · simp only [DecisionTree.cost_node, hz, Bool.cond_true] at h
        simp only [truncateTree, DecisionTree.eval_node, hz, Bool.cond_true]
        exact ih₁ (by omega)

/-- Convert a finitely supported `PMF α` into a `Convexity.StdSimplex ℝ α`. -/
@[expose] noncomputable def pmfToStdSimplex {α : Type*} (μ : PMF α) (hfin : μ.support.Finite) :
    Convexity.StdSimplex ℝ α where
  weights := Finsupp.onFinset hfin.toFinset (fun a => (μ a).toReal) fun a ha => by
    rw [Set.Finite.mem_toFinset, PMF.mem_support_iff]
    intro h0
    apply ha
    simp [h0]
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ => rfl)]
    have hsum_enn : ∑ a ∈ hfin.toFinset, μ a = 1 := by
      rw [← μ.tsum_coe]
      exact (tsum_eq_sum fun a ha => by
        rw [Set.Finite.mem_toFinset] at ha
        exact (PMF.apply_eq_zero_iff μ a).mpr ha).symm
    have htoReal := congrArg ENNReal.toReal hsum_enn
    rwa [ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top μ a), ENNReal.toReal_one] at htoReal

/-- The weight of `a` in `pmfToStdSimplex μ hfin` is `(μ a).toReal`. -/
@[simp] theorem pmfToStdSimplex_weights_apply {α : Type*} (μ : PMF α)
    (hfin : μ.support.Finite) (a : α) :
    (pmfToStdSimplex μ hfin).weights a = (μ a).toReal :=
  rfl

/-- The support of `pmfToStdSimplex μ hfin` is `hfin.toFinset`. -/
@[simp] theorem pmfToStdSimplex_support {α : Type*} (μ : PMF α) (hfin : μ.support.Finite) :
    (pmfToStdSimplex μ hfin).weights.support = hfin.toFinset := by
  ext a
  simp only [Finsupp.mem_support_iff, pmfToStdSimplex_weights_apply, ne_eq,
    ENNReal.toReal_eq_zero_iff, PMF.apply_ne_top, or_false, Set.Finite.mem_toFinset,
    PMF.mem_support_iff]

/-- The error probability of `P` under `pmfToStdSimplex μ hfin` equals the probability of
`{a | ¬ P a}` under `μ`. -/
theorem pmfToStdSimplex_errorProb {α : Type*} (μ : PMF α) (hfin : μ.support.Finite)
    (P : α → Prop) :
    Convexity.StdSimplex.errorProb P (pmfToStdSimplex μ hfin) =
      (μ.toOuterMeasure {a | ¬ P a}).toReal := by
  classical
  rw [Convexity.StdSimplex.errorProb_eq_sum, Finsupp.sum_of_support_subset _
    (by rw [pmfToStdSimplex_support]) _ (fun _ _ => by simp)]
  simp only [pmfToStdSimplex_weights_apply]
  have htsum :
      μ.toOuterMeasure {a | ¬ P a} =
        ∑ a ∈ hfin.toFinset, if P a then (0 : ENNReal) else μ a := by
    rw [PMF.toOuterMeasure_apply]
    have hcongr :
        (∑' a, Set.indicator {a | ¬ P a} μ a) =
          ∑' a, if P a then (0 : ENNReal) else μ a := by
      refine tsum_congr fun a => ?_
      by_cases hPa : P a <;> simp [hPa]
    rw [hcongr]
    exact tsum_eq_sum fun a ha => by
      rw [Set.Finite.mem_toFinset] at ha
      have h0 : μ a = 0 := (PMF.apply_eq_zero_iff μ a).mpr ha
      by_cases hPa : P a <;> simp [hPa, h0]
  rw [htsum, ENNReal.toReal_sum fun a _ => by split_ifs <;> simp [PMF.apply_ne_top]]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hPa : P a <;> simp [hPa]

end Papers.lipics_icalp_2019_35

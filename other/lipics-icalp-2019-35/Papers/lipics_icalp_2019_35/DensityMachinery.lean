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
public import CslibFrontier.Probability.StatisticalDistance
public import PaperLib.Computability.CommunicationComplexity.DensityRestoringPartition

import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density Machinery for Inner-Product Query-to-Communication Lifting

This module proves the pseudorandomness and density-restoration machinery from Section 2 of
Chattopadhyay, Filmus, Koroth, Meir, and Pitassi, *Query-To-Communication Lifting for BPP Using
Inner Product* (ICALP 2019):

1. `lem_10_gadgetSub_isPointwiseCloseToUniform` (Lemma 10): if `A` and `B` are `0.6`-dense on
   `I`, then `g^I(A, B)` is `2^(-b/20)`-pointwise close to uniform.
2. `lem_8_gadgetPreimage_nonempty` and `lem_8_uniformMarginals_dist_le` (Lemma 8): for
   `ρ`-structured flat sources `X, Y` and `z` consistent with `ρ`, the uniform distribution over
   `G⁻¹(z) ∩ (𝒳 × 𝒴)` is nonempty and has marginals `1 / n³`-close to `X` and `Y`.
3. `prop_11_cond_isDeltaDense_of_maximal` (Proposition 11): conditioning on a heavy assignment of an
   inclusion-maximal non-dense subset yields a `δ`-dense distribution on the remaining coordinates.
4. `IsDensityRestoringPartition` and `lem_12_densityRestoringPartition` (Lemma 12): existence of a
   density-restoring partition for an arbitrary distribution over `({0,1}^b)^J`.
-/

public section

namespace Papers.lipics_icalp_2019_35

open Cslib Cslib.BitString Cslib.Probability
open scoped BigOperators Cslib.Probability.PMF Finset

private theorem projPMF_eq_map {n b : ℕ} (X : PMF (Fin n → BitString b)) (I : Finset (Fin n)) :
    projPMF X I = X.map I.restrict := rfl

private theorem projPMFCoords_projPMF {n b : ℕ} (X : PMF (Fin n → BitString b))
    {I J : Finset (Fin n)} (hIJ : I ⊆ J) :
    projPMFCoords (projPMF X J) I hIJ = projPMF X I := by
  change (X.map J.restrict).map (fun x i => x ⟨i.1, hIJ i.2⟩) = X.map I.restrict
  rw [PMF.map_comp]
  rfl

private theorem gadgetPreimage_eq_filter {n b : ℕ}
    (X Y : Finset (Fin n → BitString b)) (z : Fin n → Bool) :
    gadgetPreimage X Y z = (X ×ˢ Y).filter (fun p => gadgetN n b p.1 p.2 = z) := rfl

/-! ### Lemma 10: Pointwise uniformity of the multi-block inner-product gadget -/

private theorem one_add_rpow_sub_one_le {t : ℝ} (ht0 : 0 ≤ t) {k : ℕ}
    (hkt : (k : ℝ) * t ≤ 1 / 2) : (1 + t) ^ k - 1 ≤ 2 * (k : ℝ) * t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkt' : (k : ℝ) * t ≤ 1 / 2 := by
      have : (k : ℝ) * t ≤ ((k + 1 : ℕ) : ℝ) * t := by
        gcongr; exact Nat.le_add_right k 1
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

private theorem abs_sum_signVal_dotProduct_le {n b : ℕ} {I : Finset (Fin n)}
    {A B : PMF (I → BitString b)} (hA : IsDeltaDenseCoords b 0.6 I A)
    (hB : IsDeltaDenseCoords b 0.6 I B) (S : Finset I) :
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
      left_inv := fun i => Subtype.ext (Subtype.ext rfl)
      right_inv := fun j => Subtype.ext rfl }
  let e : (S × Fin b → Bool) ≃ (S₀ → BitString b) :=
    { toFun := fun f j k => f (eIdx.symm j, k)
      invFun := fun g p => g (eIdx p.1) p.2
      left_inv := fun f => funext fun ⟨i, k⟩ => by simp
      right_inv := fun g => funext fun j => funext fun k => by simp }
  let fA : (S × Fin b → Bool) → ℝ := fun u => (projPMFCoords A S₀ hS₀I (e u)).toReal
  let fB : (S × Fin b → Bool) → ℝ := fun v => (projPMFCoords B S₀ hS₀I (e v)).toReal
  have hfA_sum : ∑ u : S × Fin b → Bool, fA u = 1 := by
    rw [Equiv.sum_comp e (fun g => (projPMFCoords A S₀ hS₀I g).toReal)]
    exact Cslib.Probability.PMF.sum_toReal _
  have hfB_sum : ∑ v : S × Fin b → Bool, fB v = 1 := by
    rw [Equiv.sum_comp e (fun g => (projPMFCoords B S₀ hS₀I g).toReal)]
    exact Cslib.Probability.PMF.sum_toReal _
  have hfA_le : ∀ u, fA u ≤ (2 : ℝ) ^ (-(0.6 * (b : ℝ) * (S.card : ℝ))) := by
    intro u
    simpa [fA, hS₀card] using isDeltaDenseCoords_iff_mass_le.mp hA S₀ hS₀I (e u)
  have hfB_le : ∀ v, fB v ≤ (2 : ℝ) ^ (-(0.6 * (b : ℝ) * (S.card : ℝ))) := by
    intro v
    simpa [fB, hS₀card] using isDeltaDenseCoords_iff_mass_le.mp hB S₀ hS₀I (e v)
  have hfA_sq : ∑ u : S × Fin b → Bool, fA u ^ 2 ≤ (2 : ℝ) ^ (-(0.6 * (b : ℝ) * (S.card : ℝ))) := by
    calc ∑ u, fA u ^ 2 = ∑ u, fA u * fA u := Finset.sum_congr rfl fun _ _ => sq _
      _ ≤ ∑ u, fA u * (2 : ℝ) ^ (-(0.6 * (b : ℝ) * (S.card : ℝ))) := by
          refine Finset.sum_le_sum fun u _ => ?_
          exact mul_le_mul_of_nonneg_left (hfA_le u) ENNReal.toReal_nonneg
      _ = (2 : ℝ) ^ (-(0.6 * (b : ℝ) * (S.card : ℝ))) := by
          rw [← Finset.sum_mul, hfA_sum, one_mul]
  have hfB_sq : ∑ v : S × Fin b → Bool, fB v ^ 2 ≤ (2 : ℝ) ^ (-(0.6 * (b : ℝ) * (S.card : ℝ))) := by
    calc ∑ v, fB v ^ 2 = ∑ v, fB v * fB v := Finset.sum_congr rfl fun _ _ => sq _
      _ ≤ ∑ v, fB v * (2 : ℝ) ^ (-(0.6 * (b : ℝ) * (S.card : ℝ))) := by
          refine Finset.sum_le_sum fun v _ => ?_
          exact mul_le_mul_of_nonneg_left (hfB_le v) ENNReal.toReal_nonneg
      _ = (2 : ℝ) ^ (-(0.6 * (b : ℝ) * (S.card : ℝ))) := by
          rw [← Finset.sum_mul, hfB_sum, one_mul]
  let proj : (I → BitString b) → (S × Fin b → Bool) := fun a p => a p.1 p.2
  have hproj_eq (a : I → BitString b) :
      e (proj a) = fun j : S₀ => a ⟨j.1, hS₀I j.2⟩ := by
    funext j k
    simp [e, proj, eIdx]
  have hfA_fiber (u : S × Fin b → Bool) :
      fA u = ∑ a : I → BitString b with proj a = u, (A a).toReal := by
    rw [show fA u = (projPMFCoords A S₀ hS₀I (e u)).toReal from rfl]
    rw [projPMFCoords_apply_toReal, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    have heq : ((fun i : S₀ => a ⟨i.1, hS₀I i.2⟩) = e u) ↔ (proj a = u) := by
      rw [← hproj_eq a]
      exact e.injective.eq_iff
    simp [heq]
  have hfB_fiber (v : S × Fin b → Bool) :
      fB v = ∑ b' : I → BitString b with proj b' = v, (B b').toReal := by
    rw [show fB v = (projPMFCoords B S₀ hS₀I (e v)).toReal from rfl]
    rw [projPMFCoords_apply_toReal, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun b' _ => ?_
    have heq : ((fun i : S₀ => b' ⟨i.1, hS₀I i.2⟩) = e v) ↔ (proj b' = v) := by
      rw [← hproj_eq b']
      exact e.injective.eq_iff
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
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  have hbound_sq :
      (∑ u : S × Fin b → Bool, ∑ v : S × Fin b → Bool, fA u * fB v * signVal (u ⬝ᵥ v)) ^ 2 ≤
        ((2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ) * (S.card : ℝ))) ^ 2 := by
    calc (∑ u, ∑ v, fA u * fB v * signVal (u ⬝ᵥ v)) ^ 2
        ≤ (2 : ℝ) ^ (b * S.card) * (∑ u, fA u ^ 2) * ∑ v, fB v ^ 2 := hlin
      _ ≤ (2 : ℝ) ^ ((b : ℝ) * (S.card : ℝ)) *
            (2 : ℝ) ^ (-(0.6 * (b : ℝ) * (S.card : ℝ))) *
            (2 : ℝ) ^ (-(0.6 * (b : ℝ) * (S.card : ℝ))) := by
          rw [← h2pow]
          gcongr
      _ = ((2 : ℝ) ^ (-(0.1 : ℝ) * (b : ℝ) * (S.card : ℝ))) ^ 2 := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          congr 1
          norm_num
          ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' hbound_sq (by positivity))

/-- **Lemma 10** (`lem:10`): If `A` and `B` are `0.6`-dense on `I ⊆ [n]` with `2 ≤ n` and
`b ≥ 40000 * log₂ n`, then `g^I(A, B)` is `2^(-b/20)`-pointwise close to uniform on `{0,1}^I`. -/
theorem lem_10_gadgetSub_isPointwiseCloseToUniform {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (I : Finset (Fin n))
    {A B : PMF (I → BitString b)} (hA : IsDeltaDenseCoords b 0.6 I A)
    (hB : IsDeltaDenseCoords b 0.6 I B) :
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
    have hexp : (b : ℝ) / 40000 - (0.1 : ℝ) * (b : ℝ) ≤ -1 := by linarith
    calc (I.card : ℝ) * t ≤ (2 : ℝ) ^ ((b : ℝ) / 40000 - (0.1 : ℝ) * (b : ℝ)) := hIt_le_rpow
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 1 / 2 := by norm_num
  have htail_bound : (1 + t) ^ I.card - 1 ≤ (2 : ℝ) ^ (-(b : ℝ) / 20) := by
    have h1 := one_add_rpow_sub_one_le ht0 hIt_half
    have h2 : 2 * ((I.card : ℝ) * t) ≤ (2 : ℝ) ^ (-(b : ℝ) / 20) := by
      calc 2 * ((I.card : ℝ) * t)
          ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((b : ℝ) / 40000 - (0.1 : ℝ) * (b : ℝ)) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_left hIt_le_rpow (by norm_num)
        _ = (2 : ℝ) ^ (1 + ((b : ℝ) / 40000 - (0.1 : ℝ) * (b : ℝ))) := by
            rw [← Real.rpow_add (by norm_num)]
        _ ≤ (2 : ℝ) ^ (-(b : ℝ) / 20) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            linarith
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
  have hcard_bool : (Fintype.card (I → Bool) : ℝ) = (2 : ℝ) ^ I.card := by
    simp [Fintype.card_pi]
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
        simp only [gadgetSub_apply]
        ring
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
    rw [h_empty, mul_add, mul_one, hcard_bool]
    ring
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
          refine (abs_sum_signVal_dotProduct_le hA hB S).trans_eq ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (∑ S : Finset I, t ^ S.card) - 1 := by
          have h0 := Finset.add_sum_erase Finset.univ (fun S : Finset I => t ^ S.card)
            (Finset.mem_univ (∅ : Finset I))
          simp only [Finset.card_empty, pow_zero] at h0
          linarith
      _ = (1 + t) ^ I.card - 1 := by
          have hprod : (1 + t) ^ I.card = ∑ S : Finset I, t ^ S.card := by
            calc (1 + t) ^ I.card = ∏ _i : I, (1 + t) := by
                  simp [Finset.prod_const]
              _ = ∑ S ∈ (Finset.univ : Finset I).powerset, ∏ _i ∈ S, t := Finset.prod_one_add _
              _ = ∑ S : Finset I, t ^ S.card := by
                  rw [Finset.powerset_univ]
                  refine Finset.sum_congr rfl fun S _ => by simp
          rw [hprod]
      _ ≤ (2 : ℝ) ^ (-(b : ℝ) / 20) := htail_bound
  have hle := abs_sub_le_iff.mp hdiff_abs
  rw [div_eq_mul_inv (1 - _), div_eq_mul_inv (1 + _)]
  constructor <;> linarith

/-! ### Lemma 8: Uniform marginals lemma -/

private theorem isDeltaDenseCoords_projPMF_of_isDeltaDenseOn {n b : ℕ} {δ₁ δ₂ : ℝ}
    {F : Finset (Fin n)} {X : PMF (Fin n → BitString b)} (hδ : δ₁ ≤ δ₂)
    (hX : IsDeltaDenseOn b δ₂ F X) :
    IsDeltaDenseCoords b δ₁ F (projPMF X F) := by
  rw [isDeltaDenseCoords_iff]
  intro I hIF
  rw [projPMFCoords_projPMF]
  exact (isDeltaDenseOn_iff.mp (isDeltaDenseOn_of_le hδ hX)) I hIF

private theorem map_uniformOfFinset_apply_toReal {α β : Type*} [DecidableEq β]
    (s : Finset α) (hs : s.Nonempty) (f : α → β) (c : β) :
    (((PMF.uniformOfFinset s hs).map f) c).toReal =
      (#(s.filter fun x => f x = c) : ℝ) / (s.card : ℝ) := by
  classical
  rw [← _root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]

private theorem bind_uniformOfFinset_apply_toReal {α β : Type*} [Finite α]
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

private theorem gadgetN_eq_iff_gadgetSub_of_rho {n b : ℕ} {ρ : Restriction n}
    {𝒳 𝒴 : Finset (Fin n → BitString b)} (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (hρ : IsRhoStructured ρ (PMF.uniformOfFinset 𝒳 h𝒳) (PMF.uniformOfFinset 𝒴 h𝒴))
    {z : Fin n → Bool} (hz : IsConsistent ρ z) {x y : Fin n → BitString b}
    (hx : x ∈ 𝒳) (hy : y ∈ 𝒴) :
    gadgetN n b x y = z ↔
      gadgetSub (freeCoords ρ) ((freeCoords ρ).restrict x) ((freeCoords ρ).restrict y) =
        (freeCoords ρ).restrict z := by
  constructor
  · intro h
    funext i
    exact congrFun h i.1
  · intro h
    funext i
    by_cases hi : i ∈ freeCoords ρ
    · exact congrFun h ⟨i, hi⟩
    · have hfix : i ∈ fixCoords ρ := by
        rw [← compl_freeCoords ρ]
        exact Finset.mem_compl.mpr hi
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (mem_fixCoords.mp hfix)
      have hx_supp : x ∈ (PMF.uniformOfFinset 𝒳 h𝒳).support :=
        (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff h𝒳 x).mpr hx
      have hy_supp : y ∈ (PMF.uniformOfFinset 𝒴 h𝒴).support :=
        (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff h𝒴 y).mpr hy
      rw [gadgetN_apply, ← innerProdGadget_apply, hρ.fixed_eq x hx_supp y hy_supp i hfix v hv,
        (isConsistent_iff.mp hz) i v hv]

private theorem gadgetSub_proj_bind_apply_toReal {n b : ℕ} {ρ : Restriction n}
    {𝒳 𝒳' 𝒴 : Finset (Fin n → BitString b)} (h𝒳 : 𝒳.Nonempty) (h𝒳' : 𝒳'.Nonempty)
    (h𝒴 : 𝒴.Nonempty) (hsub : 𝒳' ⊆ 𝒳)
    (hρ : IsRhoStructured ρ (PMF.uniformOfFinset 𝒳 h𝒳) (PMF.uniformOfFinset 𝒴 h𝒴))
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
    rw [projPMF_eq_map, PMF.bind_map]
    refine congrArg ((PMF.uniformOfFinset 𝒳' h𝒳').bind ·) (funext fun x => ?_)
    dsimp only [Function.comp_def]
    rw [projPMF_eq_map, PMF.map_comp]
    rfl
  rw [hcomp, bind_uniformOfFinset_apply_toReal]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_uniformOfFinset_apply_toReal]
  have hfilt :
      (𝒴.filter fun y => gadgetSub F (F.restrict x) (F.restrict y) = F.restrict z) =
        𝒴.filter fun y => gadgetN n b x y = z := by
    ext y
    simp only [Finset.mem_filter]
    exact and_congr_right fun hy => (gadgetN_eq_iff_gadgetSub_of_rho h𝒳 h𝒴 hρ hz (hsub hx) hy).symm
  rw [hfilt]

private theorem uniform_preimage_nonempty_and_fst_dist_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    {𝒳 𝒴 : Finset (Fin n → BitString b)} (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    {ρ : Restriction n}
    (hρ : IsRhoStructured ρ (PMF.uniformOfFinset 𝒳 h𝒳) (PMF.uniformOfFinset 𝒴 h𝒴))
    {z : Fin n → Bool} (hz : IsConsistent ρ z) :
    ∃ hPre : (gadgetPreimage 𝒳 𝒴 z).Nonempty,
      dist ((PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre).map Prod.fst)
        (PMF.uniformOfFinset 𝒳 h𝒳) ≤ 1 / (n : ℝ) ^ 3 := by
  classical
  set F := freeCoords ρ
  set η : ℝ := (2 : ℝ) ^ (-(b : ℝ) / 20)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hη_lt_one : η < 1 := by
    have hneg : -(b : ℝ) / 20 < 0 := by linarith
    calc η = (2 : ℝ) ^ (-(b : ℝ) / 20) := rfl
      _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hneg
      _ = 1 := Real.rpow_zero 2
  have hη_pos : 0 < η := by positivity
  have hA : IsDeltaDenseCoords b 0.6 F (projPMF (PMF.uniformOfFinset 𝒳 h𝒳) F) :=
    isDeltaDenseCoords_projPMF_of_isDeltaDenseOn (by norm_num) hρ.X_dense
  have hB : IsDeltaDenseCoords b 0.6 F (projPMF (PMF.uniformOfFinset 𝒴 h𝒴) F) :=
    isDeltaDenseCoords_projPMF_of_isDeltaDenseOn (by norm_num) hρ.Y_dense
  have h10 := isPointwiseCloseToUniform_iff.mp
    (lem_10_gadgetSub_isPointwiseCloseToUniform hn hb F hA hB) (F.restrict z)
  have hcard_bool : (Fintype.card (F → Bool) : ℝ) = (2 : ℝ) ^ F.card := by
    simp [Fintype.card_pi]
  rw [hcard_bool] at h10
  let pz : (Fin n → BitString b) → ℝ := fun x =>
    (#(𝒴.filter fun y => gadgetN n b x y = z) : ℝ) / (𝒴.card : ℝ)
  have hV_eq := gadgetSub_proj_bind_apply_toReal h𝒳 h𝒳 h𝒴 Finset.Subset.rfl hρ hz
  have hcard_pre :
      ((gadgetPreimage 𝒳 𝒴 z).card : ℝ) =
        ∑ x ∈ 𝒳, (#(𝒴.filter fun y => gadgetN n b x y = z) : ℝ) := by
    have hnat : (gadgetPreimage 𝒳 𝒴 z).card =
        ∑ x ∈ 𝒳, #(𝒴.filter fun y => gadgetN n b x y = z) := by
      rw [gadgetPreimage_eq_filter, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
    exact_mod_cast hnat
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
  have hPre : (gadgetPreimage 𝒳 𝒴 z).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hPre_pos)
  refine ⟨hPre, ?_⟩
  let Xminus : Finset (Fin n → BitString b) :=
    𝒳.filter fun x => pz x < (1 - η) / (2 : ℝ) ^ F.card
  have hXminus_small :
      (Xminus.card : ℝ) < (2 : ℝ) ^ (-(0.3 : ℝ) * (b : ℝ)) * (𝒳.card : ℝ) := by
    by_contra hbig
    push Not at hbig
    have hXminus_pos : (0 : ℝ) < Xminus.card :=
      lt_of_lt_of_le (mul_pos (by positivity) h𝒳_pos) hbig
    have hXminus_ne : Xminus.Nonempty := Finset.card_pos.mp (by exact_mod_cast hXminus_pos)
    have hA_minus :
        IsDeltaDenseCoords b 0.6 F (projPMF (PMF.uniformOfFinset Xminus hXminus_ne) F) := by
      rw [isDeltaDenseCoords_iff_mass_le]
      intro I hIF α
      rw [projPMFCoords_projPMF, projPMF_eq_map, map_uniformOfFinset_apply_toReal]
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
        have hX_mass := (isDeltaDenseOn_iff_mass_le.mp hρ.X_dense) I hIF α
        rw [projPMF_eq_map, map_uniformOfFinset_apply_toReal] at hX_mass
        have h1 :
            (#(Xminus.filter fun x => I.restrict x = α) : ℝ) / (Xminus.card : ℝ) ≤
              (#(𝒳.filter fun x => I.restrict x = α) : ℝ) /
                ((2 : ℝ) ^ (-(0.3 : ℝ) * (b : ℝ)) * (𝒳.card : ℝ)) :=
          div_le_div₀ (by positivity) hfilt_le (mul_pos (by positivity) h𝒳_pos) hbig
        have h2 :
            (#(𝒳.filter fun x => I.restrict x = α) : ℝ) /
                ((2 : ℝ) ^ (-(0.3 : ℝ) * (b : ℝ)) * (𝒳.card : ℝ)) =
              (2 : ℝ) ^ ((0.3 : ℝ) * (b : ℝ)) *
                ((#(𝒳.filter fun x => I.restrict x = α) : ℝ) / (𝒳.card : ℝ)) := by
          rw [show -(0.3 : ℝ) * (b : ℝ) =
            -((0.3 : ℝ) * (b : ℝ)) by ring, Real.rpow_neg (by norm_num)]
          field_simp
        have h3 :
            (2 : ℝ) ^ ((0.3 : ℝ) * (b : ℝ)) ≤
              (2 : ℝ) ^ ((0.3 : ℝ) * (b : ℝ) * (I.card : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          nlinarith
        calc (#(Xminus.filter fun x => I.restrict x = α) : ℝ) / (Xminus.card : ℝ)
            ≤ (2 : ℝ) ^ ((0.3 : ℝ) * (b : ℝ)) *
                ((#(𝒳.filter fun x => I.restrict x = α) : ℝ) / (𝒳.card : ℝ)) := h1.trans_eq h2
          _ ≤ (2 : ℝ) ^ ((0.3 : ℝ) * (b : ℝ) * (I.card : ℝ)) *
                (2 : ℝ) ^ (-(0.9 * (b : ℝ) * (I.card : ℝ))) :=
              mul_le_mul h3 hX_mass (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (-(0.6 * (b : ℝ) * (I.card : ℝ))) := by
              rw [← Real.rpow_add (by norm_num)]
              congr 1
              ring
    have h10_minus := isPointwiseCloseToUniform_iff.mp
      (lem_10_gadgetSub_isPointwiseCloseToUniform hn hb F hA_minus hB) (F.restrict z)
    rw [hcard_bool,
      gadgetSub_proj_bind_apply_toReal h𝒳 hXminus_ne h𝒴 (Finset.filter_subset _ _) hρ hz]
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
        0 ≤ ((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal - ((U.map Prod.fst) x).toReal := by
      intro x hx
      exact sub_nonneg.mpr (Finset.mem_filter.mp hx).2.le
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
              max 0 (((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal - ((U.map Prod.fst) x).toReal) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            exact (max_eq_right (hterm_nonneg x hx)).symm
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
        by_contra hlt
        push Not at hlt
        exact hxnot (Finset.mem_filter.mpr ⟨hx𝒳, hlt⟩)
      have hX_val : ((PMF.uniformOfFinset 𝒳 h𝒳) x).toReal = 1 / (𝒳.card : ℝ) := by
        simp [Cslib.Probability.PMF.uniformOfFinset_apply, hx𝒳, one_div]
      have hU_val : ((U.map Prod.fst) x).toReal =
          pz x * (𝒴.card : ℝ) / ((gadgetPreimage 𝒳 𝒴 z).card : ℝ) := by
        rw [map_uniformOfFinset_apply_toReal]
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
        rw [hfib]
        simp only [pz]
        field_simp
      have hU_ge : (1 - η) / ((1 + η) * (𝒳.card : ℝ)) ≤ ((U.map Prod.fst) x).toReal := by
        rw [hU_val]
        have hpre_le : ((gadgetPreimage 𝒳 𝒴 z).card : ℝ) ≤
            (1 + η) / (2 : ℝ) ^ F.card * ((𝒳.card : ℝ) * (𝒴.card : ℝ)) := by
          exact (div_le_iff₀ (mul_pos h𝒳_pos h𝒴_pos)).mp h10.2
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
            (2 * η / (1 + η)) / (𝒳.card : ℝ) := by
          field_simp; ring
        have h2η : (2 * η / (1 + η)) / (𝒳.card : ℝ) ≤ (2 * η) / (𝒳.card : ℝ) := by
          gcongr
          exact div_le_self (by positivity) (by linarith)
        linarith
      rw [hX_val]
      exact max_le (by positivity) hdiff_le
  have hsum_num_le :
      ∑ _x ∈ Xminus, (1 : ℝ) / (𝒳.card : ℝ) + ∑ _x ∈ 𝒳 \ Xminus, (2 * η) / (𝒳.card : ℝ) ≤
        (2 : ℝ) ^ (-(0.3 : ℝ) * (b : ℝ)) + 2 * η := by
    have hs1 : ∑ _x ∈ Xminus, (1 : ℝ) / (𝒳.card : ℝ) ≤ (2 : ℝ) ^ (-(0.3 : ℝ) * (b : ℝ)) := by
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
  have hfinal_num : (2 : ℝ) ^ (-(0.3 : ℝ) * (b : ℝ)) + 2 * η ≤ 1 / (n : ℝ) ^ 3 := by
    have hpow_le : (2 : ℝ) ^ (-(0.3 : ℝ) * (b : ℝ)) ≤ η := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      linarith
    have hn3 : (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * (b : ℝ) / 40000) := by
      have hlog_le : 3 * Real.logb 2 n ≤ 3 * (b : ℝ) / 40000 := by linarith
      calc (n : ℝ) ^ 3 = ((2 : ℝ) ^ Real.logb 2 n) ^ (3 : ℕ) := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
        _ = (2 : ℝ) ^ (3 * Real.logb 2 n) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
        _ ≤ (2 : ℝ) ^ (3 * (b : ℝ) / 40000) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
    have hinv_le : (2 : ℝ) ^ (-(3 * (b : ℝ) / 40000)) ≤ 1 / (n : ℝ) ^ 3 := by
      rw [Real.rpow_neg (by norm_num), one_div]
      exact inv_anti₀ (by positivity) hn3
    have h3η : 3 * η ≤ (2 : ℝ) ^ (-(3 * (b : ℝ) / 40000)) := by
      calc 3 * η ≤ (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ) / 20) := by
            have h34 : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num
            exact mul_le_mul_of_nonneg_right h34 hη_pos.le
        _ = (2 : ℝ) ^ (2 + -(b : ℝ) / 20) := by rw [← Real.rpow_add (by norm_num)]
        _ ≤ (2 : ℝ) ^ (-(3 * (b : ℝ) / 40000)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            linarith
    linarith
  exact hsum_le_𝒳.trans (hsum_num_le.trans hfinal_num)

/-- Nonemptiness part of **Lemma 8** (`lem:8`): for `ρ`-structured flat sources `X, Y` over
`𝒳, 𝒴` and `z` consistent with `ρ`, the preimage `G⁻¹(z) ∩ (𝒳 × 𝒴)` is nonempty. -/
theorem lem_8_gadgetPreimage_nonempty {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    {𝒳 𝒴 : Finset (Fin n → BitString b)} (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    {ρ : Restriction n}
    (hρ : IsRhoStructured ρ (PMF.uniformOfFinset 𝒳 h𝒳) (PMF.uniformOfFinset 𝒴 h𝒴))
    {z : Fin n → Bool} (hz : IsConsistent ρ z) :
    (gadgetPreimage 𝒳 𝒴 z).Nonempty :=
  (uniform_preimage_nonempty_and_fst_dist_le hn hb h𝒳 h𝒴 hρ hz).1

/-- **Lemma 8** (`lem:8`, Uniform marginals lemma): for `ρ`-structured flat sources `X, Y` over
`𝒳, 𝒴` and `z` consistent with `ρ`, the uniform distribution over `G⁻¹(z) ∩ (𝒳 × 𝒴)` has both
marginals within statistical distance `1 / n³` of `X` and `Y`. -/
theorem lem_8_uniformMarginals_dist_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    {𝒳 𝒴 : Finset (Fin n → BitString b)} (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    {ρ : Restriction n}
    (hρ : IsRhoStructured ρ (PMF.uniformOfFinset 𝒳 h𝒳) (PMF.uniformOfFinset 𝒴 h𝒴))
    {z : Fin n → Bool} (hz : IsConsistent ρ z)
    (hPre : (gadgetPreimage 𝒳 𝒴 z).Nonempty :=
      lem_8_gadgetPreimage_nonempty hn hb h𝒳 h𝒴 hρ hz) :
    dist ((PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre).map Prod.fst)
        (PMF.uniformOfFinset 𝒳 h𝒳) ≤ 1 / (n : ℝ) ^ 3 ∧
      dist ((PMF.uniformOfFinset (gadgetPreimage 𝒳 𝒴 z) hPre).map Prod.snd)
        (PMF.uniformOfFinset 𝒴 h𝒴) ≤ 1 / (n : ℝ) ^ 3 := by
  classical
  have hfst := (uniform_preimage_nonempty_and_fst_dist_le hn hb h𝒳 h𝒴 hρ hz).2
  have hρ_sym : IsRhoStructured ρ (PMF.uniformOfFinset 𝒴 h𝒴) (PMF.uniformOfFinset 𝒳 h𝒳) := by
    refine ⟨hρ.Y_dense, hρ.X_dense, fun y hy x hx i hi v hv => ?_⟩
    rw [innerProdGadget_apply, dotProduct_comm, ← innerProdGadget_apply]
    exact hρ.fixed_eq x hx y hy i hi v hv
  obtain ⟨hPre', hsnd'⟩ := uniform_preimage_nonempty_and_fst_dist_le hn hb h𝒴 h𝒳 hρ_sym hz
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
          rw [← hqg]
          funext i
          simp [gadgetN_apply, dotProduct_comm]
        · intro q₁ _ q₂ _ h12
          exact Prod.swap_injective h12
        · intro q hq
          obtain ⟨hq_prod, hqg⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
          refine ⟨q.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, ?_⟩,
            Prod.swap_swap q⟩
          rw [← hqg]
          funext i
          simp [gadgetN_apply, dotProduct_comm]
      have hmem_iff : p.swap ∈ gadgetPreimage 𝒳 𝒴 z ↔ p ∈ gadgetPreimage 𝒴 𝒳 z := by
        rw [mem_gadgetPreimage, mem_gadgetPreimage]
        have hdot : gadgetN n b p.2 p.1 = gadgetN n b p.1 p.2 := by
          funext i; simp [gadgetN_apply, dotProduct_comm]
        simp only [Prod.fst_swap, Prod.snd_swap, hdot]
        tauto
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

/-! ### Proposition 11: Conditioning on a maximal non-dense subset -/

/-- **Proposition 11** (`prop:11`): Let `X` be a random variable over `({0,1}^b)^J` and let `I ⊆ J`
be an inclusion-maximal subset of coordinates with `H_∞(X_I) < δ * b * |I|` (or `I = ∅` if none
exists). If `α ∈ ({0,1}^b)^I` satisfies `Pr[X_I = α] > 2^(-δ * b * |I|)` (or `I = ∅`), then the
conditioned distribution `X_{J \ I} | X_I = α` is `δ`-dense. -/
theorem prop_11_cond_isDeltaDense_of_maximal {n b : ℕ} {J : Finset (Fin n)}
    {X : PMF (J → BitString b)} {δ : ℝ} {I : Finset (Fin n)} (hIJ : I ⊆ J)
    (hmax : ∀ (I' : Finset (Fin n)) (hI' : I' ⊆ J), I ⊆ I' →
      PMF.minEntropy (projPMFCoords X I' hI') < δ * (b : ℝ) * (I'.card : ℝ) → I' = I)
    {α : I → BitString b}
    (hα : I = ∅ ∨ (2 : ℝ) ^ (-(δ * (b : ℝ) * (I.card : ℝ))) < (projPMFCoords X I hIJ α).toReal)
    (hE : ∃ x ∈ {x : J → BitString b | (fun i : I => x ⟨i.1, hIJ i.2⟩) = α}, x ∈ X.support) :
    IsDeltaDenseCoords b δ (J \ I)
      ((X.filter {x | (fun i : I => x ⟨i.1, hIJ i.2⟩) = α} hE).map
        (fun x (j : ↥(J \ I)) => x ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)) := by
  classical
  rw [isDeltaDenseCoords_iff_mass_le]
  intro K hKJ β
  set X_cond : PMF (↥(J \ I) → BitString b) :=
    (X.filter {x | (fun i : I => x ⟨i.1, hIJ i.2⟩) = α} hE).map
      (fun x (j : ↥(J \ I)) => x ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)
  by_cases hK : K = ∅
  · subst hK
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
  · have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hK
    have hdisj : Disjoint I K := Finset.disjoint_left.mpr fun i hiI hiK =>
      (Finset.mem_sdiff.mp (hKJ hiK)).2 hiI
    set I' : Finset (Fin n) := I ∪ K
    have hI'J : I' ⊆ J := Finset.union_subset hIJ (hKJ.trans Finset.sdiff_subset)
    have hI'_card : I'.card = I.card + K.card := Finset.card_union_of_disjoint hdisj
    have hK_pos : 0 < K.card := Finset.card_pos.mpr hKne
    have hI'_not_lt :
        ¬ (PMF.minEntropy (projPMFCoords X I' hI'J) < δ * (b : ℝ) * (I'.card : ℝ)) := by
      intro hlt
      have hEq := congrArg Finset.card (hmax I' hI'J Finset.subset_union_left hlt)
      rw [hI'_card] at hEq
      omega
    have hI'_dense : δ * (b : ℝ) * (I'.card : ℝ) ≤ PMF.minEntropy (projPMFCoords X I' hI'J) :=
      not_lt.mp hI'_not_lt
    let γ : I' → BitString b := fun k =>
      if hk : k.1 ∈ I then α ⟨k.1, hk⟩
      else β ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩
    have hγ_mass := (PMF.le_minEntropy_iff _).mp hI'_dense γ
    have hproj_eq :
        ∀ x : J → BitString b,
          ((fun k : I' => x ⟨k.1, hI'J k.2⟩) = γ) ↔
            ((fun i : I => x ⟨i.1, hIJ i.2⟩) = α ∧
              (fun j : K => x ⟨j.1, (Finset.mem_sdiff.mp (hKJ j.2)).1⟩) = β) := by
      intro x
      constructor
      · intro h
        constructor
        · funext i
          have := congrFun h ⟨i.1, Finset.mem_union_left K i.2⟩
          simpa [γ, i.2] using this
        · funext j
          have hjI : j.1 ∉ I := (Finset.mem_sdiff.mp (hKJ j.2)).2
          have := congrFun h ⟨j.1, Finset.mem_union_right I j.2⟩
          simpa [γ, hjI] using this
      · rintro ⟨hxI, hxK⟩
        funext k
        by_cases hk : k.1 ∈ I
        · have := congrFun hxI ⟨k.1, hk⟩
          simpa [γ, hk] using this
        · have hkK : k.1 ∈ K := (Finset.mem_union.mp k.2).resolve_left hk
          have := congrFun hxK ⟨k.1, hkK⟩
          simpa [γ, hk] using this
    have hE_pos : 0 < (projPMFCoords X I hIJ α).toReal := by
      rw [projPMFCoords_apply_toReal]
      exact (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff X _).mpr hE
    have hα_le : (2 : ℝ) ^ (-(δ * (b : ℝ) * (I.card : ℝ))) ≤ (projPMFCoords X I hIJ α).toReal := by
      rcases hα with rfl | hlt
      · have h1 : (projPMFCoords X ∅ hIJ α).toReal = 1 := by
          rw [projPMFCoords_apply_toReal]
          have huniv : {x : J →
            BitString b | (fun i : (∅ : Finset (Fin n)) => x ⟨i.1, hIJ i.2⟩) = α} =
              Set.univ := by
            ext x; simp [funext_iff]
          rw [huniv, PMF.toOuterMeasure_apply]
          simp only [Set.indicator_univ, X.tsum_coe, ENNReal.toReal_one]
        simp [h1]
      · exact hlt.le
    have hcond_eq :
        (projPMFCoords X_cond K hKJ β).toReal =
          (projPMFCoords X I' hI'J γ).toReal / (projPMFCoords X I hIJ α).toReal := by
      rw [projPMFCoords_apply_toReal, projPMFCoords_apply_toReal, projPMFCoords_apply_toReal]
      have hX_cond_map :
          ((X.filter {x | (fun i : I => x ⟨i.1, hIJ i.2⟩) = α} hE).map
              (fun x (j : ↥(J \ I)) => x ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)).toOuterMeasure
            {y | (fun j : K => y ⟨j.1, hKJ j.2⟩) = β} =
          (X.filter {x | (fun i : I => x ⟨i.1, hIJ i.2⟩) = α} hE).toOuterMeasure
            {x | (fun j : K => x ⟨j.1, (Finset.mem_sdiff.mp (hKJ j.2)).1⟩) = β} := by
        rw [_root_.PMF.toOuterMeasure_map_apply]
        rfl
      rw [hX_cond_map, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Cslib.Probability.PMF.filter_apply_toReal]
      simp only [Set.mem_ofPred_eq]
      by_cases hxI : (fun i : I => x ⟨i.1, hIJ i.2⟩) = α <;>
        by_cases hxK : (fun j : K => x ⟨j.1, (Finset.mem_sdiff.mp (hKJ j.2)).1⟩) = β
      · have hxI' : (fun k : I' => x ⟨k.1, hI'J k.2⟩) = γ := (hproj_eq x).mpr ⟨hxI, hxK⟩
        simp [hxI, hxK, hxI']
      · have hxI' : ¬ ((fun k : I' => x ⟨k.1, hI'J k.2⟩) = γ) :=
          fun h => hxK ((hproj_eq x).mp h).2
        simp [hxK, hxI']
      · have hxI' : ¬ ((fun k : I' => x ⟨k.1, hI'J k.2⟩) = γ) :=
          fun h => hxI ((hproj_eq x).mp h).1
        simp [hxI, hxK, hxI']
      · have hxI' : ¬ ((fun k : I' => x ⟨k.1, hI'J k.2⟩) = γ) :=
          fun h => hxI ((hproj_eq x).mp h).1
        simp [hxK, hxI']
    rw [hcond_eq]
    have hsplit_pow :
        (2 : ℝ) ^ (-(δ * (b : ℝ) * (I'.card : ℝ))) =
          (2 : ℝ) ^ (-(δ * (b : ℝ) * (I.card : ℝ))) *
            (2 : ℝ) ^ (-(δ * (b : ℝ) * (K.card : ℝ))) := by
      rw [← Real.rpow_add (by norm_num), hI'_card]
      congr 1
      push_cast
      ring
    rw [hsplit_pow] at hγ_mass
    calc (projPMFCoords X I' hI'J γ).toReal / (projPMFCoords X I hIJ α).toReal
        ≤ ((2 : ℝ) ^ (-(δ * (b : ℝ) * (I.card : ℝ))) *
            (2 : ℝ) ^ (-(δ * (b : ℝ) * (K.card : ℝ)))) /
            (2 : ℝ) ^ (-(δ * (b : ℝ) * (I.card : ℝ))) :=
          div_le_div₀ (by positivity) hγ_mass (by positivity) hα_le
      _ = (2 : ℝ) ^ (-(δ * (b : ℝ) * (K.card : ℝ))) := by
          have hpos : (2 : ℝ) ^ (-(δ * (b : ℝ) * (I.card : ℝ))) ≠ 0 := by positivity
          field_simp

/-! ### Lemma 12: Density-restoring partition for an arbitrary distribution on `Λ^J` -/

/-- Specification of a density-restoring partition of an arbitrary distribution `X` supported on
`𝒳 ⊆ ({0,1}^b)^J` (`lem:12`). -/
structure IsDensityRestoringPartition {n b : ℕ} {J : Finset (Fin n)}
    (X : PMF (J → BitString b)) (𝒳 : Finset (J → BitString b))
    (hsupp : ∀ x, x ∈ 𝒳 ↔ x ∈ X.support)
    (pieces : List (PaperLib.CommunicationComplexity.DensityPiece J (BitString b))) :
    Prop where
  part_nonempty : ∀ i : Fin pieces.length, (pieces[i]).part.Nonempty
  part_subset : ∀ i : Fin pieces.length, (pieces[i]).part ⊆ 𝒳
  pairwise_disjoint : pieces.Pairwise fun p q => Disjoint p.part q.part
  cover : ∀ x ∈ 𝒳, ∃ i : Fin pieces.length, x ∈ (pieces[i]).part
  fixed_on_coords : ∀ i : Fin pieces.length,
    ∀ x ∈ (pieces[i]).part, ∀ j ∈ (pieces[i]).coords, x j = (pieces[i]).assign j
  dense_rest : ∀ i : Fin pieces.length,
    let I_i : Finset (Fin n) := (pieces[i]).coords.map ⟨Subtype.val, Subtype.val_injective⟩
    let hpos_i : ∃ x ∈ ((pieces[i]).part : Set (J → BitString b)), x ∈ X.support :=
      let ⟨x, hx⟩ := part_nonempty i
      ⟨x, hx, (hsupp x).mp (part_subset i hx)⟩
    let X_i : PMF (J → BitString b) :=
      X.filter ((pieces[i]).part : Set (J → BitString b)) hpos_i
    IsDeltaDenseCoords b 0.9 (J \ I_i) (projPMFCoords X_i (J \ I_i) Finset.sdiff_subset)
  minEntropy_ge : ∀ i : Fin pieces.length,
    let hpos_i : ∃ x ∈ ((pieces[i]).part : Set (J → BitString b)), x ∈ X.support :=
      let ⟨x, hx⟩ := part_nonempty i
      ⟨x, hx, (hsupp x).mp (part_subset i hx)⟩
    let X_i : PMF (J → BitString b) :=
      X.filter ((pieces[i]).part : Set (J → BitString b)) hpos_i
    PMF.minEntropy X - (0.9 : ℝ) * (b : ℝ) * ((pieces[i]).coords.card : ℝ) -
      Real.logb 2 (1 / (X.toOuterMeasure
        {x | ∃ j : Fin pieces.length, i ≤ j ∧ x ∈ (pieces[j]).part}).toReal) ≤
      PMF.minEntropy X_i
  empty_coords_last : ∀ i : Fin pieces.length,
    (pieces[i]).coords = ∅ → i.1 + 1 = pieces.length

private theorem projPMFCoords_projPMFCoords {n b : ℕ} {J K L : Finset (Fin n)}
    (hKJ : K ⊆ J) (hLK : L ⊆ K) (X : PMF (J → BitString b)) :
    projPMFCoords (projPMFCoords X K hKJ) L hLK =
      projPMFCoords X L (hLK.trans hKJ) := by
  change (X.map _).map _ = X.map _
  rw [PMF.map_comp]
  rfl

private theorem isDeltaDenseCoords_sdiff_empty {n b : ℕ} {J : Finset (Fin n)} {δ : ℝ}
    {X : PMF (J → BitString b)} (hX : IsDeltaDenseCoords b δ J X) :
    IsDeltaDenseCoords b δ (J \ ∅) (projPMFCoords X (J \ ∅) Finset.sdiff_subset) := by
  rw [isDeltaDenseCoords_iff]
  intro K hK
  rw [projPMFCoords_projPMFCoords]
  exact isDeltaDenseCoords_iff.mp hX K (hK.trans Finset.sdiff_subset)

private theorem filter_filter_eq {α : Type*} (X : PMF α) (A B : Set α)
    (hA : ∃ x ∈ A, x ∈ X.support) (hB : ∃ x ∈ B, x ∈ (X.filter A hA).support)
    (hAB : ∃ x ∈ A ∩ B, x ∈ X.support) :
    (X.filter A hA).filter B hB = X.filter (A ∩ B) hAB := by
  classical
  have hpos : ∀ {S : Set α}, (∃ x ∈ S, x ∈ X.support) → X.toOuterMeasure S ≠ 0 := by
    rintro S ⟨x, hxS, hx⟩ h0
    have hle : X x ≤ X.toOuterMeasure S := by
      rw [← PMF.toOuterMeasure_apply_singleton]
      exact X.toOuterMeasure.mono (Set.singleton_subset_iff.mpr hxS)
    rw [h0, nonpos_iff_eq_zero] at hle; exact (PMF.mem_support_iff X x).mp hx hle
  have hden : (X.filter A hA).toOuterMeasure B =
      X.toOuterMeasure (A ∩ B) * (X.toOuterMeasure A)⁻¹ := by
    rw [PMF.toOuterMeasure_apply]
    have hpt : (fun x => B.indicator (⇑(X.filter A hA)) x) =
        fun x => (A ∩ B).indicator (⇑X) x * (X.toOuterMeasure A)⁻¹ := by
      ext x; by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
        simp [hxA, hxB, PMF.filter_apply, ← PMF.toOuterMeasure_apply]
    rw [hpt, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply]
  ext x
  rw [PMF.filter_apply, PMF.filter_apply, ← PMF.toOuterMeasure_apply,
    ← PMF.toOuterMeasure_apply, hden,
    ENNReal.mul_inv (Or.inl (hpos hAB))
      (Or.inl (Cslib.Probability.PMF.toOuterMeasure_ne_top X (A ∩ B))), inv_inv]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
  · have hxAB : x ∈ A ∩ B := ⟨hxA, hxB⟩
    simp only [Set.indicator_of_mem hxB, Set.indicator_of_mem hxAB,
      PMF.filter_apply, Set.indicator_of_mem hxA, ← PMF.toOuterMeasure_apply]
    rw [mul_assoc, mul_left_comm (X.toOuterMeasure A)⁻¹,
      ENNReal.inv_mul_cancel (hpos hA) (Cslib.Probability.PMF.toOuterMeasure_ne_top X A),
      mul_one, mul_comm]
  · simp [hxA, hxB]
  · simp [hxA, hxB, PMF.filter_apply]
  · simp [hxA, hxB]

private theorem minEntropy_filter_ge {α : Type*} (X : PMF α) (E : Set α)
    (hE : ∃ x ∈ E, x ∈ X.support) {c : ℝ} (hc : 0 < c)
    (hc_le : c ≤ (X.toOuterMeasure E).toReal) :
    PMF.minEntropy X - Real.logb 2 (1 / c) ≤ PMF.minEntropy (X.filter E hE) := by
  classical
  rw [Cslib.Probability.PMF.le_minEntropy_iff]
  intro x
  rw [Cslib.Probability.PMF.filter_apply_toReal]
  have hrpow : (2 : ℝ) ^ (-(PMF.minEntropy X - Real.logb 2 (1 / c))) =
      (2 : ℝ) ^ (-PMF.minEntropy X) / c := by
    rw [show -(PMF.minEntropy X - Real.logb 2 (1 / c)) =
        -PMF.minEntropy X + Real.logb 2 (1 / c) by ring,
      Real.rpow_add two_pos,
      Real.rpow_logb two_pos (by norm_num) (one_div_pos.mpr hc), mul_one_div]
  rw [hrpow]
  by_cases hx : x ∈ E
  · simp only [hx, ↓reduceIte]
    exact div_le_div₀ (by positivity)
      (Cslib.Probability.PMF.toReal_apply_le_rpow_neg_minEntropy X x) hc hc_le
  · simp only [hx, ↓reduceIte]; positivity

private theorem exists_max_violating_coords {n b : ℕ} (J : Finset (Fin n))
    (XW : PMF (J → BitString b)) (hdense : ¬ IsDeltaDenseCoords b 0.9 J XW) :
    ∃ (I : Finset (Fin n)) (hIJ : I ⊆ J) (αI : I → BitString b),
      I ≠ ∅ ∧
      (∀ (I' : Finset (Fin n)) (hI' : I' ⊆ J),
        PMF.minEntropy (projPMFCoords XW I' hI') < (0.9 : ℝ) * (b : ℝ) * (I'.card : ℝ) →
          I'.card ≤ I.card) ∧
      (2 : ℝ) ^ (-((0.9 : ℝ) * (b : ℝ) * (I.card : ℝ))) < (projPMFCoords XW I hIJ αI).toReal := by
  classical
  let C : Finset (Finset (Fin n)) := J.powerset.filter fun I =>
    if hI : I ⊆ J then
      PMF.minEntropy (projPMFCoords XW I hI) < (0.9 : ℝ) * (b : ℝ) * (I.card : ℝ)
    else False
  have hC : C.Nonempty := by
    have hex : ∃ (I : Finset (Fin n)) (hI : I ⊆ J),
        PMF.minEntropy (projPMFCoords XW I hI) < (0.9 : ℝ) * (b : ℝ) * (I.card : ℝ) := by
      by_contra hcon; push Not at hcon
      exact hdense (isDeltaDenseCoords_iff.mpr fun I hI => hcon I hI)
    obtain ⟨I, hIJ, hlt⟩ := hex
    exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIJ, by simp [hIJ, hlt]⟩⟩
  obtain ⟨I, hIC, hImax⟩ := Finset.exists_max_image C Finset.card hC
  have hIJ : I ⊆ J := Finset.mem_powerset.mp (Finset.mem_filter.mp hIC).1
  have hlt : PMF.minEntropy (projPMFCoords XW I hIJ) < (0.9 : ℝ) * (b : ℝ) * (I.card : ℝ) := by
    simpa [hIJ] using (Finset.mem_filter.mp hIC).2
  have hI_ne : I ≠ ∅ := by
    intro hI0; subst hI0
    have h0 : 0 ≤ PMF.minEntropy (projPMFCoords XW ∅ hIJ) := PMF.minEntropy_nonneg _
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hlt; linarith
  have hex_α : ∃ αI : I → BitString b,
      (2 : ℝ) ^ (-((0.9 : ℝ) * (b : ℝ) * (I.card : ℝ))) < (projPMFCoords XW I hIJ αI).toReal := by
    by_contra hcon; push Not at hcon
    have hle := (PMF.le_minEntropy_iff (projPMFCoords XW I hIJ)).mpr hcon
    linarith
  obtain ⟨αI, hαI⟩ := hex_α
  exact ⟨I, hIJ, αI, hI_ne, fun I' hI' hlt' =>
    hImax I' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI', by simp [hI', hlt']⟩), hαI⟩

private noncomputable def greedyStepCoords {n b : ℕ} {J : Finset (Fin n)}
    (X : PMF (J → BitString b)) (𝒳 W : Finset (J → BitString b))
    (hW : W.Nonempty) (hWX : W ⊆ 𝒳) (hsupp : ∀ x, x ∈ 𝒳 ↔ x ∈ X.support) :
    PaperLib.CommunicationComplexity.DensityPiece J (BitString b) := by
  classical
  have hW_pos : ∃ x ∈ (W : Set (J → BitString b)), x ∈ X.support :=
    let ⟨x, hx⟩ := hW; ⟨x, hx, (hsupp x).mp (hWX hx)⟩
  let Y : PMF (J → BitString b) := X.filter (W : Set (J → BitString b)) hW_pos
  by_cases hdense : IsDeltaDenseCoords b 0.9 J Y
  · exact ⟨∅, fun _ _ => false, W⟩
  · let h := exists_max_violating_coords J Y hdense
    let I := h.choose
    let hIJ : I ⊆ J := h.choose_spec.choose
    let αI := h.choose_spec.choose_spec.choose
    exact ⟨Finset.univ.filter fun j : J => j.1 ∈ I,
      fun j => if hj : j.1 ∈ I then αI ⟨j.1, hj⟩ else fun _ => false,
      W.filter fun x => (fun i : I => x ⟨i.1, hIJ i.2⟩) = αI⟩

private theorem isDeltaDenseCoords_sdiff_congr {n b : ℕ} {J I₁ I₂ : Finset (Fin n)}
    (hI : I₁ = I₂) (Z : PMF (J → BitString b))
    (h : IsDeltaDenseCoords b 0.9 (J \ I₂) (projPMFCoords Z (J \ I₂) Finset.sdiff_subset)) :
    IsDeltaDenseCoords b 0.9 (J \ I₁) (projPMFCoords Z (J \ I₁) Finset.sdiff_subset) := by
  subst hI; exact h

private theorem greedyStepCoords_spec {n b : ℕ} {J : Finset (Fin n)}
    (X : PMF (J → BitString b)) (𝒳 W : Finset (J → BitString b))
    (hW : W.Nonempty) (hWX : W ⊆ 𝒳) (hsupp : ∀ x, x ∈ 𝒳 ↔ x ∈ X.support) :
    let p := greedyStepCoords X 𝒳 W hW hWX hsupp
    p.part.Nonempty ∧ p.part ⊆ W ∧
      (∀ x ∈ p.part, ∀ j ∈ p.coords, x j = p.assign j) ∧
      (∀ hpos_p : ∃ x ∈ (p.part : Set (J → BitString b)), x ∈ X.support,
        let I_p : Finset (Fin n) := p.coords.map ⟨Subtype.val, Subtype.val_injective⟩
        IsDeltaDenseCoords b 0.9 (J \ I_p)
          (projPMFCoords (X.filter (p.part : Set (J → BitString b)) hpos_p)
            (J \ I_p) Finset.sdiff_subset)) ∧
      (X.toOuterMeasure (W : Set (J → BitString b))).toReal *
          (2 : ℝ) ^ (-((0.9 : ℝ) * (b : ℝ) * (p.coords.card : ℝ))) ≤
        (X.toOuterMeasure (p.part : Set (J → BitString b))).toReal ∧
      (p.coords = ∅ → p.part = W) := by
  classical
  have hW_pos : ∃ x ∈ (W : Set (J → BitString b)), x ∈ X.support :=
    let ⟨x, hx⟩ := hW; ⟨x, hx, (hsupp x).mp (hWX hx)⟩
  let Y : PMF (J → BitString b) := X.filter (W : Set (J → BitString b)) hW_pos
  dsimp only
  by_cases hdense : IsDeltaDenseCoords b 0.9 J Y
  · have hp : greedyStepCoords X 𝒳 W hW hWX hsupp = ⟨∅, fun _ _ => false, W⟩ := by
      dsimp only [greedyStepCoords]
      exact dite_eq_left hdense
    rw [hp]
    refine ⟨hW, Finset.Subset.rfl, fun _ _ _ hj => by simp at hj, ?_, ?_, fun _ => rfl⟩
    · intro hpos_p; simpa using isDeltaDenseCoords_sdiff_empty hdense
    · simp
  · set h := exists_max_violating_coords J Y hdense
    set I := h.choose
    have hIJ : I ⊆ J := h.choose_spec.choose
    set αI := h.choose_spec.choose_spec.choose
    obtain ⟨hI_ne, hImax_card, hαI⟩ := h.choose_spec.choose_spec.choose_spec
    let coords : Finset J := Finset.univ.filter fun j : J => j.1 ∈ I
    let assign : J → BitString b := fun j =>
      if hj : j.1 ∈ I then αI ⟨j.1, hj⟩ else fun _ => false
    let E_α : Set (J → BitString b) := {x | (fun i : I => x ⟨i.1, hIJ i.2⟩) = αI}
    let part : Finset (J → BitString b) := W.filter fun x => (fun i : I => x ⟨i.1, hIJ i.2⟩) = αI
    have hp : greedyStepCoords X 𝒳 W hW hWX hsupp = ⟨coords, assign, part⟩ := by
      dsimp only [greedyStepCoords]
      exact dite_eq_right hdense
    rw [hp]
    have hcoords_map : coords.map ⟨Subtype.val, Subtype.val_injective⟩ = I := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists, coords]
      exact ⟨fun ⟨_, _, hx, rfl⟩ => hx, fun hx => ⟨x, hIJ hx, hx, rfl⟩⟩
    have hcoords_card : coords.card = I.card := by rw [← hcoords_map, Finset.card_map]
    have hE_Y : ∃ x ∈ E_α, x ∈ Y.support := by
      have hpos : 0 < (Y.toOuterMeasure E_α).toReal := by
        rw [← projPMFCoords_apply_toReal Y I hIJ αI]; exact lt_trans (by positivity) hαI
      exact (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff Y E_α).mp hpos
    have hpart_ne : part.Nonempty := by
      obtain ⟨x, hxE, hxY⟩ := hE_Y
      have hxW : x ∈ W := by
        by_contra hxnW
        have hY0 : Y x = 0 := by simp [Y, PMF.filter_apply, hxnW]
        exact (PMF.mem_support_iff Y x).mp hxY hY0
      exact ⟨x, Finset.mem_filter.mpr ⟨hxW, hxE⟩⟩
    have hpart_set : (part : Set (J → BitString b)) = (W : Set (J → BitString b)) ∩ E_α := by
      ext x; simp [part, E_α]
    have hY_E_eq : (Y.toOuterMeasure E_α).toReal =
        (X.toOuterMeasure (part : Set (J → BitString b))).toReal /
          (X.toOuterMeasure (W : Set (J → BitString b))).toReal := by
      rw [hpart_set, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxW : x ∈ (W : Set (J → BitString b)) <;> by_cases hxE : x ∈ E_α <;>
        simp [Y, hxW, hxE, div_eq_mul_inv]
    have hW_pos_real : 0 < (X.toOuterMeasure (W : Set (J → BitString b))).toReal :=
      (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff X _).mpr hW_pos
    have hpart_mass :
        (X.toOuterMeasure (W : Set (J → BitString b))).toReal *
            (2 : ℝ) ^ (-((0.9 : ℝ) * (b : ℝ) * (coords.card : ℝ))) ≤
          (X.toOuterMeasure (part : Set (J → BitString b))).toReal := by
      have hα_le : (2 : ℝ) ^ (-((0.9 : ℝ) * (b : ℝ) * (I.card : ℝ))) ≤
          (Y.toOuterMeasure E_α).toReal := by
        rw [← projPMFCoords_apply_toReal Y I hIJ αI]; exact hαI.le
      rw [← hcoords_card, hY_E_eq, le_div_iff₀ hW_pos_real] at hα_le; linarith
    refine ⟨hpart_ne, Finset.filter_subset _ _, ?_, ?_, hpart_mass, ?_⟩
    · intro x hx j hj
      obtain ⟨_, hxE⟩ := Finset.mem_filter.mp hx
      have hjI : j.1 ∈ I := (Finset.mem_filter.mp hj).2
      have hx_j := congrFun hxE ⟨j.1, hjI⟩
      simpa [assign, hjI] using hx_j
    · intro hpos_p
      have hImax : ∀ (I' : Finset (Fin n)) (hI' : I' ⊆ J), I ⊆ I' →
          PMF.minEntropy (projPMFCoords Y I' hI') < (0.9 : ℝ) * (b : ℝ) * (I'.card : ℝ) →
            I' = I :=
        fun I' hI' hsub hlt =>
          (Finset.eq_of_subset_of_card_le hsub (hImax_card I' hI' hlt)).symm
      have h11 := prop_11_cond_isDeltaDense_of_maximal hIJ hImax (Or.inr hαI) hE_Y
      have hfilt_eq : Y.filter E_α hE_Y = X.filter (part : Set (J → BitString b)) hpos_p := by
        have hpos_inter : ∃ x ∈ (W : Set (J → BitString b)) ∩ E_α, x ∈ X.support :=
          let ⟨x, hxP, hxS⟩ := hpos_p; ⟨x, hpart_set ▸ hxP, hxS⟩
        simpa [hpart_set] using
          filter_filter_eq X (W : Set (J → BitString b)) E_α hW_pos hE_Y hpos_inter
      change IsDeltaDenseCoords b 0.9 (J \ I)
        (projPMFCoords (Y.filter E_α hE_Y) (J \ I) Finset.sdiff_subset) at h11
      rw [hfilt_eq] at h11
      exact isDeltaDenseCoords_sdiff_congr hcoords_map _ h11
    · intro h0
      dsimp only at h0
      have hI0 : I = ∅ := by rw [← hcoords_map, h0, Finset.map_empty]
      exact absurd hI0 hI_ne

private noncomputable def greedyPMFPartitionAux {n b : ℕ} {J : Finset (Fin n)}
    (X : PMF (J → BitString b)) (𝒳 : Finset (J → BitString b))
    (hsupp : ∀ x, x ∈ 𝒳 ↔ x ∈ X.support) :
    (k : ℕ) → (W : Finset (J → BitString b)) → W.card ≤ k → W ⊆ 𝒳 →
      List (PaperLib.CommunicationComplexity.DensityPiece J (BitString b))
  | 0, _, _, _ => []
  | k + 1, W, hWk, hWX => by
    classical
    by_cases hW : W.Nonempty
    · let p := greedyStepCoords X 𝒳 W hW hWX hsupp
      have hspec := greedyStepCoords_spec X 𝒳 W hW hWX hsupp
      have hlt : (W \ p.part).card < W.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset hspec.2.1 hspec.1)
      exact p :: greedyPMFPartitionAux X 𝒳 hsupp k (W \ p.part)
        (Nat.lt_succ_iff.mp (hlt.trans_le hWk)) (Finset.sdiff_subset.trans hWX)
    · exact []

private structure GreedyPMFInv {n b : ℕ} {J : Finset (Fin n)}
    (X : PMF (J → BitString b)) (𝒳 W : Finset (J → BitString b)) (hWX : W ⊆ 𝒳)
    (hsupp : ∀ x, x ∈ 𝒳 ↔ x ∈ X.support)
    (L : List (PaperLib.CommunicationComplexity.DensityPiece J (BitString b))) : Prop where
  part_nonempty : ∀ i : Fin L.length, (L[i]).part.Nonempty
  part_subset : ∀ i : Fin L.length, (L[i]).part ⊆ W
  pairwise_disjoint : L.Pairwise fun p q => Disjoint p.part q.part
  cover : ∀ x ∈ W, ∃ i : Fin L.length, x ∈ (L[i]).part
  fixed_on_coords : ∀ i : Fin L.length,
    ∀ x ∈ (L[i]).part, ∀ j ∈ (L[i]).coords, x j = (L[i]).assign j
  dense_rest : ∀ i : Fin L.length,
    let I_i : Finset (Fin n) := (L[i]).coords.map ⟨Subtype.val, Subtype.val_injective⟩
    let hpos_i : ∃ x ∈ ((L[i]).part : Set (J → BitString b)), x ∈ X.support :=
      let ⟨x, hx⟩ := part_nonempty i; ⟨x, hx, (hsupp x).mp (hWX (part_subset i hx))⟩
    IsDeltaDenseCoords b 0.9 (J \ I_i)
      (projPMFCoords (X.filter ((L[i]).part : Set (J → BitString b)) hpos_i)
        (J \ I_i) Finset.sdiff_subset)
  minEntropy_ge : ∀ i : Fin L.length,
    let hpos_i : ∃ x ∈ ((L[i]).part : Set (J → BitString b)), x ∈ X.support :=
      let ⟨x, hx⟩ := part_nonempty i; ⟨x, hx, (hsupp x).mp (hWX (part_subset i hx))⟩
    PMF.minEntropy X - (0.9 : ℝ) * (b : ℝ) * ((L[i]).coords.card : ℝ) -
      Real.logb 2 (1 / (X.toOuterMeasure
        {x | ∃ j : Fin L.length, i ≤ j ∧ x ∈ (L[j]).part}).toReal) ≤
      PMF.minEntropy (X.filter ((L[i]).part : Set (J → BitString b)) hpos_i)
  empty_coords_last : ∀ i : Fin L.length,
    (L[i]).coords = ∅ → i.1 + 1 = L.length

private theorem greedyPMFInv_greedyPMFPartitionAux {n b : ℕ} {J : Finset (Fin n)}
    (X : PMF (J → BitString b)) (𝒳 : Finset (J → BitString b))
    (hsupp : ∀ x, x ∈ 𝒳 ↔ x ∈ X.support) :
    ∀ (k : ℕ) (W : Finset (J → BitString b)) (hWk : W.card ≤ k) (hWX : W ⊆ 𝒳),
      GreedyPMFInv X 𝒳 W hWX hsupp (greedyPMFPartitionAux X 𝒳 hsupp k W hWk hWX)
  | 0, W, hWk, _ => by
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hWk)
    subst hW0
    exact ⟨fun i => i.elim0, fun i => i.elim0, List.Pairwise.nil,
      fun x hx => absurd hx (Finset.notMem_empty x),
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, W, hWk, hWX => by
    classical
    by_cases hW : W.Nonempty
    · have hspec := greedyStepCoords_spec X 𝒳 W hW hWX hsupp
      set p := greedyStepCoords X 𝒳 W hW hWX hsupp
      have hPne : p.part.Nonempty := hspec.1
      have hPW : p.part ⊆ W := hspec.2.1
      have hlt : (W \ p.part).card < W.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset hPW hPne)
      have hle : (W \ p.part).card ≤ k := Nat.lt_succ_iff.mp (hlt.trans_le hWk)
      have ih := greedyPMFInv_greedyPMFPartitionAux X 𝒳 hsupp k (W \ p.part) hle
        (Finset.sdiff_subset.trans hWX)
      set L' := greedyPMFPartitionAux X 𝒳 hsupp k (W \ p.part) hle (Finset.sdiff_subset.trans hWX)
      have heq_cons : greedyPMFPartitionAux X 𝒳 hsupp (k + 1) W hWk hWX = p :: L' := by
        simp [greedyPMFPartitionAux, hW, p, L']
      rw [heq_cons]
      have hne : ∀ i : Fin (p :: L').length, ((p :: L')[i]).part.Nonempty :=
        Fin.cases hPne fun j => ih.part_nonempty j
      have hsub : ∀ i : Fin (p :: L').length, ((p :: L')[i]).part ⊆ W :=
        Fin.cases hPW fun j => (ih.part_subset j).trans Finset.sdiff_subset
      have hpw : (p :: L').Pairwise fun q₁ q₂ => Disjoint q₁.part q₂.part := by
        refine List.Pairwise.cons (fun q hq => ?_) ih.pairwise_disjoint
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        exact Disjoint.mono_right (ih.part_subset ⟨j, hj⟩) disjoint_sdiff_self_right
      have hcov : ∀ x ∈ W, ∃ i : Fin (p :: L').length, x ∈ ((p :: L')[i]).part := by
        intro x hxW
        by_cases hxP : x ∈ p.part
        · exact ⟨⟨0, by simp⟩, hxP⟩
        · obtain ⟨j, hj⟩ := ih.cover x (Finset.mem_sdiff.mpr ⟨hxW, hxP⟩); exact ⟨j.succ, hj⟩
      refine ⟨hne, hsub, hpw, hcov, Fin.cases hspec.2.2.1 fun j => ih.fixed_on_coords j,
        ?_, ?_, ?_⟩
      · exact Fin.cases (hspec.2.2.2.1 _) fun j => ih.dense_rest j
      · refine Fin.cases ?_ (fun j => ?_)
        · have htail_eq : {x : J → BitString b | ∃ m : Fin (p :: L').length,
              (0 : Fin (p :: L').length) ≤ m ∧ x ∈ ((p :: L')[m]).part} =
              (W : Set (J → BitString b)) := by
            ext x; simp only [Set.mem_ofPred_eq, Fin.zero_le, true_and, Finset.mem_coe]
            exact ⟨fun ⟨m, hm⟩ => hsub m hm, fun hx => hcov x hx⟩
          have hW_pos : 0 < (X.toOuterMeasure (W : Set (J → BitString b))).toReal :=
            (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff X _).mpr
              (let ⟨x, hx⟩ := hW; ⟨x, hx, (hsupp x).mp (hWX hx)⟩)
          have hpos0 : ∃ x ∈ (p.part : Set (J → BitString b)), x ∈ X.support :=
            let ⟨x, hx⟩ := hPne; ⟨x, hx, (hsupp x).mp (hWX (hPW hx))⟩
          have hfilt := minEntropy_filter_ge X (p.part : Set (J → BitString b)) hpos0
            (mul_pos hW_pos (by positivity)) hspec.2.2.2.2.1
          have hinv :
              1 / ((X.toOuterMeasure (W : Set (J → BitString b))).toReal *
                  (2 : ℝ) ^ (-((0.9 : ℝ) * (b : ℝ) * (p.coords.card : ℝ)))) =
                (1 / (X.toOuterMeasure (W : Set (J → BitString b))).toReal) *
                  (2 : ℝ) ^ ((0.9 : ℝ) * (b : ℝ) * (p.coords.card : ℝ)) := by
            rw [Real.rpow_neg (by norm_num)]; field_simp
          rw [hinv, Real.logb_mul (one_div_pos.mpr hW_pos).ne' (by positivity),
            Real.logb_rpow (by norm_num) (by norm_num)] at hfilt
          change PMF.minEntropy X - (0.9 : ℝ) * (b : ℝ) * (p.coords.card : ℝ) -
              Real.logb 2 (1 / (X.toOuterMeasure {x | ∃ m : Fin (p :: L').length,
                (0 : Fin (p :: L').length) ≤ m ∧ x ∈ ((p :: L')[m]).part}).toReal) ≤
            PMF.minEntropy (X.filter (p.part : Set (J → BitString b)) hpos0)
          rw [htail_eq]; linarith
        · have htail_eq : {x : J → BitString b | ∃ m : Fin (L'.length + 1),
              j.succ ≤ m ∧ x ∈ ((p :: L')[m]).part} =
              {x : J → BitString b | ∃ m : Fin L'.length, j ≤ m ∧ x ∈ (L'[m]).part} := by
            ext x; simp only [Set.mem_ofPred_eq]
            exact ⟨fun ⟨m, hm, hxm⟩ => Fin.cases (fun h => False.elim (Nat.not_succ_le_zero j.1 h))
              (fun m' hm' hxm' => ⟨m', Fin.succ_le_succ_iff.mp hm', hxm'⟩) m hm hxm,
              fun ⟨m, hm, hxm⟩ => ⟨m.succ, Fin.succ_le_succ_iff.mpr hm, hxm⟩⟩
          change PMF.minEntropy X - (0.9 : ℝ) * (b : ℝ) * ((L'[j]).coords.card : ℝ) -
              Real.logb 2 (1 / (X.toOuterMeasure {x | ∃ m : Fin (L'.length + 1),
                j.succ ≤ m ∧ x ∈ ((p :: L')[m]).part}).toReal) ≤
            PMF.minEntropy (X.filter ((L'[j]).part : Set (J → BitString b)) _)
          rw [htail_eq]; exact ih.minEntropy_ge j
      · refine Fin.cases (fun h0 => ?_) (fun j hj => ?_)
        · have hsdiff : W \ p.part = ∅ := by rw [hspec.2.2.2.2.2 h0, Finset.sdiff_self]
          have hL'_nil : L' = [] := by
            cases k with
            | zero => simp [L', greedyPMFPartitionAux]
            | succ k' => simp [L', greedyPMFPartitionAux, hsdiff]
          simp [hL'_nil]
        · have := ih.empty_coords_last j hj; simp only [List.length_cons, Fin.val_succ]; omega
    · have hW0 : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
      have heq_nil : greedyPMFPartitionAux X 𝒳 hsupp (k + 1) W hWk hWX = [] := by
        simp [greedyPMFPartitionAux, hW]
      rw [heq_nil]
      subst hW0
      exact ⟨fun i => i.elim0, fun i => i.elim0, List.Pairwise.nil,
        fun x hx => absurd hx (Finset.notMem_empty x),
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- **Lemma 12** (`lem:12`, Density-restoring partition): every distribution `X` over
`𝒳 ⊆ ({0,1}^b)^J` admits a density-restoring partition on `J`. -/
theorem lem_12_densityRestoringPartition {n b : ℕ} (J : Finset (Fin n))
    (X : PMF (J → BitString b)) (𝒳 : Finset (J → BitString b))
    (hsupp : ∀ x, x ∈ 𝒳 ↔ x ∈ X.support) :
    ∃ pieces : List (PaperLib.CommunicationComplexity.DensityPiece J (BitString b)),
      IsDensityRestoringPartition X 𝒳 hsupp pieces := by
  let L := greedyPMFPartitionAux X 𝒳 hsupp 𝒳.card 𝒳 le_rfl Finset.Subset.rfl
  have inv := greedyPMFInv_greedyPMFPartitionAux X 𝒳 hsupp 𝒳.card 𝒳 le_rfl Finset.Subset.rfl
  exact ⟨L, inv.part_nonempty, inv.part_subset, inv.pairwise_disjoint, inv.cover,
    inv.fixed_on_coords, inv.dense_rest, inv.minEntropy_ge, inv.empty_coords_last⟩

end Papers.lipics_icalp_2019_35

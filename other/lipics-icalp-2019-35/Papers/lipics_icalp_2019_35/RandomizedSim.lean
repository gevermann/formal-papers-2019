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
public import Papers.lipics_icalp_2019_35.CouplingAux

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Simulation for Inner-Product Lifting

This module formalizes Section 4.1 of Chattopadhyay, Filmus, Koroth, Meir, and Pitassi,
*Query-To-Communication Lifting for BPP Using Inner Product* (ICALP 2019):

1. `bindTreePMF` and `expectedCostPMF`: monadic composition of decision trees over `PMF` and
   additivity of expected query cost.
2. `SimState` and `initState`: `ρ`-structured simulation state.
3. `restoreLoop`, `simStep`, and `simTree`: the randomized inner density-restoration loop,
   one-bit protocol simulation, and full protocol simulation, parameterized by abort thresholds
   `τ_bit` and `τ_tail`.
-/

public section

namespace Papers.lipics_icalp_2019_35

open Cslib Cslib.BitString Cslib.Probability
open scoped BigOperators Cslib.Probability.PMF ENNReal Finset

/-! ### 1. `bindTreePMF` and `expectedCostPMF` -/

/-- Compose a randomized decision tree returning `Option α` with a continuation `α → PMF (...)`
by grafting the sampled subtrees at `some a` leaves and preserving `none` failure leaves. -/
@[expose] noncomputable def bindTreePMF {ι α β : Type*} :
    DecisionTree ι (Option α) →
      (α → PMF (DecisionTree ι (Option β))) →
      PMF (DecisionTree ι (Option β))
  | .leaf none, _ => PMF.pure (.leaf none)
  | .leaf (some a), k => k a
  | .node i t₀ t₁, k =>
      (bindTreePMF t₀ k).bind fun u₀ =>
        (bindTreePMF t₁ k).map fun u₁ => .node i u₀ u₁

theorem bindTreePMF_support_finite {ι α β : Type*} (t : DecisionTree ι (Option α))
    (k : α → PMF (DecisionTree ι (Option β))) (hk : ∀ a, (k a).support.Finite) :
    (bindTreePMF t k).support.Finite := by
  induction t with
  | leaf opt => cases opt <;> simp [bindTreePMF, hk]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [bindTreePMF, PMF.support_bind]
    refine ih₀.biUnion fun u₀ _ => ?_
    rw [PMF.support_map]; exact ih₁.image (DecisionTree.node i u₀)

theorem bindTreePMF_map_eval {ι α β : Type*} (t : DecisionTree ι (Option α))
    (k : α → PMF (DecisionTree ι (Option β))) (z : ι → Bool) :
    (bindTreePMF t k).map (·.eval z) =
      match t.eval z with
      | none => PMF.pure none
      | some a => (k a).map (·.eval z) := by
  induction t with
  | leaf opt => cases opt <;> simp [bindTreePMF]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [bindTreePMF, PMF.map_bind, PMF.map_comp, Function.comp_def,
      DecisionTree.eval_node]
    cases hz : z i
    · simp only [Bool.cond_false]
      have hconst : ∀ u₀ : DecisionTree ι (Option β),
          ((bindTreePMF t₁ k).map fun _ => u₀.eval z) = PMF.pure (u₀.eval z) :=
        fun u₀ => PMF.map_const _ _
      simp_rw [hconst]
      change (bindTreePMF t₀ k).map (fun a => a.eval z) = _
      exact ih₀
    · simp only [Bool.cond_true, PMF.bind_const]; exact ih₁

/-- Expected number of queries executed on input `z` under a distribution over decision trees. -/
@[expose] noncomputable def expectedCostPMF {ι γ : Type*} (μ : PMF (DecisionTree ι γ))
    (z : ι → Bool) : ℝ :=
  ∑' u, (μ u).toReal * (u.cost z : ℝ)

theorem tsum_toReal_mul_of_finite {α : Type*} (μ : PMF α) (hfin : μ.support.Finite)
    (f : α → ℝ) :
    ∑' a, (μ a).toReal * f a = ∑ a ∈ hfin.toFinset, (μ a).toReal * f a := by
  refine tsum_eq_sum fun a ha => ?_
  rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at ha; simp [ha]

theorem tsum_bind_toReal_mul {α β : Type*} (p : PMF α) (k : α → PMF β)
    (hp : p.support.Finite) (hk : ∀ a ∈ p.support, (k a).support.Finite) (f : β → ℝ) :
    ∑' b, ((p.bind k) b).toReal * f b =
      ∑' a, (p a).toReal * ∑' b, (k a b).toReal * f b := by
  classical
  have hbind_fin : (p.bind k).support.Finite := by
    rw [PMF.support_bind]; exact hp.biUnion fun a ha => hk a ha
  rw [tsum_toReal_mul_of_finite (p.bind k) hbind_fin, tsum_toReal_mul_of_finite p hp]
  have hterm (b : β) :
      ((p.bind k) b).toReal = ∑ a ∈ hp.toFinset, (p a).toReal * (k a b).toReal := by
    rw [PMF.bind_apply]
    have hsum_enn : ∑' a, p a * k a b = ∑ a ∈ hp.toFinset, p a * k a b := by
      refine tsum_eq_sum fun a ha => ?_
      rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at ha; simp [ha]
    rw [hsum_enn, ENNReal.toReal_sum (fun a _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    exact Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
  simp_rw [hterm, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_supp : a ∈ p.support := (Set.Finite.mem_toFinset hp).mp ha
  rw [tsum_toReal_mul_of_finite (k a) (hk a ha_supp)]
  have hsub : (hk a ha_supp).toFinset ⊆ hbind_fin.toFinset := by
    intro b hb; rw [Set.Finite.mem_toFinset] at hb ⊢
    rw [PMF.support_bind]; exact Set.mem_biUnion ha_supp hb
  have hsum_eq : ∑ b ∈ hbind_fin.toFinset, (p a).toReal * (k a b).toReal * f b =
      ∑ b ∈ (hk a ha_supp).toFinset, (p a).toReal * (k a b).toReal * f b := by
    refine (Finset.sum_subset hsub fun b _ hb => ?_).symm
    rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hb; simp [hb]
  rw [hsum_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring

theorem tsum_map_toReal_mul {α β : Type*} (p : PMF α) (hp : p.support.Finite)
    (g : α → β) (f : β → ℝ) :
    ∑' b, ((p.map g) b).toReal * f b = ∑' a, (p a).toReal * f (g a) := by
  rw [← PMF.bind_pure_comp]
  change ∑' b, ((p.bind fun a => PMF.pure (g a)) b).toReal * f b = _
  rw [tsum_bind_toReal_mul p (fun a => PMF.pure (g a)) hp (fun _ _ => by simp) f]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (g a)]; · simp
  · intro b hb; simp [PMF.pure_apply, hb]

theorem expectedCostPMF_bindTreePMF {ι α β : Type*} (t : DecisionTree ι (Option α))
    (k : α → PMF (DecisionTree ι (Option β))) (hk : ∀ a, (k a).support.Finite)
    (z : ι → Bool) :
    expectedCostPMF (bindTreePMF t k) z =
      (t.cost z : ℝ) + match t.eval z with | none => 0 | some a => expectedCostPMF (k a) z := by
  induction t with
  | leaf opt =>
    cases opt with
    | none =>
      simp only [bindTreePMF, expectedCostPMF, DecisionTree.cost_leaf, DecisionTree.eval_leaf,
        Nat.cast_zero, zero_add]
      rw [tsum_eq_single (DecisionTree.leaf none)]; · simp
      · intro u hu; simp [PMF.pure_apply, hu]
    | some a => simp [bindTreePMF, DecisionTree.cost_leaf, DecisionTree.eval_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    have hfin₀ : (bindTreePMF t₀ k).support.Finite := bindTreePMF_support_finite t₀ k hk
    have hfin₁ : (bindTreePMF t₁ k).support.Finite := bindTreePMF_support_finite t₁ k hk
    simp only [bindTreePMF, expectedCostPMF]
    rw [tsum_bind_toReal_mul (bindTreePMF t₀ k) _ hfin₀ (fun u₀ _ => by
      rw [PMF.support_map]; exact hfin₁.image _)]
    have hinner (u₀ : DecisionTree ι (Option β)) :
        ∑' u, (((bindTreePMF t₁ k).map fun u₁ => DecisionTree.node i u₀ u₁) u).toReal *
            (u.cost z : ℝ) =
          cond (z i) (expectedCostPMF (bindTreePMF t₁ k) z) (u₀.cost z : ℝ) + 1 := by
      rw [tsum_map_toReal_mul (bindTreePMF t₁ k) hfin₁]
      cases hz : z i
      · simp only [DecisionTree.cost_node, hz, Bool.cond_false, Nat.cast_add, Nat.cast_one]
        rw [tsum_mul_right, Cslib.Probability.PMF.tsum_toReal, one_mul]
      · simp only [DecisionTree.cost_node, hz, Bool.cond_true, Nat.cast_add, Nat.cast_one]
        rw [tsum_toReal_mul_of_finite (bindTreePMF t₁ k) hfin₁ (fun u₁ => (u₁.cost z : ℝ) + 1)]
        simp_rw [mul_add, mul_one]; rw [Finset.sum_add_distrib]
        have hsum1 : ∑ u₁ ∈ hfin₁.toFinset, ((bindTreePMF t₁ k) u₁).toReal = 1 := by
          have h1 : (∑' u₁, ((bindTreePMF t₁ k) u₁).toReal) =
              ∑ u₁ ∈ hfin₁.toFinset, ((bindTreePMF t₁ k) u₁).toReal :=
            tsum_eq_sum fun u₁ hu₁ => by
              rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hu₁; simp [hu₁]
          rw [← h1]; exact Cslib.Probability.PMF.tsum_toReal _
        rw [hsum1,
          ← tsum_toReal_mul_of_finite (bindTreePMF t₁ k) hfin₁ (fun u₁ => (u₁.cost z : ℝ))]
        rfl
    simp_rw [hinner]
    cases hz : z i
    · simp only [Bool.cond_false, DecisionTree.cost_node, DecisionTree.eval_node, hz,
        Nat.cast_add, Nat.cast_one]
      rw [tsum_toReal_mul_of_finite (bindTreePMF t₀ k) hfin₀ (fun u₀ => (u₀.cost z : ℝ) + 1)]
      simp_rw [mul_add, mul_one]; rw [Finset.sum_add_distrib]
      have hsum0 : ∑ u₀ ∈ hfin₀.toFinset, ((bindTreePMF t₀ k) u₀).toReal = 1 := by
        have h0 : (∑' u₀, ((bindTreePMF t₀ k) u₀).toReal) =
            ∑ u₀ ∈ hfin₀.toFinset, ((bindTreePMF t₀ k) u₀).toReal :=
          tsum_eq_sum fun u₀ hu₀ => by
            rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hu₀; simp [hu₀]
        rw [← h0]; exact Cslib.Probability.PMF.tsum_toReal _
      rw [hsum0,
        ← tsum_toReal_mul_of_finite (bindTreePMF t₀ k) hfin₀ (fun u₀ => (u₀.cost z : ℝ))]
      change expectedCostPMF (bindTreePMF t₀ k) z + 1 = _
      rw [ih₀]; simp only [expectedCostPMF]; ring
    · simp only [Bool.cond_true, DecisionTree.cost_node, DecisionTree.eval_node, hz,
        Nat.cast_add, Nat.cast_one]
      rw [tsum_mul_right, Cslib.Probability.PMF.tsum_toReal, one_mul, ih₁]
      simp only [expectedCostPMF]; ring

/-! ### 2. `SimState` and `initState` -/

/-- State maintained by the randomized simulation: current restriction `ρ` and flat sets
`𝒳, 𝒴` whose uniform distributions are `ρ`-structured. -/
@[ext]
structure SimState (n b : ℕ) where
  /-- Current restriction recording queried coordinates. -/
  ρ : Restriction n
  /-- Alice's current candidate set. -/
  𝒳 : Finset (Fin n → BitString b)
  /-- Bob's current candidate set. -/
  𝒴 : Finset (Fin n → BitString b)
  /-- Nonemptiness of Alice's set. -/
  h𝒳 : 𝒳.Nonempty
  /-- Nonemptiness of Bob's set. -/
  h𝒴 : 𝒴.Nonempty
  /-- `ρ`-structuredness invariant. -/
  hStruct : IsRhoStructured ρ (PMF.uniformOfFinset 𝒳 h𝒳) (PMF.uniformOfFinset 𝒴 h𝒴)

private noncomputable instance instFintypeSimState (n b : ℕ) : Fintype (SimState n b) := by
  classical
  have hfin : Finite (SimState n b) :=
    Finite.of_injective (fun s : SimState n b => (s.ρ, s.𝒳, s.𝒴)) fun s₁ s₂ h => by
      rcases Prod.mk.inj h with ⟨hρ, hrest⟩
      rcases Prod.mk.inj hrest with ⟨h𝒳, h𝒴⟩
      exact SimState.ext hρ h𝒳 h𝒴
  exact Fintype.ofFinite _

theorem isDeltaDenseOn_univ_of_univ (n b : ℕ) (J : Finset (Fin n)) :
    IsDeltaDenseOn b 0.9 J (PMF.uniformOfFinset Finset.univ Finset.univ_nonempty) := by
  rw [isDeltaDenseOn_iff_mass_le]; intro I _ α; rw [projPMF_uniformOfFinset_toReal]
  have hU : (PMF.uniformOfFinset (Finset.univ : Finset (Fin n → BitString b))
      Finset.univ_nonempty) = PMF.uniformOfFintype (Fin n → BitString b) := rfl
  have hproj : projPMF (PMF.uniformOfFintype (Fin n → BitString b)) I =
      PMF.uniformOfFintype (I → BitString b) :=
    Cslib.Probability.PMF.uniformOfFintype_pi_map_restrict I
  have hval : (projPMF (PMF.uniformOfFinset (Finset.univ : Finset (Fin n → BitString b))
      Finset.univ_nonempty) I α).toReal = (2 : ℝ) ^ (-((b : ℝ) * (I.card : ℝ))) := by
    rw [hU, hproj, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    have hcard : Fintype.card (I → BitString b) = 2 ^ (b * I.card) := by
      simp [BitString, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num)]
    push_cast; rfl
  rw [projPMF_uniformOfFinset_toReal] at hval; rw [hval]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hb0 : (0 : ℝ) ≤ (b : ℝ) * (I.card : ℝ) := by positivity
  nlinarith

/-- Initial simulation state with empty restriction and full sets `Λ^n × Λ^n`. -/
@[expose] def initState (n b : ℕ) : SimState n b where
  ρ := PartialAssignment.empty
  𝒳 := Finset.univ
  𝒴 := Finset.univ
  h𝒳 := Finset.univ_nonempty
  h𝒴 := Finset.univ_nonempty
  hStruct :=
    { X_dense := isDeltaDenseOn_univ_of_univ n b _
      Y_dense := isDeltaDenseOn_univ_of_univ n b _
      fixed_eq := fun _ _ _ _ i hi _ _ => by simp at hi }

@[simp] theorem initState_ρ (n b : ℕ) : (initState n b).ρ = PartialAssignment.empty := rfl
@[simp] theorem initState_𝒳 (n b : ℕ) : (initState n b).𝒳 = Finset.univ := rfl
@[simp] theorem initState_𝒴 (n b : ℕ) : (initState n b).𝒴 = Finset.univ := rfl

/-! ### 3. Density-restoration loop (`restoreLoop`), `simStep`, and `simTree` -/

theorem rpow_neg_001_mul_le_inv_cube {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) :
    (2 : ℝ) ^ (-((0.01 : ℝ) * b)) ≤ 1 / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have hn3 : (n : ℝ) ^ 3 = (2 : ℝ) ^ (3 * Real.logb 2 n) := by
    calc (n : ℝ) ^ 3 = ((2 : ℝ) ^ Real.logb 2 n) ^ (3 : ℕ) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
      _ = (2 : ℝ) ^ (3 * Real.logb 2 n) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  rw [one_div, hn3, ← Real.rpow_neg (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem rpow_neg_046_mul_le_inv_sq {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) :
    (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ 1 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have hn2 : (n : ℝ) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 n) := by
    calc (n : ℝ) ^ 2 = ((2 : ℝ) ^ Real.logb 2 n) ^ (2 : ℕ) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
      _ = (2 : ℝ) ^ (2 * Real.logb 2 n) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  rw [one_div, hn2, ← Real.rpow_neg (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem rpow_neg_046_mul_le_rpow_neg_0005 {b : ℕ} :
    (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ (2 : ℝ) ^ (-(0.005 : ℝ) * (b : ℝ)) := by
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  linarith

private theorem isDeltaDenseOn_empty {n b : ℕ} {δ : ℝ} (X : PMF (Fin n → BitString b)) :
    IsDeltaDenseOn b δ ∅ X := by
  rw [isDeltaDenseOn_iff]; intro I hI
  rw [Finset.subset_empty.mp hI]; simpa using PMF.minEntropy_nonneg _

private theorem not_isEtaBadOn_empty {n b : ℕ} (η : ℝ) (Y : PMF (Fin n → BitString b))
    (α : Fin n → BitString b) : ¬ IsEtaBadOn η ∅ Y α := by
  rw [isEtaBadOn_iff]; rintro ⟨I, hI, σ, hbad⟩
  have hI0 : I = ∅ := Finset.subset_empty.mp hI; subst hI0
  rcases hbad with hprob | ⟨hE, hnot⟩
  · have hEv : gadgetEvent (∅ : Finset (Fin n)) α σ = Set.univ :=
      Set.eq_univ_of_forall fun _ i => False.elim (Finset.notMem_empty i.1 i.2)
    have huniv : Y.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply]; simp only [Set.indicator_univ]; exact Y.tsum_coe
    rw [hEv, huniv, ENNReal.toReal_one] at hprob
    simp only [Finset.card_empty, CharP.cast_eq_zero, zero_add] at hprob; norm_num at hprob
  · apply hnot; rw [isDeltaDenseCoords_iff]; intro J hJ
    have hJ0 : J = ∅ := Finset.subset_empty.mp (hJ.trans (by simp)); subst hJ0
    simpa using PMF.minEntropy_nonneg _

theorem filter_bad_nonempty_and_dense {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (ρ : Restriction n) {𝒳 𝒴 𝒳' : Finset (Fin n → BitString b)}
    (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (hX : IsDeltaDenseOn b 0.44 (freeCoords ρ) (PMF.uniformOfFinset 𝒳 h𝒳))
    (hY : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (h𝒳'_mem : ∀ x, x ∈ 𝒳' ↔ x ∈ 𝒳 ∧
      ¬ IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x) :
    ∃ h𝒳' : 𝒳'.Nonempty,
      (𝒳.card : ℝ) / 2 ≤ 𝒳'.card ∧
      ((PMF.uniformOfFinset 𝒳 h𝒳).toOuterMeasure
        {x | IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x}).toReal ≤
          (2 : ℝ) ^ (-((0.01 : ℝ) * b)) ∧
      IsDeltaDenseOn b 0.43 (freeCoords ρ) (PMF.uniformOfFinset 𝒳' h𝒳') := by
  classical
  let badPred := fun x => IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x
  have hbad := prob_isEtaBad_restrict_le hn hb (δX := 0.44) (δY := 0.9) (by norm_num)
    (by norm_num) (freeCoords ρ) hX hY
  have hbad_eq : ((PMF.uniformOfFinset 𝒳 h𝒳).toOuterMeasure {x | badPred x}).toReal =
      ((𝒳.filter badPred).card : ℝ) / (𝒳.card : ℝ) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]; rfl
  rw [hbad_eq] at hbad
  have hbad_half : ((𝒳.filter badPred).card : ℝ) / (𝒳.card : ℝ) ≤ 1 / 2 :=
    hbad.trans (two_rpow_neg_001_mul_le_half hn hb)
  have h𝒳_pos : (0 : ℝ) < 𝒳.card := by exact_mod_cast Finset.card_pos.mpr h𝒳
  have h𝒳'_eq : 𝒳' = 𝒳.filter (fun x => ¬ badPred x) := by ext x; simp [h𝒳'_mem, badPred]
  have hpart : (𝒳'.card : ℝ) + ((𝒳.filter badPred).card : ℝ) = (𝒳.card : ℝ) := by
    rw [h𝒳'_eq]
    have hnat := Finset.card_filter_add_card_filter_not (s := 𝒳) badPred
    have hnat' : (𝒳.filter (fun x => ¬ badPred x)).card + (𝒳.filter badPred).card = 𝒳.card := by
      omega
    exact_mod_cast hnat'
  have hbad_le_half : ((𝒳.filter badPred).card : ℝ) ≤ (𝒳.card : ℝ) / 2 := by
    rw [div_le_iff₀ h𝒳_pos] at hbad_half; linarith
  have hhalf_le : (𝒳.card : ℝ) / 2 ≤ 𝒳'.card := by linarith
  have h𝒳'_pos : (0 : ℝ) < 𝒳'.card := lt_of_lt_of_le (by positivity) hhalf_le
  have h𝒳' : 𝒳'.Nonempty := Finset.card_pos.mp (by exact_mod_cast h𝒳'_pos)
  refine ⟨h𝒳', hhalf_le, by rw [hbad_eq]; exact hbad, ?_⟩
  rw [isDeltaDenseOn_iff_mass_le]; intro I hI α; rw [projPMF_uniformOfFinset_toReal]
  by_cases hI0 : I = ∅
  · subst hI0; simp only [Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
    exact div_le_one_of_le₀
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) h𝒳'_pos.le
  · have hI_ge_one : (1 : ℝ) ≤ I.card :=
      by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI0)
    have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 n := by
      rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
    have hb_ge : (40000 : ℝ) ≤ b := by linarith
    have hfilt_le : (#(𝒳'.filter fun x => I.restrict x = α) : ℝ) ≤
        #(𝒳.filter fun x => I.restrict x = α) := by
      have hsub : 𝒳' ⊆ 𝒳 := fun x hx => (h𝒳'_mem x).mp hx |>.1
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    have hX_mass := (isDeltaDenseOn_iff_mass_le.mp hX) I hI α
    rw [projPMF_uniformOfFinset_toReal] at hX_mass
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (0.01 * (b : ℝ) * (I.card : ℝ)) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (0.01 * (b : ℝ) * (I.card : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          calc (1 : ℝ) ≤ 0.01 * 40000 * 1 := by norm_num
            _ ≤ 0.01 * (b : ℝ) * (I.card : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hb_ge (by norm_num))
                hI_ge_one (by norm_num) (by positivity)
    calc (#(𝒳'.filter fun x => I.restrict x = α) : ℝ) / (𝒳'.card : ℝ)
        ≤ (#(𝒳.filter fun x => I.restrict x = α) : ℝ) / ((𝒳.card : ℝ) / 2) :=
          div_le_div₀ (by positivity) hfilt_le (by positivity) hhalf_le
      _ = 2 * ((#(𝒳.filter fun x => I.restrict x = α) : ℝ) / (𝒳.card : ℝ)) := by ring
      _ ≤ 2 * (2 : ℝ) ^ (-(0.44 * (b : ℝ) * (I.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hX_mass (by norm_num)
      _ ≤ (2 : ℝ) ^ (0.01 * (b : ℝ) * (I.card : ℝ)) *
            (2 : ℝ) ^ (-(0.44 * (b : ℝ) * (I.card : ℝ))) :=
          mul_le_mul_of_nonneg_right h2pow (by positivity)
      _ = (2 : ℝ) ^ (-(0.43 * (b : ℝ) * (I.card : ℝ))) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring

private theorem cond_Y_nonempty_and_dense {n b : ℕ}
    (ρ : Restriction n) {𝒳' 𝒴 : Finset (Fin n → BitString b)}
    (h𝒴 : 𝒴.Nonempty)
    (hnotbad : ∀ x ∈ 𝒳', ¬ IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x)
    {I : Finset (Fin n)} (hI : I ⊆ freeCoords ρ) {α : Fin n → BitString b}
    (hex : ∃ x ∈ 𝒳', ∀ j ∈ I, x j = α j) (z_I : I → Bool) :
    let 𝒴' := 𝒴.filter (fun y => ∀ j : I, innerProdGadget b (α j.1) (y j.1) = z_I j)
    ∃ h𝒴' : 𝒴'.Nonempty,
      IsDeltaDenseOn b 0.44 (freeCoords ρ \ I) (PMF.uniformOfFinset 𝒴' h𝒴') := by
  classical
  intro 𝒴'
  obtain ⟨x₀, hx₀, hx₀α⟩ := hex
  have hnb := hnotbad x₀ hx₀
  rw [isEtaBadOn_iff] at hnb; push Not at hnb
  obtain ⟨hprob, hdense⟩ := hnb I hI z_I
  have hEv : gadgetEvent I x₀ z_I = {y | ∀ j : I, innerProdGadget b (α j.1) (y j.1) = z_I j} := by
    ext y; change (∀ j : I, _) ↔ (∀ j : I, _)
    refine forall_congr' fun j => ?_; rw [hx₀α j.1 j.2]
  rw [hEv] at hprob
  have hpos : 0 < ((PMF.uniformOfFinset 𝒴 h𝒴).toOuterMeasure
      {y | ∀ j : I, innerProdGadget b (α j.1) (y j.1) = z_I j}).toReal :=
    lt_of_lt_of_le (by positivity) hprob
  obtain ⟨y₀, hy₀_mem, hy₀_supp⟩ :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hpos
  rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hy₀_supp
  have h𝒴' : 𝒴'.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀_supp, hy₀_mem⟩⟩
  refine ⟨h𝒴', ?_⟩
  have hE_supp : ∃ y ∈ gadgetEvent I x₀ z_I, y ∈ (PMF.uniformOfFinset 𝒴 h𝒴).support :=
    ⟨y₀, (Set.ext_iff.mp hEv y₀).mpr hy₀_mem,
      (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff h𝒴 _).mpr hy₀_supp⟩
  have hdc := hdense hE_supp
  have hfilter_eq :
      (PMF.uniformOfFinset 𝒴 h𝒴).filter (gadgetEvent I x₀ z_I) hE_supp =
        PMF.uniformOfFinset 𝒴' h𝒴' := by
    ext y
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      Cslib.Probability.PMF.filter_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal,
      Cslib.Probability.PMF.uniformOfFinset_apply, Cslib.Probability.PMF.uniformOfFinset_apply]
    have hfilt_eq : 𝒴.filter (· ∈ gadgetEvent I x₀ z_I) = 𝒴' := by ext y'; simp [𝒴', hEv]
    rw [hfilt_eq]
    by_cases hy : y ∈ 𝒴
    · by_cases hyE : y ∈ gadgetEvent I x₀ z_I
      · have hy' : y ∈ 𝒴' := Finset.mem_filter.mpr ⟨hy, (Set.ext_iff.mp hEv y).mp hyE⟩
        simp only [hyE, ↓reduceIte, hy, hy']
        rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
        field_simp
      · have hy' : y ∉ 𝒴' := fun h => hyE ((Set.ext_iff.mp hEv y).mpr (Finset.mem_filter.mp h).2)
        simp [hyE, hy']
    · have hy' : y ∉ 𝒴' := fun h => hy (Finset.mem_filter.mp h).1
      simp only [hy, ↓reduceIte, ENNReal.toReal_zero, hy']; split_ifs <;> simp
  rw [hfilter_eq] at hdc; rw [isDeltaDenseOn_iff]; intro J hJ
  have hle : (0.44 : ℝ) * (b : ℝ) * (J.card : ℝ) ≤ (0.9 / 2.01 : ℝ) * (b : ℝ) * (J.card : ℝ) := by
    have hb0 : (0 : ℝ) ≤ (b : ℝ) * (J.card : ℝ) := by positivity
    nlinarith
  refine hle.trans ?_
  have h1 := (isDeltaDenseCoords_iff.mp hdc) J hJ
  have hmap :
      projPMFCoords ((PMF.uniformOfFinset 𝒴' h𝒴').map (freeCoords ρ \ I).restrict) J hJ =
        projPMF (PMF.uniformOfFinset 𝒴' h𝒴') J := by
    change ((PMF.uniformOfFinset 𝒴' h𝒴').map (freeCoords ρ \ I).restrict).map
        (fun x i => x ⟨i.1, hJ i.2⟩) = (PMF.uniformOfFinset 𝒴' h𝒴').map J.restrict
    rw [PMF.map_comp]; rfl
  rwa [hmap] at h1

private theorem freeCoords_assign {n : ℕ} (ρ : Restriction n) (I : Finset (Fin n))
    (f : Fin n → Bool) : freeCoords (ρ.assign I f) = freeCoords ρ \ I := by
  change PartialAssignment.free (ρ.assign I f) = PartialAssignment.free ρ \ I
  exact PartialAssignment.free_assign ρ I f

private theorem restoreLoop_rec_measure_lt {n b : ℕ} (ρ : Restriction n)
    {I : Finset (Fin n)} (hI_sub : I ⊆ freeCoords ρ)
    {𝒴 𝒴' : Finset (Fin n → BitString b)} (h𝒴 : 𝒴.Nonempty) (h𝒴' : 𝒴'.Nonempty)
    (hY : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (hY'_eq : I = ∅ → 𝒴' = 𝒴) (z_I : I → Bool)
    (hnot : ¬ IsDeltaDenseOn b 0.9
      (freeCoords (ρ.assign I (fun j => if h : j ∈ I then z_I ⟨j, h⟩ else false)))
      (PMF.uniformOfFinset 𝒴' h𝒴')) :
    (freeCoords (ρ.assign I (fun j => if h : j ∈ I then z_I ⟨j, h⟩ else false))).card <
      (freeCoords ρ).card := by
  have hfree : freeCoords (ρ.assign I (fun j => if h : j ∈ I then z_I ⟨j, h⟩ else false)) =
      freeCoords ρ \ I := freeCoords_assign ρ I _
  rw [hfree]
  have hI_ne : I.Nonempty := by
    by_contra hI0; rw [Finset.not_nonempty_iff_eq_empty] at hI0; apply hnot
    rw [hfree, hI0, Finset.sdiff_empty]
    have hEq : PMF.uniformOfFinset 𝒴' h𝒴' = PMF.uniformOfFinset 𝒴 h𝒴 := by
      congr 1; exact hY'_eq hI0
    rw [hEq]; exact hY
  exact Finset.card_lt_card (Finset.sdiff_ssubset hI_sub hI_ne)

private theorem restoreLoop_fix_invariant {n b : ℕ} (ρ : Restriction n)
    {𝒳 𝒳_i 𝒴 𝒴' : Finset (Fin n → BitString b)} (hsub : 𝒳_i ⊆ 𝒳)
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v)
    {I : Finset (Fin n)} {α : Fin n → BitString b}
    (hα : ∀ x ∈ 𝒳_i, ∀ j ∈ I, x j = α j) (z_I : I → Bool) (h𝒴'_sub : 𝒴' ⊆ 𝒴)
    (h𝒴'_cond : ∀ y ∈ 𝒴', ∀ j : I, innerProdGadget b (α j.1) (y j.1) = z_I j) :
    let ρ' := ρ.assign I (fun j => if h : j ∈ I then z_I ⟨j, h⟩ else false)
    ∀ y ∈ 𝒴', ∀ x ∈ 𝒳_i, ∀ j ∈ fixCoords ρ', ∀ v : Bool,
      ρ' j = some v → innerProdGadget b (y j) (x j) = v := by
  intro ρ' y hy x hx j _ v hv
  by_cases hj : j ∈ I
  · have hv' : v = z_I ⟨j, hj⟩ := by
      have : ρ' j = some (z_I ⟨j, hj⟩) := by simp [ρ', hj]
      rw [this] at hv; exact Option.some.inj hv.symm
    subst hv'
    rw [innerProdGadget_apply, dotProduct_comm, ← innerProdGadget_apply, hα x hx j hj]
    exact h𝒴'_cond y hy ⟨j, hj⟩
  · have hρj : ρ j = some v := by simpa [ρ', PartialAssignment.assign_of_notMem hj] using hv
    have hj_fix : j ∈ fixCoords ρ := mem_fixCoords.mpr (by simp [hρj])
    rw [innerProdGadget_apply, dotProduct_comm, ← innerProdGadget_apply]
    exact hfix x (hsub hx) y (h𝒴'_sub hy) j hj_fix v hρj

/-- Index of the unique piece in `pieces` containing `x` (defaulting to `0` if none). -/
@[expose] noncomputable def pieceOf {n b : ℕ} {F : Finset (Fin n)}
    (pieces : List (ProjDensityPiece n b F)) (hlen : 0 < pieces.length)
    (x : Fin n → BitString b) : Fin pieces.length := by
  classical
  exact if h : ∃ i : Fin pieces.length, x ∈ (pieces[i]).part then h.choose else ⟨0, hlen⟩

theorem pieceOf_eq_iff {n b : ℕ} {F : Finset (Fin n)}
    {pieces : List (ProjDensityPiece n b F)} {𝒳' : Finset (Fin n → BitString b)}
    (hpieces : IsProjDensityPartition F 𝒳' pieces) (hlen : 0 < pieces.length)
    {x : Fin n → BitString b} (hx : x ∈ 𝒳') (i : Fin pieces.length) :
    pieceOf pieces hlen x = i ↔ x ∈ (pieces[i]).part := by
  classical
  have hex : ∃ j : Fin pieces.length, x ∈ (pieces[j]).part := (hpieces.mem_iff x).mp hx
  simp only [pieceOf, hex, ↓reduceDIte]
  constructor
  · intro h; rw [← h]; exact hex.choose_spec
  · intro hi; by_contra hne
    have hdisj : Disjoint (pieces[hex.choose]).part (pieces[i]).part := by
      have hp := List.pairwise_iff_getElem.mp hpieces.pairwise_disjoint
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hp hex.choose.1 i.1 hex.choose.2 i.2 hlt
      · exact (hp i.1 hex.choose.1 i.2 hex.choose.2 hgt).symm
    exact Finset.disjoint_left.mp hdisj hex.choose_spec hi

/-- Complete decision tree querying coordinates in `I` and returning `some (I.restrict z)`. -/
@[expose] noncomputable def graftQueryTree {n : ℕ} (I : Finset (Fin n)) :
    DecisionTree (Fin n) (Option (I → Bool)) :=
  DecisionTree.graft I.toList (fun z => .leaf (some (I.restrict z))) (fun _ => false)

theorem eval_graftQueryTree {n : ℕ} (I : Finset (Fin n)) (z : Fin n → Bool) :
    (graftQueryTree I).eval z = some (I.restrict z) := by
  rw [graftQueryTree, DecisionTree.eval_graft]
  simp only [DecisionTree.eval_leaf, Option.some.injEq]
  ext ⟨j, hj⟩; simp [Finset.restrict, Finset.mem_toList.mpr hj]

private theorem cost_graft_leaf {ι α : Type*} [DecidableEq ι] (l : List ι) (f : (ι → Bool) → α)
    (g : ι → Bool) (z : ι → Bool) :
    (DecisionTree.graft l (fun x => DecisionTree.leaf (f x)) g).cost z = l.length := by
  induction l generalizing g with
  | nil => simp [DecisionTree.graft]
  | cons i rest ih =>
    simp only [DecisionTree.graft, DecisionTree.cost_node, List.length_cons]
    cases z i <;> simp [ih]

theorem cost_graftQueryTree {n : ℕ} (I : Finset (Fin n)) (z : Fin n → Bool) :
    (graftQueryTree I).cost z = I.card := by
  rw [graftQueryTree, cost_graft_leaf, Finset.length_toList]

/-- Total probability mass of pieces at indices `j ≥ i` under the uniform law on `𝒳'`. -/
@[expose] noncomputable def tailProb {n b : ℕ} {F : Finset (Fin n)}
    (pieces : List (ProjDensityPiece n b F)) (𝒳' : Finset (Fin n → BitString b))
    (i : Fin pieces.length) : ℝ :=
  (∑ j : Fin pieces.length with i ≤ j, ((pieces[j]).part.card : ℝ)) / (𝒳'.card : ℝ)

/-- Construct a `SimState` from `𝒳` and `𝒴`, swapping their roles when `swapped` is `true`. -/
@[expose] def mkSimState {n b : ℕ} (swapped : Bool) (ρ : Restriction n)
    (𝒳 𝒴 : Finset (Fin n → BitString b)) (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (hX : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒳 h𝒳))
    (hY : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v) : SimState n b :=
  if swapped then
    ⟨ρ, 𝒴, 𝒳, h𝒴, h𝒳, {
      X_dense := hY, Y_dense := hX
      fixed_eq := fun y hy x hx i hi v hv => by
        rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hy hx
        rw [innerProdGadget_apply, dotProduct_comm, ← innerProdGadget_apply]
        exact hfix x hx y hy i hi v hv }⟩
  else
    ⟨ρ, 𝒳, 𝒴, h𝒳, h𝒴, {
      X_dense := hX, Y_dense := hY
      fixed_eq := fun x hx y hy i hi v hv => by
        rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hy hx
        exact hfix x hx y hy i hi v hv }⟩

theorem restorePieceProps {n b : ℕ} (ρ : Restriction n)
    {𝒳 𝒳' 𝒴 : Finset (Fin n → BitString b)} (h𝒳'_sub : 𝒳' ⊆ 𝒳) (h𝒴 : 𝒴.Nonempty)
    (hY : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v)
    (hnotbad : ∀ x ∈ 𝒳', ¬ IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x)
    {pieces : List (ProjDensityPiece n b (freeCoords ρ))}
    (hpieces : IsProjDensityPartition (freeCoords ρ) 𝒳' pieces)
    (i : Fin pieces.length) (z_I : (pieces[i]).coords → Bool) :
    let I := (pieces[i]).coords
    let α := (pieces[i]).assign
    let ρ' := ρ.assign I (fun j => if h : j ∈ I then z_I ⟨j, h⟩ else false)
    let 𝒴' := 𝒴.filter (fun y => ∀ j : I, innerProdGadget b (α j.1) (y j.1) = z_I j)
    ∃ h𝒴' : 𝒴'.Nonempty,
      IsDeltaDenseOn b 0.44 (freeCoords ρ') (PMF.uniformOfFinset 𝒴' h𝒴') ∧
      IsDeltaDenseOn b 0.9 (freeCoords ρ')
        (PMF.uniformOfFinset (pieces[i]).part (hpieces.part_nonempty i)) ∧
      (∀ y ∈ 𝒴', ∀ x ∈ (pieces[i]).part, ∀ j ∈ fixCoords ρ', ∀ v : Bool,
        ρ' j = some v → innerProdGadget b (y j) (x j) = v) ∧
      (¬ IsDeltaDenseOn b 0.9 (freeCoords ρ') (PMF.uniformOfFinset 𝒴' h𝒴') →
        (freeCoords ρ').card < (freeCoords ρ).card) := by
  classical
  intro I α ρ' 𝒴'
  have hex : ∃ x ∈ 𝒳', ∀ j ∈ I, x j = α j := by
    obtain ⟨x₀, hx₀⟩ := hpieces.part_nonempty i
    exact ⟨x₀, hpieces.part_subset i hx₀, hpieces.fixed_on_coords i x₀ hx₀⟩
  have hcondY := cond_Y_nonempty_and_dense ρ h𝒴 hnotbad (hpieces.coords_subset i) hex z_I
  refine ⟨hcondY.choose, ?_, ?_, ?_, ?_⟩
  · rw [freeCoords_assign]; exact hcondY.choose_spec
  · rw [freeCoords_assign]; exact hpieces.dense_sdiff i
  · exact restoreLoop_fix_invariant ρ ((hpieces.part_subset i).trans h𝒳'_sub) hfix
      (hpieces.fixed_on_coords i) z_I (Finset.filter_subset _ _)
      (fun y hy => (Finset.mem_filter.mp hy).2)
  · exact restoreLoop_rec_measure_lt ρ (hpieces.coords_subset i) h𝒴 hcondY.choose hY
      (fun hI0 => by
        ext y; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _ j; exact False.elim (Finset.notMem_empty j.1 (hI0 ▸ j.2))) z_I

/-- Inner density-restoration loop of Section 4.1 (`restoreLoop`) with tail-abort threshold
`τ_tail`. -/
@[expose] noncomputable def restoreLoop {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (τ_tail : ℝ)
    (swapped : Bool) (ρ : Restriction n)
    (𝒳 𝒴 : Finset (Fin n → BitString b))
    (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (hX : IsDeltaDenseOn b 0.44 (freeCoords ρ) (PMF.uniformOfFinset 𝒳 h𝒳))
    (hY : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v) :
    PMF (DecisionTree (Fin n) (Option (SimState n b))) := by
  classical
  let badPred := fun x => IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x
  let 𝒳' := 𝒳.filter (fun x => ¬ badPred x)
  have hstep1 := filter_bad_nonempty_and_dense hn hb ρ h𝒳 h𝒴 hX hY (fun x => Finset.mem_filter)
  let h𝒳' : 𝒳'.Nonempty := hstep1.choose
  have h𝒳'_sub : 𝒳' ⊆ 𝒳 := Finset.filter_subset _ _
  have hfix' : ∀ x ∈ 𝒳', ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v := fun x hx y hy => hfix x (h𝒳'_sub hx) y hy
  by_cases hdenseX : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒳' h𝒳')
  · exact PMF.pure (.leaf (some (mkSimState swapped ρ 𝒳' 𝒴 h𝒳' h𝒴 hdenseX hY hfix')))
  · let pieces := (exists_projDensityPartition (freeCoords ρ) 𝒳').choose
    have hpieces : IsProjDensityPartition (freeCoords ρ) 𝒳' pieces :=
      (exists_projDensityPartition (freeCoords ρ) 𝒳').choose_spec
    have hlen : 0 < pieces.length := by
      obtain ⟨x₀, hx₀⟩ := h𝒳'; obtain ⟨i₀, _⟩ := (hpieces.mem_iff x₀).mp hx₀
      exact Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i₀))
    let piecePMF : PMF (Fin pieces.length) := (PMF.uniformOfFinset 𝒳' h𝒳').map (pieceOf pieces hlen)
    refine piecePMF.bind fun i => ?_
    by_cases _htail : tailProb pieces 𝒳' i < τ_tail
    · exact PMF.pure (.leaf none)
    · refine bindTreePMF (graftQueryTree (pieces[i]).coords) fun z_I => ?_
      have hnotbad : ∀ x ∈ 𝒳',
          ¬ IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x :=
        fun x hx => (Finset.mem_filter.mp hx).2
      have hp := restorePieceProps ρ h𝒳'_sub h𝒴 hY hfix hnotbad hpieces i z_I
      let ρ' := ρ.assign (pieces[i]).coords
        (fun j => if h : j ∈ (pieces[i]).coords then z_I ⟨j, h⟩ else false)
      let 𝒴' := 𝒴.filter (fun y =>
        ∀ j : (pieces[i]).coords, innerProdGadget b ((pieces[i]).assign j.1) (y j.1) = z_I j)
      by_cases hdenseY : IsDeltaDenseOn b 0.9 (freeCoords ρ') (PMF.uniformOfFinset 𝒴' hp.choose)
      · exact PMF.pure (.leaf (some (mkSimState (!swapped) ρ' 𝒴' (pieces[i]).part hp.choose
          (hpieces.part_nonempty i) hdenseY hp.choose_spec.2.1 hp.choose_spec.2.2.1)))
      · have _hdec := hp.choose_spec.2.2.2 hdenseY
        exact restoreLoop hn hb τ_tail (!swapped) ρ' 𝒴' (pieces[i]).part hp.choose
          (hpieces.part_nonempty i) hp.choose_spec.1 hp.choose_spec.2.1 hp.choose_spec.2.2.1
termination_by (freeCoords ρ).card

theorem restoreLoop_support_finite {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (τ_tail : ℝ)
    (swapped : Bool) (ρ : Restriction n)
    (𝒳 𝒴 : Finset (Fin n → BitString b))
    (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (hX : IsDeltaDenseOn b 0.44 (freeCoords ρ) (PMF.uniformOfFinset 𝒳 h𝒳))
    (hY : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v) :
    (restoreLoop hn hb τ_tail swapped ρ 𝒳 𝒴 h𝒳 h𝒴 hX hY hfix).support.Finite := by
  classical
  fun_induction restoreLoop hn hb τ_tail swapped ρ 𝒳 𝒴 h𝒳 h𝒴 hX hY hfix with
  | case1 => simp
  | case2 swapped ρ 𝒳 𝒴 h𝒳 h𝒴 hX hY hfix _badPred 𝒳' _hstep1 _h𝒳' h𝒳'_sub _hfix' _hdenseX
      pieces hpieces _hlen piecePMF ih =>
    rw [PMF.support_bind]
    refine Set.Finite.biUnion (Set.finite_univ.subset (Set.subset_univ _)) ?_
    intro i _; dsimp only; split; · simp
    · rename_i htail
      refine bindTreePMF_support_finite _ _ fun z_I => ?_
      split; · simp
      · rename_i hY'; exact ih i z_I hY'

theorem filter_bit_nonempty_and_dense {n b : ℕ} {τ_bit : ℝ}
    (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (F : Finset (Fin n)) {S : Finset (Fin n → BitString b)} (hS : S.Nonempty)
    (hS_dense : IsDeltaDenseOn b 0.9 F (PMF.uniformOfFinset S hS))
    (send : (Fin n → BitString b) → Bool) (bit : Bool)
    (hprob : τ_bit ≤ (((PMF.uniformOfFinset S hS).map send) bit).toReal) :
    let S' := S.filter (fun s => send s = bit)
    ∃ hS' : S'.Nonempty, IsDeltaDenseOn b 0.44 F (PMF.uniformOfFinset S' hS') := by
  classical
  intro S'
  have hS_pos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hτ_pos : (0 : ℝ) < τ_bit := lt_of_lt_of_le (by positivity) hτ_bit
  have hmap : (((PMF.uniformOfFinset S hS).map send) bit).toReal =
      (S'.card : ℝ) / (S.card : ℝ) := by
    rw [← _root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
    simp only [Set.mem_preimage, Set.mem_singleton_iff]; rfl
  rw [hmap] at hprob
  have hS'_pos : (0 : ℝ) < S'.card := by
    rw [le_div_iff₀ hS_pos] at hprob; exact lt_of_lt_of_le (mul_pos hτ_pos hS_pos) hprob
  refine ⟨Finset.card_pos.mp (by exact_mod_cast hS'_pos), ?_⟩
  rw [isDeltaDenseOn_iff_mass_le]; intro I hI α; rw [projPMF_uniformOfFinset_toReal]
  by_cases hI0 : I = ∅
  · subst hI0; simp only [Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
    exact div_le_one_of_le₀
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hS'_pos.le
  · have hI_ge_one : (1 : ℝ) ≤ I.card :=
      by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI0)
    have hfilt_le : (#(S'.filter fun x => I.restrict x = α) : ℝ) ≤
        #(S.filter fun x => I.restrict x = α) := by
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have hS_mass := (isDeltaDenseOn_iff_mass_le.mp hS_dense) I hI α
    rw [projPMF_uniformOfFinset_toReal] at hS_mass
    have hcard_ge : τ_bit * (S.card : ℝ) ≤ S'.card := (le_div_iff₀ hS_pos).mp hprob
    have hinv_le : τ_bit⁻¹ ≤ (2 : ℝ) ^ (0.46 * (b : ℝ) * (I.card : ℝ)) := by
      calc τ_bit⁻¹ ≤ ((2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)))⁻¹ :=
            inv_anti₀ (by positivity) hτ_bit
        _ = (2 : ℝ) ^ ((0.46 : ℝ) * (b : ℝ)) := by
            rw [show -(0.46 : ℝ) * (b : ℝ) = -((0.46 : ℝ) * (b : ℝ)) by ring,
              Real.rpow_neg (by norm_num), inv_inv]
        _ ≤ (2 : ℝ) ^ (0.46 * (b : ℝ) * (I.card : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            nlinarith
    calc (#(S'.filter fun x => I.restrict x = α) : ℝ) / (S'.card : ℝ)
        ≤ (#(S.filter fun x => I.restrict x = α) : ℝ) / (τ_bit * (S.card : ℝ)) :=
          div_le_div₀ (by positivity) hfilt_le (mul_pos hτ_pos hS_pos) hcard_ge
      _ = τ_bit⁻¹ * ((#(S.filter fun x => I.restrict x = α) : ℝ) / (S.card : ℝ)) := by
          field_simp
      _ ≤ (2 : ℝ) ^ (0.46 * (b : ℝ) * (I.card : ℝ)) *
            (2 : ℝ) ^ (-(0.9 * (b : ℝ) * (I.card : ℝ))) :=
          mul_le_mul hinv_le hS_mass (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (-(0.44 * (b : ℝ) * (I.card : ℝ))) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring

theorem simStep_dir_hfix {n b : ℕ} (aliceSpeaks : Bool) (st : SimState n b) :
    let speaker := if aliceSpeaks then st.𝒳 else st.𝒴
    let other := if aliceSpeaks then st.𝒴 else st.𝒳
    ∀ x ∈ speaker, ∀ y ∈ other, ∀ i ∈ fixCoords st.ρ, ∀ v : Bool,
      st.ρ i = some v → innerProdGadget b (x i) (y i) = v := by
  intro speaker other x hx y hy i hi v hv
  cases aliceSpeaks
  · simp only [speaker, other, Bool.false_eq_true, ↓reduceIte] at hx hy
    rw [innerProdGadget_apply, dotProduct_comm, ← innerProdGadget_apply]
    exact st.hStruct.fixed_eq y
      ((Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _).mpr hy) x
      ((Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _).mpr hx) i hi v hv
  · simp only [speaker, other, ↓reduceIte] at hx hy
    exact st.hStruct.fixed_eq x
      ((Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _).mpr hx) y
      ((Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _).mpr hy) i hi v hv

/-- Simulate one communication bit of the protocol starting from `st`, with bit-abort threshold
`τ_bit` and tail-abort threshold `τ_tail`. -/
@[expose] noncomputable def simStep {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (τ_bit τ_tail : ℝ) (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (aliceSpeaks : Bool) (sendX : (Fin n → BitString b) → Bool)
    (sendY : (Fin n → BitString b) → Bool) (st : SimState n b) :
    PMF (DecisionTree (Fin n) (Option (Bool × SimState n b))) := by
  classical
  let speaker := if aliceSpeaks then st.𝒳 else st.𝒴
  let other := if aliceSpeaks then st.𝒴 else st.𝒳
  let hspeaker : speaker.Nonempty := if h : aliceSpeaks then by simpa [speaker, h] using st.h𝒳
    else by simpa [speaker, h] using st.h𝒴
  let hother : other.Nonempty := if h : aliceSpeaks then by simpa [other, h] using st.h𝒴
    else by simpa [other, h] using st.h𝒳
  let send := if aliceSpeaks then sendX else sendY
  let bitPMF : PMF Bool := (PMF.uniformOfFinset speaker hspeaker).map send
  refine bitPMF.bind fun bit => ?_
  by_cases hbit : (bitPMF bit).toReal < τ_bit
  · exact PMF.pure (.leaf none)
  · have hsp_dense : IsDeltaDenseOn b 0.9 (freeCoords st.ρ)
        (PMF.uniformOfFinset speaker hspeaker) := by
      cases aliceSpeaks; · simpa [speaker] using st.hStruct.Y_dense
      · simpa [speaker] using st.hStruct.X_dense
    have hoth_dense : IsDeltaDenseOn b 0.9 (freeCoords st.ρ)
        (PMF.uniformOfFinset other hother) := by
      cases aliceSpeaks; · simpa [other] using st.hStruct.X_dense
      · simpa [other] using st.hStruct.Y_dense
    have hfb := filter_bit_nonempty_and_dense hτ_bit (freeCoords st.ρ) hspeaker hsp_dense send bit
      (not_lt.mp hbit)
    let speaker' := speaker.filter (fun s => send s = bit)
    have hfix' : ∀ x ∈ speaker', ∀ y ∈ other, ∀ i ∈ fixCoords st.ρ, ∀ v : Bool,
        st.ρ i = some v → innerProdGadget b (x i) (y i) = v := fun x hx y hy =>
      simStep_dir_hfix aliceSpeaks st x (Finset.mem_filter.mp hx).1 y hy
    exact (restoreLoop hn hb τ_tail (!aliceSpeaks) st.ρ speaker' other hfb.choose hother
      hfb.choose_spec hoth_dense hfix').map (DecisionTree.map (Option.map (bit, ·)))

theorem simStep_support_finite {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (τ_bit τ_tail : ℝ) (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (aliceSpeaks : Bool) (sendX : (Fin n → BitString b) → Bool)
    (sendY : (Fin n → BitString b) → Bool) (st : SimState n b) :
    (simStep hn hb τ_bit τ_tail hτ_bit aliceSpeaks sendX sendY st).support.Finite := by
  classical
  rw [simStep, PMF.support_bind]
  refine Set.Finite.biUnion (Set.finite_univ.subset (Set.subset_univ _)) fun bit _ => ?_
  dsimp only
  cases aliceSpeaks <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
  · simp
  · rw [PMF.support_map]
    exact (restoreLoop_support_finite hn hb τ_tail _ st.ρ _ _ _ _ _ _ _).image _
  · simp
  · rw [PMF.support_map]
    exact (restoreLoop_support_finite hn hb τ_tail _ st.ρ _ _ _ _ _ _ _).image _

/-- Simulate a full deterministic communication protocol `P` from state `st`, producing a
randomized decision tree returning `Option O`. -/
@[expose] noncomputable def simTree {n b : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (τ_bit τ_tail : ℝ) (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit) :
    Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O →
      SimState n b → PMF (DecisionTree (Fin n) (Option O))
  | .output o, _ => PMF.pure (.leaf (some o))
  | .alice sendX p₀ p₁, st =>
      (simStep hn hb τ_bit τ_tail hτ_bit true sendX (fun _ => false) st).bind fun t =>
        bindTreePMF t fun (bit, st') =>
          match bit with
          | false => simTree hn hb τ_bit τ_tail hτ_bit p₀ st'
          | true => simTree hn hb τ_bit τ_tail hτ_bit p₁ st'
  | .bob sendY p₀ p₁, st =>
      (simStep hn hb τ_bit τ_tail hτ_bit false (fun _ => false) sendY st).bind fun t =>
        bindTreePMF t fun (bit, st') =>
          match bit with
          | false => simTree hn hb τ_bit τ_tail hτ_bit p₀ st'
          | true => simTree hn hb τ_bit τ_tail hτ_bit p₁ st'

@[simp] theorem simTree_output {n b : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (τ_bit τ_tail : ℝ) (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (o : O) (st : SimState n b) :
    simTree hn hb τ_bit τ_tail hτ_bit (.output o) st = PMF.pure (.leaf (some o)) := by
  conv_lhs => rw [simTree]

@[simp] theorem simTree_alice {n b : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (τ_bit τ_tail : ℝ) (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (sendX : (Fin n → BitString b) → Bool)
    (p₀ p₁ : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O)
    (st : SimState n b) :
    simTree hn hb τ_bit τ_tail hτ_bit (.alice sendX p₀ p₁) st =
      (simStep hn hb τ_bit τ_tail hτ_bit true sendX (fun _ => false) st).bind fun t =>
        bindTreePMF t fun (bit, st') =>
          match bit with
          | false => simTree hn hb τ_bit τ_tail hτ_bit p₀ st'
          | true => simTree hn hb τ_bit τ_tail hτ_bit p₁ st' := by
  conv_lhs => rw [simTree]

@[simp] theorem simTree_bob {n b : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (τ_bit τ_tail : ℝ) (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (sendY : (Fin n → BitString b) → Bool)
    (p₀ p₁ : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O)
    (st : SimState n b) :
    simTree hn hb τ_bit τ_tail hτ_bit (.bob sendY p₀ p₁) st =
      (simStep hn hb τ_bit τ_tail hτ_bit false (fun _ => false) sendY st).bind fun t =>
        bindTreePMF t fun (bit, st') =>
          match bit with
          | false => simTree hn hb τ_bit τ_tail hτ_bit p₀ st'
          | true => simTree hn hb τ_bit τ_tail hτ_bit p₁ st' := by
  conv_lhs => rw [simTree]

theorem simTree_support_finite {n b : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (τ_bit τ_tail : ℝ) (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (P : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O)
    (st : SimState n b) :
    (simTree hn hb τ_bit τ_tail hτ_bit P st).support.Finite := by
  induction P generalizing st with
  | output o => simp
  | alice sendX p₀ p₁ ih₀ ih₁ =>
    rw [simTree_alice, PMF.support_bind]
    refine (simStep_support_finite hn hb τ_bit τ_tail hτ_bit true sendX _ st).biUnion fun t _ => ?_
    exact bindTreePMF_support_finite t _ fun (bit, st') => by cases bit <;> simp [ih₀, ih₁]
  | bob sendY p₀ p₁ ih₀ ih₁ =>
    rw [simTree_bob, PMF.support_bind]
    refine (simStep_support_finite hn hb τ_bit τ_tail hτ_bit false _ sendY st).biUnion fun t _ => ?_
    exact bindTreePMF_support_finite t _ fun (bit, st') => by cases bit <;> simp [ih₀, ih₁]

end Papers.lipics_icalp_2019_35
